/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/Cminorgen.v`.

  This pass lowers Csharpminor to Cminor.  Address-taken locals receive
  aligned offsets in the Cminor stack block, and structured switches are
  converted to Cminor block/exit tables.
-/
import LCC.Cfrontend.Csharpminor

namespace LCC
namespace Cminorgen

open Res

/-! ## Variables and expressions -/

/-- `Cminorgen.compilenv`. -/
abbrev compilenv := PTree.t Int

/-- `Cminorgen.var_addr`. -/
def var_addr (cenv : compilenv) (id : Ident) : Cminor.Expr :=
  match PTree.get id cenv with
  | some ofs => .Econst (.Oaddrstack (POfs.repr ofs))
  | none => .Econst (.Oaddrsymbol id POfs.zero)

/-- `Cminorgen.transl_constant`. -/
def transl_constant : Csharpminor.Constant → Cminor.Constant
  | .Ointconst n => .Ointconst n
  | .Ofloatconst n => .Ofloatconst n
  | .Osingleconst n => .Osingleconst n
  | .Olongconst n => .Olongconst n

/-- `Cminorgen.transl_expr`. -/
def transl_expr (cenv : compilenv) : Csharpminor.Expr → Res Cminor.Expr
  | .Evar id => .ok (.Evar id)
  | .Eaddrof id => .ok (var_addr cenv id)
  | .Econst cst => .ok (.Econst (transl_constant cst))
  | .Eunop op arg => do
      let arg' ← transl_expr cenv arg
      return .Eunop op arg'
  | .Ebinop op arg₁ arg₂ => do
      let arg₁' ← transl_expr cenv arg₁
      let arg₂' ← transl_expr cenv arg₂
      return .Ebinop op arg₁' arg₂'
  | .Eload chunk addr => do
      let addr' ← transl_expr cenv addr
      return .Eload chunk addr'

/-- `Cminorgen.transl_exprlist`. -/
def transl_exprlist (cenv : compilenv) :
    List Csharpminor.Expr → Res (List Cminor.Expr)
  | [] => .ok []
  | arg :: args => do
      let arg' ← transl_expr cenv arg
      let args' ← transl_exprlist cenv args
      return arg' :: args'

/-! ## Switch environments and statements -/

/-- `Cminorgen.exit_env`. -/
abbrev exit_env := List Bool

/-- `Cminorgen.shift_exit`. -/
def shift_exit : exit_env → Nat → Nat
  | [], n => n
  | false :: env, n => Nat.succ (shift_exit env n)
  | true :: _, 0 => 0
  | true :: env, n + 1 => Nat.succ (shift_exit env n)

/-- `Cminorgen.switch_table`. -/
def switch_table : Csharpminor.LblStmt → Nat → List (Int × Nat) × Nat
  | .LSnil, k => ([], k)
  | .LScons none _ tail, k =>
      let (table, _) := switch_table tail (k + 1)
      (table, k)
  | .LScons (some key) _ tail, k =>
      let (table, default) := switch_table tail (k + 1)
      ((key, k) :: table, default)

/-- `Cminorgen.switch_env`. -/
def switch_env : Csharpminor.LblStmt → exit_env → exit_env
  | .LSnil, env => env
  | .LScons _ _ tail, env => false :: switch_env tail env

/- `Cminorgen.transl_stmt` and `Cminorgen.transl_lblstmt`. -/
mutual
  def transl_stmt (cenv : compilenv) (xenv : exit_env) :
      Csharpminor.Stmt → Res Cminor.Stmt
    | .Sskip => .ok .Sskip
    | .Sset id rhs => do
        let rhs' ← transl_expr cenv rhs
        return .Sassign id rhs'
    | .Sstore chunk addr rhs => do
        let addr' ← transl_expr cenv addr
        let rhs' ← transl_expr cenv rhs
        return .Sstore chunk addr' rhs'
    | .Scall dst sig fn args => do
        let fn' ← transl_expr cenv fn
        let args' ← transl_exprlist cenv args
        return .Scall dst sig fn' args'
    | .Sbuiltin dst ef args => do
        let args' ← transl_exprlist cenv args
        return .Sbuiltin dst ef args'
    | .Sseq first second => do
        let first' ← transl_stmt cenv xenv first
        let second' ← transl_stmt cenv xenv second
        return .Sseq first' second'
    | .Sifthenelse cond ifso ifnot => do
        let cond' ← transl_expr cenv cond
        let ifso' ← transl_stmt cenv xenv ifso
        let ifnot' ← transl_stmt cenv xenv ifnot
        return .Sifthenelse cond' ifso' ifnot'
    | .Sloop body => do
        let body' ← transl_stmt cenv xenv body
        return .Sloop body'
    | .Sblock body => do
        let body' ← transl_stmt cenv (true :: xenv) body
        return .Sblock body'
    | .Sexit depth => .ok (.Sexit (shift_exit xenv depth))
    | .Sswitch isLong arg cases =>
        let (table, default) := switch_table cases 0
        do
          let arg' ← transl_expr cenv arg
          transl_lblstmt cenv (switch_env cases xenv) cases
            (.Sswitch isLong arg' table default)
    | .Sreturn none => .ok (.Sreturn none)
    | .Sreturn (some result) => do
        let result' ← transl_expr cenv result
        return .Sreturn (some result')
    | .Slabel lbl body => do
        let body' ← transl_stmt cenv xenv body
        return .Slabel lbl body'
    | .Sgoto lbl => .ok (.Sgoto lbl)

  def transl_lblstmt (cenv : compilenv) (xenv : exit_env) :
      Csharpminor.LblStmt → Cminor.Stmt → Res Cminor.Stmt
    | .LSnil, body => .ok (.Sseq (.Sblock body) .Sskip)
    | .LScons _ stmt tail, body => do
        let stmt' ← transl_stmt cenv xenv stmt
        transl_lblstmt cenv xenv.tail tail (.Sseq (.Sblock body) stmt')
end

/-! ## Stack layout -/

/-- `Cminorgen.assign_variable`. -/
def assign_variable (state : compilenv × Int) (item : Ident × Int) :
    compilenv × Int :=
  let (id, size) := item
  let (cenv, stacksize) := state
  let ofs := align stacksize (min_safe_alignment size)
  (PTree.set id ofs cenv, ofs + max 0 size)

/-- `Cminorgen.assign_variables`. -/
def assign_variables (state : compilenv × Int)
    (variables : List (Ident × Int)) : compilenv × Int :=
  variables.foldl assign_variable state

namespace VarOrder

/-- `Cminorgen.VarOrder.t`. -/
abbrev t := Ident × Int

/-- `Cminorgen.VarOrder.leb`. -/
def leb (left right : t) : Bool :=
  decide (left.2 ≤ right.2)

/-- `Cminorgen.VarOrder.leb_total`. -/
theorem leb_total (left right : t) :
    leb left right = true ∨ leb right left = true := by
  simp only [leb, decide_eq_true_eq]
  omega

end VarOrder

namespace VarSort

/-- `Mergesort.Sort(VarOrder).sort`. -/
def sort (variables : List VarOrder.t) : List VarOrder.t :=
  variables.mergeSort VarOrder.leb

end VarSort

/-- `Cminorgen.build_compilenv`. -/
def build_compilenv (f : Csharpminor.Function) : compilenv × Int :=
  assign_variables (PTree.empty Int, 0) (VarSort.sort f.fn_vars)

/-! ## Functions and programs -/

/-- `Cminorgen.transl_funbody`. -/
def transl_funbody (cenv : compilenv) (stacksize : Int)
    (f : Csharpminor.Function) : Res Cminor.Function := do
  let body ← transl_stmt cenv [] f.fn_body
  return {
    fn_sig := f.fn_sig
    fn_params := f.fn_params
    fn_vars := f.fn_temps
    fn_stackspace := stacksize
    fn_body := body
  }

/-- `Cminorgen.transl_function`. -/
def transl_function (f : Csharpminor.Function) : Res Cminor.Function :=
  let (cenv, stacksize) := build_compilenv f
  if stacksize ≤ POfs.max_unsigned then
    transl_funbody cenv stacksize f
  else
    .error (msg "Cminorgen: too many local variables, stack size exceeded")

/-- `Cminorgen.transl_fundef`. -/
def transl_fundef (f : Csharpminor.fundef) : Res Cminor.fundef :=
  transf_partial_fundef transl_function f

/-- `Cminorgen.transl_program`. -/
def transl_program (p : Csharpminor.program) : Res Cminor.program :=
  transform_partial_program transl_fundef p

end Cminorgen
end LCC
