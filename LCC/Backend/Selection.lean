/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Selection.v`.
-/
import LCC.Backend.CminorSel
import LCC.Backend.Cminortyping
import LCC.Common.Builtins
import LCC.Common.Switchaux
import LCC.X86.Machregs
import LCC.X86.SelectDiv

namespace LCC
namespace Selection

/-! ## Conversion of conditions -/

/-- `Selection.condexpr_of_expr`. -/
def condexpr_of_expr : CminorSel.Expr → CminorSel.CondExpr
  | .Eop (.Ocmp cond) args => .CEcond cond args
  | .Econdition cond ifso ifnot =>
      .CEcondition cond (condexpr_of_expr ifso) (condexpr_of_expr ifnot)
  | .Elet bound body => .CElet bound (condexpr_of_expr body)
  | e =>
      .CEcond (.Ccompuimm .Cne I32.zero) (.Econs e .Enil)

/-- `Selection.condition_of_expr`. -/
def condition_of_expr : CminorSel.Expr → Condition × CminorSel.ExprList
  | .Eop (.Ocmp cond) args => (cond, args)
  | e => (.Ccompuimm .Cne I32.zero, .Econs e .Enil)

/-! ## Loads, stores, and operator applications -/

/-- `Selection.load`. -/
def load (chunk : MemoryChunk) (e : CminorSel.Expr) : CminorSel.Expr :=
  let (addr, args) := SelectOp.addressing chunk e
  .Eload chunk addr args

/-- `Selection.store`. -/
def store (chunk : MemoryChunk) (addr rhs : CminorSel.Expr) : CminorSel.Stmt :=
  let (mode, args) := SelectOp.addressing chunk addr
  .Sstore chunk mode args rhs

/-- `Selection.sel_constant`. -/
def sel_constant [SelectOp.SymbolRelocationOracle] :
    Cminor.Constant → CminorSel.Expr
  | .Ointconst n => .Eop (.Ointconst n) .Enil
  | .Ofloatconst f => .Eop (.Ofloatconst f) .Enil
  | .Osingleconst f => .Eop (.Osingleconst f) .Enil
  | .Olongconst n => SelectLong.longconst n
  | .Oaddrsymbol id ofs => SelectOp.addrsymbol id ofs
  | .Oaddrstack ofs => SelectOp.addrstack ofs

/-- `Selection.sel_unop`. -/
def sel_unop [SplitLong.HelperFunctions] (op : Cminor.UnaryOperation)
    (arg : CminorSel.Expr) : CminorSel.Expr :=
  match op with
  | .Ocast8unsigned => SelectOp.cast8unsigned arg
  | .Ocast8signed => SelectOp.cast8signed arg
  | .Ocast16unsigned => SelectOp.cast16unsigned arg
  | .Ocast16signed => SelectOp.cast16signed arg
  | .Onegint => SelectOp.negint arg
  | .Onotint => SelectOp.notint arg
  | .Onegf => SelectOp.negf arg
  | .Oabsf => SelectOp.absf arg
  | .Onegfs => SelectOp.negfs arg
  | .Oabsfs => SelectOp.absfs arg
  | .Osingleoffloat => SelectOp.singleoffloat arg
  | .Ofloatofsingle => SelectOp.floatofsingle arg
  | .Ointoffloat => SelectOp.intoffloat arg
  | .Ointuoffloat => SelectOp.intuoffloat arg
  | .Ofloatofint => SelectOp.floatofint arg
  | .Ofloatofintu => SelectOp.floatofintu arg
  | .Ointofsingle => SelectOp.intofsingle arg
  | .Ointuofsingle => SelectOp.intuofsingle arg
  | .Osingleofint => SelectOp.singleofint arg
  | .Osingleofintu => SelectOp.singleofintu arg
  | .Onegl => SelectLong.negl arg
  | .Onotl => SelectLong.notl arg
  | .Ointoflong => SelectLong.intoflong arg
  | .Olongofint => SelectLong.longofint arg
  | .Olongofintu => SelectLong.longofintu arg
  | .Olongoffloat => SelectLong.longoffloat arg
  | .Olonguoffloat => SplitLong.longuoffloat arg
  | .Ofloatoflong => SelectLong.floatoflong arg
  | .Ofloatoflongu => SplitLong.floatoflongu arg
  | .Olongofsingle => SelectLong.longofsingle arg
  | .Olonguofsingle => SplitLong.longuofsingle arg
  | .Osingleoflong => SelectLong.singleoflong arg
  | .Osingleoflongu => SplitLong.singleoflongu arg

/-- `Selection.sel_binop`. -/
def sel_binop [SplitLong.HelperFunctions] [CompilerOptions]
    (op : Cminor.BinaryOperation) (arg₁ arg₂ : CminorSel.Expr) :
    CminorSel.Expr :=
  match op with
  | .Oadd => SelectOp.add arg₁ arg₂
  | .Osub => SelectOp.sub arg₁ arg₂
  | .Omul => SelectOp.mul arg₁ arg₂
  | .Odiv => SelectDiv.divs arg₁ arg₂
  | .Odivu => SelectDiv.divu arg₁ arg₂
  | .Omod => SelectDiv.mods arg₁ arg₂
  | .Omodu => SelectDiv.modu arg₁ arg₂
  | .Oand => SelectOp.and arg₁ arg₂
  | .Oor => SelectOp.or arg₁ arg₂
  | .Oxor => SelectOp.xor arg₁ arg₂
  | .Oshl => SelectOp.shl arg₁ arg₂
  | .Oshr => SelectOp.shr arg₁ arg₂
  | .Oshru => SelectOp.shru arg₁ arg₂
  | .Oaddf => SelectOp.addf arg₁ arg₂
  | .Osubf => SelectOp.subf arg₁ arg₂
  | .Omulf => SelectOp.mulf arg₁ arg₂
  | .Odivf => SelectDiv.divf arg₁ arg₂
  | .Oaddfs => SelectOp.addfs arg₁ arg₂
  | .Osubfs => SelectOp.subfs arg₁ arg₂
  | .Omulfs => SelectOp.mulfs arg₁ arg₂
  | .Odivfs => SelectDiv.divfs arg₁ arg₂
  | .Oaddl => SelectLong.addl arg₁ arg₂
  | .Osubl => SelectLong.subl arg₁ arg₂
  | .Omull => SelectLong.mull arg₁ arg₂
  | .Odivl => SelectDiv.divls arg₁ arg₂
  | .Odivlu => SelectDiv.divlu arg₁ arg₂
  | .Omodl => SelectDiv.modls arg₁ arg₂
  | .Omodlu => SelectDiv.modlu arg₁ arg₂
  | .Oandl => SelectLong.andl arg₁ arg₂
  | .Oorl => SelectLong.orl arg₁ arg₂
  | .Oxorl => SelectLong.xorl arg₁ arg₂
  | .Oshll => SelectLong.shll arg₁ arg₂
  | .Oshrl => SelectLong.shrl arg₁ arg₂
  | .Oshrlu => SelectLong.shrlu arg₁ arg₂
  | .Ocmp c => SelectOp.comp c arg₁ arg₂
  | .Ocmpu c => SelectOp.compu c arg₁ arg₂
  | .Ocmpf c => SelectOp.compf c arg₁ arg₂
  | .Ocmpfs c => SelectOp.compfs c arg₁ arg₂
  | .Ocmpl c => SelectLong.cmpl c arg₁ arg₂
  | .Ocmplu c => SelectLong.cmplu c arg₁ arg₂

/-- `Selection.sel_select`. -/
def sel_select (ty : Typ) (cnd ifso ifnot : CminorSel.Expr) : CminorSel.Expr :=
  let (cond, args) := condition_of_expr cnd
  if SelectOp.select_supported ty then SelectOp.select ty cond args ifso ifnot
  else .Econdition (condexpr_of_expr cnd) ifso ifnot

/-! ## Expressions -/

/-- `Selection.sel_expr`. -/
def sel_expr [SelectOp.SymbolRelocationOracle] [SplitLong.HelperFunctions]
    [CompilerOptions] : Cminor.Expr → CminorSel.Expr
  | .Evar id => .Evar id
  | .Econst cst => sel_constant cst
  | .Eunop op arg => sel_unop op (sel_expr arg)
  | .Ebinop op arg₁ arg₂ => sel_binop op (sel_expr arg₁) (sel_expr arg₂)
  | .Eload chunk addr => load chunk (sel_expr addr)

/-- `Selection.sel_exprlist`. -/
def sel_exprlist [SelectOp.SymbolRelocationOracle] [SplitLong.HelperFunctions]
    [CompilerOptions] : List Cminor.Expr → CminorSel.ExprList
  | [] => .Enil
  | a :: al => .Econs (sel_expr a) (sel_exprlist al)

/-- `Selection.sel_select_expr`. -/
def sel_select_expr [SelectOp.SymbolRelocationOracle]
    [SplitLong.HelperFunctions] [CompilerOptions]
    (ty : Typ) (arg₁ arg₂ arg₃ : Cminor.Expr) : CminorSel.Expr :=
  let (cond, args) := condition_of_expr (sel_expr arg₁)
  SelectOp.select ty cond args (sel_expr arg₂) (sel_expr arg₃)

/-! ## Recognition of immediate and builtin calls -/

/-- Global definitions stored in the source program's definition map. -/
abbrev globdef := Globdef Cminor.fundef Unit

/-- `Selection.call_kind`. -/
inductive CallKind : Type where
  | Call_default
  | Call_imm (id : Ident)
  | Call_builtin (ef : ExternalFunction)

/-- `Selection.expr_is_addrof_ident`. -/
def expr_is_addrof_ident : Cminor.Expr → Option Ident
  | .Econst (.Oaddrsymbol id ofs) =>
      if ofs = POfs.zero then some id else none
  | _ => none

/-- `Selection.classify_call`. -/
def classify_call (defmap : PTree.t globdef) (e : Cminor.Expr) : CallKind :=
  match expr_is_addrof_ident e with
  | none => .Call_default
  | some id =>
      match PTree.get id defmap with
      | some (.Gfun (.External ef)) =>
          if ef_inline ef then .Call_builtin ef else .Call_imm id
      | _ => .Call_imm id

/-! ## Builtin arguments and known builtins -/

/-- Exact local port of `Op.builtin_arg_ok_1`.  The current public Op API
    does not yet export this executable constraint checker. -/
private def builtin_arg_ok_1 {A : Type} (ba : BuiltinArg A)
    (c : BuiltinArgConstraint) : Bool :=
  match c, ba with
  | .OK_all, _ => true
  | .OK_const, .BA_int _ => true
  | .OK_const, .BA_long _ => true
  | .OK_const, .BA_float _ => true
  | .OK_const, .BA_single _ => true
  | .OK_addrstack, .BA_addrstack _ => true
  | .OK_addressing, .BA_addrstack _ => true
  | .OK_addressing, .BA_addrglobal _ _ => true
  | .OK_addressing, .BA_addptr (.BA _) (.BA_int _) => true
  | .OK_addressing, .BA_addptr (.BA _) (.BA_long _) => true
  | _, _ => false

/-- Exact local port of `Op.builtin_arg_ok`. -/
private def builtin_arg_ok {A : Type} (ba : BuiltinArg A)
    (c : BuiltinArgConstraint) : Bool :=
  match ba with
  | .BA _ => true
  | .BA_splitlong (.BA _) (.BA _) => true
  | _ => builtin_arg_ok_1 ba c

/-- `Selection.sel_builtin_arg`. -/
def sel_builtin_arg [SelectOp.SymbolRelocationOracle]
    [SplitLong.HelperFunctions] [CompilerOptions]
    (e : Cminor.Expr) (c : BuiltinArgConstraint) : BuiltinArg CminorSel.Expr :=
  let e' := sel_expr e
  let ba := SelectOp.builtin_arg e'
  if builtin_arg_ok ba c then ba else .BA e'

/-- `Selection.sel_builtin_args`. -/
def sel_builtin_args [SelectOp.SymbolRelocationOracle]
    [SplitLong.HelperFunctions] [CompilerOptions] :
    List Cminor.Expr → List BuiltinArgConstraint → List (BuiltinArg CminorSel.Expr)
  | [], _ => []
  | e :: el, constraints =>
      let c := match constraints with
        | [] => .OK_default
        | c :: _ => c
      let remaining := match constraints with
        | [] => []
        | _ :: cs => cs
      sel_builtin_arg e c :: sel_builtin_args el remaining

/-! ## Builtin results -/

/-- `Selection.sel_builtin_res`. -/
def sel_builtin_res : Option Ident → BuiltinRes Ident
  | none => .BR_none
  | some id => .BR id

/-- `Selection.sel_known_builtin`. -/
def sel_known_builtin (bf : builtin_function)
    (args : CminorSel.ExprList) : Option CminorSel.Expr :=
  match bf, args with
  | .BI_platform b, _ => SelectOp.platform_builtin b args
  | .BI_standard (.BI_select ty),
      .Econs a₁ (.Econs a₂ (.Econs a₃ .Enil)) =>
      some (sel_select ty a₁ a₂ a₃)
  | .BI_standard .BI_fabs, .Econs a₁ .Enil => some (SelectOp.absf a₁)
  | .BI_standard .BI_fabsf, .Econs a₁ .Enil => some (SelectOp.absfs a₁)
  | _, _ => none

/-- `Selection.Sno_op`: a no-op statement that takes a reduction step. -/
def Sno_op : CminorSel.Stmt := .Sseq .Sskip .Sskip

/-- `Selection.sel_builtin_default`. -/
def sel_builtin_default [SelectOp.SymbolRelocationOracle]
    [SplitLong.HelperFunctions] [CompilerOptions]
    (optid : Option Ident) (ef : ExternalFunction)
    (args : List Cminor.Expr) : CminorSel.Stmt :=
  .Sbuiltin (sel_builtin_res optid) ef
    (sel_builtin_args args (builtin_constraints ef))

/-- `Selection.sel_builtin`. -/
def sel_builtin [SelectOp.SymbolRelocationOracle]
    [SplitLong.HelperFunctions] [CompilerOptions]
    (optid : Option Ident) (ef : ExternalFunction)
    (args : List Cminor.Expr) : CminorSel.Stmt :=
  match ef with
  | .EF_builtin name sg =>
      match lookup_builtin_function name sg with
      | some bf =>
          match optid with
          | some id =>
              match sel_known_builtin bf (sel_exprlist args) with
              | some a => .Sassign id a
              | none => sel_builtin_default optid ef args
          | none => Sno_op
      | none => sel_builtin_default optid ef args
  | _ => sel_builtin_default optid ef args

/-! ## Generic conversion of switch decision trees -/

/-- `Selection.compile_switch`.  CompCert declares this as an extraction
    parameter implemented by untrusted OCaml.  LCC uses the total compiler in
    `Switchaux`; Selection still validates its output before use. -/
def compile_switch : Int → Nat → Table → Comptree :=
  Switchaux.compile_switch

/-- `Selection.sel_switch`. -/
def sel_switch (make_cmp_eq make_cmp_ltu make_sub : CminorSel.Expr → Int →
      CminorSel.Expr)
    (make_to_int : CminorSel.Expr → CminorSel.Expr) :
    Nat → Comptree → CminorSel.ExitExpr
  | _, .CTaction act => .XEexit act
  | arg, .CTifeq key act t =>
      .XEcondition
        (condexpr_of_expr (make_cmp_eq (.Eletvar arg) key))
        (.XEexit act)
        (sel_switch make_cmp_eq make_cmp_ltu make_sub make_to_int arg t)
  | arg, .CTiflt key t₁ t₂ =>
      .XEcondition
        (condexpr_of_expr (make_cmp_ltu (.Eletvar arg) key))
        (sel_switch make_cmp_eq make_cmp_ltu make_sub make_to_int arg t₁)
        (sel_switch make_cmp_eq make_cmp_ltu make_sub make_to_int arg t₂)
  | arg, .CTjumptable ofs size table t =>
      .XElet (make_sub (.Eletvar arg) ofs)
        (.XEcondition
          (condexpr_of_expr (make_cmp_ltu (.Eletvar 0) size))
          (.XEjumptable (make_to_int (.Eletvar 0)) table)
          (sel_switch make_cmp_eq make_cmp_ltu make_sub make_to_int
            (arg + 1) t))

/-- `Selection.sel_switch_int`. -/
def sel_switch_int : Nat → Comptree → CminorSel.ExitExpr :=
  sel_switch
    (fun arg n => SelectOp.comp .Ceq arg (.Eop (.Ointconst (I32.repr n)) .Enil))
    (fun arg n => SelectOp.compu .Clt arg (.Eop (.Ointconst (I32.repr n)) .Enil))
    (fun arg ofs => SelectOp.sub arg (.Eop (.Ointconst (I32.repr ofs)) .Enil))
    id

/-- `Selection.sel_switch_long`. -/
def sel_switch_long : Nat → Comptree → CminorSel.ExitExpr :=
  sel_switch
    (fun arg n => SelectLong.cmpl .Ceq arg (SelectLong.longconst (I64.repr n)))
    (fun arg n => SelectLong.cmplu .Clt arg (SelectLong.longconst (I64.repr n)))
    (fun arg ofs => SelectLong.subl arg (SelectLong.longconst (I64.repr ofs)))
    SplitLong.lowlong

/-! ## Classification for if-conversion -/

/-- `Selection.stmt_class`. -/
inductive StmtClass : Type where
  | SCskip
  | SCassign (id : Ident) (a : Cminor.Expr)
  | SCother

/-- `Selection.classify_stmt`. -/
def classify_stmt : Cminor.Stmt → StmtClass
  | .Sskip => .SCskip
  | .Sassign id (.Evar id₂) =>
      if id = id₂ then .SCskip else .SCassign id (.Evar id₂)
  | .Sassign id a => .SCassign id a
  | .Sbuiltin none (.EF_debug _ _ _) _ => .SCskip
  | .Sseq first second =>
      match classify_stmt first, classify_stmt second with
      | .SCskip, c₂ => c₂
      | c₁, .SCskip => c₁
      | _, _ => .SCother
  | _ => .SCother

/-! ## If conversion -/

/-- Constructive interface for CompCert's extracted
    `Selection.if_conversion_heuristic`. -/
class IfConversionHeuristic : Type where
  allow : Ident → Cminor.Expr → Cminor.Expr → Cminor.Expr → Typ →
    CminorSel.Stmt → Bool

/-- `Selection.if_conversion_heuristic`. -/
def if_conversion_heuristic [h : IfConversionHeuristic]
    (id : Ident) (cond ifso ifnot : Cminor.Expr) (ty : Typ)
    (kont : CminorSel.Stmt) : Bool :=
  h.allow id cond ifso ifnot ty kont

/-- `Selection.if_conversion_base`. -/
def if_conversion_base [SelectOp.SymbolRelocationOracle]
    [SplitLong.HelperFunctions] [CompilerOptions] [IfConversionHeuristic]
    (ki : Cminortyping.known_idents) (env : Cminortyping.Typenv)
    (cond : Cminor.Expr) (id : Ident) (ifso ifnot : Cminor.Expr)
    (kont : CminorSel.Stmt) : Option CminorSel.Stmt :=
  let ty := env id
  if SelectOp.select_supported ty &&
      Cminortyping.is_known ki id &&
      Cminortyping.safe_expr ki ifso &&
      Cminortyping.safe_expr ki ifnot &&
      if_conversion_heuristic id cond ifso ifnot ty kont then
    some (.Sassign id (sel_select_expr ty cond ifso ifnot))
  else none

/-- `Selection.if_conversion`. -/
def if_conversion [SelectOp.SymbolRelocationOracle]
    [SplitLong.HelperFunctions] [CompilerOptions] [IfConversionHeuristic]
    (ki : Cminortyping.known_idents) (env : Cminortyping.Typenv)
    (cond : Cminor.Expr) (ifso ifnot : Cminor.Stmt)
    (kont : CminorSel.Stmt) : Option CminorSel.Stmt :=
  match classify_stmt ifso, classify_stmt ifnot with
  | .SCskip, .SCassign id a =>
      if_conversion_base ki env cond id (.Evar id) a kont
  | .SCassign id a, .SCskip =>
      if_conversion_base ki env cond id a (.Evar id) kont
  | .SCassign id₁ a₁, .SCassign id₂ a₂ =>
      if id₁ = id₂ then if_conversion_base ki env cond id₁ a₁ a₂ kont
      else none
  | _, _ => none

/-! ## Statements -/

/-- `Selection.sel_stmt`. -/
def sel_stmt [SelectOp.SymbolRelocationOracle] [SplitLong.HelperFunctions]
    [CompilerOptions] [IfConversionHeuristic]
    (defmap : PTree.t globdef) (ki : Cminortyping.known_idents)
    (env : Cminortyping.Typenv) :
    Cminor.Stmt → CminorSel.Stmt → Res CminorSel.Stmt
  | .Sskip, _ => .ok .Sskip
  | .Sassign id e, _ => .ok (.Sassign id (sel_expr e))
  | .Sstore chunk addr rhs, _ =>
      .ok (store chunk (sel_expr addr) (sel_expr rhs))
  | .Scall optid sg fn args, _ =>
      .ok <| match classify_call defmap fn with
        | .Call_default =>
            .Scall optid sg (.inl (sel_expr fn)) (sel_exprlist args)
        | .Call_imm id =>
            .Scall optid sg (.inr id) (sel_exprlist args)
        | .Call_builtin ef => sel_builtin optid ef args
  | .Sbuiltin optid ef args, _ => .ok (sel_builtin optid ef args)
  | .Stailcall sg fn args, _ =>
      .ok <| match classify_call defmap fn with
        | .Call_imm id => .Stailcall sg (.inr id) (sel_exprlist args)
        | _ => .Stailcall sg (.inl (sel_expr fn)) (sel_exprlist args)
  | .Sseq s₁ s₂, k => do
      let s₂' ← sel_stmt defmap ki env s₂ k
      let s₁' ← sel_stmt defmap ki env s₁ s₂'
      return .Sseq s₁' s₂'
  | .Sifthenelse e ifso ifnot, k =>
      match if_conversion ki env e ifso ifnot k with
      | some s => .ok s
      | none => do
          let ifso' ← sel_stmt defmap ki env ifso k
          let ifnot' ← sel_stmt defmap ki env ifnot k
          return .Sifthenelse (condexpr_of_expr (sel_expr e)) ifso' ifnot'
  | .Sloop body, _ => do
      let body' ← sel_stmt defmap ki env body .Sskip
      return .Sloop body'
  | .Sblock body, k => do
      let body' ← sel_stmt defmap ki env body k
      return .Sblock body'
  | .Sexit n, _ => .ok (.Sexit n)
  | .Sswitch false e cases dfl, _ =>
      let t := compile_switch I32.modulus dfl cases
      if validate_switch I32.modulus dfl cases t then
        .ok (.Sswitch (.XElet (sel_expr e) (sel_switch_int 0 t)))
      else .error (msg "Selection: bad switch (int)")
  | .Sswitch true e cases dfl, _ =>
      let t := compile_switch I64.modulus dfl cases
      if validate_switch I64.modulus dfl cases t then
        .ok (.Sswitch (.XElet (sel_expr e) (sel_switch_long 0 t)))
      else .error (msg "Selection: bad switch (long)")
  | .Sreturn none, _ => .ok (.Sreturn none)
  | .Sreturn (some e), _ => .ok (.Sreturn (some (sel_expr e)))
  | .Slabel lbl body, k => do
      let body' ← sel_stmt defmap ki env body k
      return .Slabel lbl body'
  | .Sgoto lbl, _ => .ok (.Sgoto lbl)

/-! ## Known local identifiers -/

/-- `Selection.known_id`. -/
def known_id (f : Cminor.Function) : Cminortyping.known_idents :=
  let add := fun (ki : Cminortyping.known_idents) (id : Ident) =>
    PTree.set id () ki
  f.fn_vars.foldl add (f.fn_params.foldl add (PTree.empty Unit))

/-! ## Functions -/

/-- `Selection.sel_function`. -/
def sel_function [SelectOp.SymbolRelocationOracle] [CompilerOptions]
    [IfConversionHeuristic] (dm : PTree.t globdef)
    (hf : SplitLong.HelperFunctions) (f : Cminor.Function) :
    Res CminorSel.Function :=
  letI : SplitLong.HelperFunctions := hf
  do
    let ki := known_id f
    let env ← Cminortyping.type_function f
    let body' ← sel_stmt dm ki env f.fn_body .Sskip
    return {
      fn_sig := f.fn_sig
      fn_params := f.fn_params
      fn_vars := f.fn_vars
      fn_stackspace := f.fn_stackspace
      fn_body := body'
    }

/-- `Selection.sel_fundef`. -/
def sel_fundef [SelectOp.SymbolRelocationOracle] [CompilerOptions]
    [IfConversionHeuristic] (dm : PTree.t globdef)
    (hf : SplitLong.HelperFunctions) (f : Cminor.fundef) :
    Res CminorSel.fundef :=
  transf_partial_fundef (sel_function dm hf) f

/-! ## Restricting and searching the helper-definition map -/

/-- `Selection.globdef_of_interest`. -/
def globdef_of_interest : globdef → Bool
  | .Gfun (.External (.EF_runtime _ _)) => true
  | _ => false

/-- `Selection.record_globdefs`. -/
def record_globdefs (defmap : PTree.t globdef) : PTree.t globdef :=
  PTree.fold
    (fun result id gd =>
      if globdef_of_interest gd then PTree.set id gd result else result)
    defmap (PTree.empty globdef)

/-- `Selection.lookup_helper_aux`. -/
def lookup_helper_aux (name : String) (sg : Signature) (result : Option Ident)
    (id : Ident) : globdef → Option Ident
  | .Gfun (.External (.EF_runtime name' sg')) =>
      if name = name' ∧ sg = sg' then some id else result
  | _ => result

/-- `Selection.lookup_helper`. -/
def lookup_helper (globs : PTree.t globdef) (name : String)
    (sg : Signature) : Res Ident :=
  match PTree.fold (lookup_helper_aux name sg) globs none with
  | some id => .ok id
  | none => .error [.MSG name, .MSG ": missing or incorrect declaration"]

/-- `Selection.get_helpers`. -/
def get_helpers (defmap : PTree.t globdef) : Res SplitLong.HelperFunctions := do
  let globs := record_globdefs defmap
  let i64_dtos ← lookup_helper globs "__compcert_i64_dtos" SplitLong.sig_f_l
  let i64_dtou ← lookup_helper globs "__compcert_i64_dtou" SplitLong.sig_f_l
  let i64_stod ← lookup_helper globs "__compcert_i64_stod" SplitLong.sig_l_f
  let i64_utod ← lookup_helper globs "__compcert_i64_utod" SplitLong.sig_l_f
  let i64_stof ← lookup_helper globs "__compcert_i64_stof" SplitLong.sig_l_s
  let i64_utof ← lookup_helper globs "__compcert_i64_utof" SplitLong.sig_l_s
  let i64_sdiv ← lookup_helper globs "__compcert_i64_sdiv" SplitLong.sig_ll_l
  let i64_udiv ← lookup_helper globs "__compcert_i64_udiv" SplitLong.sig_ll_l
  let i64_smod ← lookup_helper globs "__compcert_i64_smod" SplitLong.sig_ll_l
  let i64_umod ← lookup_helper globs "__compcert_i64_umod" SplitLong.sig_ll_l
  let i64_shl ← lookup_helper globs "__compcert_i64_shl" SplitLong.sig_li_l
  let i64_shr ← lookup_helper globs "__compcert_i64_shr" SplitLong.sig_li_l
  let i64_sar ← lookup_helper globs "__compcert_i64_sar" SplitLong.sig_li_l
  let i64_umulh ← lookup_helper globs "__compcert_i64_umulh" SplitLong.sig_ll_l
  let i64_smulh ← lookup_helper globs "__compcert_i64_smulh" SplitLong.sig_ll_l
  return {
    i64_dtos := i64_dtos
    i64_dtou := i64_dtou
    i64_stod := i64_stod
    i64_utod := i64_utod
    i64_stof := i64_stof
    i64_utof := i64_utof
    i64_sdiv := i64_sdiv
    i64_udiv := i64_udiv
    i64_smod := i64_smod
    i64_umod := i64_umod
    i64_shl := i64_shl
    i64_shr := i64_shr
    i64_sar := i64_sar
    i64_umulh := i64_umulh
    i64_smulh := i64_smulh
  }

/-! ## Programs -/

/-- `Selection.sel_program`. -/
def sel_program [SelectOp.SymbolRelocationOracle] [CompilerOptions]
    [IfConversionHeuristic] (p : Cminor.program) : Res CminorSel.program := do
  let dm := prog_defmap p
  let hf ← get_helpers dm
  transform_partial_program (sel_fundef dm hf) p

end Selection
end LCC
