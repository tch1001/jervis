/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/Csharpminor.v`.

  Csharpminor is a structured, low-level imperative language used by the C
  frontend.  Unlike Cminor, local variables occupy separately allocated
  memory blocks while temporary variables live in a value environment.
-/
import LCC.Backend.Cminor

namespace LCC
namespace Csharpminor

/-! ## Abstract syntax -/

/-- `Csharpminor.constant`. -/
inductive Constant : Type where
  | Ointconst (n : Int32)
  | Ofloatconst (n : Float)
  | Osingleconst (n : Float32')
  | Olongconst (n : Int64)

/-- `Csharpminor.unary_operation`. -/
abbrev UnaryOperation := Cminor.UnaryOperation

/-- `Csharpminor.binary_operation`. -/
abbrev BinaryOperation := Cminor.BinaryOperation

/-- `Csharpminor.expr`. -/
inductive Expr : Type where
  | Evar (id : Ident)
  | Eaddrof (id : Ident)
  | Econst (c : Constant)
  | Eunop (op : UnaryOperation) (arg : Expr)
  | Ebinop (op : BinaryOperation) (arg₁ arg₂ : Expr)
  | Eload (chunk : MemoryChunk) (addr : Expr)

/-- `Csharpminor.label`. -/
abbrev Label := Ident

/- `Csharpminor.stmt` and `Csharpminor.lbl_stmt`. -/
mutual
  inductive Stmt : Type where
    | Sskip
    | Sset (id : Ident) (rhs : Expr)
    | Sstore (chunk : MemoryChunk) (addr rhs : Expr)
    | Scall (dst : Option Ident) (sg : Signature) (fn : Expr)
        (args : List Expr)
    | Sbuiltin (dst : Option Ident) (ef : ExternalFunction)
        (args : List Expr)
    | Sseq (first second : Stmt)
    | Sifthenelse (cond : Expr) (ifso ifnot : Stmt)
    | Sloop (body : Stmt)
    | Sblock (body : Stmt)
    | Sexit (depth : Nat)
    | Sswitch (isLong : Bool) (arg : Expr) (cases : LblStmt)
    | Sreturn (result : Option Expr)
    | Slabel (lbl : Label) (body : Stmt)
    | Sgoto (lbl : Label)

  inductive LblStmt : Type where
    | LSnil
    | LScons (key : Option Int) (body : Stmt) (tail : LblStmt)
end

/-- `Csharpminor.function`. -/
structure Function : Type where
  fn_sig : Signature
  fn_params : List Ident
  fn_vars : List (Ident × Int)
  fn_temps : List Ident
  fn_body : Stmt

/-- `Csharpminor.fundef`. -/
abbrev fundef := Fundef Function

/-- `Csharpminor.program`. -/
abbrev program := Program fundef Unit

/-- `Csharpminor.funsig`. -/
def funsig : fundef → Signature
  | .Internal f => f.fn_sig
  | .External ef => ef_sig ef

/-! ## Environments and run-time states -/

/-- `Csharpminor.genv`. -/
abbrev genv := Genv.T fundef Unit

/-- `Csharpminor.env`. -/
abbrev env := PTree.t (Block × Int)

/-- `Csharpminor.temp_env`. -/
abbrev temp_env := PTree.t Val

/-- `Csharpminor.empty_env`. -/
def empty_env : env := PTree.empty (Block × Int)

/-- `Csharpminor.empty_temp_env`. -/
def empty_temp_env : temp_env := PTree.empty Val

/-- `Csharpminor.create_undef_temps`. -/
def create_undef_temps : List Ident → temp_env
  | [] => PTree.empty Val
  | id :: temps => PTree.set id .Vundef (create_undef_temps temps)

/-- `Csharpminor.bind_parameters`. -/
def bind_parameters : List Ident → List Val → temp_env → Option temp_env
  | [], [], le => some le
  | id :: formals, v :: args, le =>
      bind_parameters formals args (PTree.set id v le)
  | _, _, _ => none

/-- `Csharpminor.cont`. -/
inductive Cont : Type where
  | Kstop
  | Kseq (s : Stmt) (k : Cont)
  | Kblock (k : Cont)
  | Kcall (dst : Option Ident) (f : Function) (e : env) (le : temp_env)
      (k : Cont)

/-- `Csharpminor.state`. -/
inductive State : Type where
  | State (f : Function) (s : Stmt) (k : Cont) (e : env) (le : temp_env)
      (m : Mem)
  | Callstate (f : fundef) (args : List Val) (k : Cont) (m : Mem)
  | Returnstate (v : Val) (k : Cont) (m : Mem)

/-! ## Continuations, switches, and labels -/

/-- `Csharpminor.call_cont`. -/
def call_cont : Cont → Cont
  | .Kseq _ k => call_cont k
  | .Kblock k => call_cont k
  | k => k

/-- `Csharpminor.is_call_cont`. -/
def is_call_cont : Cont → Prop
  | .Kstop => True
  | .Kcall _ _ _ _ _ => True
  | _ => False

/-- `Csharpminor.select_switch_default`. -/
def select_switch_default : LblStmt → LblStmt
  | .LSnil => .LSnil
  | sl@(.LScons none _ _) => sl
  | .LScons (some _) _ tail => select_switch_default tail

/-- `Csharpminor.select_switch_case`. -/
def select_switch_case (n : Int) : LblStmt → Option LblStmt
  | .LSnil => none
  | .LScons none _ tail => select_switch_case n tail
  | sl@(.LScons (some c) _ tail) =>
      if c = n then some sl else select_switch_case n tail

/-- `Csharpminor.select_switch`. -/
def select_switch (n : Int) (sl : LblStmt) : LblStmt :=
  match select_switch_case n sl with
  | some selected => selected
  | none => select_switch_default sl

/-- `Csharpminor.seq_of_lbl_stmt`. -/
def seq_of_lbl_stmt : LblStmt → Stmt
  | .LSnil => .Sskip
  | .LScons _ body tail => .Sseq body (seq_of_lbl_stmt tail)

/- `Csharpminor.find_label` and `Csharpminor.find_label_ls`. -/
mutual
  def find_label (lbl : Label) : Stmt → Cont → Option (Stmt × Cont)
    | .Sseq first second, k =>
        match find_label lbl first (.Kseq second k) with
        | some result => some result
        | none => find_label lbl second k
    | .Sifthenelse _ ifso ifnot, k =>
        match find_label lbl ifso k with
        | some result => some result
        | none => find_label lbl ifnot k
    | .Sloop body, k => find_label lbl body (.Kseq (.Sloop body) k)
    | .Sblock body, k => find_label lbl body (.Kblock k)
    | .Sswitch _ _ cases, k => find_label_ls lbl cases k
    | .Slabel lbl' body, k =>
        if lbl = lbl' then some (body, k) else find_label lbl body k
    | _, _ => none

  def find_label_ls (lbl : Label) :
      LblStmt → Cont → Option (Stmt × Cont)
    | .LSnil, _ => none
    | .LScons _ body tail, k =>
        match find_label lbl body (.Kseq (seq_of_lbl_stmt tail) k) with
        | some result => some result
        | none => find_label_ls lbl tail k
end

/-! ## Expression evaluation -/

/-- `Csharpminor.eval_constant`. -/
def eval_constant : Constant → Option Val
  | .Ointconst n => some (.Vint n)
  | .Ofloatconst n => some (.Vfloat n)
  | .Osingleconst n => some (.Vsingle n)
  | .Olongconst n => some (.Vlong n)

/-- `Csharpminor.eval_unop`. -/
abbrev eval_unop := Cminor.eval_unop

/-- `Csharpminor.eval_binop`. -/
abbrev eval_binop := Cminor.eval_binop

/-! ## Local-variable allocation -/

/-- `Csharpminor.alloc_variables`. -/
inductive AllocVariables : env → Mem → List (Ident × Int) → env → Mem → Prop where
  | alloc_variables_nil (e m) :
      AllocVariables e m [] e m
  | alloc_variables_cons (e m id sz vars m₁ b₁ m₂ e₂)
      (halloc : Mem.alloc m 0 sz = (m₁, b₁))
      (htail : AllocVariables (PTree.set id (b₁, sz) e) m₁ vars e₂ m₂) :
      AllocVariables e m ((id, sz) :: vars) e₂ m₂

/-- `Csharpminor.block_of_binding`. -/
def block_of_binding : Ident × (Block × Int) → Block × Int × Int
  | (_, (b, sz)) => (b, 0, sz)

/-- `Csharpminor.blocks_of_env`. -/
def blocks_of_env (e : env) : List (Block × Int × Int) :=
  (PTree.elements e).map block_of_binding

/-! ## Relational semantics -/

/-- `Csharpminor.eval_var_addr`. -/
inductive EvalVarAddr (ge : genv) : env → Ident → Block → Prop where
  | eval_var_addr_local (e id b sz)
      (hget : PTree.get id e = some (b, sz)) :
      EvalVarAddr ge e id b
  | eval_var_addr_global (e id b)
      (hlocal : PTree.get id e = none)
      (hsymbol : Genv.find_symbol ge id = some b) :
      EvalVarAddr ge e id b

/-- `Csharpminor.eval_expr`. -/
inductive EvalExpr (ge : genv) (e : env) (le : temp_env) (m : Mem) :
    Expr → Val → Prop where
  | eval_Evar {id v}
      (hget : PTree.get id le = some v) :
      EvalExpr ge e le m (.Evar id) v
  | eval_Eaddrof {id b}
      (haddr : EvalVarAddr ge e id b) :
      EvalExpr ge e le m (.Eaddrof id) (.Vptr b POfs.zero)
  | eval_Econst {cst v}
      (heval : eval_constant cst = some v) :
      EvalExpr ge e le m (.Econst cst) v
  | eval_Eunop {op arg v₁ v}
      (harg : EvalExpr ge e le m arg v₁)
      (heval : eval_unop op v₁ = some v) :
      EvalExpr ge e le m (.Eunop op arg) v
  | eval_Ebinop {op arg₁ arg₂ v₁ v₂ v}
      (harg₁ : EvalExpr ge e le m arg₁ v₁)
      (harg₂ : EvalExpr ge e le m arg₂ v₂)
      (heval : eval_binop op v₁ v₂ m = some v) :
      EvalExpr ge e le m (.Ebinop op arg₁ arg₂) v
  | eval_Eload {chunk addr vaddr v}
      (haddr : EvalExpr ge e le m addr vaddr)
      (hload : Mem.loadv chunk m vaddr = some v) :
      EvalExpr ge e le m (.Eload chunk addr) v

/-- `Csharpminor.eval_exprlist`. -/
inductive EvalExprList (ge : genv) (e : env) (le : temp_env) (m : Mem) :
    List Expr → List Val → Prop where
  | eval_Enil : EvalExprList ge e le m [] []
  | eval_Econs {arg args v values}
      (harg : EvalExpr ge e le m arg v)
      (hargs : EvalExprList ge e le m args values) :
      EvalExprList ge e le m (arg :: args) (v :: values)

/-! ## Small-step operational semantics -/

/-- `Csharpminor.step`. -/
inductive Step [ExternalCalls] (ge : genv) : State → Trace → State → Prop where
  | step_skip_seq (f s k e le m) :
      Step ge (.State f .Sskip (.Kseq s k) e le m) E0
        (.State f s k e le m)
  | step_skip_block (f k e le m) :
      Step ge (.State f .Sskip (.Kblock k) e le m) E0
        (.State f .Sskip k e le m)
  | step_skip_call (f k e le m m')
      (hcall : is_call_cont k)
      (hfree : Mem.free_list m (blocks_of_env e) = some m') :
      Step ge (.State f .Sskip k e le m) E0
        (.Returnstate .Vundef k m')
  | step_set (f id rhs k e le m v)
      (heval : EvalExpr ge e le m rhs v) :
      Step ge (.State f (.Sset id rhs) k e le m) E0
        (.State f .Sskip k e (PTree.set id v le) m)
  | step_store (f chunk addr rhs k e le m vaddr v m')
      (haddr : EvalExpr ge e le m addr vaddr)
      (hrhs : EvalExpr ge e le m rhs v)
      (hstore : Mem.storev chunk m vaddr v = some m') :
      Step ge (.State f (.Sstore chunk addr rhs) k e le m) E0
        (.State f .Sskip k e le m')
  | step_call (f dst sg fn args k e le m vf vargs fd)
      (hfn : EvalExpr ge e le m fn vf)
      (hargs : EvalExprList ge e le m args vargs)
      (hfind : Genv.find_funct ge vf = some fd)
      (hsig : funsig fd = sg) :
      Step ge (.State f (.Scall dst sg fn args) k e le m) E0
        (.Callstate fd vargs (.Kcall dst f e le k) m)
  | step_builtin (f dst ef args k e le m vargs t vres m')
      (hargs : EvalExprList ge e le m args vargs)
      (hext : external_call ef (Genv.to_senv ge) vargs m t vres m') :
      Step ge (.State f (.Sbuiltin dst ef args) k e le m) t
        (.State f .Sskip k e (Cminor.set_optvar dst vres le) m')
  | step_seq (f first second k e le m) :
      Step ge (.State f (.Sseq first second) k e le m) E0
        (.State f first (.Kseq second k) e le m)
  | step_ifthenelse (f cond ifso ifnot k e le m v b)
      (heval : EvalExpr ge e le m cond v)
      (hbool : Val.bool_of_val v b) :
      Step ge (.State f (.Sifthenelse cond ifso ifnot) k e le m) E0
        (.State f (if b then ifso else ifnot) k e le m)
  | step_loop (f body k e le m) :
      Step ge (.State f (.Sloop body) k e le m) E0
        (.State f body (.Kseq (.Sloop body) k) e le m)
  | step_block (f body k e le m) :
      Step ge (.State f (.Sblock body) k e le m) E0
        (.State f body (.Kblock k) e le m)
  | step_exit_seq (f depth s k e le m) :
      Step ge (.State f (.Sexit depth) (.Kseq s k) e le m) E0
        (.State f (.Sexit depth) k e le m)
  | step_exit_block_0 (f k e le m) :
      Step ge (.State f (.Sexit 0) (.Kblock k) e le m) E0
        (.State f .Sskip k e le m)
  | step_exit_block_succ (f depth k e le m) :
      Step ge (.State f (.Sexit (depth + 1)) (.Kblock k) e le m) E0
        (.State f (.Sexit depth) k e le m)
  | step_switch (f isLong arg cases k e le m v n)
      (heval : EvalExpr ge e le m arg v)
      (harg : switch_argument isLong v n) :
      Step ge (.State f (.Sswitch isLong arg cases) k e le m) E0
        (.State f (seq_of_lbl_stmt (select_switch n cases)) k e le m)
  | step_return_0 (f k e le m m')
      (hfree : Mem.free_list m (blocks_of_env e) = some m') :
      Step ge (.State f (.Sreturn none) k e le m) E0
        (.Returnstate .Vundef (call_cont k) m')
  | step_return_1 (f arg k e le m v m')
      (heval : EvalExpr ge e le m arg v)
      (hfree : Mem.free_list m (blocks_of_env e) = some m') :
      Step ge (.State f (.Sreturn (some arg)) k e le m) E0
        (.Returnstate v (call_cont k) m')
  | step_label (f lbl body k e le m) :
      Step ge (.State f (.Slabel lbl body) k e le m) E0
        (.State f body k e le m)
  | step_goto (f lbl k e le m body k')
      (hfind : find_label lbl f.fn_body (call_cont k) = some (body, k')) :
      Step ge (.State f (.Sgoto lbl) k e le m) E0
        (.State f body k' e le m)
  | step_internal_function (f vargs k m m₁ e le)
      (hargs : Val.has_argtype_list vargs f.fn_sig.sig_args)
      (hvars : ListNorepet (f.fn_vars.map Prod.fst))
      (hparams : ListNorepet f.fn_params)
      (hdisjoint : ListDisjoint f.fn_params f.fn_temps)
      (halloc : AllocVariables empty_env m f.fn_vars e m₁)
      (hbind : bind_parameters f.fn_params vargs
        (create_undef_temps f.fn_temps) = some le) :
      Step ge (.Callstate (.Internal f) vargs k m) E0
        (.State f f.fn_body k e le m₁)
  | step_external_function (ef vargs k m t vres m')
      (hext : external_call ef (Genv.to_senv ge) vargs m t vres m') :
      Step ge (.Callstate (.External ef) vargs k m) t
        (.Returnstate vres k m')
  | step_return (v dst f e le k m) :
      Step ge (.Returnstate v (.Kcall dst f e le k) m) E0
        (.State f .Sskip k e (Cminor.set_optvar dst v le) m)

/-! ## Whole-program semantics -/

/-- `Csharpminor.initial_state`. -/
inductive InitialState (p : program) : State → Prop where
  | initial_state_intro (b f m₀)
      (hmem : Genv.init_mem p = some m₀)
      (hsymbol : Genv.find_symbol (Genv.globalenv p) p.prog_main = some b)
      (hfun : Genv.find_funct_ptr (Genv.globalenv p) b = some f)
      (hsig : funsig f = signature_main) :
      InitialState p (.Callstate f [] .Kstop m₀)

/-- `Csharpminor.final_state`. -/
inductive FinalState : State → Int32 → Prop where
  | final_state_intro (result : Int32) (m : Mem) :
      FinalState (.Returnstate (.Vint result) .Kstop m) result

/-- `Csharpminor.semantics`. -/
def semantics [ExternalCalls] (p : program) : Smallstep.Semantics :=
  Smallstep.Semantics.ofGenv Step (InitialState p) FinalState
    (Genv.globalenv p)

end Csharpminor
end LCC
