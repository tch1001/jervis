/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Cminor.v`.

  Cminor is CompCert's low-level structured imperative language.  This file
  defines its syntax, run-time configurations, expression evaluators, and
  operational semantics.
-/
import LCC.Common.Smallstep
import LCC.Common.Switch

namespace LCC
namespace Cminor

/-! ## Abstract syntax -/

/-- `Cminor.constant`. -/
inductive Constant : Type where
  | Ointconst (n : Int32)
  | Ofloatconst (n : Float)
  | Osingleconst (n : Float32')
  | Olongconst (n : Int64)
  | Oaddrsymbol (id : Ident) (ofs : Ptrofs)
  | Oaddrstack (ofs : Ptrofs)

/-- `Cminor.unary_operation`. -/
inductive UnaryOperation : Type where
  | Ocast8unsigned | Ocast8signed
  | Ocast16unsigned | Ocast16signed
  | Onegint | Onotint
  | Onegf | Oabsf | Onegfs | Oabsfs
  | Osingleoffloat | Ofloatofsingle
  | Ointoffloat | Ointuoffloat | Ofloatofint | Ofloatofintu
  | Ointofsingle | Ointuofsingle | Osingleofint | Osingleofintu
  | Onegl | Onotl | Ointoflong | Olongofint | Olongofintu
  | Olongoffloat | Olonguoffloat | Ofloatoflong | Ofloatoflongu
  | Olongofsingle | Olonguofsingle | Osingleoflong | Osingleoflongu
  deriving DecidableEq, Repr

/-- `Cminor.binary_operation`. -/
inductive BinaryOperation : Type where
  | Oadd | Osub | Omul | Odiv | Odivu | Omod | Omodu
  | Oand | Oor | Oxor | Oshl | Oshr | Oshru
  | Oaddf | Osubf | Omulf | Odivf
  | Oaddfs | Osubfs | Omulfs | Odivfs
  | Oaddl | Osubl | Omull | Odivl | Odivlu | Omodl | Omodlu
  | Oandl | Oorl | Oxorl | Oshll | Oshrl | Oshrlu
  | Ocmp (c : Comparison)
  | Ocmpu (c : Comparison)
  | Ocmpf (c : Comparison)
  | Ocmpfs (c : Comparison)
  | Ocmpl (c : Comparison)
  | Ocmplu (c : Comparison)
  deriving DecidableEq, Repr

/-- `Cminor.expr`. -/
inductive Expr : Type where
  | Evar (id : Ident)
  | Econst (c : Constant)
  | Eunop (op : UnaryOperation) (arg : Expr)
  | Ebinop (op : BinaryOperation) (arg₁ arg₂ : Expr)
  | Eload (chunk : MemoryChunk) (addr : Expr)

/-- `Cminor.label`. -/
abbrev Label := Ident

/-- `Cminor.stmt`. -/
inductive Stmt : Type where
  | Sskip
  | Sassign (id : Ident) (rhs : Expr)
  | Sstore (chunk : MemoryChunk) (addr rhs : Expr)
  | Scall (dst : Option Ident) (sg : Signature) (fn : Expr) (args : List Expr)
  | Stailcall (sg : Signature) (fn : Expr) (args : List Expr)
  | Sbuiltin (dst : Option Ident) (ef : ExternalFunction) (args : List Expr)
  | Sseq (first second : Stmt)
  | Sifthenelse (cond : Expr) (ifso ifnot : Stmt)
  | Sloop (body : Stmt)
  | Sblock (body : Stmt)
  | Sexit (depth : Nat)
  | Sswitch (isLong : Bool) (arg : Expr) (cases : List (Int × Nat))
      (default : Nat)
  | Sreturn (result : Option Expr)
  | Slabel (lbl : Label) (body : Stmt)
  | Sgoto (lbl : Label)

/-- `Cminor.function`. -/
structure Function : Type where
  fn_sig : Signature
  fn_params : List Ident
  fn_vars : List Ident
  fn_stackspace : Int
  fn_body : Stmt

/-- `Cminor.fundef`. -/
abbrev fundef := Fundef Function

/-- `Cminor.program`. -/
abbrev program := Program fundef Unit

/-- `Cminor.funsig`. -/
def funsig : fundef → Signature
  | .Internal f => f.fn_sig
  | .External ef => ef_sig ef

/-! ## Environments and run-time states -/

/-- `Cminor.genv`. -/
abbrev genv := Genv.T fundef Unit

/-- `Cminor.env`. -/
abbrev env := PTree.t Val

/-- `Cminor.set_params`. -/
def set_params (values : List Val) : List Ident → env
  | [] => PTree.empty Val
  | id :: ids =>
      match values with
      | [] => PTree.set id .Vundef (set_params [] ids)
      | v :: values' => PTree.set id v (set_params values' ids)

/-- `Cminor.set_locals`. -/
def set_locals : List Ident → env → env
  | [], e => e
  | id :: ids, e => PTree.set id .Vundef (set_locals ids e)

/-- `Cminor.set_optvar`. -/
def set_optvar (dst : Option Ident) (v : Val) (e : env) : env :=
  match dst with
  | none => e
  | some id => PTree.set id v e

/-- `Cminor.cont`. -/
inductive Cont : Type where
  | Kstop
  | Kseq (s : Stmt) (k : Cont)
  | Kblock (k : Cont)
  | Kcall (dst : Option Ident) (f : Function) (sp : Val) (e : env) (k : Cont)

/-- `Cminor.state`. -/
inductive State : Type where
  | State (f : Function) (s : Stmt) (k : Cont) (sp : Val) (e : env) (m : Mem)
  | Callstate (f : fundef) (args : List Val) (k : Cont) (m : Mem)
  | Returnstate (v : Val) (k : Cont) (m : Mem)

/-! ## Expression evaluation -/

/-- `Cminor.eval_constant`. -/
def eval_constant (ge : genv) (sp : Val) : Constant → Option Val
  | .Ointconst n => some (.Vint n)
  | .Ofloatconst n => some (.Vfloat n)
  | .Osingleconst n => some (.Vsingle n)
  | .Olongconst n => some (.Vlong n)
  | .Oaddrsymbol id ofs => some (Genv.symbol_address ge id ofs)
  | .Oaddrstack ofs => some (Val.offset_ptr sp ofs)

/-- `Cminor.eval_unop`. -/
def eval_unop : UnaryOperation → Val → Option Val
  | .Ocast8unsigned, arg => some (Val.zero_ext 8 arg)
  | .Ocast8signed, arg => some (Val.sign_ext 8 arg)
  | .Ocast16unsigned, arg => some (Val.zero_ext 16 arg)
  | .Ocast16signed, arg => some (Val.sign_ext 16 arg)
  | .Onegint, arg => some (Val.negint arg)
  | .Onotint, arg => some (Val.notint arg)
  | .Onegf, arg => some (Val.negf arg)
  | .Oabsf, arg => some (Val.absf arg)
  | .Onegfs, arg => some (Val.negfs arg)
  | .Oabsfs, arg => some (Val.absfs arg)
  | .Osingleoffloat, arg => some (Val.singleoffloat arg)
  | .Ofloatofsingle, arg => some (Val.floatofsingle arg)
  | .Ointoffloat, arg => Val.intoffloat arg
  | .Ointuoffloat, arg => Val.intuoffloat arg
  | .Ofloatofint, arg => Val.floatofint arg
  | .Ofloatofintu, arg => Val.floatofintu arg
  | .Ointofsingle, arg => Val.intofsingle arg
  | .Ointuofsingle, arg => Val.intuofsingle arg
  | .Osingleofint, arg => Val.singleofint arg
  | .Osingleofintu, arg => Val.singleofintu arg
  | .Onegl, arg => some (Val.negl arg)
  | .Onotl, arg => some (Val.notl arg)
  | .Ointoflong, arg => some (Val.loword arg)
  | .Olongofint, arg => some (Val.longofint arg)
  | .Olongofintu, arg => some (Val.longofintu arg)
  | .Olongoffloat, arg => Val.longoffloat arg
  | .Olonguoffloat, arg => Val.longuoffloat arg
  | .Ofloatoflong, arg => Val.floatoflong arg
  | .Ofloatoflongu, arg => Val.floatoflongu arg
  | .Olongofsingle, arg => Val.longofsingle arg
  | .Olonguofsingle, arg => Val.longuofsingle arg
  | .Osingleoflong, arg => Val.singleoflong arg
  | .Osingleoflongu, arg => Val.singleoflongu arg

/-- `Cminor.eval_binop`. -/
def eval_binop (op : BinaryOperation) (arg₁ arg₂ : Val) (m : Mem) : Option Val :=
  match op with
  | .Oadd => some (Val.add arg₁ arg₂)
  | .Osub => some (Val.sub arg₁ arg₂)
  | .Omul => some (Val.mul arg₁ arg₂)
  | .Odiv => Val.divs arg₁ arg₂
  | .Odivu => Val.divu arg₁ arg₂
  | .Omod => Val.mods arg₁ arg₂
  | .Omodu => Val.modu arg₁ arg₂
  | .Oand => some (Val.and arg₁ arg₂)
  | .Oor => some (Val.or arg₁ arg₂)
  | .Oxor => some (Val.xor arg₁ arg₂)
  | .Oshl => some (Val.shl arg₁ arg₂)
  | .Oshr => some (Val.shr arg₁ arg₂)
  | .Oshru => some (Val.shru arg₁ arg₂)
  | .Oaddf => some (Val.addf arg₁ arg₂)
  | .Osubf => some (Val.subf arg₁ arg₂)
  | .Omulf => some (Val.mulf arg₁ arg₂)
  | .Odivf => some (Val.divf arg₁ arg₂)
  | .Oaddfs => some (Val.addfs arg₁ arg₂)
  | .Osubfs => some (Val.subfs arg₁ arg₂)
  | .Omulfs => some (Val.mulfs arg₁ arg₂)
  | .Odivfs => some (Val.divfs arg₁ arg₂)
  | .Oaddl => some (Val.addl arg₁ arg₂)
  | .Osubl => some (Val.subl arg₁ arg₂)
  | .Omull => some (Val.mull arg₁ arg₂)
  | .Odivl => Val.divls arg₁ arg₂
  | .Odivlu => Val.divlu arg₁ arg₂
  | .Omodl => Val.modls arg₁ arg₂
  | .Omodlu => Val.modlu arg₁ arg₂
  | .Oandl => some (Val.andl arg₁ arg₂)
  | .Oorl => some (Val.orl arg₁ arg₂)
  | .Oxorl => some (Val.xorl arg₁ arg₂)
  | .Oshll => some (Val.shll arg₁ arg₂)
  | .Oshrl => some (Val.shrl arg₁ arg₂)
  | .Oshrlu => some (Val.shrlu arg₁ arg₂)
  | .Ocmp c => some (Val.cmp c arg₁ arg₂)
  | .Ocmpu c => some (Val.cmpu (Mem.valid_pointer m) c arg₁ arg₂)
  | .Ocmpf c => some (Val.cmpf c arg₁ arg₂)
  | .Ocmpfs c => some (Val.cmpfs c arg₁ arg₂)
  | .Ocmpl c => Val.cmpl c arg₁ arg₂
  | .Ocmplu c => Val.cmplu (Mem.valid_pointer m) c arg₁ arg₂

/-- `Cminor.eval_expr`: relational evaluation of an expression. -/
inductive EvalExpr (ge : genv) (sp : Val) (e : env) (m : Mem) :
    Expr → Val → Prop where
  | eval_Evar {id v} :
      PTree.get id e = some v →
      EvalExpr ge sp e m (.Evar id) v
  | eval_Econst {cst v} :
      eval_constant ge sp cst = some v →
      EvalExpr ge sp e m (.Econst cst) v
  | eval_Eunop {op arg v₁ v} :
      EvalExpr ge sp e m arg v₁ →
      eval_unop op v₁ = some v →
      EvalExpr ge sp e m (.Eunop op arg) v
  | eval_Ebinop {op arg₁ arg₂ v₁ v₂ v} :
      EvalExpr ge sp e m arg₁ v₁ →
      EvalExpr ge sp e m arg₂ v₂ →
      eval_binop op v₁ v₂ m = some v →
      EvalExpr ge sp e m (.Ebinop op arg₁ arg₂) v
  | eval_Eload {chunk addr vaddr v} :
      EvalExpr ge sp e m addr vaddr →
      Mem.loadv chunk m vaddr = some v →
      EvalExpr ge sp e m (.Eload chunk addr) v

/-- `Cminor.eval_exprlist`: relational evaluation of expression lists. -/
inductive EvalExprList (ge : genv) (sp : Val) (e : env) (m : Mem) :
    List Expr → List Val → Prop where
  | eval_Enil : EvalExprList ge sp e m [] []
  | eval_Econs {arg args v values} :
      EvalExpr ge sp e m arg v →
      EvalExprList ge sp e m args values →
      EvalExprList ge sp e m (arg :: args) (v :: values)

/-- `Cminor.eval_expr_determ`. -/
theorem eval_expr_determ {ge : genv} {sp : Val} {e : env} {m : Mem}
    {arg : Expr} {v : Val} (h : EvalExpr ge sp e m arg v) :
    ∀ v', EvalExpr ge sp e m arg v' → v' = v := by
  induction h with
  | eval_Evar hget =>
      intro v' h'
      cases h' with
      | eval_Evar hget' => exact Option.some.inj (hget'.symm.trans hget)
  | eval_Econst hcst =>
      intro v' h'
      cases h' with
      | eval_Econst hcst' => exact Option.some.inj (hcst'.symm.trans hcst)
  | eval_Eunop _ hop ih =>
      intro v' h'
      cases h' with
      | eval_Eunop harg' hop' =>
          rw [ih _ harg'] at hop'
          exact Option.some.inj (hop'.symm.trans hop)
  | eval_Ebinop _ _ hop ih₁ ih₂ =>
      intro v' h'
      cases h' with
      | eval_Ebinop harg₁' harg₂' hop' =>
          rw [ih₁ _ harg₁', ih₂ _ harg₂'] at hop'
          exact Option.some.inj (hop'.symm.trans hop)
  | eval_Eload _ hload ih =>
      intro v' h'
      cases h' with
      | eval_Eload haddr' hload' =>
          rw [ih _ haddr'] at hload'
          exact Option.some.inj (hload'.symm.trans hload)

/-- `Cminor.eval_exprlist_determ`. -/
theorem eval_exprlist_determ {ge : genv} {sp : Val} {e : env} {m : Mem}
    {args : List Expr} {values : List Val}
    (h : EvalExprList ge sp e m args values) :
    ∀ values', EvalExprList ge sp e m args values' → values' = values := by
  induction h with
  | eval_Enil =>
      intro values' h'
      cases h'
      rfl
  | eval_Econs harg hargs ih =>
      intro values' h'
      cases h' with
      | eval_Econs harg' hargs' =>
          rw [eval_expr_determ harg _ harg', ih _ hargs']

/-! ## Continuation operations -/

/-- `Cminor.call_cont`. -/
def call_cont : Cont → Cont
  | .Kseq _ k => call_cont k
  | .Kblock k => call_cont k
  | k => k

/-- `Cminor.is_call_cont`. -/
def is_call_cont : Cont → Prop
  | .Kstop => True
  | .Kcall _ _ _ _ _ => True
  | _ => False

/-- `Cminor.find_label`. -/
def find_label (lbl : Label) : Stmt → Cont → Option (Stmt × Cont)
  | .Sseq s₁ s₂, k =>
      match find_label lbl s₁ (.Kseq s₂ k) with
      | some sk => some sk
      | none => find_label lbl s₂ k
  | .Sifthenelse _ s₁ s₂, k =>
      match find_label lbl s₁ k with
      | some sk => some sk
      | none => find_label lbl s₂ k
  | .Sloop body, k => find_label lbl body (.Kseq (.Sloop body) k)
  | .Sblock body, k => find_label lbl body (.Kblock k)
  | .Slabel lbl' body, k =>
      if lbl = lbl' then some (body, k) else find_label lbl body k
  | _, _ => none

/-! ## Small-step operational semantics -/

/-- `Cminor.step`. -/
inductive Step [ExternalCalls] (ge : genv) : State → Trace → State → Prop where
  | step_skip_seq (f s k sp e m) :
      Step ge (.State f .Sskip (.Kseq s k) sp e m) E0
        (.State f s k sp e m)
  | step_skip_block (f k sp e m) :
      Step ge (.State f .Sskip (.Kblock k) sp e m) E0
        (.State f .Sskip k sp e m)
  | step_skip_call (f k stackBlock e m m')
      (hcall : is_call_cont k)
      (hfree : Mem.free m stackBlock 0 f.fn_stackspace = some m') :
      Step ge (.State f .Sskip k (.Vptr stackBlock POfs.zero) e m) E0
        (.Returnstate .Vundef k m')
  | step_assign (f id rhs k sp e m v)
      (heval : EvalExpr ge sp e m rhs v) :
      Step ge (.State f (.Sassign id rhs) k sp e m) E0
        (.State f .Sskip k sp (PTree.set id v e) m)
  | step_store (f chunk addr rhs k sp e m vaddr v m')
      (haddr : EvalExpr ge sp e m addr vaddr)
      (hrhs : EvalExpr ge sp e m rhs v)
      (hstore : Mem.storev chunk m vaddr v = some m') :
      Step ge (.State f (.Sstore chunk addr rhs) k sp e m) E0
        (.State f .Sskip k sp e m')
  | step_call (f dst sg fn args k sp e m vf vargs fd)
      (hfn : EvalExpr ge sp e m fn vf)
      (hargs : EvalExprList ge sp e m args vargs)
      (hfind : Genv.find_funct ge vf = some fd)
      (hsig : funsig fd = sg) :
      Step ge (.State f (.Scall dst sg fn args) k sp e m) E0
        (.Callstate fd vargs (.Kcall dst f sp e k) m)
  | step_tailcall (f sg fn args k stackBlock e m vf vargs fd m')
      (hfn : EvalExpr ge (.Vptr stackBlock POfs.zero) e m fn vf)
      (hargs : EvalExprList ge (.Vptr stackBlock POfs.zero) e m args vargs)
      (hfind : Genv.find_funct ge vf = some fd)
      (hsig : funsig fd = sg)
      (hfree : Mem.free m stackBlock 0 f.fn_stackspace = some m') :
      Step ge
        (.State f (.Stailcall sg fn args) k
          (.Vptr stackBlock POfs.zero) e m)
        E0 (.Callstate fd vargs (call_cont k) m')
  | step_builtin (f dst ef args k sp e m vargs t vres m')
      (hargs : EvalExprList ge sp e m args vargs)
      (hext : external_call ef (Genv.to_senv ge) vargs m t vres m') :
      Step ge (.State f (.Sbuiltin dst ef args) k sp e m) t
        (.State f .Sskip k sp (set_optvar dst vres e) m')
  | step_seq (f first second k sp e m) :
      Step ge (.State f (.Sseq first second) k sp e m) E0
        (.State f first (.Kseq second k) sp e m)
  | step_ifthenelse (f cond ifso ifnot k sp e m v b)
      (heval : EvalExpr ge sp e m cond v)
      (hbool : Val.bool_of_val v b) :
      Step ge (.State f (.Sifthenelse cond ifso ifnot) k sp e m) E0
        (.State f (if b then ifso else ifnot) k sp e m)
  | step_loop (f body k sp e m) :
      Step ge (.State f (.Sloop body) k sp e m) E0
        (.State f body (.Kseq (.Sloop body) k) sp e m)
  | step_block (f body k sp e m) :
      Step ge (.State f (.Sblock body) k sp e m) E0
        (.State f body (.Kblock k) sp e m)
  | step_exit_seq (f depth s k sp e m) :
      Step ge (.State f (.Sexit depth) (.Kseq s k) sp e m) E0
        (.State f (.Sexit depth) k sp e m)
  | step_exit_block_0 (f k sp e m) :
      Step ge (.State f (.Sexit 0) (.Kblock k) sp e m) E0
        (.State f .Sskip k sp e m)
  | step_exit_block_succ (f depth k sp e m) :
      Step ge (.State f (.Sexit (depth + 1)) (.Kblock k) sp e m) E0
        (.State f (.Sexit depth) k sp e m)
  | step_switch (f isLong arg cases default k sp e m v n)
      (heval : EvalExpr ge sp e m arg v)
      (harg : switch_argument isLong v n) :
      Step ge (.State f (.Sswitch isLong arg cases default) k sp e m) E0
        (.State f (.Sexit (switch_target n default cases)) k sp e m)
  | step_return_0 (f k stackBlock e m m')
      (hfree : Mem.free m stackBlock 0 f.fn_stackspace = some m') :
      Step ge
        (.State f (.Sreturn none) k (.Vptr stackBlock POfs.zero) e m) E0
        (.Returnstate .Vundef (call_cont k) m')
  | step_return_1 (f arg k stackBlock e m v m')
      (heval : EvalExpr ge (.Vptr stackBlock POfs.zero) e m arg v)
      (hfree : Mem.free m stackBlock 0 f.fn_stackspace = some m') :
      Step ge
        (.State f (.Sreturn (some arg)) k (.Vptr stackBlock POfs.zero) e m) E0
        (.Returnstate v (call_cont k) m')
  | step_label (f lbl body k sp e m) :
      Step ge (.State f (.Slabel lbl body) k sp e m) E0
        (.State f body k sp e m)
  | step_goto (f lbl k sp e m body k')
      (hfind : find_label lbl f.fn_body (call_cont k) = some (body, k')) :
      Step ge (.State f (.Sgoto lbl) k sp e m) E0
        (.State f body k' sp e m)
  | step_internal_function (f vargs k m m' stackBlock e)
      (hargs : Val.has_argtype_list vargs f.fn_sig.sig_args)
      (halloc : Mem.alloc m 0 f.fn_stackspace = (m', stackBlock))
      (henv : set_locals f.fn_vars (set_params vargs f.fn_params) = e) :
      Step ge (.Callstate (.Internal f) vargs k m) E0
        (.State f f.fn_body k (.Vptr stackBlock POfs.zero) e m')
  | step_external_function (ef vargs k m t vres m')
      (hext : external_call ef (Genv.to_senv ge) vargs m t vres m') :
      Step ge (.Callstate (.External ef) vargs k m) t
        (.Returnstate vres k m')
  | step_return (v dst f sp e k m) :
      Step ge (.Returnstate v (.Kcall dst f sp e k) m) E0
        (.State f .Sskip k sp (set_optvar dst v e) m)

/-! ## Whole-program semantics -/

/-- `Cminor.initial_state`. -/
inductive InitialState (p : program) : State → Prop where
  | initial_state_intro (b f m₀)
      (hmem : Genv.init_mem p = some m₀)
      (hsymbol : Genv.find_symbol (Genv.globalenv p) p.prog_main = some b)
      (hfun : Genv.find_funct_ptr (Genv.globalenv p) b = some f)
      (hsig : funsig f = signature_main) :
      InitialState p (.Callstate f [] .Kstop m₀)

/-- `Cminor.final_state`. -/
inductive FinalState : State → Int32 → Prop where
  | final_state_intro (r m) :
      FinalState (.Returnstate (.Vint r) .Kstop m) r

/-- The small-step semantics of a complete Cminor program. -/
def semantics [ExternalCalls] (p : program) : Smallstep.Semantics :=
  Smallstep.Semantics.ofGenv Step (InitialState p) FinalState
    (Genv.globalenv p)

/-- `Cminor.semantics_receptive`. -/
theorem semantics_receptive [ExternalCalls] (p : program) :
    Smallstep.Receptive (semantics p) := by
  constructor
  · intro s t₁ s₁ t₂ hstep hmatch
    change Step (Genv.globalenv p) s t₁ s₁ at hstep
    change MatchTraces (Genv.to_senv (Genv.globalenv p)) t₁ t₂ at hmatch
    have silent (ht : t₁ = E0) :
        ∃ s₂, Step (Genv.globalenv p) s t₂ s₂ := by
      subst t₁
      cases hmatch
      exact ⟨s₁, hstep⟩
    cases hstep with
    | step_builtin f dst ef args k sp e m vargs t vres m' hargs hext =>
        obtain ⟨vres₂, m₂, hext₂⟩ :=
          external_call_receptive ef _ _ _ _ _ _ _ hext hmatch
        exact ⟨.State f .Sskip k sp (set_optvar dst vres₂ e) m₂,
          .step_builtin f dst ef args k sp e m vargs t₂ vres₂ m₂
            hargs hext₂⟩
    | step_external_function ef vargs k m t vres m' hext =>
        obtain ⟨vres₂, m₂, hext₂⟩ :=
          external_call_receptive ef _ _ _ _ _ _ _ hext hmatch
        exact ⟨.Returnstate vres₂ k m₂,
          .step_external_function ef vargs k m t₂ vres₂ m₂ hext₂⟩
    | _ => exact silent rfl
  · intro s t s' hstep
    change Step (Genv.globalenv p) s t s' at hstep
    cases hstep with
    | step_builtin _ _ ef _ _ _ _ m _ t vres m' _ hext =>
        exact external_call_trace_length ef _ _ m t vres m' hext
    | step_external_function ef vargs _ m t vres m' hext =>
        exact external_call_trace_length ef _ vargs m t vres m' hext
    | _ => simp [E0]

private theorem bool_of_val_determ {v : Val} {b₁ b₂ : Bool}
    (h₁ : Val.bool_of_val v b₁) (h₂ : Val.bool_of_val v b₂) : b₁ = b₂ := by
  cases h₁
  cases h₂
  rfl

private theorem switch_argument_determ {isLong : Bool} {v : Val} {n₁ n₂ : Int}
    (h₁ : switch_argument isLong v n₁)
    (h₂ : switch_argument isLong v n₂) : n₁ = n₂ := by
  cases h₁ <;> cases h₂ <;> rfl

/-- `Cminor.semantics_determinate`. -/
theorem semantics_determinate [ExternalCalls] (p : program) :
    Smallstep.Determinate (semantics p) := by
  constructor
  · change ∀ (s : State) (t₁ : Trace) (s₁ : State)
        (t₂ : Trace) (s₂ : State),
      Step (Genv.globalenv p) s t₁ s₁ →
      Step (Genv.globalenv p) s t₂ s₂ →
      MatchTraces (Genv.to_senv (Genv.globalenv p)) t₁ t₂ ∧
        (t₁ = t₂ → s₁ = s₂)
    intro s t₁ s₁ t₂ s₂ h₁ h₂
    cases h₁ <;> cases h₂ <;>
      simp_all [E0, is_call_cont] <;>
      try exact .match_traces_E0
    case step_assign.step_assign =>
      rename_i f id rhs k sp e m v₁ heval₁ v₂ heval₂
      have hv : v₁ = v₂ := (eval_expr_determ heval₁ _ heval₂).symm
      subst v₂
      exact ⟨.match_traces_E0, rfl⟩
    case step_store.step_store =>
      rename_i f chunk addr rhs k sp e m vaddr₁ v₁ m₁ haddr₁ hrhs₁ hstore₁
        vaddr₂ v₂ m₂ hstore₂ haddr₂ hrhs₂
      have ha : vaddr₁ = vaddr₂ :=
        (eval_expr_determ haddr₁ _ haddr₂).symm
      have hv : v₁ = v₂ := (eval_expr_determ hrhs₁ _ hrhs₂).symm
      subst vaddr₂
      subst v₂
      exact ⟨.match_traces_E0, Option.some.inj (hstore₁.symm.trans hstore₂)⟩
    case step_call.step_call =>
      rename_i f dst sg fn args k sp e m vf₁ vargs₁ fd₁ hfn₁ hargs₁ hfind₁ hsig₁
        vf₂ vargs₂ fd₂ hfind₂ hsig₂ hfn₂ hargs₂
      have hvf : vf₁ = vf₂ := (eval_expr_determ hfn₁ _ hfn₂).symm
      have hvs : vargs₁ = vargs₂ :=
        (eval_exprlist_determ hargs₁ _ hargs₂).symm
      subst vf₂
      subst vargs₂
      have hfd : fd₁ = fd₂ := Option.some.inj (hfind₁.symm.trans hfind₂)
      exact ⟨.match_traces_E0, hfd, rfl⟩
    case step_tailcall.step_tailcall =>
      rename_i f sg fn args k stackBlock e m vf₁ vargs₁ fd₁ m₁
        hfn₁ hargs₁ hfind₁ hsig₁ vf₂ vargs₂ fd₂ m₂ hfreeEq
        hfind₂ hsig₂ hfree hfn₂ hargs₂
      have hvf : vf₁ = vf₂ := (eval_expr_determ hfn₁ _ hfn₂).symm
      have hvs : vargs₁ = vargs₂ :=
        (eval_exprlist_determ hargs₁ _ hargs₂).symm
      subst vf₂
      subst vargs₂
      have hfd : fd₁ = fd₂ := Option.some.inj (hfind₁.symm.trans hfind₂)
      exact ⟨.match_traces_E0, hfd, rfl⟩
    case step_builtin.step_builtin =>
      rename_i f dst ef args k sp e m vargs₁ vres₁ m₁ hargs₁ hext₁
        vargs₂ vres₂ m₂ hargs₂ hext₂
      have hvs : vargs₁ = vargs₂ :=
        (eval_exprlist_determ hargs₁ _ hargs₂).symm
      subst vargs₂
      obtain ⟨hmatch, hresult⟩ :=
        external_call_determ ef _ vargs₁ m t₁ vres₁ m₁
          t₂ vres₂ m₂ hext₁ hext₂
      refine ⟨hmatch, fun ht => ?_⟩
      obtain ⟨hv, hm⟩ := hresult ht
      subst vres₂
      exact ⟨rfl, hm⟩
    case step_ifthenelse.step_ifthenelse =>
      rename_i f cond ifso ifnot k sp e m v₁ b₁ heval₁ hbool₁
        v₂ b₂ hbool₂ heval₂
      have hv : v₁ = v₂ := (eval_expr_determ heval₁ _ heval₂).symm
      subst v₂
      have hb : b₁ = b₂ := bool_of_val_determ hbool₁ hbool₂
      subst b₂
      exact ⟨.match_traces_E0, rfl⟩
    case step_switch.step_switch =>
      rename_i f isLong arg cases default k sp e m v₁ n₁ heval₁ harg₁
        v₂ n₂ harg₂ heval₂
      have hv : v₁ = v₂ := (eval_expr_determ heval₁ _ heval₂).symm
      subst v₂
      have hn : n₁ = n₂ := switch_argument_determ harg₁ harg₂
      subst n₂
      exact ⟨.match_traces_E0, rfl⟩
    case step_return_1.step_return_1 =>
      rename_i f arg k stackBlock e m v₁ m₁ heval₁ v₂ m₂ hfreeEq
        hfree heval₂
      exact ⟨.match_traces_E0, (eval_expr_determ heval₁ _ heval₂).symm⟩
    case step_external_function.step_external_function =>
      rename_i ef vargs k m vres₁ m₁ hext₁ vres₂ m₂ hext₂
      exact external_call_determ ef _ vargs m t₁ vres₁ m₁
        t₂ vres₂ m₂ hext₁ hext₂
  · intro s t s' hstep
    exact (semantics_receptive p).sr_traces s t s' hstep
  · intro s₁ s₂ h₁ h₂
    cases h₁ with
    | initial_state_intro b₁ f₁ m₁ hm₁ hb₁ hf₁ hs₁ =>
      cases h₂ with
      | initial_state_intro b₂ f₂ m₂ hm₂ hb₂ hf₂ hs₂ =>
        have hm : m₁ = m₂ := Genv.init_mem_determ p hm₁ hm₂
        have hb : b₁ = b₂ := Option.some.inj (hb₁.symm.trans hb₂)
        subst m₂
        subst b₂
        have hf : f₁ = f₂ := Option.some.inj (hf₁.symm.trans hf₂)
        subst f₂
        rfl
  · intro s r hfinal
    intro t s' hstep
    cases hfinal
    cases hstep
  · intro s r₁ r₂ h₁ h₂
    cases h₁
    cases h₂
    rfl

/-! ## Alternate big-step operational semantics -/

/-- `Cminor.outcome`. -/
inductive Outcome : Type where
  | Out_normal
  | Out_exit (depth : Nat)
  | Out_return (value : Option Val)
  | Out_tailcall_return (value : Val)

/-- `Cminor.outcome_block`. -/
def outcome_block : Outcome → Outcome
  | .Out_exit 0 => .Out_normal
  | .Out_exit (n + 1) => .Out_exit n
  | out => out

/-- `Cminor.outcome_result_value`. -/
def outcome_result_value : Outcome → Val → Prop
  | .Out_normal, vres => vres = .Vundef
  | .Out_return none, vres => vres = .Vundef
  | .Out_return (some v), vres => vres = v
  | .Out_tailcall_return v, vres => vres = v
  | .Out_exit _, _ => False

/-- `Cminor.outcome_free_mem`. -/
def outcome_free_mem (out : Outcome) (m : Mem) (sp : Block)
    (size : Int) (m' : Mem) : Prop :=
  match out with
  | .Out_tailcall_return _ => m' = m
  | _ => Mem.free m sp 0 size = some m'

/- The mutually inductive big-step relations `Cminor.eval_funcall` and
    `Cminor.exec_stmt`. -/
mutual

  inductive EvalFuncall [ExternalCalls] (ge : genv) :
      Mem → fundef → List Val → Trace → Mem → Val → Prop where
    | eval_funcall_internal
        (m : Mem) (f : Function) (vargs : List Val) (m₁ : Mem)
        (stackBlock : Block) (e : env) (t : Trace) (e₂ : env)
        (m₂ : Mem) (out : Outcome) (vres : Val) (m₃ : Mem)
        (hargs : Val.has_argtype_list vargs f.fn_sig.sig_args)
        (halloc : Mem.alloc m 0 f.fn_stackspace = (m₁, stackBlock))
        (henv : set_locals f.fn_vars (set_params vargs f.fn_params) = e)
        (hexec : ExecStmt ge f (.Vptr stackBlock POfs.zero) e m₁
          f.fn_body t e₂ m₂ out)
        (hresult : outcome_result_value out vres)
        (hfree : outcome_free_mem out m₂ stackBlock f.fn_stackspace m₃) :
        EvalFuncall ge m (.Internal f) vargs t m₃ vres
    | eval_funcall_external
        (ef : ExternalFunction) (m : Mem) (args : List Val) (t : Trace)
        (res : Val) (m' : Mem)
        (hext : external_call ef (Genv.to_senv ge) args m t res m') :
        EvalFuncall ge m (.External ef) args t m' res

  inductive ExecStmt [ExternalCalls] (ge : genv) :
      Function → Val → env → Mem → Stmt → Trace →
        env → Mem → Outcome → Prop where
    | exec_Sskip (f sp e m) :
        ExecStmt ge f sp e m .Sskip E0 e m .Out_normal
    | exec_Sassign (f sp e m id rhs v)
        (heval : EvalExpr ge sp e m rhs v) :
        ExecStmt ge f sp e m (.Sassign id rhs) E0
          (PTree.set id v e) m .Out_normal
    | exec_Sstore (f sp e m chunk addr rhs vaddr v m')
        (haddr : EvalExpr ge sp e m addr vaddr)
        (hrhs : EvalExpr ge sp e m rhs v)
        (hstore : Mem.storev chunk m vaddr v = some m') :
        ExecStmt ge f sp e m (.Sstore chunk addr rhs) E0 e m' .Out_normal
    | exec_Scall
        (f sp e m dst sg fn args vf vargs fd t m' vres e')
        (hfn : EvalExpr ge sp e m fn vf)
        (hargs : EvalExprList ge sp e m args vargs)
        (hfind : Genv.find_funct ge vf = some fd)
        (hsig : funsig fd = sg)
        (hcall : EvalFuncall ge m fd vargs t m' vres)
        (henv : e' = set_optvar dst vres e) :
        ExecStmt ge f sp e m (.Scall dst sg fn args) t e' m' .Out_normal
    | exec_Sbuiltin
        (f sp e m dst ef args t m' vargs vres e')
        (hargs : EvalExprList ge sp e m args vargs)
        (hext : external_call ef (Genv.to_senv ge) vargs m t vres m')
        (henv : e' = set_optvar dst vres e) :
        ExecStmt ge f sp e m (.Sbuiltin dst ef args) t e' m' .Out_normal
    | exec_Sifthenelse
        (f sp e m cond ifso ifnot v b t e' m' out)
        (heval : EvalExpr ge sp e m cond v)
        (hbool : Val.bool_of_val v b)
        (hexec : ExecStmt ge f sp e m (if b then ifso else ifnot)
          t e' m' out) :
        ExecStmt ge f sp e m (.Sifthenelse cond ifso ifnot) t e' m' out
    | exec_Sseq_continue
        (f sp e m t first t₁ e₁ m₁ second t₂ e₂ m₂ out)
        (hfirst : ExecStmt ge f sp e m first t₁ e₁ m₁ .Out_normal)
        (hsecond : ExecStmt ge f sp e₁ m₁ second t₂ e₂ m₂ out)
        (htrace : t = t₁ ** t₂) :
        ExecStmt ge f sp e m (.Sseq first second) t e₂ m₂ out
    | exec_Sseq_stop
        (f sp e m t first second e₁ m₁ out)
        (hfirst : ExecStmt ge f sp e m first t e₁ m₁ out)
        (hstop : out ≠ .Out_normal) :
        ExecStmt ge f sp e m (.Sseq first second) t e₁ m₁ out
    | exec_Sloop_loop
        (f sp e m body t t₁ e₁ m₁ t₂ e₂ m₂ out)
        (hbody : ExecStmt ge f sp e m body t₁ e₁ m₁ .Out_normal)
        (hloop : ExecStmt ge f sp e₁ m₁ (.Sloop body) t₂ e₂ m₂ out)
        (htrace : t = t₁ ** t₂) :
        ExecStmt ge f sp e m (.Sloop body) t e₂ m₂ out
    | exec_Sloop_stop
        (f sp e m t body e₁ m₁ out)
        (hbody : ExecStmt ge f sp e m body t e₁ m₁ out)
        (hstop : out ≠ .Out_normal) :
        ExecStmt ge f sp e m (.Sloop body) t e₁ m₁ out
    | exec_Sblock
        (f sp e m body t e₁ m₁ out)
        (hbody : ExecStmt ge f sp e m body t e₁ m₁ out) :
        ExecStmt ge f sp e m (.Sblock body) t e₁ m₁ (outcome_block out)
    | exec_Sexit (f sp e m depth) :
        ExecStmt ge f sp e m (.Sexit depth) E0 e m (.Out_exit depth)
    | exec_Sswitch (f sp e m isLong arg cases default v n)
        (heval : EvalExpr ge sp e m arg v)
        (harg : switch_argument isLong v n) :
        ExecStmt ge f sp e m (.Sswitch isLong arg cases default) E0 e m
          (.Out_exit (switch_target n default cases))
    | exec_Sreturn_none (f sp e m) :
        ExecStmt ge f sp e m (.Sreturn none) E0 e m (.Out_return none)
    | exec_Sreturn_some (f sp e m arg v)
        (heval : EvalExpr ge sp e m arg v) :
        ExecStmt ge f sp e m (.Sreturn (some arg)) E0 e m
          (.Out_return (some v))
    | exec_Stailcall
        (f stackBlock e m sg fn args vf vargs fd t m' m'' vres)
        (hfn : EvalExpr ge (.Vptr stackBlock POfs.zero) e m fn vf)
        (hargs : EvalExprList ge (.Vptr stackBlock POfs.zero) e m args vargs)
        (hfind : Genv.find_funct ge vf = some fd)
        (hsig : funsig fd = sg)
        (hfree : Mem.free m stackBlock 0 f.fn_stackspace = some m')
        (hcall : EvalFuncall ge m' fd vargs t m'' vres) :
        ExecStmt ge f (.Vptr stackBlock POfs.zero) e m
          (.Stailcall sg fn args) t e m'' (.Out_tailcall_return vres)

end

/- The mutually coinductive divergent big-step relations
   `Cminor.evalinf_funcall` and `Cminor.execinf_stmt`. -/
set_option linter.unusedVariables false in
mutual

  coinductive EvalinfFuncall [ExternalCalls] (ge : genv) :
      Mem → fundef → List Val → TraceInf → Prop where
    | evalinf_funcall_internal
        (m : Mem) (f : Function) (vargs : List Val) (m₁ : Mem)
        (stackBlock : Block) (e : env) (T : TraceInf)
        (hargs : Val.has_argtype_list vargs f.fn_sig.sig_args)
        (halloc : Mem.alloc m 0 f.fn_stackspace = (m₁, stackBlock))
        (henv : set_locals f.fn_vars (set_params vargs f.fn_params) = e)
        (hexec : ExecinfStmt ge f (.Vptr stackBlock POfs.zero) e m₁
          f.fn_body T) :
        EvalinfFuncall ge m (.Internal f) vargs T

  coinductive ExecinfStmt [ExternalCalls] (ge : genv) :
      Function → Val → env → Mem → Stmt → TraceInf → Prop where
    | execinf_Scall
        (f sp e m dst sg fn args vf vargs fd T)
        (hfn : EvalExpr ge sp e m fn vf)
        (hargs : EvalExprList ge sp e m args vargs)
        (hfind : Genv.find_funct ge vf = some fd)
        (hsig : funsig fd = sg)
        (hcall : EvalinfFuncall ge m fd vargs T) :
        ExecinfStmt ge f sp e m (.Scall dst sg fn args) T
    | execinf_Sifthenelse
        (f sp e m cond ifso ifnot v b T)
        (heval : EvalExpr ge sp e m cond v)
        (hbool : Val.bool_of_val v b)
        (hexec : ExecinfStmt ge f sp e m (if b then ifso else ifnot) T) :
        ExecinfStmt ge f sp e m (.Sifthenelse cond ifso ifnot) T
    | execinf_Sseq_1 (f sp e m T first second)
        (hfirst : ExecinfStmt ge f sp e m first T) :
        ExecinfStmt ge f sp e m (.Sseq first second) T
    | execinf_Sseq_2
        (f sp e m T first t₁ e₁ m₁ second T₂)
        (hfirst : ExecStmt ge f sp e m first t₁ e₁ m₁ .Out_normal)
        (hsecond : ExecinfStmt ge f sp e₁ m₁ second T₂)
        (htrace : T = t₁ *** T₂) :
        ExecinfStmt ge f sp e m (.Sseq first second) T
    | execinf_Sloop_body (f sp e m body T)
        (hbody : ExecinfStmt ge f sp e m body T) :
        ExecinfStmt ge f sp e m (.Sloop body) T
    | execinf_Sloop_loop
        (f sp e m body T t₁ e₁ m₁ T₂)
        (hbody : ExecStmt ge f sp e m body t₁ e₁ m₁ .Out_normal)
        (hloop : ExecinfStmt ge f sp e₁ m₁ (.Sloop body) T₂)
        (htrace : T = t₁ *** T₂) :
        ExecinfStmt ge f sp e m (.Sloop body) T
    | execinf_Sblock (f sp e m body T)
        (hbody : ExecinfStmt ge f sp e m body T) :
        ExecinfStmt ge f sp e m (.Sblock body) T
    | execinf_Stailcall
        (f stackBlock e m sg fn args vf vargs fd m' T)
        (hfn : EvalExpr ge (.Vptr stackBlock POfs.zero) e m fn vf)
        (hargs : EvalExprList ge (.Vptr stackBlock POfs.zero) e m args vargs)
        (hfind : Genv.find_funct ge vf = some fd)
        (hsig : funsig fd = sg)
        (hfree : Mem.free m stackBlock 0 f.fn_stackspace = some m')
        (hcall : EvalinfFuncall ge m' fd vargs T) :
        ExecinfStmt ge f (.Vptr stackBlock POfs.zero) e m
          (.Stailcall sg fn args) T

end

/-! ## Whole-program big-step semantics -/

/-- `Cminor.bigstep_program_terminates`. -/
inductive BigstepProgramTerminates [ExternalCalls] (p : program) :
    Trace → Int32 → Prop where
  | bigstep_program_terminates_intro
      (b : Block) (f : fundef) (m₀ : Mem) (t : Trace) (m : Mem) (r : Int32)
      (hmem : Genv.init_mem p = some m₀)
      (hsymbol : Genv.find_symbol (Genv.globalenv p) p.prog_main = some b)
      (hfun : Genv.find_funct_ptr (Genv.globalenv p) b = some f)
      (hsig : funsig f = signature_main)
      (heval : EvalFuncall (Genv.globalenv p) m₀ f [] t m (.Vint r)) :
      BigstepProgramTerminates p t r

/-- `Cminor.bigstep_program_diverges`. -/
coinductive BigstepProgramDiverges [ExternalCalls] (p : program) :
    TraceInf → Prop where
  | bigstep_program_diverges_intro
      (b : Block) (f : fundef) (m₀ : Mem) (T : TraceInf)
      (hmem : Genv.init_mem p = some m₀)
      (hsymbol : Genv.find_symbol (Genv.globalenv p) p.prog_main = some b)
      (hfun : Genv.find_funct_ptr (Genv.globalenv p) b = some f)
      (hsig : funsig f = signature_main)
      (heval : EvalinfFuncall (Genv.globalenv p) m₀ f [] T) :
      BigstepProgramDiverges p T

/-- The generic big-step package from `Smallstep.v`, kept here until that
    common API is added to `Smallstep.lean`. -/
structure BigstepSemantics : Type where
  terminates : Trace → Int32 → Prop
  diverges : TraceInf → Prop

/-- `Cminor.bigstep_semantics`. -/
def bigstep_semantics [ExternalCalls] (p : program) : BigstepSemantics where
  terminates := BigstepProgramTerminates p
  diverges := BigstepProgramDiverges p

/-- Soundness interface corresponding to `Smallstep.bigstep_sound`. -/
structure BigstepSound (B : BigstepSemantics) (L : Smallstep.Semantics) : Prop where
  terminates_sound : ∀ t r, B.terminates t r →
    ∃ s₁ s₂, L.initial_state s₁ ∧ L.Star s₁ t s₂ ∧
      L.final_state s₂ r
  diverges_sound : ∀ T, B.diverges T →
    ∃ s₁, L.initial_state s₁ ∧ L.Forever s₁ T

/-! ## Relating big-step outcomes to transition states -/

/-- `Cminor.outcome_state_match`. -/
inductive OutcomeStateMatch (ge : genv) (sp : Val) (e : env) (m : Mem)
    (f : Function) (k : Cont) : Outcome → State → Prop where
  | osm_normal :
      OutcomeStateMatch ge sp e m f k .Out_normal
        (.State f .Sskip k sp e m)
  | osm_exit (depth : Nat) :
      OutcomeStateMatch ge sp e m f k (.Out_exit depth)
        (.State f (.Sexit depth) k sp e m)
  | osm_return_none (k' : Cont)
      (hcont : call_cont k' = call_cont k) :
      OutcomeStateMatch ge sp e m f k (.Out_return none)
        (.State f (.Sreturn none) k' sp e m)
  | osm_return_some (k' : Cont) (arg : Expr) (v : Val)
      (hcont : call_cont k' = call_cont k)
      (heval : EvalExpr ge sp e m arg v) :
      OutcomeStateMatch ge sp e m f k (.Out_return (some v))
        (.State f (.Sreturn (some arg)) k' sp e m)
  | osm_tail (v : Val) :
      OutcomeStateMatch ge sp e m f k (.Out_tailcall_return v)
        (.Returnstate v (call_cont k) m)

/-- `Cminor.is_call_cont_call_cont`. -/
theorem is_call_cont_call_cont (k : Cont) : is_call_cont (call_cont k) := by
  induction k with
  | Kstop => trivial
  | Kseq _ _ ih => exact ih
  | Kblock _ ih => exact ih
  | Kcall => trivial

/-- `Cminor.call_cont_is_call_cont`. -/
theorem call_cont_is_call_cont (k : Cont) (h : is_call_cont k) :
    call_cont k = k := by
  cases k <;> simp_all [is_call_cont, call_cont]

private theorem outcome_state_match_return_steps [ExternalCalls]
    {ge : genv} {stackBlock : Block} {e : env} {m : Mem} {f : Function}
    {k : Cont} {out : Outcome} {s : State} {vres : Val} {m' : Mem}
    (hmatch : OutcomeStateMatch ge (.Vptr stackBlock POfs.zero) e m f k out s)
    (hresult : outcome_result_value out vres)
    (hfree : outcome_free_mem out m stackBlock f.fn_stackspace m')
    (hcall : is_call_cont k) :
    Smallstep.Star Step ge s E0 (.Returnstate vres k m') := by
  cases hmatch with
  | osm_normal =>
      simp [outcome_result_value] at hresult
      simp [outcome_free_mem] at hfree
      subst vres
      exact Smallstep.star_one Step (.step_skip_call f k stackBlock e m m'
        hcall hfree)
  | osm_exit depth => simp [outcome_result_value] at hresult
  | osm_return_none k' hcont =>
      simp [outcome_result_value] at hresult
      simp [outcome_free_mem] at hfree
      subst vres
      have hk : call_cont k' = k := hcont.trans (call_cont_is_call_cont k hcall)
      rw [← hk]
      exact Smallstep.star_one Step (.step_return_0 f k' stackBlock e m m' hfree)
  | osm_return_some k' arg v hcont heval =>
      simp [outcome_result_value] at hresult
      simp [outcome_free_mem] at hfree
      subst vres
      have hk : call_cont k' = k := hcont.trans (call_cont_is_call_cont k hcall)
      rw [← hk]
      exact Smallstep.star_one Step
        (.step_return_1 f arg k' stackBlock e m v m' heval hfree)
  | osm_tail v =>
      simp [outcome_result_value] at hresult
      simp [outcome_free_mem] at hfree
      subst vres
      subst m'
      rw [call_cont_is_call_cont k hcall]
      exact .refl _

/-- `Cminor.exec_stmt_steps`. -/
theorem exec_stmt_steps [ExternalCalls] {ge : genv} {f : Function}
      {sp : Val} {e : env} {m : Mem} {stmt : Stmt} {t : Trace}
      {e' : env} {m' : Mem} {out : Outcome}
      (h : ExecStmt ge f sp e m stmt t e' m' out) :
      ∀ k, ∃ s, Smallstep.Star Step ge (.State f stmt k sp e m) t s ∧
        OutcomeStateMatch ge sp e' m' f k out s := by
    induction h using (ExecStmt.rec
      (motive_1 := fun m fd args t m' res _ =>
        ∀ k, is_call_cont k →
          Smallstep.Star Step ge (.Callstate fd args k m) t
            (.Returnstate res k m'))) with
    | eval_funcall_internal m f vargs m₁ stackBlock e t e₂ m₂ out vres m₃
        hargs halloc henv hexec hresult hfree ihexec k hcall =>
        obtain ⟨s, hsteps, hmatch⟩ := ihexec k
        have hentry : Smallstep.Star Step ge
            (.Callstate (.Internal f) vargs k m) E0
            (.State f f.fn_body k (.Vptr stackBlock POfs.zero) e m₁) :=
          Smallstep.star_one Step
            (.step_internal_function f vargs k m m₁ stackBlock e
              hargs halloc henv)
        have hreturn := outcome_state_match_return_steps hmatch hresult hfree hcall
        exact Smallstep.star_trans Step (t := t) hentry
          (Smallstep.star_trans Step (t := t) hsteps hreturn
            (E0_right t).symm) (E0_left t).symm
    | eval_funcall_external ef m args t res m' hext k _ =>
        exact Smallstep.star_one Step
          (.step_external_function ef args k m t res m' hext)
    | exec_Sskip f sp e m =>
        intro k
        exact ⟨.State f .Sskip k sp e m, .refl _, .osm_normal⟩
    | exec_Sassign f sp e m id rhs v heval =>
        intro k
        exact ⟨.State f .Sskip k sp (PTree.set id v e) m,
          Smallstep.star_one Step (.step_assign f id rhs k sp e m v heval),
          .osm_normal⟩
    | exec_Sstore f sp e m chunk addr rhs vaddr v m' haddr hrhs hstore =>
        intro k
        exact ⟨.State f .Sskip k sp e m',
          Smallstep.star_one Step
            (.step_store f chunk addr rhs k sp e m vaddr v m'
              haddr hrhs hstore),
          .osm_normal⟩
    | exec_Scall f sp e m dst sg fn args vf vargs fd t m' vres e'
        hfn hargs hfind hsig hcall henv ihcall =>
        intro k
        subst e'
        have henter : Smallstep.Star Step ge
            (.State f (.Scall dst sg fn args) k sp e m) E0
            (.Callstate fd vargs (.Kcall dst f sp e k) m) :=
          Smallstep.star_one Step
            (.step_call f dst sg fn args k sp e m vf vargs fd
              hfn hargs hfind hsig)
        have hbody := ihcall (.Kcall dst f sp e k) (by trivial)
        have hret : Smallstep.Star Step ge
            (.Returnstate vres (.Kcall dst f sp e k) m') E0
            (.State f .Sskip k sp (set_optvar dst vres e) m') :=
          Smallstep.star_one Step (.step_return vres dst f sp e k m')
        refine ⟨.State f .Sskip k sp (set_optvar dst vres e) m', ?_, .osm_normal⟩
        exact Smallstep.star_trans Step (t := t) henter
          (Smallstep.star_trans Step (t := t) hbody hret
            (E0_right t).symm) (E0_left t).symm
    | exec_Sbuiltin f sp e m dst ef args t m' vargs vres e'
        hargs hext henv =>
        intro k
        subst e'
        exact ⟨.State f .Sskip k sp (set_optvar dst vres e) m',
          Smallstep.star_one Step
            (.step_builtin f dst ef args k sp e m vargs t vres m' hargs hext),
          .osm_normal⟩
    | exec_Sifthenelse f sp e m cond ifso ifnot v b t e' m' out
        heval hbool hexec ihexec =>
        intro k
        obtain ⟨s, hsteps, hmatch⟩ := ihexec k
        have hbranch : Smallstep.Star Step ge
            (.State f (.Sifthenelse cond ifso ifnot) k sp e m) E0
            (.State f (if b then ifso else ifnot) k sp e m) :=
          Smallstep.star_one Step
            (.step_ifthenelse f cond ifso ifnot k sp e m v b heval hbool)
        exact ⟨s, Smallstep.star_trans Step (t := t) hbranch hsteps
          (E0_left t).symm, hmatch⟩
    | exec_Sseq_continue f sp e m t first t₁ e₁ m₁ second t₂ e₂ m₂ out
        hfirst hsecond htrace ihfirst ihsecond =>
        intro k
        obtain ⟨s₁, hsteps₁, hmatch₁⟩ := ihfirst (.Kseq second k)
        cases hmatch₁
        obtain ⟨s₂, hsteps₂, hmatch₂⟩ := ihsecond k
        have hstart := Smallstep.star_one Step
          (.step_seq (ge := ge) f first second k sp e m)
        have hskip := Smallstep.star_one Step
          (.step_skip_seq (ge := ge) f second k sp e₁ m₁)
        refine ⟨s₂, ?_, hmatch₂⟩
        subst t
        have htail := Smallstep.star_trans Step (t := t₂) hskip hsteps₂
          (E0_left t₂).symm
        have hboth := Smallstep.star_trans Step (t := t₁ ** t₂)
          hsteps₁ htail rfl
        exact Smallstep.star_trans Step (t := t₁ ** t₂) hstart hboth
          (E0_left (t₁ ** t₂)).symm
    | exec_Sseq_stop f sp e m t first second e₁ m₁ out hfirst hstop ihfirst =>
        intro k
        obtain ⟨s₁, hsteps, hmatch⟩ := ihfirst (.Kseq second k)
        have hstart := Smallstep.star_one Step
          (.step_seq (ge := ge) f first second k sp e m)
        have hpref := Smallstep.star_trans Step (t := t) hstart hsteps
          (E0_left t).symm
        cases hmatch with
        | osm_normal => exact False.elim (hstop rfl)
        | osm_exit depth =>
            refine ⟨.State f (.Sexit depth) k sp e₁ m₁, ?_, .osm_exit depth⟩
            exact Smallstep.star_trans Step (t := t) hpref
              (Smallstep.star_one Step
                (.step_exit_seq f depth second k sp e₁ m₁)) (E0_right t).symm
        | osm_return_none k' hcont =>
            exact ⟨_, hpref, .osm_return_none k' (by simpa [call_cont] using hcont)⟩
        | osm_return_some k' arg v hcont heval =>
            exact ⟨_, hpref, .osm_return_some k' arg v
              (by simpa [call_cont] using hcont) heval⟩
        | osm_tail v =>
            exact ⟨_, hpref, by simpa [call_cont] using
              (OutcomeStateMatch.osm_tail (ge := ge) (sp := sp) (e := e₁)
                (m := m₁) (f := f) (k := k) v)⟩
    | exec_Sloop_loop f sp e m body t t₁ e₁ m₁ t₂ e₂ m₂ out
        hbody hloop htrace ihbody ihloop =>
        intro k
        obtain ⟨s₁, hsteps₁, hmatch₁⟩ :=
          ihbody (.Kseq (.Sloop body) k)
        cases hmatch₁
        obtain ⟨s₂, hsteps₂, hmatch₂⟩ := ihloop k
        have hstart := Smallstep.star_one Step (.step_loop (ge := ge) f body k sp e m)
        have hskip := Smallstep.star_one Step
          (.step_skip_seq (ge := ge) f (.Sloop body) k sp e₁ m₁)
        refine ⟨s₂, ?_, hmatch₂⟩
        subst t
        have htail := Smallstep.star_trans Step (t := t₂) hskip hsteps₂
          (E0_left t₂).symm
        have hboth := Smallstep.star_trans Step (t := t₁ ** t₂)
          hsteps₁ htail rfl
        exact Smallstep.star_trans Step (t := t₁ ** t₂) hstart hboth
          (E0_left (t₁ ** t₂)).symm
    | exec_Sloop_stop f sp e m t body e₁ m₁ out hbody hstop ihbody =>
        intro k
        obtain ⟨s₁, hsteps, hmatch⟩ :=
          ihbody (.Kseq (.Sloop body) k)
        have hstart := Smallstep.star_one Step
          (.step_loop (ge := ge) f body k sp e m)
        have hpref := Smallstep.star_trans Step (t := t) hstart hsteps
          (E0_left t).symm
        cases hmatch with
        | osm_normal => exact False.elim (hstop rfl)
        | osm_exit depth =>
            refine ⟨.State f (.Sexit depth) k sp e₁ m₁, ?_, .osm_exit depth⟩
            exact Smallstep.star_trans Step (t := t) hpref
              (Smallstep.star_one Step
                (.step_exit_seq f depth (.Sloop body) k sp e₁ m₁))
              (E0_right t).symm
        | osm_return_none k' hcont =>
            exact ⟨_, hpref, .osm_return_none k' (by simpa [call_cont] using hcont)⟩
        | osm_return_some k' arg v hcont heval =>
            exact ⟨_, hpref, .osm_return_some k' arg v
              (by simpa [call_cont] using hcont) heval⟩
        | osm_tail v =>
            exact ⟨_, hpref, by simpa [call_cont] using
              (OutcomeStateMatch.osm_tail (ge := ge) (sp := sp) (e := e₁)
                (m := m₁) (f := f) (k := k) v)⟩
    | exec_Sblock f sp e m body t e₁ m₁ out hbody ihbody =>
        intro k
        obtain ⟨s₁, hsteps, hmatch⟩ := ihbody (.Kblock k)
        have hstart := Smallstep.star_one Step
          (.step_block (ge := ge) f body k sp e m)
        have hpref := Smallstep.star_trans Step (t := t) hstart hsteps
          (E0_left t).symm
        cases hmatch with
        | osm_normal =>
            refine ⟨.State f .Sskip k sp e₁ m₁, ?_, .osm_normal⟩
            exact Smallstep.star_trans Step (t := t) hpref
              (Smallstep.star_one Step (.step_skip_block f k sp e₁ m₁))
              (E0_right t).symm
        | osm_exit depth =>
            cases depth with
            | zero =>
                refine ⟨.State f .Sskip k sp e₁ m₁, ?_, .osm_normal⟩
                exact Smallstep.star_trans Step (t := t) hpref
                  (Smallstep.star_one Step
                    (.step_exit_block_0 f k sp e₁ m₁)) (E0_right t).symm
            | succ depth =>
                refine ⟨.State f (.Sexit depth) k sp e₁ m₁, ?_, .osm_exit depth⟩
                exact Smallstep.star_trans Step (t := t) hpref
                  (Smallstep.star_one Step
                    (.step_exit_block_succ f depth k sp e₁ m₁)) (E0_right t).symm
        | osm_return_none k' hcont =>
            exact ⟨_, hpref, .osm_return_none k' (by simpa [call_cont] using hcont)⟩
        | osm_return_some k' arg v hcont heval =>
            exact ⟨_, hpref, .osm_return_some k' arg v
              (by simpa [call_cont] using hcont) heval⟩
        | osm_tail v =>
            exact ⟨_, hpref, by simpa [call_cont, outcome_block] using
              (OutcomeStateMatch.osm_tail (ge := ge) (sp := sp) (e := e₁)
                (m := m₁) (f := f) (k := k) v)⟩
    | exec_Sexit f sp e m depth =>
        intro k
        exact ⟨.State f (.Sexit depth) k sp e m, .refl _, .osm_exit depth⟩
    | exec_Sswitch f sp e m isLong arg cases default v n heval harg =>
        intro k
        exact ⟨.State f (.Sexit (switch_target n default cases)) k sp e m,
          Smallstep.star_one Step
            (.step_switch f isLong arg cases default k sp e m v n heval harg),
          .osm_exit _⟩
    | exec_Sreturn_none f sp e m =>
        intro k
        exact ⟨_, .refl _, .osm_return_none k rfl⟩
    | exec_Sreturn_some f sp e m arg v heval =>
        intro k
        exact ⟨_, .refl _, .osm_return_some k arg v rfl heval⟩
    | exec_Stailcall f stackBlock e m sg fn args vf vargs fd t m' m'' vres
        hfn hargs hfind hsig hfree hcall ihcall =>
        intro k
        have henter : Smallstep.Star Step ge
            (.State f (.Stailcall sg fn args) k (.Vptr stackBlock POfs.zero) e m)
            E0 (.Callstate fd vargs (call_cont k) m') :=
          Smallstep.star_one Step
            (.step_tailcall f sg fn args k stackBlock e m vf vargs fd m'
              hfn hargs hfind hsig hfree)
        have hbody := ihcall (call_cont k)
          (is_call_cont_call_cont k)
        exact ⟨_, Smallstep.star_trans Step (t := t) henter hbody
          (E0_left t).symm, .osm_tail vres⟩

/-- `Cminor.eval_funcall_steps`. -/
theorem eval_funcall_steps [ExternalCalls] {ge : genv} {m : Mem}
    {fd : fundef} {args : List Val} {t : Trace} {m' : Mem} {res : Val}
    (h : EvalFuncall ge m fd args t m' res) :
    ∀ k, is_call_cont k →
      Smallstep.Star Step ge (.Callstate fd args k m) t
        (.Returnstate res k m') := by
  cases h with
  | eval_funcall_internal m f vargs m₁ stackBlock e t e₂ m₂ out vres m₃
      hargs halloc henv hexec hresult hfree =>
      intro k hcall
      obtain ⟨s, hsteps, hmatch⟩ := exec_stmt_steps hexec k
      have hentry : Smallstep.Star Step ge
          (.Callstate (.Internal f) args k m) E0
          (.State f f.fn_body k (.Vptr stackBlock POfs.zero) e m₁) :=
        Smallstep.star_one Step
          (.step_internal_function f args k m m₁ stackBlock e
            hargs halloc henv)
      have hreturn := outcome_state_match_return_steps hmatch hresult hfree hcall
      exact Smallstep.star_trans Step (t := t) hentry
        (Smallstep.star_trans Step (t := t) hsteps hreturn
          (E0_right t).symm) (E0_left t).symm
  | eval_funcall_external ef m args t res m' hext =>
      intro k _
      exact Smallstep.star_one Step
        (.step_external_function ef args k m t res m' hext)

/-- `Cminor.evalinf_funcall_forever`, first in CompCert's
    `forever_plus` presentation. -/
theorem evalinf_funcall_forever_plus [ExternalCalls] {ge : genv}
    {m : Mem} {fd : fundef} {args : List Val} {T : TraceInf} (k : Cont)
    (h : EvalinfFuncall ge m fd args T) :
    Smallstep.ForeverPlus Step ge (.Callstate fd args k m) T := by
  let pred : State → TraceInf → Prop := fun s T =>
    (∃ m fd args k, s = .Callstate fd args k m ∧
      EvalinfFuncall ge m fd args T) ∨
    (∃ f sp e m stmt k, s = .State f stmt k sp e m ∧
      ExecinfStmt ge f sp e m stmt T)
  apply Smallstep.ForeverPlus.coinduct Step ge pred
  · intro s T hpred
    rcases hpred with ⟨m, fd, args, k, rfl, hfun⟩ | ⟨f, sp, e, m, stmt, k, rfl, hstmt⟩
    · cases hfun with
      | evalinf_funcall_internal m f vargs m₁ stackBlock e T
          hargs halloc henv hexec =>
          refine ⟨.State f f.fn_body k (.Vptr stackBlock POfs.zero) e m₁,
            E0, T, Smallstep.plus_one Step ?_, ?_, ?_⟩
          · exact .step_internal_function f args k m m₁ stackBlock e
              hargs halloc henv
          · exact Or.inr ⟨f, .Vptr stackBlock POfs.zero, e, m₁,
              f.fn_body, k, rfl, hexec⟩
          · exact (E0_left_inf T).symm
    · cases hstmt with
      | execinf_Scall f sp e m dst sg fn args vf vargs fd T
          hfn hargs hfind hsig hcall =>
          refine ⟨.Callstate fd vargs (.Kcall dst f sp e k) m,
            E0, T, Smallstep.plus_one Step ?_, ?_, ?_⟩
          · exact .step_call f dst sg fn args k sp e m vf vargs fd
              hfn hargs hfind hsig
          · exact Or.inl ⟨m, fd, vargs, .Kcall dst f sp e k, rfl, hcall⟩
          · exact (E0_left_inf T).symm
      | execinf_Sifthenelse f sp e m cond ifso ifnot v b T
          heval hbool hexec =>
          refine ⟨.State f (if b then ifso else ifnot) k sp e m,
            E0, T, Smallstep.plus_one Step ?_, ?_, ?_⟩
          · exact .step_ifthenelse f cond ifso ifnot k sp e m v b heval hbool
          · exact Or.inr ⟨f, sp, e, m, if b then ifso else ifnot,
              k, rfl, hexec⟩
          · exact (E0_left_inf T).symm
      | execinf_Sseq_1 f sp e m T first second hfirst =>
          refine ⟨.State f first (.Kseq second k) sp e m,
            E0, T, Smallstep.plus_one Step ?_, ?_, ?_⟩
          · exact .step_seq f first second k sp e m
          · exact Or.inr ⟨f, sp, e, m, first, .Kseq second k, rfl, hfirst⟩
          · exact (E0_left_inf T).symm
      | execinf_Sseq_2 f sp e m T first t₁ e₁ m₁ second T₂
          hfirst hsecond htrace =>
          obtain ⟨s₁, hsteps, hmatch⟩ := exec_stmt_steps hfirst (.Kseq second k)
          cases hmatch
          have hprefix : Smallstep.Star Step ge
              (.State f (.Sseq first second) k sp e m) t₁
              (.State f .Sskip (.Kseq second k) sp e₁ m₁) :=
            Smallstep.star_trans Step (t := t₁)
              (Smallstep.star_one Step (.step_seq f first second k sp e m))
              hsteps (E0_left t₁).symm
          have hplus : Smallstep.Plus Step ge
              (.State f (.Sseq first second) k sp e m) t₁
              (.State f second k sp e₁ m₁) :=
            Smallstep.plus_right Step hprefix
              (.step_skip_seq f second k sp e₁ m₁) (E0_right t₁).symm
          exact ⟨.State f second k sp e₁ m₁, t₁, T₂, hplus,
            Or.inr ⟨f, sp, e₁, m₁, second, k, rfl, hsecond⟩, htrace⟩
      | execinf_Sloop_body f sp e m body T hbody =>
          refine ⟨.State f body (.Kseq (.Sloop body) k) sp e m,
            E0, T, Smallstep.plus_one Step ?_, ?_, ?_⟩
          · exact .step_loop f body k sp e m
          · exact Or.inr ⟨f, sp, e, m, body, .Kseq (.Sloop body) k,
              rfl, hbody⟩
          · exact (E0_left_inf T).symm
      | execinf_Sloop_loop f sp e m body T t₁ e₁ m₁ T₂
          hbody hloop htrace =>
          obtain ⟨s₁, hsteps, hmatch⟩ :=
            exec_stmt_steps hbody (.Kseq (.Sloop body) k)
          cases hmatch
          have hprefix : Smallstep.Star Step ge
              (.State f (.Sloop body) k sp e m) t₁
              (.State f .Sskip (.Kseq (.Sloop body) k) sp e₁ m₁) :=
            Smallstep.star_trans Step (t := t₁)
              (Smallstep.star_one Step (.step_loop f body k sp e m))
              hsteps (E0_left t₁).symm
          have hplus : Smallstep.Plus Step ge
              (.State f (.Sloop body) k sp e m) t₁
              (.State f (.Sloop body) k sp e₁ m₁) :=
            Smallstep.plus_right Step hprefix
              (.step_skip_seq f (.Sloop body) k sp e₁ m₁)
              (E0_right t₁).symm
          exact ⟨.State f (.Sloop body) k sp e₁ m₁, t₁, T₂,
            hplus, Or.inr ⟨f, sp, e₁, m₁, .Sloop body, k,
              rfl, hloop⟩, htrace⟩
      | execinf_Sblock f sp e m body T hbody =>
          refine ⟨.State f body (.Kblock k) sp e m,
            E0, T, Smallstep.plus_one Step ?_, ?_, ?_⟩
          · exact .step_block f body k sp e m
          · exact Or.inr ⟨f, sp, e, m, body, .Kblock k, rfl, hbody⟩
          · exact (E0_left_inf T).symm
      | execinf_Stailcall f stackBlock e m sg fn args vf vargs fd m' T
          hfn hargs hfind hsig hfree hcall =>
          refine ⟨.Callstate fd vargs (call_cont k) m', E0, T,
            Smallstep.plus_one Step ?_, ?_, ?_⟩
          · exact .step_tailcall f sg fn args k stackBlock e m vf vargs fd m'
              hfn hargs hfind hsig hfree
          · exact Or.inl ⟨m', fd, vargs, call_cont k, rfl, hcall⟩
          · exact (E0_left_inf T).symm
  · exact Or.inl ⟨m, fd, args, k, rfl, h⟩

/-- `Cminor.evalinf_funcall_forever`. -/
theorem evalinf_funcall_forever [ExternalCalls] {ge : genv}
    {m : Mem} {fd : fundef} {args : List Val} {T : TraceInf} (k : Cont)
    (h : EvalinfFuncall ge m fd args T) :
    Smallstep.Forever Step ge (.Callstate fd args k m) T :=
  Smallstep.forever_plus_forever Step (evalinf_funcall_forever_plus k h)

/-- `Cminor.bigstep_semantics_sound`. -/
theorem bigstep_semantics_sound [ExternalCalls] (p : program) :
    BigstepSound (bigstep_semantics p) (semantics p) := by
  constructor
  · intro t r hterm
    change BigstepProgramTerminates p t r at hterm
    change ∃ s₁ s₂ : State,
      InitialState p s₁ ∧
      Smallstep.Star Step (Genv.globalenv p) s₁ t s₂ ∧
      FinalState s₂ r
    cases hterm with
    | bigstep_program_terminates_intro b f m₀ t m r
        hmem hsymbol hfun hsig heval =>
        refine ⟨.Callstate f [] .Kstop m₀,
          .Returnstate (.Vint r) .Kstop m, ?_, ?_, ?_⟩
        · exact .initial_state_intro b f m₀ hmem hsymbol hfun hsig
        · exact eval_funcall_steps heval .Kstop (by trivial)
        · exact .final_state_intro r m
  · intro T hdiv
    change BigstepProgramDiverges p T at hdiv
    change ∃ s₁ : State,
      InitialState p s₁ ∧
      Smallstep.Forever Step (Genv.globalenv p) s₁ T
    cases hdiv with
    | bigstep_program_diverges_intro b f m₀ T
        hmem hsymbol hfun hsig heval =>
        refine ⟨.Callstate f [] .Kstop m₀, ?_, ?_⟩
        · exact .initial_state_intro b f m₀ hmem hsymbol hfun hsig
        · exact evalinf_funcall_forever .Kstop heval

end Cminor
end LCC
