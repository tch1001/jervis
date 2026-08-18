/-
  LCC — Lean C Compiler
  Port of CompCert `backend/CminorSel.v`.
-/
import LCC.Backend.Cminor
import LCC.X86.Op

namespace LCC
namespace CminorSel

/-! ## Abstract syntax -/

/- `CminorSel.expr`, `CminorSel.exprlist`, and `CminorSel.condexpr`. -/
mutual
  inductive Expr : Type where
    | Evar (id : Ident)
    | Eop (op : Operation) (args : ExprList)
    | Eload (chunk : MemoryChunk) (addr : Addressing) (args : ExprList)
    | Econdition (cond : CondExpr) (ifso ifnot : Expr)
    | Elet (bound body : Expr)
    | Eletvar (index : Nat)
    | Ebuiltin (ef : ExternalFunction) (args : ExprList)
    | Eexternal (id : Ident) (sg : Signature) (args : ExprList)

  inductive ExprList : Type where
    | Enil
    | Econs (head : Expr) (tail : ExprList)

  inductive CondExpr : Type where
    | CEcond (cond : Condition) (args : ExprList)
    | CEcondition (cond ifso ifnot : CondExpr)
    | CElet (bound : Expr) (body : CondExpr)
end

infixr:60 " ::: " => ExprList.Econs

/-- `CminorSel.label`. -/
abbrev Label := Ident

/-- `CminorSel.exitexpr`. -/
inductive ExitExpr : Type where
  | XEexit (depth : Nat)
  | XEjumptable (arg : Expr) (table : List Nat)
  | XEcondition (cond : CondExpr) (ifso ifnot : ExitExpr)
  | XElet (bound : Expr) (body : ExitExpr)

/-- `CminorSel.stmt`. -/
inductive Stmt : Type where
  | Sskip
  | Sassign (id : Ident) (rhs : Expr)
  | Sstore (chunk : MemoryChunk) (addr : Addressing)
      (args : ExprList) (rhs : Expr)
  | Scall (dst : Option Ident) (sg : Signature) (fn : Sum Expr Ident)
      (args : ExprList)
  | Stailcall (sg : Signature) (fn : Sum Expr Ident) (args : ExprList)
  | Sbuiltin (dst : BuiltinRes Ident) (ef : ExternalFunction)
      (args : List (BuiltinArg Expr))
  | Sseq (first second : Stmt)
  | Sifthenelse (cond : CondExpr) (ifso ifnot : Stmt)
  | Sloop (body : Stmt)
  | Sblock (body : Stmt)
  | Sexit (depth : Nat)
  | Sswitch (arg : ExitExpr)
  | Sreturn (result : Option Expr)
  | Slabel (lbl : Label) (body : Stmt)
  | Sgoto (lbl : Label)

/-- `CminorSel.function`. -/
structure Function : Type where
  fn_sig : Signature
  fn_params : List Ident
  fn_vars : List Ident
  fn_stackspace : Int
  fn_body : Stmt

/-- `CminorSel.fundef`. -/
abbrev fundef := Fundef Function

/-- `CminorSel.program`. -/
abbrev program := Program fundef Unit

/-- `CminorSel.funsig`. -/
def funsig : fundef → Signature
  | .Internal f => f.fn_sig
  | .External ef => ef_sig ef

/-! ## Runtime configurations -/

/-- `CminorSel.genv`. -/
abbrev genv := Genv.T fundef Unit

/-- `CminorSel.env`. -/
abbrev env := Cminor.env

/-- `CminorSel.letenv`. -/
abbrev Letenv := List Val

/-- `CminorSel.cont`. -/
inductive Cont : Type where
  | Kstop
  | Kseq (stmt : Stmt) (cont : Cont)
  | Kblock (cont : Cont)
  | Kcall (dst : Option Ident) (f : Function) (sp : Val) (e : env)
      (cont : Cont)

/-- `CminorSel.state`. -/
inductive State : Type where
  | State (f : Function) (stmt : Stmt) (cont : Cont) (sp : Val)
      (e : env) (m : Mem)
  | Callstate (f : fundef) (args : List Val) (cont : Cont) (m : Mem)
  | Returnstate (value : Val) (cont : Cont) (m : Mem)

/-! ## Relational expression evaluation -/

/- `CminorSel.eval_expr`, `eval_exprlist`, and `eval_condexpr`. -/
mutual
  inductive EvalExpr [ExternalCalls] (ge : genv) (sp : Val) (e : env) (m : Mem) :
      Letenv → Expr → Val → Prop where
    | eval_Evar (le : Letenv) (id : Ident) (v : Val) :
        PTree.get id e = some v → EvalExpr ge sp e m le (.Evar id) v
    | eval_Eop (le : Letenv) (op : Operation) (args : ExprList)
        (values : List Val) (v : Val) :
        EvalExprList ge sp e m le args values →
        eval_operation ge sp op values m = some v →
        EvalExpr ge sp e m le (.Eop op args) v
    | eval_Eload (le : Letenv) (chunk : MemoryChunk) (addr : Addressing)
        (args : ExprList) (values : List Val) (vaddr v : Val) :
        EvalExprList ge sp e m le args values →
        eval_addressing ge sp addr values = some vaddr →
        Mem.loadv chunk m vaddr = some v →
        EvalExpr ge sp e m le (.Eload chunk addr args) v
    | eval_Econdition (le : Letenv) (cond : CondExpr) (ifso ifnot : Expr)
        (choice : Bool) (v : Val) :
        EvalCondExpr ge sp e m le cond choice →
        EvalExpr ge sp e m le (if choice then ifso else ifnot) v →
        EvalExpr ge sp e m le (.Econdition cond ifso ifnot) v
    | eval_Elet (le : Letenv) (bound body : Expr) (v₁ v₂ : Val) :
        EvalExpr ge sp e m le bound v₁ →
        EvalExpr ge sp e m (v₁ :: le) body v₂ →
        EvalExpr ge sp e m le (.Elet bound body) v₂
    | eval_Eletvar (le : Letenv) (index : Nat) (v : Val) :
        le[index]? = some v → EvalExpr ge sp e m le (.Eletvar index) v
    | eval_Ebuiltin (le : Letenv) (ef : ExternalFunction) (args : ExprList)
        (values : List Val) (v : Val) :
        EvalExprList ge sp e m le args values →
        external_call ef (Genv.to_senv ge) values m E0 v m →
        EvalExpr ge sp e m le (.Ebuiltin ef args) v
    | eval_Eexternal (le : Letenv) (id : Ident) (sg : Signature)
        (args : ExprList) (b : Block) (ef : ExternalFunction)
        (values : List Val) (v : Val) :
        Genv.find_symbol ge id = some b →
        Genv.find_funct_ptr ge b = some (.External ef) →
        ef_sig ef = sg →
        EvalExprList ge sp e m le args values →
        external_call ef (Genv.to_senv ge) values m E0 v m →
        EvalExpr ge sp e m le (.Eexternal id sg args) v

  inductive EvalExprList [ExternalCalls] (ge : genv) (sp : Val) (e : env) (m : Mem) :
      Letenv → ExprList → List Val → Prop where
    | eval_Enil (le : Letenv) : EvalExprList ge sp e m le .Enil []
    | eval_Econs (le : Letenv) (head : Expr) (tail : ExprList)
        (v : Val) (values : List Val) :
        EvalExpr ge sp e m le head v →
        EvalExprList ge sp e m le tail values →
        EvalExprList ge sp e m le (.Econs head tail) (v :: values)

  inductive EvalCondExpr [ExternalCalls] (ge : genv) (sp : Val) (e : env) (m : Mem) :
      Letenv → CondExpr → Bool → Prop where
    | eval_CEcond (le : Letenv) (cond : Condition) (args : ExprList)
        (values : List Val) (result : Bool) :
        EvalExprList ge sp e m le args values →
        eval_condition cond values m = some result →
        EvalCondExpr ge sp e m le (.CEcond cond args) result
    | eval_CEcondition (le : Letenv) (cond ifso ifnot : CondExpr)
        (choice result : Bool) :
        EvalCondExpr ge sp e m le cond choice →
        EvalCondExpr ge sp e m le (if choice then ifso else ifnot) result →
        EvalCondExpr ge sp e m le (.CEcondition cond ifso ifnot) result
    | eval_CElet (le : Letenv) (bound : Expr) (body : CondExpr)
        (v : Val) (result : Bool) :
        EvalExpr ge sp e m le bound v →
        EvalCondExpr ge sp e m (v :: le) body result →
        EvalCondExpr ge sp e m le (.CElet bound body) result
end

/-- `CminorSel.eval_exitexpr`. -/
inductive EvalExitExpr [ExternalCalls] (ge : genv) (sp : Val) (e : env) (m : Mem) :
    Letenv → ExitExpr → Nat → Prop where
  | eval_XEexit (le : Letenv) (depth : Nat) :
      EvalExitExpr ge sp e m le (.XEexit depth) depth
  | eval_XEjumptable (le : Letenv) (arg : Expr) (table : List Nat)
      (n : Int32) (depth : Nat) :
      EvalExpr ge sp e m le arg (.Vint n) →
      list_nth_z table (I32.unsigned n) = some depth →
      EvalExitExpr ge sp e m le (.XEjumptable arg table) depth
  | eval_XEcondition (le : Letenv) (cond : CondExpr)
      (ifso ifnot : ExitExpr) (choice : Bool) (depth : Nat) :
      EvalCondExpr ge sp e m le cond choice →
      EvalExitExpr ge sp e m le (if choice then ifso else ifnot) depth →
      EvalExitExpr ge sp e m le (.XEcondition cond ifso ifnot) depth
  | eval_XElet (le : Letenv) (bound : Expr) (body : ExitExpr)
      (v : Val) (depth : Nat) :
      EvalExpr ge sp e m le bound v →
      EvalExitExpr ge sp e m (v :: le) body depth →
      EvalExitExpr ge sp e m le (.XElet bound body) depth

/-- `CminorSel.eval_expr_or_symbol`. -/
inductive EvalExprOrSymbol [ExternalCalls] (ge : genv) (sp : Val) (e : env) (m : Mem) :
    Letenv → Sum Expr Ident → Val → Prop where
  | eval_eos_e (le : Letenv) (a : Expr) (v : Val) :
      EvalExpr ge sp e m le a v →
      EvalExprOrSymbol ge sp e m le (.inl a) v
  | eval_eos_s (le : Letenv) (id : Ident) (b : Block) :
      Genv.find_symbol ge id = some b →
      EvalExprOrSymbol ge sp e m le (.inr id) (.Vptr b POfs.zero)

/-- `CminorSel.eval_builtin_arg`. -/
inductive EvalBuiltinArg [ExternalCalls] (ge : genv) (sp : Val) (e : env) (m : Mem) :
    BuiltinArg Expr → Val → Prop where
  | eval_BA (arg : Expr) (v : Val) :
      EvalExpr ge sp e m [] arg v → EvalBuiltinArg ge sp e m (.BA arg) v
  | eval_BA_int (n : Int32) : EvalBuiltinArg ge sp e m (.BA_int n) (.Vint n)
  | eval_BA_long (n : Int64) : EvalBuiltinArg ge sp e m (.BA_long n) (.Vlong n)
  | eval_BA_float (n : Float) : EvalBuiltinArg ge sp e m (.BA_float n) (.Vfloat n)
  | eval_BA_single (n : Float32') :
      EvalBuiltinArg ge sp e m (.BA_single n) (.Vsingle n)
  | eval_BA_loadstack (chunk : MemoryChunk) (ofs : Ptrofs) (v : Val) :
      Mem.loadv chunk m (Val.offset_ptr sp ofs) = some v →
      EvalBuiltinArg ge sp e m (.BA_loadstack chunk ofs) v
  | eval_BA_addrstack (ofs : Ptrofs) :
      EvalBuiltinArg ge sp e m (.BA_addrstack ofs) (Val.offset_ptr sp ofs)
  | eval_BA_loadglobal (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs)
      (v : Val) :
      Mem.loadv chunk m (Genv.symbol_address ge id ofs) = some v →
      EvalBuiltinArg ge sp e m (.BA_loadglobal chunk id ofs) v
  | eval_BA_addrglobal (id : Ident) (ofs : Ptrofs) :
      EvalBuiltinArg ge sp e m (.BA_addrglobal id ofs)
        (Genv.symbol_address ge id ofs)
  | eval_BA_splitlong (arg₁ arg₂ : Expr) (v₁ v₂ : Val) :
      EvalExpr ge sp e m [] arg₁ v₁ → EvalExpr ge sp e m [] arg₂ v₂ →
      EvalBuiltinArg ge sp e m (.BA_splitlong (.BA arg₁) (.BA arg₂))
        (Val.longofwords v₁ v₂)
  | eval_BA_addptr (arg₁ arg₂ : BuiltinArg Expr) (v₁ v₂ : Val) :
      EvalBuiltinArg ge sp e m arg₁ v₁ →
      EvalBuiltinArg ge sp e m arg₂ v₂ →
      EvalBuiltinArg ge sp e m (.BA_addptr arg₁ arg₂)
        (if Archi.ptr64 then Val.addl v₁ v₂ else Val.add v₁ v₂)

/-! ## Small-step operational semantics -/

/-- `CminorSel.set_builtin_res`. -/
def set_builtin_res (result : BuiltinRes Ident) (v : Val) (e : env) : env :=
  match result with
  | .BR id => PTree.set id v e
  | _ => e

/-- `CminorSel.call_cont`. -/
def call_cont : Cont → Cont
  | .Kseq _ k => call_cont k
  | .Kblock k => call_cont k
  | k => k

/-- `CminorSel.is_call_cont`. -/
def is_call_cont : Cont → Prop
  | .Kstop => True
  | .Kcall _ _ _ _ _ => True
  | _ => False

/-- `CminorSel.find_label`. -/
def find_label (lbl : Label) : Stmt → Cont → Option (Stmt × Cont)
  | .Sseq first second, k =>
      match find_label lbl first (.Kseq second k) with
      | some sk => some sk
      | none => find_label lbl second k
  | .Sifthenelse _ ifso ifnot, k =>
      match find_label lbl ifso k with
      | some sk => some sk
      | none => find_label lbl ifnot k
  | .Sloop body, k => find_label lbl body (.Kseq (.Sloop body) k)
  | .Sblock body, k => find_label lbl body (.Kblock k)
  | .Slabel lbl' body, k =>
      if lbl = lbl' then some (body, k) else find_label lbl body k
  | _, _ => none

/-- `CminorSel.step`. -/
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
      (heval : EvalExpr ge sp e m [] rhs v) :
      Step ge (.State f (.Sassign id rhs) k sp e m) E0
        (.State f .Sskip k sp (PTree.set id v e) m)
  | step_store (f chunk addr args rhs k sp e m values v vaddr m')
      (hargs : EvalExprList ge sp e m [] args values)
      (hrhs : EvalExpr ge sp e m [] rhs v)
      (haddr : eval_addressing ge sp addr values = some vaddr)
      (hstore : Mem.storev chunk m vaddr v = some m') :
      Step ge (.State f (.Sstore chunk addr args rhs) k sp e m) E0
        (.State f .Sskip k sp e m')
  | step_call (f dst sg fn args k sp e m vf vargs fd)
      (hfn : EvalExprOrSymbol ge sp e m [] fn vf)
      (hargs : EvalExprList ge sp e m [] args vargs)
      (hfind : Genv.find_funct ge vf = some fd)
      (hsig : funsig fd = sg) :
      Step ge (.State f (.Scall dst sg fn args) k sp e m) E0
        (.Callstate fd vargs (.Kcall dst f sp e k) m)
  | step_tailcall (f sg fn args k stackBlock e m vf vargs fd m')
      (hfn : EvalExprOrSymbol ge (.Vptr stackBlock POfs.zero) e m [] fn vf)
      (hargs : EvalExprList ge (.Vptr stackBlock POfs.zero) e m [] args vargs)
      (hfind : Genv.find_funct ge vf = some fd)
      (hsig : funsig fd = sg)
      (hfree : Mem.free m stackBlock 0 f.fn_stackspace = some m') :
      Step ge
        (.State f (.Stailcall sg fn args) k
          (.Vptr stackBlock POfs.zero) e m)
        E0 (.Callstate fd vargs (call_cont k) m')
  | step_builtin (f result ef args k sp e m values t v m')
      (hargs : ListForall2 (EvalBuiltinArg ge sp e m) args values)
      (hext : external_call ef (Genv.to_senv ge) values m t v m') :
      Step ge (.State f (.Sbuiltin result ef args) k sp e m) t
        (.State f .Sskip k sp (set_builtin_res result v e) m')
  | step_seq (f first second k sp e m) :
      Step ge (.State f (.Sseq first second) k sp e m) E0
        (.State f first (.Kseq second k) sp e m)
  | step_ifthenelse (f cond ifso ifnot k sp e m choice)
      (heval : EvalCondExpr ge sp e m [] cond choice) :
      Step ge (.State f (.Sifthenelse cond ifso ifnot) k sp e m) E0
        (.State f (if choice then ifso else ifnot) k sp e m)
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
  | step_switch (f arg k sp e m depth)
      (heval : EvalExitExpr ge sp e m [] arg depth) :
      Step ge (.State f (.Sswitch arg) k sp e m) E0
        (.State f (.Sexit depth) k sp e m)
  | step_return_0 (f k stackBlock e m m')
      (hfree : Mem.free m stackBlock 0 f.fn_stackspace = some m') :
      Step ge
        (.State f (.Sreturn none) k (.Vptr stackBlock POfs.zero) e m) E0
        (.Returnstate .Vundef (call_cont k) m')
  | step_return_1 (f arg k stackBlock e m v m')
      (heval : EvalExpr ge (.Vptr stackBlock POfs.zero) e m [] arg v)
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
      (henv : Cminor.set_locals f.fn_vars
        (Cminor.set_params vargs f.fn_params) = e) :
      Step ge (.Callstate (.Internal f) vargs k m) E0
        (.State f f.fn_body k (.Vptr stackBlock POfs.zero) e m')
  | step_external_function (ef vargs k m t vres m')
      (hext : external_call ef (Genv.to_senv ge) vargs m t vres m') :
      Step ge (.Callstate (.External ef) vargs k m) t
        (.Returnstate vres k m')
  | step_return (v dst f sp e k m) :
      Step ge (.Returnstate v (.Kcall dst f sp e k) m) E0
        (.State f .Sskip k sp (Cminor.set_optvar dst v e) m)

/-- `CminorSel.initial_state`. -/
inductive InitialState (p : program) : State → Prop where
  | initial_state_intro (b f m₀)
      (hmem : Genv.init_mem p = some m₀)
      (hsymbol : Genv.find_symbol (Genv.globalenv p) p.prog_main = some b)
      (hfun : Genv.find_funct_ptr (Genv.globalenv p) b = some f)
      (hsig : funsig f = signature_main) :
      InitialState p (.Callstate f [] .Kstop m₀)

/-- `CminorSel.final_state`. -/
inductive FinalState : State → Int32 → Prop where
  | final_state_intro (result : Int32) (m : Mem) :
      FinalState (.Returnstate (.Vint result) .Kstop m) result

/-- `CminorSel.semantics`. -/
def semantics [ExternalCalls] (p : program) : Smallstep.Semantics :=
  Smallstep.Semantics.ofGenv Step (InitialState p) FinalState
    (Genv.globalenv p)

/-! ## Lifting let-bound variables -/

/- `CminorSel.lift_expr`, `lift_exprlist`, and `lift_condexpr`. -/
mutual
  def lift_expr (cutoff : Nat) : Expr → Expr
    | .Evar id => .Evar id
    | .Eop op args => .Eop op (lift_exprlist cutoff args)
    | .Eload chunk addr args => .Eload chunk addr (lift_exprlist cutoff args)
    | .Econdition cond ifso ifnot =>
        .Econdition (lift_condexpr cutoff cond) (lift_expr cutoff ifso)
          (lift_expr cutoff ifnot)
    | .Elet bound body =>
        .Elet (lift_expr cutoff bound) (lift_expr (cutoff + 1) body)
    | .Eletvar index =>
        if cutoff ≤ index then .Eletvar (index + 1) else .Eletvar index
    | .Ebuiltin ef args => .Ebuiltin ef (lift_exprlist cutoff args)
    | .Eexternal id sg args =>
        .Eexternal id sg (lift_exprlist cutoff args)

  def lift_exprlist (cutoff : Nat) : ExprList → ExprList
    | .Enil => .Enil
    | .Econs head tail =>
        .Econs (lift_expr cutoff head) (lift_exprlist cutoff tail)

  def lift_condexpr (cutoff : Nat) : CondExpr → CondExpr
    | .CEcond cond args => .CEcond cond (lift_exprlist cutoff args)
    | .CEcondition cond ifso ifnot =>
        .CEcondition (lift_condexpr cutoff cond) (lift_condexpr cutoff ifso)
          (lift_condexpr cutoff ifnot)
    | .CElet bound body =>
        .CElet (lift_expr cutoff bound) (lift_condexpr (cutoff + 1) body)
end

/-- `CminorSel.lift`. -/
def lift (a : Expr) : Expr := lift_expr 0 a

/-- `CminorSel.lift_list`. -/
def lift_list (args : ExprList) : ExprList := lift_exprlist 0 args

/-- `CminorSel.insert_lenv`. -/
inductive InsertLenv : Letenv → Nat → Val → Letenv → Prop where
  | insert_lenv_0 (le : Letenv) (v : Val) :
      InsertLenv le 0 v (v :: le)
  | insert_lenv_succ (le : Letenv) (cutoff : Nat) (w : Val)
      (le' : Letenv) (v : Val) :
      InsertLenv le cutoff w le' →
      InsertLenv (v :: le) (cutoff + 1) w (v :: le')

/-- `CminorSel.insert_lenv_lookup1`. -/
theorem insert_lenv_lookup1 {le le' : Letenv} {cutoff : Nat} {w : Val}
    (hinsert : InsertLenv le cutoff w le') :
    ∀ {index : Nat} {v : Val}, le[index]? = some v → cutoff > index →
      le'[index]? = some v := by
  induction hinsert with
  | insert_lenv_0 le w =>
      intro index v hlookup hlt
      omega
  | insert_lenv_succ le cutoff w le' head hinsert ih =>
      intro index v hlookup hlt
      cases index with
      | zero => simpa using hlookup
      | succ index =>
          simp at hlookup ⊢
          exact ih hlookup (by omega)

/-- `CminorSel.insert_lenv_lookup2`. -/
theorem insert_lenv_lookup2 {le le' : Letenv} {cutoff : Nat} {w : Val}
    (hinsert : InsertLenv le cutoff w le') :
    ∀ {index : Nat} {v : Val}, le[index]? = some v → cutoff ≤ index →
      le'[index + 1]? = some v := by
  induction hinsert with
  | insert_lenv_0 le w =>
      intro index v hlookup hle
      simpa [Nat.add_comm] using hlookup
  | insert_lenv_succ le cutoff w le' head hinsert ih =>
      intro index v hlookup hle
      cases index with
      | zero => omega
      | succ index =>
          simp at hlookup ⊢
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            ih hlookup (by omega)

/-- `CminorSel.eval_lift_expr`. -/
theorem eval_lift_expr [ExternalCalls] {ge : genv} {sp : Val} {e : env}
    {m : Mem} {w : Val} {le : Letenv} {a : Expr} {v : Val}
    (heval : EvalExpr ge sp e m le a v) :
    ∀ (cutoff : Nat) (le' : Letenv), InsertLenv le cutoff w le' →
      EvalExpr ge sp e m le' (lift_expr cutoff a) v := by
  induction heval using (EvalExpr.rec
    (motive_2 := fun le args values _ =>
      ∀ (cutoff : Nat) (le' : Letenv), InsertLenv le cutoff w le' →
        EvalExprList ge sp e m le' (lift_exprlist cutoff args) values)
    (motive_3 := fun le cond result _ =>
      ∀ (cutoff : Nat) (le' : Letenv), InsertLenv le cutoff w le' →
        EvalCondExpr ge sp e m le' (lift_condexpr cutoff cond) result)) with
  | eval_Evar le id v hget =>
      intro cutoff le' hinsert
      exact .eval_Evar le' id v hget
  | eval_Eop le op args values v hargs hop ihargs =>
      intro cutoff le' hinsert
      exact .eval_Eop le' op (lift_exprlist cutoff args) values v
        (ihargs cutoff le' hinsert) hop
  | eval_Eload le chunk addr args values vaddr v hargs haddr hload ihargs =>
      intro cutoff le' hinsert
      exact .eval_Eload le' chunk addr (lift_exprlist cutoff args) values
        vaddr v (ihargs cutoff le' hinsert) haddr hload
  | eval_Econdition le cond ifso ifnot choice v hcond hbranch ihcond ihbranch =>
      intro cutoff le' hinsert
      cases choice <;>
        exact .eval_Econdition le' (lift_condexpr cutoff cond)
          (lift_expr cutoff ifso) (lift_expr cutoff ifnot) _ v
          (ihcond cutoff le' hinsert) (ihbranch cutoff le' hinsert)
  | eval_Elet le bound body v₁ v₂ hbound hbody ihbound ihbody =>
      intro cutoff le' hinsert
      exact .eval_Elet le' (lift_expr cutoff bound) (lift_expr (cutoff + 1) body)
        v₁ v₂ (ihbound cutoff le' hinsert)
        (ihbody (cutoff + 1) (v₁ :: le')
          (.insert_lenv_succ le cutoff w le' v₁ hinsert))
  | eval_Eletvar le index v hlookup =>
      intro cutoff le' hinsert
      simp only [lift_expr]
      by_cases hle : cutoff ≤ index
      · rw [if_pos hle]
        exact .eval_Eletvar le' (index + 1) v
          (insert_lenv_lookup2 hinsert hlookup hle)
      · rw [if_neg hle]
        exact .eval_Eletvar le' index v
          (insert_lenv_lookup1 hinsert hlookup (by omega))
  | eval_Ebuiltin le ef args values v hargs hext ihargs =>
      intro cutoff le' hinsert
      exact .eval_Ebuiltin le' ef (lift_exprlist cutoff args) values v
        (ihargs cutoff le' hinsert) hext
  | eval_Eexternal le id sg args b ef values v hsymbol hfun hsig hargs hext
      ihargs =>
      intro cutoff le' hinsert
      exact .eval_Eexternal le' id sg (lift_exprlist cutoff args) b ef values v
        hsymbol hfun hsig (ihargs cutoff le' hinsert) hext
  | eval_Enil le cutoff le' hinsert =>
      exact .eval_Enil le'
  | eval_Econs le head tail v values hhead htail ihhead ihtail cutoff le'
      hinsert =>
      exact .eval_Econs le' (lift_expr cutoff head) (lift_exprlist cutoff tail)
        v values (ihhead cutoff le' hinsert) (ihtail cutoff le' hinsert)
  | eval_CEcond le cond args values result hargs hcond ihargs cutoff le'
      hinsert =>
      exact .eval_CEcond le' cond (lift_exprlist cutoff args) values result
        (ihargs cutoff le' hinsert) hcond
  | eval_CEcondition le cond ifso ifnot choice result hcond hbranch
      ihcond ihbranch cutoff le' hinsert =>
      cases choice <;>
        exact .eval_CEcondition le' (lift_condexpr cutoff cond)
          (lift_condexpr cutoff ifso) (lift_condexpr cutoff ifnot) _ result
          (ihcond cutoff le' hinsert) (ihbranch cutoff le' hinsert)
  | eval_CElet le bound body v result hbound hbody ihbound ihbody cutoff le'
      hinsert =>
      exact .eval_CElet le' (lift_expr cutoff bound)
        (lift_condexpr (cutoff + 1) body) v result
        (ihbound cutoff le' hinsert)
        (ihbody (cutoff + 1) (v :: le')
          (.insert_lenv_succ le cutoff w le' v hinsert))

/-- `CminorSel.eval_lift`. -/
theorem eval_lift [ExternalCalls] {ge : genv} {sp : Val} {e : env}
    {m : Mem} {le : Letenv} {a : Expr} {v w : Val}
    (heval : EvalExpr ge sp e m le a v) :
    EvalExpr ge sp e m (w :: le) (lift a) v := by
  unfold lift
  exact eval_lift_expr heval 0 (w :: le) (.insert_lenv_0 le w)

/-- `CminorSel.eval_lift_list`. -/
theorem eval_lift_list [ExternalCalls] {ge : genv} {sp : Val} {e : env}
    {m : Mem} {le : Letenv} {w : Val} {args : ExprList}
    {values : List Val} (heval : EvalExprList ge sp e m le args values) :
    EvalExprList ge sp e m (w :: le) (lift_list args) values :=
  match heval with
  | .eval_Enil le => .eval_Enil (w :: le)
  | .eval_Econs le head tail v values hhead htail =>
      .eval_Econs (w :: le) (lift head) (lift_list tail) v values
        (eval_lift hhead) (eval_lift_list htail)

/-! ## Operations over expression lists -/

/-- `CminorSel.length_exprlist`. -/
def length_exprlist : ExprList → Nat
  | .Enil => 0
  | .Econs _ tail => length_exprlist tail + 1

/-- `CminorSel.app_exprlist`. -/
def app_exprlist : ExprList → ExprList → ExprList
  | .Enil, second => second
  | .Econs head tail, second => .Econs head (app_exprlist tail second)

/-- `CminorSel.eval_app_exprlist`. -/
theorem eval_app_exprlist [ExternalCalls] {ge : genv} {sp : Val} {e : env}
    {m : Mem} {le : Letenv} {first second : ExprList}
    {values₁ values₂ : List Val}
    (hfirst : EvalExprList ge sp e m le first values₁)
    (hsecond : EvalExprList ge sp e m le second values₂) :
    EvalExprList ge sp e m le (app_exprlist first second)
      (values₁ ++ values₂) :=
  match hfirst with
  | .eval_Enil _ => hsecond
  | .eval_Econs le head tail v values hhead htail =>
      .eval_Econs le head (app_exprlist tail second) v (values ++ values₂)
        hhead (eval_app_exprlist htail hsecond)

/-! ## Binding a list of expressions -/

@[simp] private theorem length_lift_exprlist (cutoff : Nat) :
    ∀ args : ExprList,
      length_exprlist (lift_exprlist cutoff args) = length_exprlist args
  | .Enil => rfl
  | .Econs _ tail => by
      simp only [lift_exprlist, length_exprlist]
      rw [length_lift_exprlist cutoff tail]

/-- `CminorSel.bind_exprs_rec`. -/
def bind_exprs_rec (toBind args : ExprList) (f : ExprList → Expr) : Expr :=
  match toBind with
  | .Enil => f args
  | .Econs head tail =>
      .Elet head
        (bind_exprs_rec (lift_list tail)
          (app_exprlist (lift_list args) (.Econs (.Eletvar 0) .Enil)) f)
termination_by length_exprlist toBind
decreasing_by
  simp_all only [length_lift_exprlist, lift_list, length_exprlist]
  omega

/-- `CminorSel.bind_exprs`. -/
def bind_exprs (args : ExprList) (f : ExprList → Expr) : Expr :=
  bind_exprs_rec args .Enil f

private theorem eval_bind_exprs_rec_gen [ExternalCalls] (P : Val → Prop)
    {ge : genv} {sp : Val} {e : env} {m : Mem}
    (toBind args : ExprList) (f : ExprList → Expr) (le : Letenv)
    (values₁ values₂ : List Val)
    (hfinal : ∀ args',
      EvalExprList ge sp e m (values₂.reverse ++ le) args'
        (values₁ ++ values₂) →
      ∃ v, EvalExpr ge sp e m (values₂.reverse ++ le) (f args') v ∧ P v)
    (hargs : EvalExprList ge sp e m le args values₁)
    (hbind : EvalExprList ge sp e m le toBind values₂) :
    ∃ v, EvalExpr ge sp e m le (bind_exprs_rec toBind args f) v ∧ P v := by
  cases toBind with
  | Enil =>
      cases hbind with
      | eval_Enil le =>
          obtain ⟨v, heval, hP⟩ := hfinal args (by simpa using hargs)
          exact ⟨v, by simpa [bind_exprs_rec] using heval, hP⟩
  | Econs head tail =>
      cases hbind with
      | eval_Econs le _ _ v values hhead htail =>
          have hfinal' : ∀ args',
              EvalExprList ge sp e m (values.reverse ++ v :: le) args'
                ((values₁ ++ [v]) ++ values) →
              ∃ result,
                EvalExpr ge sp e m (values.reverse ++ v :: le) (f args') result ∧
                  P result := by
            intro args' heval
            obtain ⟨result, heval', hP⟩ := hfinal args' (by
              simpa [List.reverse_cons, List.append_assoc] using heval)
            exact ⟨result, by
              simpa [List.reverse_cons, List.append_assoc] using heval', hP⟩
          have hsingle :
              EvalExprList ge sp e m (v :: le)
                (.Econs (.Eletvar 0) .Enil) [v] :=
            .eval_Econs (v :: le) (.Eletvar 0) .Enil v []
              (.eval_Eletvar (v :: le) 0 v (by simp)) (.eval_Enil (v :: le))
          have hargs' : EvalExprList ge sp e m (v :: le)
              (app_exprlist (lift_list args) (.Econs (.Eletvar 0) .Enil))
              (values₁ ++ [v]) :=
            eval_app_exprlist (eval_lift_list (w := v) hargs) hsingle
          have hbind' :
              EvalExprList ge sp e m (v :: le) (lift_list tail) values :=
            eval_lift_list (w := v) htail
          obtain ⟨result, heval, hP⟩ :=
            eval_bind_exprs_rec_gen P (lift_list tail)
              (app_exprlist (lift_list args) (.Econs (.Eletvar 0) .Enil)) f
              (v :: le) (values₁ ++ [v]) values hfinal' hargs' hbind'
          refine ⟨result, ?_, hP⟩
          simpa [bind_exprs_rec] using
            (EvalExpr.eval_Elet le head
              (bind_exprs_rec (lift_list tail)
                (app_exprlist (lift_list args) (.Econs (.Eletvar 0) .Enil)) f)
              v result hhead heval)
termination_by length_exprlist toBind
decreasing_by
  simp_all only [length_lift_exprlist, lift_list, length_exprlist]
  omega

/-- `CminorSel.eval_bind_exprs_gen`. -/
theorem eval_bind_exprs_gen [ExternalCalls] (P : Val → Prop)
    {ge : genv} {sp : Val} {e : env} {m : Mem} {le : Letenv}
    {toBind : ExprList} {values : List Val} {f : ExprList → Expr}
    (hbind : EvalExprList ge sp e m le toBind values)
    (hfinal : ∀ args,
      EvalExprList ge sp e m (values.reverse ++ le) args values →
      ∃ v, EvalExpr ge sp e m (values.reverse ++ le) (f args) v ∧ P v) :
    ∃ v, EvalExpr ge sp e m le (bind_exprs toBind f) v ∧ P v := by
  unfold bind_exprs
  exact eval_bind_exprs_rec_gen P toBind .Enil f le [] values
    (by simpa using hfinal) (.eval_Enil le) hbind

/-- `CminorSel.eval_bind_exprs`. -/
theorem eval_bind_exprs [ExternalCalls]
    {ge : genv} {sp : Val} {e : env} {m : Mem} {le : Letenv}
    {toBind : ExprList} {values : List Val} {f : ExprList → Expr} {v : Val}
    (hbind : EvalExprList ge sp e m le toBind values)
    (hfinal : ∀ args,
      EvalExprList ge sp e m (values.reverse ++ le) args values →
      EvalExpr ge sp e m (values.reverse ++ le) (f args) v) :
    EvalExpr ge sp e m le (bind_exprs toBind f) v := by
  obtain ⟨v', heval, heq⟩ := eval_bind_exprs_gen (fun v' => v' = v) hbind
    (fun args hargs => ⟨v, hfinal args hargs, rfl⟩)
  subst v'
  exact heval

end CminorSel
end LCC
