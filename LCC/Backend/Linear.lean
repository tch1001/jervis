/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Linear.v`.

  Linear replaces LTL's graph of basic blocks with a flat instruction list
  containing explicit labels and jumps.
-/
import LCC.Backend.LTL

namespace LCC
namespace Linear

/-! ## Abstract syntax -/

/-- `Linear.label`. -/
abbrev label := Pos

/-- `Linear.instruction`. -/
inductive Instruction : Type where
  | Lgetstack (sl : slot) (ofs : Int) (ty : Typ) (dst : mreg)
  | Lsetstack (src : mreg) (sl : slot) (ofs : Int) (ty : Typ)
  | Lop (op : Operation) (args : List mreg) (res : mreg)
  | Lload (chunk : MemoryChunk) (addr : Addressing) (args : List mreg)
      (dst : mreg)
  | Lstore (chunk : MemoryChunk) (addr : Addressing) (args : List mreg)
      (src : mreg)
  | Lcall (sig : Signature) (ros : Sum mreg Ident)
  | Ltailcall (sig : Signature) (ros : Sum mreg Ident)
  | Lbuiltin (ef : ExternalFunction) (args : List (BuiltinArg loc))
      (res : BuiltinRes mreg)
  | Llabel (lbl : label)
  | Lgoto (lbl : label)
  | Lcond (cond : Condition) (args : List mreg) (lbl : label)
  | Ljumptable (arg : mreg) (table : List label)
  | Lreturn
  deriving DecidableEq

/-- `Linear.code`. -/
abbrev code := List Instruction

/-- `Linear.function`. -/
structure Function : Type where
  fn_sig : Signature
  fn_stacksize : Int
  fn_code : code

/-- `Linear.fundef`. -/
abbrev fundef := Fundef Function

/-- `Linear.program`. -/
abbrev program := Program fundef Unit

/-- `Linear.funsig`. -/
def funsig : fundef → Signature
  | .Internal f => f.fn_sig
  | .External ef => ef_sig ef

/-- `Linear.genv`. -/
abbrev genv := Genv.T fundef Unit

/-- `Linear.locset`. -/
abbrev locset := Locmap.t

/-! ## Labels -/

/-- `Linear.is_label`. -/
def is_label (lbl : label) : Instruction → Bool
  | .Llabel lbl' => decide (lbl = lbl')
  | _ => false

/-- `Linear.is_label_correct`. -/
theorem is_label_correct (lbl : label) (instr : Instruction) :
    if is_label lbl instr then instr = .Llabel lbl
    else instr ≠ .Llabel lbl := by
  cases instr <;> simp [is_label, eq_comm]

/-- `Linear.find_label`: code immediately following the first matching label. -/
def find_label (lbl : label) : code → Option code
  | [] => none
  | instr :: rest =>
      if is_label lbl instr then some rest else find_label lbl rest

/-! ## Run-time states -/

/-- `Linear.find_function`. -/
def find_function (ge : genv) (ros : Sum mreg Ident) (rs : locset) :
    Option fundef :=
  match ros with
  | .inl r => Genv.find_funct ge (rs (.R r))
  | .inr id =>
      match Genv.find_symbol ge id with
      | none => none
      | some b => Genv.find_funct_ptr ge b

/-- `Linear.stackframe`. -/
inductive Stackframe : Type where
  | Stackframe (f : Function) (sp : Val) (rs : locset) (c : code)

/-- `Linear.state`. -/
inductive State : Type where
  | State (stack : List Stackframe) (f : Function) (sp : Val) (c : code)
      (rs : locset) (m : Mem)
  | Callstate (stack : List Stackframe) (f : fundef) (rs : locset) (m : Mem)
  | Returnstate (stack : List Stackframe) (rs : locset) (m : Mem)

/-- `Linear.parent_locset`. -/
def parent_locset : List Stackframe → locset
  | [] => Locmap.init .Vundef
  | .Stackframe _ _ rs _ :: _ => rs

/-! ## Small-step semantics -/

/-- `Linear.step`. -/
inductive Step [ExternalCalls] (ge : genv) : State → Trace → State → Prop where
  | exec_Lgetstack (s f sp sl ofs ty dst c rs m rs')
      (hrs : rs' = Locmap.set (.R dst) (rs (.S sl ofs ty))
        (LTL.undef_regs (LTL.destroyed_by_getstack sl) rs)) :
      Step ge (.State s f sp (.Lgetstack sl ofs ty dst :: c) rs m) E0
        (.State s f sp c rs' m)
  | exec_Lsetstack (s f sp src sl ofs ty c rs m rs')
      (hrs : rs' = Locmap.set (.S sl ofs ty) (rs (.R src))
        (LTL.undef_regs (destroyed_by_setstack ty) rs)) :
      Step ge (.State s f sp (.Lsetstack src sl ofs ty :: c) rs m) E0
        (.State s f sp c rs' m)
  | exec_Lop (s f sp op args res c rs m v rs')
      (heval : eval_operation ge sp op (LTL.reglist rs args) m = some v)
      (hrs : rs' = Locmap.set (.R res) v
        (LTL.undef_regs (destroyed_by_op op) rs)) :
      Step ge (.State s f sp (.Lop op args res :: c) rs m) E0
        (.State s f sp c rs' m)
  | exec_Lload (s f sp chunk addr args dst c rs m a v rs')
      (haddr : eval_addressing ge sp addr (LTL.reglist rs args) = some a)
      (hload : Mem.loadv chunk m a = some v)
      (hrs : rs' = Locmap.set (.R dst) v
        (LTL.undef_regs (destroyed_by_load chunk addr) rs)) :
      Step ge (.State s f sp (.Lload chunk addr args dst :: c) rs m) E0
        (.State s f sp c rs' m)
  | exec_Lstore (s f sp chunk addr args src c rs m m' a rs')
      (haddr : eval_addressing ge sp addr (LTL.reglist rs args) = some a)
      (hstore : Mem.storev chunk m a (rs (.R src)) = some m')
      (hrs : rs' = LTL.undef_regs (destroyed_by_store chunk addr) rs) :
      Step ge (.State s f sp (.Lstore chunk addr args src :: c) rs m) E0
        (.State s f sp c rs' m')
  | exec_Lcall (s f sp sig ros c rs m fd)
      (hfind : find_function ge ros rs = some fd)
      (hsig : sig = funsig fd) :
      Step ge (.State s f sp (.Lcall sig ros :: c) rs m) E0
        (.Callstate (.Stackframe f sp rs c :: s) fd rs m)
  | exec_Ltailcall (s f stackBlock sig ros c rs m rs' fd m')
      (hrs : rs' = LTL.return_regs (parent_locset s) rs)
      (hfind : find_function ge ros rs' = some fd)
      (hsig : sig = funsig fd)
      (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m') :
      Step ge
        (.State s f (.Vptr stackBlock POfs.zero) (.Ltailcall sig ros :: c) rs m)
        E0 (.Callstate s fd rs' m')
  | exec_Lbuiltin (s f sp rs m ef args res c vargs t vres rs' m')
      (hargs : EvalBuiltinArgs (Genv.to_senv ge) (fun l => rs l)
        sp m args vargs)
      (hext : external_call ef (Genv.to_senv ge) vargs m t vres m')
      (hrs : rs' = Locmap.setres res vres
        (LTL.undef_regs (destroyed_by_builtin ef) rs)) :
      Step ge (.State s f sp (.Lbuiltin ef args res :: c) rs m) t
        (.State s f sp c rs' m')
  | exec_Llabel (s f sp lbl c rs m) :
      Step ge (.State s f sp (.Llabel lbl :: c) rs m) E0
        (.State s f sp c rs m)
  | exec_Lgoto (s f sp lbl c rs m c')
      (hfind : find_label lbl f.fn_code = some c') :
      Step ge (.State s f sp (.Lgoto lbl :: c) rs m) E0
        (.State s f sp c' rs m)
  | exec_Lcond_true (s f sp cond args lbl c rs m rs' c')
      (heval : eval_condition cond (LTL.reglist rs args) m = some true)
      (hrs : rs' = LTL.undef_regs (destroyed_by_cond cond) rs)
      (hfind : find_label lbl f.fn_code = some c') :
      Step ge (.State s f sp (.Lcond cond args lbl :: c) rs m) E0
        (.State s f sp c' rs' m)
  | exec_Lcond_false (s f sp cond args lbl c rs m rs')
      (heval : eval_condition cond (LTL.reglist rs args) m = some false)
      (hrs : rs' = LTL.undef_regs (destroyed_by_cond cond) rs) :
      Step ge (.State s f sp (.Lcond cond args lbl :: c) rs m) E0
        (.State s f sp c rs' m)
  | exec_Ljumptable (s f sp arg table c rs m n lbl c' rs')
      (harg : rs (.R arg) = .Vint n)
      (hnth : list_nth_z table (I32.unsigned n) = some lbl)
      (hfind : find_label lbl f.fn_code = some c')
      (hrs : rs' = LTL.undef_regs destroyed_by_jumptable rs) :
      Step ge (.State s f sp (.Ljumptable arg table :: c) rs m) E0
        (.State s f sp c' rs' m)
  | exec_Lreturn (s f stackBlock c rs m m')
      (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m') :
      Step ge (.State s f (.Vptr stackBlock POfs.zero) (.Lreturn :: c) rs m) E0
        (.Returnstate s (LTL.return_regs (parent_locset s) rs) m')
  | exec_function_internal (s f rs m rs' m' stackBlock)
      (halloc : Mem.alloc m 0 f.fn_stacksize = (m', stackBlock))
      (hrs : rs' = LTL.undef_regs destroyed_at_function_entry
        (LTL.call_regs rs)) :
      Step ge (.Callstate s (.Internal f) rs m) E0
        (.State s f (.Vptr stackBlock POfs.zero) f.fn_code rs' m')
  | exec_function_external (s ef args result rs₁ rs₂ m t m')
      (hargs : args = (loc_arguments (ef_sig ef)).map
        (fun p => Locmap.getpair p rs₁))
      (hext : external_call ef (Genv.to_senv ge) args m t result m')
      (hrs : rs₂ = Locmap.setpair (loc_result (ef_sig ef)) result
        (LTL.undef_caller_save_regs rs₁)) :
      Step ge (.Callstate s (.External ef) rs₁ m) t
        (.Returnstate s rs₂ m')
  | exec_return (s f sp rs₀ c rs m) :
      Step ge (.Returnstate (.Stackframe f sp rs₀ c :: s) rs m) E0
        (.State s f sp c rs m)

/-! ## Whole-program semantics -/

/-- `Linear.initial_state`. -/
inductive InitialState (p : program) : State → Prop where
  | initial_state_intro (b f m₀)
      (hmem : Genv.init_mem p = some m₀)
      (hsymbol : Genv.find_symbol (Genv.globalenv p) p.prog_main = some b)
      (hfun : Genv.find_funct_ptr (Genv.globalenv p) b = some f)
      (hsig : funsig f = signature_main) :
      InitialState p (.Callstate [] f (Locmap.init .Vundef) m₀)

/-- `Linear.final_state`. -/
inductive FinalState : State → Int32 → Prop where
  | final_state_intro (rs : locset) (m : Mem) (result : Int32)
      (hresult : Locmap.getpair (map_rpair Loc.R (loc_result signature_main)) rs =
        .Vint result) :
      FinalState (.Returnstate [] rs m) result

/-- `Linear.semantics`. -/
def semantics [ExternalCalls] (p : program) : Smallstep.Semantics :=
  Smallstep.Semantics.ofGenv Step (InitialState p) FinalState
    (Genv.globalenv p)

end Linear
end LCC
