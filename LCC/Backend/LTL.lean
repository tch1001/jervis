/-
  LCC — Lean C Compiler
  Port of CompCert `backend/LTL.v`.

  LTL (Location Transfer Language) is the target of register allocation and
  the source of linearization.  It replaces RTL pseudo-registers with target
  machine registers and abstract stack slots, and groups CFG instructions
  into basic blocks.
-/
import LCC.Common.Smallstep
import LCC.Common.Switch
import LCC.Backend.Conventions

namespace LCC
namespace LTL

/-! ## Abstract syntax -/

/-- `LTL.node`: a control-flow-graph program point. -/
abbrev node := Pos

/-- `LTL.instruction`. -/
inductive Instruction : Type where
  | Lop (op : Operation) (args : List mreg) (res : mreg)
  | Lload (chunk : MemoryChunk) (addr : Addressing) (args : List mreg)
      (dst : mreg)
  | Lgetstack (sl : slot) (ofs : Int) (ty : Typ) (dst : mreg)
  | Lsetstack (src : mreg) (sl : slot) (ofs : Int) (ty : Typ)
  | Lstore (chunk : MemoryChunk) (addr : Addressing) (args : List mreg)
      (src : mreg)
  | Lcall (sig : Signature) (ros : Sum mreg Ident)
  | Ltailcall (sig : Signature) (ros : Sum mreg Ident)
  | Lbuiltin (ef : ExternalFunction) (args : List (BuiltinArg loc))
      (res : BuiltinRes mreg)
  | Lbranch (succ : node)
  | Lcond (cond : Condition) (args : List mreg) (ifso ifnot : node)
  | Ljumptable (arg : mreg) (table : List node)
  | Lreturn
  deriving DecidableEq

/-- `LTL.bblock`: a basic block. -/
abbrev bblock := List Instruction

/-- `LTL.code`: a finite map from CFG nodes to basic blocks. -/
abbrev code := PTree.t bblock

/-- `LTL.function`. -/
structure Function : Type where
  fn_sig : Signature
  fn_stacksize : Int
  fn_code : code
  fn_entrypoint : node

/-- `LTL.fundef`. -/
abbrev fundef := Fundef Function

/-- `LTL.program`. -/
abbrev program := Program fundef Unit

/-- `LTL.funsig`. -/
def funsig : fundef → Signature
  | .Internal f => f.fn_sig
  | .External ef => ef_sig ef

/-! ## Run-time states and calling convention -/

/-- `LTL.genv`. -/
abbrev genv := Genv.T fundef Unit

/-- `LTL.locset`. -/
abbrev locset := Locmap.t

/-- `LTL.call_regs`: construct the callee's entry location set. -/
def call_regs (caller : locset) : locset
  | .R r => caller (.R r)
  | .S .Local _ _ => .Vundef
  | .S .Incoming ofs ty => caller (.S .Outgoing ofs ty)
  | .S .Outgoing _ _ => .Vundef

/-- `LTL.return_regs`: merge the caller and callee location sets on return. -/
def return_regs (caller callee : locset) : locset
  | .R r => if is_callee_save r then caller (.R r) else callee (.R r)
  | .S .Outgoing _ _ => .Vundef
  | .S sl ofs ty => caller (.S sl ofs ty)

/-- `LTL.undef_caller_save_regs`: model registers and outgoing slots
    unpredictably clobbered by an external call. -/
def undef_caller_save_regs (ls : locset) : locset
  | .R r => if is_callee_save r then ls (.R r) else .Vundef
  | .S .Outgoing _ _ => .Vundef
  | .S sl ofs ty => ls (.S sl ofs ty)

/-- `LTL.stackframe`. -/
inductive Stackframe : Type where
  | Stackframe (f : Function) (sp : Val) (ls : locset) (bb : bblock)

/-- `LTL.state`. -/
inductive State : Type where
  | State (stack : List Stackframe) (f : Function) (sp : Val) (pc : node)
      (ls : locset) (m : Mem)
  | Block (stack : List Stackframe) (f : Function) (sp : Val) (bb : bblock)
      (ls : locset) (m : Mem)
  | Callstate (stack : List Stackframe) (f : fundef) (ls : locset) (m : Mem)
  | Returnstate (stack : List Stackframe) (ls : locset) (m : Mem)

/-- `LTL.reglist`. -/
def reglist (rs : locset) (rl : List mreg) : List Val :=
  rl.map fun r => rs (.R r)

/-- `LTL.undef_regs`. -/
def undef_regs : List mreg → locset → locset
  | [], rs => rs
  | r :: rl, rs => Locmap.set (.R r) .Vundef (undef_regs rl rs)

/-- `LTL.destroyed_by_getstack`. -/
def destroyed_by_getstack : slot → List mreg
  | .Incoming => [temp_for_parent_frame]
  | _ => []

/-- `LTL.find_function`. -/
def find_function (ge : genv) (ros : Sum mreg Ident) (rs : locset) :
    Option fundef :=
  match ros with
  | .inl r => Genv.find_funct ge (rs (.R r))
  | .inr id =>
      match Genv.find_symbol ge id with
      | none => none
      | some b => Genv.find_funct_ptr ge b

/-- `LTL.parent_locset`: recover the caller's pre-call location set. -/
def parent_locset : List Stackframe → locset
  | [] => Locmap.init .Vundef
  | .Stackframe _ _ ls _ :: _ => ls

/-! ## Small-step semantics -/

/-- `LTL.step`. -/
inductive Step [ExternalCalls] (ge : genv) : State → Trace → State → Prop where
  | exec_start_block (s f sp pc rs m bb)
      (hcode : PTree.get pc f.fn_code = some bb) :
      Step ge (.State s f sp pc rs m) E0 (.Block s f sp bb rs m)
  | exec_Lop (s f sp op args res bb rs m v rs')
      (heval : eval_operation ge sp op (reglist rs args) m = some v)
      (hrs : rs' = Locmap.set (.R res) v
        (undef_regs (destroyed_by_op op) rs)) :
      Step ge (.Block s f sp (.Lop op args res :: bb) rs m) E0
        (.Block s f sp bb rs' m)
  | exec_Lload (s f sp chunk addr args dst bb rs m a v rs')
      (haddr : eval_addressing ge sp addr (reglist rs args) = some a)
      (hload : Mem.loadv chunk m a = some v)
      (hrs : rs' = Locmap.set (.R dst) v
        (undef_regs (destroyed_by_load chunk addr) rs)) :
      Step ge (.Block s f sp (.Lload chunk addr args dst :: bb) rs m) E0
        (.Block s f sp bb rs' m)
  | exec_Lgetstack (s f sp sl ofs ty dst bb rs m rs')
      (hrs : rs' = Locmap.set (.R dst) (rs (.S sl ofs ty))
        (undef_regs (destroyed_by_getstack sl) rs)) :
      Step ge (.Block s f sp (.Lgetstack sl ofs ty dst :: bb) rs m) E0
        (.Block s f sp bb rs' m)
  | exec_Lsetstack (s f sp src sl ofs ty bb rs m rs')
      (hrs : rs' = Locmap.set (.S sl ofs ty) (rs (.R src))
        (undef_regs (destroyed_by_setstack ty) rs)) :
      Step ge (.Block s f sp (.Lsetstack src sl ofs ty :: bb) rs m) E0
        (.Block s f sp bb rs' m)
  | exec_Lstore (s f sp chunk addr args src bb rs m a rs' m')
      (haddr : eval_addressing ge sp addr (reglist rs args) = some a)
      (hstore : Mem.storev chunk m a (rs (.R src)) = some m')
      (hrs : rs' = undef_regs (destroyed_by_store chunk addr) rs) :
      Step ge (.Block s f sp (.Lstore chunk addr args src :: bb) rs m) E0
        (.Block s f sp bb rs' m')
  | exec_Lcall (s f sp sig ros bb rs m fd)
      (hfind : find_function ge ros rs = some fd)
      (hsig : funsig fd = sig) :
      Step ge (.Block s f sp (.Lcall sig ros :: bb) rs m) E0
        (.Callstate (.Stackframe f sp rs bb :: s) fd rs m)
  | exec_Ltailcall (s f stackBlock sig ros bb rs m fd rs' m')
      (hrs : rs' = return_regs (parent_locset s) rs)
      (hfind : find_function ge ros rs' = some fd)
      (hsig : funsig fd = sig)
      (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m') :
      Step ge
        (.Block s f (.Vptr stackBlock POfs.zero) (.Ltailcall sig ros :: bb) rs m)
        E0 (.Callstate s fd rs' m')
  | exec_Lbuiltin (s f sp ef args res bb rs m vargs t vres rs' m')
      (hargs : EvalBuiltinArgs (Genv.to_senv ge) (fun l => rs l)
        sp m args vargs)
      (hext : external_call ef (Genv.to_senv ge) vargs m t vres m')
      (hrs : rs' = Locmap.setres res vres
        (undef_regs (destroyed_by_builtin ef) rs)) :
      Step ge (.Block s f sp (.Lbuiltin ef args res :: bb) rs m) t
        (.Block s f sp bb rs' m')
  | exec_Lbranch (s f sp pc bb rs m) :
      Step ge (.Block s f sp (.Lbranch pc :: bb) rs m) E0
        (.State s f sp pc rs m)
  | exec_Lcond (s f sp cond args pc₁ pc₂ bb rs b pc rs' m)
      (heval : eval_condition cond (reglist rs args) m = some b)
      (hpc : pc = if b then pc₁ else pc₂)
      (hrs : rs' = undef_regs (destroyed_by_cond cond) rs) :
      Step ge (.Block s f sp (.Lcond cond args pc₁ pc₂ :: bb) rs m) E0
        (.State s f sp pc rs' m)
  | exec_Ljumptable (s f sp arg table bb rs m n pc rs')
      (harg : rs (.R arg) = .Vint n)
      (hnth : list_nth_z table (I32.unsigned n) = some pc)
      (hrs : rs' = undef_regs destroyed_by_jumptable rs) :
      Step ge (.Block s f sp (.Ljumptable arg table :: bb) rs m) E0
        (.State s f sp pc rs' m)
  | exec_Lreturn (s f stackBlock bb rs m m')
      (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m') :
      Step ge (.Block s f (.Vptr stackBlock POfs.zero) (.Lreturn :: bb) rs m) E0
        (.Returnstate s (return_regs (parent_locset s) rs) m')
  | exec_function_internal (s f rs m m' stackBlock rs')
      (halloc : Mem.alloc m 0 f.fn_stacksize = (m', stackBlock))
      (hrs : rs' = undef_regs destroyed_at_function_entry (call_regs rs)) :
      Step ge (.Callstate s (.Internal f) rs m) E0
        (.State s f (.Vptr stackBlock POfs.zero) f.fn_entrypoint rs' m')
  | exec_function_external (s ef t args result rs m rs' m')
      (hargs : args = (loc_arguments (ef_sig ef)).map
        (fun p => Locmap.getpair p rs))
      (hext : external_call ef (Genv.to_senv ge) args m t result m')
      (hrs : rs' = Locmap.setpair (loc_result (ef_sig ef)) result
        (undef_caller_save_regs rs)) :
      Step ge (.Callstate s (.External ef) rs m) t (.Returnstate s rs' m')
  | exec_return (f sp rs₁ bb s rs m) :
      Step ge (.Returnstate (.Stackframe f sp rs₁ bb :: s) rs m) E0
        (.Block s f sp bb rs m)

/-! ## Whole-program semantics -/

/-- `LTL.initial_state`. -/
inductive InitialState (p : program) : State → Prop where
  | initial_state_intro (b f m₀)
      (hmem : Genv.init_mem p = some m₀)
      (hsymbol : Genv.find_symbol (Genv.globalenv p) p.prog_main = some b)
      (hfun : Genv.find_funct_ptr (Genv.globalenv p) b = some f)
      (hsig : funsig f = signature_main) :
      InitialState p (.Callstate [] f (Locmap.init .Vundef) m₀)

/-- `LTL.final_state`. -/
inductive FinalState : State → Int32 → Prop where
  | final_state_intro (rs : locset) (m : Mem) (result : Int32)
      (hresult : Locmap.getpair (map_rpair Loc.R (loc_result signature_main)) rs =
        .Vint result) :
      FinalState (.Returnstate [] rs m) result

/-- `LTL.semantics`. -/
def semantics [ExternalCalls] (p : program) : Smallstep.Semantics :=
  Smallstep.Semantics.ofGenv Step (InitialState p) FinalState
    (Genv.globalenv p)

/-! ## Operations over LTL -/

/-- `LTL.successors_block`: possible CFG successors of a basic block. -/
def successors_block : bblock → List node
  | [] => []
  | .Ltailcall _ _ :: _ => []
  | .Lbranch succ :: _ => [succ]
  | .Lcond _ _ ifso ifnot :: _ => [ifso, ifnot]
  | .Ljumptable _ table :: _ => table
  | .Lreturn :: _ => []
  | _ :: rest => successors_block rest

end LTL
end LCC
