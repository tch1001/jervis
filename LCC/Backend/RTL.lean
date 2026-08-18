/-
  LCC — Lean C Compiler
  Port of CompCert `backend/RTL.v`.

  RTL is CompCert's first control-flow-graph intermediate language.  Its
  instructions operate on an unbounded supply of pseudo-registers and name
  their successor nodes explicitly.
-/
import LCC.Common.Smallstep
import LCC.Common.Switch
import LCC.Common.Builtins
import LCC.Common.Linking
import LCC.Backend.Registers
import LCC.X86.Op

namespace LCC
namespace RTL

/-! ## Abstract syntax -/

/-- `RTL.node`: a control-flow-graph program point. -/
abbrev node := Pos

/-- `RTL.instruction`. -/
inductive Instruction : Type where
  | Inop (succ : node)
  | Iop (op : Operation) (args : List reg) (dest : reg) (succ : node)
  | Iload (chunk : MemoryChunk) (addr : Addressing) (args : List reg)
      (dest : reg) (succ : node)
  | Istore (chunk : MemoryChunk) (addr : Addressing) (args : List reg)
      (src : reg) (succ : node)
  | Icall (sig : Signature) (fn : Sum reg Ident) (args : List reg)
      (dest : reg) (succ : node)
  | Itailcall (sig : Signature) (fn : Sum reg Ident) (args : List reg)
  | Ibuiltin (ef : ExternalFunction) (args : List (BuiltinArg reg))
      (dest : BuiltinRes reg) (succ : node)
  | Icond (cond : Condition) (args : List reg) (ifso ifnot : node)
  | Ijumptable (arg : reg) (table : List node)
  | Ireturn (result : Option reg)
  deriving DecidableEq

/-- `RTL.code`: a finite map from CFG nodes to instructions. -/
abbrev code := PTree.t Instruction

/-- `RTL.function`. -/
structure Function : Type where
  fn_sig : Signature
  fn_params : List reg
  fn_stacksize : Int
  fn_code : code
  fn_entrypoint : node

/-- `RTL.fundef`. -/
abbrev fundef := Fundef Function

/-- `RTL.program`. -/
abbrev program := Program fundef Unit

/-- `RTL.funsig`. -/
def funsig : fundef → Signature
  | .Internal f => f.fn_sig
  | .External ef => ef_sig ef

/-! ## Run-time states -/

/-- `RTL.genv`. -/
abbrev genv := Genv.T fundef Unit

/-- `RTL.regset`. -/
abbrev regset := Regmap.t Val

/-- `RTL.init_regs`.  Extra values and extra parameter registers are ignored,
    matching CompCert's simultaneous pattern match. -/
def init_regs (values : List Val) : List reg → regset
  | r :: rs =>
      match values with
      | v :: vs => Regmap.set r v (init_regs vs rs)
      | [] => Regmap.init .Vundef
  | [] => Regmap.init .Vundef

/-- `RTL.stackframe`. -/
inductive Stackframe : Type where
  | Stackframe (res : reg) (f : Function) (sp : Val) (pc : node) (rs : regset)

/-- `RTL.state`. -/
inductive State : Type where
  | State (stack : List Stackframe) (f : Function) (sp : Val) (pc : node)
      (rs : regset) (m : Mem)
  | Callstate (stack : List Stackframe) (f : fundef) (args : List Val) (m : Mem)
  | Returnstate (stack : List Stackframe) (v : Val) (m : Mem)

/-- `RTL.find_function`. -/
def find_function (ge : genv) (ros : Sum reg Ident) (rs : regset) :
    Option fundef :=
  match ros with
  | .inl r => Genv.find_funct ge (rs # r)
  | .inr id =>
      match Genv.find_symbol ge id with
      | none => none
      | some b => Genv.find_funct_ptr ge b

/-! ## Small-step semantics -/

/-- `RTL.step`. -/
inductive Step [ExternalCalls] (ge : genv) : State → Trace → State → Prop where
  | exec_Inop (s f sp pc rs m pc')
      (hcode : PTree.get pc f.fn_code = some (.Inop pc')) :
      Step ge (.State s f sp pc rs m) E0 (.State s f sp pc' rs m)
  | exec_Iop (s f sp pc rs m op args res pc' v)
      (hcode : PTree.get pc f.fn_code = some (.Iop op args res pc'))
      (heval : eval_operation ge sp op (rs ## args) m = some v) :
      Step ge (.State s f sp pc rs m) E0
        (.State s f sp pc' (rs # res <- v) m)
  | exec_Iload (s f sp pc rs m chunk addr args dst pc' a v)
      (hcode : PTree.get pc f.fn_code = some (.Iload chunk addr args dst pc'))
      (haddr : eval_addressing ge sp addr (rs ## args) = some a)
      (hload : Mem.loadv chunk m a = some v) :
      Step ge (.State s f sp pc rs m) E0
        (.State s f sp pc' (rs # dst <- v) m)
  | exec_Istore (s f sp pc rs m chunk addr args src pc' a m')
      (hcode : PTree.get pc f.fn_code = some (.Istore chunk addr args src pc'))
      (haddr : eval_addressing ge sp addr (rs ## args) = some a)
      (hstore : Mem.storev chunk m a (rs # src) = some m') :
      Step ge (.State s f sp pc rs m) E0 (.State s f sp pc' rs m')
  | exec_Icall (s f sp pc rs m sig ros args res pc' fd)
      (hcode : PTree.get pc f.fn_code = some (.Icall sig ros args res pc'))
      (hfind : find_function ge ros rs = some fd)
      (hsig : funsig fd = sig) :
      Step ge (.State s f sp pc rs m) E0
        (.Callstate (.Stackframe res f sp pc' rs :: s) fd (rs ## args) m)
  | exec_Itailcall (s f stackBlock pc rs m sig ros args fd m')
      (hcode : PTree.get pc f.fn_code = some (.Itailcall sig ros args))
      (hfind : find_function ge ros rs = some fd)
      (hsig : funsig fd = sig)
      (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m') :
      Step ge (.State s f (.Vptr stackBlock POfs.zero) pc rs m) E0
        (.Callstate s fd (rs ## args) m')
  | exec_Ibuiltin (s f sp pc rs m ef args res pc' vargs t vres m')
      (hcode : PTree.get pc f.fn_code = some (.Ibuiltin ef args res pc'))
      (hargs : EvalBuiltinArgs (Genv.to_senv ge) (fun r => rs # r)
        sp m args vargs)
      (hext : external_call ef (Genv.to_senv ge) vargs m t vres m') :
      Step ge (.State s f sp pc rs m) t
        (.State s f sp pc' (regmap_setres res vres rs) m')
  | exec_Icond (s f sp pc rs m cond args ifso ifnot b pc')
      (hcode : PTree.get pc f.fn_code = some (.Icond cond args ifso ifnot))
      (heval : eval_condition cond (rs ## args) m = some b)
      (hpc : pc' = if b then ifso else ifnot) :
      Step ge (.State s f sp pc rs m) E0 (.State s f sp pc' rs m)
  | exec_Ijumptable (s f sp pc rs m arg table n pc')
      (hcode : PTree.get pc f.fn_code = some (.Ijumptable arg table))
      (harg : rs # arg = .Vint n)
      (hnth : list_nth_z table (I32.unsigned n) = some pc') :
      Step ge (.State s f sp pc rs m) E0 (.State s f sp pc' rs m)
  | exec_Ireturn (s f stackBlock pc rs m result m')
      (hcode : PTree.get pc f.fn_code = some (.Ireturn result))
      (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m') :
      Step ge (.State s f (.Vptr stackBlock POfs.zero) pc rs m) E0
        (.Returnstate s (regmap_optget result .Vundef rs) m')
  | exec_function_internal (s f args m m' stackBlock)
      (hargs : Val.has_argtype_list args f.fn_sig.sig_args)
      (halloc : Mem.alloc m 0 f.fn_stacksize = (m', stackBlock)) :
      Step ge (.Callstate s (.Internal f) args m) E0
        (.State s f (.Vptr stackBlock POfs.zero) f.fn_entrypoint
          (init_regs args f.fn_params) m')
  | exec_function_external (s ef args res t m m')
      (hext : external_call ef (Genv.to_senv ge) args m t res m') :
      Step ge (.Callstate s (.External ef) args m) t (.Returnstate s res m')
  | exec_return (res f sp pc rs s vres m) :
      Step ge (.Returnstate (.Stackframe res f sp pc rs :: s) vres m) E0
        (.State s f sp pc (rs # res <- vres) m)

/-- `RTL.exec_Iop'`: variant convenient when the resulting register map has
    already been named. -/
theorem exec_Iop' [ExternalCalls] (ge : genv)
    (s f sp pc rs m op args res pc' rs' v)
    (hcode : PTree.get pc f.fn_code = some (.Iop op args res pc'))
    (heval : eval_operation ge sp op (rs ## args) m = some v)
    (hrs : rs' = rs # res <- v) :
    Step ge (.State s f sp pc rs m) E0 (.State s f sp pc' rs' m) := by
  subst rs'
  exact .exec_Iop s f sp pc rs m op args res pc' v hcode heval

/-- `RTL.exec_Iload'`: named-register-map variant of `exec_Iload`. -/
theorem exec_Iload' [ExternalCalls] (ge : genv)
    (s f sp pc rs m chunk addr args dst pc' rs' a v)
    (hcode : PTree.get pc f.fn_code = some (.Iload chunk addr args dst pc'))
    (haddr : eval_addressing ge sp addr (rs ## args) = some a)
    (hload : Mem.loadv chunk m a = some v)
    (hrs : rs' = rs # dst <- v) :
    Step ge (.State s f sp pc rs m) E0 (.State s f sp pc' rs' m) := by
  subst rs'
  exact .exec_Iload s f sp pc rs m chunk addr args dst pc' a v
    hcode haddr hload

/-! ## Whole-program semantics -/

/-- `RTL.initial_state`. -/
inductive InitialState (p : program) : State → Prop where
  | initial_state_intro (b f m₀)
      (hmem : Genv.init_mem p = some m₀)
      (hsymbol : Genv.find_symbol (Genv.globalenv p) p.prog_main = some b)
      (hfun : Genv.find_funct_ptr (Genv.globalenv p) b = some f)
      (hsig : funsig f = signature_main) :
      InitialState p (.Callstate [] f [] m₀)

/-- `RTL.final_state`. -/
inductive FinalState : State → Int32 → Prop where
  | final_state_intro (result : Int32) (m : Mem) :
      FinalState (.Returnstate [] (.Vint result) m) result

/-- `RTL.semantics`. -/
def semantics [ExternalCalls] (p : program) : Smallstep.Semantics :=
  Smallstep.Semantics.ofGenv Step (InitialState p) FinalState
    (Genv.globalenv p)

/-- `RTL.semantics_receptive`. -/
theorem semantics_receptive [ExternalCalls] (p : program) :
    Smallstep.Receptive (semantics p) := by
  constructor
  · intro state t₁ state₁ t₂ hstep hmatch
    change Step (Genv.globalenv p) state t₁ state₁ at hstep
    change MatchTraces (Genv.to_senv (Genv.globalenv p)) t₁ t₂ at hmatch
    have silent (ht : t₁ = E0) :
        ∃ state₂, Step (Genv.globalenv p) state t₂ state₂ := by
      subst t₁
      cases hmatch
      exact ⟨state₁, hstep⟩
    cases hstep with
    | exec_Ibuiltin s f sp pc rs m ef args res pc' vargs t vres m'
        hcode hargs hext =>
        obtain ⟨vres₂, m₂, hext₂⟩ :=
          external_call_receptive ef _ _ _ _ _ _ _ hext hmatch
        exact ⟨.State s f sp pc' (regmap_setres res vres₂ rs) m₂,
          .exec_Ibuiltin s f sp pc rs m ef args res pc' vargs t₂ vres₂ m₂
            hcode hargs hext₂⟩
    | exec_function_external s ef args res t m m' hext =>
        obtain ⟨res₂, m₂, hext₂⟩ :=
          external_call_receptive ef _ _ _ _ _ _ _ hext hmatch
        exact ⟨.Returnstate s res₂ m₂,
          .exec_function_external s ef args res₂ t₂ m m₂ hext₂⟩
    | _ => exact silent rfl
  · intro state t state' hstep
    change Step (Genv.globalenv p) state t state' at hstep
    cases hstep with
    | exec_Ibuiltin _ _ _ _ _ m ef _ _ _ vargs t vres m' _ _ hext =>
        exact external_call_trace_length ef _ vargs m t vres m' hext
    | exec_function_external _ ef args res t m m' hext =>
        exact external_call_trace_length ef _ args m t res m' hext
    | _ => simp [E0]

/-! ## Operations on RTL syntax -/

/-- `RTL.transf_function`: transform every instruction of a function. -/
def transf_function (transf : node → Instruction → Instruction)
    (f : Function) : Function :=
  { fn_sig := f.fn_sig
    fn_params := f.fn_params
    fn_stacksize := f.fn_stacksize
    fn_code := PTree.map transf f.fn_code
    fn_entrypoint := f.fn_entrypoint }

/-- `RTL.successors_instr`. -/
def successors_instr : Instruction → List node
  | .Inop succ => [succ]
  | .Iop _ _ _ succ => [succ]
  | .Iload _ _ _ _ succ => [succ]
  | .Istore _ _ _ _ succ => [succ]
  | .Icall _ _ _ _ succ => [succ]
  | .Itailcall _ _ _ => []
  | .Ibuiltin _ _ _ succ => [succ]
  | .Icond _ _ ifso ifnot => [ifso, ifnot]
  | .Ijumptable _ table => table
  | .Ireturn _ => []

/-- `RTL.successors_map`. -/
def successors_map (f : Function) : PTree.t (List node) :=
  PTree.map1 successors_instr f.fn_code

/-- `RTL.instr_uses`: pseudo-registers read by an instruction. -/
def instr_uses : Instruction → List reg
  | .Inop _ => []
  | .Iop _ args _ _ => args
  | .Iload _ _ args _ _ => args
  | .Istore _ _ args src _ => src :: args
  | .Icall _ (.inl r) args _ _ => r :: args
  | .Icall _ (.inr _) args _ _ => args
  | .Itailcall _ (.inl r) args => r :: args
  | .Itailcall _ (.inr _) args => args
  | .Ibuiltin _ args _ _ => params_of_builtin_args args
  | .Icond _ args _ _ => args
  | .Ijumptable arg _ => [arg]
  | .Ireturn none => []
  | .Ireturn (some arg) => [arg]

/-- `RTL.instr_defs`: pseudo-register defined by an instruction, if it has
    one scalar result. -/
def instr_defs : Instruction → Option reg
  | .Iop _ _ res _ => some res
  | .Iload _ _ _ dst _ => some dst
  | .Icall _ _ _ res _ => some res
  | .Ibuiltin _ _ (.BR r) _ => some r
  | _ => none

/-! ## Maximum CFG node -/

/-- Maximum on positive numbers, written locally because LCC's `Pos` order
    deliberately does not install a global `Max` instance. -/
private def posMax (x y : Pos) : Pos := if Pos.le x y then y else x

private theorem le_posMax_left (x y : Pos) : Pos.le x (posMax x y) := by
  unfold posMax
  split <;> rename_i h
  · exact h
  · exact Pos.le_refl x

private theorem le_posMax_right (x y : Pos) : Pos.le y (posMax x y) := by
  unfold posMax
  split <;> rename_i h
  · exact Pos.le_refl y
  · unfold Pos.le at h ⊢
    omega

private theorem fold_posMax_bound (l : List Pos) {r base : Pos}
    (h : r ∈ l ∨ Pos.le r base) :
    Pos.le r (l.foldl posMax base) := by
  induction l generalizing base with
  | nil => simpa using h
  | cons a l ih =>
      simp only [List.foldl_cons]
      apply ih
      rcases h with hmem | hbase
      · rcases List.mem_cons.mp hmem with rfl | htail
        · exact Or.inr (le_posMax_right base r)
        · exact Or.inl htail
      · exact Or.inr (Pos.le_trans hbase (le_posMax_left base a))

private theorem fold_posMax_acc (l : List Pos) (base : Pos) :
    Pos.le base (l.foldl posMax base) :=
  fold_posMax_bound l (Or.inr (Pos.le_refl base))

private theorem fold_posMax_entries_acc {A : Type} (l : List (Pos × A))
    (base : Pos) :
    Pos.le base (l.foldl (fun acc entry => posMax acc entry.1) base) := by
  induction l generalizing base with
  | nil => exact Pos.le_refl base
  | cons entry tail ih =>
      exact Pos.le_trans (le_posMax_left base entry.1)
        (ih (posMax base entry.1))

private theorem fold_posMax_keys_bound {A : Type} (l : List (Pos × A))
    {key : Pos} {value : A} (base : Pos) (hmem : (key, value) ∈ l) :
    Pos.le key
      (l.foldl (fun acc entry => posMax acc entry.1) base) := by
  induction l generalizing base with
  | nil => cases hmem
  | cons entry l ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with heq | htail
      · cases heq
        exact Pos.le_trans (le_posMax_right base key)
          (fold_posMax_entries_acc l (posMax base key))
      · exact ih (posMax base entry.1) htail

/-- `RTL.max_pc_function`. -/
def max_pc_function (f : Function) : Pos :=
  PTree.fold (fun current pc _ => posMax current pc) f.fn_code .xH

/-- `RTL.max_pc_function_sound`. -/
theorem max_pc_function_sound (f : Function) (pc : node) (i : Instruction)
    (hcode : PTree.get pc f.fn_code = some i) :
    Pos.le pc (max_pc_function f) := by
  unfold max_pc_function
  rw [PTree.fold_spec]
  exact fold_posMax_keys_bound (PTree.elements f.fn_code) (base := .xH)
    (PTree.elements_correct _ _ _ hcode)

/-! ## Maximum pseudo-register -/

/-- `RTL.max_reg_instr`. -/
def max_reg_instr (m : Pos) (_pc : node) : Instruction → Pos
  | .Inop _ => m
  | .Iop _ args res _ => args.foldl posMax (posMax res m)
  | .Iload _ _ args dst _ => args.foldl posMax (posMax dst m)
  | .Istore _ _ args src _ => args.foldl posMax (posMax src m)
  | .Icall _ (.inl r) args res _ =>
      args.foldl posMax (posMax r (posMax res m))
  | .Icall _ (.inr _) args res _ => args.foldl posMax (posMax res m)
  | .Itailcall _ (.inl r) args => args.foldl posMax (posMax r m)
  | .Itailcall _ (.inr _) args => args.foldl posMax m
  | .Ibuiltin _ args res _ =>
      (params_of_builtin_args args).foldl posMax
        ((params_of_builtin_res res).foldl posMax m)
  | .Icond _ args _ _ => args.foldl posMax m
  | .Ijumptable arg _ => posMax arg m
  | .Ireturn none => m
  | .Ireturn (some arg) => posMax arg m

/-- `RTL.max_reg_function`. -/
def max_reg_function (f : Function) : Pos :=
  posMax
    (PTree.fold max_reg_instr f.fn_code .xH)
    (f.fn_params.foldl posMax .xH)

/-- `RTL.max_reg_instr_ge`. -/
theorem max_reg_instr_ge (m : Pos) (pc : node) (i : Instruction) :
    Pos.le m (max_reg_instr m pc i) := by
  cases i with
  | Inop => exact Pos.le_refl m
  | Iop op args res succ =>
      exact fold_posMax_bound args
        (Or.inr (le_posMax_right res m))
  | Iload chunk addr args dst succ =>
      exact fold_posMax_bound args
        (Or.inr (le_posMax_right dst m))
  | Istore chunk addr args src succ =>
      exact fold_posMax_bound args
        (Or.inr (le_posMax_right src m))
  | Icall sig ros args res succ =>
      cases ros with
      | inl r =>
          exact fold_posMax_bound args
            (Or.inr (Pos.le_trans
              (le_posMax_right res m)
              (le_posMax_right r (posMax res m))))
      | inr id =>
          exact fold_posMax_bound args
            (Or.inr (le_posMax_right res m))
  | Itailcall sig ros args =>
      cases ros with
      | inl r =>
          exact fold_posMax_bound args
            (Or.inr (le_posMax_right r m))
      | inr id => exact fold_posMax_acc args m
  | Ibuiltin ef args res succ =>
      exact Pos.le_trans
        (fold_posMax_acc (params_of_builtin_res res) m)
        (fold_posMax_acc (params_of_builtin_args args)
          ((params_of_builtin_res res).foldl posMax m))
  | Icond cond args ifso ifnot => exact fold_posMax_acc args m
  | Ijumptable arg table => exact le_posMax_right arg m
  | Ireturn result =>
      cases result with
      | none => exact Pos.le_refl m
      | some arg => exact le_posMax_right arg m

/-- `RTL.max_reg_instr_def`. -/
theorem max_reg_instr_def (m : Pos) (pc : node) (i : Instruction) (r : reg)
    (hdef : instr_defs i = some r) :
    Pos.le r (max_reg_instr m pc i) := by
  cases i with
  | Inop succ => simp [instr_defs] at hdef
  | Iop op args res succ =>
      simp only [instr_defs] at hdef
      have hr : res = r := Option.some.inj hdef
      subst r
      exact fold_posMax_bound args
        (Or.inr (le_posMax_left res m))
  | Iload chunk addr args dst succ =>
      simp only [instr_defs] at hdef
      have hr : dst = r := Option.some.inj hdef
      subst r
      exact fold_posMax_bound args
        (Or.inr (le_posMax_left dst m))
  | Istore => simp [instr_defs] at hdef
  | Icall sig ros args res succ =>
      simp only [instr_defs] at hdef
      have hr : res = r := Option.some.inj hdef
      subst r
      cases ros with
      | inl fn =>
          exact fold_posMax_bound args
            (Or.inr (Pos.le_trans (le_posMax_left res m)
              (le_posMax_right fn (posMax res m))))
      | inr id =>
          exact fold_posMax_bound args (Or.inr (le_posMax_left res m))
  | Itailcall => simp [instr_defs] at hdef
  | Ibuiltin ef args result succ =>
      cases result with
      | BR x =>
          simp only [instr_defs] at hdef
          have hr : x = r := Option.some.inj hdef
          subst r
          exact fold_posMax_bound (params_of_builtin_args args)
            (Or.inr (fold_posMax_bound (params_of_builtin_res (.BR x))
              (Or.inl (by simp [params_of_builtin_res]))))
      | BR_none => simp [instr_defs] at hdef
      | BR_splitlong hi lo => simp [instr_defs] at hdef
  | Icond => simp [instr_defs] at hdef
  | Ijumptable => simp [instr_defs] at hdef
  | Ireturn => simp [instr_defs] at hdef

/-- `RTL.max_reg_instr_uses`. -/
theorem max_reg_instr_uses (m : Pos) (pc : node) (i : Instruction) (r : reg)
    (huse : r ∈ instr_uses i) :
    Pos.le r (max_reg_instr m pc i) := by
  cases i with
  | Inop succ => simp [instr_uses] at huse
  | Iop op args res succ =>
      exact fold_posMax_bound args (Or.inl huse)
  | Iload chunk addr args dst succ =>
      exact fold_posMax_bound args (Or.inl huse)
  | Istore chunk addr args src succ =>
      simp only [instr_uses, List.mem_cons] at huse
      rcases huse with rfl | hmem
      · exact fold_posMax_bound args (Or.inr (le_posMax_left r m))
      · exact fold_posMax_bound args (Or.inl hmem)
  | Icall sig ros args res succ =>
      cases ros with
      | inl fn =>
          simp only [instr_uses, List.mem_cons] at huse
          rcases huse with rfl | hmem
          · exact fold_posMax_bound args
              (Or.inr (le_posMax_left r (posMax res m)))
          · exact fold_posMax_bound args (Or.inl hmem)
      | inr id => exact fold_posMax_bound args (Or.inl huse)
  | Itailcall sig ros args =>
      cases ros with
      | inl fn =>
          simp only [instr_uses, List.mem_cons] at huse
          rcases huse with rfl | hmem
          · exact fold_posMax_bound args (Or.inr (le_posMax_left r m))
          · exact fold_posMax_bound args (Or.inl hmem)
      | inr id => exact fold_posMax_bound args (Or.inl huse)
  | Ibuiltin ef args result succ =>
      exact fold_posMax_bound (params_of_builtin_args args) (Or.inl huse)
  | Icond cond args ifso ifnot =>
      exact fold_posMax_bound args (Or.inl huse)
  | Ijumptable arg table =>
      simp only [instr_uses, List.mem_singleton] at huse
      subst r
      exact le_posMax_left arg m
  | Ireturn result =>
      cases result with
      | none => simp [instr_uses] at huse
      | some arg =>
          simp only [instr_uses, List.mem_singleton] at huse
          subst r
          exact le_posMax_left arg m

private theorem fold_max_reg_entries_acc
    (entries : List (node × Instruction)) (base : Pos) :
    Pos.le base
      (entries.foldl
        (fun acc entry => max_reg_instr acc entry.1 entry.2) base) := by
  induction entries generalizing base with
  | nil => exact Pos.le_refl base
  | cons entry tail ih =>
      exact Pos.le_trans (max_reg_instr_ge base entry.1 entry.2)
        (ih (max_reg_instr base entry.1 entry.2))

private theorem fold_max_reg_entries_def
    (entries : List (node × Instruction)) (base : Pos)
    {pc : node} {i : Instruction} {r : reg}
    (hmem : (pc, i) ∈ entries) (hdef : instr_defs i = some r) :
    Pos.le r
      (entries.foldl
        (fun acc entry => max_reg_instr acc entry.1 entry.2) base) := by
  induction entries generalizing base with
  | nil => cases hmem
  | cons entry tail ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with heq | htail
      · cases heq
        exact Pos.le_trans (max_reg_instr_def base pc i r hdef)
          (fold_max_reg_entries_acc tail (max_reg_instr base pc i))
      · exact ih (max_reg_instr base entry.1 entry.2) htail

private theorem fold_max_reg_entries_use
    (entries : List (node × Instruction)) (base : Pos)
    {pc : node} {i : Instruction} {r : reg}
    (hmem : (pc, i) ∈ entries) (huse : r ∈ instr_uses i) :
    Pos.le r
      (entries.foldl
        (fun acc entry => max_reg_instr acc entry.1 entry.2) base) := by
  induction entries generalizing base with
  | nil => cases hmem
  | cons entry tail ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with heq | htail
      · cases heq
        exact Pos.le_trans (max_reg_instr_uses base pc i r huse)
          (fold_max_reg_entries_acc tail (max_reg_instr base pc i))
      · exact ih (max_reg_instr base entry.1 entry.2) htail

/-- `RTL.max_reg_function_def`: every instruction result is bounded by the
    function's computed maximum pseudo-register. -/
theorem max_reg_function_def (f : Function) (pc : node) (i : Instruction)
    (r : reg) (hcode : PTree.get pc f.fn_code = some i)
    (hdef : instr_defs i = some r) :
    Pos.le r (max_reg_function f) := by
  have htree : Pos.le r (PTree.fold max_reg_instr f.fn_code .xH) := by
    rw [PTree.fold_spec]
    exact fold_max_reg_entries_def (PTree.elements f.fn_code) .xH
      (PTree.elements_correct _ _ _ hcode) hdef
  exact Pos.le_trans htree
    (le_posMax_left (PTree.fold max_reg_instr f.fn_code .xH)
      (f.fn_params.foldl posMax .xH))

/-- `RTL.max_reg_function_use`: every instruction operand is bounded by the
    function's computed maximum pseudo-register. -/
theorem max_reg_function_use (f : Function) (pc : node) (i : Instruction)
    (r : reg) (hcode : PTree.get pc f.fn_code = some i)
    (huse : r ∈ instr_uses i) :
    Pos.le r (max_reg_function f) := by
  have htree : Pos.le r (PTree.fold max_reg_instr f.fn_code .xH) := by
    rw [PTree.fold_spec]
    exact fold_max_reg_entries_use (PTree.elements f.fn_code) .xH
      (PTree.elements_correct _ _ _ hcode) huse
  exact Pos.le_trans htree
    (le_posMax_left (PTree.fold max_reg_instr f.fn_code .xH)
      (f.fn_params.foldl posMax .xH))

/-- `RTL.max_reg_function_params`: every function parameter is bounded by
    the function's computed maximum pseudo-register. -/
theorem max_reg_function_params (f : Function) (r : reg)
    (hparam : r ∈ f.fn_params) :
    Pos.le r (max_reg_function f) := by
  have hparams : Pos.le r (f.fn_params.foldl posMax .xH) :=
    fold_posMax_bound f.fn_params (Or.inl hparam)
  exact Pos.le_trans hparams
    (le_posMax_right (PTree.fold max_reg_instr f.fn_code .xH)
      (f.fn_params.foldl posMax .xH))

/-! ## Recognition of known runtime calls -/

/-- `RTL.defmap`. -/
abbrev defmap := PTree.t (Globdef fundef Unit)

/-- `RTL.is_known_runtime_function`. -/
def is_known_runtime_function (dm : defmap) (ros : Sum reg Ident) :
    Option builtin_function :=
  match ros with
  | .inl _ => none
  | .inr id =>
      match PTree.get id dm with
      | some (.Gfun (.External (.EF_runtime name sg))) =>
          lookup_builtin_function name sg
      | _ => none

/-- `RTL.is_known_runtime_function_sound`. -/
theorem is_known_runtime_function_sound
    (cu prog : program) (ros : Sum reg Ident) (bf : builtin_function)
    (rs : regset) (fd : fundef)
    (hknown : is_known_runtime_function (prog_defmap cu) ros = some bf)
    (horder : linkorder cu prog)
    (hfind : find_function (Genv.globalenv prog) ros rs = some fd) :
    ∃ name sg, fd = .External (.EF_runtime name sg) ∧
      lookup_builtin_function name sg = some bf := by
  cases ros with
  | inl r => simp [is_known_runtime_function] at hknown
  | inr id =>
      cases hcu : PTree.get id (prog_defmap cu) with
      | none => simp [is_known_runtime_function, hcu] at hknown
      | some gd =>
          cases gd with
          | Gvar gv => simp [is_known_runtime_function, hcu] at hknown
          | Gfun sourceFd =>
              cases sourceFd with
              | Internal sourceFn =>
                  simp [is_known_runtime_function, hcu] at hknown
              | External ef =>
                  cases ef with
                  | EF_runtime name sg =>
                      simp only [is_known_runtime_function, hcu] at hknown
                      obtain ⟨targetGd, htarget, hlink⟩ :=
                        prog_defmap_linkorder cu prog id
                          (.Gfun (.External (.EF_runtime name sg)))
                          horder hcu
                      cases hlink with
                      | fun_def hfd =>
                          cases hfd with
                          | refl =>
                              obtain ⟨b, hsymbol, hdef⟩ :=
                                (Genv.find_def_symbol prog).mp htarget
                              have hptr :
                                  Genv.find_funct_ptr (Genv.globalenv prog) b =
                                    some (.External (.EF_runtime name sg)) :=
                                Genv.find_funct_ptr_iff.mpr hdef
                              simp only [find_function, hsymbol, hptr] at hfind
                              cases hfind
                              exact ⟨name, sg, rfl, hknown⟩
                  | _ => simp [is_known_runtime_function, hcu] at hknown

end RTL
end LCC
