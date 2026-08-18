/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Mach.v`.

  Mach is the final abstract machine language before assembly generation.  Its
  activation-record accesses use concrete byte offsets from the stack pointer.
-/
import LCC.X86.Stacklayout
import LCC.Common.Smallstep

namespace LCC
namespace Mach

/-! ## Abstract syntax -/

/-- `Mach.label`. -/
abbrev label := Pos

/-- `Mach.instruction`. -/
inductive Instruction : Type where
  | Mgetstack (ofs : Ptrofs) (ty : Typ) (dst : mreg)
  | Msetstack (src : mreg) (ofs : Ptrofs) (ty : Typ)
  | Mgetparam (ofs : Ptrofs) (ty : Typ) (dst : mreg)
  | Mop (op : Operation) (args : List mreg) (res : mreg)
  | Mload (chunk : MemoryChunk) (addr : Addressing) (args : List mreg)
      (dst : mreg)
  | Mstore (chunk : MemoryChunk) (addr : Addressing) (args : List mreg)
      (src : mreg)
  | Mcall (sig : Signature) (ros : Sum mreg Ident)
  | Mtailcall (sig : Signature) (ros : Sum mreg Ident)
  | Mbuiltin (ef : ExternalFunction) (args : List (BuiltinArg mreg))
      (res : BuiltinRes mreg)
  | Mlabel (lbl : label)
  | Mgoto (lbl : label)
  | Mcond (cond : Condition) (args : List mreg) (lbl : label)
  | Mjumptable (arg : mreg) (table : List label)
  | Mreturn
  deriving DecidableEq

/-- `Mach.code`. -/
abbrev code := List Instruction

/-- `Mach.function`. -/
structure Function : Type where
  fn_sig : Signature
  fn_code : code
  fn_stacksize : Int
  fn_link_ofs : Ptrofs
  fn_retaddr_ofs : Ptrofs

/-- `Mach.fundef`. -/
abbrev fundef := Fundef Function

/-- `Mach.program`. -/
abbrev program := Program fundef Unit

/-- `Mach.funsig`. -/
def funsig : fundef → Signature
  | .Internal f => f.fn_sig
  | .External ef => ef_sig ef

/-- `Mach.genv`. -/
abbrev genv := Genv.T fundef Unit

/-! ## Stack and register operations -/

/-- `Mach.load_stack`. -/
def load_stack (m : Mem) (sp : Val) (ty : Typ) (ofs : Ptrofs) : Option Val :=
  Mem.loadv (chunk_of_type ty) m (Val.offset_ptr sp ofs)

/-- `Mach.store_stack`. -/
def store_stack (m : Mem) (sp : Val) (ty : Typ) (ofs : Ptrofs)
    (v : Val) : Option Mem :=
  Mem.storev (chunk_of_type ty) m (Val.offset_ptr sp ofs) v

-- Register equality package used by upstream's `EMap` construction.
namespace RegEq

abbrev t := mreg

def eq (r₁ r₂ : t) : Decidable (r₁ = r₂) := mreg_eq r₁ r₂

end RegEq

-- Total maps over machine registers, corresponding to `EMap(RegEq)`.
namespace Regmap

abbrev t (A : Type u) := mreg → A

def init (x : A) : t A := fun _ => x

abbrev get (r : mreg) (m : t A) : A := m r

def set (r : mreg) (x : A) (m : t A) : t A :=
  fun r' => if r' = r then x else m r'

@[simp] theorem gi (x : A) (r : mreg) : get r (init x) = x := rfl

@[simp] theorem gss (r : mreg) (x : A) (m : t A) :
    get r (set r x m) = x := by simp [set]

theorem gso (r r' : mreg) (x : A) (m : t A) (h : r ≠ r') :
    get r (set r' x m) = get r m := by simp [set, h]

theorem gsspec (r r' : mreg) (x : A) (m : t A) :
    get r (set r' x m) = if r = r' then x else get r m := by
  simp [set]

theorem set2 (r : mreg) (x y : A) (m : t A) :
    set r y (set r x m) = set r y m := by
  funext r'
  by_cases h : r' = r <;> simp [set, h]

end Regmap

/-- `Mach.regset`. -/
abbrev regset := Regmap.t Val

private def reglist (rs : regset) (rl : List mreg) : List Val :=
  rl.map rs

/-- `Mach.undef_regs`. -/
def undef_regs : List mreg → regset → regset
  | [], rs => rs
  | r :: rl, rs => Regmap.set r .Vundef (undef_regs rl rs)

/-- `Mach.undef_regs_other`. -/
theorem undef_regs_other (r : mreg) (rl : List mreg) (rs : regset)
    (hnot : r ∉ rl) : undef_regs rl rs r = rs r := by
  induction rl with
  | nil => rfl
  | cons a rl ih =>
      simp only [undef_regs]
      change Regmap.get r (Regmap.set a .Vundef (undef_regs rl rs)) = rs r
      rw [Regmap.gso r a .Vundef (undef_regs rl rs)]
      · exact ih (by
          intro hr
          exact hnot (List.mem_cons_of_mem a hr))
      · intro h
        subst a
        exact hnot (by simp)

/-- `Mach.undef_regs_same`. -/
theorem undef_regs_same (r : mreg) (rl : List mreg) (rs : regset)
    (hmem : r ∈ rl) : undef_regs rl rs r = .Vundef := by
  induction rl with
  | nil => simp at hmem
  | cons a rl ih =>
      simp only [undef_regs]
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact Regmap.gss ..
      · by_cases h : r = a
        · subst a
          exact Regmap.gss ..
        · change Regmap.get r (Regmap.set a .Vundef (undef_regs rl rs)) = .Vundef
          rw [Regmap.gso r a .Vundef (undef_regs rl rs) h]
          exact ih htail

/-- `Mach.undef_caller_save_regs`. -/
def undef_caller_save_regs (rs : regset) : regset :=
  fun r => if is_callee_save r then rs r else .Vundef

/-- `Mach.set_pair`. -/
def set_pair (p : Rpair mreg) (v : Val) (rs : regset) : regset :=
  match p with
  | .One r => Regmap.set r v rs
  | .Twolong rhi rlo =>
      Regmap.set rlo (Val.loword v) (Regmap.set rhi (Val.hiword v) rs)

/-- `Mach.set_res`. -/
def set_res : BuiltinRes mreg → Val → regset → regset
  | .BR r, v, rs => Regmap.set r v rs
  | .BR_none, _, rs => rs
  | .BR_splitlong hi lo, v, rs =>
      set_res lo (Val.loword v) (set_res hi (Val.hiword v) rs)

/-! ## Labels -/

/-- `Mach.is_label`. -/
def is_label (lbl : label) : Instruction → Bool
  | .Mlabel lbl' => decide (lbl = lbl')
  | _ => false

/-- `Mach.is_label_correct`. -/
theorem is_label_correct (lbl : label) (instr : Instruction) :
    if is_label lbl instr then instr = .Mlabel lbl
    else instr ≠ .Mlabel lbl := by
  cases instr <;> simp [is_label, eq_comm]

/-- `Mach.find_label`. -/
def find_label (lbl : label) : code → Option code
  | [] => none
  | instr :: rest =>
      if is_label lbl instr then some rest else find_label lbl rest

/-- `Mach.find_label_tail`. -/
theorem find_label_tail (lbl : label) (c c' : code)
    (hfind : find_label lbl c = some c') : c' <:+ c := by
  induction c with
  | nil => simp [find_label] at hfind
  | cons instr rest ih =>
      simp only [find_label] at hfind
      by_cases hl : is_label lbl instr
      · simp [hl] at hfind
        subst c'
        exact ⟨[instr], rfl⟩
      · simp [hl] at hfind
        rcases ih hfind with ⟨pre, hp⟩
        exact ⟨instr :: pre, by simp [hp]⟩

/-- `Mach.find_label_incl`. -/
theorem find_label_incl (lbl : label) (c c' : code)
    (hfind : find_label lbl c = some c') : c' ⊆ c := by
  intro instr hmem
  rcases find_label_tail lbl c c' hfind with ⟨pre, rfl⟩
  exact List.mem_append.mpr (.inr hmem)

/-! ## Run-time states and call arguments -/

/-- `Mach.find_function_ptr`. -/
def find_function_ptr (ge : genv) (ros : Sum mreg Ident)
    (rs : regset) : Option Block :=
  match ros with
  | .inl r =>
      match rs r with
      | .Vptr b ofs => if POfs.eq ofs POfs.zero then some b else none
      | _ => none
  | .inr symb => Genv.find_symbol ge symb

/-- `Mach.extcall_arg`. -/
inductive ExtcallArg (rs : regset) (m : Mem) (sp : Val) : Loc → Val → Prop where
  | extcall_arg_reg (r : mreg) :
      ExtcallArg rs m sp (.R r) (rs r)
  | extcall_arg_stack (ofs : Int) (ty : Typ) (v : Val)
      (hload : load_stack m sp ty
        (POfs.repr (Stacklayout.fe_ofs_arg + 4 * ofs)) = some v) :
      ExtcallArg rs m sp (.S .Outgoing ofs ty) v

/-- `Mach.extcall_arg_pair`. -/
inductive ExtcallArgPair (rs : regset) (m : Mem) (sp : Val) :
    Rpair Loc → Val → Prop where
  | extcall_arg_one (l : Loc) (v : Val)
      (harg : ExtcallArg rs m sp l v) :
      ExtcallArgPair rs m sp (.One l) v
  | extcall_arg_twolong (hi lo : Loc) (vhi vlo : Val)
      (hhi : ExtcallArg rs m sp hi vhi)
      (hlo : ExtcallArg rs m sp lo vlo) :
      ExtcallArgPair rs m sp (.Twolong hi lo) (Val.longofwords vhi vlo)

/-- `Mach.extcall_arguments`. -/
def extcall_arguments (rs : regset) (m : Mem) (sp : Val)
    (sg : Signature) (args : List Val) : Prop :=
  ListForall2 (ExtcallArgPair rs m sp) (loc_arguments sg) args

/-- `Mach.stackframe`. -/
inductive Stackframe : Type where
  | Stackframe (f : Block) (sp : Val) (retaddr : Val) (c : code)

/-- `Mach.state`. -/
inductive State : Type where
  | State (stack : List Stackframe) (f : Block) (sp : Val) (c : code)
      (rs : regset) (m : Mem)
  | Callstate (stack : List Stackframe) (f : Block) (rs : regset) (m : Mem)
  | Returnstate (stack : List Stackframe) (rs : regset) (m : Mem)

/-- `Mach.parent_sp`. -/
def parent_sp : List Stackframe → Val
  | [] => Vnullptr
  | .Stackframe _ sp _ _ :: _ => sp

/-- `Mach.parent_ra`. -/
def parent_ra : List Stackframe → Val
  | [] => Vnullptr
  | .Stackframe _ _ ra _ :: _ => ra

/-! ## Small-step semantics -/

/-- `Mach.step`. -/
inductive Step [ExternalCalls]
    (return_address_offset : Function → code → Ptrofs → Prop)
    (ge : genv) : State → Trace → State → Prop where
  | exec_Mlabel (s f sp lbl c rs m) :
      Step return_address_offset ge
        (.State s f sp (.Mlabel lbl :: c) rs m) E0
        (.State s f sp c rs m)
  | exec_Mgetstack (s f sp ofs ty dst c rs m v)
      (hload : load_stack m sp ty ofs = some v) :
      Step return_address_offset ge
        (.State s f sp (.Mgetstack ofs ty dst :: c) rs m) E0
        (.State s f sp c (Regmap.set dst v rs) m)
  | exec_Msetstack (s f sp src ofs ty c rs m m' rs')
      (hstore : store_stack m sp ty ofs (rs src) = some m')
      (hrs : rs' = undef_regs (destroyed_by_setstack ty) rs) :
      Step return_address_offset ge
        (.State s f sp (.Msetstack src ofs ty :: c) rs m) E0
        (.State s f sp c rs' m')
  | exec_Mgetparam (s fb f sp ofs ty dst c rs m v rs')
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hlink : load_stack m sp Tptr f.fn_link_ofs = some (parent_sp s))
      (hload : load_stack m (parent_sp s) ty ofs = some v)
      (hrs : rs' = Regmap.set dst v
        (Regmap.set temp_for_parent_frame .Vundef rs)) :
      Step return_address_offset ge
        (.State s fb sp (.Mgetparam ofs ty dst :: c) rs m) E0
        (.State s fb sp c rs' m)
  | exec_Mop (s f sp op args res c rs m v rs')
      (heval : eval_operation ge sp op (reglist rs args) m = some v)
      (hrs : rs' = Regmap.set res v (undef_regs (destroyed_by_op op) rs)) :
      Step return_address_offset ge
        (.State s f sp (.Mop op args res :: c) rs m) E0
        (.State s f sp c rs' m)
  | exec_Mload (s f sp chunk addr args dst c rs m a v rs')
      (haddr : eval_addressing ge sp addr (reglist rs args) = some a)
      (hload : Mem.loadv chunk m a = some v)
      (hrs : rs' = Regmap.set dst v
        (undef_regs (destroyed_by_load chunk addr) rs)) :
      Step return_address_offset ge
        (.State s f sp (.Mload chunk addr args dst :: c) rs m) E0
        (.State s f sp c rs' m)
  | exec_Mstore (s f sp chunk addr args src c rs m m' a rs')
      (haddr : eval_addressing ge sp addr (reglist rs args) = some a)
      (hstore : Mem.storev chunk m a (rs src) = some m')
      (hrs : rs' = undef_regs (destroyed_by_store chunk addr) rs) :
      Step return_address_offset ge
        (.State s f sp (.Mstore chunk addr args src :: c) rs m) E0
        (.State s f sp c rs' m')
  | exec_Mcall (s fb sp sig ros c rs m f f' ra)
      (hfind : find_function_ptr ge ros rs = some f')
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hra : return_address_offset f c ra) :
      Step return_address_offset ge
        (.State s fb sp (.Mcall sig ros :: c) rs m) E0
        (.Callstate (.Stackframe fb sp (.Vptr fb ra) c :: s) f' rs m)
  | exec_Mtailcall (s fb stackBlock stackOfs sig ros c rs m f f' m')
      (hfind : find_function_ptr ge ros rs = some f')
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hlink : load_stack m (.Vptr stackBlock stackOfs) Tptr f.fn_link_ofs =
        some (parent_sp s))
      (hretaddr : load_stack m (.Vptr stackBlock stackOfs) Tptr
        f.fn_retaddr_ofs = some (parent_ra s))
      (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m') :
      Step return_address_offset ge
        (.State s fb (.Vptr stackBlock stackOfs)
          (.Mtailcall sig ros :: c) rs m) E0
        (.Callstate s f' rs m')
  | exec_Mbuiltin (s f sp rs m ef args res c vargs t vres rs' m')
      (hargs : EvalBuiltinArgs (Genv.to_senv ge) rs sp m args vargs)
      (hext : external_call ef (Genv.to_senv ge) vargs m t vres m')
      (hrs : rs' = set_res res vres
        (undef_regs (destroyed_by_builtin ef) rs)) :
      Step return_address_offset ge
        (.State s f sp (.Mbuiltin ef args res :: c) rs m) t
        (.State s f sp c rs' m')
  | exec_Mgoto (s fb f sp lbl c rs m c')
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hfind : find_label lbl f.fn_code = some c') :
      Step return_address_offset ge
        (.State s fb sp (.Mgoto lbl :: c) rs m) E0
        (.State s fb sp c' rs m)
  | exec_Mcond_true (s fb f sp cond args lbl c rs m c' rs')
      (heval : eval_condition cond (reglist rs args) m = some true)
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hfind : find_label lbl f.fn_code = some c')
      (hrs : rs' = undef_regs (destroyed_by_cond cond) rs) :
      Step return_address_offset ge
        (.State s fb sp (.Mcond cond args lbl :: c) rs m) E0
        (.State s fb sp c' rs' m)
  | exec_Mcond_false (s f sp cond args lbl c rs m rs')
      (heval : eval_condition cond (reglist rs args) m = some false)
      (hrs : rs' = undef_regs (destroyed_by_cond cond) rs) :
      Step return_address_offset ge
        (.State s f sp (.Mcond cond args lbl :: c) rs m) E0
        (.State s f sp c rs' m)
  | exec_Mjumptable (s fb f sp arg table c rs m n lbl c' rs')
      (harg : rs arg = .Vint n)
      (hnth : list_nth_z table (I32.unsigned n) = some lbl)
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hfind : find_label lbl f.fn_code = some c')
      (hrs : rs' = undef_regs destroyed_by_jumptable rs) :
      Step return_address_offset ge
        (.State s fb sp (.Mjumptable arg table :: c) rs m) E0
        (.State s fb sp c' rs' m)
  | exec_Mreturn (s fb stackBlock stackOfs c rs m f m')
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hlink : load_stack m (.Vptr stackBlock stackOfs) Tptr f.fn_link_ofs =
        some (parent_sp s))
      (hretaddr : load_stack m (.Vptr stackBlock stackOfs) Tptr
        f.fn_retaddr_ofs = some (parent_ra s))
      (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m') :
      Step return_address_offset ge
        (.State s fb (.Vptr stackBlock stackOfs) (.Mreturn :: c) rs m) E0
        (.Returnstate s rs m')
  | exec_function_internal (s fb rs m f m₁ m₂ m₃ stackBlock rs')
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (halloc : Mem.alloc m 0 f.fn_stacksize = (m₁, stackBlock))
      (hlink : store_stack m₁ (.Vptr stackBlock POfs.zero) Tptr
        f.fn_link_ofs (parent_sp s) = some m₂)
      (hretaddr : store_stack m₂ (.Vptr stackBlock POfs.zero) Tptr
        f.fn_retaddr_ofs (parent_ra s) = some m₃)
      (hrs : rs' = undef_regs destroyed_at_function_entry rs) :
      Step return_address_offset ge (.Callstate s fb rs m) E0
        (.State s fb (.Vptr stackBlock POfs.zero) f.fn_code rs' m₃)
  | exec_function_external (s fb rs m t rs' ef args result m')
      (hfun : Genv.find_funct_ptr ge fb = some (.External ef))
      (hargs : extcall_arguments rs m (parent_sp s) (ef_sig ef) args)
      (hext : external_call ef (Genv.to_senv ge) args m t result m')
      (hrs : rs' = set_pair (loc_result (ef_sig ef)) result
        (undef_caller_save_regs rs)) :
      Step return_address_offset ge (.Callstate s fb rs m) t
        (.Returnstate s rs' m')
  | exec_return (s f sp ra c rs m) :
      Step return_address_offset ge
        (.Returnstate (.Stackframe f sp ra c :: s) rs m) E0
        (.State s f sp c rs m)

/-! ## Whole-program semantics -/

/-- `Mach.initial_state`. -/
inductive InitialState (p : program) : State → Prop where
  | initial_state_intro (fb : Block) (m₀ : Mem)
      (hmem : Genv.init_mem p = some m₀)
      (hsymbol : Genv.find_symbol (Genv.globalenv p) p.prog_main = some fb) :
      InitialState p (.Callstate [] fb (Regmap.init .Vundef) m₀)

/-- `Mach.final_state`. -/
inductive FinalState : State → Int32 → Prop where
  | final_state_intro (rs : regset) (m : Mem) (r : mreg) (retcode : Int32)
      (hloc : loc_result signature_main = .One r)
      (hres : rs r = .Vint retcode) :
      FinalState (.Returnstate [] rs m) retcode

/-- `Mach.semantics`. -/
def semantics [ExternalCalls]
    (return_address_offset : Function → code → Ptrofs → Prop)
    (p : program) : Smallstep.Semantics :=
  Smallstep.Semantics.ofGenv (Step return_address_offset)
    (InitialState p) FinalState (Genv.globalenv p)

/-! ## Leaf functions and well-formed states -/

/-- `Mach.is_leaf_function`. -/
def is_leaf_function (f : Function) : Bool :=
  f.fn_code.all fun instr =>
    match instr with
    | .Mcall _ _ => false
    | _ => true

/-- `Mach.wf_frame`. -/
inductive WfFrame (ge : genv) : Stackframe → Prop where
  | wf_stackframe_intro (fb : Block) (sp ra : Val) (c : code) (f : Function)
      (hcode : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hleaf : is_leaf_function f = false)
      (htail : c <:+ f.fn_code) :
      WfFrame ge (.Stackframe fb sp ra c)

/-- `Mach.wf_state`. -/
inductive WfState (ge : genv) : State → Prop where
  | wf_normal_state (s : List Stackframe) (fb : Block) (sp : Val)
      (c : code) (rs : regset) (m : Mem) (f : Function)
      (hstack : ∀ frame ∈ s, WfFrame ge frame)
      (hcode : Genv.find_funct_ptr ge fb = some (.Internal f))
      (htail : c <:+ f.fn_code) :
      WfState ge (.State s fb sp c rs m)
  | wf_call_state (s : List Stackframe) (fb : Block) (rs : regset) (m : Mem)
      (hstack : ∀ frame ∈ s, WfFrame ge frame) :
      WfState ge (.Callstate s fb rs m)
  | wf_return_state (s : List Stackframe) (rs : regset) (m : Mem)
      (hstack : ∀ frame ∈ s, WfFrame ge frame) :
      WfState ge (.Returnstate s rs m)

private theorem suffix_drop_head {A : Type u} {x : A} {xs ys : List A}
    (h : x :: xs <:+ ys) : xs <:+ ys := by
  rcases h with ⟨pre, hp⟩
  refine ⟨pre ++ [x], ?_⟩
  simpa [List.append_assoc] using hp

private theorem mem_of_suffix {A : Type u} {x : A} {xs ys : List A}
    (h : xs <:+ ys) (hm : x ∈ xs) : x ∈ ys := by
  rcases h with ⟨pre, rfl⟩
  exact List.mem_append.mpr (.inr hm)

private theorem nonleaf_of_call_suffix (f : Function) (sig : Signature)
    (ros : Sum mreg Ident) (c : code)
    (htail : .Mcall sig ros :: c <:+ f.fn_code) :
    is_leaf_function f = false := by
  cases hleaf : is_leaf_function f with
  | false => rfl
  | true =>
      rw [is_leaf_function, List.all_eq_true] at hleaf
      have hm : Instruction.Mcall sig ros ∈ f.fn_code :=
        mem_of_suffix htail (by simp)
      have hbad := hleaf (.Mcall sig ros) hm
      simp at hbad

private theorem wf_normal_after
    {ge : genv} {s : List Stackframe} {fb : Block} {sp : Val}
    {instr : Instruction} {c : code} {rs : regset} {m : Mem} {f : Function}
    (hstack : ∀ frame ∈ s, WfFrame ge frame)
    (htail : instr :: c <:+ f.fn_code)
    (hcode : Genv.find_funct_ptr ge fb = some (.Internal f)) :
    WfState ge (.State s fb sp c rs m) :=
  .wf_normal_state s fb sp c rs m f hstack hcode (suffix_drop_head htail)

private theorem wf_normal_at_label
    {ge : genv} {s : List Stackframe} {fb : Block} {sp : Val}
    {lbl : label} {c : code} {rs : regset} {m : Mem} {f : Function}
    (hstack : ∀ frame ∈ s, WfFrame ge frame)
    (hfind : find_label lbl f.fn_code = some c)
    (hcode : Genv.find_funct_ptr ge fb = some (.Internal f)) :
    WfState ge (.State s fb sp c rs m) :=
  .wf_normal_state s fb sp c rs m f hstack hcode
    (find_label_tail lbl f.fn_code c hfind)

private theorem wf_normal_full
    {ge : genv} {s : List Stackframe} {fb : Block} {sp : Val}
    {rs : regset} {m : Mem} {f : Function}
    (hstack : ∀ frame ∈ s, WfFrame ge frame)
    (hcode : Genv.find_funct_ptr ge fb = some (.Internal f)) :
    WfState ge (.State s fb sp f.fn_code rs m) :=
  .wf_normal_state s fb sp f.fn_code rs m f hstack hcode ⟨[], rfl⟩

private theorem wf_push_call
    {ge : genv} {s : List Stackframe} {fb callee : Block} {sp : Val}
    {sig : Signature} {ros : Sum mreg Ident} {c : code} {ra : Ptrofs}
    {rs : regset} {m : Mem} {f : Function}
    (hstack : ∀ frame ∈ s, WfFrame ge frame)
    (htail : .Mcall sig ros :: c <:+ f.fn_code)
    (hcode : Genv.find_funct_ptr ge fb = some (.Internal f)) :
    WfState ge
      (.Callstate (.Stackframe fb sp (.Vptr fb ra) c :: s) callee rs m) := by
  apply WfState.wf_call_state
  intro frame hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact .wf_stackframe_intro fb sp (.Vptr fb ra) c f hcode
      (nonleaf_of_call_suffix f sig ros c htail) (suffix_drop_head htail)
  · exact hstack frame hmem

private theorem wf_pop_frame
    {ge : genv} {s : List Stackframe} {fb : Block} {sp ra : Val}
    {c : code} {rs : regset} {m : Mem}
    (hstack : ∀ frame ∈ (.Stackframe fb sp ra c :: s),
      WfFrame ge frame) :
    WfState ge (.State s fb sp c rs m) := by
  have hhead : WfFrame ge (.Stackframe fb sp ra c) := hstack _ (by simp)
  cases hhead with
  | wf_stackframe_intro _ _ _ _ f hcode _ htail =>
      exact .wf_normal_state s fb sp c rs m f
        (fun frame hmem => hstack frame (List.mem_cons_of_mem _ hmem))
        hcode htail

/-- `Mach.wf_step`. -/
theorem wf_step [ExternalCalls]
    (return_address_offset : Function → code → Ptrofs → Prop)
    (ge : genv) {S₁ S₂ : State} {t : Trace}
    (hstep : Step return_address_offset ge S₁ t S₂)
    (hwf : WfState ge S₁) : WfState ge S₂ := by
  cases hstep <;> cases hwf
  case exec_Mcall.wf_normal_state =>
    apply wf_push_call <;> assumption
  case exec_Mtailcall.wf_normal_state =>
    apply WfState.wf_call_state <;> assumption
  case exec_Mgoto.wf_normal_state =>
    apply wf_normal_at_label <;> assumption
  case exec_Mcond_true.wf_normal_state =>
    apply wf_normal_at_label <;> assumption
  case exec_Mjumptable.wf_normal_state =>
    apply wf_normal_at_label <;> assumption
  case exec_Mreturn.wf_normal_state =>
    apply WfState.wf_return_state <;> assumption
  case exec_function_internal.wf_call_state s fb rs m f m₁ m₂ m₃ stackBlock
      rs' hfun halloc hlink hretaddr hrs hstack =>
    exact .wf_normal_state s fb (.Vptr stackBlock POfs.zero) f.fn_code rs' m₃
      f hstack hfun ⟨[], rfl⟩
  case exec_function_external.wf_call_state =>
    apply WfState.wf_return_state <;> assumption
  case exec_return.wf_return_state =>
    apply wf_pop_frame <;> assumption
  all_goals apply wf_normal_after <;> assumption

/-- `Mach.wf_initial`. -/
theorem wf_initial (p : program) {S : State}
    (hinit : InitialState p S) : WfState (Genv.globalenv p) S := by
  cases hinit
  exact .wf_call_state _ _ _ _ (by simp)

end Mach
end LCC
