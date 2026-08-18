/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Lineartyping.v`.
-/
import LCC.Backend.Linear

namespace LCC
namespace Lineartyping

open Linear

/-! ## Executable instruction checker -/

/-- `Lineartyping.slot_valid`. -/
def slot_valid (funct : Linear.Function) (sl : slot) (ofs : Int)
    (ty : Typ) : Bool :=
  (match sl with
   | .Local | .Outgoing => decide (0 ≤ ofs)
   | .Incoming => decide
       (.S .Incoming ofs ty ∈ regs_of_rpairs (loc_parameters funct.fn_sig))) &&
  decide (typealign ty ∣ ofs)

/-- `Lineartyping.slot_writable`. -/
def slot_writable : slot → Bool
  | .Local | .Outgoing => true
  | .Incoming => false

/-- `Lineartyping.loc_valid`. -/
def loc_valid (funct : Linear.Function) : loc → Bool
  | .R _ => true
  | .S .Local ofs ty => slot_valid funct .Local ofs ty
  | .S _ _ _ => false

/-- `Lineartyping.wt_builtin_res`. -/
def wt_builtin_res (ty : Typ) : BuiltinRes mreg → Bool
  | .BR r => subtype ty (mreg_type r)
  | .BR_none => true
  | .BR_splitlong hi lo =>
      wt_builtin_res .Tint hi && wt_builtin_res .Tint lo

/-- `Lineartyping.wt_instr`. -/
def wt_instr (funct : Linear.Function) : Linear.Instruction → Bool
  | .Lgetstack sl ofs ty r =>
      subtype ty (mreg_type r) && slot_valid funct sl ofs ty
  | .Lsetstack _ sl ofs ty =>
      slot_valid funct sl ofs ty && slot_writable sl
  | .Lop op args res =>
      match is_move_operation op args with
      | some arg => subtype (mreg_type arg) (mreg_type res)
      | none => subtype (type_of_operation op).2 (mreg_type res)
  | .Lload chunk _ _ dst => subtype (type_of_chunk chunk) (mreg_type dst)
  | .Ltailcall sig _ => decide (size_arguments sig = 0)
  | .Lbuiltin ef args res =>
      wt_builtin_res (proj_sig_res (ef_sig ef)) res &&
        (params_of_builtin_args args).all (loc_valid funct)
  | _ => true

/-- `Lineartyping.wt_code`. -/
def wt_code (f : Linear.Function) (c : Linear.code) : Bool :=
  c.all (wt_instr f)

/-- `Lineartyping.wt_function`. -/
def wt_function (f : Linear.Function) : Bool := wt_code f f.fn_code

/-! ## Typing run-time location sets -/

/-- `Lineartyping.wt_locset`. -/
def wt_locset (ls : Linear.locset) : Prop :=
  ∀ l, Val.has_type (ls l) (Loc.type l)

/-- `Lineartyping.wt_setreg`. -/
theorem wt_setreg (ls : Linear.locset) (r : mreg) (v : Val)
    (hv : Val.has_type v (mreg_type r)) (hls : wt_locset ls) :
    wt_locset (Locmap.set (.R r) v ls) := by
  intro l
  unfold Locmap.set
  split <;> rename_i heq
  · subst l
    exact hv
  · split
    · exact hls l
    · trivial

/-- `Lineartyping.wt_setstack`. -/
theorem wt_setstack (ls : Linear.locset) (sl : slot) (ofs : Int)
    (ty : Typ) (v : Val) (hls : wt_locset ls) :
    wt_locset (Locmap.set (.S sl ofs ty) v ls) := by
  intro l
  unfold Locmap.set
  split <;> rename_i heq
  · subst l
    change Val.has_type (Val.load_result (chunk_of_type ty) v) ty
    have h := Val.load_result_type (chunk_of_type ty) v
    cases ty <;> exact h
  · split
    · exact hls l
    · trivial

/-- `Lineartyping.wt_undef_regs`. -/
theorem wt_undef_regs (regs : List mreg) (ls : Linear.locset)
    (hls : wt_locset ls) : wt_locset (LTL.undef_regs regs ls) := by
  induction regs with
  | nil => exact hls
  | cons r regs ih =>
      exact wt_setreg _ r .Vundef (by trivial) ih

/-- `Lineartyping.wt_call_regs`. -/
theorem wt_call_regs (ls : Linear.locset) (hls : wt_locset ls) :
    wt_locset (LTL.call_regs ls) := by
  intro l
  cases l with
  | R r => exact hls (.R r)
  | S sl ofs ty =>
      cases sl with
      | Local | Outgoing => trivial
      | Incoming => exact hls (.S .Outgoing ofs ty)

/-- `Lineartyping.wt_return_regs`. -/
theorem wt_return_regs (caller callee : Linear.locset)
    (hcaller : wt_locset caller) (hcallee : wt_locset callee) :
    wt_locset (LTL.return_regs caller callee) := by
  intro l
  cases l with
  | R r =>
      simp only [LTL.return_regs]
      split
      · exact hcaller (.R r)
      · exact hcallee (.R r)
  | S sl ofs ty =>
      cases sl with
      | Outgoing => trivial
      | Local => exact hcaller (.S .Local ofs ty)
      | Incoming => exact hcaller (.S .Incoming ofs ty)

/-- `Lineartyping.wt_undef_caller_save_regs`. -/
theorem wt_undef_caller_save_regs (ls : Linear.locset) (hls : wt_locset ls) :
    wt_locset (LTL.undef_caller_save_regs ls) := by
  intro l
  cases l with
  | R r =>
      simp only [LTL.undef_caller_save_regs]
      split
      · exact hls (.R r)
      · trivial
  | S sl ofs ty =>
      cases sl with
      | Outgoing => trivial
      | Local => exact hls (.S .Local ofs ty)
      | Incoming => exact hls (.S .Incoming ofs ty)

/-- `Lineartyping.wt_init`. -/
theorem wt_init : wt_locset (Locmap.init .Vundef) := by
  intro l
  trivial

/-- `Lineartyping.wt_setpair`. -/
theorem wt_setpair (sg : Signature) (v : Val) (rs : Linear.locset)
    (hv : Val.has_type v (proj_sig_res sg)) (hrs : wt_locset rs) :
    wt_locset (Locmap.setpair (loc_result sg) v rs) := by
  have hp := loc_result_pair sg
  have ht := loc_result_type sg
  cases heq : loc_result sg with
  | One r =>
      rw [heq] at hp ht
      simp only [Locmap.setpair]
      exact wt_setreg rs r v (Val.has_subtype _ _ _ ht hv) hrs
  | Twolong hi lo =>
      rw [heq] at hp ht
      simp only [Locmap.setpair]
      rcases hp with ⟨_, _, hhi, hlo, _⟩
      apply wt_setreg
      · apply Val.has_subtype .Tint (mreg_type lo) (Val.loword v) hlo
        cases v <;> trivial
      · apply wt_setreg
        · apply Val.has_subtype .Tint (mreg_type hi) (Val.hiword v) hhi
          cases v <;> trivial
        · exact hrs

/-- `Lineartyping.wt_setres`. -/
theorem wt_setres (res : BuiltinRes mreg) (ty : Typ) (v : Val)
    (rs : Linear.locset) (hres : wt_builtin_res ty res = true)
    (hv : Val.has_type v ty) (hrs : wt_locset rs) :
    wt_locset (Locmap.setres res v rs) := by
  induction res generalizing ty v rs with
  | BR r =>
      exact wt_setreg rs r v (Val.has_subtype _ _ _ hres hv) hrs
  | BR_none => exact hrs
  | BR_splitlong hi lo ihHi ihLo =>
      simp only [wt_builtin_res, Bool.and_eq_true] at hres
      rcases hres with ⟨hhi, hlo⟩
      apply ihLo .Tint (Val.loword v)
        (Locmap.setres hi (Val.hiword v) rs) hlo
      · cases v <;> trivial
      · apply ihHi .Tint (Val.hiword v) rs hhi
        · cases v <;> trivial
        · exact hrs

/-- `Lineartyping.wt_find_label`. -/
theorem wt_find_label (f : Linear.Function) (lbl : Linear.label)
    (c : Linear.code) (hfun : wt_function f = true)
    (hfind : Linear.find_label lbl f.fn_code = some c) :
    wt_code f c = true := by
  unfold wt_function at hfun
  unfold wt_code at hfun ⊢
  generalize hcode : f.fn_code = code at hfun hfind
  clear hcode
  induction code with
  | nil => simp [Linear.find_label] at hfind
  | cons instr rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hfun
      rcases hfun with ⟨_, hrest⟩
      simp only [Linear.find_label] at hfind
      by_cases hl : Linear.is_label lbl instr = true
      · rw [hl] at hfind
        cases hfind
        exact hrest
      · have hf : Linear.is_label lbl instr = false := by
          cases h : Linear.is_label lbl instr <;> simp_all
        rw [hf] at hfind
        exact ih hrest hfind

/-! ## Typed states and calling invariants -/

/-- Caller and callee location sets agree on outgoing argument slots. -/
def agree_outgoing_arguments (sg : Signature)
    (ls parent : Linear.locset) : Prop :=
  ∀ ty ofs, .S .Outgoing ofs ty ∈ regs_of_rpairs (loc_arguments sg) →
    ls (.S .Outgoing ofs ty) = parent (.S .Outgoing ofs ty)

/-- All outgoing slots contain undefined values. -/
def outgoing_undef (ls : Linear.locset) : Prop :=
  ∀ ty ofs, ls (.S .Outgoing ofs ty) = .Vundef

/-- `Lineartyping.wt_fundef`. -/
def wt_fundef : Linear.fundef → Prop
  | .Internal f => wt_function f = true
  | .External _ => True

/-- `Lineartyping.wt_callstack`. -/
inductive wt_callstack : List Linear.Stackframe → Prop where
  | wt_callstack_nil : wt_callstack []
  | wt_callstack_cons (f : Linear.Function) (sp : Val)
      (rs : Linear.locset) (c : Linear.code) (s : List Linear.Stackframe)
      (WTSTK : wt_callstack s)
      (WTF : wt_function f = true)
      (WTC : wt_code f c = true)
      (WTRS : wt_locset rs) :
      wt_callstack (.Stackframe f sp rs c :: s)

/-- `Lineartyping.wt_parent_locset`. -/
theorem wt_parent_locset (s : List Linear.Stackframe) (h : wt_callstack s) :
    wt_locset (Linear.parent_locset s) := by
  cases h with
  | wt_callstack_nil => exact wt_init
  | wt_callstack_cons _ _ _ _ _ _ _ _ hrs => exact hrs

/-- `Lineartyping.wt_state`. -/
inductive wt_state : Linear.State → Prop where
  | wt_regular_state (s : List Linear.Stackframe) (f : Linear.Function)
      (sp : Val) (c : Linear.code) (rs : Linear.locset) (m : Mem)
      (WTSTK : wt_callstack s)
      (WTF : wt_function f = true)
      (WTC : wt_code f c = true)
      (WTRS : wt_locset rs) :
      wt_state (.State s f sp c rs m)
  | wt_call_state (s : List Linear.Stackframe) (fd : Linear.fundef)
      (rs : Linear.locset) (m : Mem)
      (WTSTK : wt_callstack s)
      (WTFD : wt_fundef fd)
      (WTRS : wt_locset rs)
      (AGCS : agree_callee_save rs (Linear.parent_locset s))
      (AGARGS : agree_outgoing_arguments (Linear.funsig fd) rs
        (Linear.parent_locset s)) :
      wt_state (.Callstate s fd rs m)
  | wt_return_state (s : List Linear.Stackframe) (rs : Linear.locset)
      (m : Mem)
      (WTSTK : wt_callstack s)
      (WTRS : wt_locset rs)
      (AGCS : agree_callee_save rs (Linear.parent_locset s))
      (UOUT : outgoing_undef rs) :
      wt_state (.Returnstate s rs m)

/-! ## Soundness -/

/-- Every internal function definition in a program passes the checker. -/
def wt_program (p : Linear.program) : Prop :=
  ∀ id fd, (id, Globdef.Gfun fd) ∈ p.prog_defs → wt_fundef fd

private theorem wt_find_function (p : Linear.program) (hwt : wt_program p)
    {ros : Sum mreg Ident} {rs : Linear.locset} {fd : Linear.fundef}
    (hfind : Linear.find_function (Genv.globalenv p) ros rs = some fd) :
    wt_fundef fd := by
  cases ros with
  | inl r =>
      exact Genv.find_funct_prop wt_fundef p hwt
        (by simpa [Linear.find_function] using hfind)
  | inr id =>
      simp only [Linear.find_function] at hfind
      cases hs : Genv.find_symbol (Genv.globalenv p) id with
      | none => simp [hs] at hfind
      | some b =>
          rw [hs] at hfind
          exact Genv.find_funct_ptr_prop wt_fundef p hwt hfind

private theorem loadv_has_type {chunk : MemoryChunk} {m : Mem} {a v : Val}
    (hload : Mem.loadv chunk m a = some v) :
    Val.has_type v (type_of_chunk chunk) := by
  cases a with
  | Vptr b ofs =>
      exact Mem.load_type m chunk b (POfs.unsigned ofs) v
        (Mem.loadv_load chunk b ofs v m hload)
  | Vundef => simp [Mem.loadv] at hload
  | Vint n => simp [Mem.loadv] at hload
  | Vlong n => simp [Mem.loadv] at hload
  | Vfloat n => simp [Mem.loadv] at hload
  | Vsingle n => simp [Mem.loadv] at hload

private theorem eval_move_shape {F V : Type} (ge : Genv.T F V)
    (sp : Val) (vl : List Val) (m : Mem) :
    eval_operation ge sp .Omove vl m =
      match vl with
      | [v] => some v
      | _ => none := by
  cases vl with
  | nil => rfl
  | cons v tail => cases tail with
    | nil => rfl
    | cons v' tail => rfl

private theorem wt_exec_Lop (ge : Linear.genv) (f : Linear.Function)
    (sp : Val) (op : Operation) (args : List mreg) (res : mreg)
    (rs : Linear.locset) (m : Mem) (v : Val)
    (hcheck : wt_instr f (.Lop op args res) = true)
    (heval : eval_operation ge sp op (LTL.reglist rs args) m = some v)
    (hregs : wt_locset rs) :
    wt_locset (Locmap.set (.R res) v
      (LTL.undef_regs (destroyed_by_op op) rs)) := by
  cases hm : is_move_operation op args with
  | some src =>
      simp only [wt_instr, hm] at hcheck
      obtain ⟨rfl, rfl⟩ := is_move_operation_correct op args src hm
      rw [eval_move_shape] at heval
      cases heval
      exact wt_setreg _ res _
        (Val.has_subtype _ _ _ hcheck (hregs (.R src)))
        (wt_undef_regs _ _ hregs)
  | none =>
      simp only [wt_instr, hm] at hcheck
      have hne : op ≠ .Omove := by
        intro heq
        subst op
        rw [eval_move_shape] at heval
        cases args with
        | nil => cases heval
        | cons a rest =>
            cases rest with
            | nil => cases hm
            | cons b rest => cases heval
      have hv := type_of_operation_sound ge op (LTL.reglist rs args)
        sp v m hne heval
      exact wt_setreg _ res _ (Val.has_subtype _ _ _ hcheck hv)
        (wt_undef_regs _ _ hregs)

private theorem return_regs_agree (caller callee : Linear.locset) :
    agree_callee_save (LTL.return_regs caller callee) caller := by
  intro l hl
  cases l with
  | R r =>
      simp only [callee_save_loc] at hl
      simp [LTL.return_regs, hl]
  | S sl ofs ty =>
      simp only [callee_save_loc] at hl
      cases sl with
      | Local | Incoming => rfl
      | Outgoing => exact (hl rfl).elim

private theorem return_regs_outgoing (caller callee : Linear.locset) :
    outgoing_undef (LTL.return_regs caller callee) := by
  intro ty ofs
  rfl

private theorem undef_caller_save_agree (ls parent : Linear.locset)
    (hagree : agree_callee_save ls parent) :
    agree_callee_save (LTL.undef_caller_save_regs ls) parent := by
  intro l hl
  rw [show LTL.undef_caller_save_regs ls l = ls l by
    cases l with
    | R r =>
        simp only [callee_save_loc] at hl
        simp [LTL.undef_caller_save_regs, hl]
    | S sl ofs ty =>
        simp only [callee_save_loc] at hl
        cases sl with
        | Local | Incoming => rfl
        | Outgoing => exact (hl rfl).elim]
  exact hagree l hl

private theorem setpair_undef_caller_save_agree (sg : Signature) (v : Val)
    (ls parent : Linear.locset) (hagree : agree_callee_save ls parent) :
    agree_callee_save
      (Locmap.setpair (loc_result sg) v (LTL.undef_caller_save_regs ls))
      parent := by
  intro l hl
  rw [locmap_get_set_loc_result_callee_save sg v _ l hl]
  exact undef_caller_save_agree ls parent hagree l hl

private theorem setpair_undef_caller_save_outgoing (sg : Signature) (v : Val)
    (ls : Linear.locset) :
    outgoing_undef
      (Locmap.setpair (loc_result sg) v (LTL.undef_caller_save_regs ls)) := by
  intro ty ofs
  rw [locmap_get_set_loc_result sg v _ (.S .Outgoing ofs ty) (by trivial)]
  rfl

section Soundness

variable [ExternalCalls]

/-- `Lineartyping.step_type_preservation`: one Linear transition preserves
    typed locations, suspended frames, and call/return agreements. -/
theorem step_type_preservation (p : Linear.program) (hwt : wt_program p)
    {st₁ st₂ : Linear.State} {t : Trace}
    (hstep : Linear.Step (Genv.globalenv p) st₁ t st₂)
    (hstate : wt_state st₁) : wt_state st₂ := by
  cases hstep with
  | exec_Lgetstack s f sp sl ofs ty dst c rs m rs' hrs =>
      cases hstate with
      | wt_regular_state _ _ _ _ _ _ hstk hfun hcode hregs =>
          subst rs'
          simp only [wt_code, List.all_cons, wt_instr, Bool.and_eq_true] at hcode
          rcases hcode with ⟨⟨hsub, _⟩, htail⟩
          exact .wt_regular_state s f sp c _ m hstk hfun htail
            (wt_setreg _ dst _
              (Val.has_subtype ty (mreg_type dst) _ hsub (hregs (.S sl ofs ty)))
              (wt_undef_regs _ _ hregs))
  | exec_Lsetstack s f sp src sl ofs ty c rs m rs' hrs =>
      cases hstate with
      | wt_regular_state _ _ _ _ _ _ hstk hfun hcode hregs =>
          subst rs'
          simp only [wt_code, List.all_cons, wt_instr, Bool.and_eq_true] at hcode
          exact .wt_regular_state s f sp c _ m hstk hfun hcode.2
            (wt_setstack _ sl ofs ty _ (wt_undef_regs _ _ hregs))
  | exec_Lop s f sp op args res c rs m v rs' heval hrs =>
      cases hstate with
      | wt_regular_state _ _ _ _ _ _ hstk hfun hcode hregs =>
          subst rs'
          simp only [wt_code, List.all_cons, Bool.and_eq_true] at hcode
          exact .wt_regular_state s f sp c _ m hstk hfun hcode.2
            (wt_exec_Lop (Genv.globalenv p) f sp op args res rs m v
              hcode.1 heval hregs)
  | exec_Lload s f sp chunk addr args dst c rs m a v rs' haddr hload hrs =>
      cases hstate with
      | wt_regular_state _ _ _ _ _ _ hstk hfun hcode hregs =>
          subst rs'
          simp only [wt_code, List.all_cons, wt_instr,
            Bool.and_eq_true] at hcode
          exact .wt_regular_state s f sp c _ m hstk hfun hcode.2
            (wt_setreg _ dst _
              (Val.has_subtype _ _ _ hcode.1 (loadv_has_type hload))
              (wt_undef_regs _ _ hregs))
  | exec_Lstore s f sp chunk addr args src c rs m m' a rs' haddr hstore hrs =>
      cases hstate with
      | wt_regular_state _ _ _ _ _ _ hstk hfun hcode hregs =>
          subst rs'
          simp only [wt_code, List.all_cons, wt_instr,
            Bool.and_eq_true] at hcode
          exact .wt_regular_state s f sp c _ m' hstk hfun hcode.2
            (wt_undef_regs _ _ hregs)
  | exec_Lcall s f sp sig ros c rs m fd hfind hsig =>
      cases hstate with
      | wt_regular_state _ _ _ _ _ _ hstk hfun hcode hregs =>
          simp only [wt_code, List.all_cons, wt_instr,
            Bool.and_eq_true] at hcode
          exact .wt_call_state (.Stackframe f sp rs c :: s) fd rs m
            (.wt_callstack_cons f sp rs c s hstk hfun hcode.2 hregs)
            (wt_find_function p hwt hfind) hregs
            (by intro l _; rfl)
            (by intro ty ofs _; rfl)
  | exec_Ltailcall s f stackBlock sig ros c rs m rs' fd m' hrs hfind hsig hfree =>
      cases hstate with
      | wt_regular_state _ _ _ _ _ _ hstk hfun hcode hregs =>
          subst rs'
          simp only [wt_code, List.all_cons, wt_instr,
            Bool.and_eq_true, decide_eq_true_eq] at hcode
          apply wt_state.wt_call_state s fd _ m' hstk
            (wt_find_function p hwt hfind)
            (wt_return_regs _ _ (wt_parent_locset s hstk) hregs)
            (return_regs_agree _ _)
          intro ty ofs hmem
          have hpossible := zero_size_arguments_tailcall_possible sig hcode.1
          rw [hsig] at hpossible
          exact (hpossible (.S .Outgoing ofs ty) hmem).elim
  | exec_Lbuiltin s f sp rs m ef args res c vargs t vres rs' m' hargs hext hrs =>
      cases hstate with
      | wt_regular_state _ _ _ _ _ _ hstk hfun hcode hregs =>
          subst rs'
          simp only [wt_code, List.all_cons, wt_instr,
            Bool.and_eq_true] at hcode
          exact .wt_regular_state s f sp c _ m' hstk hfun hcode.2
            (wt_setres res _ vres _ hcode.1.1
              (external_call_well_typed hext)
              (wt_undef_regs _ _ hregs))
  | exec_Llabel s f sp lbl c rs m =>
      cases hstate with
      | wt_regular_state _ _ _ _ _ _ hstk hfun hcode hregs =>
          simp only [wt_code, List.all_cons, wt_instr,
            Bool.and_eq_true] at hcode
          exact .wt_regular_state s f sp c rs m hstk hfun hcode.2 hregs
  | exec_Lgoto s f sp lbl c rs m c' hfind =>
      cases hstate with
      | wt_regular_state _ _ _ _ _ _ hstk hfun hcode hregs =>
          exact .wt_regular_state s f sp c' rs m hstk hfun
            (wt_find_label f lbl c' hfun hfind) hregs
  | exec_Lcond_true s f sp cond args lbl c rs m rs' c' heval hrs hfind =>
      cases hstate with
      | wt_regular_state _ _ _ _ _ _ hstk hfun hcode hregs =>
          subst rs'
          exact .wt_regular_state s f sp c' _ m hstk hfun
            (wt_find_label f lbl c' hfun hfind) (wt_undef_regs _ _ hregs)
  | exec_Lcond_false s f sp cond args lbl c rs m rs' heval hrs =>
      cases hstate with
      | wt_regular_state _ _ _ _ _ _ hstk hfun hcode hregs =>
          subst rs'
          simp only [wt_code, List.all_cons, wt_instr,
            Bool.and_eq_true] at hcode
          exact .wt_regular_state s f sp c _ m hstk hfun hcode.2
            (wt_undef_regs _ _ hregs)
  | exec_Ljumptable s f sp arg table c rs m n lbl c' rs' harg hnth hfind hrs =>
      cases hstate with
      | wt_regular_state _ _ _ _ _ _ hstk hfun hcode hregs =>
          subst rs'
          exact .wt_regular_state s f sp c' _ m hstk hfun
            (wt_find_label f lbl c' hfun hfind) (wt_undef_regs _ _ hregs)
  | exec_Lreturn s f stackBlock c rs m m' hfree =>
      cases hstate with
      | wt_regular_state _ _ _ _ _ _ hstk hfun hcode hregs =>
          exact .wt_return_state s _ m' hstk
            (wt_return_regs _ _ (wt_parent_locset s hstk) hregs)
            (return_regs_agree _ _) (return_regs_outgoing _ _)
  | exec_function_internal s f rs m rs' m' stackBlock halloc hrs =>
      cases hstate with
      | wt_call_state _ _ _ _ hstk hfd hregs hagree hargs =>
          subst rs'
          exact .wt_regular_state s f (.Vptr stackBlock POfs.zero) f.fn_code _ m'
            hstk hfd hfd
            (wt_undef_regs _ _ (wt_call_regs _ hregs))
  | exec_function_external s ef args result rs₁ rs₂ m t m' hargs hext hrs =>
      cases hstate with
      | wt_call_state _ _ _ _ hstk hfd hregs hagree hargsAgree =>
          subst rs₂
          exact .wt_return_state s _ m' hstk
            (wt_setpair _ _ _ (external_call_well_typed hext)
              (wt_undef_caller_save_regs _ hregs))
            (setpair_undef_caller_save_agree _ _ _ _ hagree)
            (setpair_undef_caller_save_outgoing _ _ _)
  | exec_return s f sp rs₀ c rs m =>
      cases hstate with
      | wt_return_state _ _ _ hstk hregs hagree hout =>
          cases hstk with
          | wt_callstack_cons _ _ _ _ _ htail hfun hcode hcaller =>
              exact .wt_regular_state s f sp c rs m htail hfun hcode hregs

omit [ExternalCalls] in
/-- `Lineartyping.wt_initial_state`. -/
theorem wt_initial_state (p : Linear.program) (hwt : wt_program p)
    {st : Linear.State} (hinit : Linear.InitialState p st) : wt_state st := by
  cases hinit with
  | initial_state_intro b fd m₀ hmem hsymbol hfun hsig =>
      exact .wt_call_state [] fd (Locmap.init .Vundef) m₀
        .wt_callstack_nil
        (Genv.find_funct_ptr_prop wt_fundef p hwt hfun)
        wt_init
        (by intro l _; rfl)
        (by intro ty ofs _; rfl)

end Soundness

/-! ## Inversion facts used by stacking -/

theorem wt_state_getstack {s f sp sl ofs ty dst c rs m}
    (h : wt_state
      (.State s f sp (.Lgetstack sl ofs ty dst :: c) rs m)) :
    slot_valid f sl ofs ty = true := by
  cases h with
  | wt_regular_state _ _ _ _ _ _ _ _ hcode _ =>
      simp only [wt_code, List.all_cons, wt_instr,
        Bool.and_eq_true] at hcode
      exact hcode.1.2

theorem wt_state_setstack {s f sp sl ofs ty r c rs m}
    (h : wt_state
      (.State s f sp (.Lsetstack r sl ofs ty :: c) rs m)) :
    slot_valid f sl ofs ty = true ∧ slot_writable sl = true := by
  cases h with
  | wt_regular_state _ _ _ _ _ _ _ _ hcode _ =>
      simp only [wt_code, List.all_cons, wt_instr,
        Bool.and_eq_true] at hcode
      exact hcode.1

theorem wt_state_tailcall {s f sp sig ros c rs m}
    (h : wt_state (.State s f sp (.Ltailcall sig ros :: c) rs m)) :
    size_arguments sig = 0 := by
  cases h with
  | wt_regular_state _ _ _ _ _ _ _ _ hcode _ =>
      simp only [wt_code, List.all_cons, wt_instr,
        Bool.and_eq_true, decide_eq_true_eq] at hcode
      exact hcode.1

theorem wt_state_builtin {s f sp ef args res c rs m}
    (h : wt_state (.State s f sp (.Lbuiltin ef args res :: c) rs m)) :
    (params_of_builtin_args args).all (loc_valid f) = true := by
  cases h with
  | wt_regular_state _ _ _ _ _ _ _ _ hcode _ =>
      simp only [wt_code, List.all_cons, wt_instr,
        Bool.and_eq_true] at hcode
      exact hcode.1.2

theorem wt_callstate_wt_regs {s fd rs m}
    (h : wt_state (.Callstate s fd rs m)) :
    ∀ r, Val.has_type (rs (.R r)) (mreg_type r) := by
  cases h with
  | wt_call_state _ _ _ _ _ _ hregs _ _ => exact fun r => hregs (.R r)

theorem wt_callstate_agree {s fd rs m}
    (h : wt_state (.Callstate s fd rs m)) :
    agree_callee_save rs (Linear.parent_locset s) ∧
      agree_outgoing_arguments (Linear.funsig fd) rs
        (Linear.parent_locset s) := by
  cases h with
  | wt_call_state _ _ _ _ _ _ _ hagree hargs => exact ⟨hagree, hargs⟩

theorem wt_returnstate_agree {s rs m}
    (h : wt_state (.Returnstate s rs m)) :
    agree_callee_save rs (Linear.parent_locset s) ∧ outgoing_undef rs := by
  cases h with
  | wt_return_state _ _ _ _ _ hagree hout => exact ⟨hagree, hout⟩

end Lineartyping
end LCC
