/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Tailcallproof.v`.

  Correctness of the RTL tail-call recognition pass.
-/
import LCC.Backend.Tailcall

namespace LCC
namespace Tailcallproof

open RTL Tailcall

/-! ## Syntactic properties of the transformation -/

/-- `Tailcallproof.return_measure_rec`. -/
def return_measure_rec : Nat → code → node → Nat
  | 0, _, _ => 0
  | n + 1, c, pc =>
      match PTree.get pc c with
      | some (.Inop succ) => return_measure_rec n c succ + 1
      | some (.Iop _ _ _ succ) => return_measure_rec n c succ + 1
      | _ => 0

/-- `Tailcallproof.return_measure`. -/
def return_measure (c : code) (pc : node) : Nat :=
  return_measure_rec niter c pc

/-- `Tailcallproof.return_measure_bounds`. -/
theorem return_measure_bounds (c : code) (pc : node) :
    return_measure c pc ≤ niter := by
  unfold return_measure
  have aux : ∀ n pc, return_measure_rec n c pc ≤ n := by
    intro n
    induction n with
    | zero => intro pc; simp [return_measure_rec]
    | succ n ih =>
        intro pc
        simp only [return_measure_rec]
        cases PTree.get pc c with
        | none => simp
        | some instr =>
            cases instr <;> simp only <;> try omega
            · exact Nat.succ_le_succ (ih _)
            · exact Nat.succ_le_succ (ih _)
  exact aux niter pc

/-- `Tailcallproof.return_measure_rec_incr`. -/
theorem return_measure_rec_incr (c : code) {n₁ n₂ : Nat} {pc : node}
    (hle : n₁ ≤ n₂) :
    return_measure_rec n₁ c pc ≤ return_measure_rec n₂ c pc := by
  induction n₁ generalizing n₂ pc with
  | zero => simp [return_measure_rec]
  | succ n ih =>
      cases n₂ with
      | zero => omega
      | succ n₂ =>
          have hle' : n ≤ n₂ := by omega
          simp only [return_measure_rec]
          cases PTree.get pc c with
          | none => simp
          | some instr =>
              cases instr <;> simp only <;> try omega
              · exact Nat.succ_le_succ (ih hle')
              · exact Nat.succ_le_succ (ih hle')

/-- `Tailcallproof.is_return_measure_rec`. -/
theorem is_return_measure_rec {f : Function} {n n' : Nat} {pc : node}
    {r : reg} (hret : is_return n f pc r = true) (hle : n ≤ n') :
    return_measure_rec n f.fn_code pc =
      return_measure_rec n' f.fn_code pc := by
  induction n generalizing n' pc r with
  | zero => simp [is_return] at hret
  | succ n ih =>
      cases n' with
      | zero => omega
      | succ n' =>
          have hle' : n ≤ n' := by omega
          simp only [is_return] at hret
          simp only [return_measure_rec]
          cases hcode : PTree.get pc f.fn_code with
          | none => simp [hcode] at hret
          | some instr =>
              simp only [hcode] at hret ⊢
              cases instr with
              | Inop succ =>
                  exact congrArg Nat.succ (ih hret hle')
              | Iop op args dst succ =>
                  cases hmove : is_move_operation op args with
                  | none => simp [hmove] at hret
                  | some src =>
                      simp only [hmove] at hret
                      split at hret <;> rename_i heq
                      · exact congrArg Nat.succ (ih hret hle')
                      · contradiction
              | Ireturn result => rfl
              | _ => simp at hret

/-- `Tailcallproof.is_return_spec`. -/
inductive is_return_spec (f : Function) : node → reg → Prop where
  | is_return_none (pc : node) (r : reg)
      (hcode : PTree.get pc f.fn_code = some (.Ireturn none)) :
      is_return_spec f pc r
  | is_return_some (pc : node) (r : reg)
      (hcode : PTree.get pc f.fn_code = some (.Ireturn (some r))) :
      is_return_spec f pc r
  | is_return_nop (pc : node) (r : reg) (succ : node)
      (hcode : PTree.get pc f.fn_code = some (.Inop succ))
      (hnext : is_return_spec f succ r)
      (hlt : return_measure f.fn_code succ < return_measure f.fn_code pc) :
      is_return_spec f pc r
  | is_return_move (pc : node) (r r' : reg) (succ : node)
      (hcode : PTree.get pc f.fn_code =
        some (.Iop .Omove [r] r' succ))
      (hnext : is_return_spec f succ r')
      (hlt : return_measure f.fn_code succ < return_measure f.fn_code pc) :
      is_return_spec f pc r

/-- `Tailcallproof.is_return_charact`. -/
theorem is_return_charact {f : Function} {n : Nat} {pc : node} {r : reg}
    (hret : is_return n f pc r = true) (hle : n ≤ niter) :
    is_return_spec f pc r := by
  induction n generalizing pc r with
  | zero => simp [is_return] at hret
  | succ n ih =>
      have hle' : n ≤ niter := by omega
      have hfull := hret
      simp only [is_return] at hret
      cases hcode : PTree.get pc f.fn_code with
      | none => simp [hcode] at hret
      | some instr =>
          simp only [hcode] at hret
          cases instr with
          | Inop succ =>
              apply is_return_spec.is_return_nop pc r succ hcode (ih hret hle')
              have hpc := is_return_measure_rec hfull hle
              have hsucc := is_return_measure_rec hret hle'
              unfold return_measure
              rw [← hpc, ← hsucc]
              simp [return_measure_rec, hcode]
          | Iop op args dst succ =>
              cases hmove : is_move_operation op args with
              | none => simp [hmove] at hret
              | some src =>
                  simp only [hmove] at hret
                  split at hret <;> rename_i heq
                  · have ⟨hop, hargs⟩ := is_move_operation_correct op args src hmove
                    subst op
                    subst args
                    subst r
                    apply is_return_spec.is_return_move pc src dst succ hcode
                      (ih hret hle')
                    have hpc := is_return_measure_rec hfull hle
                    have hsucc := is_return_measure_rec hret hle'
                    unfold return_measure
                    rw [← hpc, ← hsucc]
                    simp [return_measure_rec, hcode]
                  · contradiction
          | Ireturn result =>
              cases result with
              | none => exact .is_return_none pc r hcode
              | some result =>
                  simp only [decide_eq_true_eq] at hret
                  subst result
                  exact .is_return_some pc r hcode
          | _ => simp at hret

/-- `Tailcallproof.transf_instr_spec`. -/
inductive transf_instr_spec (f : Function) : Instruction → Instruction → Prop where
  | transf_instr_tailcall (sig : Signature) (ros : Sum reg Ident)
      (args : List reg) (res : reg) (succ : node)
      (hstack : f.fn_stacksize = 0)
      (hreturn : is_return_spec f succ res) :
      transf_instr_spec f (.Icall sig ros args res succ)
        (.Itailcall sig ros args)
  | transf_instr_default (instr : Instruction) :
      transf_instr_spec f instr instr

/-- `Tailcallproof.transf_instr_charact`. -/
theorem transf_instr_charact (f : Function) (pc : node)
    (instr : Instruction) (hstack : f.fn_stacksize = 0) :
    transf_instr_spec f instr (transf_instr f pc instr) := by
  cases instr with
  | Icall sig ros args res succ =>
      simp only [transf_instr]
      by_cases hcond :
          (is_return niter f succ res && tailcall_is_possible sig &&
            decide (sig.sig_res = f.fn_sig.sig_res)) = true
      · rw [if_pos hcond]
        obtain ⟨hfirst, _⟩ := Bool.and_eq_true_iff.mp hcond
        obtain ⟨hret, _⟩ := Bool.and_eq_true_iff.mp hfirst
        exact .transf_instr_tailcall sig ros args res succ hstack
          (is_return_charact hret (Nat.le_refl niter))
      · rw [if_neg hcond]
        exact .transf_instr_default _
  | _ => exact .transf_instr_default _

/-- `Tailcallproof.transf_instr_lookup`. -/
theorem transf_instr_lookup {f : Function} {pc : node} {instr : Instruction}
    (hcode : PTree.get pc f.fn_code = some instr) :
    ∃ instr', PTree.get pc (transf_function f).fn_code = some instr' ∧
      transf_instr_spec f instr instr' := by
  unfold Tailcall.transf_function
  split <;> rename_i hguard
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    rcases hguard with ⟨hstack, _⟩
    refine ⟨transf_instr f pc instr, ?_, transf_instr_charact f pc instr hstack⟩
    change PTree.get pc (PTree.map (transf_instr f) f.fn_code) = _
    rw [PTree.gmap, hcode]
    rfl
  · exact ⟨instr, hcode, .transf_instr_default instr⟩

/-- `Tailcallproof.regs_lessdef_init_regs`. -/
theorem regs_lessdef_init_regs (params : List reg) {vl vl' : List Val}
    (hvals : Val.lessdef_list vl vl') :
    regs_lessdef (init_regs vl params) (init_regs vl' params) := by
  induction params generalizing vl vl' with
  | nil =>
      intro r
      simp [init_regs]
      exact .lessdef_refl _
  | cons param params ih =>
      cases hvals with
      | lessdef_list_nil =>
          intro r
          simp [init_regs]
          exact .lessdef_refl _
      | lessdef_list_cons hhead htail =>
          simp only [init_regs]
          exact set_reg_lessdef param _ _ _ _ hhead (ih htail)

private theorem lessdef_eq_of_ne_undef {v v' : Val} (hne : v ≠ .Vundef)
    (hld : Val.lessdef v v') : v = v' := by
  cases hld with
  | lessdef_refl => rfl
  | lessdef_undef => exact (hne rfl).elim

private theorem eval_condition_extends {cond : Condition} {vl : List Val}
    {b : Bool} {m₁ m₂ : Mem} (hmem : Mem.«extends» m₁ m₂)
    (heval : eval_condition cond vl m₁ = some b) :
    eval_condition cond vl m₂ = some b := by
  cases cond <;> cases vl with
  | nil => simp [eval_condition] at heval
  | cons v₁ vl =>
      cases vl with
      | nil =>
          simp only [eval_condition] at heval ⊢
          first
          | exact heval
          | exact Val.cmpu_bool_lessdef _ _ _ _ _ _ _ _
              (fun _ _ hp => Mem.valid_pointer_extends hmem hp)
              (.lessdef_refl _) (.lessdef_refl _) heval
          | exact Val.cmplu_bool_lessdef _ _ _ _ _ _ _ _
              (fun _ _ hp => Mem.valid_pointer_extends hmem hp)
              (.lessdef_refl _) (.lessdef_refl _) heval
      | cons v₂ vl =>
          cases vl with
          | nil =>
              simp only [eval_condition] at heval ⊢
              first
              | exact heval
              | exact Val.cmpu_bool_lessdef _ _ _ _ _ _ _ _
                  (fun _ _ hp => Mem.valid_pointer_extends hmem hp)
                  (.lessdef_refl _) (.lessdef_refl _) heval
              | exact Val.cmplu_bool_lessdef _ _ _ _ _ _ _ _
                  (fun _ _ hp => Mem.valid_pointer_extends hmem hp)
                  (.lessdef_refl _) (.lessdef_refl _) heval
          | cons v₃ vl => simp [eval_condition] at heval

private theorem eval_condition_no_undef {cond : Condition} {vl : List Val}
    {b : Bool} {m : Mem} (heval : eval_condition cond vl m = some b) :
    .Vundef ∉ vl := by
  cases vl with
  | nil => simp
  | cons v₁ vl =>
      cases vl with
      | nil =>
          intro h
          simp only [List.mem_singleton] at h
          subst v₁
          cases cond <;> simp [eval_condition, Val.cmp_bool, Val.cmpu_bool,
            Val.cmpl_bool, Val.cmplu_bool, Val.maskzero_bool] at heval
      | cons v₂ vl =>
          cases vl with
          | nil =>
              intro h
              simp only [List.mem_cons] at h
              rcases h with h | h
              · subst v₁
                cases v₂ <;> cases cond <;>
                  simp [eval_condition, Val.cmp_bool, Val.cmpu_bool,
                    Val.cmpl_bool, Val.cmplu_bool, Val.cmpf_bool,
                    Val.cmpfs_bool] at heval
              · simp at h
                subst v₂
                cases v₁ <;> cases cond <;>
                  simp [eval_condition, Val.cmp_bool, Val.cmpu_bool,
                    Val.cmpl_bool, Val.cmplu_bool, Val.cmpf_bool,
                    Val.cmpfs_bool] at heval
          | cons v₃ vl =>
              cases cond <;> simp [eval_condition] at heval

private theorem eval_condition_lessdef {cond : Condition} {vl₁ vl₂ : List Val}
    {b : Bool} {m₁ m₂ : Mem} (hvals : Val.lessdef_list vl₁ vl₂)
    (hmem : Mem.«extends» m₁ m₂)
    (heval : eval_condition cond vl₁ m₁ = some b) :
    eval_condition cond vl₂ m₂ = some b := by
  rcases Val.lessdef_list_inv vl₁ vl₂ hvals with heq | hundef
  · subst vl₂
    exact eval_condition_extends hmem heval
  · exact (eval_condition_no_undef heval hundef).elim

private theorem eval_addressing_some_of_lessdef {F V : Type}
    {ge : Genv.T F V} {sp : Val} {addr : Addressing} {vl₁ vl₂ : List Val}
    {v₁ : Val} (hvals : Val.lessdef_list vl₁ vl₂)
    (heval : eval_addressing ge sp addr vl₁ = some v₁) :
    ∃ v₂, eval_addressing ge sp addr vl₂ = some v₂ := by
  cases hvals with
  | lessdef_list_nil => exact ⟨v₁, heval⟩
  | lessdef_list_cons h₁ htail =>
      cases htail with
      | lessdef_list_nil =>
          cases addr <;>
            simp [eval_addressing, eval_addressing64, Archi.ptr64] at heval ⊢
      | lessdef_list_cons h₂ htail =>
          cases htail with
          | lessdef_list_nil =>
              cases addr <;>
                simp [eval_addressing, eval_addressing64, Archi.ptr64] at heval ⊢
          | lessdef_list_cons h₃ htail =>
              cases addr <;>
                simp [eval_addressing, eval_addressing64, Archi.ptr64] at heval

private theorem eval_addressing_undef {F V : Type} {ge : Genv.T F V}
    {sp : Val} {addr : Addressing} {vl : List Val} {v : Val}
    (heval : eval_addressing ge sp addr vl = some v) (hundef : .Vundef ∈ vl) :
    v = .Vundef := by
  cases vl with
  | nil => simp at hundef
  | cons v₁ vl =>
      cases vl with
      | nil =>
          simp only [List.mem_singleton] at hundef
          subst v₁
          cases addr <;>
            simp [eval_addressing, eval_addressing64, Archi.ptr64,
              Val.addl, Val.mull] at heval <;> cases heval <;> rfl
      | cons v₂ vl =>
          cases vl with
          | nil =>
              simp at hundef
              rcases hundef with hundef | hundef
              · subst v₁
                cases v₂ <;> cases addr <;>
                  simp [eval_addressing, eval_addressing64, Archi.ptr64,
                    Val.addl] at heval <;> cases heval <;> rfl
              · subst v₂
                cases v₁ <;> cases addr <;>
                  simp [eval_addressing, eval_addressing64, Archi.ptr64,
                    Val.addl, Val.mull] at heval <;> cases heval <;> rfl
          | cons v₃ vl =>
              cases addr <;>
                simp [eval_addressing, eval_addressing64, Archi.ptr64] at heval

private theorem eval_addressing_lessdef {F V : Type} {ge : Genv.T F V}
    {sp : Val} {addr : Addressing} {vl₁ vl₂ : List Val} {v₁ : Val}
    (hvals : Val.lessdef_list vl₁ vl₂)
    (heval : eval_addressing ge sp addr vl₁ = some v₁) :
    ∃ v₂, eval_addressing ge sp addr vl₂ = some v₂ ∧
      Val.lessdef v₁ v₂ := by
  obtain ⟨v₂, heval₂⟩ := eval_addressing_some_of_lessdef hvals heval
  refine ⟨v₂, heval₂, ?_⟩
  rcases Val.lessdef_list_inv vl₁ vl₂ hvals with heq | hundef
  · subst vl₂
    rw [heval] at heval₂
    cases heval₂
    exact .lessdef_refl _
  · rw [eval_addressing_undef heval hundef]
    exact .lessdef_undef _

private theorem eval_addressing32_some_of_lessdef {F V : Type}
    {ge : Genv.T F V} {sp : Val} {addr : Addressing} {vl₁ vl₂ : List Val}
    {v₁ : Val} (hvals : Val.lessdef_list vl₁ vl₂)
    (heval : eval_addressing32 ge sp addr vl₁ = some v₁) :
    ∃ v₂, eval_addressing32 ge sp addr vl₂ = some v₂ := by
  cases hvals with
  | lessdef_list_nil => exact ⟨v₁, heval⟩
  | lessdef_list_cons h₁ htail =>
      cases htail with
      | lessdef_list_nil =>
          cases addr <;>
            simp [eval_addressing32, Archi.ptr64] at heval ⊢
      | lessdef_list_cons h₂ htail =>
          cases htail with
          | lessdef_list_nil =>
              cases addr <;>
                simp [eval_addressing32] at heval ⊢
          | lessdef_list_cons h₃ htail =>
              cases addr <;> simp [eval_addressing32] at heval

private theorem eval_addressing32_undef {F V : Type} {ge : Genv.T F V}
    {sp : Val} {addr : Addressing} {vl : List Val} {v : Val}
    (heval : eval_addressing32 ge sp addr vl = some v)
    (hundef : .Vundef ∈ vl) : v = .Vundef := by
  cases vl with
  | nil => simp at hundef
  | cons v₁ vl =>
      cases vl with
      | nil =>
          simp only [List.mem_singleton] at hundef
          subst v₁
          cases addr <;>
            simp [eval_addressing32, Archi.ptr64, Val.add, Val.mul] at heval <;>
            cases heval <;> rfl
      | cons v₂ vl =>
          cases vl with
          | nil =>
              simp at hundef
              rcases hundef with hundef | hundef
              · subst v₁
                cases v₂ <;> cases addr <;>
                  simp [eval_addressing32, Val.add]
                    at heval <;> cases heval <;> rfl
              · subst v₂
                cases v₁ <;> cases addr <;>
                  simp [eval_addressing32, Val.add, Val.mul]
                    at heval <;> cases heval <;> rfl
          | cons v₃ vl =>
              cases addr <;> simp [eval_addressing32] at heval

private theorem eval_addressing32_lessdef {F V : Type} {ge : Genv.T F V}
    {sp : Val} {addr : Addressing} {vl₁ vl₂ : List Val} {v₁ : Val}
    (hvals : Val.lessdef_list vl₁ vl₂)
    (heval : eval_addressing32 ge sp addr vl₁ = some v₁) :
    ∃ v₂, eval_addressing32 ge sp addr vl₂ = some v₂ ∧
      Val.lessdef v₁ v₂ := by
  obtain ⟨v₂, heval₂⟩ := eval_addressing32_some_of_lessdef hvals heval
  refine ⟨v₂, heval₂, ?_⟩
  rcases Val.lessdef_list_inv vl₁ vl₂ hvals with heq | hundef
  · subst vl₂
    rw [heval] at heval₂
    cases heval₂
    exact .lessdef_refl _
  · rw [eval_addressing32_undef heval hundef]
    exact .lessdef_undef _

private theorem eval_addressing64_lessdef {F V : Type} {ge : Genv.T F V}
    {sp : Val} {addr : Addressing} {vl₁ vl₂ : List Val} {v₁ : Val}
    (hvals : Val.lessdef_list vl₁ vl₂)
    (heval : eval_addressing64 ge sp addr vl₁ = some v₁) :
    ∃ v₂, eval_addressing64 ge sp addr vl₂ = some v₂ ∧
      Val.lessdef v₁ v₂ := by
  exact eval_addressing_lessdef hvals
    (by simpa [eval_addressing, Archi.ptr64] using heval)

private theorem unary_lessdef {f : Val → Val}
    (hundef : f .Vundef = .Vundef) {v₁ v₂ : Val}
    (hval : Val.lessdef v₁ v₂) : Val.lessdef (f v₁) (f v₂) := by
  cases hval with
  | lessdef_refl => exact .lessdef_refl _
  | lessdef_undef => rw [hundef]; exact .lessdef_undef _

private theorem binary_lessdef {f : Val → Val → Val}
    (hundef₁ : ∀ v, f .Vundef v = .Vundef)
    (hundef₂ : ∀ v, f v .Vundef = .Vundef)
    {v₁ v₁' v₂ v₂' : Val} (hval₁ : Val.lessdef v₁ v₁')
    (hval₂ : Val.lessdef v₂ v₂') : Val.lessdef (f v₁ v₂) (f v₁' v₂') := by
  cases hval₁ with
  | lessdef_undef => rw [hundef₁]; exact .lessdef_undef _
  | lessdef_refl =>
      cases hval₂ with
      | lessdef_refl => exact .lessdef_refl _
      | lessdef_undef => rw [hundef₂]; exact .lessdef_undef _

private theorem eval_unary_lessdef {f : Val → Val}
    (hundef : f .Vundef = .Vundef) {v₁ v₂ r₁ : Val}
    (hval : Val.lessdef v₁ v₂) (heval : some (f v₁) = some r₁) :
    ∃ r₂, some (f v₂) = some r₂ ∧ Val.lessdef r₁ r₂ := by
  cases heval
  exact ⟨f v₂, rfl, unary_lessdef hundef hval⟩

private theorem eval_binary_lessdef {f : Val → Val → Val}
    (hundef₁ : ∀ v, f .Vundef v = .Vundef)
    (hundef₂ : ∀ v, f v .Vundef = .Vundef)
    {v₁ v₁' v₂ v₂' r₁ : Val}
    (hval₁ : Val.lessdef v₁ v₁') (hval₂ : Val.lessdef v₂ v₂')
    (heval : some (f v₁ v₂) = some r₁) :
    ∃ r₂, some (f v₁' v₂') = some r₂ ∧ Val.lessdef r₁ r₂ := by
  cases heval
  exact ⟨f v₁' v₂', rfl,
    binary_lessdef hundef₁ hundef₂ hval₁ hval₂⟩

private theorem eval_unary_option_lessdef {f : Val → Option Val}
    (hundef : f .Vundef = none) {v₁ v₂ r₁ : Val}
    (hval : Val.lessdef v₁ v₂) (heval : f v₁ = some r₁) :
    ∃ r₂, f v₂ = some r₂ ∧ Val.lessdef r₁ r₂ := by
  cases hval with
  | lessdef_refl => exact ⟨r₁, heval, .lessdef_refl _⟩
  | lessdef_undef => rw [hundef] at heval; contradiction

private theorem eval_binary_option_lessdef {f : Val → Val → Option Val}
    (hundef₁ : ∀ v, f .Vundef v = none)
    (hundef₂ : ∀ v, f v .Vundef = none)
    {v₁ v₁' v₂ v₂' r₁ : Val}
    (hval₁ : Val.lessdef v₁ v₁') (hval₂ : Val.lessdef v₂ v₂')
    (heval : f v₁ v₂ = some r₁) :
    ∃ r₂, f v₁' v₂' = some r₂ ∧ Val.lessdef r₁ r₂ := by
  cases hval₁ with
  | lessdef_undef => rw [hundef₁] at heval; contradiction
  | lessdef_refl =>
      cases hval₂ with
      | lessdef_refl => exact ⟨r₁, heval, .lessdef_refl _⟩
      | lessdef_undef => rw [hundef₂] at heval; contradiction

private theorem select_condition_lessdef {cond : Condition} {ty : Typ}
    {v₁ v₁' v₂ v₂' : Val} {args₁ args₂ : List Val} {m₁ m₂ : Mem}
    (hval₁ : Val.lessdef v₁ v₁') (hval₂ : Val.lessdef v₂ v₂')
    (hargs : Val.lessdef_list args₁ args₂) (hmem : Mem.«extends» m₁ m₂) :
    Val.lessdef
      (Val.select (eval_condition cond args₁ m₁) v₁ v₂ ty)
      (Val.select (eval_condition cond args₂ m₂) v₁' v₂' ty) := by
  apply Val.select_lessdef _ _ _ _ _ _ ty
  · cases heval : eval_condition cond args₁ m₁ with
    | none => exact Or.inl rfl
    | some b =>
        exact Or.inr (eval_condition_lessdef hargs hmem heval).symm
  · exact hval₁
  · exact hval₂

private theorem of_condition_lessdef {cond : Condition} {args₁ args₂ : List Val}
    {m₁ m₂ : Mem} (hargs : Val.lessdef_list args₁ args₂)
    (hmem : Mem.«extends» m₁ m₂) :
    Val.lessdef (Val.of_optbool (eval_condition cond args₁ m₁))
      (Val.of_optbool (eval_condition cond args₂ m₂)) := by
  apply Val.of_optbool_lessdef
  exact fun _ heval => eval_condition_lessdef hargs hmem heval

private def nullary_value (v : Val) : List Val → Option Val
  | [] => some v
  | _ => none

private def unary_value (f : Val → Val) : List Val → Option Val
  | [v] => some (f v)
  | _ => none

private def unary_option (f : Val → Option Val) : List Val → Option Val
  | [v] => f v
  | _ => none

private def binary_value (f : Val → Val → Val) : List Val → Option Val
  | [v₁, v₂] => some (f v₁ v₂)
  | _ => none

private def binary_option (f : Val → Val → Option Val) :
    List Val → Option Val
  | [v₁, v₂] => f v₁ v₂
  | _ => none

private theorem nullary_value_lessdef {v r : Val} {vl₁ vl₂ : List Val}
    (hvals : Val.lessdef_list vl₁ vl₂)
    (heval : nullary_value v vl₁ = some r) :
    ∃ r', nullary_value v vl₂ = some r' ∧ Val.lessdef r r' := by
  cases hvals with
  | lessdef_list_nil => cases heval; exact ⟨v, rfl, .lessdef_refl _⟩
  | lessdef_list_cons _ _ => simp [nullary_value] at heval

private theorem unary_value_lessdef {f : Val → Val}
    (hundef : f .Vundef = .Vundef) {vl₁ vl₂ : List Val} {r : Val}
    (hvals : Val.lessdef_list vl₁ vl₂)
    (heval : unary_value f vl₁ = some r) :
    ∃ r', unary_value f vl₂ = some r' ∧ Val.lessdef r r' := by
  cases hvals with
  | lessdef_list_nil => simp [unary_value] at heval
  | lessdef_list_cons hval htail =>
      cases htail with
      | lessdef_list_nil => exact eval_unary_lessdef hundef hval heval
      | lessdef_list_cons _ _ => simp [unary_value] at heval

private theorem unary_option_lessdef {f : Val → Option Val}
    (hundef : f .Vundef = none) {vl₁ vl₂ : List Val} {r : Val}
    (hvals : Val.lessdef_list vl₁ vl₂)
    (heval : unary_option f vl₁ = some r) :
    ∃ r', unary_option f vl₂ = some r' ∧ Val.lessdef r r' := by
  cases hvals with
  | lessdef_list_nil => simp [unary_option] at heval
  | lessdef_list_cons hval htail =>
      cases htail with
      | lessdef_list_nil => exact eval_unary_option_lessdef hundef hval heval
      | lessdef_list_cons _ _ => simp [unary_option] at heval

private theorem binary_value_lessdef {f : Val → Val → Val}
    (hundef₁ : ∀ v, f .Vundef v = .Vundef)
    (hundef₂ : ∀ v, f v .Vundef = .Vundef)
    {vl₁ vl₂ : List Val} {r : Val}
    (hvals : Val.lessdef_list vl₁ vl₂)
    (heval : binary_value f vl₁ = some r) :
    ∃ r', binary_value f vl₂ = some r' ∧ Val.lessdef r r' := by
  cases hvals with
  | lessdef_list_nil => simp [binary_value] at heval
  | lessdef_list_cons hval₁ htail =>
      cases htail with
      | lessdef_list_nil => simp [binary_value] at heval
      | lessdef_list_cons hval₂ htail =>
          cases htail with
          | lessdef_list_nil =>
              exact eval_binary_lessdef hundef₁ hundef₂ hval₁ hval₂ heval
          | lessdef_list_cons _ _ => simp [binary_value] at heval

private theorem binary_option_lessdef {f : Val → Val → Option Val}
    (hundef₁ : ∀ v, f .Vundef v = none)
    (hundef₂ : ∀ v, f v .Vundef = none)
    {vl₁ vl₂ : List Val} {r : Val}
    (hvals : Val.lessdef_list vl₁ vl₂)
    (heval : binary_option f vl₁ = some r) :
    ∃ r', binary_option f vl₂ = some r' ∧ Val.lessdef r r' := by
  cases hvals with
  | lessdef_list_nil => simp [binary_option] at heval
  | lessdef_list_cons hval₁ htail =>
      cases htail with
      | lessdef_list_nil => simp [binary_option] at heval
      | lessdef_list_cons hval₂ htail =>
          cases htail with
          | lessdef_list_nil =>
              exact eval_binary_option_lessdef hundef₁ hundef₂
                hval₁ hval₂ heval
          | lessdef_list_cons _ _ => simp [binary_option] at heval

private theorem cmp_value_lessdef {cond : Condition} {vl₁ vl₂ : List Val}
    {r : Val} {m₁ m₂ : Mem} (hvals : Val.lessdef_list vl₁ vl₂)
    (hmem : Mem.«extends» m₁ m₂)
    (heval : some (Val.of_optbool (eval_condition cond vl₁ m₁)) = some r) :
    ∃ r', some (Val.of_optbool (eval_condition cond vl₂ m₂)) = some r' ∧
      Val.lessdef r r' := by
  cases heval
  exact ⟨_, rfl, of_condition_lessdef hvals hmem⟩

private theorem select_value_lessdef {cond : Condition} {ty : Typ}
    {vl₁ vl₂ : List Val} {r : Val} {m₁ m₂ : Mem}
    (hvals : Val.lessdef_list vl₁ vl₂) (hmem : Mem.«extends» m₁ m₂)
    (heval : (match vl₁ with
      | v₁ :: v₂ :: args =>
          some (Val.select (eval_condition cond args m₁) v₁ v₂ ty)
      | _ => none) = some r) :
    ∃ r', (match vl₂ with
      | v₁ :: v₂ :: args =>
          some (Val.select (eval_condition cond args m₂) v₁ v₂ ty)
      | _ => none) = some r' ∧ Val.lessdef r r' := by
  cases hvals with
  | lessdef_list_nil => simp at heval
  | lessdef_list_cons hval₁ htail =>
      cases htail with
      | lessdef_list_nil => simp at heval
      | lessdef_list_cons hval₂ hargs =>
          cases heval
          exact ⟨_, rfl, select_condition_lessdef hval₁ hval₂ hargs hmem⟩

private theorem eval_operation_nullary {F V : Type} {ge : Genv.T F V}
    {sp : Val} {op : Operation} {v : Val}
    (hop : ∀ vl m, eval_operation ge sp op vl m = nullary_value v vl)
    {vl₁ vl₂ : List Val} {r : Val} {m₁ m₂ : Mem}
    (hvals : Val.lessdef_list vl₁ vl₂)
    (heval : eval_operation ge sp op vl₁ m₁ = some r) :
    ∃ r', eval_operation ge sp op vl₂ m₂ = some r' ∧
      Val.lessdef r r' := by
  rw [hop] at heval ⊢
  exact nullary_value_lessdef hvals heval

private theorem eval_operation_unary_value {F V : Type} {ge : Genv.T F V}
    {sp : Val} {op : Operation} {f : Val → Val}
    (hop : ∀ vl m, eval_operation ge sp op vl m = unary_value f vl)
    (hundef : f .Vundef = .Vundef) {vl₁ vl₂ : List Val} {r : Val}
    {m₁ m₂ : Mem} (hvals : Val.lessdef_list vl₁ vl₂)
    (heval : eval_operation ge sp op vl₁ m₁ = some r) :
    ∃ r', eval_operation ge sp op vl₂ m₂ = some r' ∧
      Val.lessdef r r' := by
  rw [hop] at heval ⊢
  exact unary_value_lessdef hundef hvals heval

private theorem eval_operation_unary_option {F V : Type} {ge : Genv.T F V}
    {sp : Val} {op : Operation} {f : Val → Option Val}
    (hop : ∀ vl m, eval_operation ge sp op vl m = unary_option f vl)
    (hundef : f .Vundef = none) {vl₁ vl₂ : List Val} {r : Val}
    {m₁ m₂ : Mem} (hvals : Val.lessdef_list vl₁ vl₂)
    (heval : eval_operation ge sp op vl₁ m₁ = some r) :
    ∃ r', eval_operation ge sp op vl₂ m₂ = some r' ∧
      Val.lessdef r r' := by
  rw [hop] at heval ⊢
  exact unary_option_lessdef hundef hvals heval

private theorem eval_operation_binary_value {F V : Type} {ge : Genv.T F V}
    {sp : Val} {op : Operation} {f : Val → Val → Val}
    (hop : ∀ vl m, eval_operation ge sp op vl m = binary_value f vl)
    (hundef₁ : ∀ v, f .Vundef v = .Vundef)
    (hundef₂ : ∀ v, f v .Vundef = .Vundef)
    {vl₁ vl₂ : List Val} {r : Val} {m₁ m₂ : Mem}
    (hvals : Val.lessdef_list vl₁ vl₂)
    (heval : eval_operation ge sp op vl₁ m₁ = some r) :
    ∃ r', eval_operation ge sp op vl₂ m₂ = some r' ∧
      Val.lessdef r r' := by
  rw [hop] at heval ⊢
  exact binary_value_lessdef hundef₁ hundef₂ hvals heval

private theorem eval_operation_binary_option {F V : Type} {ge : Genv.T F V}
    {sp : Val} {op : Operation} {f : Val → Val → Option Val}
    (hop : ∀ vl m, eval_operation ge sp op vl m = binary_option f vl)
    (hundef₁ : ∀ v, f .Vundef v = none)
    (hundef₂ : ∀ v, f v .Vundef = none)
    {vl₁ vl₂ : List Val} {r : Val} {m₁ m₂ : Mem}
    (hvals : Val.lessdef_list vl₁ vl₂)
    (heval : eval_operation ge sp op vl₁ m₁ = some r) :
    ∃ r', eval_operation ge sp op vl₂ m₂ = some r' ∧
      Val.lessdef r r' := by
  rw [hop] at heval ⊢
  exact binary_option_lessdef hundef₁ hundef₂ hvals heval

local macro "unary_shape" : term =>
  `(by
      intro vl m
      cases vl with
      | nil => rfl
      | cons v vl => cases vl <;> rfl)

local macro "binary_shape" : term =>
  `(by
      intro vl m
      cases vl with
      | nil => rfl
      | cons v₁ vl =>
          cases vl with
          | nil => rfl
          | cons v₂ vl => cases vl <;> rfl)

local macro "operation_shape" : term =>
  `(by
      intro vl m
      cases vl with
      | nil => rfl
      | cons v₁ vl =>
          cases vl with
          | nil => rfl
          | cons v₂ vl => cases vl <;> rfl)

local macro "strict_right" : term =>
  `(fun v => by cases v <;> rfl)

private theorem eval_operation_lessdef {F V : Type} {ge : Genv.T F V}
    {sp : Val} {op : Operation} {vl₁ vl₂ : List Val} {v₁ : Val}
    {m₁ m₂ : Mem} (hvals : Val.lessdef_list vl₁ vl₂)
    (hmem : Mem.«extends» m₁ m₂)
    (heval : eval_operation ge sp op vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge sp op vl₂ m₂ = some v₂ ∧
      Val.lessdef v₁ v₂ := by
  cases op with
  | Omove =>
      exact eval_operation_unary_value (f := fun v => v)
        (by intro vl m; cases vl with
            | nil => rfl
            | cons v vl => cases vl <;> rfl) rfl hvals heval
  | Ointconst n =>
      exact eval_operation_nullary (v := .Vint n)
        (by intro vl m; cases vl <;> rfl) hvals heval
  | Olongconst n =>
      exact eval_operation_nullary (v := .Vlong n)
        (by intro vl m; cases vl <;> rfl) hvals heval
  | Ofloatconst n =>
      exact eval_operation_nullary (v := .Vfloat n)
        (by intro vl m; cases vl <;> rfl) hvals heval
  | Osingleconst n =>
      exact eval_operation_nullary (v := .Vsingle n)
        (by intro vl m; cases vl <;> rfl) hvals heval
  | Oindirectsymbol id =>
      exact eval_operation_nullary
        (v := Genv.symbol_address ge id POfs.zero)
        (by intro vl m; cases vl <;> rfl) hvals heval
  | Ocast8signed =>
      exact eval_operation_unary_value (f := Val.sign_ext 8)
        (by intro vl m; cases vl with
            | nil => rfl
            | cons v vl => cases vl <;> rfl) rfl hvals heval
  | Ocast8unsigned =>
      exact eval_operation_unary_value (f := Val.zero_ext 8)
        (by intro vl m; cases vl with
            | nil => rfl
            | cons v vl => cases vl <;> rfl) rfl hvals heval
  | Ocast16signed =>
      exact eval_operation_unary_value (f := Val.sign_ext 16)
        (by intro vl m; cases vl with
            | nil => rfl
            | cons v vl => cases vl <;> rfl) rfl hvals heval
  | Ocast16unsigned =>
      exact eval_operation_unary_value (f := Val.zero_ext 16)
        (by intro vl m; cases vl with
            | nil => rfl
            | cons v vl => cases vl <;> rfl) rfl hvals heval
  | Oneg =>
      exact eval_operation_unary_value (f := Val.neg)
        (by intro vl m; cases vl with
            | nil => rfl
            | cons v vl => cases vl <;> rfl) rfl hvals heval
  | Osub =>
      exact eval_operation_binary_value (f := Val.sub)
        (by intro vl m; cases vl with
            | nil => rfl
            | cons v₁ vl => cases vl with
              | nil => rfl
              | cons v₂ vl => cases vl <;> rfl)
        strict_right (fun v => by cases v <;> rfl) hvals heval
  | Omul =>
      exact eval_operation_binary_value (f := Val.mul)
        (by intro vl m; cases vl with
            | nil => rfl
            | cons v₁ vl => cases vl with
              | nil => rfl
              | cons v₂ vl => cases vl <;> rfl)
        strict_right (fun v => by cases v <;> rfl) hvals heval
  | Omulimm n =>
      exact eval_operation_unary_value (f := fun v => Val.mul v (.Vint n))
        operation_shape rfl hvals heval
  | Omulhs =>
      exact eval_operation_binary_value (f := Val.mulhs) operation_shape
        strict_right strict_right hvals heval
  | Omulhu =>
      exact eval_operation_binary_value (f := Val.mulhu) operation_shape
        strict_right strict_right hvals heval
  | Odiv =>
      exact eval_operation_binary_option (f := Val.divs) operation_shape
        strict_right strict_right hvals heval
  | Odivu =>
      exact eval_operation_binary_option (f := Val.divu) operation_shape
        strict_right strict_right hvals heval
  | Omod =>
      exact eval_operation_binary_option (f := Val.mods) operation_shape
        strict_right strict_right hvals heval
  | Omodu =>
      exact eval_operation_binary_option (f := Val.modu) operation_shape
        strict_right strict_right hvals heval
  | Oand =>
      exact eval_operation_binary_value (f := Val.and) operation_shape
        strict_right strict_right hvals heval
  | Oandimm n =>
      exact eval_operation_unary_value (f := fun v => Val.and v (.Vint n))
        operation_shape rfl hvals heval
  | Oor =>
      exact eval_operation_binary_value (f := Val.or) operation_shape
        strict_right strict_right hvals heval
  | Oorimm n =>
      exact eval_operation_unary_value (f := fun v => Val.or v (.Vint n))
        operation_shape rfl hvals heval
  | Oxor =>
      exact eval_operation_binary_value (f := Val.xor) operation_shape
        strict_right strict_right hvals heval
  | Oxorimm n =>
      exact eval_operation_unary_value (f := fun v => Val.xor v (.Vint n))
        operation_shape rfl hvals heval
  | Onot =>
      exact eval_operation_unary_value (f := Val.notint)
        operation_shape rfl hvals heval
  | Oshl =>
      exact eval_operation_binary_value (f := Val.shl) operation_shape
        strict_right strict_right hvals heval
  | Oshlimm n =>
      exact eval_operation_unary_value (f := fun v => Val.shl v (.Vint n))
        operation_shape rfl hvals heval
  | Oshr =>
      exact eval_operation_binary_value (f := Val.shr) operation_shape
        strict_right strict_right hvals heval
  | Oshrimm n =>
      exact eval_operation_unary_value (f := fun v => Val.shr v (.Vint n))
        operation_shape rfl hvals heval
  | Oshrximm n =>
      exact eval_operation_unary_option (f := fun v => Val.shrx v (.Vint n))
        operation_shape rfl hvals heval
  | Oshru =>
      exact eval_operation_binary_value (f := Val.shru) operation_shape
        strict_right strict_right hvals heval
  | Oshruimm n =>
      exact eval_operation_unary_value (f := fun v => Val.shru v (.Vint n))
        operation_shape rfl hvals heval
  | Ororimm n =>
      exact eval_operation_unary_value (f := fun v => Val.ror v (.Vint n))
        operation_shape rfl hvals heval
  | Oshldimm n =>
      exact eval_operation_binary_value
        (f := fun v₁ v₂ => Val.or (Val.shl v₁ (.Vint n))
          (Val.shru v₂ (.Vint (I32.sub I32.iwordsize n))))
        operation_shape strict_right
        (fun v => by cases v <;> simp [Val.shl, Val.shru, Val.or]) hvals heval
  | Olea addr =>
      change eval_addressing32 ge sp addr vl₁ = some v₁ at heval
      change ∃ v₂, eval_addressing32 ge sp addr vl₂ = some v₂ ∧
        Val.lessdef v₁ v₂
      exact eval_addressing32_lessdef hvals heval
  | Omakelong =>
      exact eval_operation_binary_value (f := Val.longofwords) operation_shape
        strict_right strict_right hvals heval
  | Olowlong =>
      exact eval_operation_unary_value (f := Val.loword)
        operation_shape rfl hvals heval
  | Ohighlong =>
      exact eval_operation_unary_value (f := Val.hiword)
        operation_shape rfl hvals heval
  | Ocast32signed =>
      exact eval_operation_unary_value (f := Val.longofint)
        operation_shape rfl hvals heval
  | Ocast32unsigned =>
      exact eval_operation_unary_value (f := Val.longofintu)
        operation_shape rfl hvals heval
  | Onegl =>
      exact eval_operation_unary_value (f := Val.negl)
        operation_shape rfl hvals heval
  | Oaddlimm n =>
      exact eval_operation_unary_value (f := fun v => Val.addl v (.Vlong n))
        operation_shape rfl hvals heval
  | Osubl =>
      exact eval_operation_binary_value (f := Val.subl) operation_shape
        strict_right strict_right hvals heval
  | Omull =>
      exact eval_operation_binary_value (f := Val.mull) operation_shape
        strict_right strict_right hvals heval
  | Omullimm n =>
      exact eval_operation_unary_value (f := fun v => Val.mull v (.Vlong n))
        operation_shape rfl hvals heval
  | Omullhs =>
      exact eval_operation_binary_value (f := Val.mullhs) operation_shape
        strict_right strict_right hvals heval
  | Omullhu =>
      exact eval_operation_binary_value (f := Val.mullhu) operation_shape
        strict_right strict_right hvals heval
  | Odivl =>
      exact eval_operation_binary_option (f := Val.divls) operation_shape
        strict_right strict_right hvals heval
  | Odivlu =>
      exact eval_operation_binary_option (f := Val.divlu) operation_shape
        strict_right strict_right hvals heval
  | Omodl =>
      exact eval_operation_binary_option (f := Val.modls) operation_shape
        strict_right strict_right hvals heval
  | Omodlu =>
      exact eval_operation_binary_option (f := Val.modlu) operation_shape
        strict_right strict_right hvals heval
  | Oandl =>
      exact eval_operation_binary_value (f := Val.andl) operation_shape
        strict_right strict_right hvals heval
  | Oandlimm n =>
      exact eval_operation_unary_value (f := fun v => Val.andl v (.Vlong n))
        operation_shape rfl hvals heval
  | Oorl =>
      exact eval_operation_binary_value (f := Val.orl) operation_shape
        strict_right strict_right hvals heval
  | Oorlimm n =>
      exact eval_operation_unary_value (f := fun v => Val.orl v (.Vlong n))
        operation_shape rfl hvals heval
  | Oxorl =>
      exact eval_operation_binary_value (f := Val.xorl) operation_shape
        strict_right strict_right hvals heval
  | Oxorlimm n =>
      exact eval_operation_unary_value (f := fun v => Val.xorl v (.Vlong n))
        operation_shape rfl hvals heval
  | Onotl =>
      exact eval_operation_unary_value (f := Val.notl)
        operation_shape rfl hvals heval
  | Oshll =>
      exact eval_operation_binary_value (f := Val.shll) operation_shape
        strict_right strict_right hvals heval
  | Oshllimm n =>
      exact eval_operation_unary_value (f := fun v => Val.shll v (.Vint n))
        operation_shape rfl hvals heval
  | Oshrl =>
      exact eval_operation_binary_value (f := Val.shrl) operation_shape
        strict_right strict_right hvals heval
  | Oshrlimm n =>
      exact eval_operation_unary_value (f := fun v => Val.shrl v (.Vint n))
        operation_shape rfl hvals heval
  | Oshrxlimm n =>
      exact eval_operation_unary_option (f := fun v => Val.shrxl v (.Vint n))
        operation_shape rfl hvals heval
  | Oshrlu =>
      exact eval_operation_binary_value (f := Val.shrlu) operation_shape
        strict_right strict_right hvals heval
  | Oshrluimm n =>
      exact eval_operation_unary_value (f := fun v => Val.shrlu v (.Vint n))
        operation_shape rfl hvals heval
  | Ororlimm n =>
      exact eval_operation_unary_value (f := fun v => Val.rorl v (.Vint n))
        operation_shape rfl hvals heval
  | Oleal addr =>
      change eval_addressing64 ge sp addr vl₁ = some v₁ at heval
      change ∃ v₂, eval_addressing64 ge sp addr vl₂ = some v₂ ∧
        Val.lessdef v₁ v₂
      exact eval_addressing64_lessdef hvals heval
  | Onegf =>
      exact eval_operation_unary_value (f := Val.negf)
        operation_shape rfl hvals heval
  | Oabsf =>
      exact eval_operation_unary_value (f := Val.absf)
        operation_shape rfl hvals heval
  | Oaddf =>
      exact eval_operation_binary_value (f := Val.addf) operation_shape
        strict_right strict_right hvals heval
  | Osubf =>
      exact eval_operation_binary_value (f := Val.subf) operation_shape
        strict_right strict_right hvals heval
  | Omulf =>
      exact eval_operation_binary_value (f := Val.mulf) operation_shape
        strict_right strict_right hvals heval
  | Odivf =>
      exact eval_operation_binary_value (f := Val.divf) operation_shape
        strict_right strict_right hvals heval
  | Omaxf =>
      exact eval_operation_binary_value (f := maxf) operation_shape
        strict_right strict_right hvals heval
  | Ominf =>
      exact eval_operation_binary_value (f := minf) operation_shape
        strict_right strict_right hvals heval
  | Onegfs =>
      exact eval_operation_unary_value (f := Val.negfs)
        operation_shape rfl hvals heval
  | Oabsfs =>
      exact eval_operation_unary_value (f := Val.absfs)
        operation_shape rfl hvals heval
  | Oaddfs =>
      exact eval_operation_binary_value (f := Val.addfs) operation_shape
        strict_right strict_right hvals heval
  | Osubfs =>
      exact eval_operation_binary_value (f := Val.subfs) operation_shape
        strict_right strict_right hvals heval
  | Omulfs =>
      exact eval_operation_binary_value (f := Val.mulfs) operation_shape
        strict_right strict_right hvals heval
  | Odivfs =>
      exact eval_operation_binary_value (f := Val.divfs) operation_shape
        strict_right strict_right hvals heval
  | Osingleoffloat =>
      exact eval_operation_unary_value (f := Val.singleoffloat)
        operation_shape rfl hvals heval
  | Ofloatofsingle =>
      exact eval_operation_unary_value (f := Val.floatofsingle)
        operation_shape rfl hvals heval
  | Ointoffloat =>
      exact eval_operation_unary_option (f := Val.intoffloat)
        operation_shape rfl hvals heval
  | Ofloatofint =>
      exact eval_operation_unary_option (f := Val.floatofint)
        operation_shape rfl hvals heval
  | Ointofsingle =>
      exact eval_operation_unary_option (f := Val.intofsingle)
        operation_shape rfl hvals heval
  | Osingleofint =>
      exact eval_operation_unary_option (f := Val.singleofint)
        operation_shape rfl hvals heval
  | Olongoffloat =>
      exact eval_operation_unary_option (f := Val.longoffloat)
        operation_shape rfl hvals heval
  | Ofloatoflong =>
      exact eval_operation_unary_option (f := Val.floatoflong)
        operation_shape rfl hvals heval
  | Olongofsingle =>
      exact eval_operation_unary_option (f := Val.longofsingle)
        operation_shape rfl hvals heval
  | Osingleoflong =>
      exact eval_operation_unary_option (f := Val.singleoflong)
        operation_shape rfl hvals heval
  | Ocmp cond =>
      change some (Val.of_optbool (eval_condition cond vl₁ m₁)) = some v₁
        at heval
      change ∃ v₂,
        some (Val.of_optbool (eval_condition cond vl₂ m₂)) = some v₂ ∧
          Val.lessdef v₁ v₂
      exact cmp_value_lessdef hvals hmem heval
  | Osel cond ty =>
      cases hvals with
      | lessdef_list_nil =>
          have hnone : eval_operation ge sp (.Osel cond ty) [] m₁ = none := rfl
          rw [hnone] at heval
          contradiction
      | @lessdef_list_cons v₁ v₁' vl₁ vl₂ hval₁ htail =>
          cases htail with
          | lessdef_list_nil =>
              have hnone : eval_operation ge sp (.Osel cond ty) [v₁] m₁ = none := rfl
              rw [hnone] at heval
              contradiction
          | @lessdef_list_cons v₂ v₂' args₁ args₂ hval₂ hargs =>
              have heval₁ : eval_operation ge sp (.Osel cond ty)
                  (v₁ :: v₂ :: args₁) m₁ =
                  some (Val.select (eval_condition cond args₁ m₁) v₁ v₂ ty) := rfl
              have heval₂ : eval_operation ge sp (.Osel cond ty)
                  (v₁' :: v₂' :: args₂) m₂ =
                  some (Val.select (eval_condition cond args₂ m₂) v₁' v₂' ty) := rfl
              rw [heval₁] at heval
              rw [heval₂]
              cases heval
              exact ⟨_, rfl,
                select_condition_lessdef hval₁ hval₂ hargs hmem⟩

/-! ## Semantic preservation -/

/-- `Tailcallproof.match_prog`. -/
def match_prog (p tp : RTL.program) : Prop :=
  match_program (fun _ f tf => tf = Tailcall.transf_fundef f) Eq p tp

/-- `Tailcallproof.transf_program_match`. -/
theorem transf_program_match (p : RTL.program) :
    match_prog p (Tailcall.transf_program p) := by
  exact match_transform_program Tailcall.transf_fundef p

section Preservation

variable [ExternalCalls]
variable (prog tprog : RTL.program)
variable (TRANSL : match_prog prog tprog)
include TRANSL

private abbrev ge := Genv.globalenv prog
private abbrev tge := Genv.globalenv tprog

omit [ExternalCalls] in
/-- `Tailcallproof.symbols_preserved`. -/
theorem symbols_preserved (id : Ident) :
    Genv.find_symbol (tge tprog) id = Genv.find_symbol (ge prog) id :=
  Genv.find_symbol_transf Tailcall.transf_fundef TRANSL id

omit [ExternalCalls] in
/-- `Tailcallproof.functions_translated`. -/
theorem functions_translated {v : Val} {f : RTL.fundef}
    (h : Genv.find_funct (ge prog) v = some f) :
    Genv.find_funct (tge tprog) v = some (Tailcall.transf_fundef f) :=
  Genv.find_funct_transf Tailcall.transf_fundef TRANSL h

omit [ExternalCalls] in
/-- `Tailcallproof.funct_ptr_translated`. -/
theorem funct_ptr_translated {b : Block} {f : RTL.fundef}
    (h : Genv.find_funct_ptr (ge prog) b = some f) :
    Genv.find_funct_ptr (tge tprog) b = some (Tailcall.transf_fundef f) :=
  Genv.find_funct_ptr_transf Tailcall.transf_fundef TRANSL h

omit [ExternalCalls] in
/-- `Tailcallproof.senv_preserved`. -/
theorem senv_preserved :
    Senv.equiv (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog)) :=
  Genv.senv_transf Tailcall.transf_fundef TRANSL

omit TRANSL [ExternalCalls] in
/-- `Tailcallproof.sig_preserved`. -/
theorem sig_preserved (f : RTL.fundef) :
    funsig (Tailcall.transf_fundef f) = funsig f := by
  cases f with
  | External ef => rfl
  | Internal fn =>
      simp only [Tailcall.transf_fundef, LCC.transf_fundef, funsig]
      unfold Tailcall.transf_function
      split <;> rfl

omit TRANSL [ExternalCalls] in
/-- `Tailcallproof.stacksize_preserved`. -/
theorem stacksize_preserved (f : Function) :
    (transf_function f).fn_stacksize = f.fn_stacksize := by
  unfold Tailcall.transf_function
  split <;> rfl

omit TRANSL [ExternalCalls] in
private theorem transf_function_fields (f : Function) :
    (transf_function f).fn_entrypoint = f.fn_entrypoint ∧
    (transf_function f).fn_params = f.fn_params ∧
    (transf_function f).fn_sig = f.fn_sig := by
  unfold Tailcall.transf_function
  split <;> exact ⟨rfl, rfl, rfl⟩

omit [ExternalCalls] in
/-- `Tailcallproof.find_function_translated`. -/
theorem find_function_translated {ros : Sum reg Ident} {rs rs' : regset}
    {f : RTL.fundef} (hfind : find_function (ge prog) ros rs = some f)
    (hregs : regs_lessdef rs rs') :
    find_function (tge tprog) ros rs' = some (Tailcall.transf_fundef f) := by
  cases ros with
  | inl r =>
      simp only [find_function] at hfind ⊢
      obtain ⟨b, hv⟩ := Genv.find_funct_inv hfind
      have heq : rs # r = rs' # r :=
        lessdef_eq_of_ne_undef (by rw [hv]; simp) (hregs r)
      rw [← heq]
      exact functions_translated prog tprog TRANSL hfind
  | inr id =>
      simp only [find_function] at hfind ⊢
      rw [symbols_preserved prog tprog TRANSL id]
      cases hs : Genv.find_symbol (ge prog) id with
      | none => simp [hs] at hfind
      | some b =>
          simp only [hs] at hfind
          exact funct_ptr_translated prog tprog TRANSL hfind

/-- `Tailcallproof.match_stackframes`. -/
inductive match_stackframes : List Stackframe → List Stackframe → Prop where
  | match_stackframes_nil : match_stackframes [] []
  | match_stackframes_normal (stack stack' : List Stackframe) (res : reg)
      (stackBlock : Block) (pc : node) (rs rs' : regset) (f : Function)
      (hstacks : match_stackframes stack stack')
      (hregs : regs_lessdef rs rs') :
      match_stackframes
        (.Stackframe res f (.Vptr stackBlock POfs.zero) pc rs :: stack)
        (.Stackframe res (transf_function f)
          (.Vptr stackBlock POfs.zero) pc rs' :: stack')
  | match_stackframes_tail (stack stack' : List Stackframe) (res : reg)
      (stackBlock : Block) (pc : node) (rs : regset) (f : Function)
      (hstacks : match_stackframes stack stack')
      (hreturn : is_return_spec f pc res)
      (hstack : f.fn_stacksize = 0) :
      match_stackframes
        (.Stackframe res f (.Vptr stackBlock POfs.zero) pc rs :: stack)
        stack'

/-- `Tailcallproof.match_states`. -/
inductive match_states : RTL.State → RTL.State → Prop where
  | match_states_normal (stack : List Stackframe) (stackBlock : Block)
      (pc : node) (rs : regset) (m : Mem) (stack' : List Stackframe)
      (rs' : regset) (m' : Mem) (f : Function)
      (hstacks : match_stackframes stack stack')
      (hregs : regs_lessdef rs rs') (hmem : Mem.«extends» m m') :
      match_states
        (.State stack f (.Vptr stackBlock POfs.zero) pc rs m)
        (.State stack' (transf_function f) (.Vptr stackBlock POfs.zero)
          pc rs' m')
  | match_states_call (stack : List Stackframe) (f : RTL.fundef)
      (args : List Val) (m : Mem) (stack' : List Stackframe)
      (args' : List Val) (m' : Mem)
      (hstacks : match_stackframes stack stack')
      (hargs : Val.lessdef_list args args') (hmem : Mem.«extends» m m') :
      match_states (.Callstate stack f args m)
        (.Callstate stack' (Tailcall.transf_fundef f) args' m')
  | match_states_return (stack : List Stackframe) (v : Val) (m : Mem)
      (stack' : List Stackframe) (v' : Val) (m' : Mem)
      (hstacks : match_stackframes stack stack')
      (hval : Val.lessdef v v') (hmem : Mem.«extends» m m') :
      match_states (.Returnstate stack v m) (.Returnstate stack' v' m')
  | match_states_interm (stack : List Stackframe) (stackBlock : Block)
      (pc : node) (rs : regset) (m : Mem) (stack' : List Stackframe)
      (m' : Mem) (f : Function) (r : reg) (v' : Val)
      (hstacks : match_stackframes stack stack')
      (hmem : Mem.«extends» m m') (hreturn : is_return_spec f pc r)
      (hstack : f.fn_stacksize = 0) (hval : Val.lessdef (rs # r) v') :
      match_states
        (.State stack f (.Vptr stackBlock POfs.zero) pc rs m)
        (.Returnstate stack' v' m')

/-- `Tailcallproof.measure`. -/
def measure : RTL.State → Nat
  | .State stack f _ pc _ _ =>
      stack.length * (niter + 2) + return_measure f.fn_code pc + 1
  | .Callstate _ _ _ _ => 0
  | .Returnstate stack _ _ => stack.length * (niter + 2)

omit TRANSL [ExternalCalls] in
private theorem is_return_iop_inv {f : Function} {pc : node}
    {op : Operation} {args : List reg} {res : reg} {succ : node} {rret : reg}
    (hcode : PTree.get pc f.fn_code = some (.Iop op args res succ))
    (hreturn : is_return_spec f pc rret) :
    ∃ r, op = .Omove ∧ args = [r] ∧ rret = r ∧
      is_return_spec f succ res ∧
      return_measure f.fn_code succ < return_measure f.fn_code pc := by
  cases hreturn with
  | is_return_none _ _ hret => rw [hcode] at hret; cases hret
  | is_return_some _ _ hret => rw [hcode] at hret; cases hret
  | is_return_nop _ _ _ hret _ _ => rw [hcode] at hret; cases hret
  | is_return_move _ r r' next hret hnext hlt =>
      rw [hcode] at hret
      have hi := Option.some.inj hret
      cases hi
      exact ⟨rret, rfl, rfl, rfl, hnext, hlt⟩

private def simulation_diagram (s₁ : RTL.State) (t : Trace) (s₂ s₁' : RTL.State) :
    Prop :=
  (∃ s₂', RTL.Step (tge tprog) s₁' t s₂' ∧ match_states s₂ s₂') ∨
  (measure s₂ < measure s₁ ∧ t = E0 ∧ match_states s₂ s₁')

omit TRANSL in
private theorem simulate_Inop (stack : List Stackframe) (f : Function)
    (sp : Val) (pc : node) (rs : regset) (m : Mem) (pc' : node)
    (hcode : PTree.get pc f.fn_code = some (.Inop pc')) {s₁' : RTL.State}
    (hmatch : match_states
      (.State stack f sp pc rs m) s₁') :
    simulation_diagram tprog
      (.State stack f sp pc rs m) E0
      (.State stack f sp pc' rs m) s₁' := by
  cases hmatch with
  | match_states_normal _ stackBlock _ _ _ stack' rs' m' _ hstacks hregs hmem =>
      obtain ⟨instr', hcode', hspec⟩ := transf_instr_lookup hcode
      cases hspec with
      | transf_instr_default =>
          exact Or.inl ⟨.State stack' (transf_function f)
            (.Vptr stackBlock POfs.zero) pc' rs' m',
            .exec_Inop _ _ _ _ _ _ _ hcode',
            .match_states_normal stack stackBlock pc' rs m stack' rs' m' f
              hstacks hregs hmem⟩
  | match_states_interm _ stackBlock _ _ _ stack' m' _ r v'
      hstacks hmem hreturn hstack hval =>
      cases hreturn with
      | is_return_none _ _ hret => rw [hcode] at hret; cases hret
      | is_return_some _ _ hret => rw [hcode] at hret; cases hret
      | is_return_nop _ _ succ hret hnext hlt =>
          rw [hcode] at hret
          cases hret
          exact Or.inr ⟨by simp [measure]; omega, rfl,
            .match_states_interm stack stackBlock pc' rs m stack' m' f r v'
              hstacks hmem hnext hstack hval⟩
      | is_return_move _ _ _ _ hret _ _ => rw [hcode] at hret; cases hret

omit TRANSL [ExternalCalls] in
private theorem simulate_Iop_interm (stack : List Stackframe) (f : Function)
    (stackBlock : Block) (pc : node) (rs : regset) (m : Mem)
    (op : Operation) (args : List reg) (res : reg) (pc' : node) (v : Val)
    (hcode : PTree.get pc f.fn_code = some (.Iop op args res pc'))
    (heval : eval_operation (ge prog) (.Vptr stackBlock POfs.zero) op
      (rs ## args) m = some v) (stack' : List Stackframe) (m' : Mem)
    (rret : reg) (v' : Val) (hstacks : match_stackframes stack stack')
    (hmem : Mem.«extends» m m') (hreturn : is_return_spec f pc rret)
    (hstack : f.fn_stacksize = 0) (hval : Val.lessdef (rs # rret) v') :
    measure (.State stack f (.Vptr stackBlock POfs.zero) pc' (rs # res <- v) m) <
        measure (.State stack f (.Vptr stackBlock POfs.zero) pc rs m) ∧
      E0 = E0 ∧
      match_states
        (.State stack f (.Vptr stackBlock POfs.zero) pc' (rs # res <- v) m)
        (.Returnstate stack' v' m') := by
  obtain ⟨r, hop, hargs, hrret, hnext, hlt⟩ := is_return_iop_inv hcode hreturn
  subst op
  subst args
  subst rret
  have hmove : eval_operation (ge prog) (.Vptr stackBlock POfs.zero) .Omove
      [rs # r] m = some (rs # r) := rfl
  simp only [List.map] at heval
  rw [hmove] at heval
  cases heval
  exact ⟨by simp [measure]; omega, rfl,
    .match_states_interm stack stackBlock pc' (rs # res <- rs # r) m
      stack' m' f res v' hstacks hmem hnext hstack (by
        rw [Regmap.gss]
        exact hval)⟩

private theorem simulate_Iop (stack : List Stackframe) (f : Function)
    (sp : Val) (pc : node) (rs : regset) (m : Mem)
    (op : Operation) (args : List reg) (res : reg) (pc' : node) (v : Val)
    (hcode : PTree.get pc f.fn_code = some (.Iop op args res pc'))
    (heval : eval_operation (ge prog) sp op
      (rs ## args) m = some v) {s₁' : RTL.State}
    (hmatch : match_states
      (.State stack f sp pc rs m) s₁') :
    simulation_diagram tprog
      (.State stack f sp pc rs m) E0
      (.State stack f sp pc' (rs # res <- v) m) s₁' := by
  cases hmatch with
  | match_states_normal _ stackBlock _ _ _ stack' rs' m' _ hstacks hregs hmem =>
      obtain ⟨instr', hcode', hspec⟩ := transf_instr_lookup hcode
      cases hspec with
      | transf_instr_default =>
          have hargs := regs_lessdef_regs rs rs' hregs args
          obtain ⟨v', heval', hval⟩ := eval_operation_lessdef hargs hmem heval
          have heval'' : eval_operation (tge tprog) (.Vptr stackBlock POfs.zero)
              op (rs' ## args) m' = some v' := by
            rw [eval_operation_preserved (ge prog) (tge tprog)
              (symbols_preserved prog tprog TRANSL)]
            exact heval'
          exact Or.inl ⟨.State stack' (transf_function f)
            (.Vptr stackBlock POfs.zero) pc' (rs' # res <- v') m',
            .exec_Iop _ _ _ _ _ _ _ _ _ _ _ hcode' heval'',
            .match_states_normal stack stackBlock pc' (rs # res <- v) m
              stack' (rs' # res <- v') m' f hstacks
              (set_reg_lessdef res v v' rs rs' hval hregs) hmem⟩
  | match_states_interm _ stackBlock _ _ _ stack' m' _ rret v'
      hstacks hmem hreturn hstack hval =>
      exact Or.inr (simulate_Iop_interm (prog := prog) stack f stackBlock pc rs m
        op args res pc' v hcode heval stack' m' rret v' hstacks hmem hreturn
        hstack hval)

private theorem simulate_Iload (stack : List Stackframe) (f : Function)
    (sp : Val) (pc : node) (rs : regset) (m : Mem)
    (chunk : MemoryChunk) (addr : Addressing) (args : List reg) (dst : reg)
    (pc' : node) (a v : Val)
    (hcode : PTree.get pc f.fn_code = some (.Iload chunk addr args dst pc'))
    (haddr : eval_addressing (ge prog) sp addr
      (rs ## args) = some a) (hload : Mem.loadv chunk m a = some v)
    {s₁' : RTL.State} (hmatch : match_states
      (.State stack f sp pc rs m) s₁') :
    simulation_diagram tprog
      (.State stack f sp pc rs m) E0
      (.State stack f sp pc' (rs # dst <- v) m) s₁' := by
  cases hmatch with
  | match_states_normal _ stackBlock _ _ _ stack' rs' m' _ hstacks hregs hmem =>
      obtain ⟨instr', hcode', hspec⟩ := transf_instr_lookup hcode
      cases hspec with
      | transf_instr_default =>
          have hargs := regs_lessdef_regs rs rs' hregs args
          obtain ⟨a', haddr', hadd⟩ := eval_addressing_lessdef hargs haddr
          obtain ⟨v', hload', hval⟩ := Mem.loadv_extends hmem hload hadd
          have haddr'' : eval_addressing (tge tprog) (.Vptr stackBlock POfs.zero)
              addr (rs' ## args) = some a' := by
            rw [eval_addressing_preserved (ge prog) (tge tprog)
              (symbols_preserved prog tprog TRANSL)]
            exact haddr'
          exact Or.inl ⟨.State stack' (transf_function f)
            (.Vptr stackBlock POfs.zero) pc' (rs' # dst <- v') m',
            .exec_Iload _ _ _ _ _ _ _ _ _ _ _ _ _ hcode' haddr'' hload',
            .match_states_normal stack stackBlock pc' (rs # dst <- v) m
              stack' (rs' # dst <- v') m' f hstacks
              (set_reg_lessdef dst v v' rs rs' hval hregs) hmem⟩
  | match_states_interm _ _ _ _ _ _ _ _ _ _ _ _ hreturn _ _ =>
      cases hreturn with
      | is_return_none _ _ hret => rw [hcode] at hret; cases hret
      | is_return_some _ _ hret => rw [hcode] at hret; cases hret
      | is_return_nop _ _ _ hret _ _ => rw [hcode] at hret; cases hret
      | is_return_move _ _ _ _ hret _ _ => rw [hcode] at hret; cases hret

private theorem simulate_Istore (stack : List Stackframe) (f : Function)
    (sp : Val) (pc : node) (rs : regset) (m : Mem)
    (chunk : MemoryChunk) (addr : Addressing) (args : List reg) (src : reg)
    (pc' : node) (a : Val) (m₁' : Mem)
    (hcode : PTree.get pc f.fn_code = some (.Istore chunk addr args src pc'))
    (haddr : eval_addressing (ge prog) sp addr
      (rs ## args) = some a)
    (hstore : Mem.storev chunk m a (rs # src) = some m₁')
    {s₁' : RTL.State} (hmatch : match_states
      (.State stack f sp pc rs m) s₁') :
    simulation_diagram tprog
      (.State stack f sp pc rs m) E0
      (.State stack f sp pc' rs m₁') s₁' := by
  cases hmatch with
  | match_states_normal _ stackBlock _ _ _ stack' rs' m' _ hstacks hregs hmem =>
      obtain ⟨instr', hcode', hspec⟩ := transf_instr_lookup hcode
      cases hspec with
      | transf_instr_default =>
          have hargs := regs_lessdef_regs rs rs' hregs args
          obtain ⟨a', haddr', hadd⟩ := eval_addressing_lessdef hargs haddr
          obtain ⟨m₂', hstore', hmem'⟩ :=
            Mem.storev_extends hmem hstore hadd (hregs src)
          have haddr'' : eval_addressing (tge tprog) (.Vptr stackBlock POfs.zero)
              addr (rs' ## args) = some a' := by
            rw [eval_addressing_preserved (ge prog) (tge tprog)
              (symbols_preserved prog tprog TRANSL)]
            exact haddr'
          exact Or.inl ⟨.State stack' (transf_function f)
            (.Vptr stackBlock POfs.zero) pc' rs' m₂',
            .exec_Istore _ _ _ _ _ _ _ _ _ _ _ _ _ hcode' haddr'' hstore',
            .match_states_normal stack stackBlock pc' rs m₁' stack' rs' m₂' f
              hstacks hregs hmem'⟩
  | match_states_interm _ _ _ _ _ _ _ _ _ _ _ _ hreturn _ _ =>
      cases hreturn with
      | is_return_none _ _ hret => rw [hcode] at hret; cases hret
      | is_return_some _ _ hret => rw [hcode] at hret; cases hret
      | is_return_nop _ _ _ hret _ _ => rw [hcode] at hret; cases hret
      | is_return_move _ _ _ _ hret _ _ => rw [hcode] at hret; cases hret

private theorem simulate_Icall (stack : List Stackframe) (f : Function)
    (sp : Val) (pc : node) (rs : regset) (m : Mem) (sig : Signature)
    (ros : Sum reg Ident) (args : List reg) (res : reg) (pc' : node)
    (fd : RTL.fundef)
    (hcode : PTree.get pc f.fn_code = some (.Icall sig ros args res pc'))
    (hfind : find_function (ge prog) ros rs = some fd)
    (hsig : funsig fd = sig) {s₁' : RTL.State}
    (hmatch : match_states (.State stack f sp pc rs m) s₁') :
    simulation_diagram tprog (.State stack f sp pc rs m) E0
      (.Callstate (.Stackframe res f sp pc' rs :: stack) fd (rs ## args) m)
      s₁' := by
  cases hmatch with
  | match_states_normal _ stackBlock _ _ _ stack' rs' m' _
      hstacks hregs hmem =>
      have hfind' := find_function_translated prog tprog TRANSL hfind hregs
      obtain ⟨instr', hcode', hspec⟩ := transf_instr_lookup hcode
      cases hspec with
      | transf_instr_tailcall _ _ _ _ _ hstack hreturn =>
          have hrange : Mem.range_perm m' stackBlock 0
              (transf_function f).fn_stacksize .Cur .Freeable := by
            rw [stacksize_preserved, hstack]
            intro ofs hofs
            omega
          obtain ⟨m'', hfree'⟩ := Mem.range_perm_free m' stackBlock 0
            (transf_function f).fn_stacksize hrange
          have hmem' : Mem.«extends» m m'' := by
            apply Mem.free_right_extends hmem hfree'
            intro ofs k p hp hlo hhi
            rw [stacksize_preserved, hstack] at hhi
            omega
          exact Or.inl ⟨.Callstate stack' (Tailcall.transf_fundef fd)
            (rs' ## args) m'',
            .exec_Itailcall _ _ _ _ _ _ _ _ _ _ _ hcode' hfind'
              ((sig_preserved fd).trans hsig) hfree',
            .match_states_call
              (.Stackframe res f (.Vptr stackBlock POfs.zero) pc' rs :: stack)
              fd (rs ## args) m stack' (rs' ## args) m''
              (.match_stackframes_tail stack stack' res stackBlock pc' rs f
                hstacks hreturn hstack)
              (regs_lessdef_regs rs rs' hregs args) hmem'⟩
      | transf_instr_default =>
          exact Or.inl ⟨.Callstate
            (.Stackframe res (transf_function f) (.Vptr stackBlock POfs.zero)
              pc' rs' :: stack')
            (Tailcall.transf_fundef fd) (rs' ## args) m',
            .exec_Icall _ _ _ _ _ _ _ _ _ _ _ _ hcode' hfind'
              ((sig_preserved fd).trans hsig),
            .match_states_call
              (.Stackframe res f (.Vptr stackBlock POfs.zero) pc' rs :: stack)
              fd (rs ## args) m
              (.Stackframe res (transf_function f)
                (.Vptr stackBlock POfs.zero) pc' rs' :: stack')
              (rs' ## args) m'
              (.match_stackframes_normal stack stack' res stackBlock pc' rs rs'
                f hstacks hregs)
              (regs_lessdef_regs rs rs' hregs args) hmem⟩
  | match_states_interm _ _ _ _ _ _ _ _ _ _ _ _ hreturn _ _ =>
      cases hreturn with
      | is_return_none _ _ hret => rw [hcode] at hret; cases hret
      | is_return_some _ _ hret => rw [hcode] at hret; cases hret
      | is_return_nop _ _ _ hret _ _ => rw [hcode] at hret; cases hret
      | is_return_move _ _ _ _ hret _ _ => rw [hcode] at hret; cases hret

private theorem simulate_Itailcall (stack : List Stackframe) (f : Function)
    (stackBlock : Block) (pc : node) (rs : regset) (m : Mem)
    (sig : Signature) (ros : Sum reg Ident) (args : List reg) (fd : RTL.fundef)
    (m₁' : Mem)
    (hcode : PTree.get pc f.fn_code = some (.Itailcall sig ros args))
    (hfind : find_function (ge prog) ros rs = some fd)
    (hsig : funsig fd = sig)
    (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m₁')
    {s₁' : RTL.State} (hmatch : match_states
      (.State stack f (.Vptr stackBlock POfs.zero) pc rs m) s₁') :
    simulation_diagram tprog
      (.State stack f (.Vptr stackBlock POfs.zero) pc rs m) E0
      (.Callstate stack fd (rs ## args) m₁') s₁' := by
  cases hmatch with
  | match_states_normal _ _ _ _ _ stack' rs' m' _ hstacks hregs hmem =>
      have hfind' := find_function_translated prog tprog TRANSL hfind hregs
      obtain ⟨m₂', hfree', hmem'⟩ := Mem.free_parallel_extends hmem hfree
      obtain ⟨instr', hcode', hspec⟩ := transf_instr_lookup hcode
      cases hspec with
      | transf_instr_default =>
          have hfree'' : Mem.free m' stackBlock 0
              (transf_function f).fn_stacksize = some m₂' := by
            simpa only [stacksize_preserved] using hfree'
          exact Or.inl ⟨.Callstate stack' (Tailcall.transf_fundef fd)
            (rs' ## args) m₂',
            .exec_Itailcall _ _ _ _ _ _ _ _ _ _ _ hcode' hfind'
              ((sig_preserved fd).trans hsig) hfree'',
            .match_states_call stack fd (rs ## args) m₁' stack'
              (rs' ## args) m₂' hstacks (regs_lessdef_regs rs rs' hregs args)
              hmem'⟩
  | match_states_interm _ _ _ _ _ _ _ _ _ _ _ _ hreturn _ _ =>
      cases hreturn with
      | is_return_none _ _ hret => rw [hcode] at hret; cases hret
      | is_return_some _ _ hret => rw [hcode] at hret; cases hret
      | is_return_nop _ _ _ hret _ _ => rw [hcode] at hret; cases hret
      | is_return_move _ _ _ _ hret _ _ => rw [hcode] at hret; cases hret

private theorem simulate_Ibuiltin (stack : List Stackframe) (f : Function)
    (sp : Val) (pc : node) (rs : regset) (m : Mem)
    (ef : ExternalFunction) (args : List (BuiltinArg reg))
    (res : BuiltinRes reg) (pc' : node) (vargs : List Val) (t : Trace)
    (vres : Val) (m₁' : Mem)
    (hcode : PTree.get pc f.fn_code = some (.Ibuiltin ef args res pc'))
    (hargs : EvalBuiltinArgs (Genv.to_senv (ge prog)) (fun r => rs # r)
      sp m args vargs)
    (hext : external_call ef (Genv.to_senv (ge prog)) vargs m t vres m₁')
    {s₁' : RTL.State} (hmatch : match_states (.State stack f sp pc rs m) s₁') :
    simulation_diagram tprog (.State stack f sp pc rs m) t
      (.State stack f sp pc' (regmap_setres res vres rs) m₁') s₁' := by
  cases hmatch with
  | match_states_normal _ stackBlock _ _ _ stack' rs' m' _
      hstacks hregs hmem =>
      obtain ⟨vargs', hargs', hargsld⟩ :=
        eval_builtin_args_lessdef (fun r => hregs r) hmem hargs
      obtain ⟨vres', m₂', hext', hval, hmem', _⟩ :=
        external_call_mem_extends ef (Genv.to_senv (ge prog)) vargs m t vres
          m₁' m' vargs' hext hmem hargsld
      have hargs'' : EvalBuiltinArgs (Genv.to_senv (tge tprog))
          (fun r => rs' # r) (.Vptr stackBlock POfs.zero) m' args vargs' :=
        eval_builtin_args_preserved (symbols_preserved prog tprog TRANSL) hargs'
      have hext'' : external_call ef (Genv.to_senv (tge tprog))
          vargs' m' t vres' m₂' :=
        external_call_symbols_preserved ef _ _ _ _ _ _ _
          (senv_preserved prog tprog TRANSL) hext'
      obtain ⟨instr', hcode', hspec⟩ := transf_instr_lookup hcode
      cases hspec with
      | transf_instr_default =>
          exact Or.inl ⟨.State stack' (transf_function f)
            (.Vptr stackBlock POfs.zero) pc'
            (regmap_setres res vres' rs') m₂',
            .exec_Ibuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _
              hcode' hargs'' hext'',
            .match_states_normal stack stackBlock pc'
              (regmap_setres res vres rs) m₁' stack'
              (regmap_setres res vres' rs') m₂' f hstacks
              (set_res_lessdef res vres vres' rs rs' hval hregs) hmem'⟩
  | match_states_interm _ _ _ _ _ _ _ _ _ _ _ _ hreturn _ _ =>
      cases hreturn with
      | is_return_none _ _ hret => rw [hcode] at hret; cases hret
      | is_return_some _ _ hret => rw [hcode] at hret; cases hret
      | is_return_nop _ _ _ hret _ _ => rw [hcode] at hret; cases hret
      | is_return_move _ _ _ _ hret _ _ => rw [hcode] at hret; cases hret

omit TRANSL in
private theorem simulate_Icond (stack : List Stackframe) (f : Function)
    (sp : Val) (pc : node) (rs : regset) (m : Mem) (cond : Condition)
    (args : List reg) (ifso ifnot : node) (b : Bool) (pc' : node)
    (hcode : PTree.get pc f.fn_code = some (.Icond cond args ifso ifnot))
    (heval : eval_condition cond (rs ## args) m = some b)
    (hpc : pc' = if b then ifso else ifnot) {s₁' : RTL.State}
    (hmatch : match_states (.State stack f sp pc rs m) s₁') :
    simulation_diagram tprog (.State stack f sp pc rs m) E0
      (.State stack f sp pc' rs m) s₁' := by
  cases hmatch with
  | match_states_normal _ stackBlock _ _ _ stack' rs' m' _
      hstacks hregs hmem =>
      obtain ⟨instr', hcode', hspec⟩ := transf_instr_lookup hcode
      cases hspec with
      | transf_instr_default =>
          have heval' : eval_condition cond (rs' ## args) m' = some b :=
            eval_condition_lessdef (regs_lessdef_regs rs rs' hregs args)
              hmem heval
          exact Or.inl ⟨.State stack' (transf_function f)
            (.Vptr stackBlock POfs.zero) pc' rs' m',
            .exec_Icond _ _ _ _ _ _ _ _ _ _ _ _ hcode' heval' hpc,
            .match_states_normal stack stackBlock pc' rs m stack' rs' m' f
              hstacks hregs hmem⟩
  | match_states_interm _ _ _ _ _ _ _ _ _ _ _ _ hreturn _ _ =>
      cases hreturn with
      | is_return_none _ _ hret => rw [hcode] at hret; cases hret
      | is_return_some _ _ hret => rw [hcode] at hret; cases hret
      | is_return_nop _ _ _ hret _ _ => rw [hcode] at hret; cases hret
      | is_return_move _ _ _ _ hret _ _ => rw [hcode] at hret; cases hret

omit TRANSL in
private theorem simulate_Ijumptable (stack : List Stackframe) (f : Function)
    (sp : Val) (pc : node) (rs : regset) (m : Mem) (arg : reg)
    (table : List node) (n : Int32) (pc' : node)
    (hcode : PTree.get pc f.fn_code = some (.Ijumptable arg table))
    (harg : rs # arg = .Vint n)
    (hnth : list_nth_z table (I32.unsigned n) = some pc')
    {s₁' : RTL.State} (hmatch : match_states (.State stack f sp pc rs m) s₁') :
    simulation_diagram tprog (.State stack f sp pc rs m) E0
      (.State stack f sp pc' rs m) s₁' := by
  cases hmatch with
  | match_states_normal _ stackBlock _ _ _ stack' rs' m' _
      hstacks hregs hmem =>
      obtain ⟨instr', hcode', hspec⟩ := transf_instr_lookup hcode
      cases hspec with
      | transf_instr_default =>
          have heq : rs # arg = rs' # arg :=
            lessdef_eq_of_ne_undef (by rw [harg]; simp) (hregs arg)
          have harg' : rs' # arg = .Vint n := by rw [← heq, harg]
          exact Or.inl ⟨.State stack' (transf_function f)
            (.Vptr stackBlock POfs.zero) pc' rs' m',
            .exec_Ijumptable _ _ _ _ _ _ _ _ _ _ hcode' harg' hnth,
            .match_states_normal stack stackBlock pc' rs m stack' rs' m' f
              hstacks hregs hmem⟩
  | match_states_interm _ _ _ _ _ _ _ _ _ _ _ _ hreturn _ _ =>
      cases hreturn with
      | is_return_none _ _ hret => rw [hcode] at hret; cases hret
      | is_return_some _ _ hret => rw [hcode] at hret; cases hret
      | is_return_nop _ _ _ hret _ _ => rw [hcode] at hret; cases hret
      | is_return_move _ _ _ _ hret _ _ => rw [hcode] at hret; cases hret

omit TRANSL in
private theorem simulate_Ireturn (stack : List Stackframe) (f : Function)
    (stackBlock : Block) (pc : node) (rs : regset) (m : Mem)
    (result : Option reg) (m₁' : Mem)
    (hcode : PTree.get pc f.fn_code = some (.Ireturn result))
    (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m₁')
    {s₁' : RTL.State} (hmatch : match_states
      (.State stack f (.Vptr stackBlock POfs.zero) pc rs m) s₁') :
    simulation_diagram tprog
      (.State stack f (.Vptr stackBlock POfs.zero) pc rs m) E0
      (.Returnstate stack (regmap_optget result .Vundef rs) m₁') s₁' := by
  cases hmatch with
  | match_states_normal _ _ _ _ _ stack' rs' m' _ hstacks hregs hmem =>
      obtain ⟨m₂', hfree', hmem'⟩ := Mem.free_parallel_extends hmem hfree
      obtain ⟨instr', hcode', hspec⟩ := transf_instr_lookup hcode
      cases hspec with
      | transf_instr_default =>
          have hfree'' : Mem.free m' stackBlock 0
              (transf_function f).fn_stacksize = some m₂' := by
            simpa only [stacksize_preserved] using hfree'
          have hresult : Val.lessdef (regmap_optget result .Vundef rs)
              (regmap_optget result .Vundef rs') := by
            cases result with
            | none => exact .lessdef_undef _
            | some r => exact hregs r
          exact Or.inl ⟨.Returnstate stack'
            (regmap_optget result .Vundef rs') m₂',
            .exec_Ireturn _ _ _ _ _ _ _ _ hcode' hfree'',
            .match_states_return stack (regmap_optget result .Vundef rs) m₁'
              stack' (regmap_optget result .Vundef rs') m₂'
              hstacks hresult hmem'⟩
  | match_states_interm _ _ _ _ _ stack' m' _ r v'
      hstacks hmem hreturn hstack hval =>
      cases hreturn with
      | is_return_none _ _ hret =>
          rw [hcode] at hret
          cases hret
          exact Or.inr ⟨by simp [measure]; omega, rfl,
            .match_states_return stack .Vundef m₁' stack' v' m' hstacks
              (.lessdef_undef _) (Mem.free_left_extends hmem hfree)⟩
      | is_return_some _ _ hret =>
          rw [hcode] at hret
          cases hret
          exact Or.inr ⟨by simp [measure]; omega, rfl,
            .match_states_return stack (rs # r) m₁' stack' v' m' hstacks
              hval (Mem.free_left_extends hmem hfree)⟩
      | is_return_nop _ _ _ hret _ _ => rw [hcode] at hret; cases hret
      | is_return_move _ _ _ _ hret _ _ => rw [hcode] at hret; cases hret

omit TRANSL in
private theorem simulate_function_internal (stack : List Stackframe)
    (f : Function) (args : List Val) (m m₁' : Mem) (stackBlock : Block)
    (hargs : Val.has_argtype_list args f.fn_sig.sig_args)
    (halloc : Mem.alloc m 0 f.fn_stacksize = (m₁', stackBlock))
    {s₁' : RTL.State} (hmatch : match_states (.Callstate stack (.Internal f) args m) s₁') :
    simulation_diagram tprog (.Callstate stack (.Internal f) args m) E0
      (.State stack f (.Vptr stackBlock POfs.zero) f.fn_entrypoint
        (init_regs args f.fn_params) m₁') s₁' := by
  cases hmatch with
  | match_states_call _ _ _ _ stack' args' m' hstacks hargsld hmem =>
      obtain ⟨m₂', halloc', hmem'⟩ := Mem.alloc_extends hmem halloc
        (lo₂ := 0) (hi₂ := f.fn_stacksize) (by omega) (by omega)
      obtain ⟨hentry, hparams, hsig⟩ := transf_function_fields f
      have hargs' : Val.has_argtype_list args'
          (transf_function f).fn_sig.sig_args := by
        rw [hsig]
        exact Val.has_argtype_list_lessdef args f.fn_sig.sig_args args'
          hargs hargsld
      have halloc'' : Mem.alloc m' 0 (transf_function f).fn_stacksize =
          (m₂', stackBlock) := by
        simpa only [stacksize_preserved] using halloc'
      have hstep' : RTL.Step (tge tprog)
          (.Callstate stack' (.Internal (transf_function f)) args' m') E0
          (.State stack' (transf_function f) (.Vptr stackBlock POfs.zero)
            f.fn_entrypoint (init_regs args' f.fn_params) m₂') := by
        simpa only [hentry, hparams] using
          (RTL.Step.exec_function_internal (ge := tge tprog) stack'
            (transf_function f) args' m' m₂' stackBlock hargs' halloc'')
      exact Or.inl ⟨.State stack' (transf_function f)
        (.Vptr stackBlock POfs.zero) f.fn_entrypoint
        (init_regs args' f.fn_params) m₂', hstep',
        .match_states_normal stack stackBlock f.fn_entrypoint
          (init_regs args f.fn_params) m₁' stack'
          (init_regs args' f.fn_params) m₂' f hstacks
          (regs_lessdef_init_regs f.fn_params hargsld) hmem'⟩

private theorem simulate_function_external (stack : List Stackframe)
    (ef : ExternalFunction) (args : List Val) (res : Val) (t : Trace)
    (m m₁' : Mem)
    (hext : external_call ef (Genv.to_senv (ge prog)) args m t res m₁')
    {s₁' : RTL.State}
    (hmatch : match_states (.Callstate stack (.External ef) args m) s₁') :
    simulation_diagram tprog (.Callstate stack (.External ef) args m) t
      (.Returnstate stack res m₁') s₁' := by
  cases hmatch with
  | match_states_call _ _ _ _ stack' args' m' hstacks hargsld hmem =>
      obtain ⟨res', m₂', hext', hval, hmem', _⟩ :=
        external_call_mem_extends ef (Genv.to_senv (ge prog)) args m t res
          m₁' m' args' hext hmem hargsld
      have hext'' : external_call ef (Genv.to_senv (tge tprog))
          args' m' t res' m₂' :=
        external_call_symbols_preserved ef _ _ _ _ _ _ _
          (senv_preserved prog tprog TRANSL) hext'
      exact Or.inl ⟨.Returnstate stack' res' m₂',
        .exec_function_external _ _ _ _ _ _ _ hext'',
        .match_states_return stack res m₁' stack' res' m₂'
          hstacks hval hmem'⟩

omit TRANSL in
private theorem simulate_return (res : reg) (f : Function) (sp : Val)
    (pc : node) (rs : regset) (stack : List Stackframe) (vres : Val) (m : Mem)
    {s₁' : RTL.State}
    (hmatch : match_states
      (.Returnstate (.Stackframe res f sp pc rs :: stack) vres m) s₁') :
    simulation_diagram tprog
      (.Returnstate (.Stackframe res f sp pc rs :: stack) vres m) E0
      (.State stack f sp pc (rs # res <- vres) m) s₁' := by
  cases hmatch with
  | match_states_return _ _ _ stack' vres' m' hstacks hval hmem =>
      cases hstacks with
      | match_stackframes_normal _ targetStack _ stackBlock _ rs rs' _
          hstacks hregs =>
          exact Or.inl ⟨.State targetStack (transf_function f)
            (.Vptr stackBlock POfs.zero) pc (rs' # res <- vres') m',
            .exec_return _ _ _ _ _ _ _ _,
            .match_states_normal stack stackBlock pc (rs # res <- vres) m
              targetStack (rs' # res <- vres') m' f hstacks
              (set_reg_lessdef res vres vres' rs rs' hval hregs) hmem⟩
      | match_stackframes_tail _ targetStack _ stackBlock _ rs _
          hstacks hreturn hstack =>
          have hbound := return_measure_bounds f.fn_code pc
          exact Or.inr ⟨by
            simp only [measure, List.length_cons]
            rw [Nat.succ_mul]
            omega, rfl,
            .match_states_interm stack stackBlock pc (rs # res <- vres) m
              stack' m' f res vres' hstacks hmem hreturn hstack (by
                rw [Regmap.gss]
                exact hval)⟩

/-- `Tailcallproof.transf_step_correct`. -/
theorem transf_step_correct {s₁ s₂ : RTL.State} {t : Trace}
    (hstep : RTL.Step (ge prog) s₁ t s₂) :
    ∀ {s₁' : RTL.State}, match_states s₁ s₁' →
      simulation_diagram tprog s₁ t s₂ s₁' := by
  cases hstep with
  | exec_Inop stack f sp pc rs m pc' hcode =>
      exact fun hmatch => simulate_Inop tprog stack f sp pc rs m pc' hcode hmatch
  | exec_Iop stack f sp pc rs m op args res pc' v hcode heval =>
      exact fun hmatch => simulate_Iop prog tprog TRANSL stack f sp pc rs m op args
        res pc' v hcode heval hmatch
  | exec_Iload stack f sp pc rs m chunk addr args dst pc' a v hcode haddr hload =>
      exact fun hmatch => simulate_Iload prog tprog TRANSL stack f sp pc rs m chunk
        addr args dst pc' a v hcode haddr hload hmatch
  | exec_Istore stack f sp pc rs m chunk addr args src pc' a m' hcode haddr hstore =>
      exact fun hmatch => simulate_Istore prog tprog TRANSL stack f sp pc rs m chunk
        addr args src pc' a m' hcode haddr hstore hmatch
  | exec_Icall stack f sp pc rs m sig ros args res pc' fd hcode hfind hsig =>
      exact fun hmatch => simulate_Icall prog tprog TRANSL stack f sp pc rs m sig
        ros args res pc' fd hcode hfind hsig hmatch
  | exec_Itailcall stack f stackBlock pc rs m sig ros args fd m' hcode hfind
      hsig hfree =>
      exact fun hmatch => simulate_Itailcall prog tprog TRANSL stack f stackBlock
        pc rs m sig ros args fd m' hcode hfind hsig hfree hmatch
  | exec_Ibuiltin stack f sp pc rs m ef args res pc' vargs t vres m' hcode
      hargs hext =>
      exact fun hmatch => simulate_Ibuiltin prog tprog TRANSL stack f sp pc rs m
        ef args res pc' vargs t vres m' hcode hargs hext hmatch
  | exec_Icond stack f sp pc rs m cond args ifso ifnot b pc' hcode heval hpc =>
      exact fun hmatch => simulate_Icond tprog stack f sp pc rs m
        cond args ifso ifnot b pc' hcode heval hpc hmatch
  | exec_Ijumptable stack f sp pc rs m arg table n pc' hcode harg hnth =>
      exact fun hmatch => simulate_Ijumptable tprog stack f sp pc rs m
        arg table n pc' hcode harg hnth hmatch
  | exec_Ireturn stack f stackBlock pc rs m result m' hcode hfree =>
      exact fun hmatch => simulate_Ireturn tprog stack f stackBlock pc
        rs m result m' hcode hfree hmatch
  | exec_function_internal stack f args m m' stackBlock hargs halloc =>
      exact fun hmatch => simulate_function_internal tprog stack f
        args m m' stackBlock hargs halloc hmatch
  | exec_function_external stack ef args res t m m' hext =>
      exact fun hmatch => simulate_function_external prog tprog TRANSL stack ef
        args res t m m' hext hmatch
  | exec_return res f sp pc rs stack vres m =>
      exact fun hmatch => simulate_return tprog res f sp pc rs stack
        vres m hmatch

omit [ExternalCalls] in
/-- `Tailcallproof.transf_initial_states`. -/
theorem transf_initial_states {s₁ : RTL.State}
    (hinit : RTL.InitialState prog s₁) :
    ∃ s₂, RTL.InitialState tprog s₂ ∧ match_states s₁ s₂ := by
  cases hinit with
  | initial_state_intro b f m₀ hmem hsymbol hfun hsig =>
      refine ⟨.Callstate [] (Tailcall.transf_fundef f) [] m₀, ?_, ?_⟩
      · apply RTL.InitialState.initial_state_intro b
          (Tailcall.transf_fundef f) m₀
        · exact Genv.init_mem_transf Tailcall.transf_fundef TRANSL hmem
        · rw [match_program_main TRANSL,
            symbols_preserved prog tprog TRANSL]
          exact hsymbol
        · exact funct_ptr_translated prog tprog TRANSL hfun
        · exact (sig_preserved f).trans hsig
      · exact .match_states_call [] f [] m₀ [] [] m₀
          .match_stackframes_nil .lessdef_list_nil (Mem.extends_refl m₀)

omit TRANSL [ExternalCalls] in
/-- `Tailcallproof.transf_final_states`. -/
theorem transf_final_states {s₁ s₂ : RTL.State} {r : Int32}
    (hmatch : match_states s₁ s₂) (hfinal : RTL.FinalState s₁ r) :
    RTL.FinalState s₂ r := by
  cases hfinal with
  | final_state_intro result m =>
      cases hmatch with
      | match_states_return _ _ _ stack' v' m' hstacks hval hmem =>
          cases hstacks
          have heq : .Vint r = v' :=
            lessdef_eq_of_ne_undef (by simp) hval
          subst v'
          exact .final_state_intro r m'

/-- `Tailcallproof.transf_program_correct`. -/
theorem transf_program_correct :
    Smallstep.ForwardSimulation (RTL.semantics prog) (RTL.semantics tprog) := by
  apply Smallstep.forward_simulation_opt
    (senv_preserved prog tprog TRANSL).2.1 match_states
    (fun _ hinit => transf_initial_states prog tprog TRANSL hinit)
    (fun _ _ _ hmatch hfinal => transf_final_states hmatch hfinal)
    measure
  intro s₁ t s₁' hstep s₂ hmatch
  exact transf_step_correct prog tprog TRANSL hstep hmatch

end Preservation

end Tailcallproof
end LCC
