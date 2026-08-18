/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Tunnelingproof.v`.
-/
import LCC.Backend.Tunneling

namespace LCC
namespace Tunnelingproof

universe u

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

/-- `Tunnelingproof.match_prog`. -/
def match_prog (p tp : LTL.program) : Prop :=
  match_program (fun _ f tf => tf = Tunneling.tunnel_fundef f) Eq p tp

/-- `Tunnelingproof.transf_program_match`. -/
theorem transf_program_match (p : LTL.program) :
    match_prog p (Tunneling.tunnel_program p) := by
  exact match_transform_program Tunneling.tunnel_fundef p

/-! ## Properties of the branch map -/

section BranchMapCorrect

variable (fn : LTL.Function)

/-- `Tunnelingproof.measure_branch`. -/
def measure_branch (u : UF.t) (pc succ : LTL.node)
    (f : LTL.node → Nat) : LTL.node → Nat :=
  fun x =>
    if UF.repr u succ = pc then f x
    else if UF.repr u x = pc then f x + f succ + 1 else f x

/-- `Tunnelingproof.measure_cond`. -/
def measure_cond (u : UF.t) (pc ifso ifnot : LTL.node)
    (f : LTL.node → Nat) : LTL.node → Nat :=
  fun x =>
    if UF.repr u ifso = pc then f x
    else if UF.repr u x = pc then f x + max (f ifso) (f ifnot) + 1
    else f x

/-- `Tunnelingproof.branch_map_correct_1`. -/
def branch_map_correct_1 (code : LTL.code) (u : UF.t)
    (f : LTL.node → Nat) : Prop :=
  ∀ pc,
    match PTree.get pc code with
    | some (.Lbranch succ :: _) =>
        UF.repr u pc = pc ∨
          (UF.repr u pc = UF.repr u succ ∧ f succ < f pc)
    | _ => UF.repr u pc = pc

/-- `Tunnelingproof.record_branch_correct`. -/
def record_branch_correct {code : LTL.code} {u : UF.t}
    {f : LTL.node → Nat} {pc : LTL.node} {block : LTL.bblock}
    (hcorrect : branch_map_correct_1 (PTree.remove pc code) u f)
    (hget : PTree.get pc code = some block) :
    {f' // branch_map_correct_1 code (Tunneling.record_branch u pc block) f'} := by
  have hpc : UF.repr u pc = pc := by
    have h := hcorrect pc
    rw [PTree.grs] at h
    exact h
  have hdefault : {f' // branch_map_correct_1 code u f'} := by
    refine ⟨f, ?_⟩
    intro p
    by_cases hp : p = pc
    · subst p
      rw [hget]
      cases block with
      | nil => exact hpc
      | cons instr rest =>
          cases instr <;> try exact hpc
          exact Or.inl hpc
    · have h := hcorrect p
      rw [PTree.gro p pc _ hp] at h
      exact h
  unfold Tunneling.record_branch
  cases block with
  | nil => exact hdefault
  | cons instr rest =>
      cases instr with
      | Lbranch succ =>
          change {f' // branch_map_correct_1 code (UF.union u pc succ) f'}
          refine ⟨measure_branch u pc succ f, ?_⟩
          intro p
          by_cases hp : p = pc
          · subst p
            rw [hget]
            simp only
            rw [UF.repr_union_2 u pc succ pc rfl, UF.repr_union_3]
            unfold measure_branch
            by_cases hs : UF.repr u succ = pc
            · rw [if_pos hs]
              exact Or.inl hs
            · refine Or.inr ⟨rfl, ?_⟩
              simp only [hs, if_false, hpc, if_true]
              omega
          · have h := hcorrect p
            rw [PTree.gro p pc _ hp] at h
            cases hblock : PTree.get p code with
            | none =>
                simp only [hblock] at h
                simp only
                exact (UF.repr_union_1 u pc succ p (by
                  rw [h, hpc]
                  exact hp)).trans h
            | some pblock =>
                cases pblock with
                | nil =>
                    simp only [hblock] at h
                    simp only
                    exact (UF.repr_union_1 u pc succ p (by
                      rw [h, hpc]
                      exact hp)).trans h
                | cons pinstr prest =>
                    cases pinstr with
                    | Lbranch psucc =>
                        simp only [hblock] at h
                        simp only
                        rcases h with hcanon | ⟨hsame, hlt⟩
                        · exact Or.inl ((UF.repr_union_1 u pc succ p (by
                            rw [hcanon, hpc]
                            exact hp)).trans hcanon)
                        · refine Or.inr ⟨UF.sameclass_union_2 u pc succ p psucc hsame,
                            ?_⟩
                          unfold measure_branch
                          by_cases hsucc : UF.repr u succ = pc
                          · simp only [hsucc, if_true]
                            exact hlt
                          · simp only [hsucc, if_false]
                            by_cases hclass : UF.repr u p = pc
                            ·
                              have hsclass : UF.repr u psucc = pc :=
                                hsame.symm.trans hclass
                              simp only [hclass, if_true, hsclass]
                              omega
                            ·
                              have hsclass : UF.repr u psucc ≠ pc := by
                                intro heq
                                exact hclass (hsame.trans heq)
                              simp only [hclass, if_false, hsclass]
                              exact hlt
                    | _ =>
                        simp only [hblock] at h
                        simp only
                        exact (UF.repr_union_1 u pc succ p (by
                          rw [h, hpc]
                          exact hp)).trans h
      | _ => exact hdefault

/-- Local Prop-valued form of CompCert's `PTree_Properties.fold_ind`.
    `Maps.lean` exposes `fold_spec`; this derives the source induction
    principle once and lets the tunneling invariants follow the Coq proof. -/
private noncomputable def ptree_fold_ind {A B : Type}
    (f : B → Pos → A → B)
    (init : B) (mfinal : PTree.t A) (P : PTree.t A → B → Sort u)
    (hbase : ∀ m, (∀ k, PTree.get k m = none) → P m init)
    (hrec : ∀ m a k v,
      PTree.get k m = some v →
      PTree.get k mfinal = some v →
      P (PTree.remove k m) a →
      P m (f a k v)) :
    P mfinal (PTree.fold f mfinal init) := by
  let P' := fun (l : List (Pos × A)) (a : B) =>
    ∀ m, (∀ k v, (k, v) ∈ l ↔ PTree.get k m = some v) → P m a
  have hbase' : P' [] init := by
    intro m heq
    apply hbase m
    intro k
    cases hget : PTree.get k m with
    | none => rfl
    | some v =>
        have : (k, v) ∈ ([] : List (Pos × A)) := (heq k v).mpr hget
        simp at this
  have hrec' : ∀ k v l a,
      k ∉ l.map Prod.fst →
      PTree.get k mfinal = some v →
      P' l a → P' ((k, v) :: l) (f a k v) := by
    intro k v l a hnot hfinal hr m heq
    apply hrec m a k v
    · exact (heq k v).mp (List.mem_cons_self ..)
    · exact hfinal
    · apply hr (PTree.remove k m)
      intro k' v'
      rw [PTree.grspec]
      by_cases e : k' = k
      · subst k'
        simp only [if_pos]
        constructor
        · intro hmem
          exact (hnot (List.mem_map.mpr ⟨(k, v'), hmem, rfl⟩)).elim
        · intro hbad
          contradiction
      · rw [if_neg e]
        constructor
        · intro hmem
          exact (heq k' v').mp (List.mem_cons_of_mem _ hmem)
        · intro hget
          rcases List.mem_cons.mp ((heq k' v').mpr hget) with hhead | htail
          · exact (e (Prod.mk.inj hhead).1).elim
          · exact htail
  have haux : ∀ l : List (Pos × A),
      (∀ k v, (k, v) ∈ l → PTree.get k mfinal = some v) →
      ListNorepet (l.map Prod.fst) →
      P' l (l.foldr (fun p a => f a p.1 p.2) init) := by
    intro l
    induction l with
    | nil =>
        intro _ _
        exact hbase'
    | cons kv l ih =>
        obtain ⟨k, v⟩ := kv
        intro hfinal hnorep
        have hnot : k ∉ l.map Prod.fst := by
          cases hnorep with
          | cons h _ => exact h
        have htail : ListNorepet (l.map Prod.fst) := by
          cases hnorep with
          | cons _ h => exact h
        exact hrec' k v l _ hnot
          (hfinal k v (List.mem_cons_self ..))
          (ih (fun k' v' hmem =>
            hfinal k' v' (List.mem_cons_of_mem _ hmem)) htail)
  rw [PTree.fold_spec]
  have hrev := haux (PTree.elements mfinal).reverse
    (fun k v hmem => PTree.elements_complete mfinal k v
      (List.mem_reverse.mp hmem))
    (by
      simpa using ListNorepet.rev (PTree.elements_keys_norepet mfinal))
  rw [← List.foldr_reverse]
  apply hrev mfinal
  intro k v
  constructor
  · intro hmem
    exact PTree.elements_complete mfinal k v (List.mem_reverse.mp hmem)
  · intro hget
    exact List.mem_reverse.mpr (PTree.elements_correct mfinal k v hget)

/-- `Tunnelingproof.record_branches_correct`. -/
noncomputable def record_branches_correct :
    {f // branch_map_correct_1 fn.fn_code
      (Tunneling.record_branches fn) f} := by
  unfold Tunneling.record_branches
  apply ptree_fold_ind Tunneling.record_branch UF.empty fn.fn_code
    (fun code u => {f // branch_map_correct_1 code u f})
  · intro code hempty
    refine ⟨fun _ => 0, ?_⟩
    intro pc
    rw [hempty pc]
    exact UF.repr_empty pc
  · intro code u pc block hget _ hcorrect
    rcases hcorrect with ⟨g, hg⟩
    exact record_branch_correct hg hget

/-- `Tunnelingproof.branch_map_correct_2`. -/
def branch_map_correct_2 (code : LTL.code) (u : UF.t)
    (f : LTL.node → Nat) : Prop :=
  ∀ pc,
    match PTree.get pc fn.fn_code with
    | some (.Lbranch succ :: _) =>
        UF.repr u pc = pc ∨
          (UF.repr u pc = UF.repr u succ ∧ f succ < f pc)
    | some (.Lcond _ _ ifso ifnot :: _) =>
        UF.repr u pc = pc ∨
          (PTree.get pc code = none ∧
           UF.repr u pc = UF.repr u ifso ∧
           UF.repr u pc = UF.repr u ifnot ∧
           f ifso < f pc ∧ f ifnot < f pc)
    | _ => UF.repr u pc = pc

/-- `Tunnelingproof.record_cond_correct`. -/
def record_cond_correct {code : LTL.code} {u : UF.t}
    {changed : Bool} {f : LTL.node → Nat} {pc : LTL.node}
    {block : LTL.bblock}
    (hcorrect : branch_map_correct_2 fn code u f)
    (hget : PTree.get pc fn.fn_code = some block)
    (hpresent : PTree.get pc code ≠ none) :
    let result := Tunneling.record_cond ((code, u), changed) pc block
    {f' // branch_map_correct_2 fn result.1.1 result.1.2 f'} := by
  have hdefault : {f' // branch_map_correct_2 fn code u f'} := ⟨f, hcorrect⟩
  cases block with
  | nil =>
      simpa [Tunneling.record_cond] using hdefault
  | cons instr rest =>
      cases instr with
      | Lcond cond args ifso ifnot =>
          by_cases heq : UF.repr u ifso = UF.repr u ifnot
          · simp only [Tunneling.record_cond, heq, if_true]
            refine ⟨measure_cond u pc ifso ifnot f, ?_⟩
            have hpc : UF.repr u pc = pc := by
              have h := hcorrect pc
              rw [hget] at h
              simp only at h
              rcases h with h | ⟨hnone, _⟩
              · exact h
              · exact (hpresent hnone).elim
            intro p
            by_cases hp : p = pc
            · subst p
              rw [hget]
              simp only
              by_cases hs : UF.repr u ifso = pc
              · exact Or.inl ((UF.repr_union_2 u pc ifso pc rfl).trans hs)
              · refine Or.inr ⟨PTree.grs pc code, ?_, ?_, ?_, ?_⟩
                · exact UF.sameclass_union_1 u pc ifso
                · exact (UF.sameclass_union_1 u pc ifso).trans
                    (UF.sameclass_union_2 u pc ifso ifso ifnot heq)
                · unfold measure_cond
                  simp only [hs, if_false, hpc, if_true]
                  omega
                · unfold measure_cond
                  have hn : UF.repr u ifnot ≠ pc := by
                    intro hn
                    exact hs (heq.trans hn)
                  simp only [hs, if_false, hpc, if_true, hn]
                  omega
            · have h := hcorrect p
              cases hblock : PTree.get p fn.fn_code with
              | none =>
                  simp only [hblock] at h
                  simp only
                  exact (UF.repr_union_1 u pc ifso p (by
                    rw [h, hpc]
                    exact hp)).trans h
              | some pblock =>
                  cases pblock with
                  | nil =>
                      simp only [hblock] at h
                      simp only
                      exact (UF.repr_union_1 u pc ifso p (by
                        rw [h, hpc]
                        exact hp)).trans h
                  | cons pinstr prest =>
                      cases pinstr with
                      | Lbranch psucc =>
                          simp only [hblock] at h
                          simp only
                          rcases h with hcanon | ⟨hsame, hlt⟩
                          · exact Or.inl ((UF.repr_union_1 u pc ifso p (by
                              rw [hcanon, hpc]
                              exact hp)).trans hcanon)
                          · refine Or.inr ⟨UF.sameclass_union_2 u pc ifso
                                p psucc hsame, ?_⟩
                            unfold measure_cond
                            by_cases houter : UF.repr u ifso = pc
                            · simp only [houter, if_true]
                              exact hlt
                            · simp only [houter, if_false]
                              by_cases hclass : UF.repr u p = pc
                              · have hsclass : UF.repr u psucc = pc :=
                                  hsame.symm.trans hclass
                                simp only [hclass, if_true, hsclass]
                                omega
                              · have hsclass : UF.repr u psucc ≠ pc := by
                                  intro hs
                                  exact hclass (hsame.trans hs)
                                simp only [hclass, if_false, hsclass]
                                exact hlt
                      | Lcond pcond pargs pifso pifnot =>
                          simp only [hblock] at h
                          simp only
                          rcases h with hcanon |
                            ⟨hgone, hso, hnot, hltso, hltnot⟩
                          · exact Or.inl ((UF.repr_union_1 u pc ifso p (by
                              rw [hcanon, hpc]
                              exact hp)).trans hcanon)
                          · refine Or.inr ⟨?_,
                                UF.sameclass_union_2 u pc ifso p pifso hso,
                                UF.sameclass_union_2 u pc ifso p pifnot hnot,
                                ?_, ?_⟩
                            · rwa [PTree.gro p pc code hp]
                            · unfold measure_cond
                              by_cases houter : UF.repr u ifso = pc
                              · simp only [houter, if_true]
                                exact hltso
                              · simp only [houter, if_false]
                                by_cases hpclass : UF.repr u p = pc
                                · have hsclass : UF.repr u pifso = pc :=
                                    hso.symm.trans hpclass
                                  simp only [hpclass, if_true, hsclass]
                                  omega
                                · have hsclass : UF.repr u pifso ≠ pc := by
                                    intro hc
                                    exact hpclass (hso.trans hc)
                                  simp only [hpclass, if_false, hsclass]
                                  exact hltso
                            · unfold measure_cond
                              by_cases houter : UF.repr u ifso = pc
                              · simp only [houter, if_true]
                                exact hltnot
                              · simp only [houter, if_false]
                                by_cases hpclass : UF.repr u p = pc
                                · have hnclass : UF.repr u pifnot = pc :=
                                    hnot.symm.trans hpclass
                                  simp only [hpclass, if_true, hnclass]
                                  omega
                                · have hnclass : UF.repr u pifnot ≠ pc := by
                                    intro hc
                                    exact hpclass (hnot.trans hc)
                                  simp only [hpclass, if_false, hnclass]
                                  exact hltnot
                      | _ =>
                          simp only [hblock] at h
                          simp only
                          exact (UF.repr_union_1 u pc ifso p (by
                            rw [h, hpc]
                            exact hp)).trans h
          · simpa [Tunneling.record_cond, heq] using hdefault
      | _ => simpa [Tunneling.record_cond] using hdefault

/-- `Tunnelingproof.code_compat`. -/
def code_compat (code : LTL.code) : Prop :=
  ∀ pc block, PTree.get pc code = some block →
    PTree.get pc fn.fn_code = some block

/-- `Tunnelingproof.code_invariant`. -/
def code_invariant (code₀ code₁ code₂ : LTL.code) : Prop :=
  ∀ pc, PTree.get pc code₀ = none →
    PTree.get pc code₁ = PTree.get pc code₂

/-- `Tunnelingproof.record_conds_1_correct`. -/
noncomputable def record_conds_1_correct {code₀ : LTL.code} {u₀ : UF.t}
    {f₀ : LTL.node → Nat}
    (hcorrect₀ : branch_map_correct_2 fn code₀ u₀ f₀)
    (hcompat₀ : code_compat fn code₀) :
    let result := Tunneling.record_conds_1 (code₀, u₀)
    PProd (code_compat fn result.1.1)
      {f' // branch_map_correct_2 fn result.1.1 result.1.2 f'} := by
  unfold Tunneling.record_conds_1
  let Inv := fun (cd : LTL.code)
      (st : (LTL.code × UF.t) × Bool) =>
    PProd (code_compat fn st.1.1)
      (PProd (code_invariant cd st.1.1 code₀)
        {f // branch_map_correct_2 fn st.1.1 st.1.2 f})
  have hfold : Inv code₀
      (PTree.fold Tunneling.record_cond code₀ ((code₀, u₀), false)) := by
    apply ptree_fold_ind Tunneling.record_cond ((code₀, u₀), false)
      code₀ Inv
    · intro cd _
      exact ⟨hcompat₀, fun _ _ => rfl, f₀, hcorrect₀⟩
    · intro cd st pc block hcd hcode₀ hInv
      rcases st with ⟨⟨code, u⟩, changed⟩
      rcases hInv with ⟨hcompat, hinvariant, f, hcorrect⟩
      have hdefaultInv : code_invariant cd code code₀ := by
        intro p hpnone
        have hne : p ≠ pc := by
          intro heq
          subst p
          rw [hcd] at hpnone
          contradiction
        apply hinvariant p
        rwa [PTree.gro p pc cd hne]
      have hcode : PTree.get pc code = some block := by
        have h := hinvariant pc (PTree.grs pc cd)
        exact h.trans hcode₀
      have hfn : PTree.get pc fn.fn_code = some block :=
        hcompat pc block hcode
      have hnext := record_cond_correct fn (code := code) (u := u)
        (changed := changed) (f := f) (pc := pc) (block := block)
        hcorrect hfn (by
        rw [hcode]
        intro h
        contradiction)
      cases block with
      | nil =>
          simpa [Inv, Tunneling.record_cond] using
            ⟨hcompat, hdefaultInv, hnext⟩
      | cons instr rest =>
          cases instr with
          | Lcond cond args ifso ifnot =>
              by_cases heq : UF.repr u ifso = UF.repr u ifnot
              · simp only [Tunneling.record_cond, heq, if_true] at hnext ⊢
                refine ⟨?_, ?_, hnext⟩
                · intro p b hpget
                  by_cases hp : p = pc
                  · subst p
                    rw [PTree.grs] at hpget
                    contradiction
                  · exact hcompat p b (by
                      rwa [PTree.gro p pc code hp] at hpget)
                · intro p hpnone
                  have hp : p ≠ pc := by
                    intro heqpc
                    subst p
                    rw [hcd] at hpnone
                    contradiction
                  rw [PTree.gro p pc code hp]
                  exact hdefaultInv p hpnone
              · have hnext' :
                    {g // branch_map_correct_2 fn code u g} := by
                  simpa [Tunneling.record_cond, heq] using hnext
                simpa [Inv, Tunneling.record_cond, heq] using
                  ⟨hcompat, hdefaultInv, hnext'⟩
          | _ =>
              simpa [Inv, Tunneling.record_cond] using
                ⟨hcompat, hdefaultInv, hnext⟩
  exact ⟨hfold.1, hfold.2.2⟩

/-- Removing a present block strictly decreases the fuel measure. -/
private theorem measure_state_remove_lt {code : LTL.code} {u : UF.t}
    {pc : LTL.node} {block : LTL.bblock}
    (hget : PTree.get pc code = some block) :
    Tunneling.measure_state (PTree.remove pc code, u) <
      Tunneling.measure_state (code, u) := by
  rcases PTree.elements_remove pc block code hget with ⟨l₁, l₂, hall, hrem⟩
  unfold Tunneling.measure_state
  rw [hall, hrem]
  simp only [List.length_append, List.length_cons]
  omega

/-- A pass reporting a change has consumed at least one code binding.  This
    is the strict-decrease fact implicit in the well-founded Coq definition
    and explicit in the Lean fuel presentation. -/
private theorem record_conds_1_decreases {code₀ : LTL.code} {u₀ : UF.t} :
    let result := Tunneling.record_conds_1 (code₀, u₀)
    result.2 = true →
      Tunneling.measure_state result.1 <
        Tunneling.measure_state (code₀, u₀) := by
  unfold Tunneling.record_conds_1
  let Inv := fun (cd : LTL.code)
      (st : (LTL.code × UF.t) × Bool) =>
    code_invariant cd st.1.1 code₀ ∧
      (st.2 = false →
        Tunneling.measure_state st.1 =
          Tunneling.measure_state (code₀, u₀)) ∧
      (st.2 = true →
        Tunneling.measure_state st.1 <
          Tunneling.measure_state (code₀, u₀))
  have hfold : Inv code₀
      (PTree.fold Tunneling.record_cond code₀ ((code₀, u₀), false)) := by
    apply ptree_fold_ind Tunneling.record_cond ((code₀, u₀), false)
      code₀ Inv
    · intro cd _
      exact ⟨fun _ _ => rfl, fun _ => rfl, by simp⟩
    · intro cd st pc block hcd hcode₀ hInv
      rcases st with ⟨⟨code, u⟩, changed⟩
      rcases hInv with ⟨hinvariant, hfalse, htrue⟩
      have hdefaultInv : code_invariant cd code code₀ := by
        intro p hpnone
        have hp : p ≠ pc := by
          intro heq
          subst p
          rw [hcd] at hpnone
          contradiction
        apply hinvariant p
        rwa [PTree.gro p pc cd hp]
      have hcode : PTree.get pc code = some block := by
        have h := hinvariant pc (PTree.grs pc cd)
        exact h.trans hcode₀
      cases block with
      | nil =>
          simpa [Inv, Tunneling.record_cond] using
            And.intro hdefaultInv (And.intro hfalse htrue)
      | cons instr rest =>
          cases instr with
          | Lcond cond args ifso ifnot =>
              by_cases heq : UF.repr u ifso = UF.repr u ifnot
              · simp only [Tunneling.record_cond, heq, if_true]
                refine ⟨?_, ?_, ?_⟩
                · intro p hpnone
                  have hp : p ≠ pc := by
                    intro heqpc
                    subst p
                    rw [hcd] at hpnone
                    contradiction
                  rw [PTree.gro p pc code hp]
                  exact hdefaultInv p hpnone
                · intro hbad
                  contradiction
                · intro _
                  have hlt := measure_state_remove_lt
                    (u := UF.union u pc ifso) hcode
                  have hbound : Tunneling.measure_state (code, u) ≤
                      Tunneling.measure_state (code₀, u₀) := by
                    cases changed with
                    | false => exact Nat.le_of_eq (hfalse rfl)
                    | true => exact Nat.le_of_lt (htrue rfl)
                  have hlt' : Tunneling.measure_state
                      (PTree.remove pc code, UF.union u pc ifso) <
                      Tunneling.measure_state (code, u) := by
                    simpa [Tunneling.measure_state] using hlt
                  exact Nat.lt_of_lt_of_le hlt' hbound
              · simpa [Inv, Tunneling.record_cond, heq] using
                  And.intro hdefaultInv (And.intro hfalse htrue)
          | _ =>
              simpa [Inv, Tunneling.record_cond] using
                And.intro hdefaultInv (And.intro hfalse htrue)
  exact hfold.2.2

/-- `Tunnelingproof.branch_map_correct`. -/
def branch_map_correct (u : UF.t) (f : LTL.node → Nat) : Prop :=
  ∀ pc,
    match PTree.get pc fn.fn_code with
    | some (.Lbranch succ :: _) =>
        UF.repr u pc = pc ∨
          (UF.repr u pc = UF.repr u succ ∧ f succ < f pc)
    | some (.Lcond _ _ ifso ifnot :: _) =>
        UF.repr u pc = pc ∨
          (UF.repr u pc = UF.repr u ifso ∧
           UF.repr u pc = UF.repr u ifnot ∧
           f ifso < f pc ∧ f ifnot < f pc)
    | _ => UF.repr u pc = pc

private theorem branch_map_correct_of_2 {code : LTL.code} {u : UF.t}
    {f : LTL.node → Nat}
    (h : branch_map_correct_2 fn code u f) :
    branch_map_correct fn u f := by
  intro pc
  have hp := h pc
  cases hblock : PTree.get pc fn.fn_code with
  | none => simpa [hblock] using hp
  | some block =>
      cases block with
      | nil => simpa [hblock] using hp
      | cons instr rest =>
          cases instr with
          | Lbranch succ => simpa [hblock] using hp
          | Lcond cond args ifso ifnot =>
              simp only [hblock] at hp ⊢
              rcases hp with hcanon |
                ⟨_, hso, hnot, hltso, hltnot⟩
              · exact Or.inl hcanon
              · exact Or.inr ⟨hso, hnot, hltso, hltnot⟩
          | _ => simpa [hblock] using hp

/-- `Tunnelingproof.record_conds_correct`.  The additional natural-number
    induction is the executable counterpart of Coq's functional induction. -/
noncomputable def record_conds_correct (cu : LTL.code × UF.t)
    (hcorrect : {f // branch_map_correct_2 fn cu.1 cu.2 f})
    (hcompat : code_compat fn cu.1) :
    {f // branch_map_correct fn (Tunneling.record_conds cu) f} := by
  unfold Tunneling.record_conds
  generalize hfuel : Tunneling.measure_state cu + 1 = fuel
  have hbound : Tunneling.measure_state cu < fuel := by omega
  clear hfuel
  induction fuel generalizing cu with
  | zero => omega
  | succ fuel ih =>
      change {f // branch_map_correct fn
        (let next := Tunneling.record_conds_1 cu
         if next.2 then _ else next.1.2) f}
      rcases hcorrect with ⟨f, hf⟩
      have hone := record_conds_1_correct fn hf hcompat
      have hdec := record_conds_1_decreases (code₀ := cu.1) (u₀ := cu.2)
      cases hnext : Tunneling.record_conds_1 cu with
      | mk next changed =>
          rcases next with ⟨code', u'⟩
          simp only [hnext] at hone hdec ⊢
          cases changed with
          | false =>
              simp only [Bool.false_eq_true, if_false]
              rcases hone.2 with ⟨f', hf'⟩
              exact ⟨f', branch_map_correct_of_2 fn hf'⟩
          | true =>
              simp only [if_true]
              apply ih (cu := (code', u'))
              · exact hone.2
              · exact hone.1
              · have hlt : Tunneling.measure_state (code', u') <
                    Tunneling.measure_state cu := by
                  simpa using hdec rfl
                omega

/-- `Tunnelingproof.record_gotos_correct_1`. -/
noncomputable def record_gotos_correct_1 :
    {f // branch_map_correct fn (Tunneling.record_gotos fn) f} := by
  unfold Tunneling.record_gotos
  apply record_conds_correct fn
  · rcases record_branches_correct fn with ⟨f, hf⟩
    refine ⟨f, ?_⟩
    intro pc
    have hp := hf pc
    cases hblock : PTree.get pc fn.fn_code with
    | none => simpa [hblock] using hp
    | some block =>
        cases block with
        | nil => simpa [hblock] using hp
        | cons instr rest =>
            cases instr with
            | Lbranch succ => simpa [hblock] using hp
            | Lcond cond args ifso ifnot =>
                simp only [hblock] at hp ⊢
                exact Or.inl hp
            | _ => simpa [hblock] using hp
  · intro pc block hget
    exact hget

/-- `Tunnelingproof.branch_target`. -/
def branch_target (pc : LTL.node) : LTL.node :=
  UF.repr (Tunneling.record_gotos fn) pc

/-- `Tunnelingproof.count_gotos`. -/
noncomputable def count_gotos (pc : LTL.node) : Nat :=
  (record_gotos_correct_1 fn).val pc

/-- `Tunnelingproof.record_gotos_correct`. -/
theorem record_gotos_correct (pc : LTL.node) :
    match PTree.get pc fn.fn_code with
    | some (.Lbranch succ :: _) =>
        branch_target fn pc = pc ∨
          (branch_target fn pc = branch_target fn succ ∧
           count_gotos fn succ < count_gotos fn pc)
    | some (.Lcond _ _ ifso ifnot :: _) =>
        branch_target fn pc = pc ∨
          (branch_target fn pc = branch_target fn ifso ∧
           branch_target fn pc = branch_target fn ifnot ∧
           count_gotos fn ifso < count_gotos fn pc ∧
           count_gotos fn ifnot < count_gotos fn pc)
    | _ => branch_target fn pc = pc := by
  exact (record_gotos_correct_1 fn).property pc

end BranchMapCorrect

/-! ## Preservation of semantics -/

section Preservation

variable (prog tprog : LTL.program)
variable (TRANSL : match_prog prog tprog)
include TRANSL

private abbrev ge := Genv.globalenv prog
private abbrev tge := Genv.globalenv tprog

/-- `Tunnelingproof.functions_translated`. -/
theorem functions_translated {v : Val} {f : LTL.fundef}
    (h : Genv.find_funct (ge prog) v = some f) :
    Genv.find_funct (tge tprog) v =
      some (Tunneling.tunnel_fundef f) := by
  exact Genv.find_funct_transf Tunneling.tunnel_fundef TRANSL h

/-- `Tunnelingproof.function_ptr_translated`. -/
theorem function_ptr_translated {b : Block} {f : LTL.fundef}
    (h : Genv.find_funct_ptr (ge prog) b = some f) :
    Genv.find_funct_ptr (tge tprog) b =
      some (Tunneling.tunnel_fundef f) := by
  exact Genv.find_funct_ptr_transf Tunneling.tunnel_fundef TRANSL h

/-- `Tunnelingproof.symbols_preserved`. -/
theorem symbols_preserved (id : Ident) :
    Genv.find_symbol (tge tprog) id = Genv.find_symbol (ge prog) id := by
  exact Genv.find_symbol_transf Tunneling.tunnel_fundef TRANSL id

/-- `Tunnelingproof.senv_preserved`. -/
theorem senv_preserved :
    Senv.equiv (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog)) := by
  exact Genv.senv_transf Tunneling.tunnel_fundef TRANSL

omit TRANSL in
/-- `Tunnelingproof.sig_preserved`. -/
theorem sig_preserved (f : LTL.fundef) :
    LTL.funsig (Tunneling.tunnel_fundef f) = LTL.funsig f := by
  cases f <;> rfl

/-- `Tunnelingproof.tunneled_block`. -/
def tunneled_block (f : LTL.Function) (block : LTL.bblock) : LTL.bblock :=
  Tunneling.tunnel_block (Tunneling.record_gotos f) block

/-- `Tunnelingproof.tunneled_code`. -/
def tunneled_code (f : LTL.Function) : LTL.code :=
  PTree.map1 (tunneled_block f) f.fn_code

/-- `Tunnelingproof.locmap_lessdef`. -/
def locmap_lessdef (ls₁ ls₂ : LTL.locset) : Prop :=
  ∀ l, Val.lessdef (ls₁ l) (ls₂ l)

/-- `Tunnelingproof.match_stackframes`. -/
inductive match_stackframes : LTL.Stackframe → LTL.Stackframe → Prop where
  | intro (f : LTL.Function) (sp : Val) (ls₀ : LTL.locset)
      (block : LTL.bblock) (tls₀ : LTL.locset)
      (hls : locmap_lessdef ls₀ tls₀) :
      match_stackframes (.Stackframe f sp ls₀ block)
        (.Stackframe (Tunneling.tunnel_function f) sp tls₀
          (tunneled_block f block))

/-- `Tunnelingproof.match_states`. -/
inductive match_states : LTL.State → LTL.State → Prop where
  | state (stack : List LTL.Stackframe) (f : LTL.Function) (sp : Val)
      (pc : LTL.node) (ls : LTL.locset) (m : Mem)
      (tstack : List LTL.Stackframe) (tls : LTL.locset) (tm : Mem)
      (hstacks : ListForall2 match_stackframes stack tstack)
      (hls : locmap_lessdef ls tls) (hmem : Mem.«extends» m tm) :
      match_states (.State stack f sp pc ls m)
        (.State tstack (Tunneling.tunnel_function f) sp
          (branch_target f pc) tls tm)
  | block (stack : List LTL.Stackframe) (f : LTL.Function) (sp : Val)
      (bb : LTL.bblock) (ls : LTL.locset) (m : Mem)
      (tstack : List LTL.Stackframe) (tls : LTL.locset) (tm : Mem)
      (hstacks : ListForall2 match_stackframes stack tstack)
      (hls : locmap_lessdef ls tls) (hmem : Mem.«extends» m tm) :
      match_states (.Block stack f sp bb ls m)
        (.Block tstack (Tunneling.tunnel_function f) sp
          (tunneled_block f bb) tls tm)
  | interm_branch (stack : List LTL.Stackframe) (f : LTL.Function)
      (sp : Val) (pc : LTL.node) (bb : LTL.bblock) (ls : LTL.locset)
      (m : Mem) (tstack : List LTL.Stackframe) (tls : LTL.locset)
      (tm : Mem) (hstacks : ListForall2 match_stackframes stack tstack)
      (hls : locmap_lessdef ls tls) (hmem : Mem.«extends» m tm) :
      match_states (.Block stack f sp (.Lbranch pc :: bb) ls m)
        (.State tstack (Tunneling.tunnel_function f) sp
          (branch_target f pc) tls tm)
  | interm_cond (stack : List LTL.Stackframe) (f : LTL.Function)
      (sp : Val) (cond : Condition) (args : List mreg)
      (pc₁ pc₂ : LTL.node) (bb : LTL.bblock) (ls : LTL.locset)
      (m : Mem) (tstack : List LTL.Stackframe) (tls : LTL.locset)
      (tm : Mem) (hstacks : ListForall2 match_stackframes stack tstack)
      (hls : locmap_lessdef ls tls) (hmem : Mem.«extends» m tm)
      (hsame : branch_target f pc₁ = branch_target f pc₂) :
      match_states
        (.Block stack f sp (.Lcond cond args pc₁ pc₂ :: bb) ls m)
        (.State tstack (Tunneling.tunnel_function f) sp
          (branch_target f pc₁) tls tm)
  | call (stack : List LTL.Stackframe) (f : LTL.fundef)
      (ls : LTL.locset) (m : Mem) (tstack : List LTL.Stackframe)
      (tls : LTL.locset) (tm : Mem)
      (hstacks : ListForall2 match_stackframes stack tstack)
      (hls : locmap_lessdef ls tls) (hmem : Mem.«extends» m tm) :
      match_states (.Callstate stack f ls m)
        (.Callstate tstack (Tunneling.tunnel_fundef f) tls tm)
  | return (stack : List LTL.Stackframe) (ls : LTL.locset) (m : Mem)
      (tstack : List LTL.Stackframe) (tls : LTL.locset) (tm : Mem)
      (hstacks : ListForall2 match_stackframes stack tstack)
      (hls : locmap_lessdef ls tls) (hmem : Mem.«extends» m tm) :
      match_states (.Returnstate stack ls m) (.Returnstate tstack tls tm)

omit TRANSL in
/-- `Tunnelingproof.reglist_lessdef`. -/
theorem reglist_lessdef (rl : List mreg) {ls₁ ls₂ : LTL.locset}
    (h : locmap_lessdef ls₁ ls₂) :
    Val.lessdef_list (LTL.reglist ls₁ rl) (LTL.reglist ls₂ rl) := by
  induction rl with
  | nil => exact .lessdef_list_nil
  | cons r rl ih =>
      exact .lessdef_list_cons (h (.R r)) ih

omit TRANSL in
/-- `Tunnelingproof.locmap_set_lessdef`. -/
theorem locmap_set_lessdef {ls₁ ls₂ : LTL.locset} {v₁ v₂ : Val}
    (l : loc) (hls : locmap_lessdef ls₁ ls₂)
    (hv : Val.lessdef v₁ v₂) :
    locmap_lessdef (Locmap.set l v₁ ls₁) (Locmap.set l v₂ ls₂) := by
  intro l'
  unfold Locmap.set
  by_cases heq : l = l'
  · simp only [heq, if_true]
    cases l' with
    | R r => exact hv
    | S sl ofs ty => exact Val.load_result_lessdef _ _ _ hv
  · simp only [heq, if_false]
    by_cases hdiff : Loc.diff l l'
    · simp only [hdiff, if_true]
      exact hls l'
    · simp only [hdiff, if_false]
      exact .lessdef_refl _

omit TRANSL in
/-- `Tunnelingproof.locmap_set_undef_lessdef`. -/
theorem locmap_set_undef_lessdef {ls₁ ls₂ : LTL.locset}
    (l : loc) (hls : locmap_lessdef ls₁ ls₂) :
    locmap_lessdef (Locmap.set l .Vundef ls₁) ls₂ := by
  intro l'
  unfold Locmap.set
  by_cases heq : l = l'
  · simp only [heq, if_true]
    cases l' with
    | R r => exact .lessdef_undef _
    | S sl ofs ty => cases ty <;> exact .lessdef_undef _
  · simp only [heq, if_false]
    by_cases hdiff : Loc.diff l l'
    · simp only [hdiff, if_true]
      exact hls l'
    · simp only [hdiff, if_false]
      exact .lessdef_undef _

omit TRANSL in
/-- `Tunnelingproof.locmap_undef_regs_lessdef`. -/
theorem locmap_undef_regs_lessdef (rl : List mreg) {ls₁ ls₂ : LTL.locset}
    (hls : locmap_lessdef ls₁ ls₂) :
    locmap_lessdef (LTL.undef_regs rl ls₁) (LTL.undef_regs rl ls₂) := by
  induction rl with
  | nil => exact hls
  | cons r rl ih =>
      exact locmap_set_lessdef (.R r) ih (.lessdef_refl _)

omit TRANSL in
/-- `Tunnelingproof.locmap_undef_regs_lessdef_1`. -/
theorem locmap_undef_regs_lessdef_1 (rl : List mreg)
    {ls₁ ls₂ : LTL.locset} (hls : locmap_lessdef ls₁ ls₂) :
    locmap_lessdef (LTL.undef_regs rl ls₁) ls₂ := by
  induction rl with
  | nil => exact hls
  | cons r rl ih => exact locmap_set_undef_lessdef (.R r) ih

omit TRANSL in
/-- `Tunnelingproof.locmap_getpair_lessdef`. -/
theorem locmap_getpair_lessdef (p : Rpair loc) {ls₁ ls₂ : LTL.locset}
    (hls : locmap_lessdef ls₁ ls₂) :
    Val.lessdef (Locmap.getpair p ls₁) (Locmap.getpair p ls₂) := by
  cases p with
  | One l => exact hls l
  | Twolong hi lo => exact Val.longofwords_lessdef _ _ _ _ (hls hi) (hls lo)

omit TRANSL in
/-- `Tunnelingproof.locmap_getpairs_lessdef`. -/
theorem locmap_getpairs_lessdef (pl : List (Rpair loc))
    {ls₁ ls₂ : LTL.locset} (hls : locmap_lessdef ls₁ ls₂) :
    Val.lessdef_list (pl.map (fun p => Locmap.getpair p ls₁))
      (pl.map (fun p => Locmap.getpair p ls₂)) := by
  induction pl with
  | nil => exact .lessdef_list_nil
  | cons p pl ih => exact .lessdef_list_cons (locmap_getpair_lessdef p hls) ih

omit TRANSL in
/-- `Tunnelingproof.locmap_setpair_lessdef`. -/
theorem locmap_setpair_lessdef (p : Rpair mreg) {ls₁ ls₂ : LTL.locset}
    {v₁ v₂ : Val} (hls : locmap_lessdef ls₁ ls₂)
    (hv : Val.lessdef v₁ v₂) :
    locmap_lessdef (Locmap.setpair p v₁ ls₁)
      (Locmap.setpair p v₂ ls₂) := by
  cases p with
  | One r => exact locmap_set_lessdef (.R r) hls hv
  | Twolong hi lo =>
      exact locmap_set_lessdef (.R lo)
        (locmap_set_lessdef (.R hi) hls (Val.hiword_lessdef _ _ hv))
        (Val.loword_lessdef _ _ hv)

omit TRANSL in
/-- `Tunnelingproof.locmap_setres_lessdef`. -/
theorem locmap_setres_lessdef (res : BuiltinRes mreg)
    {ls₁ ls₂ : LTL.locset} {v₁ v₂ : Val}
    (hls : locmap_lessdef ls₁ ls₂) (hv : Val.lessdef v₁ v₂) :
    locmap_lessdef (Locmap.setres res v₁ ls₁)
      (Locmap.setres res v₂ ls₂) := by
  induction res generalizing v₁ v₂ ls₁ ls₂ with
  | BR r => exact locmap_set_lessdef (.R r) hls hv
  | BR_none => exact hls
  | BR_splitlong hi lo ihhi ihlo =>
      exact ihlo (ihhi hls (Val.hiword_lessdef _ _ hv))
        (Val.loword_lessdef _ _ hv)

omit TRANSL in
/-- `Tunnelingproof.locmap_undef_caller_save_regs_lessdef`. -/
theorem locmap_undef_caller_save_regs_lessdef {ls₁ ls₂ : LTL.locset}
    (hls : locmap_lessdef ls₁ ls₂) :
    locmap_lessdef (LTL.undef_caller_save_regs ls₁)
      (LTL.undef_caller_save_regs ls₂) := by
  intro l
  cases l with
  | R r =>
      simp only [LTL.undef_caller_save_regs]
      split
      · exact hls (.R r)
      · exact .lessdef_refl _
  | S sl ofs ty =>
      cases sl <;> simp [LTL.undef_caller_save_regs]
      · exact hls (.S .Local ofs ty)
      · exact hls (.S .Incoming ofs ty)
      · exact .lessdef_refl _

omit TRANSL in
private theorem lessdef_eq_of_ne_undef {v v' : Val} (hne : v ≠ .Vundef)
    (h : Val.lessdef v v') : v = v' := by
  cases h with
  | lessdef_refl _ => rfl
  | lessdef_undef _ => exact (hne rfl).elim

/-- `Tunnelingproof.find_function_translated`. -/
theorem find_function_translated {ros : Sum mreg Ident}
    {ls tls : LTL.locset} {fd : LTL.fundef}
    (hls : locmap_lessdef ls tls)
    (hfind : LTL.find_function (ge prog) ros ls = some fd) :
    LTL.find_function (tge tprog) ros tls =
      some (Tunneling.tunnel_fundef fd) := by
  cases ros with
  | inl r =>
      simp only [LTL.find_function] at hfind ⊢
      obtain ⟨b, hv⟩ := Genv.find_funct_inv hfind
      have hval := hls (.R r)
      have heq : tls (.R r) = ls (.R r) := by
        exact (lessdef_eq_of_ne_undef (by rw [hv]; simp) hval).symm
      rw [heq]
      exact functions_translated prog tprog TRANSL hfind
  | inr id =>
      simp only [LTL.find_function] at hfind ⊢
      rw [symbols_preserved prog tprog TRANSL id]
      cases hs : Genv.find_symbol (ge prog) id with
      | none => simp [hs] at hfind
      | some b =>
          simp only [hs] at hfind
          exact function_ptr_translated prog tprog TRANSL hfind

omit TRANSL in
/-- `Tunnelingproof.call_regs_lessdef`. -/
theorem call_regs_lessdef {ls₁ ls₂ : LTL.locset}
    (hls : locmap_lessdef ls₁ ls₂) :
    locmap_lessdef (LTL.call_regs ls₁) (LTL.call_regs ls₂) := by
  intro l
  cases l with
  | R r => exact hls (.R r)
  | S sl ofs ty =>
      cases sl with
      | Local => exact .lessdef_refl _
      | Incoming => exact hls (.S .Outgoing ofs ty)
      | Outgoing => exact .lessdef_refl _

omit TRANSL in
/-- `Tunnelingproof.return_regs_lessdef`. -/
theorem return_regs_lessdef {caller₁ callee₁ caller₂ callee₂ : LTL.locset}
    (hcaller : locmap_lessdef caller₁ caller₂)
    (hcallee : locmap_lessdef callee₁ callee₂) :
    locmap_lessdef (LTL.return_regs caller₁ callee₁)
      (LTL.return_regs caller₂ callee₂) := by
  intro l
  cases l with
  | R r =>
      simp only [LTL.return_regs]
      split
      · exact hcaller (.R r)
      · exact hcallee (.R r)
  | S sl ofs ty =>
      cases sl with
      | Local => exact hcaller (.S .Local ofs ty)
      | Incoming => exact hcaller (.S .Incoming ofs ty)
      | Outgoing => exact .lessdef_refl _

/-- `Tunnelingproof.measure`. -/
noncomputable def measure : LTL.State → Nat
  | .State _ f _ pc _ _ => count_gotos f pc * 2
  | .Block _ f _ (.Lbranch pc :: _) _ _ => count_gotos f pc * 2 + 1
  | .Block _ f _ (.Lcond _ _ pc₁ pc₂ :: _) _ _ =>
      max (count_gotos f pc₁) (count_gotos f pc₂) * 2 + 1
  | _ => 0

omit TRANSL in
/-- `Tunnelingproof.match_parent_locset`. -/
theorem match_parent_locset {stack tstack : List LTL.Stackframe}
    (h : ListForall2 match_stackframes stack tstack) :
    locmap_lessdef (LTL.parent_locset stack) (LTL.parent_locset tstack) := by
  cases h with
  | nil => exact fun _ => .lessdef_refl _
  | cons hframe _ =>
      cases hframe with
      | intro f sp ls block tls hls => exact hls

omit TRANSL in
private theorem simulate_start_block [ExternalCalls]
    {stack : List LTL.Stackframe} {f : LTL.Function} {sp : Val}
    {pc : LTL.node} {ls : LTL.locset} {m : Mem} {bb : LTL.bblock}
    (hcode : PTree.get pc f.fn_code = some bb)
    {s' : LTL.State} (hmatch : match_states (.State stack f sp pc ls m) s') :
    (∃ s₂', LTL.Step (tge tprog) s' E0 s₂' ∧
      match_states (.Block stack f sp bb ls m) s₂') ∨
    (measure (.Block stack f sp bb ls m) <
        measure (.State stack f sp pc ls m) ∧ E0 = E0 ∧
      match_states (.Block stack f sp bb ls m) s') := by
  cases hmatch with
  | state _ _ _ _ _ _ tstack tls tm hstacks hls hmem =>
      have hdefault (htarget : branch_target f pc = pc) :
          ∃ s₂', LTL.Step (tge tprog)
              (.State tstack (Tunneling.tunnel_function f) sp
                (branch_target f pc) tls tm) E0 s₂' ∧
            match_states (.Block stack f sp bb ls m) s₂' := by
        refine ⟨.Block tstack (Tunneling.tunnel_function f) sp
          (tunneled_block f bb) tls tm, ?_, ?_⟩
        · rw [htarget]
          apply LTL.Step.exec_start_block
          change PTree.get pc
              (PTree.map1 (tunneled_block f) f.fn_code) =
            some (tunneled_block f bb)
          rw [PTree.gmap1, hcode]
          rfl
        · exact .block stack f sp bb ls m tstack tls tm hstacks hls hmem
      have hc := record_gotos_correct f pc
      rw [hcode] at hc
      cases bb with
      | nil => exact Or.inl (hdefault hc)
      | cons instr rest =>
          cases instr with
          | Lbranch succ =>
              simp only at hc
              rcases hc with hcanon | ⟨hsame, hlt⟩
              · exact Or.inl (hdefault hcanon)
              · apply Or.inr
                refine ⟨?_, rfl, ?_⟩
                · simp only [measure]
                  omega
                · rw [hsame]
                  exact .interm_branch stack f sp succ rest ls m tstack tls tm
                    hstacks hls hmem
          | Lcond cond args ifso ifnot =>
              simp only at hc
              rcases hc with hcanon | ⟨hso, hnot, hltso, hltnot⟩
              · exact Or.inl (hdefault hcanon)
              · apply Or.inr
                refine ⟨?_, rfl, ?_⟩
                · simp only [measure]
                  omega
                · rw [hso]
                  exact .interm_cond stack f sp cond args ifso ifnot rest ls m
                    tstack tls tm hstacks hls hmem (hso.symm.trans hnot)
          | _ => exact Or.inl (hdefault hc)

private theorem simulate_Lop [ExternalCalls]
    {stack : List LTL.Stackframe} {f : LTL.Function} {sp : Val}
    {op : Operation} {args : List mreg} {res : mreg} {bb : LTL.bblock}
    {ls : LTL.locset} {m : Mem} {v : Val} {ls' : LTL.locset}
    (heval : eval_operation (ge prog) sp op (LTL.reglist ls args) m = some v)
    (hrs : ls' = Locmap.set (.R res) v
      (LTL.undef_regs (destroyed_by_op op) ls))
    {s' : LTL.State}
    (hmatch : match_states (.Block stack f sp (.Lop op args res :: bb) ls m) s') :
    ∃ s₂', LTL.Step (tge tprog) s' E0 s₂' ∧
      match_states (.Block stack f sp bb ls' m) s₂' := by
  cases hmatch with
  | block _ _ _ _ _ _ tstack tls tm hstacks hls hmem =>
      obtain ⟨tv, heval', hv⟩ :=
        eval_operation_lessdef (reglist_lessdef args hls) hmem heval
      have heval'' : eval_operation (tge tprog) sp op
          (LTL.reglist tls args) tm = some tv := by
        rw [eval_operation_preserved (ge prog) (tge tprog)
          (symbols_preserved prog tprog TRANSL)]
        exact heval'
      let tls' := Locmap.set (.R res) tv
        (LTL.undef_regs (destroyed_by_op op) tls)
      refine ⟨.Block tstack (Tunneling.tunnel_function f) sp
          (tunneled_block f bb) tls' tm, ?_, ?_⟩
      · simpa [tunneled_block, Tunneling.tunnel_block,
          Tunneling.tunnel_instr, tls'] using
          (LTL.Step.exec_Lop tstack (Tunneling.tunnel_function f) sp op args
            res (tunneled_block f bb) tls tm tv tls' heval'' rfl)
      · subst ls'
        exact .block stack f sp bb _ m tstack tls' tm hstacks
          (locmap_set_lessdef (.R res)
            (locmap_undef_regs_lessdef (destroyed_by_op op) hls) hv) hmem

private theorem simulate_Lload [ExternalCalls]
    {stack : List LTL.Stackframe} {f : LTL.Function} {sp : Val}
    {chunk : MemoryChunk} {addr : Addressing} {args : List mreg}
    {dst : mreg} {bb : LTL.bblock} {ls : LTL.locset} {m : Mem}
    {a v : Val} {ls' : LTL.locset}
    (haddr : eval_addressing (ge prog) sp addr (LTL.reglist ls args) = some a)
    (hload : Mem.loadv chunk m a = some v)
    (hrs : ls' = Locmap.set (.R dst) v
      (LTL.undef_regs (destroyed_by_load chunk addr) ls))
    {s' : LTL.State}
    (hmatch : match_states
      (.Block stack f sp (.Lload chunk addr args dst :: bb) ls m) s') :
    ∃ s₂', LTL.Step (tge tprog) s' E0 s₂' ∧
      match_states (.Block stack f sp bb ls' m) s₂' := by
  cases hmatch with
  | block _ _ _ _ _ _ tstack tls tm hstacks hls hmem =>
      obtain ⟨ta, haddr', hadd⟩ :=
        eval_addressing_lessdef (reglist_lessdef args hls) haddr
      obtain ⟨tv, hload', hv⟩ := Mem.loadv_extends hmem hload hadd
      have haddr'' : eval_addressing (tge tprog) sp addr
          (LTL.reglist tls args) = some ta := by
        rw [eval_addressing_preserved (ge prog) (tge tprog)
          (symbols_preserved prog tprog TRANSL)]
        exact haddr'
      let tls' := Locmap.set (.R dst) tv
        (LTL.undef_regs (destroyed_by_load chunk addr) tls)
      refine ⟨.Block tstack (Tunneling.tunnel_function f) sp
          (tunneled_block f bb) tls' tm, ?_, ?_⟩
      · simpa [tunneled_block, Tunneling.tunnel_block,
          Tunneling.tunnel_instr, tls'] using
          (LTL.Step.exec_Lload tstack (Tunneling.tunnel_function f) sp chunk
            addr args dst (tunneled_block f bb) tls tm ta tv tls'
            haddr'' hload' rfl)
      · subst ls'
        exact .block stack f sp bb _ m tstack tls' tm hstacks
          (locmap_set_lessdef (.R dst)
            (locmap_undef_regs_lessdef (destroyed_by_load chunk addr) hls) hv)
          hmem

omit TRANSL in
private theorem simulate_Lgetstack [ExternalCalls]
    {stack : List LTL.Stackframe} {f : LTL.Function} {sp : Val}
    {sl : slot} {ofs : Int} {ty : Typ} {dst : mreg} {bb : LTL.bblock}
    {ls : LTL.locset} {m : Mem} {ls' : LTL.locset}
    (hrs : ls' = Locmap.set (.R dst) (ls (.S sl ofs ty))
      (LTL.undef_regs (LTL.destroyed_by_getstack sl) ls))
    {s' : LTL.State}
    (hmatch : match_states
      (.Block stack f sp (.Lgetstack sl ofs ty dst :: bb) ls m) s') :
    ∃ s₂', LTL.Step (tge tprog) s' E0 s₂' ∧
      match_states (.Block stack f sp bb ls' m) s₂' := by
  cases hmatch with
  | block _ _ _ _ _ _ tstack tls tm hstacks hls hmem =>
      let tls' := Locmap.set (.R dst) (tls (.S sl ofs ty))
        (LTL.undef_regs (LTL.destroyed_by_getstack sl) tls)
      refine ⟨.Block tstack (Tunneling.tunnel_function f) sp
          (tunneled_block f bb) tls' tm, ?_, ?_⟩
      · simpa [tunneled_block, Tunneling.tunnel_block,
          Tunneling.tunnel_instr, tls'] using
          (LTL.Step.exec_Lgetstack tstack (Tunneling.tunnel_function f) sp sl
            ofs ty dst (tunneled_block f bb) tls tm tls' rfl)
      · subst ls'
        exact .block stack f sp bb _ m tstack tls' tm hstacks
          (locmap_set_lessdef (.R dst)
            (locmap_undef_regs_lessdef (LTL.destroyed_by_getstack sl) hls)
            (hls (.S sl ofs ty))) hmem

omit TRANSL in
private theorem simulate_Lsetstack [ExternalCalls]
    {stack : List LTL.Stackframe} {f : LTL.Function} {sp : Val}
    {src : mreg} {sl : slot} {ofs : Int} {ty : Typ} {bb : LTL.bblock}
    {ls : LTL.locset} {m : Mem} {ls' : LTL.locset}
    (hrs : ls' = Locmap.set (.S sl ofs ty) (ls (.R src))
      (LTL.undef_regs (destroyed_by_setstack ty) ls))
    {s' : LTL.State}
    (hmatch : match_states
      (.Block stack f sp (.Lsetstack src sl ofs ty :: bb) ls m) s') :
    ∃ s₂', LTL.Step (tge tprog) s' E0 s₂' ∧
      match_states (.Block stack f sp bb ls' m) s₂' := by
  cases hmatch with
  | block _ _ _ _ _ _ tstack tls tm hstacks hls hmem =>
      let tls' := Locmap.set (.S sl ofs ty) (tls (.R src))
        (LTL.undef_regs (destroyed_by_setstack ty) tls)
      refine ⟨.Block tstack (Tunneling.tunnel_function f) sp
          (tunneled_block f bb) tls' tm, ?_, ?_⟩
      · simpa [tunneled_block, Tunneling.tunnel_block,
          Tunneling.tunnel_instr, tls'] using
          (LTL.Step.exec_Lsetstack tstack (Tunneling.tunnel_function f) sp src
            sl ofs ty (tunneled_block f bb) tls tm tls' rfl)
      · subst ls'
        exact .block stack f sp bb _ m tstack tls' tm hstacks
          (locmap_set_lessdef (.S sl ofs ty)
            (locmap_undef_regs_lessdef (destroyed_by_setstack ty) hls)
            (hls (.R src))) hmem

private theorem simulate_Lstore [ExternalCalls]
    {stack : List LTL.Stackframe} {f : LTL.Function} {sp : Val}
    {chunk : MemoryChunk} {addr : Addressing} {args : List mreg}
    {src : mreg} {bb : LTL.bblock} {ls : LTL.locset} {m : Mem}
    {a : Val} {ls' : LTL.locset} {m' : Mem}
    (haddr : eval_addressing (ge prog) sp addr (LTL.reglist ls args) = some a)
    (hstore : Mem.storev chunk m a (ls (.R src)) = some m')
    (hrs : ls' = LTL.undef_regs (destroyed_by_store chunk addr) ls)
    {s' : LTL.State}
    (hmatch : match_states
      (.Block stack f sp (.Lstore chunk addr args src :: bb) ls m) s') :
    ∃ s₂', LTL.Step (tge tprog) s' E0 s₂' ∧
      match_states (.Block stack f sp bb ls' m') s₂' := by
  cases hmatch with
  | block _ _ _ _ _ _ tstack tls tm hstacks hls hmem =>
      obtain ⟨ta, haddr', hadd⟩ :=
        eval_addressing_lessdef (reglist_lessdef args hls) haddr
      obtain ⟨tm', hstore', hmem'⟩ :=
        Mem.storev_extends hmem hstore hadd (hls (.R src))
      have haddr'' : eval_addressing (tge tprog) sp addr
          (LTL.reglist tls args) = some ta := by
        rw [eval_addressing_preserved (ge prog) (tge tprog)
          (symbols_preserved prog tprog TRANSL)]
        exact haddr'
      let tls' := LTL.undef_regs (destroyed_by_store chunk addr) tls
      refine ⟨.Block tstack (Tunneling.tunnel_function f) sp
          (tunneled_block f bb) tls' tm', ?_, ?_⟩
      · simpa [tunneled_block, Tunneling.tunnel_block,
          Tunneling.tunnel_instr, tls'] using
          (LTL.Step.exec_Lstore tstack (Tunneling.tunnel_function f) sp chunk
            addr args src (tunneled_block f bb) tls tm ta tls' tm'
            haddr'' hstore' rfl)
      · subst ls'
        exact .block stack f sp bb _ m' tstack tls' tm' hstacks
          (locmap_undef_regs_lessdef (destroyed_by_store chunk addr) hls) hmem'

private theorem simulate_Lcall [ExternalCalls]
    {stack : List LTL.Stackframe} {f : LTL.Function} {sp : Val}
    {sig : Signature} {ros : Sum mreg Ident} {bb : LTL.bblock}
    {ls : LTL.locset} {m : Mem} {fd : LTL.fundef}
    (hfind : LTL.find_function (ge prog) ros ls = some fd)
    (hsig : LTL.funsig fd = sig) {s' : LTL.State}
    (hmatch : match_states
      (.Block stack f sp (.Lcall sig ros :: bb) ls m) s') :
    ∃ s₂', LTL.Step (tge tprog) s' E0 s₂' ∧
      match_states (.Callstate (.Stackframe f sp ls bb :: stack) fd ls m) s₂' := by
  cases hmatch with
  | block _ _ _ _ _ _ tstack tls tm hstacks hls hmem =>
      have hfind' := find_function_translated prog tprog TRANSL hls hfind
      refine ⟨.Callstate
          (.Stackframe (Tunneling.tunnel_function f) sp tls
            (tunneled_block f bb) :: tstack)
          (Tunneling.tunnel_fundef fd) tls tm, ?_, ?_⟩
      · simpa [tunneled_block, Tunneling.tunnel_block,
          Tunneling.tunnel_instr] using
          (LTL.Step.exec_Lcall tstack (Tunneling.tunnel_function f) sp sig ros
            (tunneled_block f bb) tls tm (Tunneling.tunnel_fundef fd)
            hfind' ((sig_preserved fd).trans hsig))
      · exact .call (.Stackframe f sp ls bb :: stack) fd ls m
          (.Stackframe (Tunneling.tunnel_function f) sp tls
            (tunneled_block f bb) :: tstack) tls tm
          (.cons (.intro f sp ls bb tls hls) hstacks) hls hmem

private theorem simulate_Ltailcall [ExternalCalls]
    {stack : List LTL.Stackframe} {f : LTL.Function} {stackBlock : Block}
    {sig : Signature} {ros : Sum mreg Ident} {bb : LTL.bblock}
    {ls : LTL.locset} {m : Mem} {fd : LTL.fundef}
    {ls' : LTL.locset} {m' : Mem}
    (hrs : ls' = LTL.return_regs (LTL.parent_locset stack) ls)
    (hfind : LTL.find_function (ge prog) ros ls' = some fd)
    (hsig : LTL.funsig fd = sig)
    (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m')
    {s' : LTL.State}
    (hmatch : match_states
      (.Block stack f (.Vptr stackBlock POfs.zero)
        (.Ltailcall sig ros :: bb) ls m) s') :
    ∃ s₂', LTL.Step (tge tprog) s' E0 s₂' ∧
      match_states (.Callstate stack fd ls' m') s₂' := by
  cases hmatch with
  | block _ _ _ _ _ _ tstack tls tm hstacks hls hmem =>
      obtain ⟨tm', hfree', hmem'⟩ := Mem.free_parallel_extends hmem hfree
      let tls' := LTL.return_regs (LTL.parent_locset tstack) tls
      have hls' : locmap_lessdef ls' tls' := by
        subst ls'
        exact return_regs_lessdef (match_parent_locset hstacks) hls
      have hfind' := find_function_translated prog tprog TRANSL hls' hfind
      refine ⟨.Callstate tstack (Tunneling.tunnel_fundef fd) tls' tm', ?_, ?_⟩
      · simpa [tunneled_block, Tunneling.tunnel_block,
          Tunneling.tunnel_instr, Tunneling.tunnel_function, tls'] using
          (LTL.Step.exec_Ltailcall tstack (Tunneling.tunnel_function f)
            stackBlock sig ros (tunneled_block f bb) tls tm
            (Tunneling.tunnel_fundef fd) tls' tm' rfl hfind'
            ((sig_preserved fd).trans hsig) hfree')
      · exact .call stack fd ls' m' tstack tls' tm' hstacks hls' hmem'

private theorem simulate_Lbuiltin [ExternalCalls]
    {stack : List LTL.Stackframe} {f : LTL.Function} {sp : Val}
    {ef : ExternalFunction} {args : List (BuiltinArg loc)}
    {res : BuiltinRes mreg} {bb : LTL.bblock} {ls : LTL.locset} {m : Mem}
    {vargs : List Val} {t : Trace} {vres : Val} {ls' : LTL.locset}
    {m' : Mem}
    (hargs : EvalBuiltinArgs (Genv.to_senv (ge prog)) (fun l => ls l)
      sp m args vargs)
    (hext : external_call ef (Genv.to_senv (ge prog)) vargs m t vres m')
    (hrs : ls' = Locmap.setres res vres
      (LTL.undef_regs (destroyed_by_builtin ef) ls))
    {s' : LTL.State}
    (hmatch : match_states
      (.Block stack f sp (.Lbuiltin ef args res :: bb) ls m) s') :
    ∃ s₂', LTL.Step (tge tprog) s' t s₂' ∧
      match_states (.Block stack f sp bb ls' m') s₂' := by
  cases hmatch with
  | block _ _ _ _ _ _ tstack tls tm hstacks hls hmem =>
      obtain ⟨tvargs, hargs', hargsld⟩ :=
        eval_builtin_args_lessdef hls hmem hargs
      obtain ⟨tvres, tm', hext', hvres, hmem', _⟩ :=
        external_call_mem_extends ef (Genv.to_senv (ge prog)) vargs m t vres
          m' tm tvargs hext hmem hargsld
      have hargs'' : EvalBuiltinArgs (Genv.to_senv (tge tprog))
          (fun l => tls l) sp tm args tvargs :=
        eval_builtin_args_preserved (symbols_preserved prog tprog TRANSL) hargs'
      have hext'' : external_call ef (Genv.to_senv (tge tprog))
          tvargs tm t tvres tm' :=
        external_call_symbols_preserved ef _ _ _ _ _ _ _
          (senv_preserved prog tprog TRANSL) hext'
      let tls' := Locmap.setres res tvres
        (LTL.undef_regs (destroyed_by_builtin ef) tls)
      refine ⟨.Block tstack (Tunneling.tunnel_function f) sp
          (tunneled_block f bb) tls' tm', ?_, ?_⟩
      · simpa [tunneled_block, Tunneling.tunnel_block,
          Tunneling.tunnel_instr, tls'] using
          (LTL.Step.exec_Lbuiltin tstack (Tunneling.tunnel_function f) sp ef
            args res (tunneled_block f bb) tls tm tvargs t tvres tls' tm'
            hargs'' hext'' rfl)
      · subst ls'
        exact .block stack f sp bb _ m' tstack tls' tm' hstacks
          (locmap_setres_lessdef res
            (locmap_undef_regs_lessdef (destroyed_by_builtin ef) hls) hvres)
          hmem'

omit TRANSL in
private theorem simulate_Lbranch [ExternalCalls]
    {stack : List LTL.Stackframe} {f : LTL.Function} {sp : Val}
    {pc : LTL.node} {bb : LTL.bblock} {ls : LTL.locset} {m : Mem}
    {s' : LTL.State}
    (hmatch : match_states (.Block stack f sp (.Lbranch pc :: bb) ls m) s') :
    (∃ s₂', LTL.Step (tge tprog) s' E0 s₂' ∧
      match_states (.State stack f sp pc ls m) s₂') ∨
    (measure (.State stack f sp pc ls m) <
        measure (.Block stack f sp (.Lbranch pc :: bb) ls m) ∧
      E0 = E0 ∧ match_states (.State stack f sp pc ls m) s') := by
  cases hmatch with
  | block _ _ _ _ _ _ tstack tls tm hstacks hls hmem =>
      apply Or.inl
      refine ⟨.State tstack (Tunneling.tunnel_function f) sp
        (branch_target f pc) tls tm, ?_, ?_⟩
      · simpa [tunneled_block, Tunneling.tunnel_block,
          Tunneling.tunnel_instr, branch_target] using
          (LTL.Step.exec_Lbranch tstack (Tunneling.tunnel_function f) sp
            (branch_target f pc) (tunneled_block f bb) tls tm)
      · exact .state stack f sp pc ls m tstack tls tm hstacks hls hmem
  | interm_branch _ _ _ _ _ _ _ tstack tls tm hstacks hls hmem =>
      exact Or.inr ⟨by simp [measure], rfl,
        .state stack f sp pc ls m tstack tls tm hstacks hls hmem⟩

omit TRANSL in
private theorem simulate_Lcond [ExternalCalls]
    {stack : List LTL.Stackframe} {f : LTL.Function} {sp : Val}
    {cond : Condition} {args : List mreg} {pc₁ pc₂ : LTL.node}
    {bb : LTL.bblock} {ls : LTL.locset} {m : Mem} {b : Bool}
    {pc : LTL.node} {ls' : LTL.locset}
    (heval : eval_condition cond (LTL.reglist ls args) m = some b)
    (hpc : pc = if b then pc₁ else pc₂)
    (hrs : ls' = LTL.undef_regs (destroyed_by_cond cond) ls)
    {s' : LTL.State}
    (hmatch : match_states
      (.Block stack f sp (.Lcond cond args pc₁ pc₂ :: bb) ls m) s') :
    (∃ s₂', LTL.Step (tge tprog) s' E0 s₂' ∧
      match_states (.State stack f sp pc ls' m) s₂') ∨
    (measure (.State stack f sp pc ls' m) <
        measure (.Block stack f sp (.Lcond cond args pc₁ pc₂ :: bb) ls m) ∧
      E0 = E0 ∧ match_states (.State stack f sp pc ls' m) s') := by
  cases hmatch with
  | block _ _ _ _ _ _ tstack tls tm hstacks hls hmem =>
      let tpc₁ := branch_target f pc₁
      let tpc₂ := branch_target f pc₂
      by_cases hsame : tpc₁ = tpc₂
      · have hsame' : branch_target f pc₁ = branch_target f pc₂ := by
          simpa [tpc₁, tpc₂] using hsame
        have hrepr : UF.repr (Tunneling.record_gotos f) pc₁ =
            UF.repr (Tunneling.record_gotos f) pc₂ := hsame'
        have htunnel : Tunneling.tunnel_instr (Tunneling.record_gotos f)
            (.Lcond cond args pc₁ pc₂) = .Lbranch tpc₁ := by
          simp [Tunneling.tunnel_instr, tpc₁, branch_target, hrepr]
        apply Or.inl
        cases b with
        | false =>
            simp only [Bool.false_eq_true, if_false] at hpc
            subst pc
            subst ls'
            refine ⟨.State tstack (Tunneling.tunnel_function f) sp
              tpc₁ tls tm, ?_, ?_⟩
            · simpa [tunneled_block, Tunneling.tunnel_block, htunnel] using
                (LTL.Step.exec_Lbranch tstack (Tunneling.tunnel_function f) sp
                  tpc₁ (tunneled_block f bb) tls tm)
            · simpa [tpc₁, tpc₂, hsame'] using
                (match_states.state stack f sp pc₂ _ m tstack tls tm hstacks
                  (locmap_undef_regs_lessdef_1 (destroyed_by_cond cond) hls)
                  hmem)
        | true =>
            simp only [if_true] at hpc
            subst pc
            subst ls'
            refine ⟨.State tstack (Tunneling.tunnel_function f) sp
              tpc₁ tls tm, ?_, ?_⟩
            · simpa [tunneled_block, Tunneling.tunnel_block, htunnel] using
                (LTL.Step.exec_Lbranch tstack (Tunneling.tunnel_function f) sp
                  tpc₁ (tunneled_block f bb) tls tm)
            · exact .state stack f sp pc₁ _ m tstack tls tm hstacks
                (locmap_undef_regs_lessdef_1 (destroyed_by_cond cond) hls) hmem
      · have hsame' : branch_target f pc₁ ≠ branch_target f pc₂ := by
          simpa [tpc₁, tpc₂] using hsame
        have hrepr : UF.repr (Tunneling.record_gotos f) pc₁ ≠
            UF.repr (Tunneling.record_gotos f) pc₂ := hsame'
        have htunnel : Tunneling.tunnel_instr (Tunneling.record_gotos f)
            (.Lcond cond args pc₁ pc₂) =
              .Lcond cond args tpc₁ tpc₂ := by
          simp [Tunneling.tunnel_instr, tpc₁, tpc₂, branch_target, hrepr]
        have heval' : eval_condition cond (LTL.reglist tls args) tm = some b :=
          eval_condition_lessdef (reglist_lessdef args hls) hmem heval
        apply Or.inl
        let tls' := LTL.undef_regs (destroyed_by_cond cond) tls
        cases b with
        | false =>
            simp only [Bool.false_eq_true, if_false] at hpc
            subst pc
            subst ls'
            refine ⟨.State tstack (Tunneling.tunnel_function f) sp
              tpc₂ tls' tm, ?_, ?_⟩
            · simpa [tunneled_block, Tunneling.tunnel_block, htunnel, tls'] using
                (LTL.Step.exec_Lcond tstack (Tunneling.tunnel_function f) sp
                  cond args tpc₁ tpc₂ (tunneled_block f bb) tls false
                  tpc₂ tls' tm heval' rfl rfl)
            · exact .state stack f sp pc₂ _ m tstack tls' tm hstacks
                (locmap_undef_regs_lessdef (destroyed_by_cond cond) hls) hmem
        | true =>
            simp only [if_true] at hpc
            subst pc
            subst ls'
            refine ⟨.State tstack (Tunneling.tunnel_function f) sp
              tpc₁ tls' tm, ?_, ?_⟩
            · simpa [tunneled_block, Tunneling.tunnel_block, htunnel, tls'] using
                (LTL.Step.exec_Lcond tstack (Tunneling.tunnel_function f) sp
                  cond args tpc₁ tpc₂ (tunneled_block f bb) tls true
                  tpc₁ tls' tm heval' rfl rfl)
            · exact .state stack f sp pc₁ _ m tstack tls' tm hstacks
                (locmap_undef_regs_lessdef (destroyed_by_cond cond) hls) hmem
  | interm_cond _ _ _ _ _ _ _ _ _ _ tstack tls tm hstacks hls hmem hsame =>
      subst ls'
      cases b with
      | false =>
          simp only [Bool.false_eq_true, if_false] at hpc
          subst pc
          apply Or.inr
          refine ⟨?_, rfl, ?_⟩
          · simp only [measure]
            omega
          · simpa [hsame] using
              (match_states.state stack f sp pc₂ _ m tstack tls tm hstacks
                (locmap_undef_regs_lessdef_1 (destroyed_by_cond cond) hls) hmem)
      | true =>
          simp only [if_true] at hpc
          subst pc
          apply Or.inr
          refine ⟨?_, rfl, ?_⟩
          · simp only [measure]
            omega
          · exact .state stack f sp pc₁ _ m tstack tls tm hstacks
              (locmap_undef_regs_lessdef_1 (destroyed_by_cond cond) hls) hmem

omit TRANSL in
private theorem simulate_Ljumptable [ExternalCalls]
    {stack : List LTL.Stackframe} {f : LTL.Function} {sp : Val}
    {arg : mreg} {table : List LTL.node} {bb : LTL.bblock}
    {ls : LTL.locset} {m : Mem} {n : Int32} {pc : LTL.node}
    {ls' : LTL.locset} (harg : ls (.R arg) = .Vint n)
    (hnth : list_nth_z table (I32.unsigned n) = some pc)
    (hrs : ls' = LTL.undef_regs destroyed_by_jumptable ls)
    {s' : LTL.State}
    (hmatch : match_states
      (.Block stack f sp (.Ljumptable arg table :: bb) ls m) s') :
    ∃ s₂', LTL.Step (tge tprog) s' E0 s₂' ∧
      match_states (.State stack f sp pc ls' m) s₂' := by
  cases hmatch with
  | block _ _ _ _ _ _ tstack tls tm hstacks hls hmem =>
      have heq : ls (.R arg) = tls (.R arg) :=
        lessdef_eq_of_ne_undef (by rw [harg]; simp) (hls (.R arg))
      have harg' : tls (.R arg) = .Vint n := by rw [← heq, harg]
      have hnth' : list_nth_z
          (table.map (UF.repr (Tunneling.record_gotos f)))
          (I32.unsigned n) =
            some (UF.repr (Tunneling.record_gotos f) pc) := by
        rw [list_nth_z_map, hnth]
        rfl
      let tls' := LTL.undef_regs destroyed_by_jumptable tls
      refine ⟨.State tstack (Tunneling.tunnel_function f) sp
        (branch_target f pc) tls' tm, ?_, ?_⟩
      · simpa [tunneled_block, Tunneling.tunnel_block,
          Tunneling.tunnel_instr, branch_target, tls'] using
          (LTL.Step.exec_Ljumptable tstack (Tunneling.tunnel_function f) sp arg
            (table.map (UF.repr (Tunneling.record_gotos f)))
            (tunneled_block f bb) tls tm n
            (UF.repr (Tunneling.record_gotos f) pc) tls' harg' hnth' rfl)
      · subst ls'
        exact .state stack f sp pc _ m tstack tls' tm hstacks
          (locmap_undef_regs_lessdef destroyed_by_jumptable hls) hmem

omit TRANSL in
private theorem simulate_Lreturn [ExternalCalls]
    {stack : List LTL.Stackframe} {f : LTL.Function} {stackBlock : Block}
    {bb : LTL.bblock} {ls : LTL.locset} {m m' : Mem}
    (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m')
    {s' : LTL.State}
    (hmatch : match_states
      (.Block stack f (.Vptr stackBlock POfs.zero) (.Lreturn :: bb) ls m) s') :
    ∃ s₂', LTL.Step (tge tprog) s' E0 s₂' ∧
      match_states
        (.Returnstate stack (LTL.return_regs (LTL.parent_locset stack) ls) m')
        s₂' := by
  cases hmatch with
  | block _ _ _ _ _ _ tstack tls tm hstacks hls hmem =>
      obtain ⟨tm', hfree', hmem'⟩ := Mem.free_parallel_extends hmem hfree
      let tls' := LTL.return_regs (LTL.parent_locset tstack) tls
      refine ⟨.Returnstate tstack tls' tm', ?_, ?_⟩
      · simpa [tunneled_block, Tunneling.tunnel_block,
          Tunneling.tunnel_instr, Tunneling.tunnel_function, tls'] using
          (LTL.Step.exec_Lreturn tstack (Tunneling.tunnel_function f)
            stackBlock (tunneled_block f bb) tls tm tm' hfree')
      · exact .return stack _ m' tstack tls' tm' hstacks
          (return_regs_lessdef (match_parent_locset hstacks) hls) hmem'

omit TRANSL in
private theorem simulate_function_internal [ExternalCalls]
    {stack : List LTL.Stackframe} {f : LTL.Function} {ls : LTL.locset}
    {m m' : Mem} {stackBlock : Block} {ls' : LTL.locset}
    (halloc : Mem.alloc m 0 f.fn_stacksize = (m', stackBlock))
    (hrs : ls' = LTL.undef_regs destroyed_at_function_entry (LTL.call_regs ls))
    {s' : LTL.State}
    (hmatch : match_states (.Callstate stack (.Internal f) ls m) s') :
    ∃ s₂', LTL.Step (tge tprog) s' E0 s₂' ∧
      match_states
        (.State stack f (.Vptr stackBlock POfs.zero) f.fn_entrypoint ls' m')
        s₂' := by
  cases hmatch with
  | call _ _ _ _ tstack tls tm hstacks hls hmem =>
      obtain ⟨tm', halloc', hmem'⟩ :=
        Mem.alloc_extends hmem halloc (Int.le_refl 0) (Int.le_refl _)
      let tls' := LTL.undef_regs destroyed_at_function_entry (LTL.call_regs tls)
      refine ⟨.State tstack (Tunneling.tunnel_function f)
        (.Vptr stackBlock POfs.zero)
        (branch_target f f.fn_entrypoint) tls' tm', ?_, ?_⟩
      · simpa [Tunneling.tunnel_fundef, LCC.transf_fundef,
          Tunneling.tunnel_function, branch_target, tls'] using
          (LTL.Step.exec_function_internal tstack (Tunneling.tunnel_function f)
            tls tm tm' stackBlock tls' halloc' rfl)
      · subst ls'
        exact .state stack f (.Vptr stackBlock POfs.zero) f.fn_entrypoint _ m'
          tstack tls' tm' hstacks
          (locmap_undef_regs_lessdef destroyed_at_function_entry
            (call_regs_lessdef hls)) hmem'

private theorem simulate_function_external [ExternalCalls]
    {stack : List LTL.Stackframe} {ef : ExternalFunction}
    {t : Trace} {args : List Val} {result : Val} {ls : LTL.locset}
    {m : Mem} {ls' : LTL.locset} {m' : Mem}
    (hargs : args = (loc_arguments (ef_sig ef)).map
      (fun p => Locmap.getpair p ls))
    (hext : external_call ef (Genv.to_senv (ge prog)) args m t result m')
    (hrs : ls' = Locmap.setpair (loc_result (ef_sig ef)) result
      (LTL.undef_caller_save_regs ls))
    {s' : LTL.State}
    (hmatch : match_states (.Callstate stack (.External ef) ls m) s') :
    ∃ s₂', LTL.Step (tge tprog) s' t s₂' ∧
      match_states (.Returnstate stack ls' m') s₂' := by
  cases hmatch with
  | call _ _ _ _ tstack tls tm hstacks hls hmem =>
      let targs := (loc_arguments (ef_sig ef)).map
        (fun p => Locmap.getpair p tls)
      have hargsld : Val.lessdef_list args targs := by
        subst args
        exact locmap_getpairs_lessdef (loc_arguments (ef_sig ef)) hls
      obtain ⟨tresult, tm', hext', hresult, hmem', _⟩ :=
        external_call_mem_extends ef (Genv.to_senv (ge prog)) args m t result
          m' tm targs hext hmem hargsld
      have hext'' : external_call ef (Genv.to_senv (tge tprog))
          targs tm t tresult tm' :=
        external_call_symbols_preserved ef _ _ _ _ _ _ _
          (senv_preserved prog tprog TRANSL) hext'
      let tls' := Locmap.setpair (loc_result (ef_sig ef)) tresult
        (LTL.undef_caller_save_regs tls)
      refine ⟨.Returnstate tstack tls' tm', ?_, ?_⟩
      · simpa [Tunneling.tunnel_fundef, LCC.transf_fundef, targs, tls'] using
          (LTL.Step.exec_function_external tstack ef t targs tresult tls tm tls'
            tm' rfl hext'' rfl)
      · subst ls'
        exact .return stack _ m' tstack tls' tm' hstacks
          (locmap_setpair_lessdef (loc_result (ef_sig ef))
            (locmap_undef_caller_save_regs_lessdef hls) hresult) hmem'

omit TRANSL in
private theorem simulate_return [ExternalCalls]
    {f : LTL.Function} {sp : Val} {ls₀ : LTL.locset} {bb : LTL.bblock}
    {stack : List LTL.Stackframe} {ls : LTL.locset} {m : Mem}
    {s' : LTL.State}
    (hmatch : match_states
      (.Returnstate (.Stackframe f sp ls₀ bb :: stack) ls m) s') :
    ∃ s₂', LTL.Step (tge tprog) s' E0 s₂' ∧
      match_states (.Block stack f sp bb ls m) s₂' := by
  cases hmatch with
  | «return» _ _ _ tstack tls tm hstacks hls hmem =>
      cases hstacks with
      | @cons _ tframe _ tstack hframe hstacks =>
          cases hframe with
          | intro _ _ tls₀ _ ttls₀ hls₀ =>
              refine ⟨.Block tstack (Tunneling.tunnel_function f) sp
                (tunneled_block f bb) tls tm, ?_, ?_⟩
              · exact LTL.Step.exec_return (Tunneling.tunnel_function f)
                  sp ttls₀ (tunneled_block f bb) tstack tls tm
              · exact .block stack f sp bb ls m tstack tls tm hstacks hls hmem

/-- `Tunnelingproof.tunnel_step_correct`. -/
theorem tunnel_step_correct [ExternalCalls] {st₁ st₂ : LTL.State}
    {t : Trace} (hstep : LTL.Step (ge prog) st₁ t st₂) :
    ∀ st₁', match_states st₁ st₁' →
      (∃ st₂', LTL.Step (tge tprog) st₁' t st₂' ∧
        match_states st₂ st₂') ∨
      (measure st₂ < measure st₁ ∧ t = E0 ∧
        match_states st₂ st₁') := by
  cases hstep with
  | exec_start_block stack f sp pc ls m bb hcode =>
      intro s' hmatch
      exact simulate_start_block tprog hcode hmatch
  | exec_Lop stack f sp op args res bb ls m v ls' heval hrs =>
      intro s' hmatch
      exact Or.inl (simulate_Lop prog tprog TRANSL heval hrs hmatch)
  | exec_Lload stack f sp chunk addr args dst bb ls m a v ls'
      haddr hload hrs =>
      intro s' hmatch
      exact Or.inl (simulate_Lload prog tprog TRANSL haddr hload hrs hmatch)
  | exec_Lgetstack stack f sp sl ofs ty dst bb ls m ls' hrs =>
      intro s' hmatch
      exact Or.inl (simulate_Lgetstack tprog hrs hmatch)
  | exec_Lsetstack stack f sp src sl ofs ty bb ls m ls' hrs =>
      intro s' hmatch
      exact Or.inl (simulate_Lsetstack tprog hrs hmatch)
  | exec_Lstore stack f sp chunk addr args src bb ls m a ls' m'
      haddr hstore hrs =>
      intro s' hmatch
      exact Or.inl (simulate_Lstore prog tprog TRANSL haddr hstore hrs hmatch)
  | exec_Lcall stack f sp sig ros bb ls m fd hfind hsig =>
      intro s' hmatch
      exact Or.inl (simulate_Lcall prog tprog TRANSL hfind hsig hmatch)
  | exec_Ltailcall stack f stackBlock sig ros bb ls m fd ls' m'
      hrs hfind hsig hfree =>
      intro s' hmatch
      exact Or.inl
        (simulate_Ltailcall prog tprog TRANSL hrs hfind hsig hfree hmatch)
  | exec_Lbuiltin stack f sp ef args res bb ls m vargs trace vres ls' m'
      hargs hext hrs =>
      intro s' hmatch
      exact Or.inl
        (simulate_Lbuiltin prog tprog TRANSL hargs hext hrs hmatch)
  | exec_Lbranch stack f sp pc bb ls m =>
      intro s' hmatch
      exact simulate_Lbranch tprog hmatch
  | exec_Lcond stack f sp cond args pc₁ pc₂ bb ls b pc ls' m
      heval hpc hrs =>
      intro s' hmatch
      exact simulate_Lcond tprog heval hpc hrs hmatch
  | exec_Ljumptable stack f sp arg table bb ls m n pc ls' harg hnth hrs =>
      intro s' hmatch
      exact Or.inl
        (simulate_Ljumptable tprog harg hnth hrs hmatch)
  | exec_Lreturn stack f stackBlock bb ls m m' hfree =>
      intro s' hmatch
      exact Or.inl (simulate_Lreturn tprog hfree hmatch)
  | exec_function_internal stack f ls m m' stackBlock ls' halloc hrs =>
      intro s' hmatch
      exact Or.inl
        (simulate_function_internal tprog halloc hrs hmatch)
  | exec_function_external stack ef trace args result ls m ls' m'
      hargs hext hrs =>
      intro s' hmatch
      exact Or.inl
        (simulate_function_external prog tprog TRANSL hargs hext hrs hmatch)
  | exec_return f sp ls₀ bb stack ls m =>
      intro s' hmatch
      exact Or.inl (simulate_return tprog hmatch)

/-- `Tunnelingproof.transf_initial_states`. -/
theorem transf_initial_states {st₁ : LTL.State}
    (hinit : LTL.InitialState prog st₁) :
    ∃ st₂, LTL.InitialState tprog st₂ ∧ match_states st₁ st₂ := by
  cases hinit with
  | initial_state_intro b f m₀ hmem hsymbol hfun hsig =>
      refine ⟨.Callstate [] (Tunneling.tunnel_fundef f)
        (Locmap.init .Vundef) m₀, ?_, ?_⟩
      · apply LTL.InitialState.initial_state_intro b
          (Tunneling.tunnel_fundef f) m₀
        · exact Genv.init_mem_transf Tunneling.tunnel_fundef TRANSL hmem
        · rw [match_program_main TRANSL,
            symbols_preserved prog tprog TRANSL]
          exact hsymbol
        · exact function_ptr_translated prog tprog TRANSL hfun
        · exact (sig_preserved f).trans hsig
      · exact .call [] f (Locmap.init .Vundef) m₀ []
          (Locmap.init .Vundef) m₀ .nil (fun _ => .lessdef_refl _)
          (Mem.extends_refl m₀)

omit TRANSL in
/-- `Tunnelingproof.transf_final_states`. -/
theorem transf_final_states {st₁ st₂ : LTL.State} {r : Int32}
    (hmatch : match_states st₁ st₂)
    (hfinal : LTL.FinalState st₁ r) : LTL.FinalState st₂ r := by
  cases hfinal with
  | final_state_intro ls m result hresult =>
      cases hmatch with
      | «return» _ _ _ tstack tls tm hstacks hls hmem =>
          cases hstacks
          let p := map_rpair Loc.R (loc_result signature_main)
          have hval := locmap_getpair_lessdef p hls
          change Locmap.getpair p ls = .Vint r at hresult
          rw [hresult] at hval
          have heq : Locmap.getpair p tls = .Vint r := by
            exact (lessdef_eq_of_ne_undef (by simp) hval).symm
          exact .final_state_intro tls tm r heq

/-- `Tunnelingproof.transf_program_correct`. -/
theorem transf_program_correct [ExternalCalls] :
    Smallstep.ForwardSimulation (LTL.semantics prog) (LTL.semantics tprog) := by
  apply Smallstep.forward_simulation_opt
    (senv_preserved prog tprog TRANSL).2.1 match_states
    (fun _ hinit => transf_initial_states prog tprog TRANSL hinit)
    (fun _ _ _ hmatch hfinal => transf_final_states hmatch hfinal)
    measure
  intro st₁ trace st₂ hstep tst₁ hmatch
  exact tunnel_step_correct prog tprog TRANSL hstep tst₁ hmatch

end Preservation
end Tunnelingproof
end LCC
