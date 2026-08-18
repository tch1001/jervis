/-
  LCC — Lean C Compiler
  Port of CompCert `common/Smallstep.v`.

  This slice contains the generic finite transition closures used by every
  language semantics and simulation proof.
-/
import LCC.Common.Events

namespace LCC

namespace Smallstep

universe u v

variable {G : Type u} {S : Type v}
variable (step : G → S → Trace → S → Prop)

/-- `Smallstep.nostep`: a stuck state has no outgoing transition. -/
def nostep (ge : G) (s : S) : Prop := ∀ t s', ¬ step ge s t s'

/-- `Smallstep.star`: reflexive transitive closure, accumulating traces. -/
inductive Star (ge : G) : S → Trace → S → Prop where
  | refl (s : S) : Star ge s E0 s
  | step {s₁ s₂ s₃ : S} {t₁ t₂ t : Trace} :
      step ge s₁ t₁ s₂ → Star ge s₂ t₂ s₃ → t = t₁ ** t₂ →
      Star ge s₁ t s₃

/-- `Smallstep.star_one`. -/
theorem star_one {ge : G} {s₁ s₂ : S} {t : Trace} (h : step ge s₁ t s₂) :
    Star step ge s₁ t s₂ := by
  exact .step h (.refl s₂) (E0_right t).symm

/-- `Smallstep.star_two`. -/
theorem star_two {ge : G} {s₁ s₂ s₃ : S} {t₁ t₂ t : Trace}
    (h₁ : step ge s₁ t₁ s₂) (h₂ : step ge s₂ t₂ s₃)
    (ht : t = t₁ ** t₂) : Star step ge s₁ t s₃ := by
  exact .step h₁ (star_one step h₂) ht

/-- `Smallstep.star_three`. -/
theorem star_three {ge : G} {s₁ s₂ s₃ s₄ : S} {t₁ t₂ t₃ t : Trace}
    (h₁ : step ge s₁ t₁ s₂) (h₂ : step ge s₂ t₂ s₃)
    (h₃ : step ge s₃ t₃ s₄) (ht : t = t₁ ** t₂ ** t₃) :
    Star step ge s₁ t s₄ := by
  exact .step h₁ (star_two step h₂ h₃ rfl) ht

/-- `Smallstep.star_four`. -/
theorem star_four {ge : G} {s₁ s₂ s₃ s₄ s₅ : S}
    {t₁ t₂ t₃ t₄ t : Trace}
    (h₁ : step ge s₁ t₁ s₂) (h₂ : step ge s₂ t₂ s₃)
    (h₃ : step ge s₃ t₃ s₄) (h₄ : step ge s₄ t₄ s₅)
    (ht : t = t₁ ** t₂ ** t₃ ** t₄) : Star step ge s₁ t s₅ := by
  exact .step h₁ (star_three step h₂ h₃ h₄ rfl) ht

/-- `Smallstep.star_trans`. -/
theorem star_trans {ge : G} {s₁ s₂ s₃ : S} {t₁ t₂ t : Trace}
    (h₁ : Star step ge s₁ t₁ s₂) (h₂ : Star step ge s₂ t₂ s₃)
    (ht : t = t₁ ** t₂) : Star step ge s₁ t s₃ := by
  induction h₁ generalizing t with
  | refl => simpa using ht ▸ h₂
  | step hs hstar heq ih =>
    subst heq
    apply Star.step hs (ih h₂ rfl)
    simpa [Eapp_assoc] using ht

/-- `Smallstep.star_left`: prepend one step to a finite execution. -/
theorem star_left {ge : G} {s₁ s₂ s₃ : S} {t₁ t₂ t : Trace}
    (h₁ : step ge s₁ t₁ s₂) (h₂ : Star step ge s₂ t₂ s₃)
    (ht : t = t₁ ** t₂) : Star step ge s₁ t s₃ :=
  .step h₁ h₂ ht

/-- `Smallstep.star_right`. -/
theorem star_right {ge : G} {s₁ s₂ s₃ : S} {t₁ t₂ t : Trace}
    (h₁ : Star step ge s₁ t₁ s₂) (h₂ : step ge s₂ t₂ s₃)
    (ht : t = t₁ ** t₂) : Star step ge s₁ t s₃ :=
  star_trans step h₁ (star_one step h₂) ht

/-- `Smallstep.star_E0_ind`. -/
theorem star_E0_ind {ge : G} (P : S → S → Prop)
    (base : ∀ s, P s s)
    (next : ∀ s₁ s₂ s₃, step ge s₁ E0 s₂ → P s₂ s₃ → P s₁ s₃)
    {s₁ s₂ : S} (h : Star step ge s₁ E0 s₂) : P s₁ s₂ := by
  generalize heq : (E0 : Trace) = t at h
  induction h with
  | refl => exact base _
  | step hs hstar heq ih =>
    subst heq
    have hz := Eapp_E0_inv heq.symm
    rw [hz.1] at hs
    exact next _ _ _ hs (ih hz.2.symm)

/-- `Smallstep.plus`: nonempty transitive closure. -/
inductive Plus (ge : G) : S → Trace → S → Prop where
  | left {s₁ s₂ s₃ : S} {t₁ t₂ t : Trace} :
      step ge s₁ t₁ s₂ → Star step ge s₂ t₂ s₃ → t = t₁ ** t₂ →
      Plus ge s₁ t s₃

/-- `Smallstep.plus_one`. -/
theorem plus_one {ge : G} {s₁ s₂ : S} {t : Trace} (h : step ge s₁ t s₂) :
    Plus step ge s₁ t s₂ := by
  exact .left h (.refl s₂) (E0_right t).symm

/-- `Smallstep.plus_two`. -/
theorem plus_two {ge : G} {s₁ s₂ s₃ : S} {t₁ t₂ t : Trace}
    (h₁ : step ge s₁ t₁ s₂) (h₂ : step ge s₂ t₂ s₃)
    (ht : t = t₁ ** t₂) : Plus step ge s₁ t s₃ := by
  exact .left h₁ (star_one step h₂) ht

/-- `Smallstep.plus_three`. -/
theorem plus_three {ge : G} {s₁ s₂ s₃ s₄ : S} {t₁ t₂ t₃ t : Trace}
    (h₁ : step ge s₁ t₁ s₂) (h₂ : step ge s₂ t₂ s₃)
    (h₃ : step ge s₃ t₃ s₄) (ht : t = t₁ ** t₂ ** t₃) :
    Plus step ge s₁ t s₄ := by
  exact .left h₁ (star_two step h₂ h₃ rfl) ht

/-- `Smallstep.plus_four`. -/
theorem plus_four {ge : G} {s₁ s₂ s₃ s₄ s₅ : S}
    {t₁ t₂ t₃ t₄ t : Trace}
    (h₁ : step ge s₁ t₁ s₂) (h₂ : step ge s₂ t₂ s₃)
    (h₃ : step ge s₃ t₃ s₄) (h₄ : step ge s₄ t₄ s₅)
    (ht : t = t₁ ** t₂ ** t₃ ** t₄) : Plus step ge s₁ t s₅ := by
  exact .left h₁ (star_three step h₂ h₃ h₄ rfl) ht

/-- `Smallstep.plus_star`. -/
theorem plus_star {ge : G} {s₁ s₂ : S} {t : Trace}
    (h : Plus step ge s₁ t s₂) : Star step ge s₁ t s₂ := by
  cases h with
  | left hs hstar ht => exact .step hs hstar ht

/-- `Smallstep.plus_right`. -/
theorem plus_right {ge : G} {s₁ s₂ s₃ : S} {t₁ t₂ t : Trace}
    (h₁ : Star step ge s₁ t₁ s₂) (h₂ : step ge s₂ t₂ s₃)
    (ht : t = t₁ ** t₂) : Plus step ge s₁ t s₃ := by
  induction h₁ generalizing t with
  | refl => simpa using ht ▸ plus_one step h₂
  | step hs hstar heq _ =>
    subst heq
    exact .left hs (star_right step hstar h₂ rfl) (by simpa [Eapp_assoc] using ht)

/-- `Smallstep.plus_left'`. -/
theorem plus_left' {ge : G} {s₁ s₂ s₃ : S} {t₁ t₂ t : Trace}
    (h₁ : step ge s₁ t₁ s₂) (h₂ : Plus step ge s₂ t₂ s₃)
    (ht : t = t₁ ** t₂) : Plus step ge s₁ t s₃ :=
  .left h₁ (plus_star step h₂) ht

/-- `Smallstep.plus_right'`. -/
theorem plus_right' {ge : G} {s₁ s₂ s₃ : S} {t₁ t₂ t : Trace}
    (h₁ : Plus step ge s₁ t₁ s₂) (h₂ : step ge s₂ t₂ s₃)
    (ht : t = t₁ ** t₂) : Plus step ge s₁ t s₃ :=
  plus_right step (plus_star step h₁) h₂ ht

/-- `Smallstep.plus_star_trans`. -/
theorem plus_star_trans {ge : G} {s₁ s₂ s₃ : S} {t₁ t₂ t : Trace}
    (h₁ : Plus step ge s₁ t₁ s₂) (h₂ : Star step ge s₂ t₂ s₃)
    (ht : t = t₁ ** t₂) : Plus step ge s₁ t s₃ := by
  cases h₁ with
  | left hs hstar heq =>
    subst heq
    exact .left hs (star_trans step hstar h₂ rfl) (by simpa [Eapp_assoc] using ht)

/-- `Smallstep.star_plus_trans`. -/
theorem star_plus_trans {ge : G} {s₁ s₂ s₃ : S} {t₁ t₂ t : Trace}
    (h₁ : Star step ge s₁ t₁ s₂) (h₂ : Plus step ge s₂ t₂ s₃)
    (ht : t = t₁ ** t₂) : Plus step ge s₁ t s₃ := by
  induction h₁ generalizing t with
  | refl => simpa using ht ▸ h₂
  | step hs hstar heq ih =>
    subst heq
    exact .left hs (star_trans step hstar (plus_star step h₂) rfl)
      (by simpa [Eapp_assoc] using ht)

/-- `Smallstep.plus_trans`. -/
theorem plus_trans {ge : G} {s₁ s₂ s₃ : S} {t₁ t₂ t : Trace}
    (h₁ : Plus step ge s₁ t₁ s₂) (h₂ : Plus step ge s₂ t₂ s₃)
    (ht : t = t₁ ** t₂) : Plus step ge s₁ t s₃ :=
  plus_star_trans step h₁ (plus_star step h₂) ht

/-- `Smallstep.plus_inv`: expose the first transition of a nonempty run. -/
theorem plus_inv {ge : G} {s₁ s₂ : S} {t : Trace}
    (h : Plus step ge s₁ t s₂) :
    step ge s₁ t s₂ ∨
      ∃ s' t₁ t₂, step ge s₁ t₁ s' ∧ Plus step ge s' t₂ s₂ ∧ t = t₁ ** t₂ := by
  cases h with
  | left hs hstar ht =>
    cases hstar with
    | refl =>
      left
      rw [E0_right] at ht
      subst t
      exact hs
    | step hs₂ htail ht₂ =>
      right
      exact ⟨_, _, _, hs, .left hs₂ htail ht₂,
        by subst ht₂; simpa [Eapp_assoc] using ht⟩

/-- `Smallstep.plus_ind2`: induction over a nonempty execution from its
    first transition. -/
theorem plus_ind2 {ge : G} (P : S → Trace → S → Prop)
    (base : ∀ s₁ t s₂, step ge s₁ t s₂ → P s₁ t s₂)
    (next : ∀ s₁ t₁ s₂ t₂ s₃ t,
      step ge s₁ t₁ s₂ → Plus step ge s₂ t₂ s₃ → P s₂ t₂ s₃ →
      t = t₁ ** t₂ → P s₁ t s₃)
    {s₁ s₂ : S} {t : Trace} (h : Plus step ge s₁ t s₂) :
    P s₁ t s₂ := by
  have aux : ∀ {s₁ t s₂}, Star step ge s₁ t s₂ →
      ∀ {s₀ t₀}, step ge s₀ t₀ s₁ → P s₀ (t₀ ** t) s₂ := by
    intro s₁ t s₂ hstar
    induction hstar with
    | refl =>
        intro s₀ t₀ hs
        simpa using base _ _ _ hs
    | step hs htail ht ih =>
        intro s₀ t₀ hs₀
        subst ht
        apply next s₀ t₀ _ _ _ _ hs₀ (.left hs htail rfl) (ih hs)
        simp
  cases h with
  | left hs hstar ht =>
      subst ht
      exact aux hstar hs

/-- `Smallstep.star_inv`. -/
theorem star_inv {ge : G} {s₁ s₂ : S} {t : Trace}
    (h : Star step ge s₁ t s₂) :
    (s₂ = s₁ ∧ t = E0) ∨ Plus step ge s₁ t s₂ := by
  cases h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | step hs hstar ht => exact Or.inr (.left hs hstar ht)

/-- `Smallstep.plus_E0_ind`. -/
theorem plus_E0_ind {ge : G} (P : S → S → Prop)
    (base : ∀ s₁ s₂ s₃,
      step ge s₁ E0 s₂ → Star step ge s₂ E0 s₃ → P s₁ s₃)
    {s₁ s₂ : S} (h : Plus step ge s₁ E0 s₂) : P s₁ s₂ := by
  cases h with
  | left hs hstar ht =>
    have hz := Eapp_E0_inv ht.symm
    rw [hz.1] at hs
    rw [hz.2] at hstar
    exact base _ _ _ hs hstar

/-- `Smallstep.starN`: transitions counted by their number of steps. -/
inductive StarN (ge : G) : Nat → S → Trace → S → Prop where
  | refl (s : S) : StarN ge 0 s E0 s
  | step {n : Nat} {s s' s'' : S} {t t₁ t₂ : Trace} :
      step ge s t₁ s' → StarN ge n s' t₂ s'' → t = t₁ ** t₂ →
      StarN ge (n + 1) s t s''

/-- `Smallstep.starN_star`. -/
theorem starN_star {ge : G} {n : Nat} {s s' : S} {t : Trace}
    (h : StarN step ge n s t s') : Star step ge s t s' := by
  induction h with
  | refl => exact .refl _
  | step hs _ ht ih => exact .step hs ih ht

/-- `Smallstep.star_starN`. -/
theorem star_starN {ge : G} {s s' : S} {t : Trace}
    (h : Star step ge s t s') : ∃ n, StarN step ge n s t s' := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | step hs _ ht ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, .step hs hn ht⟩

/-! ## Infinite executions -/

/-- `Smallstep.forever`: infinitely many transitions producing an infinite
    trace. -/
coinductive Forever (ge : G) : S → TraceInf → Prop where
  | intro {s₁ s₂ : S} {t : Trace} {T : TraceInf} :
      step ge s₁ t s₂ → Forever ge s₂ T → Forever ge s₁ (t *** T)

/-- `Smallstep.star_forever`: prepend a finite execution to an infinite one. -/
theorem star_forever {ge : G} {s₁ s₂ : S} {t : Trace}
    (hstar : Star step ge s₁ t s₂) {T : TraceInf}
    (hforever : Forever step ge s₂ T) : Forever step ge s₁ (t *** T) := by
  induction hstar generalizing T with
  | refl => simpa using hforever
  | step hs htail ht ih =>
    subst ht
    rw [Eappinf_assoc]
    exact Forever.intro step ge hs (ih hforever)

/-- `Smallstep.forever_N`: infinite execution allowing finite simulation
    fragments and well-founded index decreases. -/
coinductive ForeverN {A : Type} (order : A → A → Prop) (ge : G) :
    A → S → TraceInf → Prop where
  | star {s₁ s₂ : S} {t : Trace} {a₁ a₂ : A} {T₁ T₂ : TraceInf} :
      Star step ge s₁ t s₂ → order a₂ a₁ → ForeverN order ge a₂ s₂ T₂ →
      T₁ = t *** T₂ → ForeverN order ge a₁ s₁ T₁
  | plus {s₁ s₂ : S} {t : Trace} {a₁ a₂ : A} {T₁ T₂ : TraceInf} :
      Plus step ge s₁ t s₂ → ForeverN order ge a₂ s₂ T₂ →
      T₁ = t *** T₂ → ForeverN order ge a₁ s₁ T₁

/-- `Smallstep.forever_N_inv`: expose the first transition of a
    well-founded indexed infinite execution. -/
theorem forever_N_inv {A : Type} {order : A → A → Prop}
    (order_wf : WellFounded order) {ge : G} {a : A} {s : S} {T : TraceInf}
    (h : ForeverN step order ge a s T) :
    ∃ t s' a' T', step ge s t s' ∧ ForeverN step order ge a' s' T' ∧
      T = t *** T' := by
  revert s T
  apply order_wf.induction a
  intro a ih s T h
  cases h with
  | star hstar horder hnext heq =>
    cases hstar with
    | refl =>
      simp only [E0_left_inf] at heq
      subst T
      exact ih _ horder hnext
    | step hs htail htrace =>
      have htailN := ForeverN.star step order ge htail horder hnext rfl
      refine ⟨_, _, _, _, hs, htailN, ?_⟩
      rw [htrace, Eappinf_assoc] at heq
      exact heq
  | plus hplus hnext heq =>
    cases hplus with
    | left hs htail htrace =>
      rcases star_inv step htail with ⟨hstate, ht₂⟩ | htailplus
      · cases hstate
        rw [htrace, ht₂, E0_right] at heq
        exact ⟨_, _, _, _, hs, hnext, heq⟩
      · have htailN := ForeverN.plus step order ge (a₁ := a) htailplus hnext rfl
        refine ⟨_, _, _, _, hs, htailN, ?_⟩
        rw [htrace, Eappinf_assoc] at heq
        exact heq

/-- `Smallstep.forever_N_forever`: indexed infinite executions denote
    ordinary infinite executions. -/
theorem forever_N_forever {A : Type} {order : A → A → Prop}
    (order_wf : WellFounded order) {ge : G} {a : A} {s : S} {T : TraceInf}
    (h : ForeverN step order ge a s T) : Forever step ge s T := by
  apply Forever.coinduct step ge
    (fun s T => ∃ a, ForeverN step order ge a s T)
  · intro s T hpred
    rcases hpred with ⟨a, hN⟩
    rcases forever_N_inv step order_wf hN with ⟨t, s', a', T', hs, hN', heq⟩
    exact ⟨s', t, T', hs, ⟨a', hN'⟩, heq⟩
  · exact ⟨a, h⟩

/-- `Smallstep.forever_plus`: infinite execution presented as an unending
    sequence of nonempty finite executions. -/
coinductive ForeverPlus (ge : G) : S → TraceInf → Prop where
  | intro {s₁ s₂ : S} {t : Trace} {T₁ T₂ : TraceInf} :
      Plus step ge s₁ t s₂ → ForeverPlus ge s₂ T₂ →
      T₁ = t *** T₂ → ForeverPlus ge s₁ T₁

/-- `Smallstep.forever_plus_inv`: expose the first transition of a
    plus-segmented infinite execution. -/
theorem forever_plus_inv {ge : G} {s : S} {T : TraceInf}
    (h : ForeverPlus step ge s T) :
    ∃ s' t T', step ge s t s' ∧ ForeverPlus step ge s' T' ∧
      T = t *** T' := by
  cases h with
  | intro hplus hnext heq =>
    cases hplus with
    | left hs htail htrace =>
      rcases star_inv step htail with ⟨hstate, ht₂⟩ | htailplus
      · cases hstate
        rw [htrace, ht₂, E0_right] at heq
        exact ⟨_, _, _, hs, hnext, heq⟩
      · have htailForever := ForeverPlus.intro step ge htailplus hnext rfl
        refine ⟨_, _, _, hs, htailForever, ?_⟩
        rw [htrace, Eappinf_assoc] at heq
        exact heq

/-- `Smallstep.forever_plus_forever`: plus-segmented infinite executions
    denote ordinary infinite executions. -/
theorem forever_plus_forever {ge : G} {s : S} {T : TraceInf}
    (h : ForeverPlus step ge s T) : Forever step ge s T := by
  apply Forever.coinduct step ge (ForeverPlus step ge)
  · intro s T hplus
    rcases forever_plus_inv step hplus with ⟨s', t, T', hs, htail, heq⟩
    exact ⟨s', t, T', hs, htail, heq⟩
  · exact h

/-- `Smallstep.forever_silent`: infinitely many silent transitions. -/
coinductive ForeverSilent (ge : G) : S → Prop where
  | intro {s₁ s₂ : S} :
      step ge s₁ E0 s₂ → ForeverSilent ge s₂ → ForeverSilent ge s₁

/-- `Smallstep.forever_silent_N`: silent divergence allowing finite
    fragments and well-founded index decreases. -/
coinductive ForeverSilentN {A : Type} (order : A → A → Prop) (ge : G) :
    A → S → Prop where
  | star {s₁ s₂ : S} {a₁ a₂ : A} :
      Star step ge s₁ E0 s₂ → order a₂ a₁ → ForeverSilentN order ge a₂ s₂ →
      ForeverSilentN order ge a₁ s₁
  | plus {s₁ s₂ : S} {a₁ a₂ : A} :
      Plus step ge s₁ E0 s₂ → ForeverSilentN order ge a₂ s₂ →
      ForeverSilentN order ge a₁ s₁

/-- `Smallstep.forever_silent_N_inv`: expose the first silent transition of
    an indexed silent divergence. -/
theorem forever_silent_N_inv {A : Type} {order : A → A → Prop}
    (order_wf : WellFounded order) {ge : G} {a : A} {s : S}
    (h : ForeverSilentN step order ge a s) :
    ∃ s' a', step ge s E0 s' ∧ ForeverSilentN step order ge a' s' := by
  revert s
  apply order_wf.induction a
  intro a ih s h
  cases h with
  | star hstar horder hnext =>
    rcases star_inv step hstar with ⟨hstate, _⟩ | hplus
    · cases hstate
      exact ih _ horder hnext
    · cases hplus with
      | left hs htail htrace =>
        have hz := Eapp_E0_inv htrace.symm
        rw [hz.1] at hs
        rw [hz.2] at htail
        exact ⟨_, _, hs, ForeverSilentN.star step order ge htail horder hnext⟩
  | plus hplus hnext =>
    cases hplus with
    | left hs htail htrace =>
      have hz := Eapp_E0_inv htrace.symm
      rw [hz.1] at hs
      rw [hz.2] at htail
      rcases star_inv step htail with ⟨hstate, _⟩ | htailplus
      · cases hstate
        exact ⟨_, _, hs, hnext⟩
      · exact ⟨_, a, hs,
          ForeverSilentN.plus step order ge (a₁ := a) htailplus hnext⟩

/-- `Smallstep.forever_silent_N_forever`: indexed silent divergence denotes
    ordinary silent divergence. -/
theorem forever_silent_N_forever {A : Type} {order : A → A → Prop}
    (order_wf : WellFounded order) {ge : G} {a : A} {s : S}
    (h : ForeverSilentN step order ge a s) : ForeverSilent step ge s := by
  apply ForeverSilent.coinduct step ge
    (fun s => ∃ a, ForeverSilentN step order ge a s)
  · intro s hpred
    rcases hpred with ⟨a, hN⟩
    rcases forever_silent_N_inv step order_wf hN with ⟨s', a', hs, hN'⟩
    exact ⟨s', hs, a', hN'⟩
  · exact ⟨a, h⟩

/-- `Smallstep.forever_reactive`: infinitely many nonempty finite trace
    fragments, separated by finite internal executions. -/
coinductive ForeverReactive (ge : G) : S → TraceInf → Prop where
  | intro {s₁ s₂ : S} {t : Trace} {T : TraceInf} :
      Star step ge s₁ t s₂ → t ≠ E0 → ForeverReactive ge s₂ T →
      ForeverReactive ge s₁ (t *** T)

/-- `Smallstep.star_forever_reactive`: prepend a finite execution to a
    reactive infinite execution. -/
theorem star_forever_reactive {ge : G} {s₁ s₂ : S} {t : Trace} {T : TraceInf}
    (hstar : Star step ge s₁ t s₂) (hreact : ForeverReactive step ge s₂ T) :
    ForeverReactive step ge s₁ (t *** T) := by
  cases hreact with
  | intro hchunk hne htail =>
    rw [← Eappinf_assoc]
    apply ForeverReactive.intro step ge
    · exact star_trans step hstar hchunk rfl
    · intro hzero
      exact hne (Eapp_E0_inv hzero).2
    · exact htail

/-! ## Bounded eventual progress -/

/-- `Smallstep.eventually`: within at most `n` silent transitions, reach a
    state satisfying `P`, without stepping through a final state. -/
inductive Eventually (final_state : S → Int32 → Prop) (ge : G) :
    Nat → S → (S → Prop) → Prop where
  | now (s : S) (P : S → Prop) : P s → Eventually final_state ge 0 s P
  | later (n : Nat) (s : S) (P : S → Prop) :
      (∀ r, ¬ final_state s r) →
      (∀ t s', step ge s t s' → t = E0) →
      (∀ t s', step ge s t s' → Eventually final_state ge n s' P) →
      Eventually final_state ge (n + 1) s P

/-- `Smallstep.eventually_one`. -/
theorem eventually_one (final_state : S → Int32 → Prop) {ge : G} {s : S}
    (P : S → Prop) (hnf : ∀ r, ¬ final_state s r)
    (hs : ∀ t s', step ge s t s' → t = E0 ∧ P s') :
    Eventually step final_state ge 1 s P := by
  apply Eventually.later 0 s P hnf
  · intro t s' hstep
    exact (hs t s' hstep).1
  · intro t s' hstep
    exact .now s' P (hs t s' hstep).2

/-- `Smallstep.eventually_trans`. -/
theorem eventually_trans (final_state : S → Int32 → Prop) {ge : G}
    {n₁ n₂ : Nat} {s₁ : S} {P₁ P₂ : S → Prop}
    (h₁ : Eventually step final_state ge n₁ s₁ P₁)
    (h₂ : ∀ s₂, P₁ s₂ → Eventually step final_state ge n₂ s₂ P₂) :
    Eventually step final_state ge (n₁ + n₂) s₁ P₂ := by
  induction h₁ with
  | now s _ hp => simpa using h₂ s hp
  | later n s _ hnf hsilent hstep ih =>
    rw [Nat.add_assoc, Nat.add_comm 1 n₂, ← Nat.add_assoc]
    apply Eventually.later (n + n₂) s P₂ hnf hsilent
    intro t s' hs
    exact ih t s' hs h₂

/-- `Smallstep.eventually_implies`: strengthen the terminal predicate of an
    eventual computation. -/
theorem eventually_implies (final_state : S → Int32 → Prop) {ge : G}
    {n : Nat} {s : S} {P₁ P₂ : S → Prop}
    (h : Eventually step final_state ge n s P₁)
    (himp : ∀ s, P₁ s → P₂ s) :
    Eventually step final_state ge n s P₂ := by
  simpa using eventually_trans step final_state h
    (fun s hp => Eventually.now s P₂ (himp s hp))

/-- `Smallstep.eventually_and_invariant`: a step invariant can be threaded
    through bounded eventual progress. -/
theorem eventually_and_invariant (final_state : S → Int32 → Prop)
    {ge : G} (Inv : S → Prop) {n : Nat} {s : S} {P : S → Prop}
    (hpres : ∀ s t s', step ge s t s' → Inv s → Inv s')
    (h : Eventually step final_state ge n s P) (hinv : Inv s) :
    Eventually step final_state ge n s (fun s' => P s' ∧ Inv s') := by
  induction h with
  | now s P hp => exact .now s _ ⟨hp, hinv⟩
  | later n s P hnf hsilent hnext ih =>
    apply Eventually.later n s _ hnf hsilent
    intro t s' hstep
    exact ih t s' hstep (hpres s t s' hstep hinv)

/-! ## Transition semantics -/

/-- `Smallstep.semantics`: the general form of a transition semantics. -/
structure Semantics where
  State : Type
  Genv : Type
  step : Genv → State → Trace → State → Prop
  initial_state : State → Prop
  final_state : State → Int32 → Prop
  globalenv : Genv
  symbolenv : Senv.T

/-- `Smallstep.Semantics`: compatibility constructor for semantics whose
    immutable environment is a `Genv.T`. -/
def Semantics.ofGenv {State F V : Type}
    (step : Genv.T F V → State → Trace → State → Prop)
    (initial_state : State → Prop) (final_state : State → Int32 → Prop)
    (globalenv : Genv.T F V) : Semantics where
  State := State
  Genv := Genv.T F V
  step := step
  initial_state := initial_state
  final_state := final_state
  globalenv := globalenv
  symbolenv := Genv.to_senv globalenv

/-! ## Forward simulations -/

/-- The instantiated one-step relation of a semantics (`Step L`). -/
abbrev Semantics.Step (L : Semantics) : L.State → Trace → L.State → Prop :=
  L.step L.globalenv

/-- The instantiated reflexive-transitive closure (`Star L`). -/
abbrev Semantics.Star (L : Semantics) : L.State → Trace → L.State → Prop :=
  Smallstep.Star L.step L.globalenv

/-- The instantiated nonempty closure (`Plus L`). -/
abbrev Semantics.Plus (L : Semantics) : L.State → Trace → L.State → Prop :=
  Smallstep.Plus L.step L.globalenv

/-- The instantiated infinite transition relation (`Forever L`). -/
abbrev Semantics.Forever (L : Semantics) : L.State → TraceInf → Prop :=
  Smallstep.Forever L.step L.globalenv

/-- The instantiated silent-divergence relation (`Forever_silent L`). -/
abbrev Semantics.ForeverSilent (L : Semantics) : L.State → Prop :=
  Smallstep.ForeverSilent L.step L.globalenv

/-- The instantiated reactive-divergence relation (`Forever_reactive L`). -/
abbrev Semantics.ForeverReactive (L : Semantics) : L.State → TraceInf → Prop :=
  Smallstep.ForeverReactive L.step L.globalenv

/-- `Smallstep.fsim_properties`: the complete forward-simulation obligations. -/
structure FSimProperties (L₁ L₂ : Semantics) (Index : Type)
    (order : Index → Index → Prop)
    (match_states : Index → L₁.State → L₂.State → Prop) : Prop where
  fsim_order_wf : WellFounded order
  fsim_match_initial_states : ∀ s₁, L₁.initial_state s₁ →
    ∃ i s₂, L₂.initial_state s₂ ∧ match_states i s₁ s₂
  fsim_match_final_states : ∀ i s₁ s₂ r,
    match_states i s₁ s₂ → L₁.final_state s₁ r → L₂.final_state s₂ r
  fsim_simulation : ∀ s₁ t s₁', L₁.Step s₁ t s₁' →
    ∀ i s₂, match_states i s₁ s₂ →
    ∃ i' s₂',
      (L₂.Plus s₂ t s₂' ∨ (L₂.Star s₂ t s₂' ∧ order i' i)) ∧
      match_states i' s₁' s₂'
  fsim_public_preserved : ∀ id,
    L₂.symbolenv.public_symbol id = L₁.symbolenv.public_symbol id

/-- `Smallstep.forward_simulation`. -/
inductive ForwardSimulation (L₁ L₂ : Semantics) : Prop where
  | intro (Index : Type) (order : Index → Index → Prop)
      (match_states : Index → L₁.State → L₂.State → Prop)
      (props : FSimProperties L₁ L₂ Index order match_states) :
      ForwardSimulation L₁ L₂

/-- `Smallstep.forward_simulation_step`: a lock-step diagram induces a
    forward simulation. -/
theorem forward_simulation_step {L₁ L₂ : Semantics}
    (public_preserved : ∀ id,
      L₂.symbolenv.public_symbol id = L₁.symbolenv.public_symbol id)
    (match_states : L₁.State → L₂.State → Prop)
    (match_initial_states : ∀ s₁, L₁.initial_state s₁ →
      ∃ s₂, L₂.initial_state s₂ ∧ match_states s₁ s₂)
    (match_final_states : ∀ s₁ s₂ r,
      match_states s₁ s₂ → L₁.final_state s₁ r → L₂.final_state s₂ r)
    (simulation : ∀ s₁ t s₁', L₁.Step s₁ t s₁' →
      ∀ s₂, match_states s₁ s₂ →
      ∃ s₂', L₂.Step s₂ t s₂' ∧ match_states s₁' s₂') :
    ForwardSimulation L₁ L₂ := by
  let Index := Unit
  let order : Index → Index → Prop := fun _ _ => False
  let indexedMatch : Index → L₁.State → L₂.State → Prop :=
    fun _ => match_states
  apply ForwardSimulation.intro Index order indexedMatch
  constructor
  · dsimp [order]
    apply WellFounded.intro
    intro i
    constructor
    intro _ h
    exact False.elim h
  · intro s₁ hi
    rcases match_initial_states s₁ hi with ⟨s₂, hi₂, hm⟩
    exact ⟨(), s₂, hi₂, hm⟩
  · intro _ s₁ s₂ r hm hf
    exact match_final_states s₁ s₂ r hm hf
  · intro s₁ t s₁' hs _ s₂ hm
    rcases simulation s₁ t s₁' hs s₂ hm with ⟨s₂', hstep, hm'⟩
    exact ⟨(), s₂', Or.inl (plus_one L₂.step hstep), hm'⟩
  · exact public_preserved

/-- `Smallstep.forward_simulation_plus`: a diagram where every source step
    corresponds to one or more target steps induces a forward simulation. -/
theorem forward_simulation_plus {L₁ L₂ : Semantics}
    (public_preserved : ∀ id,
      L₂.symbolenv.public_symbol id = L₁.symbolenv.public_symbol id)
    (match_states : L₁.State → L₂.State → Prop)
    (match_initial_states : ∀ s₁, L₁.initial_state s₁ →
      ∃ s₂, L₂.initial_state s₂ ∧ match_states s₁ s₂)
    (match_final_states : ∀ s₁ s₂ r,
      match_states s₁ s₂ → L₁.final_state s₁ r → L₂.final_state s₂ r)
    (simulation : ∀ s₁ t s₁', L₁.Step s₁ t s₁' →
      ∀ s₂, match_states s₁ s₂ →
      ∃ s₂', L₂.Plus s₂ t s₂' ∧ match_states s₁' s₂') :
    ForwardSimulation L₁ L₂ := by
  let order : Unit → Unit → Prop := fun _ _ => False
  let indexedMatch : Unit → L₁.State → L₂.State → Prop := fun _ => match_states
  apply ForwardSimulation.intro Unit order indexedMatch
  constructor
  · dsimp [order]
    apply WellFounded.intro
    intro i
    constructor
    intro _ h
    exact False.elim h
  · intro s₁ hi
    rcases match_initial_states s₁ hi with ⟨s₂, hi₂, hm⟩
    exact ⟨(), s₂, hi₂, hm⟩
  · intro _ s₁ s₂ r hm hf
    exact match_final_states s₁ s₂ r hm hf
  · intro s₁ t s₁' hs _ s₂ hm
    rcases simulation s₁ t s₁' hs s₂ hm with ⟨s₂', hplus, hm'⟩
    exact ⟨(), s₂', Or.inl hplus, hm'⟩
  · exact public_preserved

/-- `Smallstep.forward_simulation_star_wf`: a star diagram with a
    well-founded source-state order induces a forward simulation. -/
theorem forward_simulation_star_wf {L₁ L₂ : Semantics}
    (public_preserved : ∀ id,
      L₂.symbolenv.public_symbol id = L₁.symbolenv.public_symbol id)
    (match_states : L₁.State → L₂.State → Prop)
    (match_initial_states : ∀ s₁, L₁.initial_state s₁ →
      ∃ s₂, L₂.initial_state s₂ ∧ match_states s₁ s₂)
    (match_final_states : ∀ s₁ s₂ r,
      match_states s₁ s₂ → L₁.final_state s₁ r → L₂.final_state s₂ r)
    (order : L₁.State → L₁.State → Prop) (order_wf : WellFounded order)
    (simulation : ∀ s₁ t s₁', L₁.Step s₁ t s₁' →
      ∀ s₂, match_states s₁ s₂ → ∃ s₂',
      (L₂.Plus s₂ t s₂' ∨ (L₂.Star s₂ t s₂' ∧ order s₁' s₁)) ∧
      match_states s₁' s₂') : ForwardSimulation L₁ L₂ := by
  let indexedMatch : L₁.State → L₁.State → L₂.State → Prop :=
    fun idx s₁ s₂ => idx = s₁ ∧ match_states s₁ s₂
  apply ForwardSimulation.intro L₁.State order indexedMatch
  constructor
  · exact order_wf
  · intro s₁ hi
    rcases match_initial_states s₁ hi with ⟨s₂, hi₂, hm⟩
    exact ⟨s₁, s₂, hi₂, rfl, hm⟩
  · intro i s₁ s₂ r hm hf
    exact match_final_states s₁ s₂ r hm.2 hf
  · intro s₁ t s₁' hs i s₂ hm
    change i = s₁ ∧ match_states s₁ s₂ at hm
    rw [hm.1]
    rcases simulation s₁ t s₁' hs s₂ hm.2 with ⟨s₂', hrun, hm'⟩
    exact ⟨s₁', s₂', hrun, rfl, hm'⟩
  · exact public_preserved

/-- `Smallstep.forward_simulation_star`: specialize the well-founded star
    diagram to a natural-number measure. -/
theorem forward_simulation_star {L₁ L₂ : Semantics}
    (public_preserved : ∀ id,
      L₂.symbolenv.public_symbol id = L₁.symbolenv.public_symbol id)
    (match_states : L₁.State → L₂.State → Prop)
    (match_initial_states : ∀ s₁, L₁.initial_state s₁ →
      ∃ s₂, L₂.initial_state s₂ ∧ match_states s₁ s₂)
    (match_final_states : ∀ s₁ s₂ r,
      match_states s₁ s₂ → L₁.final_state s₁ r → L₂.final_state s₂ r)
    (measure : L₁.State → Nat)
    (simulation : ∀ s₁ t s₁', L₁.Step s₁ t s₁' →
      ∀ s₂, match_states s₁ s₂ →
      (∃ s₂', L₂.Plus s₂ t s₂' ∧ match_states s₁' s₂') ∨
      (measure s₁' < measure s₁ ∧ t = E0 ∧ match_states s₁' s₂)) :
    ForwardSimulation L₁ L₂ := by
  let order : L₁.State → L₁.State → Prop :=
    fun s' s => measure s' < measure s
  apply forward_simulation_star_wf public_preserved match_states
    match_initial_states match_final_states order (InvImage.wf measure Nat.lt_wfRel.wf)
  intro s₁ t s₁' hs s₂ hm
  rcases simulation s₁ t s₁' hs s₂ hm with hplus | ⟨hlt, ht, hm'⟩
  · rcases hplus with ⟨s₂', hp, hm'⟩
    exact ⟨s₂', Or.inl hp, hm'⟩
  · subst t
    exact ⟨s₂, Or.inr ⟨.refl s₂, hlt⟩, hm'⟩

/-- `Smallstep.forward_simulation_opt`: zero-or-one target-step diagrams with
    a decreasing stutter measure induce a forward simulation. -/
theorem forward_simulation_opt {L₁ L₂ : Semantics}
    (public_preserved : ∀ id,
      L₂.symbolenv.public_symbol id = L₁.symbolenv.public_symbol id)
    (match_states : L₁.State → L₂.State → Prop)
    (match_initial_states : ∀ s₁, L₁.initial_state s₁ →
      ∃ s₂, L₂.initial_state s₂ ∧ match_states s₁ s₂)
    (match_final_states : ∀ s₁ s₂ r,
      match_states s₁ s₂ → L₁.final_state s₁ r → L₂.final_state s₂ r)
    (measure : L₁.State → Nat)
    (simulation : ∀ s₁ t s₁', L₁.Step s₁ t s₁' →
      ∀ s₂, match_states s₁ s₂ →
      (∃ s₂', L₂.Step s₂ t s₂' ∧ match_states s₁' s₂') ∨
      (measure s₁' < measure s₁ ∧ t = E0 ∧ match_states s₁' s₂)) :
    ForwardSimulation L₁ L₂ := by
  apply forward_simulation_star public_preserved match_states
    match_initial_states match_final_states measure
  intro s₁ t s₁' hs s₂ hm
  rcases simulation s₁ t s₁' hs s₂ hm with ⟨s₂', hstep, hm'⟩ | hstutter
  · exact Or.inl ⟨s₂', plus_one L₂.step hstep, hm'⟩
  · exact Or.inr hstutter

/-- `Smallstep.fsim_simulation'`: split a forward-simulation step into
    genuine target progress or a silent decrease at the same target state. -/
theorem fsim_simulation' {L₁ L₂ : Semantics} {Index : Type}
    {order : Index → Index → Prop}
    {match_states : Index → L₁.State → L₂.State → Prop}
    (P : FSimProperties L₁ L₂ Index order match_states)
    {i : Index} {s₁ s₁' : L₁.State} {t : Trace}
    (hs : L₁.Step s₁ t s₁') {s₂ : L₂.State}
    (hm : match_states i s₁ s₂) :
    (∃ i' s₂', L₂.Plus s₂ t s₂' ∧ match_states i' s₁' s₂') ∨
    (∃ i', order i' i ∧ t = E0 ∧ match_states i' s₁' s₂) := by
  rcases P.fsim_simulation s₁ t s₁' hs i s₂ hm with ⟨i', s₂', hrun, hmatch⟩
  rcases hrun with hplus | ⟨hstar, hlt⟩
  · exact Or.inl ⟨i', s₂', hplus, hmatch⟩
  · rcases star_inv L₂.step hstar with ⟨⟨hstate, ht⟩⟩ | hplus
    · subst s₂'
      exact Or.inr ⟨i', hlt, ht, hmatch⟩
    · exact Or.inl ⟨i', s₂', hplus, hmatch⟩

/-! ## Forward simulation of transition sequences -/

/-- `Smallstep.simulation_star`: forward simulation preserves finite
    executions. -/
theorem simulation_star {L₁ L₂ : Semantics} {Index : Type}
    {order : Index → Index → Prop}
    {match_states : Index → L₁.State → L₂.State → Prop}
    (P : FSimProperties L₁ L₂ Index order match_states)
    {s₁ s₁' : L₁.State} {t : Trace} (hstar : L₁.Star s₁ t s₁')
    {i : Index} {s₂ : L₂.State} (hm : match_states i s₁ s₂) :
    ∃ i' s₂', L₂.Star s₂ t s₂' ∧ match_states i' s₁' s₂' := by
  induction hstar generalizing i s₂ with
  | refl => exact ⟨i, s₂, .refl s₂, hm⟩
  | step hs htail ht ih =>
    rcases P.fsim_simulation _ _ _ hs i s₂ hm with ⟨i', s₂', hrun, hm'⟩
    rcases hrun with hplus | ⟨hstar₂, _⟩
    · rcases ih hm' with ⟨i'', s₂'', htail₂, hm''⟩
      exact ⟨i'', s₂'',
        star_trans L₂.step (plus_star L₂.step hplus) htail₂ ht, hm''⟩
    · rcases ih hm' with ⟨i'', s₂'', htail₂, hm''⟩
      exact ⟨i'', s₂'', star_trans L₂.step hstar₂ htail₂ ht, hm''⟩

/-- `Smallstep.simulation_plus`: a nonempty source execution either produces
    target progress or consists entirely of silent index decreases. -/
theorem simulation_plus {L₁ L₂ : Semantics} {Index : Type}
    {order : Index → Index → Prop}
    {match_states : Index → L₁.State → L₂.State → Prop}
    (P : FSimProperties L₁ L₂ Index order match_states)
    {s₁ s₁' : L₁.State} {t : Trace} (hplus : L₁.Plus s₁ t s₁')
    {i : Index} {s₂ : L₂.State} (hm : match_states i s₁ s₂) :
    (exists i' s₂', L₂.Plus s₂ t s₂' ∧ match_states i' s₁' s₂') ∨
    (exists i', Relation.TransGen order i' i ∧ t = E0 ∧
      match_states i' s₁' s₂) := by
  let Q : L₁.State → Trace → L₁.State → Prop := fun s t s' =>
    ∀ i s₂, match_states i s s₂ →
      (exists i' s₂', L₂.Plus s₂ t s₂' ∧ match_states i' s' s₂') ∨
      (exists i', Relation.TransGen order i' i ∧ t = E0 ∧
        match_states i' s' s₂)
  apply plus_ind2 L₁.step Q ?_ ?_ hplus i s₂ hm
  · intro s t s' hs i s₂ hm
    rcases fsim_simulation' P hs hm with
      ⟨i', s₂', hprogress, hm'⟩ | ⟨i', horder, ht, hm'⟩
    · exact Or.inl ⟨i', s₂', hprogress, hm'⟩
    · exact Or.inr ⟨i', .single horder, ht, hm'⟩
  · intro s₁ t₁ s₁mid t₂ s₁' t hs htail ih ht i s₂ hm
    rcases fsim_simulation' P hs hm with
      ⟨i', s₂mid, hprogress, hm'⟩ | ⟨i', horder, ht₁, hm'⟩
    · rcases simulation_star P (plus_star L₁.step htail) hm' with
        ⟨i'', s₂', htail₂, hm''⟩
      exact Or.inl ⟨i'', s₂',
        plus_star_trans L₂.step hprogress htail₂ ht, hm''⟩
    · rcases ih i' s₂ hm' with
      ⟨i'', s₂', hprogress, hm''⟩ | ⟨i'', horders, ht₂, hm''⟩
      · subst t₁
        rw [E0_left] at ht
        subst t
        exact Or.inl ⟨i'', s₂', hprogress, hm''⟩
      · subst t₁
        subst t₂
        rw [E0_left] at ht
        subst t
        exact Or.inr ⟨i'', .tail horders horder, rfl, hm''⟩

/-- `Smallstep.simulation_forever_silent`: forward simulation preserves
    silent divergence. -/
theorem simulation_forever_silent {L₁ L₂ : Semantics} {Index : Type}
    {order : Index → Index → Prop}
    {match_states : Index → L₁.State → L₂.State → Prop}
    (P : FSimProperties L₁ L₂ Index order match_states)
    {i : Index} {s₁ : L₁.State} {s₂ : L₂.State}
    (hforever : L₁.ForeverSilent s₁) (hm : match_states i s₁ s₂) :
    L₂.ForeverSilent s₂ := by
  let Pred : Index → L₂.State → Prop := fun i s₂ =>
    ∃ s₁, L₁.ForeverSilent s₁ ∧ match_states i s₁ s₂
  have hN : ForeverSilentN L₂.step order L₂.globalenv i s₂ := by
    apply ForeverSilentN.coinduct L₂.step order L₂.globalenv Pred
    · intro i s₂ hpred
      rcases hpred with ⟨s₁, hforever, hm⟩
      change ForeverSilent L₁.step L₁.globalenv s₁ at hforever
      cases hforever with
      | intro hs htail =>
        rcases P.fsim_simulation _ E0 _ hs i s₂ hm with ⟨i', s₂', hrun, hm'⟩
        rcases hrun with hplus | ⟨hstar, horder⟩
        · exact Or.inr ⟨s₂', i', hplus, ⟨_, htail, hm'⟩⟩
        · exact Or.inl ⟨s₂', i', hstar, horder, ⟨_, htail, hm'⟩⟩
    · exact ⟨s₁, hforever, hm⟩
  exact forever_silent_N_forever L₂.step P.fsim_order_wf hN

/-- `Smallstep.simulation_forever_reactive`: forward simulation preserves
    reactive divergence and its infinite trace. -/
theorem simulation_forever_reactive {L₁ L₂ : Semantics} {Index : Type}
    {order : Index → Index → Prop}
    {match_states : Index → L₁.State → L₂.State → Prop}
    (P : FSimProperties L₁ L₂ Index order match_states)
    {i : Index} {s₁ : L₁.State} {s₂ : L₂.State} {T : TraceInf}
    (hforever : L₁.ForeverReactive s₁ T) (hm : match_states i s₁ s₂) :
    L₂.ForeverReactive s₂ T := by
  let Pred : L₂.State → TraceInf → Prop := fun s₂ T =>
    ∃ i s₁, L₁.ForeverReactive s₁ T ∧ match_states i s₁ s₂
  apply ForeverReactive.coinduct L₂.step L₂.globalenv Pred
  · intro s₂ T hpred
    rcases hpred with ⟨i, s₁, hforever, hm⟩
    change ForeverReactive L₁.step L₁.globalenv s₁ T at hforever
    cases hforever with
    | intro hchunk hne htail =>
      rcases simulation_star P hchunk hm with ⟨i', s₂', hchunk₂, hm'⟩
      exact ⟨s₂', _, _, hchunk₂, hne, ⟨i', _, htail, hm'⟩, rfl⟩
  · exact ⟨i, s₁, hforever, hm⟩

/-! ## Composing forward simulations -/

/-- `Smallstep.compose_forward_simulations`: forward simulations compose. -/
theorem compose_forward_simulations {L₁ L₂ L₃ : Semantics}
    (S₁₂ : ForwardSimulation L₁ L₂) (S₂₃ : ForwardSimulation L₂ L₃) :
    ForwardSimulation L₁ L₃ := by
  cases S₁₂ with
  | intro Index order match_states P₁₂ =>
    cases S₂₃ with
    | intro Index' order' match_states' P₂₃ =>
      apply ForwardSimulation.intro (Index' × Index)
        (Prod.Lex (Relation.TransGen order') order)
        (fun i s₁ s₃ => ∃ s₂,
          match_states i.2 s₁ s₂ ∧ match_states' i.1 s₂ s₃)
      constructor
      · apply WellFounded.intro
        intro i
        rcases i with ⟨i₂, i₁⟩
        exact Prod.lexAccessible
          (P₂₃.fsim_order_wf.transGen.apply i₂)
          (fun i₁ => P₁₂.fsim_order_wf.apply i₁) i₁
      · intro s₁ hi₁
        rcases P₁₂.fsim_match_initial_states s₁ hi₁ with
          ⟨i₁, s₂, hi₂, hm₁₂⟩
        rcases P₂₃.fsim_match_initial_states s₂ hi₂ with
          ⟨i₂, s₃, hi₃, hm₂₃⟩
        exact ⟨(i₂, i₁), s₃, hi₃, ⟨s₂, hm₁₂, hm₂₃⟩⟩
      · intro i s₁ s₃ r hm hf₁
        rcases hm with ⟨s₂, hm₁₂, hm₂₃⟩
        exact P₂₃.fsim_match_final_states _ _ _ r hm₂₃
          (P₁₂.fsim_match_final_states _ _ _ r hm₁₂ hf₁)
      · intro s₁ t s₁' hs₁ i s₃ hm
        rcases i with ⟨i₂, i₁⟩
        rcases hm with ⟨s₂, hm₁₂, hm₂₃⟩
        rcases fsim_simulation' P₁₂ hs₁ hm₁₂ with
          ⟨i₁', s₂', hprogress₂, hm₁₂'⟩ |
          ⟨i₁', horder₁, ht, hm₁₂'⟩
        · rcases simulation_plus P₂₃ hprogress₂ hm₂₃ with
            ⟨i₂', s₃', hprogress₃, hm₂₃'⟩ |
            ⟨i₂', horders₂, ht, hm₂₃'⟩
          · exact ⟨(i₂', i₁'), s₃', Or.inl hprogress₃,
              ⟨s₂', hm₁₂', hm₂₃'⟩⟩
          · subst t
            exact ⟨(i₂', i₁'), s₃,
              Or.inr ⟨.refl s₃, Prod.Lex.left i₁' i₁ horders₂⟩,
              ⟨s₂', hm₁₂', hm₂₃'⟩⟩
        · subst t
          exact ⟨(i₂, i₁'), s₃,
            Or.inr ⟨.refl s₃, Prod.Lex.right i₂ horder₁⟩,
            ⟨s₂, hm₁₂', hm₂₃⟩⟩
      · intro id
        calc
          L₃.symbolenv.public_symbol id = L₂.symbolenv.public_symbol id :=
            P₂₃.fsim_public_preserved id
          _ = L₁.symbolenv.public_symbol id := P₁₂.fsim_public_preserved id

/-! ## Backward simulations -/

/-- `Smallstep.safe`: every silently reachable state is final or can step. -/
def safe (L : Semantics) (s : L.State) : Prop :=
  ∀ s', L.Star s E0 s' →
    (∃ r, L.final_state s' r) ∨ (∃ t s'', L.Step s' t s'')

/-- `Smallstep.star_safe`. -/
theorem star_safe (L : Semantics) {s s' : L.State}
    (hstar : L.Star s E0 s') (hsafe : safe L s) : safe L s' := by
  intro s'' htail
  apply hsafe s''
  exact star_trans L.step hstar htail (E0_left E0).symm

/-- `Smallstep.bsim_properties`: the complete backward-simulation obligations. -/
structure BSimProperties (L₁ L₂ : Semantics) (Index : Type)
    (order : Index → Index → Prop)
    (match_states : Index → L₁.State → L₂.State → Prop) : Prop where
  bsim_order_wf : WellFounded order
  bsim_initial_states_exist : ∀ s₁, L₁.initial_state s₁ →
    ∃ s₂, L₂.initial_state s₂
  bsim_match_initial_states : ∀ s₁ s₂,
    L₁.initial_state s₁ → L₂.initial_state s₂ →
    ∃ i s₁', L₁.initial_state s₁' ∧ match_states i s₁' s₂
  bsim_match_final_states : ∀ i s₁ s₂ r,
    match_states i s₁ s₂ → safe L₁ s₁ → L₂.final_state s₂ r →
    ∃ s₁', L₁.Star s₁ E0 s₁' ∧ L₁.final_state s₁' r
  bsim_progress : ∀ i s₁ s₂,
    match_states i s₁ s₂ → safe L₁ s₁ →
    (∃ r, L₂.final_state s₂ r) ∨ (∃ t s₂', L₂.Step s₂ t s₂')
  bsim_simulation : ∀ s₂ t s₂', L₂.Step s₂ t s₂' →
    ∀ i s₁, match_states i s₁ s₂ → safe L₁ s₁ →
    ∃ i' s₁',
      (L₁.Plus s₁ t s₁' ∨ (L₁.Star s₁ t s₁' ∧ order i' i)) ∧
      match_states i' s₁' s₂'
  bsim_public_preserved : ∀ id,
    L₂.symbolenv.public_symbol id = L₁.symbolenv.public_symbol id

/-- `Smallstep.backward_simulation`. -/
inductive BackwardSimulation (L₁ L₂ : Semantics) : Prop where
  | intro (Index : Type) (order : Index → Index → Prop)
      (match_states : Index → L₁.State → L₂.State → Prop)
      (props : BSimProperties L₁ L₂ Index order match_states) :
      BackwardSimulation L₁ L₂

/-- `Smallstep.bsim_simulation'`: alternate backward-simulation diagram. -/
theorem bsim_simulation' {L₁ L₂ : Semantics} {Index : Type}
    {order : Index → Index → Prop}
    {match_states : Index → L₁.State → L₂.State → Prop}
    (P : BSimProperties L₁ L₂ Index order match_states)
    {i : Index} {s₂ s₂' : L₂.State} {t : Trace}
    (hs : L₂.Step s₂ t s₂') {s₁ : L₁.State}
    (hm : match_states i s₁ s₂) (hsafe : safe L₁ s₁) :
    (∃ i' s₁', L₁.Plus s₁ t s₁' ∧ match_states i' s₁' s₂') ∨
    (∃ i', order i' i ∧ t = E0 ∧ match_states i' s₁ s₂') := by
  rcases P.bsim_simulation s₂ t s₂' hs i s₁ hm hsafe with
    ⟨i', s₁', hrun, hmatch⟩
  rcases hrun with hplus | ⟨hstar, hlt⟩
  · exact Or.inl ⟨i', s₁', hplus, hmatch⟩
  · rcases star_inv L₁.step hstar with ⟨⟨hstate, ht⟩⟩ | hplus
    · subst s₁'
      exact Or.inr ⟨i', hlt, ht, hmatch⟩
    · exact Or.inl ⟨i', s₁', hplus, hmatch⟩

/-- `Smallstep.backward_simulation_plus`: a backward diagram in which every
    target step is matched by one or more source steps induces a backward
    simulation. -/
theorem backward_simulation_plus {L₁ L₂ : Semantics}
    (public_preserved : ∀ id,
      L₂.symbolenv.public_symbol id = L₁.symbolenv.public_symbol id)
    (match_states : L₁.State → L₂.State → Prop)
    (initial_states_exist : ∀ s₁, L₁.initial_state s₁ →
      ∃ s₂, L₂.initial_state s₂)
    (match_initial_states : ∀ s₁ s₂,
      L₁.initial_state s₁ → L₂.initial_state s₂ →
      ∃ s₁', L₁.initial_state s₁' ∧ match_states s₁' s₂)
    (match_final_states : ∀ s₁ s₂ r,
      match_states s₁ s₂ → L₂.final_state s₂ r →
      L₁.final_state s₁ r)
    (progress : ∀ s₁ s₂,
      match_states s₁ s₂ → safe L₁ s₁ →
      (∃ r, L₂.final_state s₂ r) ∨ (∃ t s₂', L₂.Step s₂ t s₂'))
    (simulation : ∀ s₂ t s₂', L₂.Step s₂ t s₂' →
      ∀ s₁, match_states s₁ s₂ → safe L₁ s₁ →
      ∃ s₁', L₁.Plus s₁ t s₁' ∧ match_states s₁' s₂') :
    BackwardSimulation L₁ L₂ := by
  let order : Unit → Unit → Prop := fun _ _ => False
  let indexedMatch : Unit → L₁.State → L₂.State → Prop :=
    fun _ => match_states
  apply BackwardSimulation.intro Unit order indexedMatch
  constructor
  · exact WellFounded.intro fun _ => Acc.intro _ fun _ h => False.elim h
  · exact initial_states_exist
  · intro s₁ s₂ hi₁ hi₂
    rcases match_initial_states s₁ s₂ hi₁ hi₂ with ⟨s₁', hi₁', hm⟩
    exact ⟨(), s₁', hi₁', hm⟩
  · intro _ s₁ s₂ r hm _ hf
    exact ⟨s₁, .refl s₁, match_final_states s₁ s₂ r hm hf⟩
  · intro _ s₁ s₂ hm hs
    exact progress s₁ s₂ hm hs
  · intro s₂ t s₂' hstep _ s₁ hm hs
    rcases simulation s₂ t s₂' hstep s₁ hm hs with ⟨s₁', hp, hm'⟩
    exact ⟨(), s₁', Or.inl hp, hm'⟩
  · exact public_preserved

/-! ## Backward simulation of transition sequences -/

/-- `Smallstep.bsim_E0_star`: a finite silent target execution can be
    simulated by a finite silent source execution. -/
theorem bsim_E0_star {L₁ L₂ : Semantics} {Index : Type}
    {order : Index → Index → Prop}
    {match_states : Index → L₁.State → L₂.State → Prop}
    (P : BSimProperties L₁ L₂ Index order match_states)
    {s₂ s₂' : L₂.State} (hstar : L₂.Star s₂ E0 s₂')
    {i : Index} {s₁ : L₁.State}
    (hm : match_states i s₁ s₂) (hsafe : safe L₁ s₁) :
    ∃ i' s₁', L₁.Star s₁ E0 s₁' ∧ match_states i' s₁' s₂' := by
  let Q : L₂.State → L₂.State → Prop := fun s s' =>
    ∀ i s₁, match_states i s₁ s → safe L₁ s₁ →
      ∃ i' s₁', L₁.Star s₁ E0 s₁' ∧ match_states i' s₁' s'
  apply star_E0_ind L₂.step Q ?_ ?_ hstar i s₁ hm hsafe
  · intro s i s₁ hm _
    exact ⟨i, s₁, .refl s₁, hm⟩
  · intro s s' s'' hstep ih i s₁ hm hsafe
    rcases P.bsim_simulation s E0 s' hstep i s₁ hm hsafe with
      ⟨i', s₁', hrun, hm'⟩
    have hstar₁ : L₁.Star s₁ E0 s₁' := by
      rcases hrun with hplus | ⟨hstar, _⟩
      · exact plus_star L₁.step hplus
      · exact hstar
    rcases ih i' s₁' hm' (star_safe L₁ hstar₁ hsafe) with
      ⟨i'', s₁'', htail, hm''⟩
    exact ⟨i'', s₁'',
      star_trans L₁.step hstar₁ htail (E0_left E0).symm, hm''⟩

/-- `Smallstep.bsim_safe`: backward simulation preserves safety. -/
theorem bsim_safe {L₁ L₂ : Semantics} {Index : Type}
    {order : Index → Index → Prop}
    {match_states : Index → L₁.State → L₂.State → Prop}
    (P : BSimProperties L₁ L₂ Index order match_states)
    {i : Index} {s₁ : L₁.State} {s₂ : L₂.State}
    (hm : match_states i s₁ s₂) (hsafe : safe L₁ s₁) : safe L₂ s₂ := by
  intro s₂' hstar
  rcases bsim_E0_star P hstar hm hsafe with ⟨i', s₁', hstar₁, hm'⟩
  exact P.bsim_progress i' s₁' s₂' hm' (star_safe L₁ hstar₁ hsafe)

/-- `Smallstep.bsim_E0_plus`: a nonempty silent target execution either
    produces source progress or strictly decreases the simulation index. -/
theorem bsim_E0_plus {L₁ L₂ : Semantics} {Index : Type}
    {order : Index → Index → Prop}
    {match_states : Index → L₁.State → L₂.State → Prop}
    (P : BSimProperties L₁ L₂ Index order match_states)
    {s₂ s₂' : L₂.State} {t : Trace} (hplus : L₂.Plus s₂ t s₂')
    (ht : t = E0) {i : Index} {s₁ : L₁.State}
    (hm : match_states i s₁ s₂) (hsafe : safe L₁ s₁) :
    (∃ i' s₁', L₁.Plus s₁ E0 s₁' ∧ match_states i' s₁' s₂') ∨
    (∃ i', Relation.TransGen order i' i ∧ match_states i' s₁ s₂') := by
  subst t
  cases hplus with
  | left hstep htail htrace =>
    rename_i s₂mid t₁ t₂
    have hz := Eapp_E0_inv htrace.symm
    rw [hz.1] at hstep
    rw [hz.2] at htail
    let Q : L₂.State → L₂.State → Prop := fun s s' =>
      ∀ i s₁, match_states i s₁ s → safe L₁ s₁ →
        (∃ i' s₁', L₁.Plus s₁ E0 s₁' ∧ match_states i' s₁' s') ∨
        (∃ i', (i' = i ∨ Relation.TransGen order i' i) ∧
          match_states i' s₁ s')
    have htail_sim : Q s₂mid s₂' := by
      apply star_E0_ind L₂.step Q ?_ ?_ htail
      · intro s i s₁ hm _
        exact Or.inr ⟨i, Or.inl rfl, hm⟩
      · intro s s' s'' hstep ih i s₁ hm hsafe
        rcases bsim_simulation' P hstep hm hsafe with
          ⟨i', s₁', hplus, hm'⟩ | ⟨i', horder, _, hm'⟩
        · rcases ih i' s₁' hm'
              (star_safe L₁ (plus_star L₁.step hplus) hsafe) with
            ⟨i'', s₁'', hplus', hm''⟩ | ⟨i'', _, hm''⟩
          · exact Or.inl ⟨i'', s₁'',
              plus_trans L₁.step hplus hplus' (E0_left E0).symm, hm''⟩
          · exact Or.inl ⟨i'', s₁', hplus, hm''⟩
        · rcases ih i' s₁ hm' hsafe with
            hprogress | ⟨i'', horders, hm''⟩
          · exact Or.inl hprogress
          · rcases horders with rfl | horders
            · exact Or.inr ⟨i'', Or.inr (.single horder), hm''⟩
            · exact Or.inr ⟨i'', Or.inr (.tail horders horder), hm''⟩
    rcases bsim_simulation' P hstep hm hsafe with
      ⟨i', s₁', hplus, hm'⟩ | ⟨i', horder, _, hm'⟩
    · rcases htail_sim i' s₁' hm'
          (star_safe L₁ (plus_star L₁.step hplus) hsafe) with
        ⟨i'', s₁'', hplus', hm''⟩ | ⟨i'', _, hm''⟩
      · exact Or.inl ⟨i'', s₁'',
          plus_trans L₁.step hplus hplus' (E0_left E0).symm, hm''⟩
      · exact Or.inl ⟨i'', s₁', hplus, hm''⟩
    · rcases htail_sim i' s₁ hm' hsafe with
        hprogress | ⟨i'', horders, hm''⟩
      · exact Or.inl hprogress
      · rcases horders with rfl | horders
        · exact Or.inr ⟨i'', .single horder, hm''⟩
        · exact Or.inr ⟨i'', .tail horders horder, hm''⟩

/-- `Smallstep.star_non_E0_split`: a finite execution with one observable
    event consists of a silent prefix, one observable step, and a silent
    suffix. -/
theorem star_non_E0_split {L : Semantics} {s s' : L.State} {t : Trace}
    (hstar : L.Star s t s') (hlen : t.length = 1) :
    ∃ sx sy, L.Star s E0 sx ∧ L.Step sx t sy ∧ L.Star sy E0 s' := by
  induction hstar with
  | refl => simp [E0] at hlen
  | @step _ _ _ t₁ t₂ ttotal hstep htail htrace ih =>
    subst ttotal
    have heither : t₁ = E0 ∨ t₂ = E0 := by
      cases t₁ with
      | nil => exact Or.inl rfl
      | cons e t₁' =>
        right
        cases t₂ with
        | nil => rfl
        | cons e' t₂' => simp [Eapp] at hlen
    rcases heither with ht₁ | ht₂
    · subst t₁
      have hlen₂ : t₂.length = 1 := by simpa using hlen
      rcases ih hlen₂ with ⟨sx, sy, hprefix, hvisible, hsuffix⟩
      exact ⟨sx, sy, .step hstep hprefix (E0_left E0).symm,
        by simpa using hvisible, hsuffix⟩
    · subst t₂
      exact ⟨_, _, .refl _, by simpa using hstep, htail⟩

/-- `Smallstep.single_events`. -/
def single_events (L : Semantics) : Prop :=
  ∀ s t s', L.Step s t s' → t.length ≤ 1

/-! ## Composing backward simulations -/

/-- `Smallstep.bb_index`: indices for a composite backward simulation. -/
abbrev bb_index (Index Index' : Type) : Type := Index × Index'

/-- `Smallstep.bb_order`: lexicographic order used by a composite backward
    simulation. -/
def bb_order {Index Index' : Type}
    (order : Index → Index → Prop) (order' : Index' → Index' → Prop) :
    bb_index Index Index' → bb_index Index Index' → Prop :=
  Prod.Lex (Relation.TransGen order) order'

/-- `Smallstep.bb_match_states`: composite matching through a silently
    reachable state of the intermediate semantics. -/
inductive bb_match_states (L₁ L₂ L₃ : Semantics)
    {Index Index' : Type}
    (match_states : Index → L₁.State → L₂.State → Prop)
    (match_states' : Index' → L₂.State → L₃.State → Prop) :
    bb_index Index Index' → L₁.State → L₃.State → Prop where
  | bb_match_later {i₁ : Index} {i₂ : Index'}
      {s₁ : L₁.State} {s₃ : L₃.State} {s₂x s₂y : L₂.State} :
      match_states i₁ s₁ s₂x → L₂.Star s₂x E0 s₂y →
      match_states' i₂ s₂y s₃ →
      bb_match_states L₁ L₂ L₃ match_states match_states' (i₁, i₂) s₁ s₃

/-- `Smallstep.bb_match_at`: compose matches that meet at the same
    intermediate state. -/
theorem bb_match_at {L₁ L₂ L₃ : Semantics} {Index Index' : Type}
    {match_states : Index → L₁.State → L₂.State → Prop}
    {match_states' : Index' → L₂.State → L₃.State → Prop}
    {i₁ : Index} {i₂ : Index'} {s₁ : L₁.State} {s₃ : L₃.State}
    {s₂ : L₂.State} (hm₁₂ : match_states i₁ s₁ s₂)
    (hm₂₃ : match_states' i₂ s₂ s₃) :
    bb_match_states L₁ L₂ L₃ match_states match_states' (i₁, i₂) s₁ s₃ := by
  exact .bb_match_later hm₁₂ (.refl s₂) hm₂₃

/-- `Smallstep.bb_simulation_base`: compose the two backward-simulation
    diagrams when their matches meet at the same intermediate state. -/
theorem bb_simulation_base {L₁ L₂ L₃ : Semantics}
    (L₃_single_events : single_events L₃)
    {Index Index' : Type} {order : Index → Index → Prop}
    {order' : Index' → Index' → Prop}
    {match_states : Index → L₁.State → L₂.State → Prop}
    {match_states' : Index' → L₂.State → L₃.State → Prop}
    (S₁₂ : BSimProperties L₁ L₂ Index order match_states)
    (S₂₃ : BSimProperties L₂ L₃ Index' order' match_states')
    {s₃ s₃' : L₃.State} {t : Trace} (hstep₃ : L₃.Step s₃ t s₃')
    {i₁ : Index} {s₁ : L₁.State} {i₂ : Index'} {s₂ : L₂.State}
    (hm₁₂ : match_states i₁ s₁ s₂) (hm₂₃ : match_states' i₂ s₂ s₃)
    (hsafe : safe L₁ s₁) :
    ∃ i' s₁',
      (L₁.Plus s₁ t s₁' ∨
        (L₁.Star s₁ t s₁' ∧ bb_order order order' i' (i₁, i₂))) ∧
      bb_match_states L₁ L₂ L₃ match_states match_states' i' s₁' s₃' := by
  have hsafe₂ : safe L₂ s₂ := bsim_safe S₁₂ hm₁₂ hsafe
  rcases bsim_simulation' S₂₃ hstep₃ hm₂₃ hsafe₂ with
    ⟨i₂', s₂', hplus₂, hm₂₃'⟩ | ⟨i₂', horder₂, ht, hm₂₃'⟩
  · have htshape : t = E0 ∨ t.length = 1 := by
      have hlen := L₃_single_events s₃ t s₃' hstep₃
      cases t with
      | nil => exact Or.inl rfl
      | cons e tail =>
        right
        cases tail with
        | nil => rfl
        | cons e' tail' => simp at hlen
    rcases htshape with ht | hlen
    · subst t
      rcases bsim_E0_plus S₁₂ hplus₂ rfl hm₁₂ hsafe with
        ⟨i₁', s₁', hplus₁, hm₁₂'⟩ | ⟨i₁', horder₁, hm₁₂'⟩
      · exact ⟨(i₁', i₂'), s₁', Or.inl hplus₁,
          bb_match_at hm₁₂' hm₂₃'⟩
      · exact ⟨(i₁', i₂'), s₁,
          Or.inr ⟨.refl s₁, Prod.Lex.left i₂' i₂ horder₁⟩,
          bb_match_at hm₁₂' hm₂₃'⟩
    · rcases star_non_E0_split (plus_star L₂.step hplus₂) hlen with
        ⟨s₂x, s₂y, hprefix₂, hvisible₂, hsuffix₂⟩
      rcases bsim_E0_star S₁₂ hprefix₂ hm₁₂ hsafe with
        ⟨i₁', s₁x, hprefix₁, hm₁₂x⟩
      rcases bsim_simulation' S₁₂ hvisible₂ hm₁₂x
          (star_safe L₁ hprefix₁ hsafe) with
        ⟨i₁'', s₁y, hvisible₁, hm₁₂y⟩ | ⟨_, _, ht, _⟩
      · exact ⟨(i₁'', i₂'), s₁y,
          Or.inl (star_plus_trans L₁.step hprefix₁ hvisible₁ (E0_left t).symm),
          .bb_match_later hm₁₂y hsuffix₂ hm₂₃'⟩
      · rw [ht] at hlen
        simp [E0] at hlen
  · subst t
    exact ⟨(i₁, i₂'), s₁,
      Or.inr ⟨.refl s₁, Prod.Lex.right i₁ horder₂⟩,
      bb_match_at hm₁₂ hm₂₃'⟩

/-- `Smallstep.bb_simulation`: simulation diagram for a composite backward
    match, including a delayed silent execution in the intermediate
    semantics. -/
theorem bb_simulation {L₁ L₂ L₃ : Semantics}
    (L₃_single_events : single_events L₃)
    {Index Index' : Type} {order : Index → Index → Prop}
    {order' : Index' → Index' → Prop}
    {match_states : Index → L₁.State → L₂.State → Prop}
    {match_states' : Index' → L₂.State → L₃.State → Prop}
    (S₁₂ : BSimProperties L₁ L₂ Index order match_states)
    (S₂₃ : BSimProperties L₂ L₃ Index' order' match_states')
    {s₃ s₃' : L₃.State} {t : Trace} (hstep₃ : L₃.Step s₃ t s₃')
    {i : bb_index Index Index'} {s₁ : L₁.State}
    (hm : bb_match_states L₁ L₂ L₃ match_states match_states' i s₁ s₃)
    (hsafe : safe L₁ s₁) :
    ∃ i' s₁',
      (L₁.Plus s₁ t s₁' ∨
        (L₁.Star s₁ t s₁' ∧ bb_order order order' i' i)) ∧
      bb_match_states L₁ L₂ L₃ match_states match_states' i' s₁' s₃' := by
  cases hm with
  | bb_match_later hm₁₂ hmiddle hm₂₃ =>
    rcases star_inv L₂.step hmiddle with ⟨hstate, _⟩ | hplus₂
    · cases hstate
      exact bb_simulation_base L₃_single_events S₁₂ S₂₃ hstep₃ hm₁₂ hm₂₃ hsafe
    · rcases bsim_E0_plus S₁₂ hplus₂ rfl hm₁₂ hsafe with
        ⟨i₁', s₁', hplus₁, hm₁₂'⟩ | ⟨i₁', horder₁, hm₁₂'⟩
      · rcases bb_simulation_base L₃_single_events S₁₂ S₂₃ hstep₃
            hm₁₂' hm₂₃ (star_safe L₁ (plus_star L₁.step hplus₁) hsafe) with
          ⟨i'', s₁'', hrun, hm'⟩
        rcases hrun with hplus | ⟨hstar, _⟩
        · exact ⟨i'', s₁'',
            Or.inl (plus_star_trans L₁.step hplus₁ (plus_star L₁.step hplus)
              (E0_left t).symm), hm'⟩
        · exact ⟨i'', s₁'',
            Or.inl (plus_star_trans L₁.step hplus₁ hstar (E0_left t).symm), hm'⟩
      · rcases bb_simulation_base L₃_single_events S₁₂ S₂₃ hstep₃
            hm₁₂' hm₂₃ hsafe with ⟨i'', s₁'', hrun, hm'⟩
        rcases hrun with hplus | ⟨hstar, hbborder⟩
        · exact ⟨i'', s₁'', Or.inl hplus, hm'⟩
        · refine ⟨i'', s₁'', Or.inr ⟨hstar, ?_⟩, hm'⟩
          cases hbborder with
          | left b₁ b₂ hfirst =>
            exact Prod.Lex.left _ _ (Relation.TransGen.trans hfirst horder₁)
          | right a hsecond =>
            exact Prod.Lex.left _ _ horder₁

/-- `Smallstep.compose_backward_simulation`: backward simulations compose
    when the final semantics has single-event transitions. -/
theorem compose_backward_simulation {L₁ L₂ L₃ : Semantics}
    (L₃_single_events : single_events L₃)
    (S₁₂ : BackwardSimulation L₁ L₂) (S₂₃ : BackwardSimulation L₂ L₃) :
    BackwardSimulation L₁ L₃ := by
  cases S₁₂ with
  | intro Index order match_states P₁₂ =>
    cases S₂₃ with
    | intro Index' order' match_states' P₂₃ =>
      apply BackwardSimulation.intro (bb_index Index Index')
        (bb_order order order')
        (bb_match_states L₁ L₂ L₃ match_states match_states')
      constructor
      · apply WellFounded.intro
        intro i
        rcases i with ⟨i₁, i₂⟩
        exact Prod.lexAccessible
          (P₁₂.bsim_order_wf.transGen.apply i₁)
          (fun i₂ => P₂₃.bsim_order_wf.apply i₂) i₂
      · intro s₁ hi₁
        rcases P₁₂.bsim_initial_states_exist s₁ hi₁ with ⟨s₂, hi₂⟩
        exact P₂₃.bsim_initial_states_exist s₂ hi₂
      · intro s₁ s₃ hi₁ hi₃
        rcases P₁₂.bsim_initial_states_exist s₁ hi₁ with ⟨s₂, hi₂⟩
        rcases P₂₃.bsim_match_initial_states s₂ s₃ hi₂ hi₃ with
          ⟨i₂, s₂', hi₂', hm₂₃⟩
        rcases P₁₂.bsim_match_initial_states s₁ s₂' hi₁ hi₂' with
          ⟨i₁, s₁', hi₁', hm₁₂⟩
        exact ⟨(i₁, i₂), s₁', hi₁', bb_match_at hm₁₂ hm₂₃⟩
      · intro _ s₁ s₃ r hm hsafe hfinal₃
        cases hm with
        | bb_match_later hm₁₂ hmiddle hm₂₃ =>
          have hsafe₂x := bsim_safe P₁₂ hm₁₂ hsafe
          have hsafe₂y := star_safe L₂ hmiddle hsafe₂x
          rcases P₂₃.bsim_match_final_states _ _ _ r hm₂₃ hsafe₂y hfinal₃ with
            ⟨s₂', htail₂, hfinal₂⟩
          have hstar₂ := star_trans L₂.step hmiddle htail₂ (E0_left E0).symm
          rcases bsim_E0_star P₁₂ hstar₂ hm₁₂ hsafe with
            ⟨i₁', s₁', hstar₁, hm₁₂'⟩
          rcases P₁₂.bsim_match_final_states i₁' s₁' s₂' r hm₁₂'
              (star_safe L₁ hstar₁ hsafe) hfinal₂ with
            ⟨s₁'', htail₁, hfinal₁⟩
          exact ⟨s₁'',
            star_trans L₁.step hstar₁ htail₁ (E0_left E0).symm, hfinal₁⟩
      · intro _ s₁ s₃ hm hsafe
        cases hm with
        | bb_match_later hm₁₂ hmiddle hm₂₃ =>
          exact P₂₃.bsim_progress _ _ _ hm₂₃
            (star_safe L₂ hmiddle (bsim_safe P₁₂ hm₁₂ hsafe))
      · intro s₃ t s₃' hstep₃ i s₁ hm hsafe
        exact bb_simulation L₃_single_events P₁₂ P₂₃ hstep₃ hm hsafe
      · intro id
        calc
          L₃.symbolenv.public_symbol id = L₂.symbolenv.public_symbol id :=
            P₂₃.bsim_public_preserved id
          _ = L₁.symbolenv.public_symbol id := P₁₂.bsim_public_preserved id

/-! ## Receptiveness and determinacy -/

/-- `Smallstep.receptive`. -/
structure Receptive (L : Semantics) : Prop where
  sr_receptive : ∀ s t₁ s₁ t₂,
    L.Step s t₁ s₁ → MatchTraces L.symbolenv t₁ t₂ →
    ∃ s₂, L.Step s t₂ s₂
  sr_traces : single_events L

/-- `Smallstep.determinate`. -/
structure Determinate (L : Semantics) : Prop where
  sd_determ : ∀ s t₁ s₁ t₂ s₂,
    L.Step s t₁ s₁ → L.Step s t₂ s₂ →
    MatchTraces L.symbolenv t₁ t₂ ∧ (t₁ = t₂ → s₁ = s₂)
  sd_traces : single_events L
  sd_initial_determ : ∀ s₁ s₂,
    L.initial_state s₁ → L.initial_state s₂ → s₁ = s₂
  sd_final_nostep : ∀ s r,
    L.final_state s r → nostep L.step L.globalenv s
  sd_final_determ : ∀ s r₁ r₂,
    L.final_state s r₁ → L.final_state s r₂ → r₁ = r₂

/-- `Smallstep.sd_determ_1`. -/
theorem Determinate.sd_determ_1 {L : Semantics} (D : Determinate L)
    {s t₁ s₁ t₂ s₂} (h₁ : L.Step s t₁ s₁) (h₂ : L.Step s t₂ s₂) :
    MatchTraces L.symbolenv t₁ t₂ :=
  (D.sd_determ s t₁ s₁ t₂ s₂ h₁ h₂).1

/-- `Smallstep.sd_determ_2`. -/
theorem Determinate.sd_determ_2 {L : Semantics} (D : Determinate L)
    {s t s₁ s₂} (h₁ : L.Step s t s₁) (h₂ : L.Step s t s₂) : s₁ = s₂ :=
  (D.sd_determ s t s₁ t s₂ h₁ h₂).2 rfl

/-- `Smallstep.sd_determ_3`: any step competing with a silent step is the
    same silent transition. -/
theorem Determinate.sd_determ_3 {L : Semantics} (D : Determinate L)
    {s t s₁ s₂} (h₁ : L.Step s t s₁) (h₂ : L.Step s E0 s₂) :
    t = E0 ∧ s₁ = s₂ := by
  have hd := D.sd_determ s t s₁ E0 s₂ h₁ h₂
  have hm := hd.1
  cases hm
  exact ⟨rfl, hd.2 rfl⟩
/-! ## Forward simulation with bounded eventual progress -/

/-- `Smallstep.forward_simulation_eventually`. -/
theorem forward_simulation_eventually {L₁ L₂ : Semantics} {Index : Type}
    {order : Index → Index → Prop}
    {match_states : Index → L₁.State → L₂.State → Prop}
    (order_wf : WellFounded order)
    (initial_states : ∀ s₁, L₁.initial_state s₁ →
      ∃ i s₂, L₂.initial_state s₂ ∧ match_states i s₁ s₂)
    (final_states : ∀ i s₁ s₂ r,
      match_states i s₁ s₂ → L₁.final_state s₁ r →
      L₂.final_state s₂ r)
    (simulation : ∀ s₁ t s₁', L₁.Step s₁ t s₁' →
      ∀ i s₂, match_states i s₁ s₂ →
      ∃ n i' s₂',
        (L₂.Plus s₂ t s₂' ∨
          (L₂.Star s₂ t s₂' ∧ order i' i)) ∧
        Eventually L₁.step L₁.final_state L₁.globalenv n s₁'
          (fun s₁'' => match_states i' s₁'' s₂'))
    (public_preserved : ∀ id,
      L₂.symbolenv.public_symbol id = L₁.symbolenv.public_symbol id) :
    ForwardSimulation L₁ L₂ := by
  apply ForwardSimulation.intro (Index × Nat)
    (Prod.Lex order Nat.lt)
    (fun i s₁ s₂ =>
      Eventually L₁.step L₁.final_state L₁.globalenv i.2 s₁
        (fun s₁'' => match_states i.1 s₁'' s₂))
  constructor
  · apply WellFounded.intro
    intro i
    rcases i with ⟨i, n⟩
    exact Prod.lexAccessible (order_wf.apply i)
      (fun n => Nat.lt_wfRel.wf.apply n) n
  · intro s₁ hinitial
    rcases initial_states s₁ hinitial with ⟨i, s₂, hinitial₂, hmatch⟩
    exact ⟨(i, 0), s₂, hinitial₂, .now s₁ _ hmatch⟩
  · intro i s₁ s₂ r heventual hfinal
    rcases i with ⟨i, n⟩
    change Eventually L₁.step L₁.final_state L₁.globalenv n s₁
      (fun s₁'' => match_states i s₁'' s₂) at heventual
    cases heventual with
    | now _ _ hmatch => exact final_states i s₁ s₂ r hmatch hfinal
    | later _ _ _ hnotfinal _ _ => exact (hnotfinal r hfinal).elim
  · intro s₁ t s₁' hstep i s₂ heventual
    rcases i with ⟨i, n⟩
    change Eventually L₁.step L₁.final_state L₁.globalenv n s₁
      (fun s₁'' => match_states i s₁'' s₂) at heventual
    cases heventual with
    | now _ _ hmatch =>
        rcases simulation s₁ t s₁' hstep i s₂ hmatch with
          ⟨n, i', s₂', hrun, heventual'⟩
        refine ⟨(i', n), s₂', ?_, heventual'⟩
        rcases hrun with hplus | ⟨hstar, horder⟩
        · exact Or.inl hplus
        · exact Or.inr ⟨hstar, Prod.Lex.left n 0 horder⟩
    | later n _ _ _ hsilent hnext =>
        have ht : t = E0 := hsilent t s₁' hstep
        subst t
        exact ⟨(i, n), s₂,
          Or.inr ⟨Star.refl s₂, Prod.Lex.right i (Nat.lt_succ_self n)⟩,
          hnext E0 s₁' hstep⟩
  · exact public_preserved

/-! ## Simplified eventual diagrams -/

/-- `Smallstep.forward_simulation_eventually_plus`. -/
theorem forward_simulation_eventually_plus {L₁ L₂ : Semantics}
    (public_preserved : ∀ id,
      L₂.symbolenv.public_symbol id = L₁.symbolenv.public_symbol id)
    (match_states : L₁.State → L₂.State → Prop)
    (initial_states : ∀ s₁, L₁.initial_state s₁ →
      ∃ s₂, L₂.initial_state s₂ ∧ match_states s₁ s₂)
    (final_states : ∀ s₁ s₂ r,
      match_states s₁ s₂ → L₁.final_state s₁ r →
      L₂.final_state s₂ r)
    (simulation : ∀ s₁ t s₁', L₁.Step s₁ t s₁' →
      ∀ s₂, match_states s₁ s₂ →
      ∃ n s₂', L₂.Plus s₂ t s₂' ∧
        Eventually L₁.step L₁.final_state L₁.globalenv n s₁'
          (fun s₁'' => match_states s₁'' s₂')) :
    ForwardSimulation L₁ L₂ := by
  apply forward_simulation_eventually (L₁ := L₁) (L₂ := L₂)
    (order := Nat.lt) (match_states := fun _ => match_states)
    Nat.lt_wfRel.wf
  · intro s₁ hinitial
    rcases initial_states s₁ hinitial with ⟨s₂, hinitial₂, hmatch⟩
    exact ⟨0, s₂, hinitial₂, hmatch⟩
  · intro _ s₁ s₂ r hmatch hfinal
    exact final_states s₁ s₂ r hmatch hfinal
  · intro s₁ t s₁' hstep _ s₂ hmatch
    rcases simulation s₁ t s₁' hstep s₂ hmatch with
      ⟨n, s₂', hplus, heventual⟩
    exact ⟨n, 0, s₂', Or.inl hplus, heventual⟩
  · exact public_preserved

/-- `Smallstep.forward_simulation_eventually_star_wf`. -/
theorem forward_simulation_eventually_star_wf {L₁ L₂ : Semantics}
    (public_preserved : ∀ id,
      L₂.symbolenv.public_symbol id = L₁.symbolenv.public_symbol id)
    (match_states : L₁.State → L₂.State → Prop)
    (initial_states : ∀ s₁, L₁.initial_state s₁ →
      ∃ s₂, L₂.initial_state s₂ ∧ match_states s₁ s₂)
    (final_states : ∀ s₁ s₂ r,
      match_states s₁ s₂ → L₁.final_state s₁ r →
      L₂.final_state s₂ r)
    (order : L₁.State → L₁.State → Prop)
    (order_wf : WellFounded order)
    (simulation : ∀ s₁ t s₁', L₁.Step s₁ t s₁' →
      ∀ s₂, match_states s₁ s₂ →
        (∃ s₂',
          (L₂.Plus s₂ t s₂' ∨
            (L₂.Star s₂ t s₂' ∧ order s₁' s₁)) ∧
          match_states s₁' s₂') ∨
        (∃ n s₂', L₂.Plus s₂ t s₂' ∧
          Eventually L₁.step L₁.final_state L₁.globalenv n s₁'
            (fun s₁'' => match_states s₁'' s₂'))) :
    ForwardSimulation L₁ L₂ := by
  apply ForwardSimulation.intro (Nat × L₁.State)
    (Prod.Lex Nat.lt order)
    (fun i s₁ s₂ => i.2 = s₁ ∧
      Eventually L₁.step L₁.final_state L₁.globalenv i.1 s₁
        (fun s₁'' => match_states s₁'' s₂))
  constructor
  · apply WellFounded.intro
    intro i
    rcases i with ⟨n, s₁⟩
    exact Prod.lexAccessible (Nat.lt_wfRel.wf.apply n)
      (fun s₁ => order_wf.apply s₁) s₁
  · intro s₁ hinitial
    rcases initial_states s₁ hinitial with ⟨s₂, hinitial₂, hmatch⟩
    exact ⟨(0, s₁), s₂, hinitial₂, rfl, .now s₁ _ hmatch⟩
  · intro i s₁ s₂ r hmatch hfinal
    rcases i with ⟨n, s₁'⟩
    rcases hmatch with ⟨heq, heventual⟩
    subst s₁
    cases heventual with
    | now _ _ hmatch => exact final_states s₁' s₂ r hmatch hfinal
    | later _ _ _ hnotfinal _ _ => exact (hnotfinal r hfinal).elim
  · intro s₁ t s₁' hstep i s₂ hmatch
    rcases i with ⟨n, s₁''⟩
    rcases hmatch with ⟨heq, heventual⟩
    subst s₁
    cases heventual with
    | now _ _ hmatch =>
        rcases simulation s₁'' t s₁' hstep s₂ hmatch with
          ⟨s₂', hrun, hmatch'⟩ | ⟨n, s₂', hplus, heventual'⟩
        · refine ⟨(0, s₁'), s₂', ?_, rfl, .now s₁' _ hmatch'⟩
          rcases hrun with hplus | ⟨hstar, horder⟩
          · exact Or.inl hplus
          · exact Or.inr ⟨hstar, Prod.Lex.right 0 horder⟩
        · exact ⟨(n, s₁'), s₂', Or.inl hplus, rfl, heventual'⟩
    | later n _ _ _ hsilent hnext =>
        have ht : t = E0 := hsilent t s₁' hstep
        subst t
        exact ⟨(n, s₁'), s₂,
          Or.inr ⟨Star.refl s₂,
            Prod.Lex.left s₁' s₁'' (Nat.lt_succ_self n)⟩,
          rfl, hnext E0 s₁' hstep⟩
  · exact public_preserved

/-- `Smallstep.forward_simulation_eventually_star`. -/
theorem forward_simulation_eventually_star {L₁ L₂ : Semantics}
    (public_preserved : ∀ id,
      L₂.symbolenv.public_symbol id = L₁.symbolenv.public_symbol id)
    (match_states : L₁.State → L₂.State → Prop)
    (initial_states : ∀ s₁, L₁.initial_state s₁ →
      ∃ s₂, L₂.initial_state s₂ ∧ match_states s₁ s₂)
    (final_states : ∀ s₁ s₂ r,
      match_states s₁ s₂ → L₁.final_state s₁ r →
      L₂.final_state s₂ r)
    (measure : L₁.State → Nat)
    (simulation : ∀ s₁ t s₁', L₁.Step s₁ t s₁' →
      ∀ s₂, match_states s₁ s₂ →
        (∃ s₂',
          (L₂.Plus s₂ t s₂' ∨
            (L₂.Star s₂ t s₂' ∧ measure s₁' < measure s₁)) ∧
          match_states s₁' s₂') ∨
        (∃ n s₂', L₂.Plus s₂ t s₂' ∧
          Eventually L₁.step L₁.final_state L₁.globalenv n s₁'
            (fun s₁'' => match_states s₁'' s₂'))) :
    ForwardSimulation L₁ L₂ := by
  exact forward_simulation_eventually_star_wf public_preserved match_states
    initial_states final_states
    (fun s₁' s₁ => measure s₁' < measure s₁)
    (InvImage.wf measure Nat.lt_wfRel.wf) simulation

/-! ## Determinacy of finite executions -/

private theorem match_traces_Eapp_cancel {ge : Senv.T}
    {t₁ t₂ u₁ u₂ : Trace} (hmatch : MatchTraces ge t₁ t₂)
    (heq : t₁ ** u₁ = t₂ ** u₂) : t₁ = t₂ ∧ u₁ = u₂ := by
  cases hmatch <;> simp_all [Eapp]

/-- `Smallstep.star_determinacy`. -/
theorem star_determinacy {L : Semantics} (determinate : Determinate L)
    {s s' s'' : L.State} {t : Trace} (hrun₁ : L.Star s t s')
    (hrun₂ : L.Star s t s'') :
    L.Star s' E0 s'' ∨ L.Star s'' E0 s' := by
  induction hrun₁ generalizing s'' with
  | refl => exact Or.inl hrun₂
  | step hstep₁ htail₁ htrace₁ ih =>
      cases hrun₂ with
      | refl => exact Or.inr (.step hstep₁ htail₁ htrace₁)
      | step hstep₂ htail₂ htrace₂ =>
          have hmatch := determinate.sd_determ_1 hstep₁ hstep₂
          have hparts := match_traces_Eapp_cancel hmatch
            (htrace₁.symm.trans htrace₂)
          rcases hparts with ⟨hhead, htail⟩
          subst hhead
          subst htail
          have hstate := determinate.sd_determ_2 hstep₁ hstep₂
          subst hstate
          exact ih htail₂

/-! ## Extra simulation diagrams for determinate source languages -/

/-- `Smallstep.star_match_eventually`. -/
theorem star_match_eventually {L₁ L₂ : Semantics}
    (determinate : Determinate L₁)
    {Index : Type}
    (match_states : Index → L₁.State → L₂.State → Prop)
    {s₁ s₁' : L₁.State} (hrun : L₁.Star s₁ E0 s₁')
    {i : Index} {s₂ : L₂.State} (hmatch : match_states i s₁' s₂) :
    ∃ n, Eventually L₁.step L₁.final_state L₁.globalenv n s₁
      (fun s₁'' => match_states i s₁'' s₂) := by
  let P : L₁.State → L₁.State → Prop := fun s s' =>
    ∀ i s₂, match_states i s' s₂ →
      ∃ n, Eventually L₁.step L₁.final_state L₁.globalenv n s
        (fun s'' => match_states i s'' s₂)
  apply star_E0_ind L₁.step P ?_ ?_ hrun i s₂ hmatch
  · intro s i s₂ hmatch
    exact ⟨0, .now s _ hmatch⟩
  · intro s s' s'' hstep ih i s₂ hmatch
    rcases ih i s₂ hmatch with ⟨n, heventual⟩
    refine ⟨n + 1, .later n s _ ?_ ?_ ?_⟩
    · intro r hfinal
      exact determinate.sd_final_nostep s r hfinal E0 s' hstep
    · intro t x hx
      exact (determinate.sd_determ_3 hx hstep).1
    · intro t x hx
      have hstate := (determinate.sd_determ_3 hx hstep).2
      subst x
      exact heventual

/-- `Smallstep.forward_simulation_determ`. -/
theorem forward_simulation_determ {L₁ L₂ : Semantics}
    (L₁_determinate : Determinate L₁) {Index : Type}
    {order : Index → Index → Prop} (order_wf : WellFounded order)
    (match_states : Index → L₁.State → L₂.State → Prop)
    (match_initial_states : ∀ s₁, L₁.initial_state s₁ →
      ∃ i s₂, L₂.initial_state s₂ ∧ match_states i s₁ s₂)
    (match_final_states : ∀ i s₁ s₂ r,
      match_states i s₁ s₂ → L₁.final_state s₁ r →
      L₂.final_state s₂ r)
    (simulation : ∀ s₁ t s₁', L₁.Step s₁ t s₁' →
      ∀ i s₂, match_states i s₁ s₂ →
      ∃ s₁'' i' s₂', L₁.Star s₁' E0 s₁'' ∧
        (L₂.Plus s₂ t s₂' ∨
          (L₂.Star s₂ t s₂' ∧ order i' i)) ∧
        match_states i' s₁'' s₂')
    (public_preserved : ∀ id,
      L₂.symbolenv.public_symbol id = L₁.symbolenv.public_symbol id) :
    ForwardSimulation L₁ L₂ := by
  apply forward_simulation_eventually order_wf match_initial_states
    match_final_states ?_ public_preserved
  intro s₁ t s₁' hstep i s₂ hmatch
  rcases simulation s₁ t s₁' hstep i s₂ hmatch with
    ⟨s₁'', i', s₂', hstar, hrun, hmatch'⟩
  rcases star_match_eventually L₁_determinate match_states hstar hmatch' with
    ⟨n, heventual⟩
  exact ⟨n, i', s₂', hrun, heventual⟩

/-- `Smallstep.forward_simulation_determ_star`. -/
theorem forward_simulation_determ_star {L₁ L₂ : Semantics}
    (L₁_determinate : Determinate L₁)
    (public_preserved : ∀ id,
      L₂.symbolenv.public_symbol id = L₁.symbolenv.public_symbol id)
    (match_states : L₁.State → L₂.State → Prop)
    (match_initial_states : ∀ s₁, L₁.initial_state s₁ →
      ∃ s₂, L₂.initial_state s₂ ∧ match_states s₁ s₂)
    (match_final_states : ∀ s₁ s₂ r,
      match_states s₁ s₂ → L₁.final_state s₁ r →
      L₂.final_state s₂ r)
    (measure : L₁.State → Nat)
    (simulation : ∀ s₁ t s₁', L₁.Step s₁ t s₁' →
      ∀ s₂, match_states s₁ s₂ →
      ∃ s₁'' s₂', L₁.Star s₁' E0 s₁'' ∧
        (L₂.Plus s₂ t s₂' ∨
          (L₂.Star s₂ t s₂' ∧ measure s₁'' < measure s₁)) ∧
        match_states s₁'' s₂') :
    ForwardSimulation L₁ L₂ := by
  apply forward_simulation_determ L₁_determinate
    (order := fun s₁' s₁ => measure s₁' < measure s₁)
    (InvImage.wf measure Nat.lt_wfRel.wf)
    (fun i s₁ s₂ => i = s₁ ∧ match_states s₁ s₂)
  · intro s₁ hinitial
    rcases match_initial_states s₁ hinitial with ⟨s₂, hinitial₂, hmatch⟩
    exact ⟨s₁, s₂, hinitial₂, rfl, hmatch⟩
  · intro _ s₁ s₂ r hmatch hfinal
    exact match_final_states s₁ s₂ r hmatch.2 hfinal
  · intro s₁ t s₁' hstep i s₂ hmatch
    rcases hmatch with ⟨rfl, hmatch⟩
    rcases simulation i t s₁' hstep s₂ hmatch with
      ⟨s₁'', s₂', hstar, hrun, hmatch'⟩
    exact ⟨s₁'', s₁'', s₂', hstar, hrun, rfl, hmatch'⟩
  · exact public_preserved

/-- `Smallstep.forward_simulation_determ_plus`. -/
theorem forward_simulation_determ_plus {L₁ L₂ : Semantics}
    (L₁_determinate : Determinate L₁)
    (public_preserved : ∀ id,
      L₂.symbolenv.public_symbol id = L₁.symbolenv.public_symbol id)
    (match_states : L₁.State → L₂.State → Prop)
    (match_initial_states : ∀ s₁, L₁.initial_state s₁ →
      ∃ s₂, L₂.initial_state s₂ ∧ match_states s₁ s₂)
    (match_final_states : ∀ s₁ s₂ r,
      match_states s₁ s₂ → L₁.final_state s₁ r →
      L₂.final_state s₂ r)
    (simulation : ∀ s₁ t s₁', L₁.Step s₁ t s₁' →
      ∀ s₂, match_states s₁ s₂ →
      ∃ s₁'' s₂', L₁.Star s₁' E0 s₁'' ∧
        L₂.Plus s₂ t s₂' ∧ match_states s₁'' s₂') :
    ForwardSimulation L₁ L₂ := by
  apply forward_simulation_determ_star L₁_determinate public_preserved
    match_states match_initial_states match_final_states (fun _ => 0)
  intro s₁ t s₁' hstep s₂ hmatch
  rcases simulation s₁ t s₁' hstep s₂ hmatch with
    ⟨s₁'', s₂', hstar, hplus, hmatch'⟩
  exact ⟨s₁'', s₂', hstar, Or.inl hplus, hmatch'⟩

/-- `Smallstep.forward_simulation_determ_one`. -/
theorem forward_simulation_determ_one {L₁ L₂ : Semantics}
    (L₁_determinate : Determinate L₁)
    (public_preserved : ∀ id,
      L₂.symbolenv.public_symbol id = L₁.symbolenv.public_symbol id)
    (match_states : L₁.State → L₂.State → Prop)
    (match_initial_states : ∀ s₁, L₁.initial_state s₁ →
      ∃ s₂, L₂.initial_state s₂ ∧ match_states s₁ s₂)
    (match_final_states : ∀ s₁ s₂ r,
      match_states s₁ s₂ → L₁.final_state s₁ r →
      L₂.final_state s₂ r)
    (simulation : ∀ s₁ t s₁', L₁.Step s₁ t s₁' →
      ∀ s₂, match_states s₁ s₂ →
      ∃ s₁'' s₂', L₁.Star s₁' E0 s₁'' ∧
        L₂.Step s₂ t s₂' ∧ match_states s₁'' s₂') :
    ForwardSimulation L₁ L₂ := by
  apply forward_simulation_determ_plus L₁_determinate public_preserved
    match_states match_initial_states match_final_states
  intro s₁ t s₁' hstep s₂ hmatch
  rcases simulation s₁ t s₁' hstep s₂ hmatch with
    ⟨s₁'', s₂', hstar, hstep₂, hmatch'⟩
  exact ⟨s₁'', s₂', hstar, plus_one L₂.step hstep₂, hmatch'⟩
section ForwardToBackward

variable (L₁ L₂ : Semantics)
variable {Index : Type} {order : Index → Index → Prop}
variable {match_states : Index → L₁.State → L₂.State → Prop}
variable (FS : FSimProperties L₁ L₂ Index order match_states)
variable (L₁_receptive : Receptive L₁)
variable (L₂_determinate : Determinate L₂)

/-- `Smallstep.f2b_transitions`. -/
inductive f2b_transitions
    (match_states : Index → L₁.State → L₂.State → Prop) :
    L₁.State → L₂.State → Prop where
  | f2b_trans_final (s₁ s₁' : L₁.State) (s₂ : L₂.State) (r : Int32)
      (hstar : L₁.Star s₁ E0 s₁')
      (hfinal₁ : L₁.final_state s₁' r)
      (hfinal₂ : L₂.final_state s₂ r) :
      f2b_transitions match_states s₁ s₂

  | f2b_trans_step (s₁ : L₁.State) (s₂ s₂' : L₂.State)
      (s₁' s₁'' : L₁.State) (t : Trace) (i' i'' : Index)
      (hstar : L₁.Star s₁ E0 s₁')
      (hstep : L₁.Step s₁' t s₁'')
      (hplus : L₂.Plus s₂ t s₂')
      (hmatch : match_states i' s₁' s₂)
      (hmatch' : match_states i'' s₁'' s₂') :
      f2b_transitions match_states s₁ s₂

include FS in
/-- `Smallstep.f2b_progress`. -/
theorem f2b_progress {i : Index} {s₁ : L₁.State} {s₂ : L₂.State}
    (hmatch : match_states i s₁ s₂) (hsafe : safe L₁ s₁) :
    f2b_transitions L₁ L₂ match_states s₁ s₂ := by
  induction i using FS.fsim_order_wf.induction generalizing s₁ s₂ with
  | h i ih =>
      rcases hsafe s₁ (.refl s₁) with ⟨r, hfinal₁⟩ |
        ⟨t, s₁', hstep₁⟩
      · exact .f2b_trans_final s₁ s₁ s₂ r (.refl s₁) hfinal₁
          (FS.fsim_match_final_states i s₁ s₂ r hmatch hfinal₁)
      · rcases fsim_simulation' FS hstep₁ hmatch with
          ⟨i', s₂', hplus₂, hmatch'⟩ |
          ⟨i', horder, htrace, hmatch'⟩
        · exact .f2b_trans_step s₁ s₂ s₂' s₁ s₁' t i i'
            (.refl s₁) hstep₁ hplus₂ hmatch hmatch'
        · subst t
          have hsafe' : safe L₁ s₁' :=
            star_safe L₁ (star_one L₁.step hstep₁) hsafe
          have htrans := ih i' horder hmatch' hsafe'
          cases htrans with
          | f2b_trans_final =>
              rename_i s₁'' r hstar hfinal₁ hfinal₂
              exact .f2b_trans_final s₁ s₁'' s₂ r
                (.step hstep₁ hstar (by simp)) hfinal₁ hfinal₂
          | f2b_trans_step =>
              rename_i s₂' s₁'' s₁''' trace j j' hstar hnext hmatch₂
                hplus hmatch₁
              exact .f2b_trans_step s₁ s₂ s₂' s₁'' s₁''' trace
                j j' (.step hstep₁ hstar (by simp)) hnext hplus hmatch₁
                hmatch₂

include FS in
/-- `Smallstep.fsim_simulation_not_E0`. -/
theorem fsim_simulation_not_E0 {s₁ s₁' : L₁.State} {t : Trace}
    (hstep : L₁.Step s₁ t s₁') (hnonsilent : t ≠ E0)
    {i : Index} {s₂ : L₂.State} (hmatch : match_states i s₁ s₂) :
    ∃ i' s₂', L₂.Plus s₂ t s₂' ∧ match_states i' s₁' s₂' := by
  rcases fsim_simulation' FS hstep hmatch with
    ⟨i', s₂', hplus, hmatch'⟩ | ⟨i', horder, htrace, hmatch'⟩
  · exact ⟨i', s₂', hplus, hmatch'⟩
  · exact (hnonsilent htrace).elim

/-- `Smallstep.silent_or_not_silent`. -/
theorem silent_or_not_silent (t : Trace) : t = E0 ∨ t ≠ E0 := by
  by_cases h : t = E0
  · exact Or.inl h
  · exact Or.inr h

/-- `Smallstep.not_silent_length`. -/
theorem not_silent_length {t₁ t₂ : Trace} (hlen : (t₁ ** t₂).length ≤ 1) :
    t₁ = E0 ∨ t₂ = E0 := by
  cases t₁ with
  | nil => exact Or.inl rfl
  | cons e₁ t₁ =>
      cases t₂ with
      | nil => exact Or.inr rfl
      | cons e₂ t₂ =>
          simp [Eapp] at hlen

include FS L₂_determinate in
/-- `Smallstep.f2b_determinacy_inv`. -/
theorem f2b_determinacy_inv {s₂ s₂' s₂'' : L₂.State}
    {t' t'' : Trace} (hstep' : L₂.Step s₂ t' s₂')
    (hstep'' : L₂.Step s₂ t'' s₂'') :
    (t' = E0 ∧ t'' = E0 ∧ s₂' = s₂'') ∨
    (t' ≠ E0 ∧ t'' ≠ E0 ∧ MatchTraces L₁.symbolenv t' t'') := by
  have htraces := L₂_determinate.sd_determ_1 hstep' hstep''
  rcases silent_or_not_silent t' with hsilent' | hnonsilent'
  · subst t'
    cases htraces
    exact Or.inl ⟨rfl, rfl, L₂_determinate.sd_determ_2 hstep' hstep''⟩
  · rcases silent_or_not_silent t'' with hsilent'' | hnonsilent''
    · subst t''
      cases htraces
      exact (hnonsilent' rfl).elim
    · exact Or.inr ⟨hnonsilent', hnonsilent'',
        match_traces_preserved
          (fun id => (FS.fsim_public_preserved id).symm) htraces⟩

include FS L₂_determinate in
/-- `Smallstep.f2b_determinacy_star`. -/
theorem f2b_determinacy_star {s s₁ s₂ s₃ : L₂.State} {t : Trace}
    (hprefix : L₂.Star s E0 s₁) (hvisible : L₂.Step s₁ t s₂)
    (hnonsilent : t ≠ E0) (hrun : L₂.Star s t s₃) :
    L₂.Star s₁ t s₃ := by
  let P : L₂.State → L₂.State → Prop := fun x y =>
    ∀ {t z w}, L₂.Step y t z → t ≠ E0 → L₂.Star x t w →
      L₂.Star y t w
  apply star_E0_ind L₂.step P ?_ ?_ hprefix hvisible hnonsilent hrun
  · intro x t z w hstep hnonsilent hstar
    exact hstar
  · intro x y z hsilent ih t target final hstep hnonsilent hstar
    cases hstar with
    | refl => exact (hnonsilent rfl).elim
    | step hfirst htail htrace =>
        rcases f2b_determinacy_inv L₁ L₂ FS L₂_determinate hsilent
          hfirst with hbothSilent | hbothVisible
        · rcases hbothSilent with ⟨_, htfirst, hstate⟩
          rw [htfirst] at hfirst htrace
          cases hstate
          rw [E0_left] at htrace
          subst t
          exact ih hstep hnonsilent htail
        · exact (hbothVisible.1 rfl).elim

/-- `Smallstep.f2b_index`. -/
inductive f2b_index : Type where
  | F2BI_before (n : Nat)
  | F2BI_after (n : Nat)

/-- `Smallstep.f2b_order`. -/
inductive f2b_order : f2b_index → f2b_index → Prop where
  | f2b_order_before (n n' : Nat) (hlt : n' < n) :
      f2b_order (.F2BI_before n') (.F2BI_before n)
  | f2b_order_after (n n' : Nat) (hlt : n' < n) :
      f2b_order (.F2BI_after n') (.F2BI_after n)
  | f2b_order_switch (n n' : Nat) :
      f2b_order (.F2BI_before n') (.F2BI_after n)

/-- `Smallstep.wf_f2b_order`. -/
theorem wf_f2b_order : WellFounded f2b_order := by
  have before_acc : ∀ n, Acc f2b_order (.F2BI_before n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        constructor
        intro idx horder
        cases horder with
        | f2b_order_before _ n' hlt => exact ih n' hlt
  have after_acc : ∀ n, Acc f2b_order (.F2BI_after n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        constructor
        intro idx horder
        cases horder with
        | f2b_order_after _ n' hlt => exact ih n' hlt
        | f2b_order_switch _ n' => exact before_acc n'
  apply WellFounded.intro
  intro idx
  cases idx with
  | F2BI_before n => exact before_acc n
  | F2BI_after n => exact after_acc n

/-- `Smallstep.f2b_match_states`. -/
inductive f2b_match_states
    (match_states : Index → L₁.State → L₂.State → Prop) :
    f2b_index → L₁.State → L₂.State → Prop where
  | f2b_match_at (i : Index) (s₁ : L₁.State) (s₂ : L₂.State)
      (hmatch : match_states i s₁ s₂) :
      f2b_match_states match_states (.F2BI_after 0) s₁ s₂
  | f2b_match_before (s₁ s₁' : L₁.State) (t : Trace)
      (s₂b s₂ s₂a : L₂.State) (n : Nat) (i : Index)
      (hstep : L₁.Step s₁ t s₁') (hnonsilent : t ≠ E0)
      (hprefix : L₂.Star s₂b E0 s₂)
      (htail : StarN L₂.step L₂.globalenv n s₂ t s₂a)
      (hmatch : match_states i s₁ s₂b) :
      f2b_match_states match_states (.F2BI_before n) s₁ s₂
  | f2b_match_after (n : Nat) (s₂ s₂a : L₂.State)
      (s₁ : L₁.State) (i : Index)
      (hsteps : StarN L₂.step L₂.globalenv (n + 1) s₂ E0 s₂a)
      (hmatch : match_states i s₁ s₂a) :
      f2b_match_states match_states (.F2BI_after (n + 1)) s₁ s₂

/-- `Smallstep.f2b_match_after'`. -/
theorem f2b_match_after' {n : Nat} {s₂ s₂a : L₂.State}
    {s₁ : L₁.State} {i : Index}
    (hsteps : StarN L₂.step L₂.globalenv n s₂ E0 s₂a)
    (hmatch : match_states i s₁ s₂a) :
    f2b_match_states L₁ L₂ match_states (.F2BI_after n) s₁ s₂ := by
  cases hsteps with
  | refl => exact .f2b_match_at i s₁ s₂ hmatch
  | @step n s₂ s₂' s₂a t t₁ t₂ hfirst htail htrace =>
      exact .f2b_match_after n s₂ s₂a s₁ i
        (.step hfirst htail htrace) hmatch

include FS L₁_receptive L₂_determinate in
/-- `Smallstep.f2b_simulation_step`. -/
theorem f2b_simulation_step {s₂ s₂' : L₂.State} {t : Trace}
    (hstep₂ : L₂.Step s₂ t s₂') {idx : f2b_index}
    {s₁ : L₁.State}
    (hmatch : f2b_match_states L₁ L₂ match_states idx s₁ s₂)
    (hsafe : safe L₁ s₁) :
    ∃ idx' s₁',
      (L₁.Plus s₁ t s₁' ∨
        (L₁.Star s₁ t s₁' ∧ f2b_order idx' idx)) ∧
      f2b_match_states L₁ L₂ match_states idx' s₁' s₂' := by
  cases hmatch with
  | f2b_match_at =>
      rename_i i sourceMatch
      have htrans := f2b_progress L₁ L₂ FS sourceMatch hsafe
      cases htrans with
      | f2b_trans_final =>
          rename_i sourceFinal r sourcePrefix sourceFinalState targetFinalState
          exact (L₂_determinate.sd_final_nostep s₂ r targetFinalState t s₂'
            hstep₂).elim
      | f2b_trans_step =>
          rename_i targetMatched sourceAt sourceAfter sourceTrace indexAt
            indexAfter sourcePrefix sourceStep matchAfter targetPlus matchAt
          cases targetPlus with
          | left targetFirst targetRest targetTrace =>
              rcases f2b_determinacy_inv L₁ L₂ FS L₂_determinate
                targetFirst hstep₂ with hsilent | hvisible
              · rcases hsilent with ⟨hfirstSilent, ht, hstate⟩
                subst t
                rw [hfirstSilent] at targetFirst targetTrace
                cases hstate
                rcases silent_or_not_silent sourceTrace with
                  hsourceSilent | hsourceVisible
                · rw [hsourceSilent] at sourceStep targetTrace
                  have hz := Eapp_E0_inv targetTrace.symm
                  rw [hz.2] at targetRest
                  obtain ⟨n, targetSteps⟩ := star_starN L₂.step targetRest
                  exact ⟨.F2BI_after n, sourceAfter,
                    Or.inl (plus_right L₁.step sourcePrefix sourceStep
                      (by simp)),
                    f2b_match_after' L₁ L₂ targetSteps matchAfter⟩
                · simp only [E0_left] at targetTrace
                  rw [← targetTrace] at targetRest
                  obtain ⟨n, targetSteps⟩ := star_starN L₂.step targetRest
                  refine ⟨.F2BI_before n, sourceAt,
                    Or.inr ⟨sourcePrefix, .f2b_order_switch 0 n⟩, ?_⟩
                  exact .f2b_match_before sourceAt sourceAfter sourceTrace s₂
                    s₂' targetMatched n indexAt sourceStep hsourceVisible
                    (star_one L₂.step hstep₂) targetSteps matchAt
              · have hsourceLen : sourceTrace.length ≤ 1 :=
                  L₁_receptive.sr_traces sourceAt sourceTrace sourceAfter
                    sourceStep
                have hconcatLen := hsourceLen
                rw [targetTrace] at hconcatLen
                rcases not_silent_length hconcatLen with
                  hfirstSilent | hrestSilent
                · exact (hvisible.1 hfirstSilent).elim
                · rw [hrestSilent] at targetRest targetTrace
                  simp only [E0_right] at targetTrace
                  have htraceMatch := hvisible.2.2
                  rw [← targetTrace] at htraceMatch
                  obtain ⟨sourceAfter', sourceStep'⟩ :=
                    L₁_receptive.sr_receptive sourceAt sourceTrace sourceAfter
                      t sourceStep htraceMatch
                  obtain ⟨j, targetMatched', targetPlus', matchAfter'⟩ :=
                    fsim_simulation_not_E0 L₁ L₂ FS sourceStep'
                      hvisible.2.1 matchAt
                  cases targetPlus' with
                  | left targetFirst' targetRest' targetTrace' =>
                      have hactualLen : t.length ≤ 1 :=
                        L₁_receptive.sr_traces sourceAt t sourceAfter'
                          sourceStep'
                      have hconcatLen' := hactualLen
                      rw [targetTrace'] at hconcatLen'
                      rcases not_silent_length hconcatLen' with
                        hfirstSilent' | hrestSilent'
                      · rw [hfirstSilent'] at targetFirst'
                        rcases f2b_determinacy_inv L₁ L₂ FS
                          L₂_determinate targetFirst' hstep₂ with
                          hbothSilent | hbothVisible
                        · exact (hvisible.2.1 hbothSilent.2.1).elim
                        · exact (hbothVisible.1 rfl).elim
                      · rw [hrestSilent'] at targetRest' targetTrace'
                        simp only [E0_right] at targetTrace'
                        rw [← targetTrace'] at targetFirst'
                        have hstate := L₂_determinate.sd_determ_2 hstep₂
                          targetFirst'
                        cases hstate
                        obtain ⟨n, targetSteps⟩ :=
                          star_starN L₂.step targetRest'
                        exact ⟨.F2BI_after n, sourceAfter',
                          Or.inl (plus_right L₁.step sourcePrefix sourceStep'
                            (by simp)),
                          f2b_match_after' L₁ L₂ targetSteps matchAfter'⟩
  | f2b_match_before =>
      rename_i source' sourceTrace targetBase targetFinal count i hnonsilent
        sourceStep sourceMatch targetPrefix targetTail
      cases targetTail with
      | refl => exact (hnonsilent rfl).elim
      | step targetFirst targetRest targetTrace =>
          rename_i tailCount targetMid firstTrace restTrace
          rcases f2b_determinacy_inv L₁ L₂ FS L₂_determinate targetFirst
            hstep₂ with hsilent | hvisible
          · rcases hsilent with ⟨hfirstSilent, ht, hstate⟩
            subst t
            rw [hfirstSilent] at targetFirst targetTrace
            simp only [E0_left] at targetTrace
            rw [← targetTrace] at targetRest
            cases hstate
            refine ⟨.F2BI_before tailCount, s₁,
              Or.inr ⟨.refl s₁, ?_⟩, ?_⟩
            · exact .f2b_order_before (tailCount + 1) tailCount
                (Nat.lt_succ_self tailCount)
            · exact .f2b_match_before s₁ source' sourceTrace targetBase s₂'
                targetFinal tailCount i sourceStep hnonsilent
                (star_right L₂.step targetPrefix hstep₂ (by simp))
                targetRest sourceMatch
          · have hsourceLen : sourceTrace.length ≤ 1 :=
              L₁_receptive.sr_traces s₁ sourceTrace source' sourceStep
            have hconcatLen := hsourceLen
            rw [targetTrace] at hconcatLen
            rcases not_silent_length hconcatLen with hfirstSilent | hrestSilent
            · exact (hvisible.1 hfirstSilent).elim
            · rw [hrestSilent] at targetRest targetTrace
              simp only [E0_right] at targetTrace
              have htraceMatch := hvisible.2.2
              rw [← targetTrace] at htraceMatch
              obtain ⟨source'', sourceStep'⟩ :=
                L₁_receptive.sr_receptive s₁ sourceTrace source' t
                  sourceStep htraceMatch
              obtain ⟨j, targetMatched, targetPlus, sourceMatch'⟩ :=
                fsim_simulation_not_E0 L₁ L₂ FS sourceStep'
                  hvisible.2.1 sourceMatch
              have targetRun : L₂.Star s₂ t targetMatched :=
                f2b_determinacy_star L₁ L₂ FS L₂_determinate
                  targetPrefix hstep₂ hvisible.2.1
                  (plus_star L₂.step targetPlus)
              rcases star_inv L₂.step targetRun with
                ⟨hstate, htraceZero⟩ | targetPlus'
              · exact (hvisible.2.1 htraceZero).elim
              · cases targetPlus' with
                | left targetFirst' targetRest' targetTrace' =>
                    have hactualLen : t.length ≤ 1 :=
                      L₁_receptive.sr_traces s₁ t source'' sourceStep'
                    have hconcatLen' := hactualLen
                    rw [targetTrace'] at hconcatLen'
                    rcases not_silent_length hconcatLen' with
                      hfirstSilent' | hrestSilent'
                    · rw [hfirstSilent'] at targetFirst'
                      rcases f2b_determinacy_inv L₁ L₂ FS
                        L₂_determinate targetFirst' hstep₂ with
                        hbothSilent | hbothVisible
                      · exact (hvisible.2.1 hbothSilent.2.1).elim
                      · exact (hbothVisible.1 rfl).elim
                    · rw [hrestSilent'] at targetRest' targetTrace'
                      simp only [E0_right] at targetTrace'
                      rw [← targetTrace'] at targetFirst'
                      have hstate := L₂_determinate.sd_determ_2 hstep₂
                        targetFirst'
                      cases hstate
                      obtain ⟨n, targetSteps⟩ := star_starN L₂.step targetRest'
                      exact ⟨.F2BI_after n, source'',
                        Or.inl (plus_one L₁.step sourceStep'),
                        f2b_match_after' L₁ L₂ targetSteps sourceMatch'⟩
  | f2b_match_after =>
      rename_i n s₂a i hmatch hsteps
      cases hsteps with
      | step hfirst hrest htrace =>
          have hz := Eapp_E0_inv htrace.symm
          rw [hz.1] at hfirst
          rw [hz.2] at hrest
          rcases f2b_determinacy_inv L₁ L₂ FS L₂_determinate hfirst
            hstep₂ with hsilent | hvisible
          · rcases hsilent with ⟨_, ht, hstate⟩
            subst t
            cases hstate
            refine ⟨.F2BI_after n, s₁,
              Or.inr ⟨.refl s₁, ?_⟩, ?_⟩
            · exact .f2b_order_after (n + 1) n (Nat.lt_succ_self n)
            · exact f2b_match_after' L₁ L₂ hrest hmatch
          · exact (hvisible.1 rfl).elim

end ForwardToBackward

/-- `Smallstep.forward_to_backward_simulation`. -/
theorem forward_to_backward_simulation (L₁ L₂ : Semantics)
    (hforward : ForwardSimulation L₁ L₂)
    (L₁_receptive : Receptive L₁) (L₂_determinate : Determinate L₂) :
    BackwardSimulation L₁ L₂ := by
  cases hforward with
  | intro Index order match_states FS =>
      apply BackwardSimulation.intro f2b_index f2b_order
        (f2b_match_states L₁ L₂ match_states)
      constructor
      · exact wf_f2b_order
      · intro s₁ hinit₁
        obtain ⟨i, s₂, hinit₂, hmatch⟩ :=
          FS.fsim_match_initial_states s₁ hinit₁
        exact ⟨s₂, hinit₂⟩
      · intro s₁ s₂ hinit₁ hinit₂
        obtain ⟨i, s₂', hinit₂', hmatch⟩ :=
          FS.fsim_match_initial_states s₁ hinit₁
        have hstate := L₂_determinate.sd_initial_determ s₂ s₂' hinit₂
          hinit₂'
        subst s₂'
        exact ⟨.F2BI_after 0, s₁, hinit₁,
          .f2b_match_at i s₁ s₂ hmatch⟩
      · intro idx s₁ s₂ r hmatch hsafe hfinal
        cases hmatch with
        | f2b_match_at =>
            rename_i i sourceMatch
            have htrans := f2b_progress L₁ L₂ FS sourceMatch hsafe
            cases htrans with
            | f2b_trans_final =>
                rename_i sourceFinal result sourcePrefix sourceFinalState
                  targetFinalState
                have hresult := L₂_determinate.sd_final_determ s₂ result r
                  targetFinalState hfinal
                subst result
                exact ⟨sourceFinal, sourcePrefix, sourceFinalState⟩
            | f2b_trans_step =>
                rename_i targetMatched sourceAt sourceAfter sourceTrace indexAt
                  indexAfter sourcePrefix sourceStep matchAfter targetPlus matchAt
                cases targetPlus with
                | left targetFirst targetRest targetTrace =>
                    exact (L₂_determinate.sd_final_nostep s₂ r hfinal _ _
                      targetFirst).elim
        | f2b_match_before =>
            rename_i source' sourceTrace targetBase targetFinal count i
              hnonsilent sourceStep sourceMatch targetPrefix targetTail
            cases targetTail with
            | refl => exact (hnonsilent rfl).elim
            | step targetFirst targetRest targetTrace =>
                exact (L₂_determinate.sd_final_nostep s₂ r hfinal _ _
                  targetFirst).elim
        | f2b_match_after =>
            rename_i count targetFinal i sourceMatch targetSteps
            cases targetSteps with
            | step targetFirst targetRest targetTrace =>
                exact (L₂_determinate.sd_final_nostep s₂ r hfinal _ _
                  targetFirst).elim
      · intro idx s₁ s₂ hmatch hsafe
        cases hmatch with
        | f2b_match_at =>
            rename_i i sourceMatch
            have htrans := f2b_progress L₁ L₂ FS sourceMatch hsafe
            cases htrans with
            | f2b_trans_final =>
                rename_i sourceFinal result sourcePrefix sourceFinalState
                  targetFinalState
                exact Or.inl ⟨result, targetFinalState⟩
            | f2b_trans_step =>
                rename_i targetMatched sourceAt sourceAfter sourceTrace indexAt
                  indexAfter sourcePrefix sourceStep matchAfter targetPlus matchAt
                cases targetPlus with
                | left targetFirst targetRest targetTrace =>
                    exact Or.inr ⟨_, _, targetFirst⟩
        | f2b_match_before =>
            rename_i source' sourceTrace targetBase targetFinal count i
              hnonsilent sourceStep sourceMatch targetPrefix targetTail
            cases targetTail with
            | refl => exact (hnonsilent rfl).elim
            | step targetFirst targetRest targetTrace =>
                exact Or.inr ⟨_, _, targetFirst⟩
        | f2b_match_after =>
            rename_i count targetFinal i sourceMatch targetSteps
            cases targetSteps with
            | step targetFirst targetRest targetTrace =>
                exact Or.inr ⟨_, _, targetFirst⟩
      · intro s₂ t s₂' hstep idx s₁ hmatch hsafe
        exact f2b_simulation_step L₁ L₂ FS L₁_receptive
          L₂_determinate hstep hmatch hsafe
      · exact FS.fsim_public_preserved

/-! ## Single-event factorization -/

/-- `Smallstep.well_behaved_traces`: after the first event of a transition,
    all remaining events are outputs. -/
def well_behaved_traces (L : Semantics) : Prop :=
  ∀ s t s', L.Step s t s' →
    match t with
    | [] => True
    | _ :: tail => output_trace tail

/-- `Smallstep.atomic_step`: expose a possibly multi-event transition one
    event at a time, buffering its output-only suffix. -/
inductive AtomicStep (L : Semantics) (ge : L.Genv) :
    (Trace × L.State) → Trace → (Trace × L.State) → Prop where
  | silent {s s' : L.State} :
      L.step ge s E0 s' → AtomicStep L ge (E0, s) E0 (E0, s')
  | start {s s' : L.State} {ev : Event} {t : Trace} :
      L.step ge s (ev :: t) s' →
      AtomicStep L ge (E0, s) [ev] (t, s')
  | continue {s : L.State} {ev : Event} {t : Trace} :
      output_trace (ev :: t) →
      AtomicStep L ge (ev :: t, s) [ev] (t, s)

/-- `Smallstep.atomic`: the single-event semantics obtained by buffering the
    tail of each source transition. -/
def atomic (L : Semantics) : Semantics where
  State := Trace × L.State
  Genv := L.Genv
  step := AtomicStep L
  initial_state s := L.initial_state s.2 ∧ s.1 = E0
  final_state s r := L.final_state s.2 r ∧ s.1 = E0
  globalenv := L.globalenv
  symbolenv := L.symbolenv

/-- Matching relation used when factoring a forward simulation through
    `atomic`. -/
inductive ffs_match (L₁ L₂ : Semantics) {Index : Type}
    (match_states : Index → L₁.State → L₂.State → Prop) :
    Index → (Trace × L₁.State) → L₂.State → Prop where
  | at {i s₁ s₂} : match_states i s₁ s₂ →
      ffs_match L₁ L₂ match_states i (E0, s₁) s₂
  | buffer {i ev t s₁ s₂ s₂'} :
      L₂.Star s₂ (ev :: t) s₂' → match_states i s₁ s₂' →
      ffs_match L₁ L₂ match_states i (ev :: t, s₁) s₂

/-- A nonempty trace of a single-event semantics can be split after its
    first visible event. -/
theorem star_non_E0_split' {L : Semantics} (Lsingle : single_events L)
    {s s' : L.State} {t : Trace} (hstar : L.Star s t s') :
    match t with
    | [] => True
    | ev :: tail => ∃ sx, L.Plus s [ev] sx ∧ L.Star sx tail s' := by
  induction hstar with
  | refl => trivial
  | @step s₁ s₂ s₃ t₁ t₂ t hs htail heq ih =>
    subst t
    have hlen := Lsingle s₁ t₁ s₂ hs
    cases t₁ with
    | nil =>
      cases t₂ with
      | nil => trivial
      | cons ev tail =>
        rcases ih with ⟨sx, hp, ht⟩
        exact ⟨sx, plus_left' L.step hs hp rfl, ht⟩
    | cons ev tail₁ =>
      cases tail₁ with
      | nil => exact ⟨s₂, plus_one L.step hs, htail⟩
      | cons ev' tail => simp at hlen

/-- Simulation diagram for `ffs_match`. -/
theorem ffs_simulation {L₁ L₂ : Semantics} (L₂single : single_events L₂)
    {Index : Type} {order : Index → Index → Prop}
    {match_states : Index → L₁.State → L₂.State → Prop}
    (sim : FSimProperties L₁ L₂ Index order match_states)
    {s₁ s₁' : (atomic L₁).State} {t : Trace}
    (hstep : (atomic L₁).Step s₁ t s₁')
    {i : Index} {s₂ : L₂.State}
    (hm : ffs_match L₁ L₂ match_states i s₁ s₂) :
    ∃ i' s₂',
      (L₂.Plus s₂ t s₂' ∨ (L₂.Star s₂ t s₂' ∧ order i' i)) ∧
      ffs_match L₁ L₂ match_states i' s₁' s₂' := by
  cases hstep with
  | silent hs =>
    cases hm with
    | «at» hm₀ =>
      rcases sim.fsim_simulation _ _ _ hs _ _ hm₀ with ⟨i', s₂', hrun, hm'⟩
      exact ⟨i', s₂', hrun, .at hm'⟩
  | @start s s' ev tail hs =>
    cases hm with
    | «at» hm₀ =>
      rcases sim.fsim_simulation _ _ _ hs _ _ hm₀ with ⟨i', s₂', hrun, hm'⟩
      cases tail with
      | nil => exact ⟨i', s₂', hrun, .at hm'⟩
      | cons ev' tail' =>
        have hfull : L₂.Star s₂ (ev :: ev' :: tail') s₂' := by
          rcases hrun with hp | ⟨hs, _⟩
          · exact plus_star L₂.step hp
          · exact hs
        rcases star_non_E0_split' L₂single hfull with ⟨sx, hp, hrest⟩
        exact ⟨i', sx, Or.inl hp, .buffer hrest hm'⟩
  | @«continue» s ev tail hout =>
    cases hm with
    | buffer hrun hm₀ =>
      rcases star_non_E0_split' L₂single hrun with ⟨sx, hp, hrest⟩
      cases tail with
      | nil =>
        exact ⟨i, _,
          Or.inl (plus_star_trans L₂.step hp hrest (E0_right [_]).symm),
          .at hm₀⟩
      | cons ev' tail' =>
        exact ⟨i, sx, Or.inl hp, .buffer hrest hm₀⟩

/-- `Smallstep.factor_forward_simulation`: factor a forward simulation through
    the single-event `atomic` semantics. -/
theorem factor_forward_simulation {L₁ L₂ : Semantics}
    (FS : ForwardSimulation L₁ L₂) (L₂single : single_events L₂) :
    ForwardSimulation (atomic L₁) L₂ := by
  cases FS with
  | intro Index order match_states sim =>
    apply ForwardSimulation.intro Index order
      (ffs_match L₁ L₂ match_states)
    constructor
    · exact sim.fsim_order_wf
    · intro s₁ hi
      rcases s₁ with ⟨t, s₁⟩
      rcases hi with ⟨hi, rfl⟩
      rcases sim.fsim_match_initial_states s₁ hi with ⟨i, s₂, hi₂, hm⟩
      exact ⟨i, s₂, hi₂, .at hm⟩
    · intro i s₁ s₂ r hm hf
      rcases s₁ with ⟨t, s₁⟩
      rcases hf with ⟨hf, rfl⟩
      cases hm with
      | «at» hm₀ => exact sim.fsim_match_final_states _ _ _ _ hm₀ hf
    · intro s₁ t s₁' hs i s₂ hm
      exact ffs_simulation L₂single sim hs hm
    · intro id
      exact sim.fsim_public_preserved id

/-- Matching relation used when factoring a backward simulation through
    `atomic`. -/
inductive fbs_match (L₁ L₂ : Semantics) {Index : Type}
    (match_states : Index → L₁.State → L₂.State → Prop) :
    Index → L₁.State → (Trace × L₂.State) → Prop where
  | intro {i s₁ t s₂ s₁'} :
      L₁.Star s₁ t s₁' → match_states i s₁' s₂ →
      (t = E0 ∨ output_trace t) →
      fbs_match L₁ L₂ match_states i s₁ (t, s₂)

/-- Simulation diagram for `fbs_match`. -/
theorem fbs_simulation {L₁ L₂ : Semantics} (L₁single : single_events L₁)
    (L₂wb : well_behaved_traces L₂)
    {Index : Type} {order : Index → Index → Prop}
    {match_states : Index → L₁.State → L₂.State → Prop}
    (sim : BSimProperties L₁ L₂ Index order match_states)
    {s₂ s₂' : (atomic L₂).State} {t : Trace}
    (hstep : (atomic L₂).Step s₂ t s₂')
    {i : Index} {s₁ : L₁.State}
    (hm : fbs_match L₁ L₂ match_states i s₁ s₂)
    (hsafe : safe L₁ s₁) :
    ∃ i' s₁',
      (L₁.Plus s₁ t s₁' ∨ (L₁.Star s₁ t s₁' ∧ order i' i)) ∧
      fbs_match L₁ L₂ match_states i' s₁' s₂' := by
  cases hstep with
  | silent hs =>
    cases hm with
    | intro hprefix hm₀ hshape =>
      rcases sim.bsim_simulation _ _ _ hs _ _ hm₀
          (star_safe L₁ hprefix hsafe) with ⟨i', s₁'', hrun, hm'⟩
      rcases hrun with hp | ⟨hst, horder⟩
      · exact ⟨i', s₁'',
          Or.inl (star_plus_trans L₁.step hprefix hp (E0_left E0).symm),
          .intro (.refl _) hm' (Or.inl rfl)⟩
      · exact ⟨i', s₁'',
          Or.inr ⟨star_trans L₁.step hprefix hst (E0_left E0).symm, horder⟩,
          .intro (.refl _) hm' (Or.inl rfl)⟩
  | @start s s' ev tail hs =>
    cases hm with
    | intro hprefix hm₀ hshape =>
      rcases sim.bsim_simulation _ _ _ hs _ _ hm₀
          (star_safe L₁ hprefix hsafe) with ⟨i', s₁'', hrun, hm'⟩
      have hfull : L₁.Star s₁ (ev :: tail) s₁'' := by
        rcases hrun with hp | ⟨hst, _⟩
        · exact star_trans L₁.step hprefix (plus_star L₁.step hp)
            (E0_left (ev :: tail)).symm
        · exact star_trans L₁.step hprefix hst
            (E0_left (ev :: tail)).symm
      rcases star_non_E0_split' L₁single hfull with ⟨sx, hp, htail⟩
      have htailshape : tail = E0 ∨ output_trace tail := by
        cases tail with
        | nil => exact Or.inl rfl
        | cons ev' tail' => exact Or.inr (L₂wb _ _ _ hs)
      exact ⟨i', sx, Or.inl hp, .intro htail hm' htailshape⟩
  | @«continue» s ev tail hout =>
    cases hm with
    | intro hrun hm₀ hshape =>
      rcases star_non_E0_split' L₁single hrun with ⟨sx, hp, htail⟩
      have htailshape : tail = E0 ∨ output_trace tail := by
        cases tail with
        | nil => exact Or.inl rfl
        | cons ev' tail' =>
          rcases hshape with hzero | hall
          · simp [E0] at hzero
          · exact Or.inr hall.2
      exact ⟨i, sx, Or.inl hp, .intro htail hm₀ htailshape⟩

/-- Progress of the factored backward match. -/
theorem fbs_progress {L₁ L₂ : Semantics}
    {Index : Type} {order : Index → Index → Prop}
    {match_states : Index → L₁.State → L₂.State → Prop}
    (sim : BSimProperties L₁ L₂ Index order match_states)
    {i : Index} {s₁ : L₁.State} {s₂ : (atomic L₂).State}
    (hm : fbs_match L₁ L₂ match_states i s₁ s₂)
    (hsafe : safe L₁ s₁) :
    (∃ r, (atomic L₂).final_state s₂ r) ∨
      (∃ t s₂', (atomic L₂).Step s₂ t s₂') := by
  cases hm with
  | @intro t s₂ s₁' hstar hm₀ hshape =>
    cases t with
    | nil =>
      rcases sim.bsim_progress _ _ _ hm₀ (star_safe L₁ hstar hsafe) with
        ⟨r, hf⟩ | ⟨u, s₂', hs⟩
      · exact Or.inl ⟨r, hf, rfl⟩
      · cases u with
        | nil => exact Or.inr ⟨E0, (E0, s₂'), .silent hs⟩
        | cons ev tail => exact Or.inr ⟨[ev], (tail, s₂'), .start hs⟩
    | cons ev tail =>
      exact Or.inr ⟨[ev], (tail, s₂), .continue (by
        rcases hshape with hzero | hout
        · simp [E0] at hzero
        · exact hout)⟩

/-- `Smallstep.factor_backward_simulation`: factor a backward simulation
    through the target's single-event `atomic` semantics. -/
theorem factor_backward_simulation {L₁ L₂ : Semantics}
    (BS : BackwardSimulation L₁ L₂) (L₁single : single_events L₁)
    (L₂wb : well_behaved_traces L₂) :
    BackwardSimulation L₁ (atomic L₂) := by
  cases BS with
  | intro Index order match_states sim =>
    apply BackwardSimulation.intro Index order
      (fbs_match L₁ L₂ match_states)
    constructor
    · exact sim.bsim_order_wf
    · intro s₁ hi
      rcases sim.bsim_initial_states_exist s₁ hi with ⟨s₂, hi₂⟩
      exact ⟨(E0, s₂), hi₂, rfl⟩
    · intro s₁ s₂ hi₁ hi₂
      rcases s₂ with ⟨t, s₂⟩
      rcases hi₂ with ⟨hi₂, rfl⟩
      rcases sim.bsim_match_initial_states s₁ s₂ hi₁ hi₂ with
        ⟨i, s₁', hi₁', hm⟩
      exact ⟨i, s₁', hi₁', .intro (.refl _) hm (Or.inl rfl)⟩
    · intro i s₁ s₂ r hm hsafe hf
      rcases s₂ with ⟨t, s₂⟩
      rcases hf with ⟨hf, rfl⟩
      cases hm with
      | intro hprefix hm₀ hshape =>
        rcases sim.bsim_match_final_states _ _ _ _ hm₀
            (star_safe L₁ hprefix hsafe) hf with ⟨s₁'', htail, hf₁⟩
        exact ⟨s₁'',
          star_trans L₁.step hprefix htail (E0_left E0).symm, hf₁⟩
    · intro i s₁ s₂ hm hsafe
      exact fbs_progress sim hm hsafe
    · intro s₂ t s₂' hs i s₁ hm hsafe
      exact fbs_simulation L₁single L₂wb sim hs hm hsafe
    · intro id
      exact sim.bsim_public_preserved id

/-- `Smallstep.strongly_receptive`: receptiveness of the first event together
    with the output-suffix discipline needed by `atomic`. -/
structure StronglyReceptive (L : Semantics) : Prop where
  ssr_receptive : ∀ s ev₁ t₁ s₁ ev₂,
    L.Step s (ev₁ :: t₁) s₁ →
    MatchTraces L.symbolenv [ev₁] [ev₂] →
    ∃ s₂ t₂, L.Step s (ev₂ :: t₂) s₂
  ssr_well_behaved : well_behaved_traces L

/-- `Smallstep.atomic_receptive`: strong receptiveness of a semantics implies
    ordinary receptiveness of its single-event factorization. -/
theorem atomic_receptive {L : Semantics} (R : StronglyReceptive L) :
    Receptive (atomic L) := by
  constructor
  · intro s t₁ s₁ t₂ hstep hmatch
    cases hstep with
    | silent hs =>
      cases hmatch
      exact ⟨(E0, _), .silent hs⟩
    | start hs =>
      cases hmatch with
      | match_traces_syscall _ _ _ _ _ _ _ =>
        rcases R.ssr_receptive _ _ _ _ _ hs
            (.match_traces_syscall _ _ _ _ ‹_› ‹_› ‹_›) with ⟨s₂, u, hu⟩
        exact ⟨(u, s₂), .start hu⟩
      | match_traces_vload _ _ _ _ _ _ _ _ =>
        rcases R.ssr_receptive _ _ _ _ _ hs
            (.match_traces_vload _ _ _ _ _ ‹_› ‹_› ‹_›) with ⟨s₂, u, hu⟩
        exact ⟨(u, s₂), .start hu⟩
      | match_traces_vstore =>
        rcases R.ssr_receptive _ _ _ _ _ hs (.match_traces_vstore _ _ _ _) with
          ⟨s₂, u, hu⟩
        exact ⟨(u, s₂), .start hu⟩
      | match_traces_annot =>
        rcases R.ssr_receptive _ _ _ _ _ hs (.match_traces_annot _ _) with
          ⟨s₂, u, hu⟩
        exact ⟨(u, s₂), .start hu⟩
    | @«continue» s ev tail hout =>
      have hout₁ : output_trace [ev] := by
        exact ⟨hout.1, trivial⟩
      have heq := match_traces_output_determ hmatch hout₁
      subst t₂
      exact ⟨(_, _), .continue hout⟩
  · intro s t s' hstep
    cases hstep <;> simp [E0]

/-- `Smallstep.bigstep_semantics`: generic terminating and diverging
    big-step behaviors. -/
structure BigstepSemantics : Type where
  bigstep_terminates : Trace → Int32 → Prop
  bigstep_diverges : TraceInf → Prop

/-- `Smallstep.bigstep_sound`: soundness of a big-step presentation with
    respect to a small-step semantics. -/
structure BigstepSound (B : BigstepSemantics) (L : Semantics) : Prop where
  bigstep_terminates_sound : ∀ t r,
    B.bigstep_terminates t r →
    ∃ s₁ s₂, L.initial_state s₁ ∧ L.Star s₁ t s₂ ∧
      L.final_state s₂ r
  bigstep_diverges_sound : ∀ T,
    B.bigstep_diverges T →
    ∃ s₁, L.initial_state s₁ ∧ L.Forever s₁ T

end Smallstep

end LCC
