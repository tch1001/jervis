/-
  LCC — Lean C Compiler
  Port of CompCert `lib/IntvSets.v`.

  Finite sets of integer intervals use a canonical list of nonempty,
  strictly separated half-open intervals.  This file starts with the exact
  executable raw representation and its membership decider; the proof-carrying
  exported wrapper is developed below it.
-/
import LCC.Lib.Coqlib

namespace LCC
namespace ISet
namespace R

/-- `IntvSets.ISet.R.t`. -/
inductive T : Type where
  | nil
  | cons (lo hi : Int) (tail : T)
  deriving Repr, DecidableEq

/-- `IntvSets.ISet.R.In`. -/
def In (x : Int) : T → Prop
  | .nil => False
  | .cons lo hi tail => (lo ≤ x ∧ x < hi) ∨ In x tail

/-- `IntvSets.ISet.R.ok`: intervals are nonempty and strictly separated. -/
inductive Ok : T → Prop where
  | nil : Ok .nil
  | cons {lo hi tail} (bounds : lo < hi)
      (below : ∀ x, In x tail → hi < x) (tail_ok : Ok tail) :
      Ok (.cons lo hi tail)

/-- `IntvSets.ISet.R.mem`. -/
def mem (x : Int) : T → Bool
  | .nil => false
  | .cons lo hi tail => if x < hi then decide (lo ≤ x) else mem x tail

/-- `IntvSets.ISet.R.mem_In`. -/
theorem mem_In (x : Int) {s : T} (hok : Ok s) :
    mem x s = true ↔ In x s := by
  induction hok with
  | nil => simp [mem, In]
  | @cons lo hi tail bounds below _ ih =>
      by_cases hhi : x < hi
      · by_cases hlo : lo ≤ x
        · simp [mem, In, hhi, hlo]
        · constructor
          · simp [mem, hhi, hlo]
          · intro hin
            rcases hin with hin | hin
            · omega
            · have := below x hin
              omega
      · simp only [mem, hhi, ↓reduceIte, In, ih]
        constructor
        · exact fun h => Or.inr h
        · intro h
          rcases h with h | h
          · exact h.2.elim
          · exact h

/-- `IntvSets.ISet.R.contains`. -/
def contains (lo hi : Int) : T → Bool
  | .nil => false
  | .cons l h tail =>
      (decide (hi ≤ h) && decide (l ≤ lo)) || contains lo hi tail

/-- `IntvSets.ISet.R.contains_In`. -/
theorem contains_In {lo hi : Int} (nonempty : lo < hi) {s : T} (hok : Ok s) :
    contains lo hi s = true ↔
      ∀ x, lo ≤ x ∧ x < hi → In x s := by
  induction hok with
  | nil =>
      constructor
      · simp [contains]
      · intro hall
        exact (hall lo ⟨Int.le_refl lo, nonempty⟩).elim
  | @cons l h tail bounds below _ ih =>
      simp only [contains, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, ih, In]
      constructor
      · rintro (⟨hhi, hlo⟩ | htail) x hx
        · left
          omega
        · exact Or.inr (htail x hx)
      · intro hall
        have hatLo := hall lo ⟨Int.le_refl lo, nonempty⟩
        rcases hatLo with hatLo | hatLo
        · left
          refine ⟨?_, hatLo.1⟩
          by_cases hle : hi ≤ h
          · exact hle
          · have hhlt : h < hi := by omega
            have hatH := hall h ⟨Int.le_of_lt hatLo.2, hhlt⟩
            rcases hatH with hatH | hatH
            · exact (Int.lt_irrefl h hatH.2).elim
            · exact (Int.lt_irrefl h (below h hatH)).elim
        · right
          intro x hx
          have hltlo := below lo hatLo
          rcases hall x hx with hxhead | hxtail
          · omega
          · exact hxtail

/-- `IntvSets.ISet.R.add`. -/
def add (lo hi : Int) : T → T
  | .nil => .cons lo hi .nil
  | .cons l h tail =>
      if h < lo then .cons l h (add lo hi tail)
      else if hi < l then .cons lo hi (.cons l h tail)
      else add (min l lo) (max h hi) tail

/-- `IntvSets.ISet.R.In_add`. -/
theorem In_add (x : Int) {s : T} (hok : Ok s) (lo hi : Int) :
    In x (add lo hi s) ↔ (lo ≤ x ∧ x < hi) ∨ In x s := by
  induction hok generalizing lo hi with
  | nil => simp [add, In]
  | @cons l h tail bounds below _ ih =>
      by_cases hbefore : h < lo
      · simp only [add, hbefore, ↓reduceIte, In, ih]
        constructor
        · rintro (hcur | hnew | htail)
          · exact Or.inr (Or.inl hcur)
          · exact Or.inl hnew
          · exact Or.inr (Or.inr htail)
        · rintro (hnew | hcur | htail)
          · exact Or.inr (Or.inl hnew)
          · exact Or.inl hcur
          · exact Or.inr (Or.inr htail)
      · by_cases hafter : hi < l
        · simp [add, hbefore, hafter, In]
        · simp only [add, hbefore, hafter, ↓reduceIte, ih, In]
          constructor
          · rintro (hmerged | htail)
            · by_cases hl : l ≤ lo <;> by_cases hh : h ≤ hi <;>
                simp [Int.min_def, Int.max_def, hl, hh] at hmerged ⊢ <;> omega
            · exact Or.inr (Or.inr htail)
          · rintro (hnew | hcur | htail)
            · left
              by_cases hl : l ≤ lo <;> by_cases hh : h ≤ hi <;>
                simp [Int.min_def, Int.max_def, hl, hh] <;> omega
            · left
              by_cases hl : l ≤ lo <;> by_cases hh : h ≤ hi <;>
                simp [Int.min_def, Int.max_def, hl, hh] <;> omega
            · exact Or.inr htail

/-- `IntvSets.ISet.R.add_ok`. -/
theorem add_ok {s : T} (hok : Ok s) {lo hi : Int} (nonempty : lo < hi) :
    Ok (add lo hi s) := by
  induction hok generalizing lo hi with
  | nil =>
      exact .cons nonempty (by simp [In]) .nil
  | @cons l h tail bounds below tailOk ih =>
      by_cases hbefore : h < lo
      · simp only [add, hbefore, ↓reduceIte]
        refine .cons bounds ?_ (ih nonempty)
        intro x hx
        rcases (In_add x tailOk lo hi).mp hx with hnew | htail
        · omega
        · exact below x htail
      · by_cases hafter : hi < l
        · simp only [add, hbefore, hafter, ↓reduceIte]
          refine .cons nonempty ?_ (.cons bounds below tailOk)
          intro x hx
          rcases hx with hcur | htail
          · omega
          · have := below x htail
            omega
        · simp only [add, hbefore, hafter, ↓reduceIte]
          apply ih
          by_cases hl : l ≤ lo <;> by_cases hh : h ≤ hi <;>
            simp [Int.min_def, Int.max_def, hl, hh] <;> omega

/-- `IntvSets.ISet.R.remove`. -/
def remove (lo hi : Int) : T → T
  | .nil => .nil
  | .cons l h tail =>
      if h < lo then .cons l h (remove lo hi tail)
      else if hi < l then .cons l h tail
      else if l < lo then
        if hi < h then .cons l lo (.cons hi h tail)
        else .cons l lo (remove lo hi tail)
      else if hi < h then .cons hi h tail
      else remove lo hi tail

/-- `IntvSets.ISet.R.In_remove`. -/
theorem In_remove (x lo hi : Int) {s : T} (hok : Ok s) :
    In x (remove lo hi s) ↔
      ¬ (lo ≤ x ∧ x < hi) ∧ In x s := by
  induction hok generalizing lo hi with
  | nil => simp [remove, In]
  | @cons l h tail bounds below tailOk ih =>
      by_cases hbefore : h < lo
      · simp only [remove, hbefore, ↓reduceIte, In, ih]
        constructor
        · rintro (hcur | ⟨hout, htail⟩)
          · exact ⟨by omega, Or.inl hcur⟩
          · exact ⟨hout, Or.inr htail⟩
        · rintro ⟨hout, hcur | htail⟩
          · exact Or.inl hcur
          · exact Or.inr ⟨hout, htail⟩
      · by_cases hafter : hi < l
        · simp only [remove, hbefore, hafter, ↓reduceIte]
          constructor
          · intro hmem
            refine ⟨?_, hmem⟩
            rcases hmem with hcur | htail
            · omega
            · have := below x htail
              omega
          · exact fun hmem => hmem.2
        · by_cases hstarts : l < lo
          · by_cases hends : hi < h
            · simp only [remove, hbefore, hafter, hstarts, hends,
                ↓reduceIte, In]
              constructor
              · rintro (hlow | hhigh | htail)
                · exact ⟨by omega, Or.inl ⟨hlow.1, by omega⟩⟩
                · exact ⟨by omega, Or.inl ⟨by omega, hhigh.2⟩⟩
                · exact ⟨by
                    have := below x htail
                    omega, Or.inr htail⟩
              · rintro ⟨hout, hcur | htail⟩
                · by_cases hx : x < lo
                  · exact Or.inl ⟨hcur.1, hx⟩
                  · exact Or.inr (Or.inl ⟨by omega, hcur.2⟩)
                · exact Or.inr (Or.inr htail)
            · simp only [remove, hbefore, hafter, hstarts, hends,
                ↓reduceIte, In, ih]
              constructor
              · rintro (hlow | ⟨hout, htail⟩)
                · exact ⟨by omega, Or.inl ⟨hlow.1, by omega⟩⟩
                · exact ⟨hout, Or.inr htail⟩
              · rintro ⟨hout, hcur | htail⟩
                · exact Or.inl ⟨hcur.1, by omega⟩
                · exact Or.inr ⟨hout, htail⟩
          · by_cases hends : hi < h
            · simp only [remove, hbefore, hafter, hstarts, hends,
                ↓reduceIte, In]
              constructor
              · rintro (hhigh | htail)
                · exact ⟨by omega, Or.inl ⟨by omega, hhigh.2⟩⟩
                · exact ⟨by
                    have := below x htail
                    omega, Or.inr htail⟩
              · rintro ⟨hout, hcur | htail⟩
                · exact Or.inl ⟨by omega, hcur.2⟩
                · exact Or.inr htail
            · simp only [remove, hbefore, hafter, hstarts, hends,
                ↓reduceIte, ih, In]
              constructor
              · rintro ⟨hout, htail⟩
                exact ⟨hout, Or.inr htail⟩
              · rintro ⟨hout, hcur | htail⟩
                · exfalso
                  apply hout
                  omega
                · exact ⟨hout, htail⟩

/-- `IntvSets.ISet.R.remove_ok`. -/
theorem remove_ok {lo hi : Int} (nonempty : lo < hi) {s : T} (hok : Ok s) :
    Ok (remove lo hi s) := by
  induction hok generalizing lo hi with
  | nil => exact .nil
  | @cons l h tail bounds below tailOk ih =>
      by_cases hbefore : h < lo
      · simp only [remove, hbefore, ↓reduceIte]
        refine .cons bounds ?_ (ih nonempty)
        intro x hx
        exact below x ((In_remove x lo hi tailOk).mp hx).2
      · by_cases hafter : hi < l
        · simpa [remove, hbefore, hafter] using Ok.cons bounds below tailOk
        · by_cases hstarts : l < lo
          · by_cases hends : hi < h
            · simp only [remove, hbefore, hafter, hstarts, hends,
                ↓reduceIte]
              refine .cons hstarts ?_ (.cons hends below tailOk)
              intro x hx
              rcases hx with hcur | htail
              · omega
              · have := below x htail
                omega
            · simp only [remove, hbefore, hafter, hstarts, hends,
                ↓reduceIte]
              refine .cons hstarts ?_ (ih nonempty)
              intro x hx
              have htail := ((In_remove x lo hi tailOk).mp hx).2
              have := below x htail
              omega
          · by_cases hends : hi < h
            · simpa [remove, hbefore, hafter, hstarts, hends] using
                Ok.cons hends below tailOk
            · simpa [remove, hbefore, hafter, hstarts, hends] using
                ih nonempty

private def depth : T → Nat
  | .nil => 0
  | .cons _ _ tail => depth tail + 1

/-- `IntvSets.ISet.R.inter`. -/
def inter : T → T → T
  | .nil, _ => .nil
  | _, .nil => .nil
  | .cons l₁ h₁ t₁, .cons l₂ h₂ t₂ =>
      if h₁ ≤ l₂ then inter t₁ (.cons l₂ h₂ t₂)
      else if h₂ ≤ l₁ then inter (.cons l₁ h₁ t₁) t₂
      else if l₁ ≤ l₂ then
        if h₂ ≤ h₁ then
          .cons l₂ h₂ (inter (.cons l₁ h₁ t₁) t₂)
        else .cons l₂ h₁ (inter t₁ (.cons l₂ h₂ t₂))
      else if h₁ ≤ h₂ then
        .cons l₁ h₁ (inter t₁ (.cons l₂ h₂ t₂))
      else .cons l₁ h₂ (inter (.cons l₁ h₁ t₁) t₂)
termination_by s₁ s₂ => depth s₁ + depth s₂
decreasing_by all_goals simp_wf <;> simp [depth] <;> omega

/-- `IntvSets.ISet.R.In_inter`. -/
theorem In_inter (x : Int) {s₁ : T} (hok₁ : Ok s₁) {s₂ : T} (hok₂ : Ok s₂) :
    In x (inter s₁ s₂) ↔ In x s₁ ∧ In x s₂ := by
  induction hok₁ generalizing s₂ with
  | nil => simp [inter, In]
  | @cons l₁ h₁ t₁ bounds₁ below₁ tailOk₁ ih₁ =>
      induction hok₂ with
      | nil => simp [inter, In]
      | @cons l₂ h₂ t₂ bounds₂ below₂ tailOk₂ ih₂ =>
          by_cases hbefore₁ : h₁ ≤ l₂
          · rw [inter]
            simp only [hbefore₁, ↓reduceIte]
            rw [ih₁ (.cons bounds₂ below₂ tailOk₂)]
            simp only [In]
            constructor
            · rintro ⟨ht₁, hs₂⟩
              exact ⟨Or.inr ht₁, hs₂⟩
            · rintro ⟨hs₁, hs₂⟩
              rcases hs₁ with hh₁ | ht₁
              · rcases hs₂ with hh₂ | ht₂
                · omega
                · have := below₂ x ht₂
                  omega
              · exact ⟨ht₁, hs₂⟩
          · by_cases hbefore₂ : h₂ ≤ l₁
            · rw [inter]
              simp only [hbefore₁, hbefore₂, ↓reduceIte]
              rw [ih₂]
              simp only [In]
              constructor
              · rintro ⟨hs₁, ht₂⟩
                exact ⟨hs₁, Or.inr ht₂⟩
              · rintro ⟨hs₁, hs₂⟩
                rcases hs₂ with hh₂ | ht₂
                · rcases hs₁ with hh₁ | ht₁
                  · omega
                  · have := below₁ x ht₁
                    omega
                · exact ⟨hs₁, ht₂⟩
            · by_cases hlo : l₁ ≤ l₂
              · by_cases hhi : h₂ ≤ h₁
                · rw [inter]
                  simp only [hbefore₁, hbefore₂, hlo, hhi, ↓reduceIte]
                  simp only [In]
                  rw [ih₂]
                  constructor
                  · rintro (hh₂ | ⟨hs₁, ht₂⟩)
                    · exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inl hh₂⟩
                    · exact ⟨hs₁, Or.inr ht₂⟩
                  · rintro ⟨hs₁, hh₂ | ht₂⟩
                    · exact Or.inl hh₂
                    · exact Or.inr ⟨hs₁, ht₂⟩
                · rw [inter]
                  simp only [hbefore₁, hbefore₂, hlo, hhi, ↓reduceIte]
                  simp only [In]
                  rw [ih₁ (.cons bounds₂ below₂ tailOk₂)]
                  constructor
                  · rintro (hmiddle | ⟨ht₁, hs₂⟩)
                    · exact ⟨Or.inl ⟨by omega, hmiddle.2⟩,
                        Or.inl ⟨hmiddle.1, by omega⟩⟩
                    · exact ⟨Or.inr ht₁, hs₂⟩
                  · rintro ⟨hh₁ | ht₁, hs₂⟩
                    · rcases hs₂ with hh₂ | ht₂
                      · exact Or.inl ⟨by omega, hh₁.2⟩
                      · have := below₂ x ht₂
                        omega
                    · exact Or.inr ⟨ht₁, hs₂⟩
              · by_cases hhi : h₁ ≤ h₂
                · rw [inter]
                  simp only [hbefore₁, hbefore₂, hlo, hhi, ↓reduceIte]
                  simp only [In]
                  rw [ih₁ (.cons bounds₂ below₂ tailOk₂)]
                  constructor
                  · rintro (hh₁ | ⟨ht₁, hs₂⟩)
                    · exact ⟨Or.inl hh₁, Or.inl ⟨by omega, by omega⟩⟩
                    · exact ⟨Or.inr ht₁, hs₂⟩
                  · rintro ⟨hh₁ | ht₁, hs₂⟩
                    · rcases hs₂ with hh₂ | ht₂
                      · exact Or.inl hh₁
                      · have := below₂ x ht₂
                        omega
                    · exact Or.inr ⟨ht₁, hs₂⟩
                · rw [inter]
                  simp only [hbefore₁, hbefore₂, hlo, hhi, ↓reduceIte]
                  simp only [In]
                  rw [ih₂]
                  constructor
                  · rintro (hmiddle | ⟨hs₁, ht₂⟩)
                    · exact ⟨Or.inl ⟨by omega, by omega⟩,
                        Or.inl ⟨by omega, by omega⟩⟩
                    · exact ⟨hs₁, Or.inr ht₂⟩
                  · rintro ⟨hs₁, hh₂ | ht₂⟩
                    · rcases hs₁ with hh₁ | ht₁
                      · exact Or.inl ⟨hh₁.1, by omega⟩
                      · have := below₁ x ht₁
                        omega
                    · exact Or.inr ⟨hs₁, ht₂⟩

/-- `IntvSets.ISet.R.inter_ok`. -/
theorem inter_ok {s₁ : T} (hok₁ : Ok s₁) {s₂ : T} (hok₂ : Ok s₂) :
    Ok (inter s₁ s₂) := by
  induction hok₁ generalizing s₂ with
  | nil => simpa [inter] using Ok.nil
  | @cons l₁ h₁ t₁ bounds₁ below₁ tailOk₁ ih₁ =>
      induction hok₂ with
      | nil => simpa [inter] using Ok.nil
      | @cons l₂ h₂ t₂ bounds₂ below₂ tailOk₂ ih₂ =>
          let ok₁ : Ok (.cons l₁ h₁ t₁) := .cons bounds₁ below₁ tailOk₁
          let ok₂ : Ok (.cons l₂ h₂ t₂) := .cons bounds₂ below₂ tailOk₂
          by_cases hbefore₁ : h₁ ≤ l₂
          · simpa [inter, hbefore₁] using ih₁ ok₂
          · by_cases hbefore₂ : h₂ ≤ l₁
            · simpa [inter, hbefore₁, hbefore₂] using ih₂
            · by_cases hlo : l₁ ≤ l₂
              · by_cases hhi : h₂ ≤ h₁
                · rw [inter]
                  simp only [hbefore₁, hbefore₂, hlo, hhi, ↓reduceIte]
                  refine .cons bounds₂ ?_ ih₂
                  intro x hx
                  exact below₂ x ((In_inter x ok₁ tailOk₂).mp hx).2
                · rw [inter]
                  simp only [hbefore₁, hbefore₂, hlo, hhi, ↓reduceIte]
                  refine .cons (by omega) ?_ (ih₁ ok₂)
                  intro x hx
                  exact below₁ x ((In_inter x tailOk₁ ok₂).mp hx).1
              · by_cases hhi : h₁ ≤ h₂
                · rw [inter]
                  simp only [hbefore₁, hbefore₂, hlo, hhi, ↓reduceIte]
                  refine .cons bounds₁ ?_ (ih₁ ok₂)
                  intro x hx
                  exact below₁ x ((In_inter x tailOk₁ ok₂).mp hx).1
                · rw [inter]
                  simp only [hbefore₁, hbefore₂, hlo, hhi, ↓reduceIte]
                  refine .cons (by omega) ?_ ih₂
                  intro x hx
                  exact below₂ x ((In_inter x ok₁ tailOk₂).mp hx).2

/-- `IntvSets.ISet.R.union`. -/
def union : T → T → T
  | .nil, s => s
  | s, .nil => s
  | .cons l₁ h₁ t₁, .cons l₂ h₂ t₂ =>
      add l₁ h₁ (add l₂ h₂ (union t₁ t₂))

/-- `IntvSets.ISet.R.In_ok_union`. -/
theorem In_ok_union {s₁ : T} (hok₁ : Ok s₁) {s₂ : T} (hok₂ : Ok s₂) :
    Ok (union s₁ s₂) ∧
      ∀ x, (In x s₁ ∨ In x s₂ ↔ In x (union s₁ s₂)) := by
  induction hok₁ generalizing s₂ with
  | nil =>
      refine ⟨by simpa [union] using hok₂, ?_⟩
      intro x
      simp [union, In]
  | @cons l₁ h₁ t₁ bounds₁ below₁ tailOk₁ ih =>
      cases hok₂ with
      | nil =>
          refine ⟨by simpa [union] using Ok.cons bounds₁ below₁ tailOk₁, ?_⟩
          intro x
          simp [union, In]
      | @cons l₂ h₂ t₂ bounds₂ below₂ tailOk₂ =>
          have hrec := ih tailOk₂
          have hadd₂ : Ok (add l₂ h₂ (union t₁ t₂)) :=
            add_ok hrec.1 bounds₂
          have hall : Ok (add l₁ h₁ (add l₂ h₂ (union t₁ t₂))) :=
            add_ok hadd₂ bounds₁
          refine ⟨by simpa [union] using hall, ?_⟩
          intro x
          rw [show union (.cons l₁ h₁ t₁) (.cons l₂ h₂ t₂) =
              add l₁ h₁ (add l₂ h₂ (union t₁ t₂)) by rfl]
          rw [In_add x hadd₂ l₁ h₁, In_add x hrec.1 l₂ h₂]
          rw [← hrec.2 x]
          simp only [In]
          constructor
          · rintro ((hh₁ | ht₁) | hh₂ | ht₂)
            · exact Or.inl hh₁
            · exact Or.inr (Or.inr (Or.inl ht₁))
            · exact Or.inr (Or.inl hh₂)
            · exact Or.inr (Or.inr (Or.inr ht₂))
          · rintro (hh₁ | hh₂ | ht₁ | ht₂)
            · exact Or.inl (Or.inl hh₁)
            · exact Or.inr (Or.inl hh₂)
            · exact Or.inl (Or.inr ht₁)
            · exact Or.inr (Or.inr ht₂)

/-- `IntvSets.ISet.R.beq`. -/
def beq : T → T → Bool
  | .nil, .nil => true
  | .cons l₁ h₁ t₁, .cons l₂ h₂ t₂ =>
      decide (l₁ = l₂) && decide (h₁ = h₂) && beq t₁ t₂
  | _, _ => false

/-- `IntvSets.ISet.R.beq_spec`. -/
theorem beq_spec {s₁ : T} (hok₁ : Ok s₁) {s₂ : T} (hok₂ : Ok s₂) :
    beq s₁ s₂ = true ↔ ∀ x, (In x s₁ ↔ In x s₂) := by
  induction hok₁ generalizing s₂ with
  | nil =>
      cases hok₂ with
      | nil => simp [beq, In]
      | @cons l h tail bounds below tailOk =>
          constructor
          · simp [beq]
          · intro hext
            have hmem : In l (.cons l h tail) := Or.inl ⟨Int.le_refl l, bounds⟩
            exact ((hext l).mpr hmem).elim
  | @cons l₁ h₁ t₁ bounds₁ below₁ tailOk₁ ih =>
      cases hok₂ with
      | nil =>
          constructor
          · simp [beq]
          · intro hext
            have hmem : In l₁ (.cons l₁ h₁ t₁) :=
              Or.inl ⟨Int.le_refl l₁, bounds₁⟩
            exact ((hext l₁).mp hmem).elim
      | @cons l₂ h₂ t₂ bounds₂ below₂ tailOk₂ =>
          simp only [beq, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨hl, hh⟩, htails⟩
            subst l₂
            subst h₂
            have htailExt := (ih tailOk₂).mp htails
            intro x
            simp only [In]
            constructor
            · rintro (hhead | htail)
              · exact Or.inl hhead
              · exact Or.inr ((htailExt x).mp htail)
            · rintro (hhead | htail)
              · exact Or.inl hhead
              · exact Or.inr ((htailExt x).mpr htail)
          · intro hext
            have hl : l₁ = l₂ := by
              by_cases hle : l₁ < l₂
              · have hmem₁ : In l₁ (.cons l₁ h₁ t₁) :=
                  Or.inl ⟨Int.le_refl l₁, bounds₁⟩
                rcases (hext l₁).mp hmem₁ with hhead | htail
                · omega
                · have := below₂ l₁ htail
                  omega
              · by_cases hge : l₂ < l₁
                · have hmem₂ : In l₂ (.cons l₂ h₂ t₂) :=
                    Or.inl ⟨Int.le_refl l₂, bounds₂⟩
                  rcases (hext l₂).mpr hmem₂ with hhead | htail
                  · omega
                  · have := below₁ l₂ htail
                    omega
                · omega
            subst l₂
            have hh : h₁ = h₂ := by
              by_cases hle : h₁ < h₂
              · have hmem₂ : In h₁ (.cons l₁ h₂ t₂) :=
                  Or.inl ⟨by omega, hle⟩
                rcases (hext h₁).mpr hmem₂ with hhead | htail
                · omega
                · exact (Int.lt_irrefl h₁ (below₁ h₁ htail)).elim
              · by_cases hge : h₂ < h₁
                · have hmem₁ : In h₂ (.cons l₁ h₁ t₁) :=
                    Or.inl ⟨by omega, hge⟩
                  rcases (hext h₂).mp hmem₁ with hhead | htail
                  · omega
                  · exact (Int.lt_irrefl h₂ (below₂ h₂ htail)).elim
                · omega
            subst h₂
            refine ⟨⟨rfl, rfl⟩, (ih tailOk₂).mpr ?_⟩
            intro x
            constructor
            · intro ht₁
              rcases (hext x).mp (Or.inr ht₁) with hhead | ht₂
              · have := below₁ x ht₁
                omega
              · exact ht₂
            · intro ht₂
              rcases (hext x).mpr (Or.inr ht₂) with hhead | ht₁
              · have := below₂ x ht₂
                omega
              · exact ht₁

end R

/-! ## Proof-carrying exported interface -/

/-- `IntvSets.ISet.t`: a raw interval set paired with its invariant. -/
abbrev T := { raw : R.T // R.Ok raw }

/-- `IntvSets.ISet.In`. -/
def In (x : Int) (s : T) : Prop := R.In x s.1

/-- `IntvSets.ISet.empty`. -/
def empty : T := ⟨.nil, .nil⟩

/-- `IntvSets.ISet.In_empty`. -/
theorem In_empty (x : Int) : ¬ In x empty := by
  simp [In, empty, R.In]

/-- `IntvSets.ISet.interval`. -/
def interval (lo hi : Int) : T :=
  if h : lo < hi then
    ⟨.cons lo hi .nil, .cons h (by simp [R.In]) .nil⟩
  else empty

/-- `IntvSets.ISet.In_interval`. -/
theorem In_interval (x lo hi : Int) :
    In x (interval lo hi) ↔ lo ≤ x ∧ x < hi := by
  by_cases h : lo < hi
  · simp [interval, h, In, R.In]
  · simp [interval, h, In, empty, R.In]
    omega

/-- `IntvSets.ISet.add`. -/
def add (lo hi : Int) (s : T) : T :=
  if h : lo < hi then ⟨R.add lo hi s.1, R.add_ok s.2 h⟩ else s

/-- `IntvSets.ISet.In_add`. -/
theorem In_add (x lo hi : Int) (s : T) :
    In x (add lo hi s) ↔ (lo ≤ x ∧ x < hi) ∨ In x s := by
  by_cases h : lo < hi
  · simpa [add, h, In] using R.In_add x s.2 lo hi
  · simp only [add, h, ↓reduceDIte]
    constructor
    · exact fun hx => Or.inr hx
    · rintro (hx | hx)
      · omega
      · exact hx

/-- `IntvSets.ISet.remove`. -/
def remove (lo hi : Int) (s : T) : T :=
  if h : lo < hi then ⟨R.remove lo hi s.1, R.remove_ok h s.2⟩ else s

/-- `IntvSets.ISet.In_remove`. -/
theorem In_remove (x lo hi : Int) (s : T) :
    In x (remove lo hi s) ↔ ¬ (lo ≤ x ∧ x < hi) ∧ In x s := by
  by_cases h : lo < hi
  · simpa [remove, h, In] using R.In_remove x lo hi s.2
  · simp only [remove, h, ↓reduceDIte]
    constructor
    · intro hx
      exact ⟨by omega, hx⟩
    · exact fun hx => hx.2

/-- `IntvSets.ISet.inter`. -/
def inter (s₁ s₂ : T) : T := ⟨R.inter s₁.1 s₂.1, R.inter_ok s₁.2 s₂.2⟩

/-- `IntvSets.ISet.In_inter`. -/
theorem In_inter (x : Int) (s₁ s₂ : T) :
    In x (inter s₁ s₂) ↔ In x s₁ ∧ In x s₂ := by
  exact R.In_inter x s₁.2 s₂.2

/-- `IntvSets.ISet.union`. -/
def union (s₁ s₂ : T) : T :=
  ⟨R.union s₁.1 s₂.1, (R.In_ok_union s₁.2 s₂.2).1⟩

/-- `IntvSets.ISet.In_union`. -/
theorem In_union (x : Int) (s₁ s₂ : T) :
    In x (union s₁ s₂) ↔ In x s₁ ∨ In x s₂ := by
  exact (R.In_ok_union s₁.2 s₂.2).2 x |>.symm

/-- `IntvSets.ISet.mem`. -/
def mem (x : Int) (s : T) : Bool := R.mem x s.1

/-- `IntvSets.ISet.mem_spec`. -/
theorem mem_spec (x : Int) (s : T) : mem x s = true ↔ In x s := by
  exact R.mem_In x s.2

/-- `IntvSets.ISet.contains`. -/
def contains (lo hi : Int) (s : T) : Bool :=
  if lo < hi then R.contains lo hi s.1 else true

/-- `IntvSets.ISet.contains_spec`. -/
theorem contains_spec (lo hi : Int) (s : T) :
    contains lo hi s = true ↔
      ∀ x, lo ≤ x ∧ x < hi → In x s := by
  by_cases h : lo < hi
  · simpa [contains, h, In] using R.contains_In h s.2
  · simp only [contains, h, ↓reduceIte]
    constructor
    · intro _ x hx
      omega
    · intro _
      exact True.intro

/-- `IntvSets.ISet.beq`. -/
def beq (s₁ s₂ : T) : Bool := R.beq s₁.1 s₂.1

/-- `IntvSets.ISet.beq_spec`. -/
theorem beq_spec (s₁ s₂ : T) :
    beq s₁ s₂ = true ↔ ∀ x, (In x s₁ ↔ In x s₂) := by
  exact R.beq_spec s₁.2 s₂.2

end ISet
end LCC
