/-
  LCC — Lean C Compiler
  Definitions and theorems about half-open integer intervals, ported from
  CompCert `lib/Intv.v`.
-/

namespace LCC.Intv

/-- A half-open integer interval `[lo, hi)`. -/
abbrev interv := Int × Int

/-- Membership in a half-open interval. -/
def In (x : Int) (i : interv) : Prop := i.1 ≤ x ∧ x < i.2

instance instDecidableIn (x : Int) (i : interv) : Decidable (In x i) :=
  inferInstanceAs (Decidable (i.1 ≤ x ∧ x < i.2))

theorem notin_range (x : Int) (i : interv)
    (h : x < i.1 ∨ x ≥ i.2) : ¬ In x i := by
  intro hx
  unfold In at hx
  omega

theorem range_notin (x : Int) (i : interv) (h : ¬ In x i)
    (hne : i.1 < i.2) : x < i.1 ∨ x ≥ i.2 := by
  have _ := hne
  unfold In at h
  omega

/-- An interval is empty when its upper endpoint does not exceed its lower. -/
def empty (i : interv) : Prop := i.1 ≥ i.2

instance instDecidableEmpty (i : interv) : Decidable (empty i) :=
  inferInstanceAs (Decidable (i.1 ≥ i.2))

theorem is_notempty (i : interv) (h : i.1 < i.2) : ¬ empty i := by
  unfold empty
  omega

theorem empty_notin (x : Int) (i : interv) (h : empty i) : ¬ In x i := by
  unfold empty at h
  unfold In
  omega

theorem in_notempty (x : Int) (i : interv) (h : In x i) : ¬ empty i := by
  unfold In at h
  unfold empty
  omega

/-- Two intervals are disjoint when no member of the first belongs to the second. -/
def disjoint (i j : interv) : Prop := ∀ x, In x i → ¬ In x j

theorem disjoint_sym (i j : interv) (h : disjoint i j) : disjoint j i := by
  intro x hxj hxi
  exact h x hxi hxj

theorem empty_disjoint_r (i j : interv) (h : empty j) : disjoint i j := by
  intro x _
  exact empty_notin x j h

theorem empty_disjoint_l (i j : interv) (h : empty i) : disjoint i j :=
  disjoint_sym j i (empty_disjoint_r j i h)

theorem disjoint_range (i j : interv) (h : i.2 ≤ j.1 ∨ j.2 ≤ i.1) :
    disjoint i j := by
  intro x hi hj
  unfold In at hi hj
  omega

theorem range_disjoint (i j : interv) (h : disjoint i j) :
    empty i ∨ empty j ∨ i.2 ≤ j.1 ∨ j.2 ≤ i.1 := by
  by_cases hi : empty i
  · exact Or.inl hi
  by_cases hj : empty j
  · exact Or.inr (Or.inl hj)
  right
  right
  by_cases hij : i.2 ≤ j.1
  · exact Or.inl hij
  · right
    exact Classical.byContradiction fun hji => by
      unfold empty at hi hj
      have hx : In (max i.1 j.1) i ∧ In (max i.1 j.1) j := by
        constructor <;> unfold In <;> constructor <;> omega
      exact h _ hx.1 hx.2

theorem range_disjoint' (i j : interv) (h : disjoint i j)
    (hi : i.1 < i.2) (hj : j.1 < j.2) :
    i.2 ≤ j.1 ∨ j.2 ≤ i.1 := by
  rcases range_disjoint i j h with he | he | h
  · exact absurd he (is_notempty i hi)
  · exact absurd he (is_notempty j hj)
  · exact h

instance instDecidableDisjoint (i j : interv) : Decidable (disjoint i j) := by
  by_cases hi : empty i
  · exact isTrue (empty_disjoint_l i j hi)
  by_cases hj : empty j
  · exact isTrue (empty_disjoint_r i j hj)
  by_cases hij : i.2 ≤ j.1
  · exact isTrue (disjoint_range i j (Or.inl hij))
  by_cases hji : j.2 ≤ i.1
  · exact isTrue (disjoint_range i j (Or.inr hji))
  · exact isFalse fun h => by
      rcases range_disjoint i j h with hi' | hj' | hij' | hji'
      · exact hi hi'
      · exact hj hj'
      · exact hij hij'
      · exact hji hji'

/-- Shift both endpoints by `delta`. -/
def shift (i : interv) (delta : Int) : interv := (i.1 + delta, i.2 + delta)

theorem in_shift (x : Int) (i : interv) (delta : Int) (h : In x i) :
    In (x + delta) (shift i delta) := by
  unfold In shift at *
  omega

theorem in_shift_inv (x : Int) (i : interv) (delta : Int)
    (h : In x (shift i delta)) : In (x - delta) i := by
  unfold In shift at *
  omega

end LCC.Intv
