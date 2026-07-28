/-
  LCC — Lean C Compiler
  Port of CompCert `lib/Ordered.v` — constructions of ordered types, for
  use with the FSet/FMap functors for finite sets and maps.

  Coq's `OrderedType` (from the FSets library) packages an equivalence
  `eq`, a strict order `lt`, and a three-way `compare` returning the
  dependent `Compare lt eq x y`. Every instance in Ordered.v takes
  `eq := Eq` (Leibniz equality) except `OrderedPair`, whose componentwise
  `eq` collapses to Leibniz equality when the components' does — so the
  Lean rendering uses a light typeclass over propositional equality:
  `lt`, `lt_trans`, `lt_not_eq`, and `compare : α → α → Ordering` with
  one correctness lemma per constructor.

  Ported: `OrderedPositive`, `OrderedZ`, `OrderedInt` (over `Int32` via
  `I32.unsigned`), `OrderedIndexed` (via an injection into `Pos`), and
  `OrderedPair`. Ordered.v has no sum construction.

  The `IndexedType` class mirrors `Maps.INDEXED_TYPE`; it lives here until
  the `IMap`/`ITree` functors are ported to `Maps.lean`.
  -- TODO: move `IndexedType` to `Maps.lean` alongside the `IMap` port,
  --       and revisit this interface when FSets/FMaps are ported.
-/
import LCC.Lib.Coqlib
import LCC.Lib.Integers

namespace LCC

/-- Light rendering of Coq's `OrderedType` module type (as instantiated
    throughout `Ordered.v`, with Leibniz equality): a strict order and a
    correct three-way comparison. -/
class OrderedType (α : Type u) where
  lt : α → α → Prop
  lt_trans : ∀ {x y z}, lt x y → lt y z → lt x z
  lt_not_eq : ∀ {x y}, lt x y → x ≠ y
  compare : α → α → Ordering
  compare_lt : ∀ {x y}, compare x y = .lt → lt x y
  compare_eq : ∀ {x y}, compare x y = .eq → x = y
  compare_gt : ∀ {x y}, compare x y = .gt → lt y x

namespace OrderedType

variable {α : Type u} [OrderedType α]

/-- Irreflexivity, a direct consequence of `lt_not_eq` (Coq derives it the
    same way where needed). -/
theorem lt_irrefl (x : α) : ¬ lt x x := fun h => lt_not_eq h rfl

/-- Coq `OrderedType.eq_dec`, derived from `compare` (each concrete
    instance below also has a `DecidableEq` already, so this is a `def`,
    not an `instance`). -/
def eq_dec (x y : α) : Decidable (x = y) :=
  match h : compare x y with
  | .eq => .isTrue (compare_eq h)
  | .lt => .isFalse (lt_not_eq (compare_lt h))
  | .gt => .isFalse fun e => lt_not_eq (compare_gt h) e.symm

end OrderedType

/-! ## The ordered type of positive numbers (`Ordered.OrderedPositive`) -/

/-- `Ordered.OrderedPositive`. Coq compares with `Pos.compare`; LCC's
    `Pos` order (`Coqlib.Plt`) is defined through `toNat`, so we compare
    the `Nat` interpretations. -/
instance OrderedPositive : OrderedType Pos where
  lt := Pos.lt
  lt_trans := Pos.lt_trans
  lt_not_eq h := Pos.lt_ne h
  compare x y :=
    if x.toNat < y.toNat then .lt
    else if x.toNat = y.toNat then .eq
    else .gt
  compare_lt {x y} h := by
    by_cases h1 : x.toNat < y.toNat
    · exact h1
    · rw [if_neg h1] at h
      by_cases h2 : x.toNat = y.toNat
      · rw [if_pos h2] at h; simp at h
      · rw [if_neg h2] at h; simp at h
  compare_eq {x y} h := by
    by_cases h1 : x.toNat < y.toNat
    · rw [if_pos h1] at h; simp at h
    · rw [if_neg h1] at h
      by_cases h2 : x.toNat = y.toNat
      · exact Pos.toNat_injective x y h2
      · rw [if_neg h2] at h; simp at h
  compare_gt {x y} h := by
    by_cases h1 : x.toNat < y.toNat
    · rw [if_pos h1] at h; simp at h
    · rw [if_neg h1] at h
      by_cases h2 : x.toNat = y.toNat
      · rw [if_pos h2] at h; simp at h
      · show y.toNat < x.toNat
        omega

/-! ## The ordered type of integers (`Ordered.OrderedZ`) -/

/-- `Ordered.OrderedZ` (Coq `Z` is LCC's `Int`). -/
instance OrderedZ : OrderedType Int where
  lt x y := x < y
  lt_trans := Int.lt_trans
  lt_not_eq h e := by subst e; exact Int.lt_irrefl _ h
  compare x y := if x < y then .lt else if x = y then .eq else .gt
  compare_lt {x y} h := by
    by_cases h1 : x < y
    · exact h1
    · rw [if_neg h1] at h
      by_cases h2 : x = y
      · rw [if_pos h2] at h; simp at h
      · rw [if_neg h2] at h; simp at h
  compare_eq {x y} h := by
    by_cases h1 : x < y
    · rw [if_pos h1] at h; simp at h
    · rw [if_neg h1] at h
      by_cases h2 : x = y
      · exact h2
      · rw [if_neg h2] at h; simp at h
  compare_gt {x y} h := by
    by_cases h1 : x < y
    · rw [if_pos h1] at h; simp at h
    · rw [if_neg h1] at h
      by_cases h2 : x = y
      · rw [if_pos h2] at h; simp at h
      · omega

/-! ## The ordered type of machine integers (`Ordered.OrderedInt`) -/

/-- `Ordered.OrderedInt`: 32-bit machine integers ordered by their
    unsigned interpretation. -/
instance OrderedInt : OrderedType Int32 where
  lt x y := I32.unsigned x < I32.unsigned y
  lt_trans := Int.lt_trans
  lt_not_eq h e := by subst e; exact Int.lt_irrefl _ h
  compare x y :=
    if I32.unsigned x < I32.unsigned y then .lt
    else if x = y then .eq
    else .gt
  compare_lt {x y} h := by
    by_cases h1 : I32.unsigned x < I32.unsigned y
    · exact h1
    · rw [if_neg h1] at h
      by_cases h2 : x = y
      · rw [if_pos h2] at h; simp at h
      · rw [if_neg h2] at h; simp at h
  compare_eq {x y} h := by
    by_cases h1 : I32.unsigned x < I32.unsigned y
    · rw [if_pos h1] at h; simp at h
    · rw [if_neg h1] at h
      by_cases h2 : x = y
      · exact h2
      · rw [if_neg h2] at h; simp at h
  compare_gt {x y} h := by
    by_cases h1 : I32.unsigned x < I32.unsigned y
    · rw [if_pos h1] at h; simp at h
    · rw [if_neg h1] at h
      by_cases h2 : x = y
      · rw [if_pos h2] at h; simp at h
      · -- As in Ordered.v: `unsigned` is injective (via `repr_unsigned`),
        -- so `x ≠ y` and `¬ lt x y` give `unsigned y < unsigned x`.
        show I32.unsigned y < I32.unsigned x
        have hne : I32.unsigned x ≠ I32.unsigned y := fun e =>
          h2 (by rw [← I32.repr_unsigned x, ← I32.repr_unsigned y, e])
        omega

/-! ## Indexed types are ordered (`Ordered.OrderedIndexed`) -/

/-- Mirror of `Maps.INDEXED_TYPE`: a type with an injection into `Pos`
    (Coq's `index`/`index_inj`; the `eq` sumbool is subsumed by
    `DecidableEq`). See the header TODO about its eventual home. -/
class IndexedType (α : Type u) where
  index : α → Pos
  index_inj : ∀ x y, index x = index y → x = y

/-- `Ordered.OrderedIndexed`: order an indexed type through its injection
    into `Pos`. A `def`, not an `instance`, mirroring Coq's explicit
    functor application (and avoiding blanket-instance overlap). -/
@[reducible] def OrderedIndexed (α : Type u) [IndexedType α] :
    OrderedType α where
  lt x y := Pos.lt (IndexedType.index x) (IndexedType.index y)
  lt_trans := Pos.lt_trans
  lt_not_eq {x y} h e := by subst e; exact Pos.lt_irrefl _ h
  compare x y :=
    OrderedType.compare (IndexedType.index x) (IndexedType.index y)
  compare_lt h := OrderedType.compare_lt (α := Pos) h
  compare_eq h := IndexedType.index_inj _ _ (OrderedType.compare_eq h)
  compare_gt h := OrderedType.compare_gt (α := Pos) h

/-! ## The product of two ordered types is ordered
    (`Ordered.OrderedPair`) -/

/-- `Ordered.OrderedPair`: lexicographic order on pairs. -/
instance OrderedPair [A : OrderedType α] [B : OrderedType β] :
    OrderedType (α × β) where
  lt x y := A.lt x.1 y.1 ∨ (x.1 = y.1 ∧ B.lt x.2 y.2)
  lt_trans {x y z} h1 h2 := by
    rcases h1 with h1 | ⟨e1, h1⟩
    · rcases h2 with h2 | ⟨e2, h2⟩
      · exact Or.inl (A.lt_trans h1 h2)
      · exact Or.inl (e2 ▸ h1)
    · rcases h2 with h2 | ⟨e2, h2⟩
      · exact Or.inl (by rw [e1]; exact h2)
      · exact Or.inr ⟨e1.trans e2, B.lt_trans h1 h2⟩
  lt_not_eq {x y} h e := by
    subst e
    rcases h with h | ⟨_, h⟩
    · exact A.lt_not_eq h rfl
    · exact B.lt_not_eq h rfl
  compare x y :=
    match A.compare x.1 y.1 with
    | .lt => .lt
    | .eq => B.compare x.2 y.2
    | .gt => .gt
  compare_lt {x y} h := by
    revert h
    cases hc : A.compare x.1 y.1 <;> intro h
    · exact Or.inl (A.compare_lt hc)
    · exact Or.inr ⟨A.compare_eq hc, B.compare_lt h⟩
    · simp at h
  compare_eq {x y} h := by
    revert h
    cases hc : A.compare x.1 y.1 <;> intro h
    · simp at h
    · obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      have e1 : x1 = y1 := A.compare_eq hc
      have e2 : x2 = y2 := B.compare_eq h
      rw [e1, e2]
    · simp at h
  compare_gt {x y} h := by
    revert h
    cases hc : A.compare x.1 y.1 <;> intro h
    · simp at h
    · exact Or.inr ⟨(A.compare_eq hc).symm, B.compare_gt h⟩
    · exact Or.inl (A.compare_gt hc)

end LCC
