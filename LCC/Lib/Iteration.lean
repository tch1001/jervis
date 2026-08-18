/-
  LCC — Lean C Compiler
  Port of CompCert `lib/Iteration.v` — bounded and unbounded iterators:
  functional encodings of a general "while" loop iterating a `step`
  function of type `A → B ⊕ A` (`inl b` stops with result `b`, `inr a'`
  continues from `a'`).

  Ported:
  - `WfIter`: iteration terminating because the state decreases along a
    well-founded order. Coq builds `iterate_rec` by structural recursion
    on an `Acc` proof (via the `step_info` repackaging); Lean's
    `WellFounded.fix` is exactly that recursor, so `iterate` is defined
    with it directly and `step_info` is not needed.
  - `PrimIter`: iteration bounded by `num_iterations` units of fuel,
    returning `Option B`. Coq must represent the fuel as a `positive` and
    recurse Noetherianly on `Plt` because a Peano `nat` of that size is
    unrepresentable; Lean's `Nat` is binary, so plain structural
    recursion on `Nat` fuel works.

  - `GenIter`: classical unbounded iteration after Bertot, using
    `Classical.choose` for the unique limit of finite approximations.
  - `CountedLoop`: `up`/`down` folds over integer ranges, with the split,
    reverse-unroll, and induction laws from CompCert.
-/
import LCC.Lib.Coqlib

namespace LCC

/-! ## Terminating iteration (`Iteration.WfIter`) -/

namespace WfIter

section Iteration

variable {A : Type u} {B : Type v}
variable (step : A → B ⊕ A)
variable (ord : A → A → Prop)
variable (ord_wf : WellFounded ord)
variable (step_decr : ∀ a a', step a = .inr a' → ord a' a)

/-- `WfIter.iterate` (subsuming `WfIter.iterate_rec`, see header). -/
def iterate (a : A) : B :=
  WellFounded.fix ord_wf
    (fun x rec =>
      match h : step x with
      | .inl b => b
      | .inr a' => rec a' (step_decr x a' h))
    a

/-- Unrolling equation for `iterate` (implicit in Coq's `iterate_rec`
    fixpoint equations). -/
theorem unroll_iterate (a : A) :
    iterate step ord ord_wf step_decr a =
      match _h : step a with
      | .inl b => b
      | .inr a' => iterate step ord ord_wf step_decr a' := by
  unfold iterate
  rw [WellFounded.fix_eq]

/-- `WfIter.iterate_prop`: the Hoare-logic "while" rule — an invariant
    `P` preserved by `step` and implying `Q` at exit holds of the
    result. -/
theorem iterate_prop (P : A → Prop) (Q : B → Prop)
    (step_prop : ∀ a, P a →
      match step a with | .inl b => Q b | .inr a' => P a')
    (a : A) : P a → Q (iterate step ord ord_wf step_decr a) := by
  refine WellFounded.induction
    (C := fun a => P a → Q (iterate step ord ord_wf step_decr a))
    ord_wf a fun x ih => ?_
  intro hx
  rw [unroll_iterate]
  have hs := step_prop x hx
  split
  · next b hb => rw [hb] at hs; exact hs
  · next a' ha' => rw [ha'] at hs; exact ih a' (step_decr x a' ha') hs

end Iteration

end WfIter

/-! ## Bounded iteration (`Iteration.PrimIter`) -/

namespace PrimIter

section Iteration

variable {A : Type u} {B : Type v}
variable (step : A → B ⊕ A)

/-- `PrimIter.num_iterations`: the (large) fuel bound, `10^12`. -/
def num_iterations : Nat := 1000000000000

/-- `PrimIter.iter`: at most `n` iterations of `step`, `none` when the
    fuel runs out. Structural recursion on `Nat` fuel (see header for why
    Coq instead recurses on `Plt` over `positive`). -/
def iter : Nat → A → Option B
  | 0, _ => none
  | n + 1, s =>
    match step s with
    | .inl res => some res
    | .inr s' => iter n s'

/-- `PrimIter.iterate`: `iter` with `num_iterations` units of fuel. -/
def iterate (s : A) : Option B :=
  iter step num_iterations s

/-- The invariance property for `iter` (the `REC` assertion inside the
    proof of `PrimIter.iterate_prop`). -/
theorem iter_prop (P : A → Prop) (Q : B → Prop)
    (step_prop : ∀ a, P a →
      match step a with | .inl b => Q b | .inr a' => P a') :
    ∀ (n : Nat) (a : A) (b : B), iter step n a = some b → P a → Q b := by
  intro n
  induction n with
  | zero =>
    intro a b h
    simp [iter] at h
  | succ n ih =>
    intro a b h hp
    have hs := step_prop a hp
    simp only [iter] at h
    revert h hs
    cases step a <;> intro h hs
    · cases h
      exact hs
    · exact ih _ b h hs

/-- `PrimIter.iterate_prop`. -/
theorem iterate_prop (P : A → Prop) (Q : B → Prop)
    (step_prop : ∀ a, P a →
      match step a with | .inl b => Q b | .inr a' => P a')
    (a : A) (b : B) (h : iterate step a = some b) (hp : P a) : Q b :=
  iter_prop step P Q step_prop num_iterations a b h hp

end Iteration

end PrimIter

/-! ## General (possibly nonterminating) iteration (`Iteration.GenIter`) -/

namespace GenIter

section Iteration

variable {A : Type u} {B : Type v}
variable (step : A → B ⊕ A)

/-- `GenIter.B_le`: information ordering on optional results. -/
def B_le (x y : Option B) : Prop := x = none ∨ y = x

/-- `GenIter.F_le`: pointwise information ordering. -/
def F_le (x y : A → Option B) : Prop := ∀ a, B_le (x a) (y a)

/-- `GenIter.F_iter`. -/
def F_iter (next : A → Option B) (a : A) : Option B :=
  match step a with
  | .inl b => some b
  | .inr a' => next a'

/-- `GenIter.F_iter_monot`. -/
theorem F_iter_monot {f g : A → Option B} (hfg : F_le f g) :
    F_le (F_iter step f) (F_iter step g) := by
  intro a
  simp only [F_iter]
  split
  · exact Or.inr rfl
  · exact hfg _

/-- `GenIter.iter`: the `n`th finite approximation. -/
def iter : Nat → A → Option B
  | 0, _ => none
  | n + 1, a => F_iter step (iter n) a

/-- `GenIter.iter_monot`. -/
theorem iter_monot {p q : Nat} (hpq : p ≤ q) :
    F_le (iter step p) (iter step q) := by
  induction p generalizing q with
  | zero =>
      intro a
      exact Or.inl rfl
  | succ p ih =>
      cases q with
      | zero => omega
      | succ q =>
          simp only [iter]
          exact F_iter_monot step (ih (by omega))

/-- `GenIter.iter_either`. -/
theorem iter_either (a : A) :
    (∃ n b, iter step n a = some b) ∨
      ∀ n, iter step n a = none := by
  classical
  by_cases h : ∃ n b, iter step n a = some b
  · exact Or.inl h
  · right
    intro n
    cases hi : iter step n a with
    | none => rfl
    | some b => exact (h ⟨n, b, hi⟩).elim

/-- `GenIter.converges_to`. -/
def converges_to (a : A) (b : Option B) : Prop :=
  ∃ n, ∀ m, n ≤ m → iter step m a = b

/-- `GenIter.converges_to_Some`. -/
theorem converges_to_Some {a : A} {n : Nat} {b : B}
    (h : iter step n a = some b) : converges_to step a (some b) := by
  refine ⟨n, ?_⟩
  intro m hnm
  rcases iter_monot step hnm a with hnone | heq
  · rw [h] at hnone
    contradiction
  · simpa [h] using heq

/-- `GenIter.converges_to_exists`. -/
theorem converges_to_exists (a : A) : ∃ b, converges_to step a b := by
  rcases iter_either step a with ⟨n, b, h⟩ | hnone
  · exact ⟨some b, converges_to_Some step h⟩
  · refine ⟨none, 0, ?_⟩
    intro m _
    exact hnone m

/-- `GenIter.converges_to_unique`. -/
theorem converges_to_unique {a : A} {b b' : Option B}
    (hb : converges_to step a b) (hb' : converges_to step a b') : b = b' := by
  rcases hb with ⟨n, hn⟩
  rcases hb' with ⟨n', hn'⟩
  have h₁ := hn (max n n') (Nat.le_max_left n n')
  have h₂ := hn' (max n n') (Nat.le_max_right n n')
  exact h₁.symm.trans h₂

/-- `GenIter.converges_to_exists_uniquely`. -/
theorem converges_to_exists_uniquely (a : A) :
    ∃ b, converges_to step a b ∧
      ∀ b', converges_to step a b' → b' = b := by
  rcases converges_to_exists step a with ⟨b, hb⟩
  exact ⟨b, hb, fun b' hb' => converges_to_unique step hb' hb⟩

/-- `GenIter.iterate`.  As in the Coq implementation this is classical and
    therefore noncomputable; `none` denotes divergence. -/
noncomputable def iterate (a : A) : Option B :=
  Classical.choose (converges_to_exists step a)

/-- `GenIter.iterate_converges_to`. -/
theorem iterate_converges_to (a : A) :
    converges_to step a (iterate step a) :=
  Classical.choose_spec (converges_to_exists step a)

/-- `GenIter.converges_to_iterate`. -/
theorem converges_to_iterate {a : A} {b : Option B}
    (hb : converges_to step a b) : iterate step a = b :=
  converges_to_unique step (iterate_converges_to step a) hb

/-- `GenIter.iter_prop`. -/
theorem iter_prop (P : A → Prop) (Q : B → Prop)
    (step_prop : ∀ a, P a →
      match step a with | .inl b => Q b | .inr a' => P a') :
    ∀ n a b, P a → iter step n a = some b → Q b := by
  intro n
  induction n with
  | zero => simp [iter]
  | succ n ih =>
      intro a b hp hit
      have hs := step_prop a hp
      cases hstep : step a with
      | inl res =>
          simp [iter, F_iter, hstep] at hit hs
          cases hit
          exact hs
      | inr a' =>
          simp [iter, F_iter, hstep] at hit hs
          exact ih _ _ hs hit

/-- `GenIter.iterate_prop`. -/
theorem iterate_prop (P : A → Prop) (Q : B → Prop)
    (step_prop : ∀ a, P a →
      match step a with | .inl b => Q b | .inr a' => P a')
    {a : A} {b : B} (hit : iterate step a = some b) (hp : P a) : Q b := by
  rcases iterate_converges_to step a with ⟨n, hn⟩
  apply iter_prop step P Q step_prop n a b hp
  simpa [hit] using hn n (Nat.le_refl n)

end Iteration

end GenIter

/-! ## Counted integer loops (`Iteration.CountedLoop`) -/

namespace CountedLoop

section CountedLoop

variable {A : Type u} (f : Int → A → A)

/-- `CountedLoop.up`. -/
def up (lo hi : Int) (a : A) : A :=
  if _h : lo < hi then up (lo + 1) hi (f lo a) else a
termination_by (hi - lo).toNat
decreasing_by simp_wf; omega

/-- `CountedLoop.unroll_up`. -/
theorem unroll_up (lo hi : Int) (a : A) :
    up f lo hi a = if lo < hi then up f (lo + 1) hi (f lo a) else a := by
  rw [up]
  by_cases h : lo < hi <;> simp only [h, ↓reduceDIte, ↓reduceIte]

/-- `CountedLoop.up_split`. -/
theorem up_split (lo mid hi : Int) (a : A)
    (hrange : lo ≤ mid ∧ mid ≤ hi) :
    up f lo hi a = up f mid hi (up f lo mid a) := by
  by_cases hlt : lo < mid
  · rw [unroll_up f lo hi a, if_pos (by omega)]
    rw [unroll_up f lo mid a, if_pos hlt]
    exact up_split (lo + 1) mid hi (f lo a) (by omega)
  · have heq : lo = mid := by omega
    subst mid
    rw [unroll_up f lo lo a, if_neg (by omega)]
termination_by (mid - lo).toNat
decreasing_by simp_wf; omega

/-- `CountedLoop.unroll_up_rev`. -/
theorem unroll_up_rev (lo hi : Int) (a : A) :
    up f lo hi a =
      if lo < hi then f (hi - 1) (up f lo (hi - 1) a) else a := by
  by_cases hlt : lo < hi
  · rw [if_pos hlt, up_split f lo (hi - 1) hi a (by omega)]
    rw [unroll_up f (hi - 1) hi (up f lo (hi - 1) a), if_pos (by omega)]
    rw [show hi - 1 + 1 = hi by omega]
    rw [unroll_up f hi hi, if_neg (by omega)]
  · rw [if_neg hlt, unroll_up f lo hi a, if_neg hlt]

private theorem up_induction_aux
    (P : Int → A → Prop) (lower hi : Int)
    (stepP : ∀ i a, lower ≤ i ∧ i < hi → P i a → P (i + 1) (f i a))
    (i : Int) (hlower : lower ≤ i) (hupper : i ≤ hi)
    (a : A) (hP : P i a) : P hi (up f i hi a) := by
  by_cases hlt : i < hi
  · rw [unroll_up f i hi a, if_pos hlt]
    exact up_induction_aux P lower hi stepP (i + 1) (by omega) (by omega)
      (f i a) (stepP i a (by omega) hP)
  · have heq : i = hi := by omega
    subst i
    rw [unroll_up f hi hi a, if_neg (by omega)]
    exact hP
termination_by (hi - i).toNat
decreasing_by simp_wf; omega

/-- `CountedLoop.up_induction`. -/
theorem up_induction (P : Int → A → Prop) (lo hi : Int) (a : A)
    (stepP : ∀ i a, lo ≤ i ∧ i < hi → P i a → P (i + 1) (f i a))
    (hbase : P (min lo hi) a) : P hi (up f lo hi a) := by
  by_cases hle : lo ≤ hi
  · have hmin : min lo hi = lo := Int.min_eq_left hle
    exact up_induction_aux f P lo hi stepP lo (Int.le_refl lo) hle a (hmin ▸ hbase)
  · have hmin : min lo hi = hi := Int.min_eq_right (by omega)
    rw [unroll_up f lo hi a, if_neg (by omega)]
    exact hmin ▸ hbase

/-- `CountedLoop.down`. -/
def down (hi lo : Int) (a : A) : A :=
  if _h : lo < hi then down (hi - 1) lo (f (hi - 1) a) else a
termination_by (hi - lo).toNat
decreasing_by simp_wf; omega

/-- `CountedLoop.unroll_down`. -/
theorem unroll_down (hi lo : Int) (a : A) :
    down f hi lo a =
      if lo < hi then down f (hi - 1) lo (f (hi - 1) a) else a := by
  rw [down]
  by_cases h : lo < hi <;> simp only [h, ↓reduceDIte, ↓reduceIte]

/-- `CountedLoop.down_split`. -/
theorem down_split (lo mid hi : Int) (a : A)
    (hrange : lo ≤ mid ∧ mid ≤ hi) :
    down f hi lo a = down f mid lo (down f hi mid a) := by
  by_cases hlt : mid < hi
  · rw [unroll_down f hi lo a, if_pos (by omega)]
    rw [unroll_down f hi mid a, if_pos hlt]
    exact down_split lo mid (hi - 1) (f (hi - 1) a) (by omega)
  · have heq : mid = hi := by omega
    subst mid
    rw [unroll_down f hi hi a, if_neg (by omega)]
termination_by (hi - mid).toNat
decreasing_by simp_wf; omega

/-- `CountedLoop.unroll_down_rev`. -/
theorem unroll_down_rev (hi lo : Int) (a : A) :
    down f hi lo a =
      if lo < hi then f lo (down f hi (lo + 1) a) else a := by
  by_cases hlt : lo < hi
  · rw [if_pos hlt, down_split f lo (lo + 1) hi a (by omega)]
    rw [unroll_down f (lo + 1) lo (down f hi (lo + 1) a), if_pos (by omega)]
    rw [show lo + 1 - 1 = lo by omega]
    rw [unroll_down f lo lo, if_neg (by omega)]
  · rw [if_neg hlt, unroll_down f hi lo a, if_neg hlt]

private theorem down_induction_aux
    (P : Int → A → Prop) (lo upper : Int)
    (stepP : ∀ i a, lo ≤ i ∧ i < upper → P (i + 1) a → P i (f i a))
    (i : Int) (hlower : lo ≤ i) (hupper : i ≤ upper)
    (a : A) (hP : P i a) : P lo (down f i lo a) := by
  by_cases hlt : lo < i
  · rw [unroll_down f i lo a, if_pos hlt]
    apply down_induction_aux P lo upper stepP (i - 1) (by omega) (by omega)
      (f (i - 1) a)
    apply stepP (i - 1) a (by omega)
    rw [show i - 1 + 1 = i by omega]
    exact hP
  · have heq : i = lo := by omega
    subst i
    rw [unroll_down f lo lo a, if_neg (by omega)]
    exact hP
termination_by (i - lo).toNat
decreasing_by simp_wf; omega

/-- `CountedLoop.down_induction`. -/
theorem down_induction (P : Int → A → Prop) (lo hi : Int) (a : A)
    (stepP : ∀ i a, lo ≤ i ∧ i < hi → P (i + 1) a → P i (f i a))
    (hbase : P (max lo hi) a) : P lo (down f hi lo a) := by
  by_cases hle : lo ≤ hi
  · have hmax : max lo hi = hi := Int.max_eq_right hle
    exact down_induction_aux f P lo hi stepP hi hle (Int.le_refl hi) a
      (hmax ▸ hbase)
  · have hmax : max lo hi = lo := Int.max_eq_left (by omega)
    rw [unroll_down f hi lo a, if_neg (by omega)]
    exact hmax ▸ hbase

end CountedLoop

end CountedLoop

end LCC
