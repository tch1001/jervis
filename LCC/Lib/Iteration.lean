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

  Not ported:
  - `GenIter` (unbounded iteration via excluded middle and constructive
    definite description, after Bertot). No compiler pass uses it — the
    dataflow solvers use `PrimIter`. -- TODO port on demand
    (`Classical.choice` covers both hypotheses).
  - `CountedLoop` (`up`/`down` folds over `Z` ranges with their unroll
    and induction lemmas). -- TODO port when a client needs it.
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

end LCC
