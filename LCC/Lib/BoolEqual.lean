/-
  LCC — Lean C Compiler
  Port of CompCert `lib/BoolEqual.v` — Boolean-valued equalities and their
  correctness lemmas, used to build decidable equalities that are cheap to
  compute (CompCert: small transparent `beq` terms with opaque correctness
  proofs).

  Ported:
  - The four lemmas of Coq's `Module BE`: `proj_sumbool_is_true`,
    `false_not_true`, `proj_sumbool_true`, `dec_eq_from_bool_eq`.  Coq's
    `proj_sumbool (a : {P}+{~P}) : bool` is rendered as Lean's
    `Decidable.decide`; a Coq hypothesis `forall x y, {x=y}+{x<>y}` becomes a
    `Decidable`-valued function `∀ x y, Decidable (x = y)`.
  - `LawfulBEq` liftings for `List`, `Option` and `Prod` (Lean core has the
    `BEq` instances but not their lawfulness, which lives in Batteries).
    These play the role of the `list_eq_dec` branch of Coq's `bool_eq_base`
    tactic and give the building blocks for hand-rolled `beq` correctness
    proofs.
  - `decEqOfLawfulBEq`, the instance-shaped specialisation of
    `dec_eq_from_bool_eq`.

  Not ported (with the replacement story):
  - `BE.bool_eq` (the `Type`-valued marker) and the Ltac machinery
    `bool_eq_base`/`bool_eq_case`/`bool_eq`/`bool_eq_refl*`/`bool_eq_sound*`,
    and the user-facing tactics `boolean_equality` and
    `decidable_equality_from`.  They exist to *generate* a Boolean equality
    from the shape of a Coq inductive and to discharge its correctness
    proofs by reflection tactics.  Lean has no equivalent term generator;
    clients (in CompCert: `x86/Op.v`'s `beq_operation` +
    `decidable_equality_from beq_operation`) instead define `beq` by hand
    (or `deriving BEq`), prove the two correctness properties
    `∀ x, beq x x = true` and `∀ x y, beq x y = true → x = y` by case
    analysis using the `LawfulBEq` liftings below, and wrap everything with
    `BE.decEqFromBoolEq` — which is exactly what Coq's
    `decidable_equality_from` tactic applies.  For most inductives,
    `deriving DecidableEq` makes even that unnecessary.
-/
import LCC.Lib.Coqlib

namespace LCC

universe u v

/-! ## The four lemmas of Coq's `Module BE` -/

namespace BE

/-- `BE.proj_sumbool_is_true`: a decidable equality test (Coq:
    `proj_sumbool (f x x)` for `f : forall x y, {x=y}+{x<>y}`) returns
    `true` on identical arguments. -/
theorem proj_sumbool_is_true {A : Type u} (f : ∀ x y : A, Decidable (x = y)) (x : A) :
    @decide (x = x) (f x x) = true := by
  cases f x x with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

/-- `BE.false_not_true`: from `false = true`, anything follows. -/
theorem false_not_true (P : Prop) (h : false = true) : P :=
  Bool.noConfusion h

/-- `BE.proj_sumbool_true`: if the Boolean reflection of a decidable
    equality test is `true`, the two arguments are equal (Coq:
    `proj_sumbool a = true -> x = y` for `a : {x=y}+{x<>y}`). -/
theorem proj_sumbool_true {A : Type u} (x y : A) (d : Decidable (x = y)) :
    @decide (x = y) d = true → x = y := by
  cases d with
  | isTrue h => exact fun _ => h
  | isFalse _ => exact fun h => Bool.noConfusion h

/-- `BE.dec_eq_from_bool_eq`: a Boolean equality `f` together with its two
    correctness proofs (`f_refl`, `f_sound`) yields a decidable equality.
    This is the lemma that Coq's `decidable_equality_from beq` tactic
    applies; Lean clients of the CompCert port call it directly to obtain a
    `DecidableEq` instance from a hand-written `beq`. -/
def decEqFromBoolEq {A : Type u} (f : A → A → Bool)
    (f_refl : ∀ x, f x x = true) (f_sound : ∀ x y, f x y = true → x = y) :
    DecidableEq A :=
  fun x y =>
    match h : f x y with
    | true => isTrue (f_sound x y h)
    | false => isFalse fun e => by subst e; rw [f_refl x] at h; exact Bool.noConfusion h

end BE

/-! ## `LawfulBEq` liftings (`bool_eq_base`'s `list_eq_dec` branch, and the
    analogous `option`/`prod` liftings CompCert performs by hand)

Lean core provides `BEq` for `List`, `Option`, `Prod` but not the
corresponding `LawfulBEq` instances (those live in Batteries, which this
project does not depend on). -/

/-- `LawfulBEq (List α)` lifted pointwise; corresponds to the use of Coq's
    `list_eq_dec` inside `BoolEqual.bool_eq_base`. -/
instance lawfulBEqList [BEq A] [LawfulBEq A] : LawfulBEq (List A) where
  eq_of_beq {xs ys} h := by
    induction xs generalizing ys with
    | nil =>
        cases ys with
        | nil => rfl
        | cons b bs => exact Bool.noConfusion h
    | cons a as ih =>
        cases ys with
        | nil => exact Bool.noConfusion h
        | cons b bs =>
            rw [show (a :: as == b :: bs) = (a == b && (as == bs)) from rfl,
                Bool.and_eq_true] at h
            obtain ⟨h1, h2⟩ := h
            rw [LawfulBEq.eq_of_beq h1, ih h2]
  rfl {xs} := by
    induction xs with
    | nil => rfl
    | cons a as ih =>
        show (a == a && (as == as)) = true
        rw [ReflBEq.rfl, ih]
        rfl

/-- `LawfulBEq (Option α)` lifted pointwise. -/
instance lawfulBEqOption [BEq A] [LawfulBEq A] : LawfulBEq (Option A) where
  eq_of_beq {x y} h := by
    cases x with
    | none =>
        cases y with
        | none => rfl
        | some b => exact Bool.noConfusion h
    | some a =>
        cases y with
        | none => exact Bool.noConfusion h
        | some b => rw [LawfulBEq.eq_of_beq h]
  rfl {x} := by
    cases x with
    | none => rfl
    | some a => exact ReflBEq.rfl

/-- `LawfulBEq (α × β)` lifted componentwise. -/
instance lawfulBEqProd [BEq A] [LawfulBEq A] [BEq B] [LawfulBEq B] :
    LawfulBEq (A × B) where
  eq_of_beq {x y} h := by
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    replace h : (a == c && b == d) = true := h
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [LawfulBEq.eq_of_beq h1, LawfulBEq.eq_of_beq h2]
  rfl {x} := by
    obtain ⟨a, b⟩ := x
    show (a == a && b == b) = true
    rw [ReflBEq.rfl, ReflBEq.rfl]
    rfl

/-- Instance-shaped specialisation of `BE.dec_eq_from_bool_eq`: from a
    lawful Boolean equality, build a decidable equality.  Not declared a
    global instance (Batteries declares the equivalent at low priority):
    turning it on globally would make typeclass search attempt `LawfulBEq`
    synthesis for every `DecidableEq` goal.  Clients instantiate it
    explicitly. -/
def decEqOfLawfulBEq (A : Type u) [BEq A] [LawfulBEq A] : DecidableEq A :=
  BE.decEqFromBoolEq (· == ·) (fun _ => ReflBEq.rfl) (fun _ _ => LawfulBEq.eq_of_beq)

end LCC
