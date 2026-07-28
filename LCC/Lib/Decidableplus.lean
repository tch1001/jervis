/-
  LCC — Lean C Compiler
  Port of CompCert `lib/Decidableplus.v` — decidable predicates by
  reflection into computable Booleans, including quantification over finite
  types.

  Mapping of Coq's `DecidableClass.Decidable` typeclass onto Lean idioms:
  Coq's `Decidable P` is a class carrying a Boolean `Decidable_witness`
  plus a spec `witness = true <-> P`; Lean core's `Decidable P` plays the
  same role, with `decide P` as the witness and
  `of_decide_eq_true`/`decide_eq_true_eq` as the spec (`Decidable_sound` /
  `Decidable_spec`).

  Subsumed by Lean core instances (not ported — porting them would clash
  with the core instances, which typeclass search finds automatically):
  - `Decidable_not`, `Decidable_and`, `Decidable_or`,
    `Decidable_implies`, `Decidable_equiv`: core has `Decidable` instances
    for `¬`, `∧`, `∨`, `→`, `↔` over decidable propositions.
  - `Decidable_eq_bool`, `Decidable_eq_nat`, `Decidable_eq_positive`,
    `Decidable_eq_Z`: core `DecidableEq` instances for `Bool`, `Nat`,
    `LCC.Pos` (deriving, see `LCC/Lib/Positive.lean`), `Int` (Coq `Z`).
  - `Decidable_le_Z`, `Decidable_lt_Z`, `Decidable_ge_Z`, `Decidable_gt_Z`:
    core `Decidable` instances for `(· ≤ ·)`, `(· < ·)` on `Int`;
    `x ≥ y`/`x > y` unfold to `y ≤ x`/`y < x`.
  - `Decidable_divides`: core `Int.decidableDvd`.
  - `Decidable_forall_in_list`, `Decidable_exists_in_list`: core instances
    `List.decidableBAll` / `List.decidableBEx` decide `∀ x ∈ l, p x` and
    `∃ x ∈ l, p x` (notation for `∃ x, x ∈ l ∧ p x`, Coq's exact shape).

  Ported:
  - The `decide_goal` tactic (as a macro).
  - `Decidable_eq` (`decidableEq`).
  - The `Finite` class with its `Decidable_forall`/`Decidable_exists`
    decision procedures, and the `Finite_bool`/`Finite_pair`/
    `Finite_option` instances.
-/
import LCC.Lib.Coqlib

namespace LCC

universe u v

/-! ## The `decide_goal` tactic -/

/-- `Decidableplus.decide_goal` (Coq:
    `Ltac decide_goal := eapply Decidable_sound; reflexivity`): prove a
    decidable proposition by computing its Boolean witness.  Lean finds the
    `Decidable` instance by typeclass search, as Coq finds its `Decidable`
    class instance. -/
macro "decide_goal" : tactic => `(tactic| exact of_decide_eq_true rfl)

/-! ## Deciding equalities -/

/-- `Decidableplus.Decidable_eq`: from a CompCert-style equality decider
    (Coq: `eqdec : forall x y, {x=y}+{x<>y}`), decide a given equation.
    When the decider is registered as a `DecidableEq A` instance, Lean's
    typeclass search makes this call unnecessary. -/
def decidableEq (eqdec : ∀ x y : A, Decidable (x = y)) (x y : A) : Decidable (x = y) :=
  eqdec x y

/-! ## Types with finitely many elements -/

/-- `Decidableplus.Finite`: types with finitely many elements, enumerated
    by an explicit list that contains every inhabitant. -/
class Finite (T : Type u) where
  /-- `Finite_elements`: the exhaustive list of inhabitants. -/
  elements : List T
  /-- `Finite_elements_spec`: every inhabitant occurs in `elements`. -/
  elements_spec : ∀ x : T, x ∈ elements

namespace Finite

/-- `Decidableplus.Decidable_forall`: decide universal quantification over
    a finite type by testing every element of the enumeration.  Unlike the
    Coq original this is *not* a global instance: a blanket
    `Decidable (∀ x, p x)` instance would be attempted on every universally
    quantified goal during typeclass search.  Call it explicitly instead. -/
def decForall [fT : Finite T] (p : T → Prop) [DecidablePred p] :
    Decidable (∀ x, p x) :=
  match List.decidableBAll p fT.elements with
  | isTrue h => isTrue fun x => h x (fT.elements_spec x)
  | isFalse h => isFalse fun hall => h fun x _ => hall x

/-- `Decidableplus.Decidable_exists`: decide existential quantification
    over a finite type by testing every element of the enumeration.  Not a
    global instance either (see `decForall`).  Implemented via `List.any`
    rather than `List.decidableBEx` because `∃`-elimination cannot build
    the `Decidable` (Type-valued) result directly. -/
def decExists [fT : Finite T] (p : T → Prop) [DecidablePred p] :
    Decidable (∃ x, p x) :=
  match h : fT.elements.any (fun x => decide (p x)) with
  | true => isTrue (by
      rw [List.any_eq_true] at h
      obtain ⟨x, _, hx⟩ := h
      exact ⟨x, of_decide_eq_true hx⟩)
  | false => isFalse (by
      intro ⟨x, hpx⟩
      rw [List.any_eq_false] at h
      exact h x (fT.elements_spec x) (decide_eq_true hpx))

end Finite

/-! ### Some examples of finite types -/

/-- `Decidableplus.Finite_bool`. -/
instance finiteBool : Finite Bool where
  elements := [false, true]
  elements_spec := by intro x; cases x <;> simp

/-- `Decidableplus.Finite_pair`: the Cartesian product of finite types is
    finite; `elements` is Coq's `list_prod`. -/
instance finitePair [fA : Finite A] [fB : Finite B] : Finite (A × B) where
  elements := fA.elements.flatMap fun a => fB.elements.map fun b => (a, b)
  elements_spec := by
    intro x
    obtain ⟨a, b⟩ := x
    rw [List.mem_flatMap]
    exact ⟨a, fA.elements_spec a, List.mem_map.mpr ⟨b, fB.elements_spec b, rfl⟩⟩

/-- `Decidableplus.Finite_option`: adjoining a `none` element preserves
    finiteness. -/
instance finiteOption [fA : Finite A] : Finite (Option A) where
  elements := none :: fA.elements.map some
  elements_spec := by
    intro x
    cases x with
    | none => exact List.Mem.head _
    | some a => exact List.Mem.tail _ (List.mem_map.mpr ⟨a, fA.elements_spec a, rfl⟩)

end LCC
