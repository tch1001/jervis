/-
  LCC — Lean C Compiler
  Port of CompCert `common/Subtyping.v` — a solver for constraints of the
  forms `ty <: T(x)`, `T(x) <: ty`, and `T(x) <: T(y)`.

  Coq's `TYPE_ALGEBRA` module type becomes the `TypeAlgebra` typeclass and
  the `SubSolver` functor becomes the namespace `SubSolver`.
-/
import LCC.Lib.Coqlib
import LCC.Lib.Maps
import LCC.Common.Errors

namespace LCC

/-! ## The base-type algebra (`Subtyping.TYPE_ALGEBRA`) -/

/-- Base types, their decidable subtype relation, bounded joins/meets, and
    the finite-height weight used to prove solver termination. -/
class TypeAlgebra (T : Type u) where
  eq : DecidableEq T
  default : T
  sub : T → T → Prop
  sub_refl : ∀ x, sub x x
  sub_trans : ∀ x y z, sub x y → sub y z → sub x z
  sub_dec : ∀ x y, Decidable (sub x y)

  lub : T → T → T
  lub_left : ∀ x y z, sub x z → sub y z → sub x (lub x y)
  lub_right : ∀ x y z, sub x z → sub y z → sub y (lub x y)
  lub_min : ∀ x y z, sub x z → sub y z → sub (lub x y) z

  glb : T → T → T
  glb_left : ∀ x y z, sub z x → sub z y → sub (glb x y) x
  glb_right : ∀ x y z, sub z x → sub z y → sub (glb x y) y
  glb_max : ∀ x y z, sub z x → sub z y → sub z (glb x y)

  low_bound : T → T
  high_bound : T → T
  low_bound_sub : ∀ t, sub (low_bound t) t
  low_bound_minorant : ∀ x y, sub x y → sub (low_bound y) x
  high_bound_sub : ∀ t, sub t (high_bound t)
  high_bound_majorant : ∀ x y, sub x y → sub y (high_bound x)

  weight : T → Nat
  max_weight : Nat
  weight_range : ∀ t, weight t ≤ max_weight
  weight_sub : ∀ x y, sub x y → weight x ≤ weight y
  weight_sub_strict : ∀ x y, sub x y → x ≠ y → weight x < weight y

instance TypeAlgebra.instDecidableEq [A : TypeAlgebra T] : DecidableEq T :=
  A.eq

instance TypeAlgebra.instInhabited [A : TypeAlgebra T] : Inhabited T :=
  ⟨A.default⟩

instance TypeAlgebra.instDecidableSub [A : TypeAlgebra T] (x y : T) :
    Decidable (A.sub x y) :=
  A.sub_dec x y

namespace SubSolver

variable {T : Type u} [A : TypeAlgebra T]

/-! ## Constraint environments -/

/-- `Subtyping.SubSolver.bounds`: current lower and upper bounds for a
    variable, together with their consistency proof. -/
inductive Bounds (T : Type u) [A : TypeAlgebra T] : Type u where
  | B (lo hi : T) (sub : A.sub lo hi) : Bounds T

/-- `Subtyping.SubSolver.constraint`. -/
abbrev Constraint : Type := Pos × Pos

/-- `Subtyping.SubSolver.typenv`. -/
structure Typenv (T : Type u) [TypeAlgebra T] where
  te_typ : PTree.t (Bounds T)
  te_sub : List Constraint

/-- `Subtyping.SubSolver.initial`. -/
def initial : Typenv T := ⟨PTree.empty (Bounds T), []⟩

/-! ## Adding constraints -/

/-- `Subtyping.SubSolver.type_def`: add the constraint `ty <: T(x)`. -/
def type_def (e : Typenv T) (x : Pos) (ty : T) : Res (Typenv T) :=
  match PTree.get x e.te_typ with
  | none =>
      let b := Bounds.B ty (A.high_bound ty) (A.high_bound_sub ty)
      .ok ⟨PTree.set x b e.te_typ, e.te_sub⟩
  | some (.B lo hi s₁) =>
      if s₂ : A.sub ty hi then
        let lo' := A.lub lo ty
        if lo = lo' then .ok e
        else
          let b := Bounds.B lo' hi (A.lub_min lo ty hi s₁ s₂)
          .ok ⟨PTree.set x b e.te_typ, e.te_sub⟩
      else
        .error [.MSG "bad definition of variable ", .POS x]

/-- `Subtyping.SubSolver.type_defs`. -/
def type_defs : Typenv T → List Pos → List T → Res (Typenv T)
  | e, [], [] => .ok e
  | e, r₁ :: rs, ty₁ :: tys => do
      let e₁ ← type_def e r₁ ty₁
      type_defs e₁ rs tys
  | _, _, _ => .error (msg "arity mismatch")

/-- `Subtyping.SubSolver.type_use`: add the constraint `T(x) <: ty`. -/
def type_use (e : Typenv T) (x : Pos) (ty : T) : Res (Typenv T) :=
  match PTree.get x e.te_typ with
  | none =>
      let b := Bounds.B (A.low_bound ty) ty (A.low_bound_sub ty)
      .ok ⟨PTree.set x b e.te_typ, e.te_sub⟩
  | some (.B lo hi s₁) =>
      if s₂ : A.sub lo ty then
        let hi' := A.glb hi ty
        if hi = hi' then .ok e
        else
          let b := Bounds.B lo hi' (A.glb_max hi ty lo s₁ s₂)
          .ok ⟨PTree.set x b e.te_typ, e.te_sub⟩
      else
        .error [.MSG "bad use of variable ", .POS x]

/-- `Subtyping.SubSolver.type_uses`. -/
def type_uses : Typenv T → List Pos → List T → Res (Typenv T)
  | e, [], [] => .ok e
  | e, r₁ :: rs, ty₁ :: tys => do
      let e₁ ← type_use e r₁ ty₁
      type_uses e₁ rs tys
  | _, _, _ => .error (msg "arity mismatch")

/-- `Subtyping.SubSolver.type_move`: add `T(r₁) <: T(r₂)`. The boolean
    result records whether either bound became more precise. -/
def type_move (e : Typenv T) (r₁ r₂ : Pos) : Res (Bool × Typenv T) :=
  if r₁ = r₂ then .ok (false, e) else
  match PTree.get r₁ e.te_typ, PTree.get r₂ e.te_typ with
  | none, none =>
      .ok (false, ⟨e.te_typ, (r₁, r₂) :: e.te_sub⟩)
  | some (.B lo₁ hi₁ _), none =>
      let b₂ := Bounds.B lo₁ (A.high_bound lo₁) (A.high_bound_sub lo₁)
      .ok (true, ⟨PTree.set r₂ b₂ e.te_typ,
        if A.sub hi₁ lo₁ then e.te_sub else (r₁, r₂) :: e.te_sub⟩)
  | none, some (.B lo₂ hi₂ _) =>
      let b₁ := Bounds.B (A.low_bound hi₂) hi₂ (A.low_bound_sub hi₂)
      .ok (true, ⟨PTree.set r₁ b₁ e.te_typ,
        if A.sub hi₂ lo₂ then e.te_sub else (r₁, r₂) :: e.te_sub⟩)
  | some (.B lo₁ hi₁ s₁), some (.B lo₂ hi₂ s₂) =>
      if A.sub hi₁ lo₂ then .ok (false, e)
      else if s : A.sub lo₁ hi₂ then
        let lo₂' := A.lub lo₁ lo₂
        let hi₁' := A.glb hi₁ hi₂
        let b₁ := Bounds.B lo₁ hi₁' (A.glb_max hi₁ hi₂ lo₁ s₁ s)
        let b₂ := Bounds.B lo₂' hi₂ (A.lub_min lo₁ lo₂ hi₂ s s₂)
        if lo₂ = lo₂' then
          if hi₁ = hi₁' then
            .ok (false, ⟨e.te_typ, (r₁, r₂) :: e.te_sub⟩)
          else
            .ok (true, ⟨PTree.set r₁ b₁ e.te_typ,
              (r₁, r₂) :: e.te_sub⟩)
        else
          if hi₁ = hi₁' then
            .ok (true, ⟨PTree.set r₂ b₂ e.te_typ,
              (r₁, r₂) :: e.te_sub⟩)
          else
            .ok (true, ⟨PTree.set r₂ b₂ (PTree.set r₁ b₁ e.te_typ),
              (r₁, r₂) :: e.te_sub⟩)
      else
        .error [.MSG "ill-typed move from ", .POS r₁, .MSG " to ", .POS r₂]

/-- `Subtyping.SubSolver.solve_rec`: process one pass over a constraint
    queue. -/
def solve_rec : Typenv T → Bool → List Constraint → Res (Typenv T × Bool)
  | e, changed, [] => .ok (e, changed)
  | e, changed, (r₁, r₂) :: q => do
      let (changed₁, e₁) ← type_move e r₁ r₂
      solve_rec e₁ (changed || changed₁) q

/-! ## Measuring solver states -/

/-- `Subtyping.SubSolver.weight_bounds`. -/
def weight_bounds : Option (Bounds T) → Nat
  | none => A.max_weight + 1
  | some (.B lo hi _) => A.weight hi - A.weight lo

/-- `Subtyping.SubSolver.weight_bounds_1`. -/
theorem weight_bounds_1 (lo hi : T) (s : A.sub lo hi) :
    weight_bounds (some (Bounds.B lo hi s)) <
      weight_bounds (none : Option (Bounds T)) := by
  simp only [weight_bounds]
  have hrange := A.weight_range hi
  omega

/-- `Subtyping.SubSolver.weight_bounds_2`. -/
theorem weight_bounds_2 (lo₁ hi₁ lo₂ hi₂ : T)
    (s₁ : A.sub lo₁ hi₁) (s₂ : A.sub lo₂ hi₂)
    (hlo : A.sub lo₂ lo₁) (hhi : A.sub hi₁ hi₂)
    (hne : lo₁ ≠ lo₂ ∨ hi₁ ≠ hi₂) :
    weight_bounds (some (Bounds.B lo₁ hi₁ s₁)) <
      weight_bounds (some (Bounds.B lo₂ hi₂ s₂)) := by
  simp only [weight_bounds]
  have hs₁ := A.weight_sub lo₁ hi₁ s₁
  have hs₂ := A.weight_sub lo₂ hi₂ s₂
  have hl := A.weight_sub lo₂ lo₁ hlo
  have hh := A.weight_sub hi₁ hi₂ hhi
  rcases hne with hne | hne
  · have hlt := A.weight_sub_strict lo₂ lo₁ hlo hne.symm
    omega
  · have hlt := A.weight_sub_strict hi₁ hi₂ hhi hne
    omega

/-- Updating one map entry with a no-heavier bound tightens the map
    pointwise. -/
private theorem weight_get_set_le {m : PTree.t (Bounds T)} {x : Pos}
    {b : Bounds T}
    (h : weight_bounds (some b) ≤ weight_bounds (PTree.get x m)) :
    ∀ r, weight_bounds (PTree.get r (PTree.set x b m)) ≤
      weight_bounds (PTree.get r m) := by
  intro r
  by_cases hr : r = x
  · subst r
    rw [PTree.gss]
    exact h
  · rw [PTree.gso r x b m hr]
    exact Nat.le_refl _

/-- `Subtyping.SubSolver.weight_type_move`: a successful move only tightens
    bounds, and a `true` result strictly decreases the combined weight of
    the two variables. -/
theorem weight_type_move {e : Typenv T} {r₁ r₂ : Pos} {changed : Bool}
    {e' : Typenv T} (h : type_move e r₁ r₂ = .ok (changed, e')) :
    (e'.te_sub = e.te_sub ∨ e'.te_sub = (r₁, r₂) :: e.te_sub) ∧
    (∀ r, weight_bounds (PTree.get r e'.te_typ) ≤
      weight_bounds (PTree.get r e.te_typ)) ∧
    (changed = true →
      weight_bounds (PTree.get r₁ e'.te_typ) +
          weight_bounds (PTree.get r₂ e'.te_typ) <
        weight_bounds (PTree.get r₁ e.te_typ) +
          weight_bounds (PTree.get r₂ e.te_typ)) := by
  unfold type_move at h
  by_cases hr : r₁ = r₂
  · rw [if_pos hr] at h
    injection h with h
    injection h with hc he
    subst hc
    subst he
    exact ⟨Or.inl rfl, fun r => Nat.le_refl _, by simp⟩
  · rw [if_neg hr] at h
    cases h₁ : PTree.get r₁ e.te_typ with
    | none =>
      cases h₂ : PTree.get r₂ e.te_typ with
      | none =>
        simp only [h₁, h₂] at h
        injection h with h
        injection h with hc he
        subst hc
        subst he
        exact ⟨Or.inr rfl, fun r => Nat.le_refl _, by simp⟩
      | some b₂ =>
        cases b₂ with
        | B lo₂ hi₂ s₂ =>
          simp only [h₁, h₂] at h
          let b₁ := Bounds.B (A.low_bound hi₂) hi₂ (A.low_bound_sub hi₂)
          have hb₁ : weight_bounds (some b₁) <
              weight_bounds (none : Option (Bounds T)) :=
            weight_bounds_1 _ _ _
          injection h with h
          injection h with hc he
          subst hc
          subst he
          refine ⟨?_, ?_, ?_⟩
          · split <;> simp
          · apply weight_get_set_le
            simpa [h₁] using Nat.le_of_lt hb₁
          · intro _
            rw [PTree.gss, PTree.gso r₂ r₁ b₁ e.te_typ]
            · simpa [b₁, h₁, h₂] using
                Nat.add_lt_add_right hb₁
                  (weight_bounds (some (Bounds.B lo₂ hi₂ s₂)))
            · exact fun heq => hr heq.symm
    | some b₁ =>
      cases b₁ with
      | B lo₁ hi₁ s₁ =>
        cases h₂ : PTree.get r₂ e.te_typ with
        | none =>
          simp only [h₁, h₂] at h
          let b₂ := Bounds.B lo₁ (A.high_bound lo₁) (A.high_bound_sub lo₁)
          have hb₂ : weight_bounds (some b₂) <
              weight_bounds (none : Option (Bounds T)) :=
            weight_bounds_1 _ _ _
          injection h with h
          injection h with hc he
          subst hc
          subst he
          refine ⟨?_, ?_, ?_⟩
          · split <;> simp
          · apply weight_get_set_le
            simpa [h₂] using Nat.le_of_lt hb₂
          · intro _
            rw [PTree.gso r₁ r₂ b₂ e.te_typ hr, PTree.gss]
            simpa [b₂, h₁, h₂] using
              Nat.add_lt_add_left hb₂
                (weight_bounds (some (Bounds.B lo₁ hi₁ s₁)))
        | some b₂ =>
          cases b₂ with
          | B lo₂ hi₂ s₂ =>
            simp only [h₁, h₂] at h
            by_cases htrivial : A.sub hi₁ lo₂
            · rw [if_pos htrivial] at h
              injection h with h
              injection h with hc he
              subst hc
              subst he
              exact ⟨Or.inl rfl, fun r => Nat.le_refl _, by simp⟩
            · rw [if_neg htrivial] at h
              by_cases hcompatible : A.sub lo₁ hi₂
              · rw [dif_pos hcompatible] at h
                let lo₂' := A.lub lo₁ lo₂
                let hi₁' := A.glb hi₁ hi₂
                let b₁' := Bounds.B lo₁ hi₁'
                  (A.glb_max hi₁ hi₂ lo₁ s₁ hcompatible)
                let b₂' := Bounds.B lo₂' hi₂
                  (A.lub_min lo₁ lo₂ hi₂ hcompatible s₂)
                have hhi₁ : A.sub hi₁' hi₁ :=
                  A.glb_left hi₁ hi₂ lo₁ s₁ hcompatible
                have hlo₂ : A.sub lo₂ lo₂' :=
                  A.lub_right lo₁ lo₂ hi₂ hcompatible s₂
                by_cases hloeq : lo₂ = lo₂'
                · rw [if_pos hloeq] at h
                  by_cases hhieq : hi₁ = hi₁'
                  · rw [if_pos hhieq] at h
                    injection h with h
                    injection h with hc he
                    subst hc
                    subst he
                    exact ⟨Or.inr rfl, fun r => Nat.le_refl _, by simp⟩
                  · rw [if_neg hhieq] at h
                    have hb₁ : weight_bounds (some b₁') <
                        weight_bounds (some (Bounds.B lo₁ hi₁ s₁)) := by
                      apply weight_bounds_2
                      · exact A.sub_refl lo₁
                      · exact hhi₁
                      · exact Or.inr (fun heq => hhieq heq.symm)
                    injection h with h
                    injection h with hc he
                    subst hc
                    subst he
                    refine ⟨Or.inr rfl, ?_, ?_⟩
                    · apply weight_get_set_le
                      simpa [h₁] using Nat.le_of_lt hb₁
                    · intro _
                      rw [PTree.gss, PTree.gso r₂ r₁ b₁' e.te_typ]
                      · simpa [b₁', h₁, h₂] using
                          Nat.add_lt_add_right hb₁
                            (weight_bounds (some (Bounds.B lo₂ hi₂ s₂)))
                      · exact fun heq => hr heq.symm
                · rw [if_neg hloeq] at h
                  have hb₂ : weight_bounds (some b₂') <
                      weight_bounds (some (Bounds.B lo₂ hi₂ s₂)) := by
                    apply weight_bounds_2
                    · exact hlo₂
                    · exact A.sub_refl hi₂
                    · exact Or.inl (fun heq => hloeq heq.symm)
                  by_cases hhieq : hi₁ = hi₁'
                  · rw [if_pos hhieq] at h
                    injection h with h
                    injection h with hc he
                    subst hc
                    subst he
                    refine ⟨Or.inr rfl, ?_, ?_⟩
                    · apply weight_get_set_le
                      simpa [h₂] using Nat.le_of_lt hb₂
                    · intro _
                      rw [PTree.gso r₁ r₂ b₂' e.te_typ hr, PTree.gss,
                        h₁]
                      simpa [b₂', h₂] using
                        Nat.add_lt_add_left hb₂
                          (weight_bounds (some (Bounds.B lo₁ hi₁ s₁)))
                  · rw [if_neg hhieq] at h
                    have hb₁ : weight_bounds (some b₁') <
                        weight_bounds (some (Bounds.B lo₁ hi₁ s₁)) := by
                      apply weight_bounds_2
                      · exact A.sub_refl lo₁
                      · exact hhi₁
                      · exact Or.inr (fun heq => hhieq heq.symm)
                    injection h with h
                    injection h with hc he
                    subst hc
                    subst he
                    refine ⟨Or.inr rfl, ?_, ?_⟩
                    · intro r
                      exact Nat.le_trans (weight_get_set_le
                        (m := PTree.set r₁ b₁' e.te_typ) (x := r₂) (b := b₂')
                        (by rw [PTree.gso r₂ r₁ b₁' e.te_typ
                            (fun heq => hr heq.symm), h₂]
                            exact Nat.le_of_lt hb₂) r)
                        (weight_get_set_le
                          (by simpa [h₁] using Nat.le_of_lt hb₁) r)
                    · intro _
                      rw [PTree.gso r₁ r₂ b₂' (PTree.set r₁ b₁' e.te_typ) hr,
                        PTree.gss, PTree.gss]
                      simpa [b₂'] using Nat.add_lt_add hb₁ hb₂
              · rw [dif_neg hcompatible] at h
                exact absurd h (by simp)

/-- `Subtyping.SubSolver.weight_constraints`. -/
def weight_constraints (b : PTree.t (Bounds T)) : List Constraint → Nat
  | [] => 0
  | xy :: q => weight_constraints b q + weight_bounds (PTree.get xy.1 b) +
      weight_bounds (PTree.get xy.2 b)

/-- `Subtyping.SubSolver.weight_constraints_tighter`. -/
theorem weight_constraints_tighter {b₁ b₂ : PTree.t (Bounds T)}
    (h : ∀ r, weight_bounds (PTree.get r b₁) ≤
      weight_bounds (PTree.get r b₂)) :
    ∀ q, weight_constraints b₁ q ≤ weight_constraints b₂ q := by
  intro q
  induction q with
  | nil => exact Nat.le_refl _
  | cons xy q ih =>
      obtain ⟨x, y⟩ := xy
      simp only [weight_constraints] at ih ⊢
      have hx := h x
      have hy := h y
      omega

/-- `Subtyping.SubSolver.weight_solve_rec`. -/
theorem weight_solve_rec :
    ∀ (q : List Constraint) (e : Typenv T) (changed : Bool)
      (e' : Typenv T) (changed' : Bool),
      solve_rec e changed q = .ok (e', changed') →
      (∀ r, weight_bounds (PTree.get r e'.te_typ) ≤
        weight_bounds (PTree.get r e.te_typ)) ∧
      weight_constraints e'.te_typ e'.te_sub +
          (if changed' && !changed then 1 else 0) ≤
        weight_constraints e.te_typ e.te_sub + weight_constraints e.te_typ q := by
  intro q
  induction q with
  | nil =>
      intro e changed e' changed' h
      simp only [solve_rec] at h
      injection h with h
      injection h with he hc
      subst he
      subst hc
      refine ⟨fun r => Nat.le_refl _, ?_⟩
      cases changed <;> simp [weight_constraints]
  | cons xy q ih =>
      obtain ⟨r₁, r₂⟩ := xy
      intro e changed e' changed' h
      simp only [solve_rec] at h
      obtain ⟨⟨changed₁, e₁⟩, hmove, hrec⟩ := Res.bind_inversion h
      obtain ⟨hsub, htight, hstrict⟩ := weight_type_move hmove
      obtain ⟨htail, hweight⟩ := ih e₁ (changed || changed₁) e' changed' hrec
      refine ⟨fun r => Nat.le_trans (htail r) (htight r), ?_⟩
      have hp : weight_constraints e₁.te_typ e.te_sub ≤
          weight_constraints e.te_typ e.te_sub :=
        weight_constraints_tighter htight e.te_sub
      have hq : weight_constraints e₁.te_typ e₁.te_sub ≤
          weight_constraints e₁.te_typ e.te_sub +
            weight_bounds (PTree.get r₁ e₁.te_typ) +
            weight_bounds (PTree.get r₂ e₁.te_typ) := by
        rcases hsub with hsub | hsub
        · rw [hsub]
          omega
        · rw [hsub]
          simp only [weight_constraints]
          exact Nat.le_refl _
      have hr : weight_constraints e₁.te_typ q ≤
          weight_constraints e.te_typ q :=
        weight_constraints_tighter htight q
      have hr₁ := htight r₁
      have hr₂ := htight r₂
      cases changed <;> cases changed₁ <;> cases changed' <;>
        simp only [Bool.or_false, Bool.or_true,
          Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
          if_true, weight_constraints] at hweight ⊢
      all_goals first
        | have hs := hstrict rfl; omega
        | omega

/-- `Subtyping.SubSolver.weight_typenv`. -/
def weight_typenv (e : Typenv T) : Nat :=
  weight_constraints e.te_typ e.te_sub

/-! ## Iterative solving of the remaining constraints -/

/-- `Subtyping.SubSolver.solve_constraints`: iterate `solve_rec` to a
    fixpoint. -/
def solve_constraints (e : Typenv T) : Res (Typenv T) :=
  match _hsr : solve_rec ⟨e.te_typ, []⟩ false e.te_sub with
  | .ok (_, false) => .ok e
  | .ok (e', true) => solve_constraints e'
  | .error m => .error m
termination_by weight_typenv e
decreasing_by
  have hweight :=
    (weight_solve_rec e.te_sub ⟨e.te_typ, []⟩ false e' true _hsr).2
  simp only [Bool.not_false, Bool.and_true, if_true, weight_constraints,
    Nat.zero_add] at hweight
  simp only [weight_typenv]
  omega

/-- `Subtyping.SubSolver.typassign`. -/
abbrev Typassign (T : Type u) := Pos → T

/-- `Subtyping.SubSolver.makeassign`. -/
def makeassign (e : Typenv T) : Typassign T := fun x =>
  match PTree.get x e.te_typ with
  | some (.B lo _ _) => lo
  | none => A.default

/-- `Subtyping.SubSolver.solve`. -/
def solve (e : Typenv T) : Res (Typassign T) := do
  let e' ← solve_constraints e
  .ok (makeassign e')

/-! ## Solutions and soundness of primitive constraints -/

/-- `Subtyping.SubSolver.satisf`: an assignment lies between every stored
    pair of bounds and satisfies every stored variable constraint. -/
def satisf (te : Typassign T) (e : Typenv T) : Prop :=
  (∀ x lo hi s, PTree.get x e.te_typ = some (Bounds.B lo hi s) →
    A.sub lo (te x) ∧ A.sub (te x) hi) ∧
  (∀ x y, (x, y) ∈ e.te_sub → A.sub (te x) (te y))

/-- `Subtyping.SubSolver.satisf_initial`. -/
theorem satisf_initial (te : Typassign T) : satisf te (initial (T := T)) := by
  refine ⟨?_, ?_⟩
  · intro x lo hi s h
    simp [initial] at h
  · intro x y h
    simp [initial] at h

/-- `Subtyping.SubSolver.type_def_incr`. -/
theorem type_def_incr {te : Typassign T} {x : Pos} {ty : T}
    {e e' : Typenv T} (h : type_def e x ty = .ok e')
    (hs : satisf te e') : satisf te e := by
  unfold type_def at h
  cases hx : PTree.get x e.te_typ with
  | none =>
      simp only [hx] at h
      injection h with he
      subst he
      obtain ⟨P, Q⟩ := hs
      refine ⟨?_, Q⟩
      intro y lo hi s hy
      apply P y lo hi s
      have hyx : y ≠ x := by
        intro heq
        subst y
        rw [hy] at hx
        simp at hx
      rw [PTree.gso y x _ e.te_typ hyx]
      exact hy
  | some b =>
      cases b with
      | B lo hi s₁ =>
        simp only [hx] at h
        by_cases hsub : A.sub ty hi
        · rw [dif_pos hsub] at h
          let lo' := A.lub lo ty
          by_cases heq : lo = lo'
          · rw [if_pos heq] at h
            injection h with he
            subst he
            exact hs
          · rw [if_neg heq] at h
            injection h with he
            subst he
            obtain ⟨P, Q⟩ := hs
            refine ⟨?_, Q⟩
            intro y lo₀ hi₀ s₀ hy
            by_cases hyx : y = x
            · subst y
              rw [hx] at hy
              injection hy with hb
              cases hb
              obtain ⟨hlo, hhi⟩ := P x lo' hi
                (A.lub_min lo ty hi s₁ hsub) (PTree.gss ..)
              exact ⟨A.sub_trans lo lo' (te x)
                (A.lub_left lo ty hi s₁ hsub) hlo, hhi⟩
            · apply P y lo₀ hi₀ s₀
              rw [PTree.gso y x _ e.te_typ hyx]
              exact hy
        · rw [dif_neg hsub] at h
          exact absurd h (by simp)

/-- `Subtyping.SubSolver.type_def_sound`. -/
theorem type_def_sound {te : Typassign T} {x : Pos} {ty : T}
    {e e' : Typenv T} (h : type_def e x ty = .ok e')
    (hs : satisf te e') : A.sub ty (te x) := by
  obtain ⟨P, _⟩ := hs
  unfold type_def at h
  cases hx : PTree.get x e.te_typ with
  | none =>
      simp only [hx] at h
      injection h with he
      subst he
      exact (P x ty (A.high_bound ty) (A.high_bound_sub ty) (PTree.gss ..)).1
  | some b =>
      cases b with
      | B lo hi s₁ =>
        simp only [hx] at h
        by_cases hsub : A.sub ty hi
        · rw [dif_pos hsub] at h
          let lo' := A.lub lo ty
          have htylo' : A.sub ty lo' := A.lub_right lo ty hi s₁ hsub
          by_cases heq : lo = lo'
          · rw [if_pos heq] at h
            injection h with he
            subst he
            exact A.sub_trans ty lo (te x) (heq ▸ htylo')
              (P x lo hi s₁ hx).1
          · rw [if_neg heq] at h
            injection h with he
            subst he
            exact A.sub_trans ty lo' (te x) htylo'
              (P x lo' hi (A.lub_min lo ty hi s₁ hsub) (PTree.gss ..)).1
        · rw [dif_neg hsub] at h
          exact absurd h (by simp)

/-- `Subtyping.SubSolver.type_defs_incr`. -/
theorem type_defs_incr {te : Typassign T} :
    ∀ (xl : List Pos) (tyl : List T) {e e' : Typenv T},
      type_defs e xl tyl = .ok e' → satisf te e' → satisf te e := by
  intro xl
  induction xl with
  | nil =>
      intro tyl e e' h hs
      cases tyl with
      | nil =>
        simp only [type_defs] at h
        injection h with he
        subst he
        exact hs
      | cons ty tys => simp [type_defs] at h
  | cons x xs ih =>
      intro tyl e e' h hs
      cases tyl with
      | nil => simp [type_defs] at h
      | cons ty tys =>
        simp only [type_defs] at h
        obtain ⟨e₁, hdef, hrest⟩ := Res.bind_inversion h
        exact type_def_incr hdef (ih tys hrest hs)

/-- `Subtyping.SubSolver.type_defs_sound`. -/
theorem type_defs_sound {te : Typassign T} :
    ∀ (xl : List Pos) (tyl : List T) {e e' : Typenv T},
      type_defs e xl tyl = .ok e' → satisf te e' →
      ListForall2 A.sub tyl (xl.map te) := by
  intro xl
  induction xl with
  | nil =>
      intro tyl e e' h _
      cases tyl with
      | nil => exact .nil
      | cons ty tys => simp [type_defs] at h
  | cons x xs ih =>
      intro tyl e e' h hs
      cases tyl with
      | nil => simp [type_defs] at h
      | cons ty tys =>
        simp only [type_defs] at h
        obtain ⟨e₁, hdef, hrest⟩ := Res.bind_inversion h
        exact .cons (type_def_sound hdef (type_defs_incr xs tys hrest hs))
          (ih tys hrest hs)

/-- `Subtyping.SubSolver.type_use_incr`. -/
theorem type_use_incr {te : Typassign T} {x : Pos} {ty : T}
    {e e' : Typenv T} (h : type_use e x ty = .ok e')
    (hs : satisf te e') : satisf te e := by
  unfold type_use at h
  cases hx : PTree.get x e.te_typ with
  | none =>
      simp only [hx] at h
      injection h with he
      subst he
      obtain ⟨P, Q⟩ := hs
      refine ⟨?_, Q⟩
      intro y lo hi s hy
      apply P y lo hi s
      have hyx : y ≠ x := by
        intro heq
        subst y
        rw [hy] at hx
        simp at hx
      rw [PTree.gso y x _ e.te_typ hyx]
      exact hy
  | some b =>
      cases b with
      | B lo hi s₁ =>
        simp only [hx] at h
        by_cases hsub : A.sub lo ty
        · rw [dif_pos hsub] at h
          let hi' := A.glb hi ty
          by_cases heq : hi = hi'
          · rw [if_pos heq] at h
            injection h with he
            subst he
            exact hs
          · rw [if_neg heq] at h
            injection h with he
            subst he
            obtain ⟨P, Q⟩ := hs
            refine ⟨?_, Q⟩
            intro y lo₀ hi₀ s₀ hy
            by_cases hyx : y = x
            · subst y
              rw [hx] at hy
              injection hy with hb
              cases hb
              obtain ⟨hlo, hhi⟩ := P x lo hi'
                (A.glb_max hi ty lo s₁ hsub) (PTree.gss ..)
              exact ⟨hlo, A.sub_trans (te x) hi' hi hhi
                (A.glb_left hi ty lo s₁ hsub)⟩
            · apply P y lo₀ hi₀ s₀
              rw [PTree.gso y x _ e.te_typ hyx]
              exact hy
        · rw [dif_neg hsub] at h
          exact absurd h (by simp)

/-- `Subtyping.SubSolver.type_use_sound`. -/
theorem type_use_sound {te : Typassign T} {x : Pos} {ty : T}
    {e e' : Typenv T} (h : type_use e x ty = .ok e')
    (hs : satisf te e') : A.sub (te x) ty := by
  obtain ⟨P, _⟩ := hs
  unfold type_use at h
  cases hx : PTree.get x e.te_typ with
  | none =>
      simp only [hx] at h
      injection h with he
      subst he
      exact (P x (A.low_bound ty) ty (A.low_bound_sub ty) (PTree.gss ..)).2
  | some b =>
      cases b with
      | B lo hi s₁ =>
        simp only [hx] at h
        by_cases hsub : A.sub lo ty
        · rw [dif_pos hsub] at h
          let hi' := A.glb hi ty
          have hhi'ty : A.sub hi' ty := A.glb_right hi ty lo s₁ hsub
          by_cases heq : hi = hi'
          · rw [if_pos heq] at h
            injection h with he
            subst he
            exact A.sub_trans (te x) hi ty (P x lo hi s₁ hx).2
              (heq ▸ hhi'ty)
          · rw [if_neg heq] at h
            injection h with he
            subst he
            exact A.sub_trans (te x) hi' ty
              (P x lo hi' (A.glb_max hi ty lo s₁ hsub) (PTree.gss ..)).2 hhi'ty
        · rw [dif_neg hsub] at h
          exact absurd h (by simp)

/-- `Subtyping.SubSolver.type_uses_incr`. -/
theorem type_uses_incr {te : Typassign T} :
    ∀ (xl : List Pos) (tyl : List T) {e e' : Typenv T},
      type_uses e xl tyl = .ok e' → satisf te e' → satisf te e := by
  intro xl
  induction xl with
  | nil =>
      intro tyl e e' h hs
      cases tyl with
      | nil =>
        simp only [type_uses] at h
        injection h with he
        subst he
        exact hs
      | cons ty tys => simp [type_uses] at h
  | cons x xs ih =>
      intro tyl e e' h hs
      cases tyl with
      | nil => simp [type_uses] at h
      | cons ty tys =>
        simp only [type_uses] at h
        obtain ⟨e₁, huse, hrest⟩ := Res.bind_inversion h
        exact type_use_incr huse (ih tys hrest hs)

/-- `Subtyping.SubSolver.type_uses_sound`. -/
theorem type_uses_sound {te : Typassign T} :
    ∀ (xl : List Pos) (tyl : List T) {e e' : Typenv T},
      type_uses e xl tyl = .ok e' → satisf te e' →
      ListForall2 A.sub (xl.map te) tyl := by
  intro xl
  induction xl with
  | nil =>
      intro tyl e e' h _
      cases tyl with
      | nil => exact .nil
      | cons ty tys => simp [type_uses] at h
  | cons x xs ih =>
      intro tyl e e' h hs
      cases tyl with
      | nil => simp [type_uses] at h
      | cons ty tys =>
        simp only [type_uses] at h
        obtain ⟨e₁, huse, hrest⟩ := Res.bind_inversion h
        exact .cons (type_use_sound huse (type_uses_incr xs tys hrest hs))
          (ih tys hrest hs)

/-- `Subtyping.SubSolver.type_move_incr`. -/
theorem type_move_incr {te : Typassign T} {e : Typenv T} {r₁ r₂ : Pos}
    {e' : Typenv T} {changed : Bool}
    (h : type_move e r₁ r₂ = .ok (changed, e'))
    (hs : satisf te e') : satisf te e := by
  unfold type_move at h
  by_cases hr : r₁ = r₂
  · rw [if_pos hr] at h
    injection h with h
    injection h with hc he
    subst hc
    subst he
    exact hs
  · rw [if_neg hr] at h
    cases h₁ : PTree.get r₁ e.te_typ with
    | none =>
      cases h₂ : PTree.get r₂ e.te_typ with
      | none =>
        simp only [h₁, h₂] at h
        injection h with h
        injection h with hc he
        subst hc
        subst he
        obtain ⟨P, Q⟩ := hs
        exact ⟨P, fun x y hin => Q x y (List.mem_cons_of_mem _ hin)⟩
      | some b₂ =>
        cases b₂ with
        | B lo₂ hi₂ s₂ =>
          simp only [h₁, h₂] at h
          injection h with h
          injection h with hc he
          subst hc
          subst he
          obtain ⟨P, Q⟩ := hs
          refine ⟨?_, ?_⟩
          · intro x lo hi s hx
            apply P x lo hi s
            have hxr : x ≠ r₁ := by
              intro heq
              subst x
              rw [hx] at h₁
              simp at h₁
            rw [PTree.gso x r₁ _ e.te_typ hxr]
            exact hx
          · intro x y hin
            apply Q x y
            by_cases hb : A.sub hi₂ lo₂
            · simp [hb, hin]
            · simpa [hb] using List.mem_cons_of_mem (r₁, r₂) hin
    | some b₁ =>
      cases b₁ with
      | B lo₁ hi₁ s₁ =>
        cases h₂ : PTree.get r₂ e.te_typ with
        | none =>
          simp only [h₁, h₂] at h
          injection h with h
          injection h with hc he
          subst hc
          subst he
          obtain ⟨P, Q⟩ := hs
          refine ⟨?_, ?_⟩
          · intro x lo hi s hx
            apply P x lo hi s
            have hxr : x ≠ r₂ := by
              intro heq
              subst x
              rw [hx] at h₂
              simp at h₂
            rw [PTree.gso x r₂ _ e.te_typ hxr]
            exact hx
          · intro x y hin
            apply Q x y
            by_cases hb : A.sub hi₁ lo₁
            · simp [hb, hin]
            · simpa [hb] using List.mem_cons_of_mem (r₁, r₂) hin
        | some b₂ =>
          cases b₂ with
          | B lo₂ hi₂ s₂ =>
            simp only [h₁, h₂] at h
            by_cases htrivial : A.sub hi₁ lo₂
            · rw [if_pos htrivial] at h
              injection h with h
              injection h with hc he
              subst hc
              subst he
              exact hs
            · rw [if_neg htrivial] at h
              by_cases hcompatible : A.sub lo₁ hi₂
              · rw [dif_pos hcompatible] at h
                let lo₂' := A.lub lo₁ lo₂
                let hi₁' := A.glb hi₁ hi₂
                let b₁' := Bounds.B lo₁ hi₁'
                  (A.glb_max hi₁ hi₂ lo₁ s₁ hcompatible)
                let b₂' := Bounds.B lo₂' hi₂
                  (A.lub_min lo₁ lo₂ hi₂ hcompatible s₂)
                by_cases hlo : lo₂ = lo₂'
                · rw [if_pos hlo] at h
                  by_cases hhi : hi₁ = hi₁'
                  · rw [if_pos hhi] at h
                    injection h with h
                    injection h with hc he
                    subst hc
                    subst he
                    obtain ⟨P, Q⟩ := hs
                    exact ⟨P, fun x y hin => Q x y (List.mem_cons_of_mem _ hin)⟩
                  · rw [if_neg hhi] at h
                    injection h with h
                    injection h with hc he
                    subst hc
                    subst he
                    obtain ⟨P, Q⟩ := hs
                    refine ⟨?_, fun x y hin => Q x y (List.mem_cons_of_mem _ hin)⟩
                    intro x lo hi s hx
                    by_cases hxr : x = r₁
                    · subst x
                      rw [h₁] at hx
                      injection hx with hb
                      cases hb
                      obtain ⟨hl, hh⟩ := P r₁ lo₁ hi₁'
                        (A.glb_max hi₁ hi₂ lo₁ s₁ hcompatible) (PTree.gss ..)
                      exact ⟨hl, A.sub_trans (te r₁) hi₁' hi₁ hh
                        (A.glb_left hi₁ hi₂ lo₁ s₁ hcompatible)⟩
                    · apply P x lo hi s
                      rw [PTree.gso x r₁ b₁' e.te_typ hxr]
                      exact hx
                · rw [if_neg hlo] at h
                  by_cases hhi : hi₁ = hi₁'
                  · rw [if_pos hhi] at h
                    injection h with h
                    injection h with hc he
                    subst hc
                    subst he
                    obtain ⟨P, Q⟩ := hs
                    refine ⟨?_, fun x y hin => Q x y (List.mem_cons_of_mem _ hin)⟩
                    intro x lo hi s hx
                    by_cases hxr : x = r₂
                    · subst x
                      rw [h₂] at hx
                      injection hx with hb
                      cases hb
                      obtain ⟨hl, hh⟩ := P r₂ lo₂' hi₂
                        (A.lub_min lo₁ lo₂ hi₂ hcompatible s₂) (PTree.gss ..)
                      exact ⟨A.sub_trans lo₂ lo₂' (te r₂)
                        (A.lub_right lo₁ lo₂ hi₂ hcompatible s₂) hl, hh⟩
                    · apply P x lo hi s
                      rw [PTree.gso x r₂ b₂' e.te_typ hxr]
                      exact hx
                  · rw [if_neg hhi] at h
                    injection h with h
                    injection h with hc he
                    subst hc
                    subst he
                    obtain ⟨P, Q⟩ := hs
                    refine ⟨?_, fun x y hin => Q x y (List.mem_cons_of_mem _ hin)⟩
                    intro x lo hi s hx
                    by_cases hxr₂ : x = r₂
                    · subst x
                      rw [h₂] at hx
                      injection hx with hb
                      cases hb
                      obtain ⟨hl, hh⟩ := P r₂ lo₂' hi₂
                        (A.lub_min lo₁ lo₂ hi₂ hcompatible s₂) (PTree.gss ..)
                      exact ⟨A.sub_trans lo₂ lo₂' (te r₂)
                        (A.lub_right lo₁ lo₂ hi₂ hcompatible s₂) hl, hh⟩
                    · by_cases hxr₁ : x = r₁
                      · subst x
                        rw [h₁] at hx
                        injection hx with hb
                        cases hb
                        have hget : PTree.get r₁
                            (PTree.set r₂ b₂' (PTree.set r₁ b₁' e.te_typ)) =
                            some b₁' := by
                          rw [PTree.gso r₁ r₂ b₂' _ hr, PTree.gss]
                        obtain ⟨hl, hh⟩ := P r₁ lo₁ hi₁'
                          (A.glb_max hi₁ hi₂ lo₁ s₁ hcompatible) hget
                        exact ⟨hl, A.sub_trans (te r₁) hi₁' hi₁ hh
                          (A.glb_left hi₁ hi₂ lo₁ s₁ hcompatible)⟩
                      · apply P x lo hi s
                        rw [PTree.gso x r₂ b₂' _ hxr₂,
                          PTree.gso x r₁ b₁' e.te_typ hxr₁]
                        exact hx
              · rw [dif_neg hcompatible] at h
                exact absurd h (by simp)

/-- `Subtyping.SubSolver.type_move_sound`. -/
theorem type_move_sound {te : Typassign T} {e : Typenv T} {r₁ r₂ : Pos}
    {e' : Typenv T} {changed : Bool}
    (h : type_move e r₁ r₂ = .ok (changed, e'))
    (hs : satisf te e') : A.sub (te r₁) (te r₂) := by
  unfold type_move at h
  by_cases hr : r₁ = r₂
  · subst r₂
    exact A.sub_refl _
  · rw [if_neg hr] at h
    cases h₁ : PTree.get r₁ e.te_typ with
    | none =>
      cases h₂ : PTree.get r₂ e.te_typ with
      | none =>
        simp only [h₁, h₂] at h
        injection h with h
        injection h with hc he
        subst hc
        subst he
        exact hs.2 r₁ r₂ (List.mem_cons_self ..)
      | some b₂ =>
        cases b₂ with
        | B lo₂ hi₂ s₂ =>
          simp only [h₁, h₂] at h
          injection h with h
          injection h with hc he
          subst hc
          subst he
          by_cases hb : A.sub hi₂ lo₂
          · obtain ⟨P, _⟩ := hs
            have hleft := (P r₁ (A.low_bound hi₂) hi₂
              (A.low_bound_sub hi₂) (PTree.gss ..)).2
            have hright := (P r₂ lo₂ hi₂ s₂ (by
              rw [PTree.gso r₂ r₁ _ e.te_typ (fun heq => hr heq.symm)]
              exact h₂)).1
            exact A.sub_trans _ hi₂ _ hleft (A.sub_trans _ lo₂ _ hb hright)
          · exact hs.2 r₁ r₂ (by simp [hb])
    | some b₁ =>
      cases b₁ with
      | B lo₁ hi₁ s₁ =>
        cases h₂ : PTree.get r₂ e.te_typ with
        | none =>
          simp only [h₁, h₂] at h
          injection h with h
          injection h with hc he
          subst hc
          subst he
          by_cases hb : A.sub hi₁ lo₁
          · obtain ⟨P, _⟩ := hs
            have hleft := (P r₁ lo₁ hi₁ s₁ (by
              rw [PTree.gso r₁ r₂ _ e.te_typ hr]
              exact h₁)).2
            have hright := (P r₂ lo₁ (A.high_bound lo₁)
              (A.high_bound_sub lo₁) (PTree.gss ..)).1
            exact A.sub_trans _ hi₁ _ hleft (A.sub_trans _ lo₁ _ hb hright)
          · exact hs.2 r₁ r₂ (by simp [hb])
        | some b₂ =>
          cases b₂ with
          | B lo₂ hi₂ s₂ =>
            simp only [h₁, h₂] at h
            by_cases htrivial : A.sub hi₁ lo₂
            · rw [if_pos htrivial] at h
              injection h with h
              injection h with hc he
              subst hc
              subst he
              exact A.sub_trans _ hi₁ _ (hs.1 r₁ lo₁ hi₁ s₁ h₁).2
                (A.sub_trans _ lo₂ _ htrivial (hs.1 r₂ lo₂ hi₂ s₂ h₂).1)
            · rw [if_neg htrivial] at h
              by_cases hcompatible : A.sub lo₁ hi₂
              · rw [dif_pos hcompatible] at h
                by_cases hlo : lo₂ = A.lub lo₁ lo₂
                · rw [if_pos hlo] at h
                  by_cases hhi : hi₁ = A.glb hi₁ hi₂
                  · rw [if_pos hhi] at h
                    injection h with h
                    injection h with hc he
                    subst hc
                    subst he
                    exact hs.2 r₁ r₂ (List.mem_cons_self ..)
                  · rw [if_neg hhi] at h
                    injection h with h
                    injection h with hc he
                    subst hc
                    subst he
                    exact hs.2 r₁ r₂ (List.mem_cons_self ..)
                · rw [if_neg hlo] at h
                  by_cases hhi : hi₁ = A.glb hi₁ hi₂
                  · rw [if_pos hhi] at h
                    injection h with h
                    injection h with hc he
                    subst hc
                    subst he
                    exact hs.2 r₁ r₂ (List.mem_cons_self ..)
                  · rw [if_neg hhi] at h
                    injection h with h
                    injection h with hc he
                    subst hc
                    subst he
                    exact hs.2 r₁ r₂ (List.mem_cons_self ..)
              · rw [dif_neg hcompatible] at h
                exact absurd h (by simp)

/-- `Subtyping.SubSolver.solve_rec_incr`. -/
theorem solve_rec_incr {te : Typassign T} :
    ∀ (q : List Constraint) {e : Typenv T} {changed : Bool}
      {e' : Typenv T} {changed' : Bool},
      solve_rec e changed q = .ok (e', changed') →
      satisf te e' → satisf te e := by
  intro q
  induction q with
  | nil =>
      intro e changed e' changed' h hs
      simp only [solve_rec] at h
      injection h with h
      injection h with he _
      subst he
      exact hs
  | cons xy q ih =>
      obtain ⟨r₁, r₂⟩ := xy
      intro e changed e' changed' h hs
      simp only [solve_rec] at h
      obtain ⟨⟨changed₁, e₁⟩, hmove, hrec⟩ := Res.bind_inversion h
      exact type_move_incr hmove (ih hrec hs)

/-- `Subtyping.SubSolver.solve_rec_sound`. -/
theorem solve_rec_sound {te : Typassign T} {r₁ r₂ : Pos} :
    ∀ (q : List Constraint) {e : Typenv T} {changed : Bool}
      {e' : Typenv T} {changed' : Bool},
      solve_rec e changed q = .ok (e', changed') →
      (r₁, r₂) ∈ q → satisf te e' → A.sub (te r₁) (te r₂) := by
  intro q
  induction q with
  | nil =>
      intro e changed e' changed' _ hin _
      exact nomatch hin
  | cons xy q ih =>
      obtain ⟨r₃, r₄⟩ := xy
      intro e changed e' changed' h hin hs
      simp only [solve_rec] at h
      obtain ⟨⟨changed₁, e₁⟩, hmove, hrec⟩ := Res.bind_inversion h
      rcases List.mem_cons.mp hin with heq | hin
      · injection heq with h₁ h₂
        subst h₁
        subst h₂
        exact type_move_sound hmove (solve_rec_incr q hrec hs)
      · exact ih hrec hin hs

/-- `Subtyping.SubSolver.type_move_false`. -/
theorem type_move_false {e : Typenv T} {r₁ r₂ : Pos} {e' : Typenv T}
    (h : type_move e r₁ r₂ = .ok (false, e')) :
    e'.te_typ = e.te_typ ∧ A.sub (makeassign e r₁) (makeassign e r₂) := by
  unfold type_move at h
  by_cases hr : r₁ = r₂
  · rw [if_pos hr] at h
    injection h with h
    injection h with _ he
    subst he
    exact ⟨rfl, by rw [hr]; exact A.sub_refl _⟩
  · rw [if_neg hr] at h
    cases h₁ : PTree.get r₁ e.te_typ with
    | none =>
      cases h₂ : PTree.get r₂ e.te_typ with
      | none =>
        simp only [h₁, h₂] at h
        injection h with h
        injection h with _ he
        subst he
        exact ⟨rfl, by simp [makeassign, h₁, h₂, A.sub_refl]⟩
      | some b₂ =>
        cases b₂ with
        | B lo₂ hi₂ s₂ =>
          simp only [h₁, h₂] at h
          injection h with h
          injection h with hc _
          exact nomatch hc
    | some b₁ =>
      cases b₁ with
      | B lo₁ hi₁ s₁ =>
        cases h₂ : PTree.get r₂ e.te_typ with
        | none =>
          simp only [h₁, h₂] at h
          injection h with h
          injection h with hc _
          exact nomatch hc
        | some b₂ =>
          cases b₂ with
          | B lo₂ hi₂ s₂ =>
            simp only [h₁, h₂] at h
            by_cases htrivial : A.sub hi₁ lo₂
            · rw [if_pos htrivial] at h
              injection h with h
              injection h with _ he
              subst he
              refine ⟨rfl, ?_⟩
              simp only [makeassign, h₁, h₂]
              exact A.sub_trans lo₁ hi₁ lo₂ s₁ htrivial
            · rw [if_neg htrivial] at h
              by_cases hcompatible : A.sub lo₁ hi₂
              · rw [dif_pos hcompatible] at h
                by_cases hlo : lo₂ = A.lub lo₁ lo₂
                · rw [if_pos hlo] at h
                  by_cases hhi : hi₁ = A.glb hi₁ hi₂
                  · rw [if_pos hhi] at h
                    injection h with h
                    injection h with _ he
                    subst he
                    refine ⟨rfl, ?_⟩
                    simp only [makeassign, h₁, h₂]
                    have hlub := A.lub_left lo₁ lo₂ hi₂ hcompatible s₂
                    rw [← hlo] at hlub
                    exact hlub
                  · rw [if_neg hhi] at h
                    injection h with h
                    injection h with hc _
                    exact nomatch hc
                · rw [if_neg hlo] at h
                  by_cases hhi : hi₁ = A.glb hi₁ hi₂
                  · rw [if_pos hhi] at h
                    injection h with h
                    injection h with hc _
                    exact nomatch hc
                  · rw [if_neg hhi] at h
                    injection h with h
                    injection h with hc _
                    exact nomatch hc
              · rw [dif_neg hcompatible] at h
                exact absurd h (by simp)

/-- `Subtyping.SubSolver.solve_rec_false`. -/
theorem solve_rec_false {r₁ r₂ : Pos} :
    ∀ (q : List Constraint) {e : Typenv T} {changed : Bool} {e' : Typenv T},
      solve_rec e changed q = .ok (e', false) →
      changed = false ∧
      ((r₁, r₂) ∈ q → A.sub (makeassign e r₁) (makeassign e r₂)) := by
  intro q
  induction q with
  | nil =>
      intro e changed e' h
      simp only [solve_rec] at h
      injection h with h
      injection h with _ hc
      exact ⟨hc, fun hin => nomatch hin⟩
  | cons xy q ih =>
      obtain ⟨r₃, r₄⟩ := xy
      intro e changed e' h
      simp only [solve_rec] at h
      obtain ⟨⟨changed₁, e₁⟩, hmove, hrec⟩ := Res.bind_inversion h
      obtain ⟨hchanged, htail⟩ := ih hrec
      have hc : changed = false := by cases changed <;> simp_all
      have hc₁ : changed₁ = false := by cases changed₁ <;> simp_all
      subst hc₁
      obtain ⟨htyp, hhead⟩ := type_move_false hmove
      refine ⟨hc, fun hin => ?_⟩
      rcases List.mem_cons.mp hin with heq | hin
      · injection heq with h₁ h₂
        subst h₁
        subst h₂
        exact hhead
      · have htail := htail hin
        unfold makeassign at htail ⊢
        rw [htyp] at htail
        exact htail

/-! ## Soundness of the iterative solver -/

/-- `Subtyping.SubSolver.solve_constraints_incr`. -/
theorem solve_constraints_incr {te : Typassign T} (e : Typenv T) :
    ∀ e', solve_constraints e = .ok e' → satisf te e' → satisf te e := by
  fun_induction solve_constraints e with
  | case1 e x h =>
      intro e' hsolve hs
      injection hsolve with he
      subst he
      exact hs
  | case2 e x h ih =>
      intro e' hsolve hs
      have hs₀ := ih e' hsolve hs
      have hreset := solve_rec_incr e.te_sub h hs₀
      refine ⟨hreset.1, fun r₁ r₂ hin => ?_⟩
      exact solve_rec_sound e.te_sub h hin hs₀
  | case3 e m h =>
      intro e' hsolve _
      exact absurd hsolve (by simp)

/-- `Subtyping.SubSolver.solve_constraints_sound`. -/
theorem solve_constraints_sound (e : Typenv T) :
    ∀ e', solve_constraints e = .ok e' → satisf (makeassign e') e' := by
  fun_induction solve_constraints e with
  | case1 e x h =>
      intro e' hsolve
      injection hsolve with he
      subst he
      refine ⟨?_, ?_⟩
      · intro y lo hi s hy
        unfold makeassign
        rw [hy]
        exact ⟨A.sub_refl lo, s⟩
      · intro y z hin
        exact (solve_rec_false (r₁ := y) (r₂ := z) e.te_sub h).2 hin
  | case2 e x h ih =>
      intro e' hsolve
      exact ih e' hsolve
  | case3 e m h =>
      intro e' hsolve
      exact absurd hsolve (by simp)

/-- `Subtyping.SubSolver.solve_sound`. -/
theorem solve_sound {e : Typenv T} {te : Typassign T}
    (h : solve e = .ok te) : satisf te e := by
  unfold solve at h
  obtain ⟨e', hsolve, hassign⟩ := Res.bind_inversion h
  injection hassign with hassign
  subst hassign
  exact solve_constraints_incr e e' hsolve (solve_constraints_sound e e' hsolve)

/-! ## Completeness -/

/-- `Subtyping.SubSolver.type_def_complete`. -/
theorem type_def_complete {te : Typassign T} {e : Typenv T} {x : Pos} {ty : T}
    (hs : satisf te e) (hty : A.sub ty (te x)) :
    ∃ e', type_def e x ty = .ok e' ∧ satisf te e' := by
  obtain ⟨P, Q⟩ := hs
  cases hx : PTree.get x e.te_typ with
  | none =>
      let b := Bounds.B ty (A.high_bound ty) (A.high_bound_sub ty)
      refine ⟨⟨PTree.set x b e.te_typ, e.te_sub⟩, ?_, ?_, Q⟩
      · unfold type_def
        rw [hx]
      · intro y lo hi s hy
        by_cases hyx : y = x
        · subst y
          rw [PTree.gss] at hy
          simp only [b] at hy
          injection hy with hb
          cases hb
          exact ⟨hty, A.high_bound_majorant ty (te x) hty⟩
        · apply P y lo hi s
          rw [PTree.gso y x b e.te_typ hyx] at hy
          exact hy
  | some b₀ =>
      cases b₀ with
      | B lo hi s₁ =>
        obtain ⟨hlo, hhi⟩ := P x lo hi s₁ hx
        have hsub : A.sub ty hi := A.sub_trans ty (te x) hi hty hhi
        let lo' := A.lub lo ty
        by_cases heq : lo = lo'
        · refine ⟨e, ?_, ⟨P, Q⟩⟩
          unfold type_def
          simp only [hx]
          rw [dif_pos hsub, if_pos heq]
        · let b := Bounds.B lo' hi (A.lub_min lo ty hi s₁ hsub)
          refine ⟨⟨PTree.set x b e.te_typ, e.te_sub⟩, ?_, ?_, Q⟩
          · unfold type_def
            simp only [hx]
            rw [dif_pos hsub, if_neg heq]
          · intro y lo₀ hi₀ s₀ hy
            by_cases hyx : y = x
            · subst y
              rw [PTree.gss] at hy
              simp only [b] at hy
              injection hy with hb
              cases hb
              exact ⟨A.lub_min lo ty (te x) hlo hty, hhi⟩
            · apply P y lo₀ hi₀ s₀
              rw [PTree.gso y x b e.te_typ hyx] at hy
              exact hy

/-- `Subtyping.SubSolver.type_defs_complete`. -/
theorem type_defs_complete {te : Typassign T} :
    ∀ (xl : List Pos) (tyl : List T) (e : Typenv T),
      satisf te e → ListForall2 A.sub tyl (xl.map te) →
      ∃ e', type_defs e xl tyl = .ok e' ∧ satisf te e' := by
  intro xl
  induction xl with
  | nil =>
      intro tyl e hs hall
      cases hall
      exact ⟨e, rfl, hs⟩
  | cons x xs ih =>
      intro tyl e hs hall
      cases hall with
      | cons hhead htail =>
        obtain ⟨e₁, hdef, hs₁⟩ := type_def_complete hs hhead
        obtain ⟨e₂, hrest, hs₂⟩ := ih _ e₁ hs₁ htail
        refine ⟨e₂, ?_, hs₂⟩
        simp only [type_defs]
        rw [hdef]
        exact hrest

/-- `Subtyping.SubSolver.type_use_complete`. -/
theorem type_use_complete {te : Typassign T} {e : Typenv T} {x : Pos} {ty : T}
    (hs : satisf te e) (hty : A.sub (te x) ty) :
    ∃ e', type_use e x ty = .ok e' ∧ satisf te e' := by
  obtain ⟨P, Q⟩ := hs
  cases hx : PTree.get x e.te_typ with
  | none =>
      let b := Bounds.B (A.low_bound ty) ty (A.low_bound_sub ty)
      refine ⟨⟨PTree.set x b e.te_typ, e.te_sub⟩, ?_, ?_, Q⟩
      · unfold type_use
        rw [hx]
      · intro y lo hi s hy
        by_cases hyx : y = x
        · subst y
          rw [PTree.gss] at hy
          simp only [b] at hy
          injection hy with hb
          cases hb
          exact ⟨A.low_bound_minorant (te x) ty hty, hty⟩
        · apply P y lo hi s
          rw [PTree.gso y x b e.te_typ hyx] at hy
          exact hy
  | some b₀ =>
      cases b₀ with
      | B lo hi s₁ =>
        obtain ⟨hlo, hhi⟩ := P x lo hi s₁ hx
        have hsub : A.sub lo ty := A.sub_trans lo (te x) ty hlo hty
        let hi' := A.glb hi ty
        by_cases heq : hi = hi'
        · refine ⟨e, ?_, ⟨P, Q⟩⟩
          unfold type_use
          simp only [hx]
          rw [dif_pos hsub, if_pos heq]
        · let b := Bounds.B lo hi' (A.glb_max hi ty lo s₁ hsub)
          refine ⟨⟨PTree.set x b e.te_typ, e.te_sub⟩, ?_, ?_, Q⟩
          · unfold type_use
            simp only [hx]
            rw [dif_pos hsub, if_neg heq]
          · intro y lo₀ hi₀ s₀ hy
            by_cases hyx : y = x
            · subst y
              rw [PTree.gss] at hy
              simp only [b] at hy
              injection hy with hb
              cases hb
              exact ⟨hlo, A.glb_max hi ty (te x) hhi hty⟩
            · apply P y lo₀ hi₀ s₀
              rw [PTree.gso y x b e.te_typ hyx] at hy
              exact hy

/-- `Subtyping.SubSolver.type_uses_complete`. -/
theorem type_uses_complete {te : Typassign T} :
    ∀ (xl : List Pos) (tyl : List T) (e : Typenv T),
      satisf te e → ListForall2 A.sub (xl.map te) tyl →
      ∃ e', type_uses e xl tyl = .ok e' ∧ satisf te e' := by
  intro xl
  induction xl with
  | nil =>
      intro tyl e hs hall
      cases hall
      exact ⟨e, rfl, hs⟩
  | cons x xs ih =>
      intro tyl e hs hall
      cases hall with
      | cons hhead htail =>
        obtain ⟨e₁, huse, hs₁⟩ := type_use_complete hs hhead
        obtain ⟨e₂, hrest, hs₂⟩ := ih _ e₁ hs₁ htail
        refine ⟨e₂, ?_, hs₂⟩
        simp only [type_uses]
        rw [huse]
        exact hrest

/-- `Subtyping.SubSolver.type_move_complete`. -/
theorem type_move_complete {te : Typassign T} {e : Typenv T} {r₁ r₂ : Pos}
    (hs : satisf te e) (hty : A.sub (te r₁) (te r₂)) :
    ∃ changed e', type_move e r₁ r₂ = .ok (changed, e') ∧ satisf te e' := by
  obtain ⟨P, Q⟩ := hs
  have Q' : ∀ x y, (x, y) ∈ (r₁, r₂) :: e.te_sub →
      A.sub (te x) (te y) := by
    intro x y hin
    rcases List.mem_cons.mp hin with heq | hin
    · injection heq with h₁ h₂
      subst h₁
      subst h₂
      exact hty
    · exact Q x y hin
  unfold type_move
  by_cases hr : r₁ = r₂
  · rw [if_pos hr]
    exact ⟨false, e, rfl, P, Q⟩
  · rw [if_neg hr]
    cases h₁ : PTree.get r₁ e.te_typ with
    | none =>
      cases h₂ : PTree.get r₂ e.te_typ with
      | none =>
        exact ⟨false, ⟨e.te_typ, (r₁, r₂) :: e.te_sub⟩, rfl, P, Q'⟩
      | some b₂₀ =>
        cases b₂₀ with
        | B lo₂ hi₂ s₂ =>
          let b₁ := Bounds.B (A.low_bound hi₂) hi₂ (A.low_bound_sub hi₂)
          obtain ⟨hlo₂, hhi₂⟩ := P r₂ lo₂ hi₂ s₂ h₂
          have hte₁hi₂ : A.sub (te r₁) hi₂ :=
            A.sub_trans (te r₁) (te r₂) hi₂ hty hhi₂
          refine ⟨true, ⟨PTree.set r₁ b₁ e.te_typ,
            if A.sub hi₂ lo₂ then e.te_sub else (r₁, r₂) :: e.te_sub⟩,
            rfl, ?_, ?_⟩
          · intro x lo hi s hx
            by_cases hxr : x = r₁
            · subst x
              rw [PTree.gss] at hx
              simp only [b₁] at hx
              injection hx with hb
              cases hb
              exact ⟨A.low_bound_minorant (te r₁) hi₂ hte₁hi₂, hte₁hi₂⟩
            · apply P x lo hi s
              rw [PTree.gso x r₁ b₁ e.te_typ hxr] at hx
              exact hx
          · intro x y hin
            by_cases hb : A.sub hi₂ lo₂
            · apply Q x y
              simpa [hb] using hin
            · apply Q' x y
              simpa [hb] using hin
    | some b₁₀ =>
      cases b₁₀ with
      | B lo₁ hi₁ s₁ =>
        cases h₂ : PTree.get r₂ e.te_typ with
        | none =>
          let b₂ := Bounds.B lo₁ (A.high_bound lo₁) (A.high_bound_sub lo₁)
          obtain ⟨hlo₁, hhi₁⟩ := P r₁ lo₁ hi₁ s₁ h₁
          have hlo₁te₂ : A.sub lo₁ (te r₂) :=
            A.sub_trans lo₁ (te r₁) (te r₂) hlo₁ hty
          refine ⟨true, ⟨PTree.set r₂ b₂ e.te_typ,
            if A.sub hi₁ lo₁ then e.te_sub else (r₁, r₂) :: e.te_sub⟩,
            rfl, ?_, ?_⟩
          · intro x lo hi s hx
            by_cases hxr : x = r₂
            · subst x
              rw [PTree.gss] at hx
              simp only [b₂] at hx
              injection hx with hb
              cases hb
              exact ⟨hlo₁te₂, A.high_bound_majorant lo₁ (te r₂) hlo₁te₂⟩
            · apply P x lo hi s
              rw [PTree.gso x r₂ b₂ e.te_typ hxr] at hx
              exact hx
          · intro x y hin
            by_cases hb : A.sub hi₁ lo₁
            · apply Q x y
              simpa [hb] using hin
            · apply Q' x y
              simpa [hb] using hin
        | some b₂₀ =>
          cases b₂₀ with
          | B lo₂ hi₂ s₂ =>
            simp only
            obtain ⟨hlo₁, hhi₁⟩ := P r₁ lo₁ hi₁ s₁ h₁
            obtain ⟨hlo₂, hhi₂⟩ := P r₂ lo₂ hi₂ s₂ h₂
            by_cases htrivial : A.sub hi₁ lo₂
            · rw [if_pos htrivial]
              exact ⟨false, e, rfl, P, Q⟩
            · rw [if_neg htrivial]
              have hcompatible : A.sub lo₁ hi₂ :=
                A.sub_trans lo₁ (te r₁) hi₂ hlo₁
                  (A.sub_trans (te r₁) (te r₂) hi₂ hty hhi₂)
              rw [dif_pos hcompatible]
              let lo₂' := A.lub lo₁ lo₂
              let hi₁' := A.glb hi₁ hi₂
              let b₁ := Bounds.B lo₁ hi₁'
                (A.glb_max hi₁ hi₂ lo₁ s₁ hcompatible)
              let b₂ := Bounds.B lo₂' hi₂
                (A.lub_min lo₁ lo₂ hi₂ hcompatible s₂)
              have hnew₁ : A.sub lo₁ (te r₁) ∧ A.sub (te r₁) hi₁' :=
                ⟨hlo₁, A.glb_max hi₁ hi₂ (te r₁) hhi₁
                  (A.sub_trans (te r₁) (te r₂) hi₂ hty hhi₂)⟩
              have hnew₂ : A.sub lo₂' (te r₂) ∧ A.sub (te r₂) hi₂ :=
                ⟨A.lub_min lo₁ lo₂ (te r₂)
                  (A.sub_trans lo₁ (te r₁) (te r₂) hlo₁ hty) hlo₂, hhi₂⟩
              by_cases hlo : lo₂ = lo₂'
              · rw [if_pos hlo]
                by_cases hhi : hi₁ = hi₁'
                · rw [if_pos hhi]
                  exact ⟨false, ⟨e.te_typ, (r₁, r₂) :: e.te_sub⟩,
                    rfl, P, Q'⟩
                · rw [if_neg hhi]
                  refine ⟨true, ⟨PTree.set r₁ b₁ e.te_typ,
                    (r₁, r₂) :: e.te_sub⟩, rfl, ?_, Q'⟩
                  intro x lo hi s hx
                  by_cases hxr : x = r₁
                  · subst x
                    rw [PTree.gss] at hx
                    simp only [b₁] at hx
                    injection hx with hb
                    cases hb
                    exact hnew₁
                  · apply P x lo hi s
                    rw [PTree.gso x r₁ b₁ e.te_typ hxr] at hx
                    exact hx
              · rw [if_neg hlo]
                by_cases hhi : hi₁ = hi₁'
                · rw [if_pos hhi]
                  refine ⟨true, ⟨PTree.set r₂ b₂ e.te_typ,
                    (r₁, r₂) :: e.te_sub⟩, rfl, ?_, Q'⟩
                  intro x lo hi s hx
                  by_cases hxr : x = r₂
                  · subst x
                    rw [PTree.gss] at hx
                    simp only [b₂] at hx
                    injection hx with hb
                    cases hb
                    exact hnew₂
                  · apply P x lo hi s
                    rw [PTree.gso x r₂ b₂ e.te_typ hxr] at hx
                    exact hx
                · rw [if_neg hhi]
                  refine ⟨true,
                    ⟨PTree.set r₂ b₂ (PTree.set r₁ b₁ e.te_typ),
                      (r₁, r₂) :: e.te_sub⟩, rfl, ?_, Q'⟩
                  intro x lo hi s hx
                  by_cases hxr₂ : x = r₂
                  · subst x
                    rw [PTree.gss] at hx
                    simp only [b₂] at hx
                    injection hx with hb
                    cases hb
                    exact hnew₂
                  · by_cases hxr₁ : x = r₁
                    · subst x
                      rw [PTree.gso r₁ r₂ b₂ _ hr, PTree.gss] at hx
                      simp only [b₁] at hx
                      injection hx with hb
                      cases hb
                      exact hnew₁
                    · apply P x lo hi s
                      rw [PTree.gso x r₂ b₂ _ hxr₂,
                        PTree.gso x r₁ b₁ e.te_typ hxr₁] at hx
                      exact hx

/-- `Subtyping.SubSolver.solve_rec_complete`. -/
theorem solve_rec_complete {te : Typassign T} :
    ∀ (q : List Constraint) (e : Typenv T) (changed : Bool),
      satisf te e →
      (∀ r₁ r₂, (r₁, r₂) ∈ q → A.sub (te r₁) (te r₂)) →
      ∃ e' changed', solve_rec e changed q = .ok (e', changed') ∧
        satisf te e' := by
  intro q
  induction q with
  | nil =>
      intro e changed hs _
      exact ⟨e, changed, rfl, hs⟩
  | cons xy q ih =>
      obtain ⟨r₁, r₂⟩ := xy
      intro e changed hs hall
      obtain ⟨changed₁, e₁, hmove, hs₁⟩ :=
        type_move_complete hs (hall r₁ r₂ (List.mem_cons_self ..))
      obtain ⟨e', changed', hrec, hs'⟩ :=
        ih e₁ (changed || changed₁) hs₁
          (fun x y hin => hall x y (List.mem_cons_of_mem _ hin))
      refine ⟨e', changed', ?_, hs'⟩
      simp only [solve_rec]
      rw [hmove]
      exact hrec

/-- `Subtyping.SubSolver.solve_constraints_complete`. -/
theorem solve_constraints_complete {te : Typassign T} (e : Typenv T) :
    satisf te e → ∃ e', solve_constraints e = .ok e' ∧ satisf te e' := by
  fun_induction solve_constraints e with
  | case1 e x h =>
      intro hs
      exact ⟨e, rfl, hs⟩
  | case2 e x h ih =>
      intro hs
      obtain ⟨e₁, changed₁, hrec, hs₁⟩ :=
        solve_rec_complete e.te_sub ⟨e.te_typ, []⟩ false
          ⟨hs.1, fun a b hin => nomatch hin⟩
          (fun a b hin => hs.2 a b hin)
      rw [h] at hrec
      injection hrec with hrec
      injection hrec with he hc
      subst he
      subst hc
      exact ih hs₁
  | case3 e m h =>
      intro hs
      exfalso
      obtain ⟨e₁, changed₁, hrec, _⟩ :=
        solve_rec_complete e.te_sub ⟨e.te_typ, []⟩ false
          ⟨hs.1, fun a b hin => nomatch hin⟩
          (fun a b hin => hs.2 a b hin)
      rw [h] at hrec
      exact absurd hrec (by simp)

/-- `Subtyping.SubSolver.solve_complete`. -/
theorem solve_complete {te : Typassign T} {e : Typenv T} (hs : satisf te e) :
    ∃ te', solve e = .ok te' := by
  obtain ⟨e', hsolve, _⟩ := solve_constraints_complete e hs
  refine ⟨makeassign e', ?_⟩
  unfold solve
  rw [hsolve]
  rfl

end SubSolver

end LCC
