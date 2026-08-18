/-
  LCC — Lean C Compiler
  Port of CompCert `lib/Axioms.v`.

  Lean's kernel already validates function extensionality and proof
  irrelevance, so the four CompCert compatibility names below are theorems,
  not additional axioms.
-/

namespace LCC

/-- `Axioms.functional_extensionality_dep`. -/
theorem functional_extensionality_dep {A : Type u} {B : A → Type v}
    (f g : (x : A) → B x) (h : ∀ x, f x = g x) : f = g := by
  funext x
  exact h x

/-- `Axioms.functional_extensionality`. -/
theorem functional_extensionality {A : Type u} {B : Type v}
    (f g : A → B) (h : ∀ x, f x = g x) : f = g :=
  functional_extensionality_dep f g h

/-- `Axioms.extensionality`. -/
theorem extensionality {A : Type u} {B : Type v}
    (f g : A → B) (h : ∀ x, f x = g x) : f = g :=
  functional_extensionality f g h

/-- `Axioms.proof_irr`. -/
theorem proof_irr {A : Prop} (p q : A) : p = q :=
  Subsingleton.elim p q

end LCC
