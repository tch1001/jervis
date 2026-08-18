/-
  LCC — Lean C Compiler
  Constructive replacement for CompCert's extracted `Switchaux.compile_switch`.

  In CompCert, `Selection.compile_switch` is a Coq `Parameter` replaced at
  extraction time by the untrusted OCaml implementation in
  `common/Switchaux.ml`; the generated tree is then checked by
  `Switch.validate_switch`.  Lean does not need an extraction hook, so this
  module supplies a small total compiler directly.  It emits a linear chain
  of equality tests.  This is less optimized than the OCaml tree/jump-table
  heuristic, but has exactly the required semantics, is structurally total,
  and remains guarded by the same validator at its use sites.
-/
import LCC.Common.Switch

namespace LCC
namespace Switchaux

/-- Compile a switch table to an equality-test chain.

    The `modulus` argument is retained to match CompCert's extracted API.  It
    is used by the validator and tree semantics, while this conservative
    compiler itself does not need it. -/
def compile_switch (_modulus : Int) (default : Nat) : Table → Comptree
  | [] => .CTaction default
  | (key, action) :: cases =>
      .CTifeq key action (compile_switch _modulus default cases)

/-- The generated decision tree implements `switch_target` for every key.
    This proof is independent of key-range well-formedness. -/
theorem compile_switch_match (modulus n : Int) (default : Nat) (cases : Table) :
    comptree_match modulus n (compile_switch modulus default cases) =
      some (switch_target n default cases) := by
  induction cases with
  | nil => rfl
  | cons entry cases ih =>
      obtain ⟨key, action⟩ := entry
      simp only [compile_switch, comptree_match, switch_target]
      by_cases h : n = key
      · simp [h]
      · simp [h, ih]

/-- The generated tree is structurally well formed whenever all table keys
    lie in the machine-word range expected by `validate_switch`. -/
theorem compile_switch_wf (modulus : Int) (default : Nat) (cases : Table)
    (hkeys : ∀ key action, (key, action) ∈ cases → 0 ≤ key ∧ key < modulus) :
    wf_comptree modulus (compile_switch modulus default cases) := by
  induction cases with
  | nil => exact .wf_action default
  | cons entry cases ih =>
      obtain ⟨key, action⟩ := entry
      have hk := hkeys key action (by simp)
      exact .wf_ifeq key action _ hk.1 hk.2
        (ih (fun k a ha => hkeys k a (by simp [ha])))

/-- Direct semantic specification in the vocabulary of `Switch.v`. -/
theorem compile_switch_agree (modulus : Int) (default : Nat) (cases : Table) :
    table_tree_agree modulus default cases
      (compile_switch modulus default cases) := by
  intro n _ _
  exact compile_switch_match modulus n default cases

/-- Splitting on a key absent from a table leaves that table unchanged. -/
private theorem split_eq_absent (key : Int) :
    ∀ cases : Table, key ∉ cases.map Prod.fst →
      split_eq key cases = (none, cases) := by
  intro cases
  induction cases with
  | nil => simp [split_eq]
  | cons entry cases ih =>
      obtain ⟨other, action⟩ := entry
      intro h
      simp only [List.map_cons, List.mem_cons, not_or] at h
      rw [split_eq]
      rw [ih h.2]
      have hne : other ≠ key := fun heq => h.1 heq.symm
      simp [hne]

/-- The conservative compiler is accepted by CompCert's validator for the
    well-formed switch tables produced by the front end: keys are distinct
    unsigned machine integers. -/
theorem validate_compile_switch (modulus : Int) (default : Nat) (cases : Table)
    (hkeys : ∀ key action, (key, action) ∈ cases → 0 ≤ key ∧ key < modulus)
    (hnodup : (cases.map Prod.fst).Nodup) :
    validate_switch modulus default cases
      (compile_switch modulus default cases) = true := by
  unfold validate_switch
  suffices hrec : ∀ (cases : Table),
      (∀ key action, (key, action) ∈ cases → 0 ≤ key ∧ key < modulus) →
      (cases.map Prod.fst).Nodup →
      ∀ lo hi,
        validate modulus default cases
          (compile_switch modulus default cases) lo hi = true by
    exact hrec cases hkeys hnodup 0 (modulus - 1)
  intro cs
  induction cs with
  | nil =>
      intro _ _ lo hi
      simp [compile_switch, validate]
  | cons entry cs ih =>
      obtain ⟨key, action⟩ := entry
      intro hrange hnr lo hi
      simp only [List.map_cons, List.nodup_cons] at hnr
      have hk := hrange key action (by simp)
      have hsplit : split_eq key ((key, action) :: cs) = (some action, cs) := by
        simp only [split_eq]
        rw [split_eq_absent key cs hnr.1]
        simp
      simp only [compile_switch, validate]
      rw [hsplit]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hk.1, hk.2⟩, True.intro,
        ih (fun k a ha => hrange k a (by simp [ha])) hnr.2 _ _⟩

end Switchaux
end LCC
