/-
  LCC — Lean C Compiler
  Port of CompCert `common/Builtins.v` — known built-in functions: the union
  of the standard, platform-independent built-ins (`LCC/Common/Builtins0.lean`)
  and the x86-specific ones (`LCC/X86/Builtins1.lean`), mirroring Coq's
  `Require Export Builtins0 Builtins1`.
-/
import LCC.Common.Builtins0
import LCC.X86.Builtins1

namespace LCC

/-- Builtins.v `builtin_function`. `eq_builtin_function` is the derived
    `DecidableEq` instance. -/
inductive builtin_function : Type where
  | BI_standard (b : standard_builtin)
  | BI_platform (b : platform_builtin)
  deriving DecidableEq

/-- Builtins.v `builtin_function_sig`. -/
def builtin_function_sig (b : builtin_function) : Signature :=
  match b with
  | .BI_standard b => standard_builtin_sig b
  | .BI_platform b => platform_builtin_sig b

/-- Builtins.v `builtin_function_sem`. -/
def builtin_function_sem (b : builtin_function) :
    builtin_sem (builtin_function_sig b).sig_res :=
  match b with
  | .BI_standard b => standard_builtin_sem b
  | .BI_platform b => platform_builtin_sem b

/-- Builtins.v `builtin_function_sem_inject`. -/
theorem builtin_function_sem_inject (b : builtin_function) (vargs : List Val)
    (vres : Val) (f : Meminj) (vargs' : List Val)
    (h : builtin_function_sem b vargs = some vres)
    (hinj : Val.inject_list f vargs vargs') :
    ∃ vres', builtin_function_sem b vargs' = some vres'
      ∧ Val.inject f vres vres' := by
  have hj := (builtin_function_sem b).bs_inject f vargs vargs' hinj
  have h' : (builtin_function_sem b).bs_sem vargs = some vres := h
  rw [h'] at hj
  cases hr : (builtin_function_sem b).bs_sem vargs' with
  | none =>
    rw [hr] at hj
    exact hj.elim
  | some vres' =>
    rw [hr] at hj
    exact ⟨vres', rfl, hj⟩

/-- Builtins.v `builtin_function_sem_lessdef`. -/
theorem builtin_function_sem_lessdef (b : builtin_function) (vargs : List Val)
    (vres : Val) (vargs' : List Val)
    (h : builtin_function_sem b vargs = some vres)
    (hld : Val.lessdef_list vargs vargs') :
    ∃ vres', builtin_function_sem b vargs' = some vres'
      ∧ Val.lessdef vres vres' := by
  have hinj := (val_inject_list_lessdef vargs vargs').mp hld
  obtain ⟨vres', h1, h2⟩ :=
    builtin_function_sem_inject b vargs vres _ vargs' h hinj
  exact ⟨vres', h1, (val_inject_lessdef vres vres').mpr h2⟩

/-- Builtins.v `lookup_builtin_function`. -/
def lookup_builtin_function (name : String) (sg : Signature) :
    Option builtin_function :=
  match lookup_builtin standard_builtin_sig name sg standard_builtin_table with
  | some b => some (.BI_standard b)
  | none =>
    match lookup_builtin platform_builtin_sig name sg
            platform_builtin_table with
    | some b => some (.BI_platform b)
    | none => none

/-- Builtins.v `lookup_builtin_function_sig`. -/
theorem lookup_builtin_function_sig (name : String) (sg : Signature)
    (b : builtin_function)
    (h : lookup_builtin_function name sg = some b) :
    builtin_function_sig b = sg := by
  unfold lookup_builtin_function at h
  split at h <;> rename_i hs
  · cases h
    exact lookup_builtin_sig standard_builtin_sig _ _ _ _ hs
  · split at h <;> rename_i hp
    · cases h
      exact lookup_builtin_sig platform_builtin_sig _ _ _ _ hp
    · cases h

end LCC
