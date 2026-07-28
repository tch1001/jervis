/-
  LCC — Lean C Compiler
  Port of CompCert `common/Errors.v` — error reporting and the error monad.

  Compilation functions that can fail return `Res A`: either `ok a` or
  `error msg`. In Coq this comes with hand-rolled `bind`/`do` notation and a
  `monadInv` tactic; in Lean we get `do` notation from a `Monad` instance,
  and `bind_inversion` plays the role `monadInv` is built on.
-/
import LCC.Lib.Positive
import LCC.Lib.Coqlib

namespace LCC

/-- Compile-time error messages: a list of fragments.
    Mirrors `Errors.errcode`. -/
inductive Errcode : Type where
  | MSG : String → Errcode
  | CTX : Pos → Errcode    -- a top-level identifier
  | POS : Pos → Errcode    -- a positive integer, e.g. a PC
  deriving Repr, DecidableEq

abbrev Errmsg := List Errcode

def msg (s : String) : Errmsg := [.MSG s]

/-- The error monad. Mirrors `Errors.res`. -/
inductive Res (A : Type u) : Type u where
  | ok : A → Res A
  | error : Errmsg → Res A
  deriving Repr

namespace Res

@[simp] def bind : Res A → (A → Res B) → Res B
  | ok x, g => g x
  | error m, _ => error m

instance : Monad Res where
  pure := ok
  bind := bind

@[simp] theorem pure_def (a : A) : (pure a : Res A) = ok a := rfl
@[simp] theorem bind_def (f : Res A) (g : A → Res B) : f >>= g = bind f g := rfl

/-- `Errors.bind_inversion`: if a bind succeeded, both stages succeeded.
    This is the engine behind CompCert's `monadInv` tactic. -/
theorem bind_inversion {f : Res A} {g : A → Res B} {y : B}
    (h : bind f g = ok y) : ∃ x, f = ok x ∧ g x = ok y := by
  cases f with
  | ok x => exact ⟨x, rfl, h⟩
  | error m => simp at h

instance : LawfulMonad Res := LawfulMonad.mk'
  (id_map := by intro _ x; cases x <;> rfl)
  (pure_bind := by intro _ _ x f; rfl)
  (bind_assoc := by intro _ _ _ x f g; cases x <;> rfl)

/-- `Errors.assertion_failed`. -/
def assertionFailed : Res A := error (msg "Assertion failed")

/-- `Errors.mmap`: monadic map over a list. -/
def mmap (f : A → Res B) : List A → Res (List B)
  | [] => ok []
  | hd :: tl => do
    let hd' ← f hd
    let tl' ← mmap f tl
    ok (hd' :: tl')

/-- `Errors.mmap_inversion`: a successful `mmap` relates input and output
    elementwise by `f · = ok ·` (via `list_forall2`, ported in Coqlib). -/
theorem mmap_inversion (f : A → Res B) :
    ∀ {l : List A} {l' : List B}, mmap f l = ok l' →
    ListForall2 (fun a b => f a = ok b) l l' := by
  intro l
  induction l with
  | nil => intro l' h; cases h; exact .nil
  | cons hd tl ih =>
    intro l' h
    simp only [mmap] at h
    obtain ⟨hd', hf, h⟩ := bind_inversion h
    obtain ⟨tl', hm, h⟩ := bind_inversion h
    cases h
    exact .cons hf (ih hm)

end Res

end LCC
