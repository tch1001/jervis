/-
  LCC — Lean C Compiler
  Port of CompCert `lib/Wfsimpl.v`.

  A small, non-dependent interface for defining recursive functions by a
  well-founded relation or by a natural-number measure.  Lean's
  `WellFounded.fix` already provides the extensionality principle that the
  Coq development obtains from `Axioms.functional_extensionality`.
-/

namespace LCC

section Fix

variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (Rwf : WellFounded R)
variable (F : (x : A) → ((y : A) → R y x → B) → B)

/-- `Wfsimpl.Fix`. -/
def Fix (x : A) : B := WellFounded.fix Rwf F x

/-- `Wfsimpl.unroll_Fix`. -/
theorem unroll_Fix (x : A) :
    Fix R Rwf F x = F x (fun y _ => Fix R Rwf F y) := by
  exact WellFounded.fix_eq Rwf F x

end Fix

section Fixm

variable {A : Type u} {B : Type v}
variable (measure : A → Nat)
variable (F : (x : A) → ((y : A) → measure y < measure x → B) → B)

private theorem measure_wf :
    WellFounded (fun y x : A => measure y < measure x) :=
  InvImage.wf measure Nat.lt_wfRel.wf

/-- `Wfsimpl.Fixm`. -/
def Fixm (x : A) : B := WellFounded.fix (measure_wf measure) F x

/-- `Wfsimpl.unroll_Fixm`. -/
theorem unroll_Fixm (x : A) :
    Fixm measure F x = F x (fun y _ => Fixm measure F y) := by
  exact WellFounded.fix_eq (measure_wf measure) F x

end Fixm

end LCC
