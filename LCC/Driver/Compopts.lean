/-
  LCC — Lean C Compiler
  Port of CompCert `driver/Compopts.v`.

  The Coq development declares these option queries as extraction
  parameters whose implementations read `Clflags`.  In Lean we keep the
  same query API while making the dependency constructive and explicit:
  an executable compiler supplies a `CompilerOptions` instance.
-/

namespace LCC

/-- Constructive configuration corresponding to the extraction parameters
    in `driver/Compopts.v`. -/
class CompilerOptions : Type where
  /-- Flag `-Os`. -/
  optimForSize : Bool
  /-- Flag `-ffloat-const-prop`. -/
  propagateFloatConstants : Bool
  /-- Whether generated code may materialize floating-point constants. -/
  generateFloatConstants : Bool
  /-- Strict value analysis mode (currently false in CompCert). -/
  vaStrict : Bool
  /-- Flag `-ftailcalls`. -/
  optimTailcalls : Bool
  /-- Flag `-fconstprop`. -/
  optimConstprop : Bool
  /-- Flag `-fcse`. -/
  optimCSE : Bool
  /-- Flag `-fredundancy`. -/
  optimRedundancy : Bool
  /-- Flag `-fthumb`. -/
  thumb : Bool
  /-- Flag `-g`. -/
  debug : Bool

/-- `Compopts.optim_for_size`. -/
def optim_for_size [o : CompilerOptions] (_ : Unit) : Bool := o.optimForSize

/-- `Compopts.propagate_float_constants`. -/
def propagate_float_constants [o : CompilerOptions] (_ : Unit) : Bool :=
  o.propagateFloatConstants

/-- `Compopts.generate_float_constants`. -/
def generate_float_constants [o : CompilerOptions] (_ : Unit) : Bool :=
  o.generateFloatConstants

/-- `Compopts.va_strict`. -/
def va_strict [o : CompilerOptions] (_ : Unit) : Bool := o.vaStrict

/-- `Compopts.optim_tailcalls`. -/
def optim_tailcalls [o : CompilerOptions] (_ : Unit) : Bool := o.optimTailcalls

/-- `Compopts.optim_constprop`. -/
def optim_constprop [o : CompilerOptions] (_ : Unit) : Bool := o.optimConstprop

/-- `Compopts.optim_CSE`. -/
def optim_CSE [o : CompilerOptions] (_ : Unit) : Bool := o.optimCSE

/-- `Compopts.optim_redundancy`. -/
def optim_redundancy [o : CompilerOptions] (_ : Unit) : Bool :=
  o.optimRedundancy

/-- `Compopts.thumb`. -/
def thumb [o : CompilerOptions] (_ : Unit) : Bool := o.thumb

/-- `Compopts.debug`. -/
def debug [o : CompilerOptions] (_ : Unit) : Bool := o.debug

end LCC
