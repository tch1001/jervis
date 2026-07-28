/-
  LCC — Lean C Compiler
  Thin start of CompCert's lib/Floats.v: the `Float`/`Float32` types and the
  cheap, computable operations (neg/abs/compare/bit-casts).

  Source of truth: /home/degen2/lcc/lib/Floats.v (+ /home/degen2/lcc/x86_64/Archi.v
  for the NaN policy constants), on top of the Flocq kernel in LCC/Flocq/.

  NOT in scope this round (see docs/flocq-strategy.md, Stage 1):
  arithmetic and conversions — `add`/`sub`/`mul`/`div`/`fma`/`sqrt` (Flocq
  `Bplus`/`Bminus`/`Bmult`/`Bdiv`/`Bfma`/`Bsqrt`), `of_single`/`to_single`
  (`Bconv` + `expand_nan`/`reduce_nan_payload`), int↔float conversions
  (`BofZ`/`ZofB`/`Bparse` from lib/IEEE754_extra.v), and the `quiet_nan_64/32`
  payload-normalization machinery (`P_mod_two_p`, `normalized_nan`). They land
  together with the Calc-layer algorithms and the quarantined axiom/theorem
  file described in the strategy doc.
-/

import LCC.Flocq.Binary
import LCC.Flocq.Bits
import LCC.Lib.Integers

namespace LCC

/-- Coq `iter_nat n _ xO xH`-style payload builder: `iterXO n p = 2^n * p`.
    Used for the architecture-default quiet-NaN payloads. -/
def Pos.iterXO : Nat → Pos → Pos
  | 0, p => p
  | n + 1, p => .xO (iterXO n p)

/-! ## Architecture NaN policy — x86_64/Archi.v
    TODO: move into a proper per-architecture `Archi` module when one exists. -/

namespace Archi

/-- x86_64 Archi.v `default_nan_64 := (true, iter_nat 51 _ xO xH)`:
    negative quiet NaN, payload `2^51` (the quiet bit alone). -/
def default_nan_64 : Bool × Pos := (true, Pos.iterXO 51 .xH)

/-- x86_64 Archi.v `default_nan_32 := (true, iter_nat 22 _ xO xH)`. -/
def default_nan_32 : Bool × Pos := (true, Pos.iterXO 22 .xH)

end Archi

/-! ## The CompCert float types -/

/-- CompCert `float` (lib/Floats.v): IEEE-754 double-precision, `binary64`. -/
abbrev Float := Flocq.Binary64

/-- CompCert `float32` (lib/Floats.v): IEEE-754 single-precision, `binary32`.
    Named `Float32'` because Lean core already has a `Float32` type. -/
abbrev Float32' := Flocq.Binary32

/-! ## Boolean-valued comparisons — Floats.v `cmp_of_comparison` and its lemmas
    (defined outside the `Float`/`Float32` modules in Coq too). -/

/-- Floats.v `cmp_of_comparison`: interpret an optional ordering result
    (`none` = unordered, i.e. some argument was NaN) against a C comparison. -/
def cmpOfComparison (c : Comparison) (x : Option Ordering) : Bool :=
  match c with
  | .Ceq => match x with | some .eq => true | _ => false
  | .Cne => match x with | some .eq => false | _ => true
  | .Clt => match x with | some .lt => true | _ => false
  | .Cle => match x with | some .lt => true | some .eq => true | _ => false
  | .Cgt => match x with | some .gt => true | _ => false
  | .Cge => match x with | some .gt => true | some .eq => true | _ => false

/-- Floats.v `ordered_of_comparison`. -/
def orderedOfComparison (x : Option Ordering) : Bool :=
  match x with | none => false | some _ => true

/-- Floats.v `cmp_of_comparison_swap` (Coq `CompOpp` is `Ordering.swap`). -/
theorem cmpOfComparison_swap (c : Comparison) (x : Option Ordering) :
    cmpOfComparison (swapComparison c) x =
    cmpOfComparison c (x.map Ordering.swap) := by
  cases x with
  | none => cases c <;> rfl
  | some o => cases c <;> cases o <;> rfl

/-- Floats.v `cmp_of_comparison_ne_eq`. -/
theorem cmpOfComparison_ne_eq (x : Option Ordering) :
    cmpOfComparison .Cne x = !(cmpOfComparison .Ceq x) := by
  cases x with
  | none => rfl
  | some o => cases o <;> rfl

/-- Floats.v `cmp_of_comparison_lt_eq_false`. -/
theorem cmpOfComparison_lt_eq_false (x : Option Ordering)
    (h1 : cmpOfComparison .Clt x = true) (h2 : cmpOfComparison .Ceq x = true) :
    False := by
  cases x with
  | none => exact Bool.noConfusion h1
  | some o => cases o <;> simp [cmpOfComparison] at h1 h2

/-- Floats.v `cmp_of_comparison_le_lt_eq`. -/
theorem cmpOfComparison_le_lt_eq (x : Option Ordering) :
    cmpOfComparison .Cle x = (cmpOfComparison .Clt x || cmpOfComparison .Ceq x) := by
  cases x with
  | none => rfl
  | some o => cases o <;> rfl

/-- Floats.v `cmp_of_comparison_gt_eq_false`. -/
theorem cmpOfComparison_gt_eq_false (x : Option Ordering)
    (h1 : cmpOfComparison .Cgt x = true) (h2 : cmpOfComparison .Ceq x = true) :
    False := by
  cases x with
  | none => exact Bool.noConfusion h1
  | some o => cases o <;> simp [cmpOfComparison] at h1 h2

/-- Floats.v `cmp_of_comparison_ge_gt_eq`. -/
theorem cmpOfComparison_ge_gt_eq (x : Option Ordering) :
    cmpOfComparison .Cge x = (cmpOfComparison .Cgt x || cmpOfComparison .Ceq x) := by
  cases x with
  | none => rfl
  | some o => cases o <;> rfl

/-- Floats.v `cmp_of_comparison_lt_gt_false`. -/
theorem cmpOfComparison_lt_gt_false (x : Option Ordering)
    (h1 : cmpOfComparison .Clt x = true) (h2 : cmpOfComparison .Cgt x = true) :
    False := by
  cases x with
  | none => exact Bool.noConfusion h1
  | some o => cases o <;> simp [cmpOfComparison] at h1 h2

/-! ## Double-precision floats — Floats.v `Module Float` -/

namespace Float

open Flocq BinaryFloat

/-- Floats.v `default_nan_64` (via `quiet_nan_64 Archi.default_nan_64`; the
    x86_64 default payload `2^51` is already quiet and normalized, so the
    `quiet_nan_64` payload normalization is the identity on it). -/
def default_nan : { x : Float // x.is_nan = true } :=
  ⟨.B754_nan Archi.default_nan_64.1 Archi.default_nan_64.2 (by decide), rfl⟩

/-- Floats.v `neg_nan`: negate the sign, keep the payload. -/
def neg_nan (f : Float) : { x : Float // x.is_nan = true } :=
  match f with
  | .B754_nan s p h => ⟨.B754_nan (!s) p h, rfl⟩
  | _ => default_nan

/-- Floats.v `abs_nan`: clear the sign, keep the payload. -/
def abs_nan (f : Float) : { x : Float // x.is_nan = true } :=
  match f with
  | .B754_nan _ p h => ⟨.B754_nan false p h, rfl⟩
  | _ => default_nan

/-- Floats.v `Float.zero`: `+0.0`. -/
def zero : Float := .B754_zero false

/-- Floats.v `Float.neg := Bopp neg_nan`. -/
def neg : Float → Float := Bopp neg_nan

/-- Floats.v `Float.abs := Babs abs_nan`. -/
def abs : Float → Float := Babs abs_nan

/-- Floats.v `Float.compare := Bcompare 53 1024`. -/
def compare (f1 f2 : Float) : Option Ordering := Bcompare f1 f2

/-- Floats.v `Float.cmp`. -/
def cmp (c : Comparison) (f1 f2 : Float) : Bool :=
  cmpOfComparison c (compare f1 f2)

/-- Floats.v `Float.ordered`. -/
def ordered (f1 f2 : Float) : Bool := orderedOfComparison (compare f1 f2)

/-- Floats.v `Float.to_bits := Int64.repr (bits_of_b64 f)` — here directly a
    `BitVec 64` (`Int64` is `abbrev` for it in LCC/Lib/Integers.lean). -/
def to_bits (f : Float) : Int64 := Flocq.bits_of_b64 f

/-- Floats.v `Float.of_bits := b64_of_bits (Int64.unsigned b)`. -/
def of_bits (b : Int64) : Float := Flocq.b64_of_bits b

-- TODO(flocq-strategy): `Float.of_to_bits` / `Float.to_of_bits` follow from the
-- Bits.lean round-trip theorems once those are proved.

/-- Floats.v `Float.cmp_swap`. -/
theorem cmp_swap (c : Comparison) (x y : Float) :
    cmp (swapComparison c) x y = cmp c y x := by
  unfold cmp compare
  rw [cmpOfComparison_swap, ← Bcompare_swap]

/-- Floats.v `Float.cmp_ne_eq`. -/
theorem cmp_ne_eq (f1 f2 : Float) : cmp .Cne f1 f2 = !(cmp .Ceq f1 f2) :=
  cmpOfComparison_ne_eq _

/-- Floats.v `Float.cmp_lt_eq_false`. -/
theorem cmp_lt_eq_false (f1 f2 : Float)
    (h1 : cmp .Clt f1 f2 = true) (h2 : cmp .Ceq f1 f2 = true) : False :=
  cmpOfComparison_lt_eq_false _ h1 h2

/-- Floats.v `Float.cmp_le_lt_eq`. -/
theorem cmp_le_lt_eq (f1 f2 : Float) :
    cmp .Cle f1 f2 = (cmp .Clt f1 f2 || cmp .Ceq f1 f2) :=
  cmpOfComparison_le_lt_eq _

/-- Floats.v `Float.cmp_gt_eq_false`. -/
theorem cmp_gt_eq_false (f1 f2 : Float)
    (h1 : cmp .Cgt f1 f2 = true) (h2 : cmp .Ceq f1 f2 = true) : False :=
  cmpOfComparison_gt_eq_false _ h1 h2

/-- Floats.v `Float.cmp_ge_gt_eq`. -/
theorem cmp_ge_gt_eq (f1 f2 : Float) :
    cmp .Cge f1 f2 = (cmp .Cgt f1 f2 || cmp .Ceq f1 f2) :=
  cmpOfComparison_ge_gt_eq _

/-- Floats.v `Float.cmp_lt_gt_false`. -/
theorem cmp_lt_gt_false (f1 f2 : Float)
    (h1 : cmp .Clt f1 f2 = true) (h2 : cmp .Cgt f1 f2 = true) : False :=
  cmpOfComparison_lt_gt_false _ h1 h2

-- TODO(flocq-strategy, Stage 2+): Float.add/sub/mul/div/fma/sqrt (need Flocq
-- Bplus/Bminus/Bmult/Bdiv/Bfma/Bsqrt + Archi.choose_nan_64 binop_nan),
-- of_single/to_single (Bconv + expand_nan/reduce_nan_payload),
-- of_int/of_intu/of_long/of_longu/to_int/... (IEEE754_extra BofZ/ZofB),
-- from_parsed (Bparse), from_words, exact_inverse — see docs/flocq-strategy.md §1.

end Float

/-! ## Single-precision floats — Floats.v `Module Float32` -/

namespace Float32'

open Flocq BinaryFloat

/-- Floats.v `default_nan_32` (cf. `Float.default_nan` above). -/
def default_nan : { x : Float32' // x.is_nan = true } :=
  ⟨.B754_nan Archi.default_nan_32.1 Archi.default_nan_32.2 (by decide), rfl⟩

/-- Floats.v `Float32.neg_nan`. -/
def neg_nan (f : Float32') : { x : Float32' // x.is_nan = true } :=
  match f with
  | .B754_nan s p h => ⟨.B754_nan (!s) p h, rfl⟩
  | _ => default_nan

/-- Floats.v `Float32.abs_nan`. -/
def abs_nan (f : Float32') : { x : Float32' // x.is_nan = true } :=
  match f with
  | .B754_nan _ p h => ⟨.B754_nan false p h, rfl⟩
  | _ => default_nan

/-- Floats.v `Float32.zero`. -/
def zero : Float32' := .B754_zero false

/-- Floats.v `Float32.neg := Bopp neg_nan`. -/
def neg : Float32' → Float32' := Bopp neg_nan

/-- Floats.v `Float32.abs := Babs abs_nan`. -/
def abs : Float32' → Float32' := Babs abs_nan

/-- Floats.v `Float32.compare := Bcompare 24 128`. -/
def compare (f1 f2 : Float32') : Option Ordering := Bcompare f1 f2

/-- Floats.v `Float32.cmp`. -/
def cmp (c : Comparison) (f1 f2 : Float32') : Bool :=
  cmpOfComparison c (compare f1 f2)

/-- Floats.v `Float32.ordered`. -/
def ordered (f1 f2 : Float32') : Bool := orderedOfComparison (compare f1 f2)

/-- Floats.v `Float32.to_bits := Int.repr (bits_of_b32 f)` — here a `BitVec 32`
    (`Int32` abbrev from LCC/Lib/Integers.lean). -/
def to_bits (f : Float32') : Int32 := Flocq.bits_of_b32 f

/-- Floats.v `Float32.of_bits := b32_of_bits (Int.unsigned b)`. -/
def of_bits (b : Int32) : Float32' := Flocq.b32_of_bits b

/-- Floats.v `Float32.cmp_swap`. -/
theorem cmp_swap (c : Comparison) (x y : Float32') :
    cmp (swapComparison c) x y = cmp c y x := by
  unfold cmp compare
  rw [cmpOfComparison_swap, ← Bcompare_swap]

/-- Floats.v `Float32.cmp_ne_eq`. -/
theorem cmp_ne_eq (f1 f2 : Float32') : cmp .Cne f1 f2 = !(cmp .Ceq f1 f2) :=
  cmpOfComparison_ne_eq _

/-- Floats.v `Float32.cmp_lt_eq_false`. -/
theorem cmp_lt_eq_false (f1 f2 : Float32')
    (h1 : cmp .Clt f1 f2 = true) (h2 : cmp .Ceq f1 f2 = true) : False :=
  cmpOfComparison_lt_eq_false _ h1 h2

/-- Floats.v `Float32.cmp_le_lt_eq`. -/
theorem cmp_le_lt_eq (f1 f2 : Float32') :
    cmp .Cle f1 f2 = (cmp .Clt f1 f2 || cmp .Ceq f1 f2) :=
  cmpOfComparison_le_lt_eq _

/-- Floats.v `Float32.cmp_gt_eq_false`. -/
theorem cmp_gt_eq_false (f1 f2 : Float32')
    (h1 : cmp .Cgt f1 f2 = true) (h2 : cmp .Ceq f1 f2 = true) : False :=
  cmpOfComparison_gt_eq_false _ h1 h2

/-- Floats.v `Float32.cmp_ge_gt_eq`. -/
theorem cmp_ge_gt_eq (f1 f2 : Float32') :
    cmp .Cge f1 f2 = (cmp .Cgt f1 f2 || cmp .Ceq f1 f2) :=
  cmpOfComparison_ge_gt_eq _

/-- Floats.v `Float32.cmp_lt_gt_false`. -/
theorem cmp_lt_gt_false (f1 f2 : Float32')
    (h1 : cmp .Clt f1 f2 = true) (h2 : cmp .Cgt f1 f2 = true) : False :=
  cmpOfComparison_lt_gt_false _ h1 h2

-- TODO(flocq-strategy, Stage 2+): Float32.add/sub/mul/div/fma/sqrt,
-- of_double/to_double, of_int/..., exact_inverse — see docs/flocq-strategy.md §1.

end Float32'

end LCC
