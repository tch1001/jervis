/-
  LCC — Lean C Compiler
  Thin start of CompCert's lib/Floats.v: the `Float`/`Float32` types and the
  cheap, computable operations (neg/abs/compare/bit-casts).

  Source of truth: /home/degen2/lcc/lib/Floats.v (+ /home/degen2/lcc/x86_64/Archi.v
  for the NaN policy constants), on top of the Flocq kernel in LCC/Flocq/.

  In scope now that LCC/Flocq/Round.lean provides the computable kernel ops:
  `add`/`sub`/`mul`/`div`/`fma`/`sqrt` (Flocq `Bplus`/…/`Bsqrt` at `mode_NE`
  with the x86 NaN policy), `of_single`/`to_single` (`Bconv` +
  `expand_nan`/`reduce_nan_payload`), int↔float conversions (`BofZ`/
  `ZofB_range` from lib/IEEE754_extra.v), and the `quiet_nan_64/32` payload
  normalization (`P_mod_two_p`).  Definitions only — the `*_correct` theorem
  layer is Stage 2 (docs/flocq-strategy.md §3); validation is `#guard`-based in
  LCC/Flocq/Tests.lean.  Still TODO: `from_parsed` (`Bparse`) and
  `exact_inverse` (`Bexact_inverse`).
-/

import LCC.Flocq.Binary
import LCC.Flocq.Bits
import LCC.Flocq.Round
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

/-- x86_64 Archi.v `choose_nan_64`: "always choose the first NaN argument, if any". -/
def choose_nan_64 (l : List (Bool × Pos)) : Bool × Pos :=
  match l with
  | [] => default_nan_64
  | n :: _ => n

/-- x86_64 Archi.v `choose_nan_32`. -/
def choose_nan_32 (l : List (Bool × Pos)) : Bool × Pos :=
  match l with
  | [] => default_nan_32
  | n :: _ => n

/-- x86_64 Archi.v `fma_order`: the order in which `fma` examines its arguments
    when selecting a NaN payload (identity on x86). -/
def fma_order {A : Type} (x y z : A) : A × A × A := (x, y, z)

/-- x86_64 Archi.v `fma_invalid_mul_is_nan`. -/
def fma_invalid_mul_is_nan : Bool := false

/-- x86_64 Archi.v `float_of_single_preserves_sNaN`. -/
def float_of_single_preserves_sNaN : Bool := false

/-- x86_64 Archi.v `float_conversion_default_nan`. -/
def float_conversion_default_nan : Bool := false

end Archi

/-! ## The CompCert float types -/

/-- CompCert `float` (lib/Floats.v): IEEE-754 double-precision, `binary64`. -/
abbrev Float := Flocq.Binary64

/-- CompCert `float32` (lib/Floats.v): IEEE-754 single-precision, `binary32`.
    Named `Float32'` because Lean core already has a `Float32` type. -/
abbrev Float32' := Flocq.Binary32

/-! ## NaN payload normalization — Floats.v `quiet_nan_64`/`quiet_nan_32`
    (on top of CompCert lib/Zbits.v `P_mod_two_p`). -/

/-- CompCert Zbits.v `P_mod_two_p`: `p mod 2^n`, as an integer
    (Coq's `Z.double`/`Z.succ_double` written arithmetically). -/
def P_mod_two_p : Pos → Nat → Int
  | _, 0 => 0
  | .xH, _ + 1 => 1
  | .xO q, n + 1 => 2 * P_mod_two_p q n
  | .xI q, n + 1 => 2 * P_mod_two_p q n + 1

/-- CompCert Zbits.v `P_mod_two_p_range`: truncating a positive integer to
    `n` low bits produces an integer in `[0, 2^n)`. -/
theorem P_mod_two_p_range (p : Pos) (n : Nat) :
    0 ≤ P_mod_two_p p n ∧ P_mod_two_p p n < (2 : Int) ^ n := by
  induction n generalizing p with
  | zero => simp [P_mod_two_p]
  | succ n ih =>
    cases p with
    | xH =>
      simp only [P_mod_two_p]
      have hp : (1 : Int) < 2 ^ (n + 1) := by
        have : (0 : Int) < 2 ^ (n + 1) := Int.pow_pos (by decide)
        rw [Int.pow_succ]
        omega
      omega
    | xO p =>
      have h := ih p
      simp only [P_mod_two_p, Int.pow_succ]
      omega
    | xI p =>
      have h := ih p
      simp only [P_mod_two_p, Int.pow_succ]
      omega

/-- Floats.v `normalized_nan`, in the form used by both IEEE formats: an
    `n`-bit truncated payload is a valid NaN payload at precision `n + 1`.
    As in Coq, truncation may yield zero; `Pos.ofNat2 0 = 1`, which is valid. -/
theorem normalized_nan (p : Pos) (n : Nat) (hn : 0 < n) :
    Flocq.nan_pl (n + 1) (Pos.ofNat2 (P_mod_two_p p n).toNat) = true := by
  obtain ⟨h0, hlt⟩ := P_mod_two_p_range p n
  have hcast : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by
    rw [Int.natCast_pow]
    rfl
  simp only [Flocq.nan_pl, decide_eq_true_eq]
  by_cases hz : P_mod_two_p p n = 0
  · rw [hz]
    simp [Pos.ofNat2, Pos.digits2]
    change 1 < n + 1
    omega
  · have hpos : 0 < P_mod_two_p p n := by omega
    have hnatpos : 0 < (P_mod_two_p p n).toNat := by omega
    have hd : (Pos.ofNat2 (P_mod_two_p p n).toNat).digits2.toNat ≤ n :=
      Pos.digits2_le_iff.mpr (by
        rw [Pos.toNat_ofNat2 _ hnatpos]
        omega)
    omega

/-- Floats.v `quiet_nan_64_payload`: set the quiet bit (bit 51) and truncate to
    52 bits.  Coq's `Z.to_pos` is `Pos.ofNat2 ∘ Int.toNat` here (the argument
    has its bit 51 set, hence is positive). -/
def quiet_nan_64_payload (p : Pos) : Pos :=
  Pos.ofNat2 (P_mod_two_p (Pos.lor p (Pos.iterXO 51 .xH)) 52).toNat

/-- Floats.v `quiet_nan_64`, with its `nan_pl` obligation discharged by
    `normalized_nan`, as in CompCert. -/
def quiet_nan_64 (sp : Bool × Pos) : { x : Float // x.is_nan = true } :=
  ⟨.B754_nan sp.1 (quiet_nan_64_payload sp.2) (normalized_nan _ 52 (by decide)), rfl⟩

/-- Floats.v `quiet_nan_32_payload` (quiet bit 22, truncation to 23 bits). -/
def quiet_nan_32_payload (p : Pos) : Pos :=
  Pos.ofNat2 (P_mod_two_p (Pos.lor p (Pos.iterXO 22 .xH)) 23).toNat

/-- Floats.v `quiet_nan_32` (cf. `quiet_nan_64` above). -/
def quiet_nan_32 (sp : Bool × Pos) : { x : Float32' // x.is_nan = true } :=
  ⟨.B754_nan sp.1 (quiet_nan_32_payload sp.2) (normalized_nan _ 23 (by decide)), rfl⟩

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

/-- Floats.v `Float.of_to_bits`: `of_bits (to_bits f) = f`.  (In Coq this goes
    through `Int64.unsigned_repr` + `binary_float_of_bits_of_binary_float`;
    the `BitVec` bridge is inside `Flocq.b64_of_bits_of_b64`.) -/
theorem of_to_bits (f : Float) : of_bits (to_bits f) = f :=
  Flocq.b64_of_bits_of_b64 f

/-- Floats.v `Float.to_of_bits`: `to_bits (of_bits b) = b`.  (Coq:
    `bits_of_binary_float_of_bits` + `Int64.repr_unsigned`.) -/
theorem to_of_bits (b : Int64) : to_bits (of_bits b) = b :=
  Flocq.bits_of_b64_of_bits b

/-- Floats.v `Float.from_words`: construct a double from its high and low
    32-bit words. -/
def from_words (hi lo : Int32) : Float := of_bits (I64.ofwords hi lo)

/-- The concrete representation of `from_words hi lo` is precisely the
    concatenation assembled by `Int64.ofwords`. -/
theorem to_bits_from_words (hi lo : Int32) :
    to_bits (from_words hi lo) = I64.ofwords hi lo :=
  to_of_bits _

/-- Projecting the high word after `from_words` recovers the supplied high
    word. -/
@[simp] theorem hiword_to_bits_from_words (hi lo : Int32) :
    I64.hiword (to_bits (from_words hi lo)) = hi := by
  rw [to_bits_from_words, I64.hi_ofwords]

/-- Projecting the low word after `from_words` recovers the supplied low
    word. -/
@[simp] theorem loword_to_bits_from_words (hi lo : Int32) :
    I64.loword (to_bits (from_words hi lo)) = lo := by
  rw [to_bits_from_words, I64.lo_ofwords]

/-- Two `from_words` values are equal exactly when both constituent words are
    equal.  This makes the injectivity inherited from the concrete IEEE bit
    representation explicit at the `Float` API boundary. -/
theorem from_words_eq_iff {hi₁ lo₁ hi₂ lo₂ : Int32} :
    from_words hi₁ lo₁ = from_words hi₂ lo₂ ↔ hi₁ = hi₂ ∧ lo₁ = lo₂ := by
  constructor
  · intro h
    have hb := congrArg to_bits h
    constructor
    · have := congrArg I64.hiword hb
      simpa using this
    · have := congrArg I64.loword hb
      simpa using this
  · rintro ⟨rfl, rfl⟩
    rfl

/-- `Float.from_words` is injective in the pair of its arguments. -/
theorem from_words_injective : Function.Injective (fun p : Int32 × Int32 =>
    from_words p.1 p.2) := by
  intro x y h
  apply Prod.ext
  · exact (from_words_eq_iff.mp h).1
  · exact (from_words_eq_iff.mp h).2

/-- Splitting a double's bits and rebuilding it with `from_words` is an exact
    round trip, stated first for an arbitrary concrete representation. -/
theorem from_words_hiword_loword_bits (b : Int64) :
    from_words (I64.hiword b) (I64.loword b) = of_bits b := by
  unfold from_words
  rw [I64.ofwords_recompose]

/-- Splitting a double's bits and rebuilding it with `from_words` is an exact
    float round trip.  This is the float-level counterpart of
    `I64.ofwords_recompose`. -/
theorem from_words_hiword_loword (f : Float) :
    from_words (I64.hiword (to_bits f)) (I64.loword (to_bits f)) = f := by
  rw [from_words_hiword_loword_bits, of_to_bits]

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

/-! ### Arithmetic NaN policy — Floats.v `cons_pl`, `unop_nan`, `binop_nan`,
    `fma_nan_1`, `fma_nan` (instantiated with x86_64 `Archi.choose_nan_64`). -/

/-- Floats.v `Float.cons_pl`: prepend a float's NaN payload, if it is a NaN. -/
def cons_pl (x : Float) (l : List (Bool × Pos)) : List (Bool × Pos) :=
  match x with
  | .B754_nan s p _ => (s, p) :: l
  | _ => l

/-- Floats.v `Float.unop_nan`. -/
def unop_nan (x : Float) : { x : Float // x.is_nan = true } :=
  quiet_nan_64 (Archi.choose_nan_64 (cons_pl x []))

/-- Floats.v `Float.binop_nan`. -/
def binop_nan (x y : Float) : { x : Float // x.is_nan = true } :=
  quiet_nan_64 (Archi.choose_nan_64 (cons_pl x (cons_pl y [])))

/-- Floats.v `Float.fma_nan_1`: NaN payload selection for `fma`, examining the
    arguments in the architecture's order. -/
def fma_nan_1 (x y z : Float) : { x : Float // x.is_nan = true } :=
  let (a, b, c) := Archi.fma_order x y z
  quiet_nan_64 (Archi.choose_nan_64 (cons_pl a (cons_pl b (cons_pl c []))))

/-- Floats.v `Float.fma_nan`: as `fma_nan_1`, except that `fma 0 inf nan` may
    prefer the default NaN of the invalid multiplication (not on x86). -/
def fma_nan (x y z : Float) : { x : Float // x.is_nan = true } :=
  match x, y with
  | .B754_infinity _, .B754_zero _ | .B754_zero _, .B754_infinity _ =>
    if Archi.fma_invalid_mul_is_nan then
      quiet_nan_64 (Archi.choose_nan_64 (Archi.default_nan_64 :: cons_pl z []))
    else fma_nan_1 x y z
  | _, _ => fma_nan_1 x y z

/-! ### Arithmetic operations — Floats.v (all at `mode_NE`) -/

/-- Floats.v `Float.sqrt := Bsqrt 53 1024 unop_nan mode_NE`. -/
def sqrt : Float → Float := Bsqrt unop_nan .mode_NE

/-- Floats.v `Float.add := Bplus 53 1024 binop_nan mode_NE`. -/
def add : Float → Float → Float := Bplus binop_nan .mode_NE

/-- Floats.v `Float.sub := Bminus 53 1024 binop_nan mode_NE`. -/
def sub : Float → Float → Float := Bminus binop_nan .mode_NE

/-- Floats.v `Float.mul := Bmult 53 1024 binop_nan mode_NE`. -/
def mul : Float → Float → Float := Bmult binop_nan .mode_NE

/-- Floats.v `Float.div := Bdiv 53 1024 binop_nan mode_NE`. -/
def div : Float → Float → Float := Bdiv binop_nan .mode_NE

/-- Floats.v `Float.fma := Bfma 53 1024 fma_nan mode_NE` (`x * y + z`,
    single rounding). -/
def fma : Float → Float → Float → Float := Bfma fma_nan .mode_NE

/-! ### Conversions to/from integers — Floats.v via IEEE754_extra `BofZ`/`ZofB_range` -/

/-- Floats.v `Float.to_int := option_map Int.repr (ZofB_range f min_signed max_signed)`. -/
def to_int (f : Float) : Option Int32 :=
  (ZofB_range f I32.min_signed I32.max_signed).map I32.repr

/-- Floats.v `Float.to_intu`. -/
def to_intu (f : Float) : Option Int32 :=
  (ZofB_range f 0 I32.max_unsigned).map I32.repr

/-- Floats.v `Float.to_long`. -/
def to_long (f : Float) : Option Int64 :=
  (ZofB_range f I64.min_signed I64.max_signed).map I64.repr

/-- Floats.v `Float.to_longu`. -/
def to_longu (f : Float) : Option Int64 :=
  (ZofB_range f 0 I64.max_unsigned).map I64.repr

/-- Floats.v `Float.of_int := BofZ 53 1024 (Int.signed n)` (exact: 32-bit ints
    are representable in binary64). -/
def of_int (n : Int32) : Float := BofZ (I32.signed n)

/-- Floats.v `Float.of_intu`. -/
def of_intu (n : Int32) : Float := BofZ (I32.unsigned n)

/-- Floats.v `Float.of_long`. -/
def of_long (n : Int64) : Float := BofZ (I64.signed n)

/-- Floats.v `Float.of_longu`. -/
def of_longu (n : Int64) : Float := BofZ (I64.unsigned n)

/-! ### NaN payload policy for single ↔ double conversion — Floats.v
    `expand_nan_payload`/`expand_nan`/`of_single_nan` (the `to_single` direction
    is below, after the `Float32'` module, since it needs `Float32'.default_nan`). -/

/-- Floats.v `Float.expand_nan_payload := Pos.shiftl_nat p 29`. -/
def expand_nan_payload (p : Pos) : Pos := Pos.shiftl_nat p 29

/-- Left shifting a positive by `n` increases its binary digit count by `n`.
    This is the arithmetic core of CompCert's `expand_nan_proof`. -/
private theorem digits2_shiftl_nat (p : Pos) (n : Nat) :
    (p.shiftl_nat n).digits2.toNat = p.digits2.toNat + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Pos.shiftl_nat, Pos.digits2, Pos.toNat_succ]
    rw [ih]
    omega

/-- Floats.v `Float.expand_nan_proof`: widening a valid binary32 NaN payload
    by 29 bits produces a valid binary64 NaN payload. -/
theorem expand_nan_proof (p : Pos) (h : Flocq.nan_pl 24 p = true) :
    Flocq.nan_pl 53 (expand_nan_payload p) = true := by
  simp only [Flocq.nan_pl, decide_eq_true_eq] at h ⊢
  rw [expand_nan_payload, digits2_shiftl_nat]
  omega

/-- Floats.v `Float.expand_nan`, constructed directly from
    `expand_nan_proof`. -/
def expand_nan (s : Bool) (p : Pos) (h : Flocq.nan_pl 24 p = true) :
    { x : Float // x.is_nan = true } :=
  ⟨.B754_nan s (expand_nan_payload p) (expand_nan_proof p h), rfl⟩

/-- Floats.v `Float.of_single_nan`. -/
def of_single_nan (f : Float32') : { x : Float // x.is_nan = true } :=
  match f with
  | .B754_nan s p h =>
    if Archi.float_conversion_default_nan then default_nan
    else if Archi.float_of_single_preserves_sNaN then expand_nan s p h
    else quiet_nan_64 (s, expand_nan_payload p)
  | _ => default_nan

/-- Floats.v `Float.of_single := Bconv 24 128 53 1024 of_single_nan mode_NE`. -/
def of_single : Float32' → Float := Bconv of_single_nan .mode_NE

/-- Floats.v `Float.reduce_nan_payload`.  (The inner `quiet_nan_64_payload`
    guarantees bit 51 is set, so the 29-bit right shift stays positive.) -/
def reduce_nan_payload (p : Pos) : Pos :=
  Pos.shiftr_nat (quiet_nan_64_payload p) 29

-- TODO(flocq-strategy, Stage 2+): from_parsed (Bparse), exact_inverse
-- (Bexact_inverse) — see docs/flocq-strategy.md §1.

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

/-- Floats.v `Float32.of_to_bits`: `of_bits (to_bits f) = f`. -/
theorem of_to_bits (f : Float32') : of_bits (to_bits f) = f :=
  Flocq.b32_of_bits_of_b32 f

/-- Floats.v `Float32.to_of_bits`: `to_bits (of_bits b) = b`. -/
theorem to_of_bits (b : Int32) : to_bits (of_bits b) = b :=
  Flocq.bits_of_b32_of_bits b

/-- `Float32'.to_bits` is injective: equal encodings imply equal floats,
    including identical NaN signs and payloads. -/
theorem to_bits_injective : Function.Injective to_bits := by
  intro x y h
  rw [← of_to_bits x, ← of_to_bits y, h]

/-- Every 32-bit word is the concrete representation of a binary32 value. -/
theorem to_bits_surjective : Function.Surjective to_bits := by
  intro b
  exact ⟨of_bits b, to_of_bits b⟩

/-- The exact IEEE-754 binary32 representation is a bijection between
    `Float32'` values (including signed zeros and NaN payloads) and 32-bit
    words.  This packages CompCert's `of_to_bits`/`to_of_bits` laws. -/
theorem to_bits_bijective :
    Function.Injective to_bits ∧ Function.Surjective to_bits :=
  ⟨to_bits_injective, to_bits_surjective⟩

/-- `Float32'.of_bits` is injective. -/
theorem of_bits_injective : Function.Injective of_bits := by
  intro a b h
  have := congrArg to_bits h
  simpa only [to_of_bits] using this

/-- Equality of binary32 values is exactly equality of their concrete bit
    representations. -/
theorem to_bits_eq_iff {x y : Float32'} : to_bits x = to_bits y ↔ x = y := by
  constructor
  · intro h
    exact to_bits_injective h
  · exact congrArg to_bits

/-- Equality after decoding is exactly equality of the source bit patterns. -/
theorem of_bits_eq_iff {a b : Int32} : of_bits a = of_bits b ↔ a = b := by
  constructor
  · intro h
    exact of_bits_injective h
  · exact congrArg of_bits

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

/-! ### Arithmetic NaN policy — Floats.v `Float32.cons_pl` … `fma_nan`
    (instantiated with x86_64 `Archi.choose_nan_32`). -/

/-- Floats.v `Float32.cons_pl`. -/
def cons_pl (x : Float32') (l : List (Bool × Pos)) : List (Bool × Pos) :=
  match x with
  | .B754_nan s p _ => (s, p) :: l
  | _ => l

/-- Floats.v `Float32.unop_nan`. -/
def unop_nan (x : Float32') : { x : Float32' // x.is_nan = true } :=
  quiet_nan_32 (Archi.choose_nan_32 (cons_pl x []))

/-- Floats.v `Float32.binop_nan`. -/
def binop_nan (x y : Float32') : { x : Float32' // x.is_nan = true } :=
  quiet_nan_32 (Archi.choose_nan_32 (cons_pl x (cons_pl y [])))

/-- Floats.v `Float32.fma_nan_1`. -/
def fma_nan_1 (x y z : Float32') : { x : Float32' // x.is_nan = true } :=
  let (a, b, c) := Archi.fma_order x y z
  quiet_nan_32 (Archi.choose_nan_32 (cons_pl a (cons_pl b (cons_pl c []))))

/-- Floats.v `Float32.fma_nan`. -/
def fma_nan (x y z : Float32') : { x : Float32' // x.is_nan = true } :=
  match x, y with
  | .B754_infinity _, .B754_zero _ | .B754_zero _, .B754_infinity _ =>
    if Archi.fma_invalid_mul_is_nan then
      quiet_nan_32 (Archi.choose_nan_32 (Archi.default_nan_32 :: cons_pl z []))
    else fma_nan_1 x y z
  | _, _ => fma_nan_1 x y z

/-! ### Arithmetic operations — Floats.v (all at `mode_NE`) -/

/-- Floats.v `Float32.sqrt := Bsqrt 24 128 unop_nan mode_NE`. -/
def sqrt : Float32' → Float32' := Bsqrt unop_nan .mode_NE

/-- Floats.v `Float32.add := Bplus 24 128 binop_nan mode_NE`. -/
def add : Float32' → Float32' → Float32' := Bplus binop_nan .mode_NE

/-- Floats.v `Float32.sub := Bminus 24 128 binop_nan mode_NE`. -/
def sub : Float32' → Float32' → Float32' := Bminus binop_nan .mode_NE

/-- Floats.v `Float32.mul := Bmult 24 128 binop_nan mode_NE`. -/
def mul : Float32' → Float32' → Float32' := Bmult binop_nan .mode_NE

/-- Floats.v `Float32.div := Bdiv 24 128 binop_nan mode_NE`. -/
def div : Float32' → Float32' → Float32' := Bdiv binop_nan .mode_NE

/-- Floats.v `Float32.fma := Bfma 24 128 fma_nan mode_NE`. -/
def fma : Float32' → Float32' → Float32' → Float32' := Bfma fma_nan .mode_NE

/-! ### Conversions to/from integers — Floats.v `Float32.of_int` … `to_longu` -/

/-- Floats.v `Float32.to_int`. -/
def to_int (f : Float32') : Option Int32 :=
  (ZofB_range f I32.min_signed I32.max_signed).map I32.repr

/-- Floats.v `Float32.to_intu`. -/
def to_intu (f : Float32') : Option Int32 :=
  (ZofB_range f 0 I32.max_unsigned).map I32.repr

/-- Floats.v `Float32.to_long`. -/
def to_long (f : Float32') : Option Int64 :=
  (ZofB_range f I64.min_signed I64.max_signed).map I64.repr

/-- Floats.v `Float32.to_longu`. -/
def to_longu (f : Float32') : Option Int64 :=
  (ZofB_range f 0 I64.max_unsigned).map I64.repr

/-- Floats.v `Float32.of_int := BofZ 24 128 (Int.signed n)`. -/
def of_int (n : Int32) : Float32' := BofZ (I32.signed n)

/-- Floats.v `Float32.of_intu`. -/
def of_intu (n : Int32) : Float32' := BofZ (I32.unsigned n)

/-- Floats.v `Float32.of_long`. -/
def of_long (n : Int64) : Float32' := BofZ (I64.signed n)

/-- Floats.v `Float32.of_longu`. -/
def of_longu (n : Int64) : Float32' := BofZ (I64.unsigned n)

-- TODO(flocq-strategy, Stage 2+): Float32.from_parsed (Bparse), exact_inverse
-- (Bexact_inverse) — see docs/flocq-strategy.md §1.
-- NOTE: CompCert's Float32.of_long/of_longu round-to-odd equivalence lemmas
-- (`of_longu_double_round` etc., via `BofZ_round_odd`) are Stage-2 theorems;
-- the *definitions* above are already the faithful ones.

end Float32'

/-! ## Single ↔ double conversion — Floats.v `Float.to_single_nan`,
    `Float.to_single`, `Float32.of_double`, `Float32.to_double`.
    (Placed after both modules because `to_single_nan` needs
    `Float32'.default_nan`/`quiet_nan_32`; in Coq the quiet-NaN builders are
    top-level and the ordering issue does not arise.) -/

namespace Float

open Flocq BinaryFloat

/-- Floats.v `Float.to_single_nan`. -/
def to_single_nan (f : Float) : { x : Float32' // x.is_nan = true } :=
  match f with
  | .B754_nan s p _ =>
    if Archi.float_conversion_default_nan then Float32'.default_nan
    else quiet_nan_32 (s, reduce_nan_payload p)
  | _ => Float32'.default_nan

/-- Floats.v `Float.to_single := Bconv 53 1024 24 128 to_single_nan mode_NE`. -/
def to_single : Float → Float32' := Bconv to_single_nan .mode_NE

end Float

namespace Float32'

/-- Floats.v `Float32.of_double := Float.to_single`. -/
def of_double : Float → Float32' := Float.to_single

/-- Floats.v `Float32.to_double := Float.of_single`. -/
def to_double : Float32' → Float := Float.of_single

end Float32'

end LCC
