/-
  LCC — Lean C Compiler
  Port of Flocq's IEEE-754 bit-level encoding: /home/degen2/lcc/flocq/IEEE754/Bits.v.

  Generic (mw, ew) encoder/decoder between `Int` bit patterns and
  `BinaryFloat (mw+1) (2^(ew-1))`, plus the binary32/binary64 specializations.

  Deviations from Coq (noted per definition):
  - `join_bits` uses multiplication where Coq uses `Z.shiftl` (equal for `0 ≤ mw`
    by Coq's `Z.shiftl_mul_pow2`, the very first rewrite of Flocq's own proofs).
  - Lean `%`/`/` on `Int` are `emod`/`ediv`; Coq `Z.modulo`/`Z.div` are floor
    division. Both agree for the positive divisors (`2^mw`, `2^ew`) used here.
  - The specializations `bits_of_b32`/… operate on `BitVec 32`/`BitVec 64`
    instead of `Z`, since LCC uses `BitVec` throughout (CompCert immediately
    wraps them in `Int64.repr`/`Int64.unsigned` anyway, lib/Floats.v `to_bits`).
  - `binary_float_of_bits` re-checks `valid_binary` at runtime instead of
    carrying Flocq's `binary_float_of_bits_aux_correct` proof; the fallback
    branch is unreachable (TODO below).
-/

import LCC.Flocq.Binary

namespace LCC

namespace Pos

/-- Conversion `Nat → Pos` by binary decomposition (logarithmic, unlike the
    unary `Pos.ofNat` in Positive.lean — needed here because decoded mantissas
    are up to 2^52). Sends `0` to `1`, like Coq's positives conventions;
    the decoder only applies it to positive numbers. -/
def ofNat2 (n : Nat) : Pos :=
  if h : n ≤ 1 then .xH
  else if n % 2 = 0 then .xO (ofNat2 (n / 2)) else .xI (ofNat2 (n / 2))
  decreasing_by all_goals omega

end Pos

namespace Flocq

/-! ## Generic joining/splitting of sign, mantissa and exponent fields
    Coq: `Bits.join_bits`, `Bits.split_bits`. `mw`/`ew` are the widths of the
    mantissa and exponent fields. -/

/-- Coq `Bits.join_bits`: `Z.shiftl ((if s then 2^ew else 0) + e) mw + m`,
    with the shift written as a multiplication. -/
def join_bits (mw ew : Nat) (s : Bool) (m e : Int) : Int :=
  ((if s then (2 : Int) ^ ew else 0) + e) * (2 : Int) ^ mw + m

/-- Coq `Bits.split_bits`: recover `(sign, mantissa field, exponent field)`. -/
def split_bits (mw ew : Nat) (x : Int) : Bool × Int × Int :=
  let mm : Int := (2 : Int) ^ mw
  let em : Int := (2 : Int) ^ ew
  (decide (mm * em ≤ x), x % mm, (x / mm) % em)

/-! ## Encoding — Coq `Bits.bits_of_binary_float` -/

/-- Coq `Bits.bits_of_binary_float`. The format has `prec = mw + 1` and
    `emax = 2^(ew-1)`. Subnormals are recognized by `mantissa < 2^mw`. -/
def bits_of_binary_float (mw ew : Nat) :
    BinaryFloat (mw + 1) (2 ^ (ew - 1)) → Int
  | .B754_zero sx => join_bits mw ew sx 0 0
  | .B754_infinity sx => join_bits mw ew sx 0 ((2 : Int) ^ ew - 1)
  | .B754_nan sx plx _ => join_bits mw ew sx (plx.toNat : Int) ((2 : Int) ^ ew - 1)
  | .B754_finite sx mx ex _ =>
      let m : Int := (mx.toNat : Int) - (2 : Int) ^ mw
      if 0 ≤ m then
        join_bits mw ew sx m (ex - emin (mw + 1) (2 ^ (ew - 1)) + 1)
      else
        join_bits mw ew sx (mx.toNat : Int) 0

/-! ## Decoding — Coq `Bits.binary_float_of_bits_aux` / `binary_float_of_bits` -/

/-- Coq `Bits.binary_float_of_bits_aux`. Coq discriminates `Z` constructors
    (`Z0`/`Zpos`/`Zneg`); here the sign tests are explicit and the `Zneg`
    branches are the same unreachable dummy NaN as in Coq. -/
def binary_float_of_bits_aux (mw ew : Nat) (x : Int) : FullFloat :=
  match split_bits mw ew x with
  | (sx, mx, ex) =>
    if ex = 0 then
      if mx = 0 then .F754_zero sx
      else if 0 < mx then
        -- subnormal
        .F754_finite sx (Pos.ofNat2 mx.toNat) (emin (mw + 1) (2 ^ (ew - 1)))
      else .F754_nan false .xH  -- dummy (Coq `Zneg` case; `mx` is a `mod`, never negative)
    else if ex = (2 : Int) ^ ew - 1 then
      if mx = 0 then .F754_infinity sx
      else if 0 < mx then .F754_nan sx (Pos.ofNat2 mx.toNat)
      else .F754_nan false .xH  -- dummy
    else
      if 0 < mx + (2 : Int) ^ mw then
        -- normal: prepend the implicit leading 1 bit
        .F754_finite sx (Pos.ofNat2 (mx + (2 : Int) ^ mw).toNat)
          (ex + emin (mw + 1) (2 ^ (ew - 1)) - 1)
      else .F754_nan false .xH  -- dummy

/-- Coq `Bits.binary_float_of_bits` = `FF2B _ (binary_float_of_bits_aux_correct x)`.

    Deviation: Flocq proves once and for all that the aux decoder always yields
    a valid `full_float` (`binary_float_of_bits_aux_correct`); we instead check
    the decidable `valid_binary` at runtime, with an unreachable `+0.0` fallback. -/
-- TODO(flocq-strategy §2): prove `binary_float_of_bits_aux_correct`
-- (Flocq IEEE754/Bits.v) — needs `digits2`-vs-`2^k` bounds (Flocq
-- `Zdigits_le_Zpower`) and `Pos.ofNat2`/`Pos.toNat` round-trip lemmas — then
-- replace the fallback by `FF2B _ (binary_float_of_bits_aux_correct …)`.
def binary_float_of_bits (mw ew : Nat) (x : Int) : BinaryFloat (mw + 1) (2 ^ (ew - 1)) :=
  if h : valid_binary (mw + 1) (2 ^ (ew - 1)) (binary_float_of_bits_aux mw ew x) = true then
    FF2B _ h
  else
    .B754_zero false  -- unreachable for all inputs once the TODO above is proved

-- TODO(flocq-strategy §2): round-trip theorems, Flocq IEEE754/Bits.v:
--   `binary_float_of_bits_of_binary_float :
--      ∀ x, binary_float_of_bits mw ew (bits_of_binary_float mw ew x) = x`
--   `bits_of_binary_float_of_bits :
--      ∀ x, 0 ≤ x < 2^(mw+ew+1) → bits_of_binary_float mw ew (binary_float_of_bits mw ew x) = x`
--   `split_join_bits`, `join_split_bits`, `bits_of_binary_float_range`.
-- These are pure integer arithmetic (no reals) but need the div/mod and digit
-- lemmas above; FloatSpec's finished IEEE754/Bits.lean (Apache-2.0) is a good crib.

/-! ## Specializations — Coq `Bits.bits_of_b32` / `b32_of_bits` / `bits_of_b64` /
    `b64_of_bits`. Deviation: these operate on `BitVec 32`/`BitVec 64` (LCC's
    machine-integer type) rather than `Z`; `BitVec.ofInt` plays the role of
    CompCert's `Int64.repr` and `.toNat` that of `Int64.unsigned`. -/

/-- Coq `Bits.bits_of_b32`. -/
def bits_of_b32 (f : Binary32) : BitVec 32 :=
  BitVec.ofInt 32 (bits_of_binary_float 23 8 f)

/-- Coq `Bits.b32_of_bits`. -/
def b32_of_bits (b : BitVec 32) : Binary32 :=
  binary_float_of_bits 23 8 (b.toNat : Int)

/-- Coq `Bits.bits_of_b64`. -/
def bits_of_b64 (f : Binary64) : BitVec 64 :=
  BitVec.ofInt 64 (bits_of_binary_float 52 11 f)

/-- Coq `Bits.b64_of_bits`. -/
def b64_of_bits (b : BitVec 64) : Binary64 :=
  binary_float_of_bits 52 11 (b.toNat : Int)

end Flocq

end LCC
