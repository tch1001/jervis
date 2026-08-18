/-
  LCC — Lean C Compiler
  Validation of the computable FP kernel (LCC/Flocq/Round.lean + LCC/Lib/Floats.lean)
  against known-good IEEE-754 results.

  NOT imported by LCC.lean (standalone; build with
  `lake env lean LCC/Flocq/Tests.lean` after `lake build LCC.Lib.Floats`).

  Every expected bit pattern below was generated on 2026-07-28 with Python 3.13
  (x86-64 hardware doubles + numpy float32 + math.fma), e.g.
    struct.unpack('<Q', struct.pack('<d', 0.1 + 0.2))[0]  ==  0x3FD3333333333334
  NaN-policy expectations (payload propagation, quieting, conversions) follow
  CompCert lib/Floats.v + x86_64/Archi.v: quiet bit = 2^51 (2^22 for single),
  `choose_nan` takes the first NaN payload in argument order, default NaN is
  `(sign=1, payload=2^51)` i.e. bits 0xFFF8000000000000 / 0xFFC00000.

  A failing `#guard` fails elaboration, so `lake env lean` on this file is the
  test run: it succeeds iff all checks pass.
-/

import LCC.Lib.Floats

namespace LCC

open Flocq

/-! ## Helpers: shorthand for bit-level construction -/

private def d (b : BitVec 64) : Float := Float.of_bits b
private def s (b : BitVec 32) : Float32' := Float32'.of_bits b

/-! ## Double-precision arithmetic -/

-- 1.5 + 2.25 = 3.75 (exact)
#guard Float.to_bits (Float.add (d 0x3FF8000000000000#64) (d 0x4002000000000000#64))
  = 0x400E000000000000#64
-- 0.1 + 0.2 (inexact, round up: the classic)
#guard Float.to_bits (Float.add (d 0x3FB999999999999A#64) (d 0x3FC999999999999A#64))
  = 0x3FD3333333333334#64
-- 1.5 - 2.25 = -0.75 (exact)
#guard Float.to_bits (Float.sub (d 0x3FF8000000000000#64) (d 0x4002000000000000#64))
  = 0xBFE8000000000000#64
-- 0.1 * 0.2
#guard Float.to_bits (Float.mul (d 0x3FB999999999999A#64) (d 0x3FC999999999999A#64))
  = 0x3F947AE147AE147C#64
-- 1.0 / 3.0
#guard Float.to_bits (Float.div (d 0x3FF0000000000000#64) (d 0x4008000000000000#64))
  = 0x3FD5555555555555#64
-- 0.1 / 0.2 = 0.5 (exact quotient of inexact operands)
#guard Float.to_bits (Float.div (d 0x3FB999999999999A#64) (d 0x3FC999999999999A#64))
  = 0x3FE0000000000000#64
-- sqrt 2.0
#guard Float.to_bits (Float.sqrt (d 0x4000000000000000#64)) = 0x3FF6A09E667F3BCD#64
-- sqrt 0.1
#guard Float.to_bits (Float.sqrt (d 0x3FB999999999999A#64)) = 0x3FD43D136248490F#64
-- sqrt 4.0 = 2.0 (exact)
#guard Float.to_bits (Float.sqrt (d 0x4010000000000000#64)) = 0x4000000000000000#64

/-! ## Subnormals, overflow, zeros -/

-- min_subnormal + min_subnormal (subnormal arithmetic is exact here)
#guard Float.to_bits (Float.add (d 0x0000000000000001#64) (d 0x0000000000000001#64))
  = 0x0000000000000002#64
-- max_finite + max_finite → +inf (mode_NE overflow)
#guard Float.to_bits (Float.add (d 0x7FEFFFFFFFFFFFFF#64) (d 0x7FEFFFFFFFFFFFFF#64))
  = 0x7FF0000000000000#64
-- 1.0 / 0.0 = +inf, -1.0 / 0.0 = -inf
#guard Float.to_bits (Float.div (d 0x3FF0000000000000#64) (d 0x0000000000000000#64))
  = 0x7FF0000000000000#64
#guard Float.to_bits (Float.div (d 0xBFF0000000000000#64) (d 0x0000000000000000#64))
  = 0xFFF0000000000000#64
-- -0.0 + 0.0 = +0.0 in round-to-nearest-even; -0.0 + -0.0 = -0.0
#guard Float.to_bits (Float.add (d 0x8000000000000000#64) (d 0x0000000000000000#64))
  = 0x0000000000000000#64
#guard Float.to_bits (Float.add (d 0x8000000000000000#64) (d 0x8000000000000000#64))
  = 0x8000000000000000#64
-- +0.0 - +0.0 = +0.0 in mode_NE
#guard Float.to_bits (Float.sub (d 0x0000000000000000#64) (d 0x0000000000000000#64))
  = 0x0000000000000000#64

/-! ## NaN generation and propagation (x86_64 policy) -/

-- 0.0 / 0.0 → default NaN (sign 1, payload 2^51)
#guard Float.to_bits (Float.div (d 0x0000000000000000#64) (d 0x0000000000000000#64))
  = 0xFFF8000000000000#64
-- 0.0 * inf → default NaN
#guard Float.to_bits (Float.mul (d 0x0000000000000000#64) (d 0x7FF0000000000000#64))
  = 0xFFF8000000000000#64
-- inf - inf → default NaN
#guard Float.to_bits (Float.sub (d 0x7FF0000000000000#64) (d 0x7FF0000000000000#64))
  = 0xFFF8000000000000#64
-- sqrt(-1.0) → default NaN
#guard Float.to_bits (Float.sqrt (d 0xBFF0000000000000#64)) = 0xFFF8000000000000#64
-- signaling NaN operand is quieted, payload preserved (first-NaN choice):
--   sNaN(payload 0x123) + 1.0 → qNaN(payload 0x123 | 2^51)
#guard Float.to_bits (Float.add (d 0x7FF0000000000123#64) (d 0x3FF0000000000000#64))
  = 0x7FF8000000000123#64
-- NaN in second operand: 1.0 + sNaN(sign 1, payload 0x123)
#guard Float.to_bits (Float.add (d 0x3FF0000000000000#64) (d 0xFFF0000000000123#64))
  = 0xFFF8000000000123#64
-- two NaNs: the first one wins
#guard Float.to_bits (Float.add (d 0x7FF8000000000001#64) (d 0xFFF8000000000002#64))
  = 0x7FF8000000000001#64

/-! ## Fused multiply-add -/

-- fma(2, 3, 1) = 7 (exact)
#guard Float.to_bits (Float.fma (d 0x4000000000000000#64) (d 0x4008000000000000#64)
    (d 0x3FF0000000000000#64)) = 0x401C000000000000#64
-- fma(0.1, 0.2, 0.3)
#guard Float.to_bits (Float.fma (d 0x3FB999999999999A#64) (d 0x3FC999999999999A#64)
    (d 0x3FD3333333333333#64)) = 0x3FD47AE147AE147B#64
-- single rounding is observable: fma(0.1, 10, -1) = 2^-54, while mul-then-add = 0
#guard Float.to_bits (Float.fma (d 0x3FB999999999999A#64) (d 0x4024000000000000#64)
    (d 0xBFF0000000000000#64)) = 0x3C90000000000000#64
#guard Float.to_bits (Float.add (Float.mul (d 0x3FB999999999999A#64)
    (d 0x4024000000000000#64)) (d 0xBFF0000000000000#64)) = 0x0000000000000000#64
-- no intermediate overflow: fma(max, 2, -max) = max
#guard Float.to_bits (Float.fma (d 0x7FEFFFFFFFFFFFFF#64) (d 0x4000000000000000#64)
    (d 0xFFEFFFFFFFFFFFFF#64)) = 0x7FEFFFFFFFFFFFFF#64
-- invalid multiplication inf * 0: x86 gives the default NaN (fma_invalid_mul_is_nan
-- is false and there is no NaN argument)
#guard Float.to_bits (Float.fma (d 0x7FF0000000000000#64) (d 0x0000000000000000#64)
    (d 0x3FF0000000000000#64)) = 0xFFF8000000000000#64

/-! ## Integer → float conversions (BofZ) -/

#guard Float.to_bits (Float.of_int (42#32)) = 0x4045000000000000#64
#guard Float.to_bits (Float.of_int (I32.repr (-7))) = 0xC01C000000000000#64
#guard Float.to_bits (Float.of_intu (0xFFFFFFFF#32)) = 0x41EFFFFFFFE00000#64
-- of_long(min_int64) and of_long(max_int64) (the latter rounds up to 2^63)
#guard Float.to_bits (Float.of_long (0x8000000000000000#64)) = 0xC3E0000000000000#64
#guard Float.to_bits (Float.of_long (0x7FFFFFFFFFFFFFFF#64)) = 0x43E0000000000000#64
-- of_longu(2^64 - 1) rounds up to 2^64
#guard Float.to_bits (Float.of_longu (0xFFFFFFFFFFFFFFFF#64)) = 0x43F0000000000000#64

/-! ## Float → integer conversions (ZofB_range, truncation toward zero) -/

#guard Float.to_int (d 0x400599999999999A#64) = some (2#32)          -- 2.7 → 2
#guard Float.to_int (d 0xC00599999999999A#64) = some (I32.repr (-2)) -- -2.7 → -2
#guard Float.to_int (d 0x41E0000000000000#64) = none                 -- 2^31 out of range
#guard Float.to_int (d 0x41E65A0BC0000000#64) = none                 -- 3e9 out of range
#guard Float.to_intu (d 0x41E65A0BC0000000#64) = some (0xB2D05E00#32) -- 3e9 unsigned ok
#guard Float.to_intu (d 0xBFECCCCCCCCCCCCD#64) = some (0#32)         -- -0.9 → 0
#guard Float.to_int (d 0x7FF8000000000000#64) = none                 -- NaN
#guard Float.to_int (d 0x7FF0000000000000#64) = none                 -- +inf
#guard Float.to_long (d 0x43E02207973F6440#64) = none                -- 9.3e18 > 2^63-1
#guard Float.to_long (d 0xC00599999999999A#64) = some (I64.repr (-2))
#guard Float.to_longu (d 0x43E0000000000000#64) = some (0x8000000000000000#64) -- 2^63
-- round-trips through of_int/of_long are exact
#guard Float.to_int (Float.of_int (42#32)) = some (42#32)
#guard Float.to_long (Float.of_long (I64.repr (-1234567890123))) =
  some (I64.repr (-1234567890123))

/-! ## Construction from 32-bit words -/

-- High word carries sign/exponent/top fraction; low word carries low fraction.
#guard Float.to_bits (Float.from_words 0x3FF80000#32 0x00000000#32) =
  0x3FF8000000000000#64 -- 1.5
#guard Float.to_bits (Float.from_words 0xBFE80000#32 0x00000000#32) =
  0xBFE8000000000000#64 -- -0.75
-- All bit patterns, including NaNs, are preserved exactly.
#guard Float.to_bits (Float.from_words 0x7FF80000#32 0x00000123#32) =
  0x7FF8000000000123#64

/-! ## Single ↔ double conversion (Bconv + x86 NaN policy) -/

-- to_single 0.1 (narrowing rounds)
#guard Float32'.to_bits (Float.to_single (d 0x3FB999999999999A#64)) = 0x3DCCCCCD#32
-- of_single (float32 0.1) widens exactly
#guard Float.to_bits (Float.of_single (s 0x3DCCCCCD#32)) = 0x3FB99999A0000000#64
-- Float32'.to_double is Float.of_single
#guard Float.to_bits (Float32'.to_double (s 0x3DCCCCCD#32)) = 0x3FB99999A0000000#64
-- max_double narrows to +inf
#guard Float32'.to_bits (Float.to_single (d 0x7FEFFFFFFFFFFFFF#64)) = 0x7F800000#32
-- NaN narrowing: quiet, then truncate the payload (keep its top 22 bits):
--   sNaN64(payload 0x123456789ABC) → qNaN32(payload ((0x123456789ABC|2^51)>>29)|2^22)
#guard Float32'.to_bits (Float.to_single (d 0x7FF0123456789ABC#64)) = 0x7FC091A2#32
-- NaN widening: shift payload left 29 bits, then quiet:
--   sNaN32(payload 0x12345) → qNaN64(payload (0x12345<<29)|2^51)
#guard Float.to_bits (Float.of_single (s 0x7F812345#32)) = 0x7FF82468A0000000#64

/-! ## Single-precision arithmetic -/

#guard Float32'.to_bits (Float32'.add (s 0x3FC00000#32) (s 0x40100000#32))
  = 0x40700000#32  -- 1.5f + 2.25f = 3.75f
#guard Float32'.to_bits (Float32'.add (s 0x3DCCCCCD#32) (s 0x3E4CCCCD#32))
  = 0x3E99999A#32  -- 0.1f + 0.2f
#guard Float32'.to_bits (Float32'.mul (s 0x3DCCCCCD#32) (s 0x3E4CCCCD#32))
  = 0x3CA3D70B#32  -- 0.1f * 0.2f
#guard Float32'.to_bits (Float32'.div (s 0x3F800000#32) (s 0x40400000#32))
  = 0x3EAAAAAB#32  -- 1f / 3f
#guard Float32'.to_bits (Float32'.sqrt (s 0x40000000#32)) = 0x3FB504F3#32
#guard Float32'.to_bits (Float32'.add (s 0x7F7FFFFF#32) (s 0x7F7FFFFF#32))
  = 0x7F800000#32  -- overflow → +inf
#guard Float32'.to_bits (Float32'.add (s 0x00000001#32) (s 0x00000001#32))
  = 0x00000002#32  -- subnormal
#guard Float32'.to_bits (Float32'.div (s 0x00000000#32) (s 0x00000000#32))
  = 0xFFC00000#32  -- 0/0 → default NaN (sign 1, payload 2^22)
#guard Float32'.to_bits (Float32'.fma (s 0x3DCCCCCD#32) (s 0x3E4CCCCD#32)
    (s 0x3E99999A#32)) = 0x3EA3D70B#32  -- fma(0.1f, 0.2f, 0.3f)
#guard Float32'.to_bits (Float32'.of_int (42#32)) = 0x42280000#32
#guard Float32'.to_bits (Float32'.of_int (I32.repr (-7))) = 0xC0E00000#32
#guard Float32'.to_bits (Float32'.of_intu (0xFFFFFFFF#32)) = 0x4F800000#32
#guard Float32'.to_int (s 0x402CCCCD#32) = some (2#32)  -- 2.7f → 2

/-! ## Rounding-mode coverage beyond mode_NE (SF-level `binary_normalize`):
    2^53 + 1 is the first integer not representable in binary64. -/

-- mode_NE: tie → even mantissa 2^52, exponent 1 (value 2^53)
#guard Flocq.binary_normalize 53 1024 .mode_NE (2 ^ 53 + 1) 0 false
  = .S754_finite false (Pos.ofNat2 (2 ^ 52)) 1
-- mode_ZR truncates, mode_DN on a positive value also truncates
#guard Flocq.binary_normalize 53 1024 .mode_ZR (2 ^ 53 + 1) 0 false
  = .S754_finite false (Pos.ofNat2 (2 ^ 52)) 1
#guard Flocq.binary_normalize 53 1024 .mode_DN (2 ^ 53 + 1) 0 false
  = .S754_finite false (Pos.ofNat2 (2 ^ 52)) 1
-- mode_UP rounds a positive value away: 2^53 + 2 = (2^52 + 1)·2
#guard Flocq.binary_normalize 53 1024 .mode_UP (2 ^ 53 + 1) 0 false
  = .S754_finite false (Pos.ofNat2 (2 ^ 52 + 1)) 1
-- mode_NA rounds the tie away from zero
#guard Flocq.binary_normalize 53 1024 .mode_NA (2 ^ 53 + 1) 0 false
  = .S754_finite false (Pos.ofNat2 (2 ^ 52 + 1)) 1
-- negative counterparts: mode_DN now rounds away, mode_UP truncates
#guard Flocq.binary_normalize 53 1024 .mode_DN (-(2 ^ 53 + 1)) 0 false
  = .S754_finite true (Pos.ofNat2 (2 ^ 52 + 1)) 1
#guard Flocq.binary_normalize 53 1024 .mode_UP (-(2 ^ 53 + 1)) 0 false
  = .S754_finite true (Pos.ofNat2 (2 ^ 52)) 1

end LCC
