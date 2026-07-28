/-
  LCC — Lean C Compiler
  Port of Flocq's IEEE-754 bit-level encoding: /home/degen2/lcc/flocq/IEEE754/Bits.v.

  Generic (mw, ew) encoder/decoder between `Int` bit patterns and
  `BinaryFloat (mw+1) (2^(ew-1))`, plus the binary32/binary64 specializations,
  with the full round-trip proofs (`split_join_bits`, `join_split_bits`,
  `bits_of_binary_float_range`, `binary_float_of_bits_aux_correct`,
  `binary_float_of_bits_of_binary_float`, `bits_of_binary_float_of_bits`).

  Deviations from Coq (noted per definition):
  - `join_bits` uses multiplication where Coq uses `Z.shiftl` (equal for `0 ≤ mw`
    by Coq's `Z.shiftl_mul_pow2`, the very first rewrite of Flocq's own proofs).
  - Lean `%`/`/` on `Int` are `emod`/`ediv`; Coq `Z.modulo`/`Z.div` are floor
    division. Both agree for the positive divisors (`2^mw`, `2^ew`) used here.
  - The specializations `bits_of_b32`/… operate on `BitVec 32`/`BitVec 64`
    instead of `Z`, since LCC uses `BitVec` throughout (CompCert immediately
    wraps them in `Int64.repr`/`Int64.unsigned` anyway, lib/Floats.v `to_bits`).
  - `binary_float_of_bits` carries Flocq's section hypotheses `0 < mw`,
    `0 < ew`, `prec < emax` as explicit arguments (Coq: `Hmw`/`Hew`/`Hmax`)
    and is defined, exactly like Flocq, as
    `FF2B _ (binary_float_of_bits_aux_correct x)` — computable, since the
    proof argument is erased.
  - Where Flocq argues through reals (`bounded_canonical_lt_emax`, `mag`),
    LCC's `bounded` is purely arithmetic, so everything here reduces to
    `digits2`-vs-`2^k` bounds and div/mod recombination (`omega`).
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

/-- `ofNat2` is a right inverse of `toNat` on positive naturals
    (Coq `Z2Pos.id`, specialized to the binary decomposition used here). -/
theorem toNat_ofNat2 : ∀ n : Nat, 0 < n → (ofNat2 n).toNat = n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    unfold ofNat2
    split
    · next h =>
      have hn1 : n = 1 := by omega
      subst hn1; rfl
    · next h =>
      split
      · next heven =>
        simp only [toNat]
        rw [ih (n / 2) (by omega) (by omega)]
        omega
      · next hodd =>
        simp only [toNat]
        rw [ih (n / 2) (by omega) (by omega)]
        omega

/-- `ofNat2` is a left inverse of `toNat` (Coq `Pos2Z.id` composed with the
    positivity of `toNat`). -/
theorem ofNat2_toNat : ∀ p : Pos, ofNat2 p.toNat = p := by
  intro p
  induction p with
  | xH => unfold ofNat2; rfl
  | xO p ih =>
    have hp := toNat_pos p
    show ofNat2 (2 * p.toNat) = _
    unfold ofNat2
    rw [dif_neg (by omega), if_pos (by omega)]
    rw [show 2 * p.toNat / 2 = p.toNat by omega, ih]
  | xI p ih =>
    have hp := toNat_pos p
    show ofNat2 (2 * p.toNat + 1) = _
    unfold ofNat2
    rw [dif_neg (by omega), if_neg (by omega)]
    rw [show (2 * p.toNat + 1) / 2 = p.toNat by omega, ih]

/-- The two-sided digit bound behind Flocq `Digits.Zdigits_correct`
    (specialized to radix 2 and positives, in a subtraction-free formulation):
    `2^(digits2 p - 1) ≤ p < 2^(digits2 p)`, the lower bound stated as
    `2^(digits2 p) ≤ 2*p`. -/
theorem digits2_spec (p : Pos) :
    2 ^ p.digits2.toNat ≤ 2 * p.toNat ∧ p.toNat < 2 ^ p.digits2.toNat := by
  induction p with
  | xH => exact ⟨by decide, by decide⟩
  | xO p ih => simp only [digits2, toNat, toNat_succ]; omega
  | xI p ih => simp only [digits2, toNat, toNat_succ]; omega

/-- Flocq `Digits.Zdigits_le_Zpower` + `Digits.Zpower_gt_Zdigits`, as an iff:
    a positive fits in `k` bits exactly when its digit count is at most `k`. -/
theorem digits2_le_iff {p : Pos} {k : Nat} :
    p.digits2.toNat ≤ k ↔ p.toNat < 2 ^ k := by
  obtain ⟨h1, h2⟩ := digits2_spec p
  constructor
  · intro h
    have := Nat.pow_le_pow_right (n := 2) (by decide) h
    omega
  · intro h
    cases Nat.lt_or_ge k p.digits2.toNat with
    | inl hk =>
      have hk' : k + 1 ≤ p.digits2.toNat := hk
      have := Nat.pow_le_pow_right (n := 2) (by decide) hk'
      omega
    | inr hk => exact hk

/-- Digit count of a positive in `[2^k, 2^(k+1))` is exactly `k+1`
    (uniqueness direction of Flocq `Digits.Zdigits_unique`). -/
theorem digits2_eq {p : Pos} {k : Nat}
    (h1 : 2 ^ k ≤ p.toNat) (h2 : p.toNat < 2 ^ (k + 1)) :
    p.digits2.toNat = k + 1 := by
  have ha : p.digits2.toNat ≤ k + 1 := digits2_le_iff.mpr h2
  have hb : ¬p.digits2.toNat ≤ k := fun h => by
    have := digits2_le_iff.mp h; omega
  omega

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

/-! ### Arithmetic scaffolding (no Coq counterparts; Flocq gets these from
    `Zaux`/stdlib `lia`) -/

private theorem two_pow_pos (n : Nat) : (0 : Int) < 2 ^ n :=
  Int.pow_pos (by decide)

/-- Cast bridge `((2^n : Nat) : Int) = (2 : Int)^n` (Coq works in `Z` only, so
    no counterpart). -/
private theorem natCast_two_pow (n : Nat) : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by
  rw [Int.natCast_pow]; rfl

/-- `2^ew = 2 * 2^(ew-1)` over `Int`, for `0 < ew` (Coq: `Zpower_exp` after
    `ew = 1 + (ew - 1)`). -/
private theorem two_pow_pred {ew : Nat} (h : 0 < ew) :
    (2 : Int) ^ ew = 2 * 2 ^ (ew - 1) := by
  have h2 : (2 : Int) ^ (ew - 1 + 1) = 2 * 2 ^ (ew - 1) := by
    rw [Int.pow_succ, Int.mul_comm]
  rwa [Nat.sub_add_cancel h] at h2

/-- `2^(mw+ew+1) = 2^ew * 2 * 2^mw` over `Int` (Coq: `Zpower_exp`). -/
private theorem two_pow_split (mw ew : Nat) :
    (2 : Int) ^ (mw + ew + 1) = 2 ^ ew * 2 * 2 ^ mw := by
  rw [Int.pow_succ, Int.pow_add, Int.mul_comm ((2 : Int) ^ mw) ((2 : Int) ^ ew),
    Int.mul_right_comm]

/-! ### Split/join round trips — Coq `Bits.split_join_bits`,
    `Bits.join_split_bits`, `Bits.join_bits_range` -/

/-- Coq `Bits.split_join_bits`. -/
theorem split_join_bits (mw ew : Nat) (s : Bool) (m e : Int)
    (hm : 0 ≤ m ∧ m < 2 ^ mw) (he : 0 ≤ e ∧ e < 2 ^ ew) :
    split_bits mw ew (join_bits mw ew s m e) = (s, m, e) := by
  obtain ⟨hm0, hm1⟩ := hm
  obtain ⟨he0, he1⟩ := he
  have hM := two_pow_pos mw
  have hE := two_pow_pos ew
  simp only [split_bits, join_bits]
  -- the mantissa and exponent fields of `S * 2^mw + m`, for any `S`
  have key1 : ∀ S : Int, (S * 2 ^ mw + m) % 2 ^ mw = m := fun S => by
    rw [Int.add_comm, Int.mul_comm, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt hm0 hm1]
  have key2 : ∀ S : Int, (S * 2 ^ mw + m) / 2 ^ mw = S := fun S => by
    rw [Int.add_comm, Int.mul_comm, Int.add_mul_ediv_left _ _ (by omega),
      Int.ediv_eq_zero_of_lt hm0 hm1, Int.zero_add]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · -- sign bit: `2^mw * 2^ew ≤ join_bits s m e` iff `s`
    show decide ((2 : Int) ^ mw * 2 ^ ew ≤
      ((if s = true then (2 : Int) ^ ew else 0) + e) * 2 ^ mw + m) = s
    cases s
    · rw [if_neg Bool.false_ne_true, decide_eq_false_iff_not, Int.not_le,
        Int.zero_add]
      have h1 : (e + 1) * 2 ^ mw ≤ 2 ^ ew * 2 ^ mw :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h2 : (e + 1) * 2 ^ mw = e * 2 ^ mw + 1 * 2 ^ mw := Int.add_mul e 1 _
      have h3 : (2 : Int) ^ mw * 2 ^ ew = 2 ^ ew * 2 ^ mw := Int.mul_comm _ _
      omega
    · rw [if_pos rfl, decide_eq_true_eq]
      have h1 : (2 : Int) ^ ew * 2 ^ mw ≤ ((2 : Int) ^ ew + e) * 2 ^ mw :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h3 : (2 : Int) ^ mw * 2 ^ ew = 2 ^ ew * 2 ^ mw := Int.mul_comm _ _
      omega
  · exact key1 _
  · -- exponent field
    show (((if s = true then (2 : Int) ^ ew else 0) + e) * 2 ^ mw + m) /
        2 ^ mw % 2 ^ ew = e
    rw [key2]
    cases s
    · rw [if_neg Bool.false_ne_true, Int.zero_add, Int.emod_eq_of_lt he0 he1]
    · rw [if_pos rfl, Int.add_comm, Int.add_emod_right,
        Int.emod_eq_of_lt he0 he1]

/-- Coq `Bits.join_bits_range`. -/
theorem join_bits_range {mw ew : Nat} (s : Bool) {m e : Int}
    (hm : 0 ≤ m ∧ m < 2 ^ mw) (he : 0 ≤ e ∧ e < 2 ^ ew) :
    0 ≤ join_bits mw ew s m e ∧ join_bits mw ew s m e < 2 ^ (mw + ew + 1) := by
  obtain ⟨hm0, hm1⟩ := hm
  obtain ⟨he0, he1⟩ := he
  have hM := two_pow_pos mw
  have hE := two_pow_pos ew
  have hpow := two_pow_split mw ew
  unfold join_bits
  have hif : 0 ≤ (if s = true then (2 : Int) ^ ew else 0) ∧
      (if s = true then (2 : Int) ^ ew else 0) ≤ 2 ^ ew := by
    cases s
    · rw [if_neg Bool.false_ne_true]; omega
    · rw [if_pos rfl]; omega
  generalize hS : (if s = true then (2 : Int) ^ ew else 0) = S0 at hif ⊢
  have h1 : 0 ≤ (S0 + e) * 2 ^ mw := Int.mul_nonneg (by omega) (by omega)
  have h2 : (S0 + e + 1) * 2 ^ mw ≤ 2 ^ ew * 2 * 2 ^ mw :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have h3 : (S0 + e + 1) * 2 ^ mw = (S0 + e) * 2 ^ mw + 1 * 2 ^ mw :=
    Int.add_mul _ 1 _
  omega

/-- Coq `Bits.join_split_bits` (with `split_bits` inlined into the statement,
    so it can be applied by rewriting). -/
theorem join_split_bits (mw ew : Nat) (x : Int)
    (hx : 0 ≤ x ∧ x < 2 ^ (mw + ew + 1)) :
    join_bits mw ew (decide ((2 : Int) ^ mw * 2 ^ ew ≤ x))
      (x % 2 ^ mw) (x / 2 ^ mw % 2 ^ ew) = x := by
  obtain ⟨hx0, hx1⟩ := hx
  have hM := two_pow_pos mw
  have hE := two_pow_pos ew
  have hr0 : 0 ≤ x % 2 ^ mw := Int.emod_nonneg x (by omega)
  have hr1 : x % 2 ^ mw < 2 ^ mw := Int.emod_lt_of_pos x hM
  have hq0 : 0 ≤ x / 2 ^ mw := Int.ediv_nonneg hx0 (by omega)
  have hq2 : x / 2 ^ mw < 2 ^ ew * 2 := by
    rw [Int.ediv_lt_iff_lt_mul hM]
    have hpow := two_pow_split mw ew
    omega
  have hx_eq : 2 ^ mw * (x / 2 ^ mw) + x % 2 ^ mw = x := by
    rw [Int.emod_def, Int.add_comm, Int.sub_add_cancel]
  have hsign : ((2 : Int) ^ mw * 2 ^ ew ≤ x) ↔ 2 ^ ew ≤ x / 2 ^ mw := by
    rw [Int.le_ediv_iff_mul_le hM, Int.mul_comm]
  unfold join_bits
  by_cases hcase : (2 : Int) ^ ew ≤ x / 2 ^ mw
  · rw [decide_eq_true (hsign.mpr hcase), if_pos rfl]
    have hqE : x / 2 ^ mw / 2 ^ ew = 1 ∧
        x / 2 ^ mw % 2 ^ ew = x / 2 ^ mw - 2 ^ ew :=
      (Int.ediv_emod_unique hE).mpr ⟨by omega, by omega, by omega⟩
    rw [hqE.2]
    have h6 : (2 : Int) ^ ew + (x / 2 ^ mw - 2 ^ ew) = x / 2 ^ mw := by omega
    rw [h6, Int.mul_comm]
    exact hx_eq
  · rw [decide_eq_false (fun h => hcase (hsign.mp h)), if_neg Bool.false_ne_true]
    rw [Int.emod_eq_of_lt hq0 (by omega), Int.zero_add, Int.mul_comm]
    exact hx_eq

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

/-- The `emin` of the `(mw, ew)` format, unfolded (bridge for `omega`). -/
private theorem emin_eq (mw ew : Nat) :
    emin (mw + 1) (2 ^ (ew - 1)) =
      3 - ((2 ^ (ew - 1) : Nat) : Int) - ((mw + 1 : Nat) : Int) := rfl

/-- Unpack Coq `SpecFloat.bounded` into its two arithmetic facts
    (Flocq inlines this via `andb_prop` + `Zeq_bool_eq`). -/
private theorem bounded_facts {mw ew : Nat} {mx : Pos} {ex : Int}
    (hb : bounded (mw + 1) (2 ^ (ew - 1)) mx ex = true) :
    max ((mx.digits2.toNat : Int) + ex - ((mw + 1 : Nat) : Int))
        (emin (mw + 1) (2 ^ (ew - 1))) = ex ∧
    ex ≤ ((2 ^ (ew - 1) : Nat) : Int) - ((mw + 1 : Nat) : Int) := by
  simp only [bounded, canonical_mantissa, fexp, Bool.and_eq_true,
    decide_eq_true_eq] at hb
  exact hb

/-- The mantissa of a bounded float has at most `prec = mw + 1` digits
    (Flocq derives it inside each proof from `canonical_mantissa`). -/
private theorem bounded_digits_le {mw ew : Nat} {mx : Pos} {ex : Int}
    (hb : bounded (mw + 1) (2 ^ (ew - 1)) mx ex = true) :
    mx.digits2.toNat ≤ mw + 1 := by
  have h := (bounded_facts hb).1
  omega

/-- Coq `Bits.bits_of_binary_float_range`:
    `0 ≤ bits_of_binary_float x < 2^(mw+ew+1)`.  (Flocq's section hypothesis
    `Hmw : 0 < mw` is kept for interface fidelity but not needed here.) -/
theorem bits_of_binary_float_range (mw ew : Nat) (_hmw : 0 < mw) (hew : 0 < ew)
    (x : BinaryFloat (mw + 1) (2 ^ (ew - 1))) :
    0 ≤ bits_of_binary_float mw ew x ∧
    bits_of_binary_float mw ew x < 2 ^ (mw + ew + 1) := by
  have hM := two_pow_pos mw
  have hE := two_pow_pos ew
  cases x with
  | B754_zero s =>
    exact join_bits_range s ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  | B754_infinity s =>
    exact join_bits_range s ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  | B754_nan s pl hpl =>
    simp only [bits_of_binary_float]
    have hd : pl.digits2.toNat < mw + 1 := by
      simpa [nan_pl] using hpl
    have hlt : pl.toNat < 2 ^ mw := Pos.digits2_le_iff.mp (by omega)
    have hc := natCast_two_pow mw
    exact join_bits_range s ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  | B754_finite s mx ex hb =>
    obtain ⟨hcan, hle⟩ := bounded_facts hb
    have hdig := bounded_digits_le hb
    have hmlt : mx.toNat < 2 ^ (mw + 1) := Pos.digits2_le_iff.mp hdig
    have hcm := natCast_two_pow mw
    have hcm1 := natCast_two_pow (mw + 1)
    have hce := natCast_two_pow (ew - 1)
    have h2ew := two_pow_pred hew
    have hem := emin_eq mw ew
    simp only [bits_of_binary_float]
    split
    · exact join_bits_range s ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · exact join_bits_range s ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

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

/-- Coq `Bits.binary_float_of_bits_aux_correct`: the aux decoder always
    produces a valid `full_float`.  Flocq argues via reals
    (`bounded_canonical_lt_emax`, `mag`); the LCC `bounded` predicate is purely
    arithmetic, so the proof reduces to the `digits2` bounds. -/
theorem binary_float_of_bits_aux_correct (mw ew : Nat)
    (hmw : 0 < mw) (hew : 0 < ew) (hmax : mw + 1 < 2 ^ (ew - 1)) (x : Int) :
    valid_binary (mw + 1) (2 ^ (ew - 1)) (binary_float_of_bits_aux mw ew x) = true := by
  have hM := two_pow_pos mw
  have hE := two_pow_pos ew
  have hcm := natCast_two_pow mw
  have hcm1 := natCast_two_pow (mw + 1)
  have hce := natCast_two_pow (ew - 1)
  have h2ew := two_pow_pred hew
  have hem := emin_eq mw ew
  have hmaxc : ((mw : Int) + 1) < ((2 ^ (ew - 1) : Nat) : Int) := by
    have := Int.ofNat_lt.mpr hmax; omega
  simp only [binary_float_of_bits_aux, split_bits]
  have hm0 : 0 ≤ x % 2 ^ mw := Int.emod_nonneg x (by omega)
  have hm1 : x % 2 ^ mw < 2 ^ mw := Int.emod_lt_of_pos x hM
  have he0 : 0 ≤ x / 2 ^ mw % 2 ^ ew := Int.emod_nonneg _ (by omega)
  have he1 : x / 2 ^ mw % 2 ^ ew < 2 ^ ew := Int.emod_lt_of_pos _ hE
  split
  · -- exponent field = 0: zero or subnormal
    split
    · rfl
    · split
      · -- subnormal: `bounded (ofNat2 mx.toNat) emin`
        next hmx0 hmxpos =>
        have htn : (Pos.ofNat2 (x % 2 ^ mw).toNat).toNat = (x % 2 ^ mw).toNat :=
          Pos.toNat_ofNat2 _ (by omega)
        have hd : (Pos.ofNat2 (x % 2 ^ mw).toNat).digits2.toNat ≤ mw :=
          Pos.digits2_le_iff.mpr (by omega)
        simp only [valid_binary, bounded, canonical_mantissa, fexp,
          Bool.and_eq_true, decide_eq_true_eq]
        omega
      · -- dummy NaN (unreachable): `nan_pl xH`
        simp only [valid_binary, nan_pl, Pos.digits2, decide_eq_true_eq,
          Pos.toNat]
        omega
  · split
    · -- exponent field = 2^ew - 1: infinity or NaN
      split
      · rfl
      · split
        · -- NaN payload: `nan_pl (ofNat2 mx.toNat)`
          next hmx0 hmxpos =>
          have htn : (Pos.ofNat2 (x % 2 ^ mw).toNat).toNat = (x % 2 ^ mw).toNat :=
            Pos.toNat_ofNat2 _ (by omega)
          have hd : (Pos.ofNat2 (x % 2 ^ mw).toNat).digits2.toNat ≤ mw :=
            Pos.digits2_le_iff.mpr (by omega)
          simp only [valid_binary, nan_pl, decide_eq_true_eq]
          omega
        · simp only [valid_binary, nan_pl, Pos.digits2, decide_eq_true_eq,
            Pos.toNat]
          omega
    · -- normal: `bounded (ofNat2 (mx + 2^mw).toNat) (ex + emin - 1)`
      split
      · next hex0 hexE hpos =>
        have htn : (Pos.ofNat2 (x % 2 ^ mw + 2 ^ mw).toNat).toNat =
            (x % 2 ^ mw + 2 ^ mw).toNat :=
          Pos.toNat_ofNat2 _ (by omega)
        have hd : (Pos.ofNat2 (x % 2 ^ mw + 2 ^ mw).toNat).digits2.toNat = mw + 1 :=
          Pos.digits2_eq (by rw [htn]; omega) (by rw [htn]; omega)
        simp only [valid_binary, bounded, canonical_mantissa, fexp,
          Bool.and_eq_true, decide_eq_true_eq]
        omega
      · simp only [valid_binary, nan_pl, Pos.digits2, decide_eq_true_eq,
          Pos.toNat]
        omega

/-- Coq `Bits.binary_float_of_bits` = `FF2B _ (binary_float_of_bits_aux_correct x)`.
    The hypotheses `hmw`/`hew`/`hmax` are Flocq's section hypotheses
    `Hmw : 0 < mw`, `Hew : 0 < ew`, `Hmax : prec < emax`; the b32/b64
    instances discharge them by `decide`.  Computable: `FF2B` only pattern
    matches on the (data) `FullFloat`, the proof argument is erased. -/
def binary_float_of_bits (mw ew : Nat) (hmw : 0 < mw) (hew : 0 < ew)
    (hmax : mw + 1 < 2 ^ (ew - 1)) (x : Int) :
    BinaryFloat (mw + 1) (2 ^ (ew - 1)) :=
  FF2B _ (binary_float_of_bits_aux_correct mw ew hmw hew hmax x)

/-! ## Round trips — Coq `Bits.binary_float_of_bits_of_binary_float`,
    `Bits.bits_of_binary_float_of_bits` -/

/-- Coq `Bits.binary_float_of_bits_of_binary_float`:
    decoding an encoded float gives it back. -/
theorem binary_float_of_bits_of_binary_float (mw ew : Nat)
    (hmw : 0 < mw) (hew : 0 < ew) (hmax : mw + 1 < 2 ^ (ew - 1))
    (x : BinaryFloat (mw + 1) (2 ^ (ew - 1))) :
    binary_float_of_bits mw ew hmw hew hmax (bits_of_binary_float mw ew x) = x := by
  apply BinaryFloat.B2FF_inj
  unfold binary_float_of_bits
  rw [BinaryFloat.B2FF_FF2B]
  have hM := two_pow_pos mw
  have hE := two_pow_pos ew
  have hcm := natCast_two_pow mw
  have hcm1 := natCast_two_pow (mw + 1)
  have hce := natCast_two_pow (ew - 1)
  have h2ew := two_pow_pred hew
  have hem := emin_eq mw ew
  cases x with
  | B754_zero s =>
    show binary_float_of_bits_aux mw ew (join_bits mw ew s 0 0) = _
    unfold binary_float_of_bits_aux
    rw [split_join_bits mw ew s 0 0 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    rfl
  | B754_infinity s =>
    show binary_float_of_bits_aux mw ew (join_bits mw ew s 0 (2 ^ ew - 1)) = _
    unfold binary_float_of_bits_aux
    rw [split_join_bits mw ew s 0 (2 ^ ew - 1) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩]
    show (if (2 : Int) ^ ew - 1 = 0 then _ else _) = _
    rw [if_neg (by omega), if_pos rfl, if_pos rfl]
    rfl
  | B754_nan s pl hpl =>
    show binary_float_of_bits_aux mw ew
      (join_bits mw ew s (pl.toNat : Int) (2 ^ ew - 1)) = _
    have hd : pl.digits2.toNat < mw + 1 := by simpa [nan_pl] using hpl
    have hlt : pl.toNat < 2 ^ mw := Pos.digits2_le_iff.mp (by omega)
    have hplpos := Pos.toNat_pos pl
    unfold binary_float_of_bits_aux
    rw [split_join_bits mw ew s (pl.toNat : Int) (2 ^ ew - 1)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    show (if (2 : Int) ^ ew - 1 = 0 then _ else _) = _
    rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos (by omega)]
    rw [Int.toNat_natCast, Pos.ofNat2_toNat]
    rfl
  | B754_finite s mx ex hb =>
    obtain ⟨hcan, hle⟩ := bounded_facts hb
    have hdig := bounded_digits_le hb
    have hmlt : mx.toNat < 2 ^ (mw + 1) := Pos.digits2_le_iff.mp hdig
    have hmpos := Pos.toNat_pos mx
    simp only [bits_of_binary_float]
    split
    · -- normal: `2^mw ≤ mx`
      next hnorm =>
      unfold binary_float_of_bits_aux
      rw [split_join_bits mw ew s ((mx.toNat : Int) - 2 ^ mw)
        (ex - emin (mw + 1) (2 ^ (ew - 1)) + 1)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      show (if ex - emin (mw + 1) (2 ^ (ew - 1)) + 1 = 0 then _ else _) = _
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have h1 : (mx.toNat : Int) - 2 ^ mw + 2 ^ mw = (mx.toNat : Int) := by omega
      have h2 : ex - emin (mw + 1) (2 ^ (ew - 1)) + 1 +
          emin (mw + 1) (2 ^ (ew - 1)) - 1 = ex := by omega
      rw [h1, h2, Int.toNat_natCast, Pos.ofNat2_toNat]
      rfl
    · -- subnormal: `mx < 2^mw`, hence `ex = emin`
      next hsub =>
      have hlt : mx.toNat < 2 ^ mw := by omega
      have hd : mx.digits2.toNat ≤ mw := Pos.digits2_le_iff.mpr hlt
      have hex : ex = emin (mw + 1) (2 ^ (ew - 1)) := by omega
      unfold binary_float_of_bits_aux
      rw [split_join_bits mw ew s (mx.toNat : Int) 0
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      show (if (0 : Int) = 0 then _ else _) = _
      rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
      rw [Int.toNat_natCast, Pos.ofNat2_toNat, ← hex]
      rfl

/-! ### `bits_of_binary_float ∘ FF2B` computation lemmas
    (Coq `Binary.match_FF2B`, specialized per constructor) -/

private theorem bits_of_FF2B_zero (mw ew : Nat) (s : Bool)
    (h : valid_binary (mw + 1) (2 ^ (ew - 1)) (.F754_zero s) = true) :
    bits_of_binary_float mw ew (FF2B (.F754_zero s) h) = join_bits mw ew s 0 0 := rfl

private theorem bits_of_FF2B_infinity (mw ew : Nat) (s : Bool)
    (h : valid_binary (mw + 1) (2 ^ (ew - 1)) (.F754_infinity s) = true) :
    bits_of_binary_float mw ew (FF2B (.F754_infinity s) h) =
      join_bits mw ew s 0 ((2 : Int) ^ ew - 1) := rfl

private theorem bits_of_FF2B_nan (mw ew : Nat) (s : Bool) (pl : Pos)
    (h : valid_binary (mw + 1) (2 ^ (ew - 1)) (.F754_nan s pl) = true) :
    bits_of_binary_float mw ew (FF2B (.F754_nan s pl) h) =
      join_bits mw ew s (pl.toNat : Int) ((2 : Int) ^ ew - 1) := rfl

private theorem bits_of_FF2B_finite (mw ew : Nat) (s : Bool) (m : Pos) (e : Int)
    (h : valid_binary (mw + 1) (2 ^ (ew - 1)) (.F754_finite s m e) = true) :
    bits_of_binary_float mw ew (FF2B (.F754_finite s m e) h) =
      if 0 ≤ (m.toNat : Int) - (2 : Int) ^ mw then
        join_bits mw ew s ((m.toNat : Int) - (2 : Int) ^ mw)
          (e - emin (mw + 1) (2 ^ (ew - 1)) + 1)
      else
        join_bits mw ew s (m.toNat : Int) 0 := rfl

/-- Coq `Bits.bits_of_binary_float_of_bits`: encoding a decoded bit pattern
    in `[0, 2^(mw+ew+1))` gives it back. -/
theorem bits_of_binary_float_of_bits (mw ew : Nat)
    (hmw : 0 < mw) (hew : 0 < ew) (hmax : mw + 1 < 2 ^ (ew - 1))
    (x : Int) (hx : 0 ≤ x ∧ x < 2 ^ (mw + ew + 1)) :
    bits_of_binary_float mw ew (binary_float_of_bits mw ew hmw hew hmax x) = x := by
  have hM := two_pow_pos mw
  have hE := two_pow_pos ew
  have hm0 : 0 ≤ x % 2 ^ mw := Int.emod_nonneg x (by omega)
  have hm1 : x % 2 ^ mw < 2 ^ mw := Int.emod_lt_of_pos x hM
  have hjoin := join_split_bits mw ew x hx
  unfold binary_float_of_bits
  by_cases hex : x / 2 ^ mw % 2 ^ ew = 0
  · by_cases hmx : x % 2 ^ mw = 0
    · -- zero
      have haux : binary_float_of_bits_aux mw ew x =
          .F754_zero (decide ((2 : Int) ^ mw * 2 ^ ew ≤ x)) := by
        unfold binary_float_of_bits_aux
        simp only [split_bits]
        rw [if_pos hex, if_pos hmx]
      simp only [haux, bits_of_FF2B_zero]
      rw [hmx, hex] at hjoin
      exact hjoin
    · -- subnormal
      have hpos : 0 < x % 2 ^ mw := by omega
      have haux : binary_float_of_bits_aux mw ew x =
          .F754_finite (decide ((2 : Int) ^ mw * 2 ^ ew ≤ x))
            (Pos.ofNat2 (x % 2 ^ mw).toNat) (emin (mw + 1) (2 ^ (ew - 1))) := by
        unfold binary_float_of_bits_aux
        simp only [split_bits]
        rw [if_pos hex, if_neg hmx, if_pos hpos]
      simp only [haux, bits_of_FF2B_finite]
      rw [Pos.toNat_ofNat2 _ (by omega), Int.toNat_of_nonneg hm0,
        if_neg (by omega)]
      rw [hex] at hjoin
      exact hjoin
  · by_cases hexE : x / 2 ^ mw % 2 ^ ew = (2 : Int) ^ ew - 1
    · by_cases hmx : x % 2 ^ mw = 0
      · -- infinity
        have haux : binary_float_of_bits_aux mw ew x =
            .F754_infinity (decide ((2 : Int) ^ mw * 2 ^ ew ≤ x)) := by
          unfold binary_float_of_bits_aux
          simp only [split_bits]
          rw [if_neg hex, if_pos hexE, if_pos hmx]
        simp only [haux, bits_of_FF2B_infinity]
        rw [hmx, hexE] at hjoin
        exact hjoin
      · -- NaN
        have hpos : 0 < x % 2 ^ mw := by omega
        have haux : binary_float_of_bits_aux mw ew x =
            .F754_nan (decide ((2 : Int) ^ mw * 2 ^ ew ≤ x))
              (Pos.ofNat2 (x % 2 ^ mw).toNat) := by
          unfold binary_float_of_bits_aux
          simp only [split_bits]
          rw [if_neg hex, if_pos hexE, if_neg hmx, if_pos hpos]
        simp only [haux, bits_of_FF2B_nan]
        rw [Pos.toNat_ofNat2 _ (by omega), Int.toNat_of_nonneg hm0]
        rw [hexE] at hjoin
        exact hjoin
    · -- normal
      have hpos : 0 < x % 2 ^ mw + 2 ^ mw := by omega
      have haux : binary_float_of_bits_aux mw ew x =
          .F754_finite (decide ((2 : Int) ^ mw * 2 ^ ew ≤ x))
            (Pos.ofNat2 (x % 2 ^ mw + 2 ^ mw).toNat)
            (x / 2 ^ mw % 2 ^ ew + emin (mw + 1) (2 ^ (ew - 1)) - 1) := by
        unfold binary_float_of_bits_aux
        simp only [split_bits]
        rw [if_neg hex, if_neg hexE, if_pos hpos]
      simp only [haux, bits_of_FF2B_finite]
      rw [Pos.toNat_ofNat2 _ (by omega),
        Int.toNat_of_nonneg (show (0 : Int) ≤ x % 2 ^ mw + 2 ^ mw by omega),
        if_pos (by omega)]
      have h1 : x % 2 ^ mw + 2 ^ mw - 2 ^ mw = x % 2 ^ mw := by omega
      have h2 : x / 2 ^ mw % 2 ^ ew + emin (mw + 1) (2 ^ (ew - 1)) - 1 -
          emin (mw + 1) (2 ^ (ew - 1)) + 1 = x / 2 ^ mw % 2 ^ ew := by omega
      rw [h1, h2]
      exact hjoin

/-! ## Specializations — Coq `Bits.bits_of_b32` / `b32_of_bits` / `bits_of_b64` /
    `b64_of_bits`. Deviation: these operate on `BitVec 32`/`BitVec 64` (LCC's
    machine-integer type) rather than `Z`; `BitVec.ofInt` plays the role of
    CompCert's `Int64.repr` and `.toNat` that of `Int64.unsigned`. -/

/-- Coq `Bits.bits_of_b32`. -/
def bits_of_b32 (f : Binary32) : BitVec 32 :=
  BitVec.ofInt 32 (bits_of_binary_float 23 8 f)

/-- Coq `Bits.b32_of_bits`. -/
def b32_of_bits (b : BitVec 32) : Binary32 :=
  binary_float_of_bits 23 8 (by decide) (by decide) (by decide) (b.toNat : Int)

/-- Coq `Bits.bits_of_b64`. -/
def bits_of_b64 (f : Binary64) : BitVec 64 :=
  BitVec.ofInt 64 (bits_of_binary_float 52 11 f)

/-- Coq `Bits.b64_of_bits`. -/
def b64_of_bits (b : BitVec 64) : Binary64 :=
  binary_float_of_bits 52 11 (by decide) (by decide) (by decide) (b.toNat : Int)

/-- b32 round trip, float side: `b32_of_bits (bits_of_b32 f) = f`
    (the `BitVec 32` composition of Coq `binary_float_of_bits_of_binary_float`
    at `(23, 8)`; used by lib/Floats.v `Float32.of_to_bits`). -/
theorem b32_of_bits_of_b32 (f : Binary32) : b32_of_bits (bits_of_b32 f) = f := by
  unfold b32_of_bits bits_of_b32
  have hr := bits_of_binary_float_range 23 8 (by decide) (by decide) f
  have hc := natCast_two_pow 32
  have hbv : ((BitVec.ofInt 32 (bits_of_binary_float 23 8 f)).toNat : Int) =
      bits_of_binary_float 23 8 f := by
    rw [BitVec.toNat_ofInt]; omega
  rw [hbv]
  exact binary_float_of_bits_of_binary_float 23 8 _ _ _ f

/-- b32 round trip, bit side: `bits_of_b32 (b32_of_bits b) = b`
    (Coq `bits_of_binary_float_of_bits` at `(23, 8)` + `Int.repr_unsigned`;
    used by lib/Floats.v `Float32.to_of_bits`). -/
theorem bits_of_b32_of_bits (b : BitVec 32) : bits_of_b32 (b32_of_bits b) = b := by
  unfold bits_of_b32 b32_of_bits
  have hlt := b.isLt
  have hc := natCast_two_pow 32
  rw [bits_of_binary_float_of_bits 23 8 _ _ _ _ ⟨by omega, by omega⟩]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  omega

/-- b64 round trip, float side (cf. `b32_of_bits_of_b32`; used by
    lib/Floats.v `Float.of_to_bits`). -/
theorem b64_of_bits_of_b64 (f : Binary64) : b64_of_bits (bits_of_b64 f) = f := by
  unfold b64_of_bits bits_of_b64
  have hr := bits_of_binary_float_range 52 11 (by decide) (by decide) f
  have hc := natCast_two_pow 64
  have hbv : ((BitVec.ofInt 64 (bits_of_binary_float 52 11 f)).toNat : Int) =
      bits_of_binary_float 52 11 f := by
    rw [BitVec.toNat_ofInt]; omega
  rw [hbv]
  exact binary_float_of_bits_of_binary_float 52 11 _ _ _ f

/-- b64 round trip, bit side (cf. `bits_of_b32_of_bits`; used by
    lib/Floats.v `Float.to_of_bits`). -/
theorem bits_of_b64_of_bits (b : BitVec 64) : bits_of_b64 (b64_of_bits b) = b := by
  unfold bits_of_b64 b64_of_bits
  have hlt := b.isLt
  have hc := natCast_two_pow 64
  rw [bits_of_binary_float_of_bits 52 11 _ _ _ _ ⟨by omega, by omega⟩]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  omega

end Flocq

end LCC
