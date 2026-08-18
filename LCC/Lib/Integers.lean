/-
  LCC — Lean C Compiler
  Port of CompCert `lib/Integers.v`, first slice: the core of the `Make`
  functor (machine integers modulo 2^N), instantiated at wordsize 32.

  Representation decision: CompCert represents an N-bit machine integer as
  `{ intval : Z // -1 < intval < modulus }` with all operations defined via
  `repr`/`unsigned` and modular arithmetic on `Z`. Lean 4 core already
  provides `BitVec n` with exactly these semantics (a `Fin (2^n)` wrapper)
  together with a large proven lemma library, so we use it directly:

    CompCert `Int.int`   =  `LCC.Int32`  :=  `BitVec 32`
    CompCert `repr`      =  `BitVec.ofInt`
    CompCert `unsigned`  =  `BitVec.toNat` (coerced to `Int`)
    CompCert `signed`    =  `BitVec.toInt`

  Operations live in namespace `LCC.I32` (Coq module `Int`; renamed to
  avoid clashing with Lean's `Int`) and carry their Integers.v names, so
  later passes can be ported by search-and-replace `Int.add_commut` →
  `I32.add_commut`, etc.

  Not ported so far (subsumed or deferred):
  - the `eqm` (equality-modulo) machinery: subsumed by `BitVec`'s
    `ofInt_add`/`ofInt_mul`/... congruence lemmas;
  - `bits_signed`/`bits_below` (core Lean has no `Int.testBit` and bit
    indices here are `Nat`), `divmodu2`/`divmods2`, `shrx`/`shr_carry`,
    `mulhu`/`mulhs`, carry/borrow/overflow flags, `one_bits` decomposition
    theorems, and the `shru_shl`/`shr_shl` case-split theorems — TODO.

  This slice adds: the bit-level `testbit` theory, `zero_ext`/`sign_ext`,
  shift composition, rotates (`rol`/`ror`/`rolm`), `is_power2`/`one_bits`,
  the `I64` core (wordsize 64), and the `I64` ↔ `I32` word bridges
  (`loword`/`hiword`/`ofwords`).
-/

namespace LCC

/-! ## Comparisons — Integers.v `comparison` (defined outside the functor) -/

/-- `Integers.comparison`: the six standard comparisons. -/
inductive Comparison : Type where
  | Ceq : Comparison    -- same
  | Cne : Comparison    -- different
  | Clt : Comparison    -- less than
  | Cle : Comparison    -- less than or equal
  | Cgt : Comparison    -- greater than
  | Cge : Comparison    -- greater than or equal
  deriving DecidableEq, Repr, Inhabited

/-- `Integers.negate_comparison`. -/
def negateComparison : Comparison → Comparison
  | .Ceq => .Cne
  | .Cne => .Ceq
  | .Clt => .Cge
  | .Cle => .Cgt
  | .Cgt => .Cle
  | .Cge => .Clt

/-- `Integers.swap_comparison`. -/
def swapComparison : Comparison → Comparison
  | .Ceq => .Ceq
  | .Cne => .Cne
  | .Clt => .Cgt
  | .Cle => .Cge
  | .Cgt => .Clt
  | .Cge => .Cle

/-! ## The machine-integer types

  CompCert instantiates the `Make` functor at wordsizes 8, 16, 32, 64
  (`Byte`, `Int16` via `Wordsize_16`, `Int`, `Int64`). Abbreviations keep
  every core `BitVec` lemma directly applicable. -/

/-- CompCert `Int.int` (32-bit machine integers). -/
abbrev Int32 := BitVec 32
/-- CompCert `Int64.int`. -/
abbrev Int64 := BitVec 64
/-- CompCert 16-bit machine integers (functor at `Wordsize_16`). -/
abbrev Int16 := BitVec 16
/-- CompCert `Byte.int` (functor at `Wordsize_8`). -/
abbrev Byte := BitVec 8

/-! ## Private helpers (no Integers.v counterparts)

  Generic `Nat`/`Int`/`BitVec` facts shared by the `I32` and `I64`
  instantiations below. Coq proves the corresponding facts with the
  `Zdiv`/`Zbits` libraries; here they are derived from core Lean. -/

/-- Masking with `2^k - 1` is reduction modulo `2^k` (Coq
    `Ztestbit_mod_two_p` + `Ztestbit_two_p_m1`, on `Nat`). -/
private theorem nat_and_two_pow_sub_one (a k : Nat) :
    a &&& (2 ^ k - 1) = a % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
    Bool.and_comm]

/-- Wraparound immediately below a natural modulus. -/
private theorem nat_modulus_sub_one_add {m a : Nat} (ha0 : 0 < a) (ha : a < m) :
    (m - 1 + a) % m = a - 1 := by
  have he : m - 1 + a = m + (a - 1) := by omega
  rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- `x % y = x - x / y * y` over `BitVec` (unsigned Euclid identity,
    without Coq's `y ≠ 0` hypothesis). -/
private theorem bv_umod_eq (w : Nat) (x y : BitVec w) : x % y = x - x / y * y := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hq : x.toNat / y.toNat * y.toNat ≤ x.toNat := Nat.div_mul_le_self _ _
  have hdm := Nat.div_add_mod x.toNat y.toNat
  rw [Nat.mul_comm] at hdm
  have hmul : (x / y * y).toNat = x.toNat / y.toNat * y.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hq hx)
  rw [BitVec.toNat_umod, BitVec.toNat_sub, hmul]
  have he : 2 ^ w - x.toNat / y.toNat * y.toNat + x.toNat
      = 2 ^ w + (x.toNat - x.toNat / y.toNat * y.toNat) := by omega
  rw [he, Nat.add_mod_left,
    Nat.mod_eq_of_lt (show x.toNat - x.toNat / y.toNat * y.toNat < 2 ^ w by omega)]
  omega

/-- `srem x y = x - sdiv x y * y` over `BitVec` (signed Euclid
    identity; Coq `mods_divs`, proved by sign case analysis). -/
private theorem bv_srem_eq (w : Nat) (x y : BitVec w) :
    x.srem y = x - x.sdiv y * y := by
  rw [BitVec.srem_eq, BitVec.sdiv_eq]
  cases hx : x.msb <;> cases hy : y.msb <;>
    simp only [BitVec.udiv_eq]
  · exact bv_umod_eq w x y
  · rw [bv_umod_eq w x (-y), BitVec.mul_neg, BitVec.neg_mul]
  · rw [bv_umod_eq w (-x) y, BitVec.neg_sub, BitVec.neg_neg, BitVec.neg_mul,
      BitVec.sub_neg, BitVec.add_comm]
  · rw [bv_umod_eq w (-x) (-y), BitVec.neg_sub, BitVec.neg_neg, BitVec.mul_neg,
      ← BitVec.sub_eq_add_neg]

/-- Floor-division rounding-up correction: `(a + d - 1) / d` is `a / d`
    plus one exactly when `d` does not divide `a` (Coq reasons with
    `Zdiv_unique`). -/
private theorem int_ediv_add_sub_one {a d : Int} (hd : 0 < d) :
    (a + d - 1) / d = a / d + (if d ∣ a then 0 else 1) := by
  by_cases hdvd : d ∣ a
  · rw [if_pos hdvd]
    obtain ⟨c, rfl⟩ := hdvd
    have h1 : d * c + d - 1 = (d - 1) + d * c := by omega
    rw [h1, Int.add_mul_ediv_left _ _ (by omega : d ≠ 0),
      Int.ediv_eq_zero_of_lt (by omega) (by omega),
      Int.mul_ediv_cancel_left _ (by omega : d ≠ 0)]
    omega
  · rw [if_neg hdvd]
    have hr0 : a % d ≠ 0 := fun hc => hdvd (Int.dvd_iff_emod_eq_zero.mpr hc)
    have hge := Int.emod_nonneg a (by omega : d ≠ 0)
    have hlt := Int.emod_lt_of_pos a hd
    have key := Int.emod_add_mul_ediv a d
    have h1 : a + d - 1 = (a % d - 1) + d * (a / d + 1) := by
      rw [Int.mul_add, Int.mul_one]
      omega
    rw [h1, Int.add_mul_ediv_left _ _ (by omega : d ≠ 0),
      Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    omega

/-- `Z.quot` versus floor division, for negative dividends: rounding
    toward zero is rounding up. -/
private theorem int_tdiv_eq_of_neg {a d : Int} (hd : 0 < d) (ha : a < 0) :
    a.tdiv d = (a + d - 1) / d := by
  rw [Int.tdiv_eq_ediv, int_ediv_add_sub_one hd]
  have hna : ¬ (0 ≤ a) := by omega
  by_cases hdvd : d ∣ a
  · simp [hdvd, hna]
  · simp [hdvd, hna, Int.sign_eq_one_of_pos hd]

/-- `(2^k : Int) ∣ toInt` transfer: divisibility of the signed value by
    an in-range power of two is divisibility of the `Nat` value. -/
private theorem bv_toInt_dvd_iff {w k : Nat} (x : BitVec w) (hk : k ≤ w) :
    ((2 ^ k : Nat) : Int) ∣ x.toInt ↔ x.toNat % 2 ^ k = 0 := by
  have h2 : ((2 ^ k : Nat) : Int) ∣ ((2 ^ w : Nat) : Int) :=
    Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 hk)
  constructor
  · intro hdvd
    have h1 : ((2 ^ k : Nat) : Int) ∣ (x.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond] at hdvd
      split at hdvd
      · exact hdvd
      · have h3 := Int.dvd_add hdvd h2
        rwa [Int.sub_add_cancel] at h3
    exact Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp h1)
  · intro hmod
    have h1 : ((2 ^ k : Nat) : Int) ∣ (x.toNat : Int) :=
      Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hmod)
    rw [BitVec.toInt_eq_toNat_cond]
    split
    · exact h1
    · exact Int.dvd_sub h1 h2

/-- `toInt` of an in-range `twoPow` (`k + 1 < w`, so the sign bit is
    clear). -/
private theorem bv_toInt_twoPow_of_lt {w k : Nat} (hk : k + 1 < w) :
    (BitVec.twoPow w k).toInt = ((2 ^ k : Nat) : Int) := by
  have h1 : (BitVec.twoPow w k).toNat = 2 ^ k := BitVec.toNat_twoPow_of_lt (by omega)
  have h4 : (2 : Nat) ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have h3 : (2 : Nat) ^ (k + 1) < 2 ^ w := (Nat.pow_lt_pow_iff_right (by decide)).mpr hk
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [h1]; omega), h1]

/-- `BitVec.sdiv` computes Integers.v's `divs`: it is `Z.quot`
    (`Int.tdiv`) of the signed views re-encoded with `ofInt`; the
    identity also covers `y = 0` and `min_signed / -1` (both wrap
    exactly as `repr` does). -/
private theorem bv_sdiv_ofInt_tdiv {w : Nat} (x y : BitVec w) :
    BitVec.sdiv x y = BitVec.ofInt w (x.toInt.tdiv y.toInt) := by
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw
    rw [BitVec.eq_nil (BitVec.sdiv x y), BitVec.eq_nil (BitVec.ofInt 0 _)]
  have hpred : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w :=
    Nat.two_pow_pred_add_two_pow_pred hw
  have hxlt := x.isLt
  have hylt := y.isLt
  rw [BitVec.sdiv_eq]
  cases hxm : x.msb <;> cases hym : y.msb
  · -- both nonnegative
    replace hxm : ¬ 2 ^ (w - 1) ≤ x.toNat := by
      simpa [BitVec.msb_eq_decide] using hxm
    replace hym : ¬ 2 ^ (w - 1) ≤ y.toNat := by
      simpa [BitVec.msb_eq_decide] using hym
    show BitVec.udiv x y = _
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega),
      show (x.toNat : Int).tdiv (y.toNat : Int) = ((x.toNat / y.toNat : Nat) : Int) from rfl,
      BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.udiv_eq, BitVec.toNat_udiv, BitVec.toNat_ofNat]
    have := Nat.div_le_self x.toNat y.toNat
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · -- x nonnegative, y negative
    replace hxm : ¬ 2 ^ (w - 1) ≤ x.toNat := by
      simpa [BitVec.msb_eq_decide] using hxm
    replace hym : 2 ^ (w - 1) ≤ y.toNat := by
      simpa [BitVec.msb_eq_decide] using hym
    show -(BitVec.udiv x (-y)) = _
    have hyn : (-y).toNat = 2 ^ w - y.toNat := by
      rw [BitVec.toNat_neg]
      exact Nat.mod_eq_of_lt (by omega)
    have hyi : y.toInt = -(((2 ^ w - y.toNat : Nat) : Int)) := by
      rw [BitVec.toInt_eq_toNat_cond, if_neg (by omega)]
      omega
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), hyi, Int.tdiv_neg,
      show (x.toNat : Int).tdiv (((2 ^ w - y.toNat : Nat)) : Int)
        = ((x.toNat / (2 ^ w - y.toNat) : Nat) : Int) from rfl,
      BitVec.ofInt_neg, BitVec.ofInt_natCast]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.udiv_eq, BitVec.toNat_udiv, hyn, BitVec.toNat_ofNat]
    have := Nat.div_le_self x.toNat (2 ^ w - y.toNat)
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · -- x negative, y nonnegative
    replace hxm : 2 ^ (w - 1) ≤ x.toNat := by
      simpa [BitVec.msb_eq_decide] using hxm
    replace hym : ¬ 2 ^ (w - 1) ≤ y.toNat := by
      simpa [BitVec.msb_eq_decide] using hym
    show -(BitVec.udiv (-x) y) = _
    have hxn : (-x).toNat = 2 ^ w - x.toNat := by
      rw [BitVec.toNat_neg]
      exact Nat.mod_eq_of_lt (by omega)
    have hxi : x.toInt = -(((2 ^ w - x.toNat : Nat) : Int)) := by
      rw [BitVec.toInt_eq_toNat_cond, if_neg (by omega)]
      omega
    rw [hxi, BitVec.toInt_eq_toNat_of_lt (by omega), Int.neg_tdiv,
      show ((2 ^ w - x.toNat : Nat) : Int).tdiv ((y.toNat : Nat) : Int)
        = (((2 ^ w - x.toNat) / y.toNat : Nat) : Int) from rfl,
      BitVec.ofInt_neg, BitVec.ofInt_natCast]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.udiv_eq, BitVec.toNat_udiv, hxn, BitVec.toNat_ofNat]
    have := Nat.div_le_self (2 ^ w - x.toNat) y.toNat
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · -- both negative
    replace hxm : 2 ^ (w - 1) ≤ x.toNat := by
      simpa [BitVec.msb_eq_decide] using hxm
    replace hym : 2 ^ (w - 1) ≤ y.toNat := by
      simpa [BitVec.msb_eq_decide] using hym
    show BitVec.udiv (-x) (-y) = _
    have hxn : (-x).toNat = 2 ^ w - x.toNat := by
      rw [BitVec.toNat_neg]
      exact Nat.mod_eq_of_lt (by omega)
    have hyn : (-y).toNat = 2 ^ w - y.toNat := by
      rw [BitVec.toNat_neg]
      exact Nat.mod_eq_of_lt (by omega)
    have hxi : x.toInt = -(((2 ^ w - x.toNat : Nat) : Int)) := by
      rw [BitVec.toInt_eq_toNat_cond, if_neg (by omega)]
      omega
    have hyi : y.toInt = -(((2 ^ w - y.toNat : Nat) : Int)) := by
      rw [BitVec.toInt_eq_toNat_cond, if_neg (by omega)]
      omega
    rw [hxi, hyi, Int.neg_tdiv_neg,
      show ((2 ^ w - x.toNat : Nat) : Int).tdiv (((2 ^ w - y.toNat : Nat)) : Int)
        = (((2 ^ w - x.toNat) / (2 ^ w - y.toNat) : Nat) : Int) from rfl,
      BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.udiv_eq, BitVec.toNat_udiv, hxn, hyn, BitVec.toNat_ofNat]
    have := Nat.div_le_self (2 ^ w - x.toNat) (2 ^ w - y.toNat)
    exact (Nat.mod_eq_of_lt (by omega)).symm

namespace I32

/-! ### Parameters — Integers.v `wordsize`, `modulus`, ...
  Defined as literals (rather than via `two_power_nat`) so that `omega`
  can consume them directly; `modulus_power` etc. record the intended
  characterizations. -/

/-- `Int.wordsize`. -/
def wordsize : Nat := 32
/-- `Int.modulus` = 2^32. -/
def modulus : Int := 4294967296
/-- `Int.half_modulus` = 2^31. -/
def half_modulus : Int := 2147483648
/-- `Int.max_unsigned` = 2^32 - 1. -/
def max_unsigned : Int := 4294967295
/-- `Int.max_signed` = 2^31 - 1. -/
def max_signed : Int := 2147483647
/-- `Int.min_signed` = -2^31. -/
def min_signed : Int := -2147483648

/-- `Int.modulus_power`: `modulus = two_p zwordsize`. -/
theorem modulus_power : modulus = 2 ^ wordsize := by decide
/-- `Int.modulus_pos`. -/
theorem modulus_pos : modulus > 0 := by decide
/-- `Int.modulus_gt_one`. -/
theorem modulus_gt_one : modulus > 1 := by decide
/-- `Int.half_modulus_power`: `half_modulus = two_p (zwordsize - 1)`. -/
theorem half_modulus_power : half_modulus = 2 ^ (wordsize - 1) := by decide
/-- `Int.half_modulus_modulus`. -/
theorem half_modulus_modulus : modulus = 2 * half_modulus := by decide
/-- `Int.half_modulus_pos`. -/
theorem half_modulus_pos : half_modulus > 0 := by decide
/-- `Int.min_signed_neg`. -/
theorem min_signed_neg : min_signed < 0 := by decide
/-- `Int.max_signed_pos`. -/
theorem max_signed_pos : max_signed ≥ 0 := by decide
/-- `Int.wordsize_max_unsigned`. -/
theorem wordsize_max_unsigned : (wordsize : Int) ≤ max_unsigned := by decide
/-- `Int.max_signed_unsigned`. -/
theorem max_signed_unsigned : max_signed < max_unsigned := by decide

/-! ### Representation — Integers.v `repr`, `unsigned`, `signed`
  `eq_dec` is Lean's derived `DecidableEq (BitVec 32)` instance. -/

/-- `Int.repr`: the machine integer for a mathematical integer, taken
    modulo `modulus`. -/
def repr (x : Int) : Int32 := BitVec.ofInt 32 x

/-- `Int.unsigned`: the unsigned interpretation, in `[0, modulus)`. -/
def unsigned (x : Int32) : Int := (x.toNat : Int)

/-- `Int.signed`: the signed (two's-complement) interpretation, in
    `[min_signed, max_signed]`. -/
def signed (x : Int32) : Int := x.toInt

/-- `Int.zero`. -/
def zero : Int32 := repr 0
/-- `Int.one`. -/
def one : Int32 := repr 1
/-- `Int.mone` (minus one). -/
def mone : Int32 := repr (-1)
/-- `Int.iwordsize`: the wordsize as a machine integer. -/
def iwordsize : Int32 := repr 32

/-- Normalization: `zero` is `BitVec` zero. (No Integers.v counterpart;
    lets `BitVec` lemmas about `0#32` apply.) -/
theorem zero_def : zero = 0#32 := rfl
/-- Normalization: `one` is `BitVec` one. -/
theorem one_def : one = 1#32 := rfl
/-- Normalization: `mone` is `BitVec` minus-one. -/
theorem mone_def : mone = -(1#32) := by decide
/-- Normalization: `mone` is the all-ones bitvector. -/
theorem mone_allOnes : mone = BitVec.allOnes 32 := by decide

/-! ### Arithmetic and logical operations — Integers.v definitions.
  Each delegates to the `BitVec` operation with identical semantics
  (all agree with CompCert's `repr (⋯ (unsigned/signed _) ⋯)` form,
  including the division-by-zero and `min_signed / -1` conventions). -/

/-- `Int.eq`: boolean equality test. -/
def eq (x y : Int32) : Bool := x == y
/-- `Int.lt`: signed less-than. -/
def lt (x y : Int32) : Bool := BitVec.slt x y
/-- `Int.ltu`: unsigned less-than. -/
def ltu (x y : Int32) : Bool := BitVec.ult x y

/-- `Int.neg`: `repr (- unsigned x)`. -/
def neg (x : Int32) : Int32 := -x
/-- `Int.add`: `repr (unsigned x + unsigned y)`. -/
def add (x y : Int32) : Int32 := x + y
/-- `Int.sub`: `repr (unsigned x - unsigned y)`. -/
def sub (x y : Int32) : Int32 := x - y
/-- `Int.mul`: `repr (unsigned x * unsigned y)`. -/
def mul (x y : Int32) : Int32 := x * y

/-- `Int.divs`: signed division, rounding toward zero (`Z.quot`).
    `divs x zero = zero`; `divs min_signed mone = min_signed` (wraps). -/
def divs (x y : Int32) : Int32 := BitVec.sdiv x y
/-- `Int.mods`: signed remainder (`Z.rem`, sign of the dividend);
    `mods x zero = x`. -/
def mods (x y : Int32) : Int32 := BitVec.srem x y
/-- `Int.divu`: unsigned division; `divu x zero = zero`. -/
def divu (x y : Int32) : Int32 := x / y
/-- `Int.modu`: unsigned modulus; `modu x zero = x`. -/
def modu (x y : Int32) : Int32 := x % y

/-- `Int.and`. -/
def and (x y : Int32) : Int32 := x &&& y
/-- `Int.or`. -/
def or (x y : Int32) : Int32 := x ||| y
/-- `Int.xor`. -/
def xor (x y : Int32) : Int32 := x ^^^ y
/-- `Int.not`: defined as `xor x mone`, exactly as in Integers.v
    (see `not_def` for the `BitVec` complement form). -/
def not (x : Int32) : Int32 := xor x mone

/-- `Int.shl`: left shift by `unsigned y` (zero for shifts ≥ 32). -/
def shl (x y : Int32) : Int32 := x <<< y
/-- `Int.shru`: logical (unsigned) right shift by `unsigned y`. -/
def shru (x y : Int32) : Int32 := x >>> y
/-- `Int.shr`: arithmetic (signed) right shift by `unsigned y`. -/
def shr (x y : Int32) : Int32 := BitVec.sshiftRight' x y

/-- `Int.shrx`: signed division by `2^(unsigned y)`, rounding toward
    zero (`divs x (shl one y)`; `shr` rounds toward minus infinity). -/
def shrx (x y : Int32) : Int32 := divs x (shl one y)

/-- `Int.mulhu`: high half of the full unsigned product. -/
def mulhu (x y : Int32) : Int32 := repr ((unsigned x * unsigned y).fdiv modulus)

/-- `Int.mulhs`: high half of the full signed product (Coq `Z.div` is
    floor division, hence `Int.fdiv`). -/
def mulhs (x y : Int32) : Int32 := repr ((signed x * signed y).fdiv modulus)

/-- `Int.negative`: condition flag, 1 if `x < 0` (signed) else 0. -/
def negative (x : Int32) : Int32 := if lt x zero then one else zero

/-- `Int.add_carry`: carry-out flag of `x + y + cin`. -/
def add_carry (x y cin : Int32) : Int32 :=
  if unsigned x + unsigned y + unsigned cin < modulus then zero else one

/-- `Int.add_overflow`: signed-overflow flag of `x + y + cin`. -/
def add_overflow (x y cin : Int32) : Int32 :=
  if min_signed ≤ signed x + signed y + signed cin ∧
     signed x + signed y + signed cin ≤ max_signed then zero else one

/-- `Int.sub_borrow`: borrow-out flag of `x - y - bin`. -/
def sub_borrow (x y bin : Int32) : Int32 :=
  if unsigned x - unsigned y - unsigned bin < 0 then one else zero

/-- `Int.sub_overflow`: signed-overflow flag of `x - y - bin`. -/
def sub_overflow (x y bin : Int32) : Int32 :=
  if min_signed ≤ signed x - signed y - signed bin ∧
     signed x - signed y - signed bin ≤ max_signed then zero else one

/-- `Int.shr_carry`: 1 if `x` is negative and at least one 1 bit is
    shifted away by `shr x y`. -/
def shr_carry (x y : Int32) : Int32 :=
  if lt x zero && !(eq (and x (sub (shl one y) one)) zero) then one else zero

/-- `Int.cmp`: signed comparison. -/
def cmp : Comparison → Int32 → Int32 → Bool
  | .Ceq, x, y => eq x y
  | .Cne, x, y => !(eq x y)
  | .Clt, x, y => lt x y
  | .Cle, x, y => !(lt y x)
  | .Cgt, x, y => lt y x
  | .Cge, x, y => !(lt x y)

/-- `Int.cmpu`: unsigned comparison. -/
def cmpu : Comparison → Int32 → Int32 → Bool
  | .Ceq, x, y => eq x y
  | .Cne, x, y => !(eq x y)
  | .Clt, x, y => ltu x y
  | .Cle, x, y => !(ltu y x)
  | .Cgt, x, y => ltu y x
  | .Cge, x, y => !(ltu x y)

/-! ### Properties of the coercions between `Int` and `Int32`
  Integers.v section "Properties of the coercions between [Z] and [int]". -/

/-- `Int.unsigned_range`: `0 ≤ unsigned i < modulus`. -/
theorem unsigned_range (i : Int32) : 0 ≤ unsigned i ∧ unsigned i < modulus := by
  have h := i.isLt
  have e : (2 : Nat) ^ 32 = 4294967296 := by decide
  simp only [unsigned, modulus]
  omega

/-- `Int.unsigned_range_2`: `0 ≤ unsigned i ≤ max_unsigned`. -/
theorem unsigned_range_2 (i : Int32) : 0 ≤ unsigned i ∧ unsigned i ≤ max_unsigned := by
  have h := unsigned_range i
  simp only [modulus] at h
  simp only [max_unsigned]
  omega

/-- `Int.signed_range`: `min_signed ≤ signed i ≤ max_signed`. -/
theorem signed_range (i : Int32) : min_signed ≤ signed i ∧ signed i ≤ max_signed := by
  have h1 := BitVec.le_toInt i
  have h2 := BitVec.toInt_lt (x := i)
  have e : (2 : Int) ^ (32 - 1) = 2147483648 := by decide
  simp only [signed, min_signed, max_signed]
  omega

/-- `Int.repr_unsigned`: `repr (unsigned i) = i`. -/
theorem repr_unsigned (i : Int32) : repr (unsigned i) = i := by
  simp [repr, unsigned, BitVec.ofNat_toNat]

/-- `Int.repr_signed`: `repr (signed i) = i`. -/
theorem repr_signed (i : Int32) : repr (signed i) = i :=
  BitVec.ofInt_toInt

/-- `Int.unsigned_repr_eq`: `unsigned (repr x) = x mod modulus`. -/
theorem unsigned_repr_eq (x : Int) : unsigned (repr x) = x % modulus := by
  simp only [unsigned, repr, BitVec.toNat_ofInt]
  have e : (((2 : Nat) ^ 32 : Nat) : Int) = modulus := by decide
  rw [e]
  simp only [modulus]
  omega

/-- `Int.unsigned_repr`: for `0 ≤ z ≤ max_unsigned`, `unsigned (repr z) = z`. -/
theorem unsigned_repr (z : Int) (h1 : 0 ≤ z) (h2 : z ≤ max_unsigned) :
    unsigned (repr z) = z := by
  rw [unsigned_repr_eq]
  simp only [max_unsigned] at h2
  simp only [modulus]
  omega

/-- `Int.signed_repr`: for `min_signed ≤ z ≤ max_signed`, `signed (repr z) = z`. -/
theorem signed_repr (z : Int) (h1 : min_signed ≤ z) (h2 : z ≤ max_signed) :
    signed (repr z) = z := by
  refine BitVec.toInt_ofInt_eq_self (by decide) ?_ ?_ <;>
  · simp only [min_signed, max_signed] at h1 h2
    have e : (2 : Int) ^ (32 - 1) = 2147483648 := by decide
    omega

/-- `Int.signed_eq_unsigned`: if `unsigned x ≤ max_signed` the two
    interpretations agree. -/
theorem signed_eq_unsigned (x : Int32) (h : unsigned x ≤ max_signed) :
    signed x = unsigned x := by
  simp only [unsigned, max_signed] at h
  have e : (2 : Nat) ^ 32 = 4294967296 := by decide
  have h2 : 2 * x.toNat < 2 ^ 32 := by omega
  simp only [signed, unsigned, BitVec.toInt_eq_toNat_of_lt h2]

/-- `Int.signed_positive`: `0 ≤ signed x ↔ unsigned x ≤ max_signed`. -/
theorem signed_positive (x : Int32) : 0 ≤ signed x ↔ unsigned x ≤ max_signed := by
  have h := x.isLt
  have e : (2 : Nat) ^ 32 = 4294967296 := by decide
  simp only [signed, unsigned, max_signed, BitVec.toInt_eq_toNat_cond]
  split <;> omega

/-! ### Properties of zero, one, minus one -/

/-- `Int.unsigned_zero`. -/
theorem unsigned_zero : unsigned zero = 0 := by decide
/-- `Int.unsigned_one`. -/
theorem unsigned_one : unsigned one = 1 := by decide
/-- `Int.unsigned_mone`: `unsigned mone = modulus - 1`. -/
theorem unsigned_mone : unsigned mone = modulus - 1 := by decide
/-- `Int.signed_zero`. -/
theorem signed_zero : signed zero = 0 := by decide
/-- `Int.signed_one` (Coq assumes `zwordsize > 1`; true outright at 32 bits). -/
theorem signed_one : signed one = 1 := by decide
/-- `Int.signed_mone`. -/
theorem signed_mone : signed mone = -1 := by decide
/-- `Int.one_not_zero`. -/
theorem one_not_zero : one ≠ zero := by decide
/-- `Int.unsigned_repr_wordsize`. -/
theorem unsigned_repr_wordsize : unsigned iwordsize = 32 := by decide

/-! ### Properties of equality -/

/-- `Int.eq_true`: `eq x x = true`. -/
theorem eq_true (x : Int32) : eq x x = true := by simp [eq]

/-- `Int.eq_false`: `x ≠ y → eq x y = false`. -/
theorem eq_false (x y : Int32) (h : x ≠ y) : eq x y = false := by
  show (x == y) = false
  cases hb : (x == y) with
  | false => rfl
  | true => exact absurd (eq_of_beq hb) h

/-- `Int.eq_sym`: `eq x y = eq y x`. -/
theorem eq_sym (x y : Int32) : eq x y = eq y x := by
  by_cases h : x = y
  · subst h; rfl
  · rw [eq_false x y h, eq_false y x (fun hc => h hc.symm)]

/-- `Int.eq_spec`: `eq` decides propositional equality. -/
theorem eq_spec (x y : Int32) : if eq x y then x = y else x ≠ y := by
  by_cases h : x = y
  · simp [h, eq_true]
  · simp [eq_false x y h, h]

/-- `Int.same_if_eq`: `eq x y = true → x = y`. -/
theorem same_if_eq (x y : Int32) (h : eq x y = true) : x = y :=
  eq_of_beq h

/-! ### Properties of addition -/

/-- `Int.add_unsigned`: `add x y = repr (unsigned x + unsigned y)`
    (CompCert's definition; here a theorem about `BitVec.add`). -/
theorem add_unsigned (x y : Int32) : add x y = repr (unsigned x + unsigned y) := by
  simp [add, repr, unsigned, BitVec.ofInt_add, BitVec.ofNat_toNat]

/-- `Int.add_signed`: `add x y = repr (signed x + signed y)`. -/
theorem add_signed (x y : Int32) : add x y = repr (signed x + signed y) := by
  show x + y = BitVec.ofInt 32 (x.toInt + y.toInt)
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

/-- `Int.add_commut`. -/
theorem add_commut (x y : Int32) : add x y = add y x := BitVec.add_comm x y

/-- `Int.add_zero`. -/
theorem add_zero (x : Int32) : add x zero = x := BitVec.add_zero x

/-- `Int.add_zero_l`. -/
theorem add_zero_l (x : Int32) : add zero x = x := BitVec.zero_add x

/-- `Int.add_assoc`. -/
theorem add_assoc (x y z : Int32) : add (add x y) z = add x (add y z) :=
  BitVec.add_assoc x y z

/-- `Int.add_permut`. -/
theorem add_permut (x y z : Int32) : add x (add y z) = add y (add x z) := by
  show x + (y + z) = y + (x + z)
  rw [← BitVec.add_assoc, BitVec.add_comm x y, BitVec.add_assoc]

/-- `Int.add_neg_zero`: `add x (neg x) = zero`. -/
theorem add_neg_zero (x : Int32) : add x (neg x) = zero := BitVec.add_right_neg x

/-- `Int.unsigned_add_carry`. -/
theorem unsigned_add_carry (x y : Int32) :
    unsigned (add x y) =
      unsigned x + unsigned y - unsigned (add_carry x y zero) * modulus := by
  have hx := x.isLt
  have hy := y.isLt
  have hadd : (add x y).toNat = (x.toNat + y.toNat) % 2 ^ 32 := BitVec.toNat_add x y
  unfold add_carry
  rw [unsigned_zero, Int.add_zero]
  split
  · rw [unsigned_zero]
    simp only [unsigned, modulus] at *
    omega
  · rw [unsigned_one]
    simp only [unsigned, modulus] at *
    omega

/-- `Int.unsigned_add_either`. -/
theorem unsigned_add_either (x y : Int32) :
    unsigned (add x y) = unsigned x + unsigned y ∨
    unsigned (add x y) = unsigned x + unsigned y - modulus := by
  have hx := x.isLt
  have hy := y.isLt
  have hadd : (add x y).toNat = (x.toNat + y.toNat) % 2 ^ 32 := BitVec.toNat_add x y
  simp only [unsigned, modulus]
  omega

/-! ### Properties of negation -/

/-- `Int.neg_repr`: `neg (repr z) = repr (-z)`. -/
theorem neg_repr (z : Int) : neg (repr z) = repr (-z) :=
  (BitVec.ofInt_neg (w := 32) (n := z)).symm

/-- `Int.neg_zero`. -/
theorem neg_zero : neg zero = zero := by decide

/-- `Int.neg_involutive`. -/
theorem neg_involutive (x : Int32) : neg (neg x) = x := BitVec.neg_neg

/-- `Int.neg_add_distr`: `neg (add x y) = add (neg x) (neg y)`. -/
theorem neg_add_distr (x y : Int32) : neg (add x y) = add (neg x) (neg y) := by
  show -(x + y) = -x + -y
  rw [BitVec.neg_add, BitVec.sub_eq_add_neg]

/-! ### Properties of subtraction -/

/-- `Int.sub_zero_l`: `sub x zero = x`. -/
theorem sub_zero_l (x : Int32) : sub x zero = x := BitVec.sub_zero x

/-- `Int.sub_zero_r`: `sub zero x = neg x`. -/
theorem sub_zero_r (x : Int32) : sub zero x = neg x := BitVec.zero_sub x

/-- `Int.sub_add_opp`: `sub x y = add x (neg y)`. -/
theorem sub_add_opp (x y : Int32) : sub x y = add x (neg y) :=
  BitVec.sub_eq_add_neg x y

/-- `Int.sub_idem`: `sub x x = zero`. -/
theorem sub_idem (x : Int32) : sub x x = zero := BitVec.sub_self x

/-- `Int.sub_add_l`: `sub (add x y) z = add (sub x z) y`. -/
theorem sub_add_l (x y z : Int32) : sub (add x y) z = add (sub x z) y := by
  show x + y - z = x - z + y
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.add_comm y (-z), ← BitVec.add_assoc]

/-- `Int.sub_add_r`: `sub x (add y z) = add (sub x z) (neg y)`. -/
theorem sub_add_r (x y z : Int32) : sub x (add y z) = add (sub x z) (neg y) := by
  show x - (y + z) = x - z + -y
  rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg,
    BitVec.sub_eq_add_neg, BitVec.add_comm (-y) (-z), ← BitVec.add_assoc]

/-- `Int.sub_shifted`: `sub (add x z) (add y z) = sub x y`. -/
theorem sub_shifted (x y z : Int32) : sub (add x z) (add y z) = sub x y := by
  show x + z - (y + z) = x - y
  rw [BitVec.sub_eq_iff_eq_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- `Int.sub_signed`: `sub x y = repr (signed x - signed y)`. -/
theorem sub_signed (x y : Int32) : sub x y = repr (signed x - signed y) := by
  show x - y = BitVec.ofInt 32 (x.toInt - y.toInt)
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt, ← BitVec.sub_eq_add_neg]

/-- `Int.unsigned_sub_borrow`. -/
theorem unsigned_sub_borrow (x y : Int32) :
    unsigned (sub x y) =
      unsigned x - unsigned y + unsigned (sub_borrow x y zero) * modulus := by
  have hx := x.isLt
  have hy := y.isLt
  have hsub : (sub x y).toNat = (2 ^ 32 - y.toNat + x.toNat) % 2 ^ 32 :=
    BitVec.toNat_sub x y
  unfold sub_borrow
  rw [unsigned_zero, Int.sub_zero]
  split
  · rw [unsigned_one]
    simp only [unsigned, modulus] at *
    omega
  · rw [unsigned_zero]
    simp only [unsigned, modulus] at *
    omega

/-! ### Properties of multiplication -/

/-- `Int.mul_commut`. -/
theorem mul_commut (x y : Int32) : mul x y = mul y x := BitVec.mul_comm x y

/-- `Int.mul_zero`: `mul x zero = zero`. -/
theorem mul_zero (x : Int32) : mul x zero = zero := BitVec.mul_zero

/-- `Int.mul_one`. -/
theorem mul_one (x : Int32) : mul x one = x := BitVec.mul_one x

/-- `Int.mul_mone`: `mul x mone = neg x`. -/
theorem mul_mone (x : Int32) : mul x mone = neg x := by
  rw [mone_def]
  show x * -(1#32) = -x
  rw [BitVec.mul_neg, BitVec.mul_one]

/-- `Int.mul_assoc`. -/
theorem mul_assoc (x y z : Int32) : mul (mul x y) z = mul x (mul y z) :=
  BitVec.mul_assoc x y z

/-- `Int.mul_add_distr_l`: `mul (add x y) z = add (mul x z) (mul y z)`. -/
theorem mul_add_distr_l (x y z : Int32) :
    mul (add x y) z = add (mul x z) (mul y z) := BitVec.add_mul

/-- `Int.mul_add_distr_r`: `mul x (add y z) = add (mul x y) (mul x z)`. -/
theorem mul_add_distr_r (x y z : Int32) :
    mul x (add y z) = add (mul x y) (mul x z) := BitVec.mul_add

/-- `Int.neg_mul_distr_l`: `neg (mul x y) = mul (neg x) y`. -/
theorem neg_mul_distr_l (x y : Int32) : neg (mul x y) = mul (neg x) y :=
  (BitVec.neg_mul x y).symm

/-- `Int.neg_mul_distr_r`: `neg (mul x y) = mul x (neg y)`. -/
theorem neg_mul_distr_r (x y : Int32) : neg (mul x y) = mul x (neg y) :=
  (BitVec.mul_neg x y).symm

/-- `Int.mul_signed`: `mul x y = repr (signed x * signed y)`. -/
theorem mul_signed (x y : Int32) : mul x y = repr (signed x * signed y) := by
  show x * y = BitVec.ofInt 32 (x.toInt * y.toInt)
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

/-! ### Properties of division and modulus -/

/-- `Int.modu_divu`: `modu x y = sub x (mul (divu x y) y)`.
    (The `y ≠ zero` hypothesis of Integers.v is kept for name fidelity,
    though the identity holds unconditionally for `BitVec`.) -/
theorem modu_divu (x y : Int32) (_ : y ≠ zero) :
    modu x y = sub x (mul (divu x y) y) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hq : x.toNat / y.toNat * y.toNat ≤ x.toNat := Nat.div_mul_le_self _ _
  have hdm := Nat.div_add_mod x.toNat y.toNat
  rw [Nat.mul_comm] at hdm
  simp only [modu, sub, mul, divu, BitVec.toNat_umod, BitVec.toNat_sub,
    BitVec.toNat_mul, BitVec.toNat_udiv]
  have e : (2 : Nat) ^ 32 = 4294967296 := by decide
  simp only [e] at *
  have hm : x.toNat / y.toNat * y.toNat % 4294967296 = x.toNat / y.toNat * y.toNat :=
    Nat.mod_eq_of_lt (by omega)
  rw [hm]
  omega

/-- `Int.divu_one`: `divu x one = x`. -/
theorem divu_one (x : Int32) : divu x one = x := BitVec.udiv_one

/-- `Int.modu_one`: `modu x one = zero`. -/
theorem modu_one (x : Int32) : modu x one = zero := BitVec.umod_one

/-- `Int.divs_one` (Coq assumes `zwordsize > 1`; true outright at 32 bits). -/
theorem divs_one (x : Int32) : divs x one = x := BitVec.sdiv_one

/-- Normalization: `divs x y = repr (Z.quot (signed x) (signed y))` —
    Integers.v's very definition of `divs` (`Z.quot` = `Int.tdiv`).
    Holds for all inputs, including `y = zero` and `min_signed / mone`. -/
theorem divs_signed (x y : Int32) : divs x y = repr ((signed x).tdiv (signed y)) :=
  bv_sdiv_ofInt_tdiv x y

/-- `Int.mods_divs`: `mods x y = sub x (mul (divs x y) y)`. -/
theorem mods_divs (x y : Int32) : mods x y = sub x (mul (divs x y) y) :=
  bv_srem_eq 32 x y

/-- `Int.divs_mone`: signed division by minus one is negation (including
    the wrapping `min_signed / -1` case). -/
theorem divs_mone (x : Int32) : divs x mone = neg x := by
  rw [divs_signed, signed_mone]
  simp only [Int.tdiv_neg, Int.tdiv_one]
  exact (BitVec.ofInt_neg (w := 32) (n := signed x)).trans
    (congrArg neg (repr_signed x))

/-- `Int.mods_mone`: signed remainder modulo minus one is zero. -/
theorem mods_mone (x : Int32) : mods x mone = zero := by
  rw [mods_divs, divs_mone, ← neg_mul_distr_l, mul_mone, neg_involutive,
    sub_idem]

-- TODO (later slice): `divmodu2_divu_modu`, `divmods2_divs_mods`.

/-! ### Properties of bitwise and, or, xor -/

/-- `Int.and_commut`. -/
theorem and_commut (x y : Int32) : and x y = and y x := BitVec.and_comm x y

/-- `Int.and_assoc`. -/
theorem and_assoc (x y z : Int32) : and (and x y) z = and x (and y z) :=
  BitVec.and_assoc x y z

/-- `Int.and_zero`: `and x zero = zero`. -/
theorem and_zero (x : Int32) : and x zero = zero := BitVec.and_zero

/-- `Int.and_mone`: `and x mone = x`. -/
theorem and_mone (x : Int32) : and x mone = x := by
  rw [mone_allOnes]; exact BitVec.and_allOnes

/-- `Int.and_idem`. -/
theorem and_idem (x : Int32) : and x x = x := BitVec.and_self

/-- `Int.or_commut`. -/
theorem or_commut (x y : Int32) : or x y = or y x := BitVec.or_comm x y

/-- `Int.or_assoc`. -/
theorem or_assoc (x y z : Int32) : or (or x y) z = or x (or y z) :=
  BitVec.or_assoc x y z

/-- `Int.or_zero`: `or x zero = x`. -/
theorem or_zero (x : Int32) : or x zero = x := BitVec.or_zero

/-- `Int.or_mone`: `or x mone = mone`. -/
theorem or_mone (x : Int32) : or x mone = mone := by
  rw [mone_allOnes]; exact BitVec.or_allOnes

/-- `Int.or_idem`. -/
theorem or_idem (x : Int32) : or x x = x := BitVec.or_self

/-- `Int.and_or_distrib`: `and x (or y z) = or (and x y) (and x z)`. -/
theorem and_or_distrib (x y z : Int32) :
    and x (or y z) = or (and x y) (and x z) := by
  show x &&& (y ||| z) = (x &&& y) ||| (x &&& z)
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

/-- `Int.or_and_distrib`: `or x (and y z) = and (or x y) (or x z)`. -/
theorem or_and_distrib (x y z : Int32) :
    or x (and y z) = and (or x y) (or x z) := by
  show x ||| (y &&& z) = (x ||| y) &&& (x ||| z)
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

/-- `Int.and_or_absorb`: `and x (or x y) = x`. -/
theorem and_or_absorb (x y : Int32) : and x (or x y) = x := by
  show x &&& (x ||| y) = x
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- `Int.or_and_absorb`: `or x (and x y) = x`. -/
theorem or_and_absorb (x y : Int32) : or x (and x y) = x := by
  show x ||| (x &&& y) = x
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- `Int.xor_commut`. -/
theorem xor_commut (x y : Int32) : xor x y = xor y x := BitVec.xor_comm x y

/-- `Int.xor_assoc`. -/
theorem xor_assoc (x y z : Int32) : xor (xor x y) z = xor x (xor y z) :=
  BitVec.xor_assoc x y z

/-- `Int.xor_zero`: `xor x zero = x`. -/
theorem xor_zero (x : Int32) : xor x zero = x := BitVec.xor_zero

/-- `Int.xor_idem`: `xor x x = zero`. -/
theorem xor_idem (x : Int32) : xor x x = zero := BitVec.xor_self

/-- `Int.xor_zero_one`: `xor zero one = one`. -/
theorem xor_zero_one : xor zero one = one := by decide

/-- `Int.xor_one_one`: `xor one one = zero`. -/
theorem xor_one_one : xor one one = zero := by decide

/-- `Int.xor_zero_equal`: `xor x y = zero → x = y`. -/
theorem xor_zero_equal (x y : Int32) (h : xor x y = zero) : x = y := by
  have h' : x ^^^ y = 0#32 := h
  calc x = x ^^^ 0#32 := by rw [BitVec.xor_zero]
    _ = x ^^^ (x ^^^ y) := by rw [h']
    _ = (x ^^^ x) ^^^ y := (BitVec.xor_assoc x x y).symm
    _ = y := by rw [BitVec.xor_self, BitVec.zero_xor]

/-- `Int.xor_is_zero`: `eq (xor x y) zero = eq x y`. -/
theorem xor_is_zero (x y : Int32) : eq (xor x y) zero = eq x y := by
  by_cases h : x = y
  · subst h
    have hz : xor x x = zero := xor_idem x
    rw [hz, eq_true, eq_true]
  · have hne : xor x y ≠ zero := fun hc => h (xor_zero_equal x y hc)
    rw [eq_false _ _ hne, eq_false _ _ h]

/-! ### Properties of bitwise complement -/

/-- Normalization: `not` is `BitVec` complement. (No Integers.v
    counterpart; Coq proves the analogous `bits_not`.) -/
theorem not_def (x : Int32) : not x = ~~~x := by
  show x ^^^ mone = ~~~x
  rw [mone_allOnes, BitVec.xor_allOnes]

/-- `Int.not_involutive`. -/
theorem not_involutive (x : Int32) : not (not x) = x := by
  rw [not_def, not_def, BitVec.not_not]

/-- `Int.not_zero`: `not zero = mone`. -/
theorem not_zero : not zero = mone := by decide

/-- `Int.not_mone`: `not mone = zero`. -/
theorem not_mone : not mone = zero := by decide

/-- `Int.not_or_and_not`: `not (or x y) = and (not x) (not y)`. -/
theorem not_or_and_not (x y : Int32) : not (or x y) = and (not x) (not y) := by
  simp only [not_def]
  show ~~~(x ||| y) = ~~~x &&& ~~~y
  exact BitVec.not_or

/-- `Int.not_and_or_not`: `not (and x y) = or (not x) (not y)`. -/
theorem not_and_or_not (x y : Int32) : not (and x y) = or (not x) (not y) := by
  simp only [not_def]
  show ~~~(x &&& y) = ~~~x ||| ~~~y
  exact BitVec.not_and

/-- `Int.and_not_self`: `and x (not x) = zero`. -/
theorem and_not_self (x : Int32) : and x (not x) = zero := by
  rw [not_def]; exact BitVec.and_not_self x

/-- `Int.or_not_self`: `or x (not x) = mone`. -/
theorem or_not_self (x : Int32) : or x (not x) = mone := by
  rw [not_def, mone_allOnes]; exact BitVec.or_not_self x

/-- `Int.xor_not_self`: `xor x (not x) = mone`. -/
theorem xor_not_self (x : Int32) : xor x (not x) = mone := by
  rw [not_def, mone_allOnes]
  show x ^^^ ~~~x = BitVec.allOnes 32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_allOnes, hi,
    decide_true, Bool.true_and]
  cases x.getLsbD i <;> rfl

/-- `Int.not_neg`: `not x = add (neg x) mone`. -/
theorem not_neg (x : Int32) : not x = add (neg x) mone := by
  rw [not_def, mone_def]
  show ~~~x = -x + -(1#32)
  rw [BitVec.not_eq_neg_add, BitVec.sub_eq_add_neg]

/-- `Int.neg_not`: `neg x = add (not x) one`. -/
theorem neg_not (x : Int32) : neg x = add (not x) one := by
  rw [not_def]
  show -x = ~~~x + 1#32
  exact BitVec.neg_eq_not_add x

/-! ### Properties of shifts -/

/-- `Int.shl_zero`: `shl x zero = x`. -/
theorem shl_zero (x : Int32) : shl x zero = x := by
  show x <<< (0#32) = x
  exact BitVec.shiftLeft_zero'

/-- `Int.shru_zero`: `shru x zero = x`. -/
theorem shru_zero (x : Int32) : shru x zero = x := by
  show x >>> (0#32) = x
  rw [BitVec.ushiftRight_eq']
  simp [BitVec.ushiftRight_zero]

/-- `Int.shr_zero`: `shr x zero = x`. -/
theorem shr_zero (x : Int32) : shr x zero = x := by
  show BitVec.sshiftRight' x (0#32) = x
  rw [BitVec.sshiftRight'_ofNat_eq_sshiftRight]
  simp [BitVec.sshiftRight]

/-! ### Bit-level properties — Integers.v section "Bit-level properties"

  CompCert defines `testbit x i := Z.testbit (unsigned x) i` with a `Z`
  bit index; we use `Nat` indices and `BitVec.getLsbD`, which agrees with
  the Coq definition for every `i ≥ 0`. Coq's `bits_below` (bits at
  negative indices are `false`) has no `Nat` counterpart and is dropped.
  Where Integers.v writes `unsigned y` for a shift amount or bit index,
  the `Nat` form `BitVec.toNat` appears instead (`unsigned` is exactly
  its coercion to `Int`). -/

/-- `Int.testbit`: bit `i` of the unsigned interpretation. -/
def testbit (x : Int32) (i : Nat) : Bool := x.getLsbD i

/-- `Int.testbit_repr`, restricted to the nonnegative inputs (as `Nat`;
    core Lean has no `Int.testBit`). -/
theorem testbit_repr (x : Nat) (i : Nat) (h : i < wordsize) :
    testbit (repr x) i = x.testBit i := by
  have h' : i < 32 := h
  show (BitVec.ofInt 32 (x : Int)).getLsbD i = x.testBit i
  rw [BitVec.ofInt_natCast, BitVec.getLsbD_ofNat]
  simp [h']

/-- `Int.same_bits_eq`: bit-level extensionality. -/
theorem same_bits_eq (x y : Int32)
    (h : ∀ i : Nat, i < wordsize → testbit x i = testbit y i) : x = y :=
  BitVec.eq_of_getLsbD_eq fun i hi => h i hi

/-- `Int.bits_above`: bits at or above the wordsize are `false`. -/
theorem bits_above (x : Int32) (i : Nat) (h : wordsize ≤ i) :
    testbit x i = false :=
  BitVec.getLsbD_of_ge x i h

/-- `Int.bits_zero`. -/
theorem bits_zero (i : Nat) : testbit zero i = false := by
  simp [testbit, zero_def]

/-- `Int.bits_one`: only bit 0 of `one` is set. -/
theorem bits_one (n : Nat) : testbit one n = decide (n = 0) := by
  simp [testbit, one_def]

/-- `Int.bits_mone`: all in-range bits of `mone` are set. -/
theorem bits_mone (i : Nat) (h : i < wordsize) : testbit mone i = true := by
  have h' : i < 32 := h
  show mone.getLsbD i = true
  rw [mone_allOnes, BitVec.getLsbD_allOnes]
  exact decide_eq_true h'

/-- `Int.sign_bit_of_unsigned`: the top bit reads the sign. -/
theorem sign_bit_of_unsigned (x : Int32) :
    testbit x (wordsize - 1) =
      if unsigned x < half_modulus then false else true := by
  show x.getLsbD (32 - 1) = if (x.toNat : Int) < 2147483648 then false else true
  rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
  have e : (2 : Nat) ^ (32 - 1) = 2147483648 := by decide
  by_cases h : (x.toNat : Int) < 2147483648
  · rw [if_pos h]
    have hn : ¬ (2 ^ (32 - 1) ≤ x.toNat) := by omega
    simp [hn]
  · rw [if_neg h]
    have hp : 2 ^ (32 - 1) ≤ x.toNat := by omega
    simp [hp]

/-- `Int.bits_and`. (Coq restricts to in-range `i`; here unconditional,
    both sides being `false` above the wordsize.) -/
theorem bits_and (x y : Int32) (i : Nat) :
    testbit (and x y) i = (testbit x i && testbit y i) :=
  BitVec.getLsbD_and

/-- `Int.bits_or`. -/
theorem bits_or (x y : Int32) (i : Nat) :
    testbit (or x y) i = (testbit x i || testbit y i) :=
  BitVec.getLsbD_or

/-- `Int.bits_xor`. -/
theorem bits_xor (x y : Int32) (i : Nat) :
    testbit (xor x y) i = (testbit x i ^^ testbit y i) :=
  BitVec.getLsbD_xor

/-- `Int.bits_not`. -/
theorem bits_not (x : Int32) (i : Nat) (h : i < wordsize) :
    testbit (not x) i = !(testbit x i) := by
  have h' : i < 32 := h
  rw [not_def]
  show (~~~x).getLsbD i = !(x.getLsbD i)
  simp [h']

-- TODO: `bits_signed`, `bits_le` — need an `Int.testBit` / `Nat.testBit`
-- comparison theory not available in core Lean.

/-- `Int.bits_shl`. -/
theorem bits_shl (x y : Int32) (i : Nat) (h : i < wordsize) :
    testbit (shl x y) i =
      if i < y.toNat then false else testbit x (i - y.toNat) := by
  have h' : i < 32 := h
  show (x <<< y).getLsbD i =
    if i < y.toNat then false else x.getLsbD (i - y.toNat)
  rw [BitVec.getLsbD_shiftLeft']
  by_cases hc : i < y.toNat
  · rw [if_pos hc]; simp [hc]
  · rw [if_neg hc]; simp [hc, h']

/-- `Int.bits_shru` (Coq's in-range hypothesis is kept for name
    fidelity; with `Nat` indices the identity holds unconditionally). -/
theorem bits_shru (x y : Int32) (i : Nat) (_h : i < wordsize) :
    testbit (shru x y) i =
      if i + y.toNat < wordsize then testbit x (i + y.toNat) else false := by
  show (x >>> y).getLsbD i =
    if i + y.toNat < 32 then x.getLsbD (i + y.toNat) else false
  rw [BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
  by_cases hc : i + y.toNat < 32
  · rw [if_pos hc, Nat.add_comm]
  · rw [if_neg hc]
    exact BitVec.getLsbD_of_ge x _ (by omega)

/-- `Int.bits_shr`: the arithmetic shift replicates the sign bit. -/
theorem bits_shr (x y : Int32) (i : Nat) (h : i < wordsize) :
    testbit (shr x y) i =
      testbit x (if i + y.toNat < wordsize then i + y.toNat
                 else wordsize - 1) := by
  have h' : i < 32 := h
  show (BitVec.sshiftRight' x y).getLsbD i =
    x.getLsbD (if i + y.toNat < 32 then i + y.toNat else 32 - 1)
  rw [BitVec.getLsbD_sshiftRight', BitVec.msb_eq_getLsbD_last]
  have hn : ¬ (32 ≤ i) := by omega
  simp only [hn, decide_false, Bool.not_false, Bool.true_and]
  rw [Nat.add_comm y.toNat i]
  by_cases hc : i + y.toNat < 32
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc]

/-! ### Shift composition — Integers.v shift theorems -/

/-- `Int.ltu_inv` (the `0 ≤` half is `unsigned_range`). -/
theorem ltu_inv (x y : Int32) (h : ltu x y = true) :
    unsigned x < unsigned y := by
  simp only [ltu, BitVec.ult_eq_decide, decide_eq_true_eq] at h
  simp only [unsigned]
  omega

/-- `Int.ltu_iwordsize_inv`, in `Nat` form: a shift amount below
    `iwordsize` is a `Nat` below the wordsize. -/
theorem ltu_iwordsize_inv (x : Int32) (h : ltu x iwordsize = true) :
    x.toNat < wordsize := by
  simp only [ltu, BitVec.ult_eq_decide, decide_eq_true_eq] at h
  have e : iwordsize.toNat = 32 := by decide
  rw [e] at h
  exact h

/-- `Int.and_shl`. -/
theorem and_shl (x y n : Int32) :
    and (shl x n) (shl y n) = shl (and x y) n := by
  show (x <<< n) &&& (y <<< n) = (x &&& y) <<< n
  simp only [BitVec.shiftLeft_eq']
  exact (BitVec.shiftLeft_and_distrib x y n.toNat).symm

/-- `Int.or_shl`. -/
theorem or_shl (x y n : Int32) :
    or (shl x n) (shl y n) = shl (or x y) n := by
  show (x <<< n) ||| (y <<< n) = (x ||| y) <<< n
  simp only [BitVec.shiftLeft_eq']
  exact (BitVec.shiftLeft_or_distrib x y n.toNat).symm

/-- `Int.xor_shl`. -/
theorem xor_shl (x y n : Int32) :
    xor (shl x n) (shl y n) = shl (xor x y) n := by
  show (x <<< n) ^^^ (y <<< n) = (x ^^^ y) <<< n
  simp only [BitVec.shiftLeft_eq']
  exact (BitVec.shiftLeft_xor_distrib x y n.toNat).symm

/-- `Int.and_shru`. -/
theorem and_shru (x y n : Int32) :
    and (shru x n) (shru y n) = shru (and x y) n := by
  show (x >>> n) &&& (y >>> n) = (x &&& y) >>> n
  simp only [BitVec.ushiftRight_eq']
  exact (BitVec.ushiftRight_and_distrib x y n.toNat).symm

/-- `Int.or_shru`. -/
theorem or_shru (x y n : Int32) :
    or (shru x n) (shru y n) = shru (or x y) n := by
  show (x >>> n) ||| (y >>> n) = (x ||| y) >>> n
  simp only [BitVec.ushiftRight_eq']
  exact (BitVec.ushiftRight_or_distrib x y n.toNat).symm

/-- `Int.xor_shru`. -/
theorem xor_shru (x y n : Int32) :
    xor (shru x n) (shru y n) = shru (xor x y) n := by
  show (x >>> n) ^^^ (y >>> n) = (x ^^^ y) >>> n
  simp only [BitVec.ushiftRight_eq']
  exact (BitVec.ushiftRight_xor_distrib x y n.toNat).symm

/-- `Int.shl_shl` (the third hypothesis is kept for name fidelity; at
    wordsize 32 it follows from the first two). -/
theorem shl_shl (x y z : Int32)
    (hy : ltu y iwordsize = true) (hz : ltu z iwordsize = true)
    (_ : ltu (add y z) iwordsize = true) :
    shl (shl x y) z = shl x (add y z) := by
  have hy' : y.toNat < 32 := ltu_iwordsize_inv y hy
  have hz' : z.toNat < 32 := ltu_iwordsize_inv z hz
  show x <<< y <<< z = x <<< (y + z)
  rw [BitVec.shiftLeft_shiftLeft', BitVec.shiftLeft_eq' (x := x) (y := y + z)]
  congr 1
  rw [BitVec.toNat_add]
  exact (Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le (by omega) (by decide : (64 : Nat) ≤ 2 ^ 32))).symm

/-- `Int.shru_shru`. -/
theorem shru_shru (x y z : Int32)
    (hy : ltu y iwordsize = true) (hz : ltu z iwordsize = true)
    (_ : ltu (add y z) iwordsize = true) :
    shru (shru x y) z = shru x (add y z) := by
  have hy' : y.toNat < 32 := ltu_iwordsize_inv y hy
  have hz' : z.toNat < 32 := ltu_iwordsize_inv z hz
  show x >>> y >>> z = x >>> (y + z)
  rw [BitVec.ushiftRight_eq' x y, BitVec.ushiftRight_eq' (x >>> y.toNat) z,
    BitVec.ushiftRight_eq' x (y + z), ← BitVec.shiftRight_add]
  congr 1
  rw [BitVec.toNat_add]
  exact (Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le (by omega) (by decide : (64 : Nat) ≤ 2 ^ 32))).symm

/-- `Int.shr_shr`. -/
theorem shr_shr (x y z : Int32)
    (hy : ltu y iwordsize = true) (hz : ltu z iwordsize = true)
    (_ : ltu (add y z) iwordsize = true) :
    shr (shr x y) z = shr x (add y z) := by
  have hy' : y.toNat < 32 := ltu_iwordsize_inv y hy
  have hz' : z.toNat < 32 := ltu_iwordsize_inv z hz
  show BitVec.sshiftRight' (BitVec.sshiftRight' x y) z =
    BitVec.sshiftRight' x (y + z)
  rw [BitVec.sshiftRight_eq', BitVec.sshiftRight_eq', BitVec.sshiftRight_eq',
    ← BitVec.sshiftRight_add]
  congr 1
  rw [BitVec.toNat_add]
  exact (Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le (by omega) (by decide : (64 : Nat) ≤ 2 ^ 32))).symm

/-! ### Powers of two — Integers.v `is_power2`, `one_bits`, and the
  relation between shifts and multiplications/divisions by powers of 2 -/

/-- `Int.shl_mul_two_p`: `shl x y = mul x (repr (two_p (unsigned y)))`. -/
theorem shl_mul_two_p (x y : Int32) :
    shl x y = mul x (repr ((2 ^ y.toNat : Nat) : Int)) := by
  show x <<< y = x * BitVec.ofInt 32 ((2 ^ y.toNat : Nat) : Int)
  rw [BitVec.ofInt_natCast, BitVec.shiftLeft_eq' (x := x) (y := y),
    BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]

/-- `Int.shl_mul`: `shl x y = mul x (shl one y)`. -/
theorem shl_mul (x y : Int32) : shl x y = mul x (shl one y) := by
  show x <<< y = x * (1#32 <<< y)
  rw [BitVec.shiftLeft_eq' (x := x) (y := y),
    BitVec.shiftLeft_eq' (x := 1#32) (y := y),
    BitVec.shiftLeft_eq_mul_twoPow]
  rfl

/-- `Int.is_power2`: `some (repr i)` when `unsigned x = 2^i`, else
    `none`. (Coq uses `Z_is_power2`; here the power-of-two test is
    `x.toNat = 2 ^ x.toNat.log2`.) -/
def is_power2 (x : Int32) : Option Int32 :=
  if x.toNat = 2 ^ x.toNat.log2 then some (repr (x.toNat.log2 : Int)) else none

private theorem is_power2_sound (n logn : Int32) (h : is_power2 n = some logn) :
    n.toNat = 2 ^ logn.toNat ∧ logn.toNat < 32 := by
  unfold is_power2 at h
  by_cases hp : n.toNat = 2 ^ n.toNat.log2
  · rw [if_pos hp] at h
    have hlog : n.toNat.log2 < 32 := by
      cases Nat.lt_or_ge n.toNat.log2 32 with
      | inl hk => exact hk
      | inr hk =>
        have h32 : (2 : Nat) ^ 32 ≤ 2 ^ n.toNat.log2 :=
          Nat.pow_le_pow_right (by decide) hk
        have := n.isLt
        omega
    have hlogn : logn = repr (n.toNat.log2 : Int) := (Option.some.inj h).symm
    have htoNat : logn.toNat = n.toNat.log2 := by
      rw [hlogn]
      simp only [repr, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlog (by decide))
    rw [htoNat]
    exact ⟨hp, hlog⟩
  · rw [if_neg hp] at h
    exact absurd h (by simp)

/-- `Int.is_power2_rng`: the log is in `[0, wordsize)`. -/
theorem is_power2_rng (n logn : Int32) (h : is_power2 n = some logn) :
    0 ≤ unsigned logn ∧ unsigned logn < (wordsize : Int) := by
  obtain ⟨-, hlt⟩ := is_power2_sound n logn h
  show (0 : Int) ≤ (logn.toNat : Int) ∧ (logn.toNat : Int) < 32
  omega

/-- `Int.is_power2_range`: `ltu logn iwordsize = true`. -/
theorem is_power2_range (n logn : Int32) (h : is_power2 n = some logn) :
    ltu logn iwordsize = true := by
  obtain ⟨-, hlt⟩ := is_power2_sound n logn h
  show BitVec.ult logn iwordsize = true
  rw [BitVec.ult_eq_decide]
  have e : iwordsize.toNat = 32 := by decide
  rw [e]
  simpa using hlt

/-- `Int.is_power2_correct`: `unsigned n = two_p (unsigned logn)`
    (exponent in `Nat` form). -/
theorem is_power2_correct (n logn : Int32) (h : is_power2 n = some logn) :
    unsigned n = 2 ^ logn.toNat := by
  obtain ⟨he, -⟩ := is_power2_sound n logn h
  simp only [unsigned, he]
  exact Int.natCast_pow 2 logn.toNat

/-- `Int.is_power2_two_p`. -/
theorem is_power2_two_p (n : Nat) (h : n < wordsize) :
    is_power2 (repr ((2 ^ n : Nat) : Int)) = some (repr (n : Int)) := by
  have h' : n < 32 := h
  have ht : (repr ((2 ^ n : Nat) : Int)).toNat = 2 ^ n := by
    simp only [repr, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt ((Nat.pow_lt_pow_iff_right (by decide)).mpr h')
  unfold is_power2
  rw [ht, Nat.log2_two_pow]
  simp

/-- `Int.mul_pow2`: multiplication by a power of two is a left shift. -/
theorem mul_pow2 (x n logn : Int32) (h : is_power2 n = some logn) :
    mul x n = shl x logn := by
  obtain ⟨he, hlt⟩ := is_power2_sound n logn h
  rw [shl_mul_two_p]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [repr, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  rw [he]
  exact (Nat.mod_eq_of_lt ((Nat.pow_lt_pow_iff_right (by decide)).mpr hlt)).symm

/-- `Int.shru_div_two_p`: `shru x y = repr (unsigned x / two_p (unsigned y))`. -/
theorem shru_div_two_p (x y : Int32) :
    shru x y = repr (unsigned x / ((2 ^ y.toNat : Nat) : Int)) := by
  rw [show unsigned x / ((2 ^ y.toNat : Nat) : Int)
        = ((x.toNat / 2 ^ y.toNat : Nat) : Int) from rfl]
  show x >>> y = BitVec.ofInt 32 ((x.toNat / 2 ^ y.toNat : Nat) : Int)
  rw [BitVec.ofInt_natCast, BitVec.ushiftRight_eq']
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)).symm

/-- `Int.shr_div_two_p`: `shr x y = repr (signed x / two_p (unsigned y))`
    (`Z.div` is floor division, matching Lean's `Int` `/`). -/
theorem shr_div_two_p (x y : Int32) :
    shr x y = repr (signed x / ((2 ^ y.toNat : Nat) : Int)) := by
  have h : (BitVec.sshiftRight' x y).toInt = x.toInt >>> y.toNat :=
    BitVec.toInt_sshiftRight'
  rw [Int.shiftRight_eq_div_pow] at h
  show BitVec.sshiftRight' x y = BitVec.ofInt 32 (x.toInt / ((2 ^ y.toNat : Nat) : Int))
  rw [← h, BitVec.ofInt_toInt]

/-- `Int.divu_pow2`: unsigned division by a power of two is a logical
    right shift. -/
theorem divu_pow2 (x n logn : Int32) (h : is_power2 n = some logn) :
    divu x n = shru x logn := by
  obtain ⟨he, hlt⟩ := is_power2_sound n logn h
  have hn : n = BitVec.twoPow 32 logn.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_twoPow_of_lt hlt, he]
  show x / n = x >>> logn
  rw [hn, BitVec.udiv_twoPow_eq_of_lt hlt, BitVec.ushiftRight_eq']

/-- `Int.divs_pow2`: signed division by a power of two is `shrx`. -/
theorem divs_pow2 (x n logn : Int32) (h : is_power2 n = some logn) :
    divs x n = shrx x logn := by
  obtain ⟨he, hlt⟩ := is_power2_sound n logn h
  have hn : n = shl one logn := by
    apply BitVec.eq_of_toNat_eq
    rw [he, show shl one logn = BitVec.twoPow 32 logn.toNat
          from BitVec.shiftLeft_eq' (x := one) (y := logn),
      BitVec.toNat_twoPow_of_lt hlt]
  show divs x n = divs x (shl one logn)
  rw [← hn]

/-- `Int.modu_and`: unsigned modulus by `2^n` is masking with `2^n - 1`. -/
theorem modu_and (x n logn : Int32) (h : is_power2 n = some logn) :
    modu x n = and x (sub n one) := by
  obtain ⟨he, hlt⟩ := is_power2_sound n logn h
  have hp := Nat.two_pow_pos logn.toNat
  apply BitVec.eq_of_toNat_eq
  show (x % n).toNat = (x &&& (n - 1#32)).toNat
  have hsub : (n - 1#32).toNat = 2 ^ logn.toNat - 1 := by
    have h1 : (n - 1#32).toNat = (2 ^ 32 - (1#32).toNat + n.toNat) % 2 ^ 32 :=
      BitVec.toNat_sub n 1#32
    have h2 : (2 : Nat) ^ logn.toNat < 2 ^ 32 :=
      (Nat.pow_lt_pow_iff_right (by decide)).mpr hlt
    rw [h1, he]
    have e : (1#32).toNat = 1 := rfl
    rw [e]
    omega
  rw [BitVec.toNat_umod, BitVec.toNat_and, hsub, he, nat_and_two_pow_sub_one]

/-! ### Properties of `shrx` (signed division by a power of 2) —
  Integers.v `shrx_zero`, `shrx_shr`, `shrx_carry` -/

/-- `Int.shrx_zero` (Coq assumes `zwordsize > 1`; true outright). -/
theorem shrx_zero (x : Int32) : shrx x zero = x := by
  show divs x (shl one zero) = x
  rw [shl_zero, divs_one]

/-- `Int.shrx_shr`: `shrx` as an arithmetic shift of a corrected
    dividend (for shift amounts `< zwordsize - 1`). -/
theorem shrx_shr (x y : Int32) (h : ltu y (repr 31) = true) :
    shrx x y = shr (if lt x zero then add x (sub (shl one y) one) else x) y := by
  have hy : y.toNat < 31 := by
    have h1 := ltu_inv y (repr 31) h
    have e : unsigned (repr 31) = 31 := by decide
    rw [e] at h1
    simp only [unsigned] at h1
    omega
  have hp1 : 0 < (2 : Nat) ^ y.toNat := Nat.two_pow_pos _
  have hp2 : (2 : Nat) ^ y.toNat ≤ 2 ^ 30 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hone : shl one y = repr ((2 ^ y.toNat : Nat) : Int) := by
    rw [shl_mul_two_p, mul_commut, mul_one]
  have hsp : (shl one y).toInt = ((2 ^ y.toNat : Nat) : Int) := by
    rw [hone]
    exact signed_repr _ (by simp only [min_signed]; omega)
      (by simp only [max_signed]; omega)
  have hL : shrx x y = repr ((signed x).tdiv ((2 ^ y.toNat : Nat) : Int)) := by
    show divs x (shl one y) = _
    rw [divs_signed]
    show repr ((signed x).tdiv ((shl one y).toInt)) = _
    rw [hsp]
  have hsx : -2147483648 ≤ x.toInt ∧ x.toInt ≤ 2147483647 := signed_range x
  by_cases hx : lt x zero = true
  · have hxi : x.toInt < 0 := by
      have h1 := hx
      rw [show lt x zero = decide (x.toInt < (zero : Int32).toInt)
            from BitVec.slt_eq_decide,
        show (zero : Int32).toInt = 0 from by decide] at h1
      exact of_decide_eq_true h1
    rw [if_pos hx]
    have hsm : (shl one y - one).toInt = ((2 ^ y.toNat : Nat) : Int) - 1 := by
      rw [BitVec.toInt_sub, hsp, show (one : Int32).toInt = 1 from by decide]
      apply Int.bmod_eq_of_le <;> omega
    have haddi : (x + (shl one y - one)).toInt
        = x.toInt + ((2 ^ y.toNat : Nat) : Int) - 1 := by
      rw [BitVec.toInt_add, hsm, Int.add_sub_assoc]
      apply Int.bmod_eq_of_le <;> omega
    rw [hL, shr_div_two_p,
      show signed (add x (sub (shl one y) one))
        = x.toInt + ((2 ^ y.toNat : Nat) : Int) - 1 from haddi,
      show (signed x) = x.toInt from rfl,
      int_tdiv_eq_of_neg (by omega) hxi]
  · have hxi : 0 ≤ x.toInt := by
      have h1 := hx
      rw [show lt x zero = decide (x.toInt < (zero : Int32).toInt)
            from BitVec.slt_eq_decide,
        show (zero : Int32).toInt = 0 from by decide] at h1
      simp only [decide_eq_true_eq] at h1
      omega
    rw [if_neg hx, hL, shr_div_two_p]
    congr 1
    exact Int.tdiv_eq_ediv_of_nonneg hxi

/-- `Int.shrx_carry`: `shrx x y = add (shr x y) (shr_carry x y)`. -/
theorem shrx_carry (x y : Int32) (h : ltu y (repr 31) = true) :
    shrx x y = add (shr x y) (shr_carry x y) := by
  have hy : y.toNat < 31 := by
    have h1 := ltu_inv y (repr 31) h
    have e : unsigned (repr 31) = 31 := by decide
    rw [e] at h1
    simp only [unsigned] at h1
    omega
  have hp1 : 0 < (2 : Nat) ^ y.toNat := Nat.two_pow_pos _
  have hp2 : (2 : Nat) ^ y.toNat ≤ 2 ^ 30 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : (0 : Int) < ((2 ^ y.toNat : Nat) : Int) := by omega
  have hone : shl one y = repr ((2 ^ y.toNat : Nat) : Int) := by
    rw [shl_mul_two_p, mul_commut, mul_one]
  have hsp : (shl one y).toInt = ((2 ^ y.toNat : Nat) : Int) := by
    rw [hone]
    exact signed_repr _ (by simp only [min_signed]; omega)
      (by simp only [max_signed]; omega)
  have hL : shrx x y = repr ((signed x).tdiv ((2 ^ y.toNat : Nat) : Int)) := by
    show divs x (shl one y) = _
    rw [divs_signed]
    show repr ((signed x).tdiv ((shl one y).toInt)) = _
    rw [hsp]
  have hmask : (and x (sub (shl one y) one)).toNat = x.toNat % 2 ^ y.toNat := by
    show (x &&& (shl one y - one)).toNat = _
    have hsub : (shl one y - one).toNat = 2 ^ y.toNat - 1 := by
      have h1 : (shl one y - one).toNat
          = (2 ^ 32 - (1#32).toNat + (shl one y).toNat) % 2 ^ 32 :=
        BitVec.toNat_sub (shl one y) one
      have h2 : (shl one y).toNat = 2 ^ y.toNat := by
        rw [hone]
        show (BitVec.ofInt 32 ((2 ^ y.toNat : Nat) : Int)).toNat = 2 ^ y.toNat
        rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      have e : (1#32).toNat = 1 := rfl
      rw [h1, h2, e]
      omega
    rw [BitVec.toNat_and, hsub, nat_and_two_pow_sub_one]
  have hdvd : ((2 ^ y.toNat : Nat) : Int) ∣ signed x ↔ x.toNat % 2 ^ y.toNat = 0 :=
    bv_toInt_dvd_iff x (by omega)
  have hcarry : shr_carry x y
      = repr (if 0 ≤ signed x ∨ ((2 ^ y.toNat : Nat) : Int) ∣ signed x
              then 0 else 1) := by
    unfold shr_carry
    by_cases hneg : lt x zero = true
    · have hxi : signed x < 0 := by
        have h1 := hneg
        rw [show lt x zero = decide (x.toInt < (zero : Int32).toInt)
              from BitVec.slt_eq_decide,
          show (zero : Int32).toInt = 0 from by decide] at h1
        exact of_decide_eq_true h1
      by_cases hm : x.toNat % 2 ^ y.toNat = 0
      · have hz : and x (sub (shl one y) one) = zero := by
          apply BitVec.eq_of_toNat_eq
          rw [hmask, hm]
          rfl
        rw [hneg, hz, eq_true]
        simp only [Bool.not_true, Bool.and_false]
        rw [if_neg Bool.false_ne_true, if_pos (Or.inr (hdvd.mpr hm))]
        rfl
      · have hz : and x (sub (shl one y) one) ≠ zero := by
          intro hc
          apply hm
          have h1 := congrArg BitVec.toNat hc
          rw [hmask] at h1
          exact h1
        rw [hneg, eq_false _ _ hz]
        simp only [Bool.not_false, Bool.and_self]
        rw [if_pos trivial,
          if_neg (by
            rintro (h1 | h1)
            · have h2 : x.toInt < 0 := hxi
              have h3 : 0 ≤ x.toInt := h1
              omega
            · exact hm (hdvd.mp h1))]
        rfl
    · have hxi : 0 ≤ signed x := by
        have h1 := hneg
        rw [show lt x zero = decide (x.toInt < (zero : Int32).toInt)
              from BitVec.slt_eq_decide,
          show (zero : Int32).toInt = 0 from by decide] at h1
        simp only [decide_eq_true_eq] at h1
        show (0 : Int) ≤ x.toInt
        omega
      rw [Bool.not_eq_true] at hneg
      rw [hneg]
      simp only [Bool.false_and]
      rw [if_neg Bool.false_ne_true, if_pos (Or.inl hxi)]
      rfl
  rw [hL, Int.tdiv_eq_ediv, Int.sign_eq_one_of_pos hpos, shr_div_two_p, hcarry]
  exact BitVec.ofInt_add _ _

/-- `Int.one_bits`: the (increasing) list of set bit positions, as
    machine integers (Coq: `map repr (Z_one_bits wordsize (unsigned x) 0)`). -/
def one_bits (x : Int32) : List Int32 :=
  ((List.range wordsize).filter (fun j => testbit x j)).map
    (fun j : Nat => repr (j : Int))

/-- `Int.one_bits_range`: every element is a valid shift amount. -/
theorem one_bits_range (x i : Int32) (h : i ∈ one_bits x) :
    ltu i iwordsize = true := by
  simp only [one_bits, List.mem_map, List.mem_filter, List.mem_range] at h
  obtain ⟨j, ⟨hj, -⟩, rfl⟩ := h
  show BitVec.ult (repr (j : Int)) iwordsize = true
  rw [BitVec.ult_eq_decide]
  have e : iwordsize.toNat = 32 := by decide
  have hj' : j < 32 := hj
  have ej : (repr (j : Int)).toNat = j := by
    simp only [repr, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hj' (by decide))
  rw [e, ej]
  simpa using hj'

-- TODO: `one_bits_decomp` (x is the sum of `shl one` over `one_bits x`) —
-- needs the `Z_one_bits` summation theory.

/-! ### Rotates — Integers.v `rol`, `ror`, `rolm`

  CompCert rotates by `unsigned y mod zwordsize`; `BitVec.rotateLeft`/
  `rotateRight` rotate by `r % w`, so rotating by `y.toNat` matches. -/

/-- `Int.rol`: rotate left by `unsigned y mod wordsize`. -/
def rol (x y : Int32) : Int32 := x.rotateLeft y.toNat
/-- `Int.ror`: rotate right by `unsigned y mod wordsize`. -/
def ror (x y : Int32) : Int32 := x.rotateRight y.toNat
/-- `Int.rolm`: rotate left then mask. -/
def rolm (x a m : Int32) : Int32 := and (rol x a) m

/-- `Int.bits_rol`: Coq's `testbit x ((i - unsigned y) mod zwordsize)`,
    with the subtraction shifted by `wordsize` to stay in `Nat`. -/
theorem bits_rol (x y : Int32) (i : Nat) (h : i < wordsize) :
    testbit (rol x y) i =
      testbit x ((i + wordsize - y.toNat % wordsize) % wordsize) := by
  have h' : i < 32 := h
  show (x.rotateLeft y.toNat).getLsbD i =
    x.getLsbD ((i + 32 - y.toNat % 32) % 32)
  rw [BitVec.getLsbD_rotateLeft]
  by_cases hc : i < y.toNat % 32
  · simp only [hc, decide_true, cond_true]
    congr 1
    omega
  · simp only [hc, decide_false, cond_false, h', decide_true, Bool.true_and]
    congr 1
    omega

/-- `Int.bits_ror`. -/
theorem bits_ror (x y : Int32) (i : Nat) (h : i < wordsize) :
    testbit (ror x y) i = testbit x ((i + y.toNat) % wordsize) := by
  have h' : i < 32 := h
  show (x.rotateRight y.toNat).getLsbD i = x.getLsbD ((i + y.toNat) % 32)
  rw [BitVec.getLsbD_rotateRight]
  by_cases hc : i < 32 - y.toNat % 32
  · simp only [hc, decide_true, cond_true]
    congr 1
    omega
  · simp only [hc, decide_false, cond_false, h', decide_true, Bool.true_and]
    congr 1
    omega

/-- `Int.rol_zero`. -/
theorem rol_zero (x : Int32) : rol x zero = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [rol, zero_def, hi]

/-- `Int.rol_and`. -/
theorem rol_and (x y n : Int32) :
    rol (and x y) n = and (rol x n) (rol y n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [rol, and, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_and]
  by_cases hc : i < n.toNat % 32 <;> simp [hc, hi]

/-- `Int.rol_or`. -/
theorem rol_or (x y n : Int32) :
    rol (or x y) n = or (rol x n) (rol y n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [rol, or, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_or]
  by_cases hc : i < n.toNat % 32 <;> simp [hc, hi]

/-- `Int.rol_xor`. -/
theorem rol_xor (x y n : Int32) :
    rol (xor x y) n = xor (rol x n) (rol y n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [rol, xor, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_xor]
  by_cases hc : i < n.toNat % 32 <;> simp [hc, hi]

/-- `Int.rol_rol` (Coq's `zwordsize ∣ modulus` hypothesis holds
    outright at wordsize 32 and is dropped). -/
theorem rol_rol (x n m : Int32) :
    rol (rol x n) m = rol x (modu (add n m) iwordsize) := by
  apply same_bits_eq
  intro i hi
  have hi' : i < 32 := hi
  have hlt : (i + wordsize - m.toNat % wordsize) % wordsize < wordsize :=
    Nat.mod_lt _ (by decide)
  rw [bits_rol _ _ _ hi, bits_rol _ _ _ hlt, bits_rol _ _ _ hi]
  have hm : (modu (add n m) iwordsize).toNat = (n.toNat + m.toNat) % 32 := by
    show ((n + m) % iwordsize).toNat = _
    rw [BitVec.toNat_umod, BitVec.toNat_add]
    have e : iwordsize.toNat = 32 := by decide
    rw [e]
    omega
  rw [hm]
  simp only [wordsize]
  congr 1
  omega

/-- `Int.rolm_zero`. -/
theorem rolm_zero (x m : Int32) : rolm x zero m = and x m := by
  rw [rolm, rol_zero]

/-- `Int.rolm_rolm` (the `zwordsize ∣ modulus` hypothesis is dropped,
    as in `rol_rol`). -/
theorem rolm_rolm (x n1 m1 n2 m2 : Int32) :
    rolm (rolm x n1 m1) n2 m2 =
      rolm x (modu (add n1 n2) iwordsize) (and (rol m1 n2) m2) := by
  unfold rolm
  rw [rol_and, and_assoc, rol_rol]

/-- `Int.or_rolm`. -/
theorem or_rolm (x n m1 m2 : Int32) :
    or (rolm x n m1) (rolm x n m2) = rolm x n (or m1 m2) := by
  unfold rolm
  exact (and_or_distrib (rol x n) m1 m2).symm

/-- `Int.ror_rol`: a right rotation is a left rotation by the
    complementary amount. -/
theorem ror_rol (x y : Int32) (h : ltu y iwordsize = true) :
    ror x y = rol x (sub iwordsize y) := by
  have hy : y.toNat < 32 := ltu_iwordsize_inv y h
  have hsub : (sub iwordsize y).toNat = 32 - y.toNat := by
    have h1 : (sub iwordsize y).toNat = (2 ^ 32 - y.toNat + iwordsize.toNat) % 2 ^ 32 :=
      BitVec.toNat_sub iwordsize y
    have e : iwordsize.toNat = 32 := by decide
    rw [h1, e]
    omega
  apply same_bits_eq
  intro i hi
  have hi' : i < 32 := hi
  rw [bits_ror _ _ _ hi, bits_rol _ _ _ hi, hsub]
  simp only [wordsize]
  congr 1
  omega

/-- `Int.or_ror`: a rotation as the disjunction of two shifts. -/
theorem or_ror (x y z : Int32) (hy : ltu y iwordsize = true)
    (hz : ltu z iwordsize = true) (hyz : add y z = iwordsize) :
    ror x z = or (shl x y) (shru x z) := by
  have hy' : y.toNat < 32 := ltu_iwordsize_inv y hy
  have hz' : z.toNat < 32 := ltu_iwordsize_inv z hz
  have hsum : y.toNat + z.toNat = 32 := by
    have h1 : (add y z).toNat = iwordsize.toNat := congrArg BitVec.toNat hyz
    rw [show (add y z).toNat = (y.toNat + z.toNat) % 2 ^ 32 from BitVec.toNat_add y z,
      show iwordsize.toNat = 32 from by decide] at h1
    omega
  apply same_bits_eq
  intro i hi
  have hi' : i < 32 := hi
  rw [bits_ror _ _ _ hi, bits_or, bits_shl _ _ _ hi, bits_shru _ _ _ hi]
  simp only [wordsize]
  by_cases hc : i + z.toNat < 32
  · rw [if_pos hc, if_pos (by omega : i < y.toNat), Bool.false_or]
    congr 1
    omega
  · rw [if_neg hc, if_neg (by omega : ¬ i < y.toNat), Bool.or_false]
    congr 1
    omega

/-- `Int.shl_rolm`: a left shift as a rotate-and-mask. -/
theorem shl_rolm (x n : Int32) (h : ltu n iwordsize = true) :
    shl x n = rolm x n (shl mone n) := by
  have hn : n.toNat < 32 := ltu_iwordsize_inv n h
  apply same_bits_eq
  intro i hi
  have hi' : i < 32 := hi
  rw [bits_shl _ _ _ hi]
  unfold rolm
  rw [bits_and, bits_rol _ _ _ hi, bits_shl _ _ _ hi]
  simp only [wordsize]
  by_cases hc : i < n.toNat
  · rw [if_pos hc, if_pos hc, Bool.and_false]
  · rw [if_neg hc, if_neg hc, bits_mone _ (show i - n.toNat < wordsize by
        show i - n.toNat < 32; omega), Bool.and_true]
    congr 1
    omega

/-- `Int.shru_rolm`: a logical right shift as a rotate-and-mask. -/
theorem shru_rolm (x n : Int32) (h : ltu n iwordsize = true) :
    shru x n = rolm x (sub iwordsize n) (shru mone n) := by
  have hn : n.toNat < 32 := ltu_iwordsize_inv n h
  have hsub : (sub iwordsize n).toNat = 32 - n.toNat := by
    have h1 : (sub iwordsize n).toNat = (2 ^ 32 - n.toNat + iwordsize.toNat) % 2 ^ 32 :=
      BitVec.toNat_sub iwordsize n
    have e : iwordsize.toNat = 32 := by decide
    rw [h1, e]
    omega
  apply same_bits_eq
  intro i hi
  have hi' : i < 32 := hi
  rw [bits_shru _ _ _ hi]
  unfold rolm
  rw [bits_and, bits_rol _ _ _ hi, bits_shru _ _ _ hi, hsub]
  simp only [wordsize]
  by_cases hc : i + n.toNat < 32
  · rw [if_pos hc, if_pos hc, bits_mone _ (show i + n.toNat < wordsize from hc),
      Bool.and_true]
    congr 1
    omega
  · rw [if_neg hc, if_neg hc, Bool.and_false]

/-- `Int.shru_lt_zero`: shifting the sign bit to bit zero produces the
    signed-negativity flag. -/
theorem shru_lt_zero (x : Int32) :
    shru x (repr (wordsize - 1)) = if lt x zero then one else zero := by
  apply BitVec.eq_of_toNat_eq
  have hc : (repr (wordsize - 1)).toNat = 31 := by decide
  show (x >>> repr (wordsize - 1)).toNat =
    (if BitVec.slt x zero then one else zero).toNat
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, hc,
    Nat.shiftRight_eq_div_pow]
  rw [show BitVec.slt x zero = x.msb by
    change BitVec.slt x 0#32 = x.msb
    exact BitVec.slt_zero_eq_msb]
  cases hx : x.msb
  · simp only [Bool.false_eq_true, if_false, zero_def, BitVec.toNat_zero]
    rw [BitVec.msb_eq_decide] at hx
    simp only [decide_eq_false_iff_not] at hx
    have hlt := x.isLt
    simp only [show (2 : Nat) ^ (32 - 1) = 2147483648 by decide,
      show (2 : Nat) ^ 32 = 4294967296 by decide] at *
    omega
  · simp [one_def]
    rw [BitVec.msb_eq_decide] at hx
    simp only [decide_eq_true_eq] at hx
    have hlt := x.isLt
    simp only [show (2 : Nat) ^ (32 - 1) = 2147483648 by decide,
      show (2 : Nat) ^ 32 = 4294967296 by decide] at *
    omega

/-- `Int.shr_lt_zero`: arithmetic shift by `wordsize - 1` saturates to
    minus one exactly for negative inputs. -/
theorem shr_lt_zero (x : Int32) :
    shr x (repr (wordsize - 1)) = if lt x zero then mone else zero := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hc : (repr (wordsize - 1)).toNat = 31 := by decide
  show (BitVec.sshiftRight' x (repr (wordsize - 1))).getLsbD i =
    (if BitVec.slt x zero then mone else zero).getLsbD i
  rw [BitVec.sshiftRight_eq', hc, BitVec.getLsbD_sshiftRight]
  rw [show BitVec.slt x zero = x.msb by
    change BitVec.slt x 0#32 = x.msb
    exact BitVec.slt_zero_eq_msb]
  cases hx : x.msb
  · simp [hi, zero_def]
    intro hidx
    have hi0 : i = 0 := by omega
    subst i
    simpa [BitVec.msb_eq_getLsbD_last] using hx
  · have hm : mone.getLsbD i = true := by
      rw [mone_allOnes]
      rw [BitVec.getLsbD_allOnes]
      exact decide_eq_true hi
    rw [show (if true = true then mone else zero).getLsbD i = true by simp [hm]]
    simp [hi]
    by_cases hi0 : i = 0
    · right
      subst i
      simpa [BitVec.msb_eq_getLsbD_last] using hx
    · left; omega

/-- Normalization used in `Int.shrx_shr_2`: for an in-range exponent,
    `iwordsize - y` represents the natural difference `32 - y`. -/
theorem sub_iwordsize_toNat (y : Int32) (h : ltu y (repr 31) = true) :
    (sub iwordsize y).toNat = 32 - y.toNat := by
  have hy : y.toNat < 31 := by
    have h1 := h
    change BitVec.ult y (repr 31) = true at h1
    rw [BitVec.ult_eq_decide] at h1
    have e : (repr 31).toNat = 31 := by decide
    rw [e] at h1
    exact of_decide_eq_true h1
  change (iwordsize - y).toNat = 32 - y.toNat
  rw [BitVec.toNat_sub]
  have hi : iwordsize.toNat = 32 := by decide
  rw [hi]
  omega

/-- Low-mask normalization used in `Int.shrx_shr_2`. -/
theorem sub_shl_one_toNat (y : Int32) (h : ltu y (repr 31) = true) :
    (sub (shl one y) one).toNat = 2 ^ y.toNat - 1 := by
  have hy : y.toNat < 31 := by
    have h1 := h
    change BitVec.ult y (repr 31) = true at h1
    rw [BitVec.ult_eq_decide] at h1
    have e : (repr 31).toNat = 31 := by decide
    rw [e] at h1
    exact of_decide_eq_true h1
  change (1#32 <<< y - 1#32).toNat = 2 ^ y.toNat - 1
  rw [BitVec.toNat_sub, BitVec.shiftLeft_eq' (x := 1#32) (y := y),
    BitVec.toNat_shiftLeft]
  simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have hp : 2 ^ y.toNat < 2 ^ 32 :=
    (Nat.pow_lt_pow_iff_right (by decide)).mpr (by omega)
  simp only [Nat.mod_eq_of_lt hp,
    Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32), Nat.one_mul]
  exact nat_modulus_sub_one_add (Nat.two_pow_pos _) hp

/-- Mask identity used in `Int.shrx_shr_2`: shifting all ones right by
    `32 - y` produces the low-`y`-bits mask. -/
theorem shru_mone_sub_iwordsize (y : Int32) (h : ltu y (repr 31) = true) :
    shru mone (sub iwordsize y) = sub (shl one y) one := by
  have hy : y.toNat < 31 := by
    have h1 := h
    change BitVec.ult y (repr 31) = true at h1
    rw [BitVec.ult_eq_decide] at h1
    have e : (repr 31).toNat = 31 := by decide
    rw [e] at h1
    exact of_decide_eq_true h1
  apply same_bits_eq
  intro i hi
  have hi32 : i < 32 := hi
  rw [bits_shru _ _ _ hi, sub_iwordsize_toNat y h]
  show (if i + (32 - y.toNat) < 32 then testbit mone (i + (32 - y.toNat)) else false) =
    (sub (shl one y) one).getLsbD i
  rw [← BitVec.testBit_toNat, sub_shl_one_toNat y h,
    Nat.testBit_two_pow_sub_one]
  by_cases hiY : i < y.toNat
  · rw [if_pos (by omega), bits_mone _ (show i + (32 - y.toNat) < wordsize by
        show i + (32 - y.toNat) < 32; omega), decide_eq_true hiY]
  · rw [if_neg (by omega), decide_eq_false hiY]

/-- `Int.shrx_shr_2`: branch-free characterization of truncating signed
    division by a power of two. -/
theorem shrx_shr_2 (x y : Int32) (h : ltu y (repr 31) = true) :
    shrx x y =
      shr (add x (shru (shr x (repr 31)) (sub iwordsize y))) y := by
  rw [shrx_shr x y h]
  congr 1
  have hs := shr_lt_zero x
  have hw : repr (wordsize - 1) = repr 31 := by decide
  rw [hw] at hs
  rw [hs]
  cases hneg : lt x zero
  · simp only [Bool.false_eq_true, if_false]
    have hz : shru zero (sub iwordsize y) = zero := by
      show (0#32 >>> (sub iwordsize y)) = 0#32
      exact BitVec.zero_ushiftRight
    rw [hz, add_zero]
  · simp only [if_true]
    rw [shru_mone_sub_iwordsize y h]

-- TODO: `ror_rol_neg` — needs `(zwordsize | modulus)` reasoning, not
-- needed yet.

/-! ### Zero and sign extensions — Integers.v `zero_ext`, `sign_ext`

  CompCert: `zero_ext n x = repr (Zzero_ext n (unsigned x))` and
  `sign_ext n x = repr (Zsign_ext n (unsigned x))` with `n : Z`. Here
  the width is a `Nat` and the definitions go through `BitVec`:
  truncating to `n` bits and re-extending to 32 (zero- resp. sign-
  extending) computes exactly `Zzero_ext`/`Zsign_ext`. -/

/-- `Int.zero_ext`: clear all bits at and above `n`. -/
def zero_ext (n : Nat) (x : Int32) : Int32 := (x.setWidth n).setWidth 32

/-- `Int.sign_ext`: replicate bit `n - 1` into all bits at and above
    `n` (meaningful for `0 < n`). -/
def sign_ext (n : Nat) (x : Int32) : Int32 := (x.setWidth n).signExtend 32

/-- `Int.bits_zero_ext` (unconditional: both sides are `false` at and
    above the wordsize). -/
theorem bits_zero_ext (n : Nat) (x : Int32) (i : Nat) :
    testbit (zero_ext n x) i = if i < n then testbit x i else false := by
  show ((x.setWidth n).setWidth 32).getLsbD i =
    if i < n then x.getLsbD i else false
  simp only [BitVec.getLsbD_setWidth]
  by_cases hn : i < n
  · rw [if_pos hn]
    by_cases hw : i < 32
    · simp [hn, hw]
    · have hx : x.getLsbD i = false := BitVec.getLsbD_of_ge x i (by omega)
      simp [hn, hw, hx]
  · rw [if_neg hn]
    simp [hn]

/-- `Int.bits_sign_ext` (Coq has no positivity hypothesis because
    `Zsign_ext` is defined for all `n`; the `BitVec` route needs
    `0 < n` for the replicated bit `n - 1` to exist). -/
theorem bits_sign_ext (n : Nat) (x : Int32) (i : Nat)
    (hi : i < wordsize) (hn : 0 < n) :
    testbit (sign_ext n x) i = testbit x (if i < n then i else n - 1) := by
  have hi' : i < 32 := hi
  show ((x.setWidth n).signExtend 32).getLsbD i =
    x.getLsbD (if i < n then i else n - 1)
  rw [BitVec.getLsbD_signExtend]
  simp only [BitVec.getLsbD_setWidth, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_setWidth]
  by_cases hc : i < n
  · rw [if_pos hc, if_pos hc]
    simp [hi', hc]
  · rw [if_neg hc, if_neg hc]
    have hd : n - 1 < n := by omega
    simp [hi', hd]

/-- `Int.zero_ext_above`: extension wider than the word is the identity. -/
theorem zero_ext_above (n : Nat) (x : Int32) (h : wordsize ≤ n) :
    zero_ext n x = x := by
  have h' : 32 ≤ n := h
  apply same_bits_eq
  intro i hi
  have hi' : i < 32 := hi
  rw [bits_zero_ext, if_pos (by omega : i < n)]

/-- `Int.zero_ext_below` (Coq: for `n ≤ 0`; in `Nat`, `n = 0`). -/
theorem zero_ext_below (x : Int32) : zero_ext 0 x = zero := by
  apply same_bits_eq
  intro i _
  rw [bits_zero_ext, if_neg (by omega), bits_zero]

/-- `Int.sign_ext_above`. -/
theorem sign_ext_above (n : Nat) (x : Int32) (h : wordsize ≤ n) :
    sign_ext n x = x := by
  have h' : 32 ≤ n := h
  apply same_bits_eq
  intro i hi
  have hi' : i < 32 := hi
  rw [bits_sign_ext n x i hi (by omega), if_pos (by omega : i < n)]

/-- `Int.sign_ext_below` (Coq: for `n ≤ 0`; in `Nat`, `n = 0`). -/
theorem sign_ext_below (x : Int32) : sign_ext 0 x = zero := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [sign_ext, zero_def, BitVec.getLsbD_signExtend,
    BitVec.msb_eq_getLsbD_last]

/-- `Int.zero_ext_and`: zero-extension is masking with `2^n - 1`. -/
theorem zero_ext_and (n : Nat) (x : Int32) :
    zero_ext n x = and x (repr ((2 ^ n - 1 : Nat) : Int)) := by
  apply same_bits_eq
  intro i hi
  have hi' : i < 32 := hi
  rw [bits_zero_ext, bits_and]
  have hm : testbit (repr ((2 ^ n - 1 : Nat) : Int)) i = decide (i < n) := by
    show (BitVec.ofInt 32 ((2 ^ n - 1 : Nat) : Int)).getLsbD i = decide (i < n)
    rw [BitVec.ofInt_natCast, BitVec.getLsbD_ofNat]
    simp [Nat.testBit_two_pow_sub_one, hi']
  rw [hm]
  by_cases hc : i < n
  · rw [if_pos hc]
    simp [hc]
  · rw [if_neg hc]
    simp [hc]

/-- `Int.zero_ext_mod` (unconditional here: for `n ≥ wordsize` both
    sides are `unsigned x`). -/
theorem zero_ext_mod (n : Nat) (x : Int32) :
    unsigned (zero_ext n x) = unsigned x % ((2 : Int) ^ n) := by
  have h1 : x.toNat % 2 ^ n < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
  show (((x.setWidth n).setWidth 32).toNat : Int) =
    (x.toNat : Int) % (2 : Int) ^ n
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h1,
    Int.natCast_emod, Int.natCast_pow]
  rfl

/-- `Int.zero_ext_widen`. -/
theorem zero_ext_widen (x : Int32) (n n' : Nat) (h : n ≤ n') :
    zero_ext n' (zero_ext n x) = zero_ext n x := by
  apply same_bits_eq
  intro i _
  rw [bits_zero_ext, bits_zero_ext]
  by_cases c1 : i < n
  · rw [if_pos c1, if_pos (by omega : i < n')]
  · rw [if_neg c1]
    by_cases c2 : i < n'
    · rw [if_pos c2]
    · rw [if_neg c2]

/-- `Int.sign_ext_widen`. -/
theorem sign_ext_widen (x : Int32) (n n' : Nat) (h1 : 0 < n) (h2 : n ≤ n') :
    sign_ext n' (sign_ext n x) = sign_ext n x := by
  apply same_bits_eq
  intro i hi
  have hi' : i < 32 := hi
  have hj : (if i < n' then i else n' - 1) < 32 := by split <;> omega
  rw [bits_sign_ext n' (sign_ext n x) i hi (by omega),
    bits_sign_ext n x _ hj h1, bits_sign_ext n x i hi h1]
  congr 1
  by_cases c1 : i < n'
  · rw [if_pos c1]
  · rw [if_neg c1]
    rw [if_neg (by omega : ¬ i < n)]
    by_cases c2 : n' - 1 < n
    · rw [if_pos c2]
      omega
    · rw [if_neg c2]

/-- `Int.sign_zero_ext_widen`. -/
theorem sign_zero_ext_widen (x : Int32) (n n' : Nat) (h : n < n') :
    sign_ext n' (zero_ext n x) = zero_ext n x := by
  apply same_bits_eq
  intro i hi
  have hi' : i < 32 := hi
  rw [bits_sign_ext n' (zero_ext n x) i hi (by omega),
    bits_zero_ext, bits_zero_ext]
  by_cases c1 : i < n'
  · rw [if_pos c1]
  · rw [if_neg c1, if_neg (by omega : ¬ n' - 1 < n),
      if_neg (by omega : ¬ i < n)]

/-- `Int.zero_ext_narrow`. -/
theorem zero_ext_narrow (x : Int32) (n n' : Nat) (h : n ≤ n') :
    zero_ext n (zero_ext n' x) = zero_ext n x := by
  apply same_bits_eq
  intro i _
  rw [bits_zero_ext, bits_zero_ext, bits_zero_ext]
  by_cases c1 : i < n
  · rw [if_pos c1, if_pos c1, if_pos (by omega : i < n')]
  · rw [if_neg c1, if_neg c1]

/-- `Int.sign_ext_narrow`. -/
theorem sign_ext_narrow (x : Int32) (n n' : Nat) (h1 : 0 < n) (h2 : n ≤ n') :
    sign_ext n (sign_ext n' x) = sign_ext n x := by
  apply same_bits_eq
  intro i hi
  have hi' : i < 32 := hi
  have hj : (if i < n then i else n - 1) < 32 := by split <;> omega
  rw [bits_sign_ext n (sign_ext n' x) i hi h1,
    bits_sign_ext n' x _ hj (by omega), bits_sign_ext n x i hi h1]
  by_cases c1 : i < n
  · rw [if_pos c1, if_pos (by omega : i < n')]
  · rw [if_neg c1, if_pos (by omega : n - 1 < n')]

/-- `Int.zero_sign_ext_narrow`. -/
theorem zero_sign_ext_narrow (x : Int32) (n n' : Nat) (_h1 : 0 < n)
    (h2 : n ≤ n') :
    zero_ext n (sign_ext n' x) = zero_ext n x := by
  apply same_bits_eq
  intro i hi
  have hi' : i < 32 := hi
  rw [bits_zero_ext, bits_zero_ext]
  by_cases c1 : i < n
  · rw [if_pos c1, if_pos c1, bits_sign_ext n' x i hi (by omega),
      if_pos (by omega : i < n')]
  · rw [if_neg c1, if_neg c1]

/-- `Int.zero_ext_idem`. -/
theorem zero_ext_idem (n : Nat) (x : Int32) :
    zero_ext n (zero_ext n x) = zero_ext n x :=
  zero_ext_widen x n n (Nat.le_refl n)

/-- `Int.sign_ext_idem`. -/
theorem sign_ext_idem (n : Nat) (x : Int32) (h : 0 < n) :
    sign_ext n (sign_ext n x) = sign_ext n x :=
  sign_ext_widen x n n h (Nat.le_refl n)

/-- `Int.sign_ext_zero_ext`. -/
theorem sign_ext_zero_ext (n : Nat) (x : Int32) (h : 0 < n) :
    sign_ext n (zero_ext n x) = sign_ext n x := by
  apply same_bits_eq
  intro i hi
  have hi' : i < 32 := hi
  rw [bits_sign_ext n (zero_ext n x) i hi h, bits_sign_ext n x i hi h,
    bits_zero_ext]
  by_cases c1 : i < n
  · rw [if_pos c1, if_pos c1]
  · rw [if_neg c1, if_pos (by omega : n - 1 < n)]

/-- `Int.zero_ext_sign_ext`. -/
theorem zero_ext_sign_ext (n : Nat) (x : Int32) (h : 0 < n) :
    zero_ext n (sign_ext n x) = zero_ext n x :=
  zero_sign_ext_narrow x n n h (Nat.le_refl n)

/-- `Int.sign_ext_equal_if_zero_equal`. -/
theorem sign_ext_equal_if_zero_equal (n : Nat) (x y : Int32) (h : 0 < n)
    (heq : zero_ext n x = zero_ext n y) : sign_ext n x = sign_ext n y := by
  rw [← sign_ext_zero_ext n x h, ← sign_ext_zero_ext n y h, heq]

/-- `Int.zero_ext_shru_shl`: zero-extension via shift up then logical
    shift down. -/
theorem zero_ext_shru_shl (n : Nat) (x : Int32) (h1 : 0 < n)
    (h2 : n < wordsize) :
    zero_ext n x =
      shru (shl x (repr ((wordsize - n : Nat) : Int)))
           (repr ((wordsize - n : Nat) : Int)) := by
  have h2' : n < 32 := h2
  have hyt : (repr ((wordsize - n : Nat) : Int)).toNat = 32 - n := by
    simp only [repr, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide))
  apply same_bits_eq
  intro i hi
  have hi' : i < 32 := hi
  rw [bits_zero_ext, bits_shru _ _ _ hi, hyt]
  by_cases hc : i + (32 - n) < wordsize
  · have hc32 : i + (32 - n) < 32 := hc
    rw [if_pos hc, bits_shl x _ _ hc, hyt,
      if_neg (by omega : ¬ i + (32 - n) < 32 - n),
      if_pos (by omega : i < n)]
    congr 1
    omega
  · have hc32 : ¬ i + (32 - n) < 32 := hc
    rw [if_neg hc, if_neg (by omega : ¬ i < n)]

/-- `Int.sign_ext_shr_shl`: sign-extension via shift up then arithmetic
    shift down. -/
theorem sign_ext_shr_shl (n : Nat) (x : Int32) (h1 : 0 < n)
    (h2 : n < wordsize) :
    sign_ext n x =
      shr (shl x (repr ((wordsize - n : Nat) : Int)))
          (repr ((wordsize - n : Nat) : Int)) := by
  have h2' : n < 32 := h2
  have hyt : (repr ((wordsize - n : Nat) : Int)).toNat = 32 - n := by
    simp only [repr, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide))
  apply same_bits_eq
  intro i hi
  have hi' : i < 32 := hi
  rw [bits_sign_ext n x i hi h1, bits_shr _ _ _ hi, hyt]
  by_cases hc : i + (32 - n) < wordsize
  · have hc32 : i + (32 - n) < 32 := hc
    rw [if_pos hc, bits_shl x _ _ hc, hyt,
      if_neg (by omega : ¬ i + (32 - n) < 32 - n),
      if_pos (by omega : i < n)]
    congr 1
    omega
  · have hc32 : ¬ i + (32 - n) < 32 := hc
    rw [if_neg hc, bits_shl x _ _ (by decide : wordsize - 1 < wordsize), hyt,
      if_neg (show ¬ wordsize - 1 < 32 - n by
        show ¬ (32 : Nat) - 1 < 32 - n; omega),
      if_neg (by omega : ¬ i < n)]
    congr 1
    show n - 1 = (32 : Nat) - 1 - (32 - n)
    omega

/-! ### Properties of comparisons -/

/-- `Int.negate_cmp`: `cmp (negate_comparison c) x y = !(cmp c x y)`. -/
theorem negate_cmp (c : Comparison) (x y : Int32) :
    cmp (negateComparison c) x y = !(cmp c x y) := by
  cases c <;> simp [cmp, negateComparison]

/-- `Int.negate_cmpu`: `cmpu (negate_comparison c) x y = !(cmpu c x y)`. -/
theorem negate_cmpu (c : Comparison) (x y : Int32) :
    cmpu (negateComparison c) x y = !(cmpu c x y) := by
  cases c <;> simp [cmpu, negateComparison]

/-- `Int.swap_cmp`: `cmp (swap_comparison c) x y = cmp c y x`. -/
theorem swap_cmp (c : Comparison) (x y : Int32) :
    cmp (swapComparison c) x y = cmp c y x := by
  cases c <;> simp [cmp, swapComparison, eq_sym x y]

/-- `Int.swap_cmpu`: `cmpu (swap_comparison c) x y = cmpu c y x`. -/
theorem swap_cmpu (c : Comparison) (x y : Int32) :
    cmpu (swapComparison c) x y = cmpu c y x := by
  cases c <;> simp [cmpu, swapComparison, eq_sym x y]

/-- `Int.translate_eq`: equality is invariant under translation. -/
theorem translate_eq (x y d : Int32) : eq (add x d) (add y d) = eq x y := by
  by_cases h : x = y
  · subst h
    rw [eq_true, eq_true]
  · rw [eq_false _ _ h, eq_false _ _
      (fun hc : add x d = add y d => h ((BitVec.add_left_inj d).mp hc))]

/-- `Int.translate_ltu`: unsigned comparison is invariant under a
    translation that overflows neither side. -/
theorem translate_ltu (x y d : Int32)
    (hx : 0 ≤ unsigned x + unsigned d ∧ unsigned x + unsigned d ≤ max_unsigned)
    (hy : 0 ≤ unsigned y + unsigned d ∧ unsigned y + unsigned d ≤ max_unsigned) :
    ltu (add x d) (add y d) = ltu x y := by
  have h1 : (add x d).toNat = (x.toNat + d.toNat) % 2 ^ 32 := BitVec.toNat_add x d
  have h2 : (add y d).toNat = (y.toNat + d.toNat) % 2 ^ 32 := BitVec.toNat_add y d
  simp only [unsigned, max_unsigned] at hx hy
  simp only [ltu, BitVec.ult_eq_decide]
  exact decide_eq_decide.mpr (by omega)

/-- `Int.translate_cmpu`. -/
theorem translate_cmpu (c : Comparison) (x y d : Int32)
    (hx : 0 ≤ unsigned x + unsigned d ∧ unsigned x + unsigned d ≤ max_unsigned)
    (hy : 0 ≤ unsigned y + unsigned d ∧ unsigned y + unsigned d ≤ max_unsigned) :
    cmpu c (add x d) (add y d) = cmpu c x y := by
  cases c <;>
    simp only [cmpu, translate_eq, translate_ltu x y d hx hy,
      translate_ltu y x d hy hx]

/-- `Int.translate_lt`: signed comparison is invariant under a
    translation that overflows neither side. -/
theorem translate_lt (x y d : Int32)
    (hx : min_signed ≤ signed x + signed d ∧ signed x + signed d ≤ max_signed)
    (hy : min_signed ≤ signed y + signed d ∧ signed y + signed d ≤ max_signed) :
    lt (add x d) (add y d) = lt x y := by
  have h1 : (add x d).toInt = x.toInt + d.toInt := by
    show (x + d).toInt = _
    rw [BitVec.toInt_add]
    simp only [signed, min_signed, max_signed] at hx
    apply Int.bmod_eq_of_le <;> omega
  have h2 : (add y d).toInt = y.toInt + d.toInt := by
    show (y + d).toInt = _
    rw [BitVec.toInt_add]
    simp only [signed, min_signed, max_signed] at hy
    apply Int.bmod_eq_of_le <;> omega
  simp only [lt, BitVec.slt_eq_decide]
  exact decide_eq_decide.mpr (by omega)

/-- `Int.translate_cmp`. -/
theorem translate_cmp (c : Comparison) (x y d : Int32)
    (hx : min_signed ≤ signed x + signed d ∧ signed x + signed d ≤ max_signed)
    (hy : min_signed ≤ signed y + signed d ∧ signed y + signed d ≤ max_signed) :
    cmp c (add x d) (add y d) = cmp c x y := by
  cases c <;>
    simp only [cmp, translate_eq, translate_lt x y d hx hy,
      translate_lt y x d hy hx]

/-- Signed value of a subtraction: exact, wrapped up, or wrapped down
    (private; Coq reasons with `eqm` instead). -/
private theorem signed_sub_cases (x y : Int32) :
    ((sub x y).toInt = x.toInt - y.toInt ∧
       -2147483648 ≤ x.toInt - y.toInt ∧ x.toInt - y.toInt ≤ 2147483647) ∨
    ((sub x y).toInt = x.toInt - y.toInt - 4294967296 ∧
       2147483647 < x.toInt - y.toInt) ∨
    ((sub x y).toInt = x.toInt - y.toInt + 4294967296 ∧
       x.toInt - y.toInt < -2147483648) := by
  have hx : -2147483648 ≤ x.toInt ∧ x.toInt ≤ 2147483647 := signed_range x
  have hy : -2147483648 ≤ y.toInt ∧ y.toInt ≤ 2147483647 := signed_range y
  have hs : (sub x y).toInt = (x.toInt - y.toInt).bmod (2 ^ 32) := BitVec.toInt_sub
  rw [Int.bmod_eq_emod] at hs
  split at hs <;> omega

/-- `Int.lt_sub_overflow`: the "signed less-than" flag computed from
    the overflow and sign flags of the subtraction. -/
theorem lt_sub_overflow (x y : Int32) :
    xor (sub_overflow x y zero) (negative (sub x y)) =
      if lt x y then one else zero := by
  unfold sub_overflow negative
  simp only [signed, min_signed, max_signed]
  simp only [show (zero : Int32).toInt = 0 from by decide, Int.sub_zero]
  have hlt : lt x y = decide (x.toInt < y.toInt) := BitVec.slt_eq_decide
  have hlts : lt (sub x y) zero = decide ((sub x y).toInt < 0) := by
    rw [show lt (sub x y) zero = decide ((sub x y).toInt < (zero : Int32).toInt)
          from BitVec.slt_eq_decide,
      show (zero : Int32).toInt = 0 from by decide]
  rw [hlt, hlts]
  have hrx : -2147483648 ≤ x.toInt ∧ x.toInt ≤ 2147483647 := signed_range x
  have hry : -2147483648 ≤ y.toInt ∧ y.toInt ≤ 2147483647 := signed_range y
  rcases signed_sub_cases x y with ⟨hv, h1, h2⟩ | ⟨hv, h1⟩ | ⟨hv, h1⟩
  · -- no overflow: the sign of the difference decides
    rw [if_pos ⟨h1, h2⟩]
    by_cases hc : x.toInt < y.toInt
    · rw [if_pos (decide_eq_true (show (sub x y).toInt < 0 by omega)),
        if_pos (decide_eq_true hc)]
      decide
    · rw [if_neg (by simp only [decide_eq_true_eq]; omega),
        if_neg (by simp only [decide_eq_true_eq]; omega)]
      decide
  · -- positive overflow: `x ≥ 0 > y`, difference wraps negative
    rw [if_neg (by rintro ⟨-, h3⟩; omega),
      if_pos (decide_eq_true (show (sub x y).toInt < 0 by omega)),
      if_neg (by simp only [decide_eq_true_eq]; omega)]
    decide
  · -- negative overflow: `x < 0 ≤ y`, difference wraps nonnegative
    rw [if_neg (by rintro ⟨h3, -⟩; omega),
      if_neg (by simp only [decide_eq_true_eq]; omega),
      if_pos (decide_eq_true (show x.toInt < y.toInt by omega))]
    decide

end I32

/-! ## 64-bit machine integers — Integers.v module `Int64`
  (`Make(Wordsize_64)` plus the specific 64-bit additions).

  Only the core is replicated: parameters, coercions, the operations,
  and the main algebraic laws. CompCert obtains all of these by functor
  instantiation; here the (short) proofs are duplicated at width 64,
  which keeps every `BitVec` lemma directly applicable. -/

namespace I64

/-! ### Parameters — `Int64.wordsize`, `Int64.modulus`, ... -/

/-- `Int64.wordsize`. -/
def wordsize : Nat := 64
/-- `Int64.modulus` = 2^64. -/
def modulus : Int := 18446744073709551616
/-- `Int64.half_modulus` = 2^63. -/
def half_modulus : Int := 9223372036854775808
/-- `Int64.max_unsigned` = 2^64 - 1. -/
def max_unsigned : Int := 18446744073709551615
/-- `Int64.max_signed` = 2^63 - 1. -/
def max_signed : Int := 9223372036854775807
/-- `Int64.min_signed` = -2^63. -/
def min_signed : Int := -9223372036854775808

/-- `Int64.modulus_power`. -/
theorem modulus_power : modulus = 2 ^ wordsize := by decide
/-- `Int64.half_modulus_modulus`. -/
theorem half_modulus_modulus : modulus = 2 * half_modulus := by decide

/-! ### Representation — `Int64.repr`, `unsigned`, `signed` -/

/-- `Int64.repr`. -/
def repr (x : Int) : Int64 := BitVec.ofInt 64 x
/-- `Int64.unsigned`. -/
def unsigned (x : Int64) : Int := (x.toNat : Int)
/-- `Int64.signed`. -/
def signed (x : Int64) : Int := x.toInt

/-- `Int64.zero`. -/
def zero : Int64 := repr 0
/-- `Int64.one`. -/
def one : Int64 := repr 1
/-- `Int64.mone`. -/
def mone : Int64 := repr (-1)
/-- `Int64.iwordsize`. -/
def iwordsize : Int64 := repr 64

/-- Normalization: `zero` is `BitVec` zero. -/
theorem zero_def : zero = 0#64 := rfl
/-- Normalization: `one` is `BitVec` one. -/
theorem one_def : one = 1#64 := rfl
/-- Normalization: `mone` is `BitVec` minus-one. -/
theorem mone_def : mone = -(1#64) := by decide
/-- Normalization: `mone` is the all-ones bitvector. -/
theorem mone_allOnes : mone = BitVec.allOnes 64 := by decide

/-! ### Operations — Integers.v definitions at wordsize 64 -/

/-- `Int64.eq`. -/
def eq (x y : Int64) : Bool := x == y
/-- `Int64.lt`: signed less-than. -/
def lt (x y : Int64) : Bool := BitVec.slt x y
/-- `Int64.ltu`: unsigned less-than. -/
def ltu (x y : Int64) : Bool := BitVec.ult x y
/-- `Int64.cmp`: signed comparison selected by a CompCert comparison code. -/
def cmp : Comparison → Int64 → Int64 → Bool
  | .Ceq, x, y => eq x y
  | .Cne, x, y => !(eq x y)
  | .Clt, x, y => lt x y
  | .Cle, x, y => !(lt y x)
  | .Cgt, x, y => lt y x
  | .Cge, x, y => !(lt x y)
/-- `Int64.cmpu`: unsigned comparison selected by a CompCert comparison code. -/
def cmpu : Comparison → Int64 → Int64 → Bool
  | .Ceq, x, y => eq x y
  | .Cne, x, y => !(eq x y)
  | .Clt, x, y => ltu x y
  | .Cle, x, y => !(ltu y x)
  | .Cgt, x, y => ltu y x
  | .Cge, x, y => !(ltu x y)

/-- `Int64.neg`. -/
def neg (x : Int64) : Int64 := -x
/-- `Int64.add`. -/
def add (x y : Int64) : Int64 := x + y
/-- `Int64.sub`. -/
def sub (x y : Int64) : Int64 := x - y
/-- `Int64.mul`. -/
def mul (x y : Int64) : Int64 := x * y
/-- `Int64.mul'`: full 64-bit unsigned product of two 32-bit integers. -/
def mul' (x y : Int32) : Int64 := repr (I32.unsigned x * I32.unsigned y)
/-- `Int64.mulhu`: high half of the 128-bit unsigned product. -/
def mulhu (x y : Int64) : Int64 :=
  repr ((unsigned x * unsigned y).fdiv modulus)
/-- `Int64.mulhs`: high half of the 128-bit signed product. -/
def mulhs (x y : Int64) : Int64 :=
  repr ((signed x * signed y).fdiv modulus)
/-- `Int64.divs` (signed division, rounds toward zero). -/
def divs (x y : Int64) : Int64 := BitVec.sdiv x y
/-- `Int64.mods` (signed remainder, sign of the dividend). -/
def mods (x y : Int64) : Int64 := BitVec.srem x y
/-- `Int64.divu`. -/
def divu (x y : Int64) : Int64 := x / y
/-- `Int64.modu`. -/
def modu (x y : Int64) : Int64 := x % y

/-- `Int64.and`. -/
def and (x y : Int64) : Int64 := x &&& y
/-- `Int64.or`. -/
def or (x y : Int64) : Int64 := x ||| y
/-- `Int64.xor`. -/
def xor (x y : Int64) : Int64 := x ^^^ y
/-- `Int64.not`. -/
def not (x : Int64) : Int64 := xor x mone

/-- `Int64.shl`. -/
def shl (x y : Int64) : Int64 := x <<< y
/-- `Int64.shru`. -/
def shru (x y : Int64) : Int64 := x >>> y
/-- `Int64.shr`. -/
def shr (x y : Int64) : Int64 := BitVec.sshiftRight' x y
/-- `Int64.shrx`: signed division by `2^(unsigned y)`, rounding toward
    zero. -/
def shrx (x y : Int64) : Int64 := divs x (shl one y)
/-- `Int64.iwordsize'`: the 64-bit wordsize represented as a 32-bit integer. -/
def iwordsize' : Int32 := I32.repr 64
/-- `Int64.shl'`: left shift by a 32-bit shift count. -/
def shl' (x : Int64) (y : Int32) : Int64 := shl x (repr (I32.unsigned y))
/-- `Int64.shr'`: arithmetic right shift by a 32-bit shift count. -/
def shr' (x : Int64) (y : Int32) : Int64 := shr x (repr (I32.unsigned y))
/-- `Int64.shru'`: logical right shift by a 32-bit shift count. -/
def shru' (x : Int64) (y : Int32) : Int64 := shru x (repr (I32.unsigned y))
/-- `Int64.shrx'`: signed division by a power of two whose exponent is a
    32-bit integer. -/
def shrx' (x : Int64) (y : Int32) : Int64 := divs x (shl' one y)
/-- `Int64.rol`: rotate left by the unsigned shift count modulo 64. -/
def rol (x y : Int64) : Int64 := x.rotateLeft y.toNat
/-- `Int64.ror`: rotate right by the unsigned shift count modulo 64. -/
def ror (x y : Int64) : Int64 := x.rotateRight y.toNat
/-- `Int64.rol'`: rotate left by a 32-bit shift count. -/
def rol' (x : Int64) (y : Int32) : Int64 := rol x (repr (I32.unsigned y))
/-- `Int64.ror'`: rotate right by a 32-bit shift count. -/
def ror' (x : Int64) (y : Int32) : Int64 := ror x (repr (I32.unsigned y))
/-- `Int64.rolm`: rotate left, then apply a mask. -/
def rolm (x a m : Int64) : Int64 := and (rol x a) m

/-! ### 64-bit bit-level rotate prerequisites -/

/-- `Int64.testbit`: bit `i` of the unsigned interpretation. -/
def testbit (x : Int64) (i : Nat) : Bool := x.getLsbD i

/-- `Int64.same_bits_eq`: bit-level extensionality. -/
theorem same_bits_eq (x y : Int64)
    (h : ∀ i : Nat, i < wordsize → testbit x i = testbit y i) : x = y :=
  BitVec.eq_of_getLsbD_eq fun i hi => h i hi

/-- `Int64.bits_mone`: every in-range bit of minus one is set. -/
theorem bits_mone (i : Nat) (h : i < wordsize) : testbit mone i = true := by
  have h' : i < 64 := h
  show mone.getLsbD i = true
  rw [mone_allOnes, BitVec.getLsbD_allOnes]
  exact decide_eq_true h'

/-- `Int64.bits_and`. -/
theorem bits_and (x y : Int64) (i : Nat) :
    testbit (and x y) i = (testbit x i && testbit y i) :=
  BitVec.getLsbD_and

/-- `Int64.bits_shru`. -/
theorem bits_shru (x y : Int64) (i : Nat) (_h : i < wordsize) :
    testbit (shru x y) i =
      if i + y.toNat < wordsize then testbit x (i + y.toNat) else false := by
  show (x >>> y).getLsbD i =
    if i + y.toNat < 64 then x.getLsbD (i + y.toNat) else false
  rw [BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
  by_cases hc : i + y.toNat < 64
  · rw [if_pos hc, Nat.add_comm]
  · rw [if_neg hc]
    exact BitVec.getLsbD_of_ge x _ (by omega)

/-- `Int64.bits_rol`: bit characterization of a left rotation. -/
theorem bits_rol (x y : Int64) (i : Nat) (h : i < wordsize) :
    testbit (rol x y) i =
      testbit x ((i + wordsize - y.toNat % wordsize) % wordsize) := by
  have h' : i < 64 := h
  show (x.rotateLeft y.toNat).getLsbD i =
    x.getLsbD ((i + 64 - y.toNat % 64) % 64)
  rw [BitVec.getLsbD_rotateLeft]
  by_cases hc : i < y.toNat % 64
  · simp only [hc, decide_true, cond_true]
    congr 1
    omega
  · simp only [hc, decide_false, cond_false, h', decide_true, Bool.true_and]
    congr 1
    omega

/-- `Int64.shl_rolm`: a left shift as a rotate-and-mask. -/
theorem shl_rolm (x n : Int64) (h : ltu n iwordsize = true) :
    shl x n = rolm x n (shl mone n) := by
  have hn : n.toNat < 64 := by
    change BitVec.ult n iwordsize = true at h
    rw [BitVec.ult_eq_decide] at h
    have e : iwordsize.toNat = 64 := by decide
    rw [e] at h
    exact of_decide_eq_true h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 64 := hi
  unfold shl rolm rol and
  rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft',
    BitVec.getLsbD_rotateLeft, BitVec.getLsbD_shiftLeft']
  rw [Nat.mod_eq_of_lt hn]
  by_cases hc : i < n.toNat
  · simp [hc, hi']
  · have hm : mone.getLsbD (i - n.toNat) = true := by
      rw [mone_allOnes, BitVec.getLsbD_allOnes]
      exact decide_eq_true (by omega)
    simp [hc, hi', hm]

/-- `Int64.shru_rolm`: a logical right shift as a rotate-and-mask. -/
theorem shru_rolm (x n : Int64) (h : ltu n iwordsize = true) :
    shru x n = rolm x (sub iwordsize n) (shru mone n) := by
  have hn : n.toNat < 64 := by
    change BitVec.ult n iwordsize = true at h
    rw [BitVec.ult_eq_decide] at h
    have e : iwordsize.toNat = 64 := by decide
    rw [e] at h
    exact of_decide_eq_true h
  have hsub : (sub iwordsize n).toNat = 64 - n.toNat := by
    have h1 : (sub iwordsize n).toNat =
        (2 ^ 64 - n.toNat + iwordsize.toNat) % 2 ^ 64 :=
      BitVec.toNat_sub iwordsize n
    have e : iwordsize.toNat = 64 := by decide
    rw [h1, e]
    omega
  apply same_bits_eq
  intro i hi
  rw [bits_shru _ _ _ hi]
  unfold rolm
  rw [bits_and, bits_rol _ _ _ hi, bits_shru _ _ _ hi, hsub]
  simp only [wordsize]
  by_cases hc : i + n.toNat < 64
  · rw [if_pos hc, if_pos hc,
      bits_mone _ (show i + n.toNat < wordsize from hc), Bool.and_true]
    congr 1
    omega
  · rw [if_neg hc, if_neg hc, Bool.and_false]

/-- `Int64.zero_ext`: truncate to `n` bits and zero-extend to 64 bits. -/
def zero_ext (n : Nat) (x : Int64) : Int64 := (x.setWidth n).setWidth 64
/-- `Int64.sign_ext`: truncate to `n` bits and sign-extend to 64 bits. -/
def sign_ext (n : Nat) (x : Int64) : Int64 := (x.setWidth n).signExtend 64

/-! ### Condition flags — functor-instantiated CompCert definitions -/

/-- `Int64.negative`: one exactly when the signed value is negative. -/
def negative (x : Int64) : Int64 := if lt x zero then one else zero
/-- `Int64.add_carry`: carry-out from `x + y + cin`. -/
def add_carry (x y cin : Int64) : Int64 :=
  if unsigned x + unsigned y + unsigned cin < modulus then zero else one
/-- `Int64.add_overflow`: signed-overflow flag for `x + y + cin`. -/
def add_overflow (x y cin : Int64) : Int64 :=
  if min_signed ≤ signed x + signed y + signed cin ∧
     signed x + signed y + signed cin ≤ max_signed then zero else one
/-- `Int64.sub_borrow`: borrow-out from `x - y - bin`. -/
def sub_borrow (x y bin : Int64) : Int64 :=
  if unsigned x - unsigned y - unsigned bin < 0 then one else zero
/-- `Int64.sub_overflow`: signed-overflow flag for `x - y - bin`. -/
def sub_overflow (x y bin : Int64) : Int64 :=
  if min_signed ≤ signed x - signed y - signed bin ∧
     signed x - signed y - signed bin ≤ max_signed then zero else one
/-- `Int64.shr_carry`: one when a negative arithmetic right shift discards
    at least one set bit. -/
def shr_carry (x y : Int64) : Int64 :=
  if lt x zero && !(eq (and x (sub (shl one y) one)) zero) then one else zero
/-- `Int64.shr_carry'`: mixed-width variant of `shr_carry`. -/
def shr_carry' (x : Int64) (y : Int32) : Int64 :=
  if lt x zero && !(eq (and x (sub (shl' one y) one)) zero) then one else zero

/-- `Int64.zero_ext_and`: zero-extension is masking with `2^n - 1`. -/
theorem zero_ext_and (n : Nat) (x : Int64) :
    zero_ext n x = and x (repr ((2 ^ n - 1 : Nat) : Int)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 64 := hi
  show ((x.setWidth n).setWidth 64).getLsbD i =
    (x &&& BitVec.ofInt 64 ((2 ^ n - 1 : Nat) : Int)).getLsbD i
  rw [BitVec.getLsbD_and]
  simp only [BitVec.getLsbD_setWidth]
  have hm : (BitVec.ofInt 64 ((2 ^ n - 1 : Nat) : Int)).getLsbD i =
      decide (i < n) := by
    rw [BitVec.ofInt_natCast, BitVec.getLsbD_ofNat]
    simp [Nat.testBit_two_pow_sub_one, hi']
  rw [hm]
  by_cases hc : i < n
  · simp [hc, hi']
  · simp [hc, hi']

/-! ### Coercion properties -/

/-- `Int64.unsigned_range`. -/
theorem unsigned_range (i : Int64) : 0 ≤ unsigned i ∧ unsigned i < modulus := by
  have h := i.isLt
  have e : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  simp only [unsigned, modulus]
  omega

/-- `Int64.unsigned_range_2`. -/
theorem unsigned_range_2 (i : Int64) :
    0 ≤ unsigned i ∧ unsigned i ≤ max_unsigned := by
  have h := unsigned_range i
  simp only [modulus] at h
  simp only [max_unsigned]
  omega

/-- `Int64.signed_range`. -/
theorem signed_range (i : Int64) :
    min_signed ≤ signed i ∧ signed i ≤ max_signed := by
  have h1 := BitVec.le_toInt i
  have h2 := BitVec.toInt_lt (x := i)
  have e : (2 : Int) ^ (64 - 1) = 9223372036854775808 := by decide
  simp only [signed, min_signed, max_signed]
  omega

/-- `Int64.repr_unsigned`. -/
theorem repr_unsigned (i : Int64) : repr (unsigned i) = i := by
  simp [repr, unsigned, BitVec.ofNat_toNat]

/-- `Int64.repr_signed`. -/
theorem repr_signed (i : Int64) : repr (signed i) = i :=
  BitVec.ofInt_toInt

/-- `Int64.unsigned_repr_eq`. -/
theorem unsigned_repr_eq (x : Int) : unsigned (repr x) = x % modulus := by
  simp only [unsigned, repr, BitVec.toNat_ofInt]
  have e : (((2 : Nat) ^ 64 : Nat) : Int) = modulus := by decide
  rw [e]
  simp only [modulus]
  omega

/-- `Int64.unsigned_repr`. -/
theorem unsigned_repr (z : Int) (h1 : 0 ≤ z) (h2 : z ≤ max_unsigned) :
    unsigned (repr z) = z := by
  rw [unsigned_repr_eq]
  simp only [max_unsigned] at h2
  simp only [modulus]
  omega

/-- `Int64.signed_repr`. -/
theorem signed_repr (z : Int) (h1 : min_signed ≤ z) (h2 : z ≤ max_signed) :
    signed (repr z) = z := by
  refine BitVec.toInt_ofInt_eq_self (by decide) ?_ ?_ <;>
  · simp only [min_signed, max_signed] at h1 h2
    have e : (2 : Int) ^ (64 - 1) = 9223372036854775808 := by decide
    omega

/-- `Int64.unsigned_zero`. -/
theorem unsigned_zero : unsigned zero = 0 := by decide
/-- `Int64.unsigned_one`. -/
theorem unsigned_one : unsigned one = 1 := by decide
/-- `Int64.unsigned_mone`. -/
theorem unsigned_mone : unsigned mone = modulus - 1 := by decide
/-- `Int64.signed_zero`. -/
theorem signed_zero : signed zero = 0 := by decide
/-- `Int64.signed_mone`. -/
theorem signed_mone : signed mone = -1 := by decide
/-- `Int64.one_not_zero`. -/
theorem one_not_zero : one ≠ zero := by decide

/-! ### Comparison laws (functor-instantiated in CompCert) -/

/-- `Int64.eq_true`. -/
theorem eq_true (x : Int64) : eq x x = true := by simp [eq]
/-- `Int64.eq_false`. -/
theorem eq_false (x y : Int64) (h : x ≠ y) : eq x y = false := by
  show (x == y) = false
  cases hb : (x == y) with
  | false => rfl
  | true => exact absurd (eq_of_beq hb) h
/-- `Int64.eq_sym`. -/
theorem eq_sym (x y : Int64) : eq x y = eq y x := by
  by_cases h : x = y
  · subst h; rfl
  · rw [eq_false x y h, eq_false y x (fun hc => h hc.symm)]
/-- `Int64.same_if_eq`. -/
theorem same_if_eq (x y : Int64) (h : eq x y = true) : x = y := eq_of_beq h
/-- `Int64.negate_cmp`. -/
theorem negate_cmp (c : Comparison) (x y : Int64) :
    cmp (negateComparison c) x y = !(cmp c x y) := by
  cases c <;> simp [cmp, negateComparison]
/-- `Int64.negate_cmpu`. -/
theorem negate_cmpu (c : Comparison) (x y : Int64) :
    cmpu (negateComparison c) x y = !(cmpu c x y) := by
  cases c <;> simp [cmpu, negateComparison]
/-- `Int64.swap_cmp`. -/
theorem swap_cmp (c : Comparison) (x y : Int64) :
    cmp (swapComparison c) x y = cmp c y x := by
  cases c <;> simp [cmp, swapComparison, eq_sym x y]
/-- `Int64.swap_cmpu`. -/
theorem swap_cmpu (c : Comparison) (x y : Int64) :
    cmpu (swapComparison c) x y = cmpu c y x := by
  cases c <;> simp [cmpu, swapComparison, eq_sym x y]

/-- `Int64.translate_eq`: equality is invariant under translation. -/
theorem translate_eq (x y d : Int64) : eq (add x d) (add y d) = eq x y := by
  by_cases h : x = y
  · subst h
    rw [eq_true, eq_true]
  · rw [eq_false _ _ h, eq_false _ _
      (fun hc : add x d = add y d => h ((BitVec.add_left_inj d).mp hc))]

/-- `Int64.translate_ltu`: unsigned comparison is invariant under a
    translation that overflows neither side. -/
theorem translate_ltu (x y d : Int64)
    (hx : 0 ≤ unsigned x + unsigned d ∧ unsigned x + unsigned d ≤ max_unsigned)
    (hy : 0 ≤ unsigned y + unsigned d ∧ unsigned y + unsigned d ≤ max_unsigned) :
    ltu (add x d) (add y d) = ltu x y := by
  have h₁ : (add x d).toNat = (x.toNat + d.toNat) % 2 ^ 64 :=
    BitVec.toNat_add x d
  have h₂ : (add y d).toNat = (y.toNat + d.toNat) % 2 ^ 64 :=
    BitVec.toNat_add y d
  simp only [unsigned, max_unsigned] at hx hy
  simp only [ltu, BitVec.ult_eq_decide]
  exact decide_eq_decide.mpr (by omega)

/-- `Int64.translate_cmpu`. -/
theorem translate_cmpu (c : Comparison) (x y d : Int64)
    (hx : 0 ≤ unsigned x + unsigned d ∧ unsigned x + unsigned d ≤ max_unsigned)
    (hy : 0 ≤ unsigned y + unsigned d ∧ unsigned y + unsigned d ≤ max_unsigned) :
    cmpu c (add x d) (add y d) = cmpu c x y := by
  cases c <;>
    simp only [cmpu, translate_eq, translate_ltu x y d hx hy,
      translate_ltu y x d hy hx]

/-! ### Main algebraic laws (functor-instantiated in CompCert) -/

/-- `Int64.add_commut`. -/
theorem add_commut (x y : Int64) : add x y = add y x := BitVec.add_comm x y
/-- `Int64.add_zero`. -/
theorem add_zero (x : Int64) : add x zero = x := BitVec.add_zero x
/-- `Int64.add_zero_l`. -/
theorem add_zero_l (x : Int64) : add zero x = x := BitVec.zero_add x
/-- `Int64.add_assoc`. -/
theorem add_assoc (x y z : Int64) : add (add x y) z = add x (add y z) :=
  BitVec.add_assoc x y z
/-- `Int64.add_neg_zero`. -/
theorem add_neg_zero (x : Int64) : add x (neg x) = zero := BitVec.add_right_neg x

/-- `Int64.neg_repr`. -/
theorem neg_repr (z : Int) : neg (repr z) = repr (-z) :=
  (BitVec.ofInt_neg (w := 64) (n := z)).symm
/-- `Int64.neg_zero`. -/
theorem neg_zero : neg zero = zero := by decide
/-- `Int64.neg_involutive`. -/
theorem neg_involutive (x : Int64) : neg (neg x) = x := BitVec.neg_neg
/-- `Int64.neg_add_distr`. -/
theorem neg_add_distr (x y : Int64) : neg (add x y) = add (neg x) (neg y) := by
  show -(x + y) = -x + -y
  rw [BitVec.neg_add, BitVec.sub_eq_add_neg]

/-- `Int64.sub_zero_l`. -/
theorem sub_zero_l (x : Int64) : sub x zero = x := BitVec.sub_zero x
/-- `Int64.sub_zero_r`. -/
theorem sub_zero_r (x : Int64) : sub zero x = neg x := BitVec.zero_sub x
/-- `Int64.sub_add_opp`. -/
theorem sub_add_opp (x y : Int64) : sub x y = add x (neg y) :=
  BitVec.sub_eq_add_neg x y
/-- `Int64.sub_idem`. -/
theorem sub_idem (x : Int64) : sub x x = zero := BitVec.sub_self x
/-- `Int64.sub_add_l`: `sub (add x y) z = add (sub x z) y`. -/
theorem sub_add_l (x y z : Int64) : sub (add x y) z = add (sub x z) y := by
  show x + y - z = x - z + y
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.add_comm y (-z), ← BitVec.add_assoc]
/-- `Int64.sub_add_r`: `sub x (add y z) = add (sub x z) (neg y)`. -/
theorem sub_add_r (x y z : Int64) : sub x (add y z) = add (sub x z) (neg y) := by
  show x - (y + z) = x - z + -y
  rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg,
    BitVec.sub_eq_add_neg, BitVec.add_comm (-y) (-z), ← BitVec.add_assoc]
/-- `Int64.sub_shifted`: `sub (add x z) (add y z) = sub x y`. -/
theorem sub_shifted (x y z : Int64) : sub (add x z) (add y z) = sub x y := by
  show x + z - (y + z) = x - y
  rw [BitVec.sub_eq_iff_eq_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- `Int64.mul_commut`. -/
theorem mul_commut (x y : Int64) : mul x y = mul y x := BitVec.mul_comm x y
/-- `Int64.mul_zero`. -/
theorem mul_zero (x : Int64) : mul x zero = zero := BitVec.mul_zero
/-- `Int64.mul_one`. -/
theorem mul_one (x : Int64) : mul x one = x := BitVec.mul_one x
/-- `Int64.mul_assoc`. -/
theorem mul_assoc (x y z : Int64) : mul (mul x y) z = mul x (mul y z) :=
  BitVec.mul_assoc x y z
/-- `Int64.mul_add_distr_l`. -/
theorem mul_add_distr_l (x y z : Int64) :
    mul (add x y) z = add (mul x z) (mul y z) := BitVec.add_mul
/-- `Int64.mul_add_distr_r`. -/
theorem mul_add_distr_r (x y z : Int64) :
    mul x (add y z) = add (mul x y) (mul x z) := BitVec.mul_add
/-- `Int64.mul_mone`. -/
theorem mul_mone (x : Int64) : mul x mone = neg x := by
  rw [mone_def]
  show x * -(1#64) = -x
  rw [BitVec.mul_neg, BitVec.mul_one]

/-- `Int64.divu_one`. -/
theorem divu_one (x : Int64) : divu x one = x := BitVec.udiv_one
/-- `Int64.modu_one`. -/
theorem modu_one (x : Int64) : modu x one = zero := BitVec.umod_one
/-- `Int64.divs_one`. -/
theorem divs_one (x : Int64) : divs x one = x := BitVec.sdiv_one
/-- `Int64.divs_signed`: normalization to truncating division of the signed
    integer views, including division by zero and the wrapping overflow case. -/
theorem divs_signed (x y : Int64) :
    divs x y = repr ((signed x).tdiv (signed y)) :=
  bv_sdiv_ofInt_tdiv x y
/-- `Int64.mods_divs`: signed remainder is the dividend minus quotient times
    divisor. -/
theorem mods_divs (x y : Int64) : mods x y = sub x (mul (divs x y) y) :=
  bv_srem_eq 64 x y
/-- `Int64.divs_mone`: the functor-instantiated signed division law. -/
theorem divs_mone (x : Int64) : divs x mone = neg x := by
  have hm : (mone : Int64).msb = true := by decide
  have hnm : -(mone : Int64) = one := by decide
  cases hx : x.msb <;> simp [divs, BitVec.sdiv_eq, hm, hx, hnm, one_def, neg]
/-- `Int64.mods_mone`: the functor-instantiated signed remainder law. -/
theorem mods_mone (x : Int64) : mods x mone = zero := by
  have hm : (mone : Int64).msb = true := by decide
  have hnm : -(mone : Int64) = one := by decide
  cases hx : x.msb <;> simp [mods, BitVec.srem_eq, hm, hx, hnm, one_def, zero_def]

/-- Normalization: `not` is `BitVec` complement (cf. I32 `not_def`). -/
theorem not_def (x : Int64) : not x = ~~~x := by
  show x ^^^ mone = ~~~x
  rw [mone_allOnes, BitVec.xor_allOnes]
/-- `Int64.not_involutive`. -/
theorem not_involutive (x : Int64) : not (not x) = x := by
  rw [not_def, not_def, BitVec.not_not]

/-! ### Powers of two — functor-instantiated `Int64.is_power2` laws -/

/-- `Int64.shl_mul_two_p`: left shift is multiplication by the
    corresponding represented power of two. -/
theorem shl_mul_two_p (x y : Int64) :
    shl x y = mul x (repr ((2 ^ y.toNat : Nat) : Int)) := by
  show x <<< y = x * BitVec.ofInt 64 ((2 ^ y.toNat : Nat) : Int)
  rw [BitVec.ofInt_natCast, BitVec.shiftLeft_eq' (x := x) (y := y),
    BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]

/-- `Int64.shr_div_two_p`: arithmetic right shift is signed floor division
    by the corresponding power of two. -/
theorem shr_div_two_p (x y : Int64) :
    shr x y = repr (signed x / ((2 ^ y.toNat : Nat) : Int)) := by
  have h : (BitVec.sshiftRight' x y).toInt = x.toInt >>> y.toNat :=
    BitVec.toInt_sshiftRight'
  rw [Int.shiftRight_eq_div_pow] at h
  show BitVec.sshiftRight' x y =
    BitVec.ofInt 64 (x.toInt / ((2 ^ y.toNat : Nat) : Int))
  rw [← h, BitVec.ofInt_toInt]

/-- `Int64.shrx_carry`: truncating signed division by a power of two is an
    arithmetic shift plus its discarded-bit carry flag. -/
theorem shrx_carry (x y : Int64) (h : ltu y (repr 63) = true) :
    shrx x y = add (shr x y) (shr_carry x y) := by
  have hy : y.toNat < 63 := by
    have h1 := h
    change BitVec.ult y (repr 63) = true at h1
    rw [BitVec.ult_eq_decide] at h1
    have e : (repr 63).toNat = 63 := by decide
    rw [e] at h1
    exact of_decide_eq_true h1
  have hp1 : 0 < (2 : Nat) ^ y.toNat := Nat.two_pow_pos _
  have hp2 : (2 : Nat) ^ y.toNat ≤ 2 ^ 62 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : (0 : Int) < ((2 ^ y.toNat : Nat) : Int) := by omega
  have hone : shl one y = repr ((2 ^ y.toNat : Nat) : Int) := by
    rw [shl_mul_two_p, mul_commut, mul_one]
  have hsp : (shl one y).toInt = ((2 ^ y.toNat : Nat) : Int) := by
    rw [hone]
    exact signed_repr _ (by simp only [min_signed]; omega)
      (by simp only [max_signed]; omega)
  have hL : shrx x y = repr ((signed x).tdiv ((2 ^ y.toNat : Nat) : Int)) := by
    show divs x (shl one y) = _
    rw [divs_signed]
    show repr ((signed x).tdiv ((shl one y).toInt)) = _
    rw [hsp]
  have hmask : (and x (sub (shl one y) one)).toNat = x.toNat % 2 ^ y.toNat := by
    show (x &&& (shl one y - one)).toNat = _
    have hsub : (shl one y - one).toNat = 2 ^ y.toNat - 1 := by
      have h1 : (shl one y - one).toNat
          = (2 ^ 64 - (1#64).toNat + (shl one y).toNat) % 2 ^ 64 :=
        BitVec.toNat_sub (shl one y) one
      have h2 : (shl one y).toNat = 2 ^ y.toNat := by
        rw [hone]
        show (BitVec.ofInt 64 ((2 ^ y.toNat : Nat) : Int)).toNat = 2 ^ y.toNat
        rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      have e : (1#64).toNat = 1 := rfl
      rw [h1, h2, e]
      omega
    rw [BitVec.toNat_and, hsub, nat_and_two_pow_sub_one]
  have hdvd : ((2 ^ y.toNat : Nat) : Int) ∣ signed x ↔
      x.toNat % 2 ^ y.toNat = 0 := bv_toInt_dvd_iff x (by omega)
  have hcarry : shr_carry x y =
      repr (if 0 ≤ signed x ∨ ((2 ^ y.toNat : Nat) : Int) ∣ signed x
            then 0 else 1) := by
    unfold shr_carry
    by_cases hneg : lt x zero = true
    · have hxi : signed x < 0 := by
        have h1 := hneg
        rw [show lt x zero = decide (x.toInt < (zero : Int64).toInt)
              from BitVec.slt_eq_decide,
          show (zero : Int64).toInt = 0 from by decide] at h1
        exact of_decide_eq_true h1
      by_cases hm : x.toNat % 2 ^ y.toNat = 0
      · have hz : and x (sub (shl one y) one) = zero := by
          apply BitVec.eq_of_toNat_eq
          rw [hmask, hm]
          rfl
        rw [hneg, hz, eq_true]
        simp only [Bool.not_true, Bool.and_false]
        rw [if_neg Bool.false_ne_true, if_pos (Or.inr (hdvd.mpr hm))]
        rfl
      · have hz : and x (sub (shl one y) one) ≠ zero := by
          intro hc
          apply hm
          have h1 := congrArg BitVec.toNat hc
          rw [hmask] at h1
          exact h1
        rw [hneg, eq_false _ _ hz]
        simp only [Bool.not_false, Bool.and_self]
        rw [if_pos trivial,
          if_neg (by
            rintro (h1 | h1)
            · have h2 : x.toInt < 0 := hxi
              have h3 : 0 ≤ x.toInt := h1
              omega
            · exact hm (hdvd.mp h1))]
        rfl
    · have hxi : 0 ≤ signed x := by
        have h1 := hneg
        rw [show lt x zero = decide (x.toInt < (zero : Int64).toInt)
              from BitVec.slt_eq_decide,
          show (zero : Int64).toInt = 0 from by decide] at h1
        simp only [decide_eq_true_eq] at h1
        show (0 : Int) ≤ x.toInt
        omega
      rw [Bool.not_eq_true] at hneg
      rw [hneg]
      simp only [Bool.false_and]
      rw [if_neg Bool.false_ne_true, if_pos (Or.inl hxi)]
      rfl
  rw [hL, Int.tdiv_eq_ediv, Int.sign_eq_one_of_pos hpos, shr_div_two_p, hcarry]
  exact BitVec.ofInt_add _ _

/-- `Int64.shrx'_carry`: mixed-width form of `shrx_carry`. -/
theorem shrx'_carry (x : Int64) (y : Int32)
    (h : I32.ltu y (I32.repr 63) = true) :
    shrx' x y = add (shr' x y) (shr_carry' x y) := by
  change shrx x (repr (I32.unsigned y)) =
    add (shr x (repr (I32.unsigned y))) (shr_carry x (repr (I32.unsigned y)))
  apply shrx_carry
  show BitVec.ult (repr (I32.unsigned y)) (repr 63) = true
  rw [BitVec.ult_eq_decide]
  have hy : y.toNat < 63 := by
    have h1 := h
    change BitVec.ult y (I32.repr 63) = true at h1
    rw [BitVec.ult_eq_decide] at h1
    have e : (I32.repr 63).toNat = 63 := by decide
    rw [e] at h1
    exact of_decide_eq_true h1
  have hc : (repr (I32.unsigned y)).toNat = y.toNat := by
    simp only [repr, I32.unsigned, BitVec.toNat_ofInt]
    rw [Int.emod_eq_of_lt (by omega)
      (by norm_cast; exact Nat.lt_of_lt_of_le y.isLt (by omega)), Int.toNat_natCast]
  have e : (repr 63).toNat = 63 := by decide
  rw [hc, e]
  exact decide_eq_true hy

/-- `Int64.shr_lt_zero`: arithmetic shift by `wordsize - 1` saturates to
    minus one exactly for negative inputs. -/
theorem shr_lt_zero (x : Int64) :
    shr x (repr (wordsize - 1)) = if lt x zero then mone else zero := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hc : (repr (wordsize - 1)).toNat = 63 := by decide
  show (BitVec.sshiftRight' x (repr (wordsize - 1))).getLsbD i =
    (if BitVec.slt x zero then mone else zero).getLsbD i
  rw [BitVec.sshiftRight_eq', hc, BitVec.getLsbD_sshiftRight]
  rw [show BitVec.slt x zero = x.msb by
    change BitVec.slt x 0#64 = x.msb
    exact BitVec.slt_zero_eq_msb]
  cases hx : x.msb
  · simp [hi, zero_def]
    intro hidx
    have hi0 : i = 0 := by omega
    subst i
    simpa [BitVec.msb_eq_getLsbD_last] using hx
  · have hm : mone.getLsbD i = true := by
      rw [mone_allOnes, BitVec.getLsbD_allOnes]
      exact decide_eq_true hi
    rw [show (if true = true then mone else zero).getLsbD i = true by simp [hm]]
    simp [hi]
    by_cases hi0 : i = 0
    · right
      subst i
      simpa [BitVec.msb_eq_getLsbD_last] using hx
    · left; omega

/-- `Int64.shrx_shr`: truncating signed division as arithmetic shift of a
    corrected negative dividend. -/
theorem shrx_shr (x y : Int64) (h : ltu y (repr 63) = true) :
    shrx x y = shr (if lt x zero then add x (sub (shl one y) one) else x) y := by
  have hy : y.toNat < 63 := by
    have h1 := h
    change BitVec.ult y (repr 63) = true at h1
    rw [BitVec.ult_eq_decide] at h1
    have e : (repr 63).toNat = 63 := by decide
    rw [e] at h1
    exact of_decide_eq_true h1
  have hp1 : 0 < (2 : Nat) ^ y.toNat := Nat.two_pow_pos _
  have hp2 : (2 : Nat) ^ y.toNat ≤ 2 ^ 62 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hone : shl one y = repr ((2 ^ y.toNat : Nat) : Int) := by
    rw [shl_mul_two_p, mul_commut, mul_one]
  have hsp : (shl one y).toInt = ((2 ^ y.toNat : Nat) : Int) := by
    rw [hone]
    exact signed_repr _ (by simp only [min_signed]; omega)
      (by simp only [max_signed]; omega)
  have hL : shrx x y = repr ((signed x).tdiv ((2 ^ y.toNat : Nat) : Int)) := by
    show divs x (shl one y) = _
    rw [divs_signed]
    show repr ((signed x).tdiv ((shl one y).toInt)) = _
    rw [hsp]
  have hsx : -9223372036854775808 ≤ x.toInt ∧
      x.toInt ≤ 9223372036854775807 := signed_range x
  by_cases hx : lt x zero = true
  · have hxi : x.toInt < 0 := by
      have h1 := hx
      rw [show lt x zero = decide (x.toInt < (zero : Int64).toInt)
            from BitVec.slt_eq_decide,
        show (zero : Int64).toInt = 0 from by decide] at h1
      exact of_decide_eq_true h1
    rw [if_pos hx]
    have hsm : (shl one y - one).toInt = ((2 ^ y.toNat : Nat) : Int) - 1 := by
      rw [BitVec.toInt_sub, hsp, show (one : Int64).toInt = 1 from by decide]
      apply Int.bmod_eq_of_le <;> omega
    have haddi : (x + (shl one y - one)).toInt =
        x.toInt + ((2 ^ y.toNat : Nat) : Int) - 1 := by
      rw [BitVec.toInt_add, hsm]
      rw [show x.toInt + (((2 ^ y.toNat : Nat) : Int) - 1) =
        x.toInt + ((2 ^ y.toNat : Nat) : Int) - 1 by omega]
      apply Int.bmod_eq_of_le <;> omega
    rw [hL, shr_div_two_p]
    congr 1
    change x.toInt.tdiv ((2 ^ y.toNat : Nat) : Int) =
      (x + (shl one y - one)).toInt / ((2 ^ y.toNat : Nat) : Int)
    rw [haddi, int_tdiv_eq_of_neg (by omega) hxi]
  · have hxi : 0 ≤ x.toInt := by
      have h1 := hx
      rw [show lt x zero = decide (x.toInt < (zero : Int64).toInt)
            from BitVec.slt_eq_decide,
        show (zero : Int64).toInt = 0 from by decide] at h1
      simp only [decide_eq_true_eq] at h1
      omega
    rw [if_neg hx, hL, shr_div_two_p]
    congr 1
    exact Int.tdiv_eq_ediv_of_nonneg hxi

/-- 64-bit normalization used in `Int64.shrx_shr_2`. -/
theorem sub_iwordsize_toNat (y : Int64) (h : ltu y (repr 63) = true) :
    (sub iwordsize y).toNat = 64 - y.toNat := by
  have hy : y.toNat < 63 := by
    have h1 := h
    change BitVec.ult y (repr 63) = true at h1
    rw [BitVec.ult_eq_decide] at h1
    have e : (repr 63).toNat = 63 := by decide
    rw [e] at h1
    exact of_decide_eq_true h1
  change (iwordsize - y).toNat = 64 - y.toNat
  rw [BitVec.toNat_sub]
  have hi : iwordsize.toNat = 64 := by decide
  rw [hi]
  omega

/-- 64-bit low-mask normalization used in `Int64.shrx_shr_2`. -/
theorem sub_shl_one_toNat (y : Int64) (h : ltu y (repr 63) = true) :
    (sub (shl one y) one).toNat = 2 ^ y.toNat - 1 := by
  have hy : y.toNat < 63 := by
    have h1 := h
    change BitVec.ult y (repr 63) = true at h1
    rw [BitVec.ult_eq_decide] at h1
    have e : (repr 63).toNat = 63 := by decide
    rw [e] at h1
    exact of_decide_eq_true h1
  change (1#64 <<< y - 1#64).toNat = 2 ^ y.toNat - 1
  rw [BitVec.toNat_sub, BitVec.shiftLeft_eq' (x := 1#64) (y := y),
    BitVec.toNat_shiftLeft]
  simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have hp : 2 ^ y.toNat < 2 ^ 64 :=
    (Nat.pow_lt_pow_iff_right (by decide)).mpr (by omega)
  simp only [Nat.mod_eq_of_lt hp,
    Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.one_mul]
  exact nat_modulus_sub_one_add (Nat.two_pow_pos _) hp

/-- 64-bit mask identity used in `Int64.shrx_shr_2`. -/
theorem shru_mone_sub_iwordsize (y : Int64) (h : ltu y (repr 63) = true) :
    shru mone (sub iwordsize y) = sub (shl one y) one := by
  have hy : y.toNat < 63 := by
    have h1 := h
    change BitVec.ult y (repr 63) = true at h1
    rw [BitVec.ult_eq_decide] at h1
    have e : (repr 63).toNat = 63 := by decide
    rw [e] at h1
    exact of_decide_eq_true h1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi64 : i < 64 := hi
  show (shru mone (sub iwordsize y)).getLsbD i =
    (sub (shl one y) one).getLsbD i
  simp only [shru, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
    sub_iwordsize_toNat y h]
  change mone.toNat.testBit (64 - y.toNat + i) =
    (sub (shl one y) one).toNat.testBit i
  rw [sub_shl_one_toNat y h, Nat.testBit_two_pow_sub_one,
    BitVec.testBit_toNat]
  by_cases hiY : i < y.toNat
  · rw [mone_allOnes, BitVec.getLsbD_allOnes,
      decide_eq_true (by omega), decide_eq_true hiY]
  · rw [mone_allOnes, BitVec.getLsbD_allOnes,
      decide_eq_false (by omega), decide_eq_false hiY]

/-- `Int64.shrx_shr_2`: branch-free characterization of truncating signed
    division by a power of two. -/
theorem shrx_shr_2 (x y : Int64) (h : ltu y (repr 63) = true) :
    shrx x y =
      shr (add x (shru (shr x (repr 63)) (sub iwordsize y))) y := by
  rw [shrx_shr x y h]
  congr 1
  have hs := shr_lt_zero x
  have hw : repr (wordsize - 1) = repr 63 := by decide
  rw [hw] at hs
  rw [hs]
  cases hneg : lt x zero
  · simp only [Bool.false_eq_true, if_false]
    have hz : shru zero (sub iwordsize y) = zero := by
      show (0#64 >>> (sub iwordsize y)) = 0#64
      exact BitVec.zero_ushiftRight
    rw [hz, add_zero]
  · simp only [if_true]
    rw [shru_mone_sub_iwordsize y h]

/-- `Int64.is_power2`: return the base-two logarithm when the input is a
    power of two. -/
def is_power2 (x : Int64) : Option Int64 :=
  if x.toNat = 2 ^ x.toNat.log2 then some (repr (x.toNat.log2 : Int)) else none

/-- `Int64.is_power2'`: mixed-width variant returning the logarithm as an
    `Int32`. -/
def is_power2' (x : Int64) : Option Int32 :=
  if x.toNat = 2 ^ x.toNat.log2
  then some (I32.repr (x.toNat.log2 : Int))
  else none

private theorem is_power2_sound (n logn : Int64) (h : is_power2 n = some logn) :
    n.toNat = 2 ^ logn.toNat ∧ logn.toNat < 64 := by
  unfold is_power2 at h
  by_cases hp : n.toNat = 2 ^ n.toNat.log2
  · rw [if_pos hp] at h
    have hlog : n.toNat.log2 < 64 := by
      cases Nat.lt_or_ge n.toNat.log2 64 with
      | inl hk => exact hk
      | inr hk =>
        have h64 : (2 : Nat) ^ 64 ≤ 2 ^ n.toNat.log2 :=
          Nat.pow_le_pow_right (by decide) hk
        have hn := n.isLt
        omega
    have hlogn : logn = repr (n.toNat.log2 : Int) := (Option.some.inj h).symm
    have htoNat : logn.toNat = n.toNat.log2 := by
      rw [hlogn]
      simp only [repr, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlog (by decide))
    rw [htoNat]
    exact ⟨hp, hlog⟩
  · rw [if_neg hp] at h
    exact absurd h (by simp)

private theorem is_power2'_sound (n : Int64) (logn : Int32)
    (h : is_power2' n = some logn) :
    n.toNat = 2 ^ logn.toNat ∧ logn.toNat < 64 := by
  unfold is_power2' at h
  by_cases hp : n.toNat = 2 ^ n.toNat.log2
  · rw [if_pos hp] at h
    have hlog : n.toNat.log2 < 64 := by
      cases Nat.lt_or_ge n.toNat.log2 64 with
      | inl hk => exact hk
      | inr hk =>
        have h64 : (2 : Nat) ^ 64 ≤ 2 ^ n.toNat.log2 :=
          Nat.pow_le_pow_right (by decide) hk
        have hn := n.isLt
        omega
    have hlogn : logn = I32.repr (n.toNat.log2 : Int) := (Option.some.inj h).symm
    have htoNat : logn.toNat = n.toNat.log2 := by
      rw [hlogn]
      simp only [I32.repr, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlog (by decide))
    rw [htoNat]
    exact ⟨hp, hlog⟩
  · rw [if_neg hp] at h
    exact absurd h (by simp)

/-- `Int64.is_power2'_rng`: the 32-bit logarithm is in `[0, 64)`. -/
theorem is_power2'_rng (n : Int64) (logn : Int32)
    (h : is_power2' n = some logn) :
    0 ≤ I32.unsigned logn ∧ I32.unsigned logn < (wordsize : Int) := by
  obtain ⟨-, hlt⟩ := is_power2'_sound n logn h
  show (0 : Int) ≤ (logn.toNat : Int) ∧ (logn.toNat : Int) < 64
  omega

/-- `Int64.is_power2'_range`: a recognized 32-bit logarithm is a valid
    64-bit shift count. -/
theorem is_power2'_range (n : Int64) (logn : Int32)
    (h : is_power2' n = some logn) : I32.ltu logn iwordsize' = true := by
  obtain ⟨-, hlt⟩ := is_power2'_sound n logn h
  show BitVec.ult logn iwordsize' = true
  rw [BitVec.ult_eq_decide]
  have e : iwordsize'.toNat = 64 := by decide
  rw [e]
  simpa using hlt

/-- `Int64.is_power2'_correct`: arithmetic characterization of the
    mixed-width power-of-two test. -/
theorem is_power2'_correct (n : Int64) (logn : Int32)
    (h : is_power2' n = some logn) :
    unsigned n = 2 ^ logn.toNat := by
  obtain ⟨he, -⟩ := is_power2'_sound n logn h
  simp only [unsigned, he]
  exact Int.natCast_pow 2 logn.toNat

/-- `Int64.shl'_mul_two_p`: a mixed-width left shift is multiplication by
    the corresponding power of two. -/
theorem shl'_mul_two_p (x : Int64) (y : Int32) :
    shl' x y = mul x (repr ((2 ^ y.toNat : Nat) : Int)) := by
  have hc : (repr (I32.unsigned y)).toNat = y.toNat := by
    simp only [repr, I32.unsigned, BitVec.toNat_ofInt]
    rw [Int.emod_eq_of_lt (by omega)
      (by norm_cast; exact Nat.lt_of_lt_of_le y.isLt (by omega)), Int.toNat_natCast]
  show x <<< repr (I32.unsigned y) = x * BitVec.ofInt 64 ((2 ^ y.toNat : Nat) : Int)
  rw [BitVec.shiftLeft_eq', hc, BitVec.shiftLeft_eq_mul_twoPow,
    BitVec.ofInt_natCast]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]

/-- `Int64.shl'_one_two_p`. -/
theorem shl'_one_two_p (y : Int32) :
    shl' one y = repr ((2 ^ y.toNat : Nat) : Int) := by
  rw [shl'_mul_two_p, mul_commut, mul_one]

/-- `Int64.shl'_mul`: shifting is multiplication by the shifted value of
    one. -/
theorem shl'_mul (x : Int64) (y : Int32) : shl' x y = mul x (shl' one y) := by
  rw [shl'_one_two_p, shl'_mul_two_p]

/-- `Int64.mul_pow2'`: multiplication by a power recognized with a 32-bit
    logarithm is the corresponding mixed-width left shift. -/
theorem mul_pow2' (x n : Int64) (logn : Int32)
    (h : is_power2' n = some logn) : mul x n = shl' x logn := by
  rw [shl'_mul, shl'_one_two_p]
  congr 1
  rw [← repr_unsigned n]
  congr 1
  have hc := is_power2'_correct n logn h
  exact hc

/-- `Int64.shl'_zero`. -/
theorem shl'_zero (x : Int64) : shl' x I32.zero = x := by
  simp [shl', shl, I32.unsigned_zero, repr, BitVec.shiftLeft_eq']

/-- `Int64.shru'_zero`. -/
theorem shru'_zero (x : Int64) : shru' x I32.zero = x := by
  simp [shru', shru, I32.unsigned_zero, repr, BitVec.ushiftRight_eq']

/-- `Int64.shr'_zero`. -/
theorem shr'_zero (x : Int64) : shr' x I32.zero = x := by
  simp [shr', shr, I32.unsigned_zero, repr, BitVec.sshiftRight_eq']

/-- `Int64.shrx'_zero`. -/
theorem shrx'_zero (x : Int64) : shrx' x I32.zero = x := by
  unfold shrx'
  rw [shl'_zero, divs_one]

private theorem mixed_count_toNat (y : Int32) :
    (repr (I32.unsigned y)).toNat = y.toNat := by
  simp only [repr, I32.unsigned, BitVec.toNat_ofInt]
  rw [Int.emod_eq_of_lt (by omega)
    (by norm_cast; exact Nat.lt_of_lt_of_le y.isLt (by omega)), Int.toNat_natCast]

/-- `Int64.shrx'_shr_2`: mixed-width branch-free characterization of
    truncating signed division by a power of two. -/
theorem shrx'_shr_2 (x : Int64) (y : Int32)
    (h : I32.ltu y (I32.repr 63) = true) :
    shrx' x y =
      shr' (add x (shru' (shr' x (I32.repr 63))
        (I32.sub (I32.repr 64) y))) y := by
  have hy : y.toNat < 63 := by
    change BitVec.ult y (I32.repr 63) = true at h
    rw [BitVec.ult_eq_decide] at h
    have e : (I32.repr 63).toNat = 63 := by decide
    rw [e] at h
    exact of_decide_eq_true h
  have hy64 : ltu (repr (I32.unsigned y)) (repr 63) = true := by
    show BitVec.ult (repr (I32.unsigned y)) (repr 63) = true
    rw [BitVec.ult_eq_decide, mixed_count_toNat]
    have e : (repr 63).toNat = 63 := by decide
    rw [e]
    exact decide_eq_true hy
  have hsub32 : (I32.sub (I32.repr 64) y).toNat = 64 - y.toNat := by
    change (I32.repr 64 - y).toNat = 64 - y.toNat
    rw [BitVec.toNat_sub]
    have e : (I32.repr 64).toNat = 64 := by decide
    rw [e]
    omega
  have hsub :
      repr (I32.unsigned (I32.sub (I32.repr 64) y)) =
        sub iwordsize (repr (I32.unsigned y)) := by
    apply BitVec.eq_of_toNat_eq
    rw [mixed_count_toNat, sub_iwordsize_toNat _ hy64, mixed_count_toNat,
      hsub32]
  change shrx x (repr (I32.unsigned y)) =
    shr (add x
      (shru (shr x (repr (I32.unsigned (I32.repr 63))))
        (repr (I32.unsigned (I32.sub (I32.repr 64) y)))))
      (repr (I32.unsigned y))
  have h63 : repr (I32.unsigned (I32.repr 63)) = repr 63 := by decide
  rw [h63, hsub]
  exact shrx_shr_2 x (repr (I32.unsigned y)) hy64

private theorem mixed_count_add_toNat (y z : Int32)
    (hy : I32.ltu y iwordsize' = true) (hz : I32.ltu z iwordsize' = true) :
    (I32.add y z).toNat = y.toNat + z.toNat := by
  have hy' := I32.ltu_inv y iwordsize' hy
  have hz' := I32.ltu_inv z iwordsize' hz
  have hi : I32.unsigned iwordsize' = 64 := by decide
  rw [hi] at hy' hz'
  simp only [I32.unsigned] at hy' hz'
  change (y + z).toNat = y.toNat + z.toNat
  rw [BitVec.toNat_add]
  apply Nat.mod_eq_of_lt
  exact Nat.lt_trans (show y.toNat + z.toNat < 128 by omega) (by decide)

/-- `Int64.shl'_shl'`: composition of in-range mixed-width left shifts. -/
theorem shl'_shl' (x : Int64) (y z : Int32)
    (hy : I32.ltu y iwordsize' = true) (hz : I32.ltu z iwordsize' = true)
    (_hs : I32.ltu (I32.add y z) iwordsize' = true) :
    shl' (shl' x y) z = shl' x (I32.add y z) := by
  simp only [shl', shl, BitVec.shiftLeft_eq', mixed_count_toNat,
    mixed_count_add_toNat y z hy hz]
  rw [BitVec.shiftLeft_add]

/-- `Int64.shru'_shru'`: composition of in-range mixed-width logical
    right shifts. -/
theorem shru'_shru' (x : Int64) (y z : Int32)
    (hy : I32.ltu y iwordsize' = true) (hz : I32.ltu z iwordsize' = true)
    (_hs : I32.ltu (I32.add y z) iwordsize' = true) :
    shru' (shru' x y) z = shru' x (I32.add y z) := by
  simp only [shru', shru, BitVec.ushiftRight_eq', mixed_count_toNat,
    mixed_count_add_toNat y z hy hz]
  rw [← BitVec.shiftRight_add]

/-- `Int64.shr'_shr'`: composition of in-range mixed-width arithmetic
    right shifts. -/
theorem shr'_shr' (x : Int64) (y z : Int32)
    (hy : I32.ltu y iwordsize' = true) (hz : I32.ltu z iwordsize' = true)
    (_hs : I32.ltu (I32.add y z) iwordsize' = true) :
    shr' (shr' x y) z = shr' x (I32.add y z) := by
  simp only [shr', shr, BitVec.sshiftRight_eq', mixed_count_toNat,
    mixed_count_add_toNat y z hy hz]
  rw [← BitVec.sshiftRight_add]

/-- `Int64.divu_pow2'`: mixed-width unsigned division by a recognized power
    of two is logical right shift. -/
theorem divu_pow2' (x n : Int64) (logn : Int32)
    (h : is_power2' n = some logn) : divu x n = shru' x logn := by
  obtain ⟨he, hlt⟩ := is_power2'_sound n logn h
  have hn : n = BitVec.twoPow 64 logn.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_twoPow_of_lt hlt, he]
  have hc : (repr (I32.unsigned logn)).toNat = logn.toNat := by
    simp only [repr, I32.unsigned, BitVec.toNat_ofInt]
    rw [Int.emod_eq_of_lt (by omega)
      (by norm_cast; exact Nat.lt_of_lt_of_le logn.isLt (by omega)), Int.toNat_natCast]
  show x / n = x >>> repr (I32.unsigned logn)
  rw [hn, BitVec.udiv_twoPow_eq_of_lt hlt, BitVec.ushiftRight_eq', hc]

/-- `Int64.is_power2_rng`: the returned logarithm lies in
    `[0, wordsize)`. -/
theorem is_power2_rng (n logn : Int64) (h : is_power2 n = some logn) :
    0 ≤ unsigned logn ∧ unsigned logn < (wordsize : Int) := by
  obtain ⟨-, hlt⟩ := is_power2_sound n logn h
  show (0 : Int) ≤ (logn.toNat : Int) ∧ (logn.toNat : Int) < 64
  omega

/-- `Int64.is_power2_range`: a recognized logarithm is a valid shift count. -/
theorem is_power2_range (n logn : Int64) (h : is_power2 n = some logn) :
    ltu logn iwordsize = true := by
  obtain ⟨-, hlt⟩ := is_power2_sound n logn h
  show BitVec.ult logn iwordsize = true
  rw [BitVec.ult_eq_decide]
  have e : iwordsize.toNat = 64 := by decide
  rw [e]
  simpa using hlt

/-- `Int64.is_power2_correct`: a recognized value is exactly two raised
    to the returned logarithm. -/
theorem is_power2_correct (n logn : Int64) (h : is_power2 n = some logn) :
    unsigned n = 2 ^ logn.toNat := by
  obtain ⟨he, -⟩ := is_power2_sound n logn h
  simp only [unsigned, he]
  exact Int.natCast_pow 2 logn.toNat

/-- `Int64.is_power2_two_p`: every in-range power of two is recognized. -/
theorem is_power2_two_p (n : Nat) (h : n < wordsize) :
    is_power2 (repr ((2 ^ n : Nat) : Int)) = some (repr (n : Int)) := by
  have h' : n < 64 := h
  have ht : (repr ((2 ^ n : Nat) : Int)).toNat = 2 ^ n := by
    simp only [repr, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt ((Nat.pow_lt_pow_iff_right (by decide)).mpr h')
  unfold is_power2
  rw [ht, Nat.log2_two_pow]
  simp

/-- `Int64.divu_pow2`: unsigned division by a power of two is a logical
    right shift. -/
theorem divu_pow2 (x n logn : Int64) (h : is_power2 n = some logn) :
    divu x n = shru x logn := by
  obtain ⟨he, hlt⟩ := is_power2_sound n logn h
  have hn : n = BitVec.twoPow 64 logn.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_twoPow_of_lt hlt, he]
  show x / n = x >>> logn
  rw [hn, BitVec.udiv_twoPow_eq_of_lt hlt, BitVec.ushiftRight_eq']

/-- `Int64.divs_pow2`: signed division by a power of two is `shrx`. -/
theorem divs_pow2 (x n logn : Int64) (h : is_power2 n = some logn) :
    divs x n = shrx x logn := by
  obtain ⟨he, hlt⟩ := is_power2_sound n logn h
  have hn : n = shl one logn := by
    apply BitVec.eq_of_toNat_eq
    rw [he, show shl one logn = BitVec.twoPow 64 logn.toNat
          from BitVec.shiftLeft_eq' (x := one) (y := logn),
      BitVec.toNat_twoPow_of_lt hlt]
  show divs x n = divs x (shl one logn)
  rw [← hn]

/-- `Int64.shrx_zero`: division by `2^0` is the identity. -/
theorem shrx_zero (x : Int64) : shrx x zero = x := by
  have h : shl one zero = one := by decide
  unfold shrx
  rw [h, divs_one]

/-- `Int64.modu_and`: unsigned modulus by `2^n` is masking with
    `2^n - 1`. -/
theorem modu_and (x n logn : Int64) (h : is_power2 n = some logn) :
    modu x n = and x (sub n one) := by
  obtain ⟨he, hlt⟩ := is_power2_sound n logn h
  have hp := Nat.two_pow_pos logn.toNat
  apply BitVec.eq_of_toNat_eq
  show (x % n).toNat = (x &&& (n - 1#64)).toNat
  have hsub : (n - 1#64).toNat = 2 ^ logn.toNat - 1 := by
    have h1 : (n - 1#64).toNat = (2 ^ 64 - (1#64).toNat + n.toNat) % 2 ^ 64 :=
      BitVec.toNat_sub n 1#64
    have h2 : (2 : Nat) ^ logn.toNat < 2 ^ 64 :=
      (Nat.pow_lt_pow_iff_right (by decide)).mpr hlt
    rw [h1, he]
    have e : (1#64).toNat = 1 := rfl
    rw [e]
    omega
  rw [BitVec.toNat_umod, BitVec.toNat_and, hsub, he, nat_and_two_pow_sub_one]

/-! ### Decomposing 64-bit integers into 32-bit halves —
  Integers.v `Int64.loword`, `Int64.hiword`, `Int64.ofwords`.

  CompCert: `loword n = Int.repr (unsigned n)`,
  `hiword n = Int.repr (unsigned (shru n (repr 32)))`,
  `ofwords hi lo = or (shl (repr (Int.unsigned hi)) (repr 32))
                      (repr (Int.unsigned lo))`.
  `BitVec.setWidth` computes exactly these `repr`-of-`unsigned`
  conversions (truncation resp. zero-extension). -/

/-- `Int64.loword`: the low 32-bit half. -/
def loword (n : Int64) : Int32 := BitVec.setWidth 32 n

/-- `Int64.hiword`: the high 32-bit half. -/
def hiword (n : Int64) : Int32 := BitVec.setWidth 32 (n >>> (32 : Nat))

/-- `Int64.ofwords`: assemble a 64-bit integer from two 32-bit halves. -/
def ofwords (hi lo : Int32) : Int64 :=
  (BitVec.setWidth 64 hi) <<< (32 : Nat) ||| BitVec.setWidth 64 lo

/-- `Int64.lo_ofwords`. -/
theorem lo_ofwords (hi lo : Int32) : loword (ofwords hi lo) = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  have h32 : i < 32 := h
  simp [loword, ofwords, h32]

/-- `Int64.hi_ofwords`. -/
theorem hi_ofwords (hi lo : Int32) : hiword (ofwords hi lo) = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  have h32 : i < 32 := h
  have e1 : ¬ (32 + i < 32) := by omega
  have e2 : 32 + i < 64 := by omega
  have e3 : 32 + i - 32 = i := by omega
  simp [hiword, ofwords, h32, e1, e2, e3]

/-- `Int64.ofwords_recompose`. -/
theorem ofwords_recompose (n : Int64) : ofwords (hiword n) (loword n) = n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  have h64 : i < 64 := h
  by_cases hc : i < 32
  · simp [ofwords, hiword, loword, hc, h64]
  · have e1 : i - 32 < 32 := by omega
    have e2 : 32 + (i - 32) = i := by omega
    simp [ofwords, hiword, loword, hc, h64, e1, e2]

/-- Structural form of `Int64.ofwords`: concatenation of the high and low
    32-bit words.  This is the `BitVec` counterpart of its CompCert
    shift-and-or definition. -/
theorem ofwords_eq_append (hi lo : Int32) : ofwords hi lo = hi ++ lo := by
  apply BitVec.eq_of_toNat_eq
  have hhi : hi.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le hi.isLt (by omega)
  have hlo : lo.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le lo.isLt (by omega)
  have hsh : hi.toNat <<< 32 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    have hh := hi.isLt
    omega
  simp only [ofwords, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth, BitVec.toNat_append]
  rw [Nat.mod_eq_of_lt hhi, Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt hsh]

/-- `Int64.ofwords_add`: assembling two words agrees with the arithmetic
    representation `hi * 2^32 + lo`. -/
theorem ofwords_add (lo hi : Int32) :
    ofwords hi lo = repr (I32.unsigned hi * 2 ^ 32 + I32.unsigned lo) := by
  rw [ofwords_eq_append]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt hi.toNat, Nat.shiftLeft_eq]
  simp only [repr, I32.unsigned, BitVec.toNat_ofInt]
  have hb : hi.toNat * 2 ^ 32 + lo.toNat < 2 ^ 64 := by
    have hh := hi.isLt
    have hl := lo.isLt
    omega
  norm_cast
  rw [show 32 + 32 = 64 by omega, Nat.mod_eq_of_lt hb]
  exact (Int.toNat_natCast _).symm

/-- `Int64.ofwords_add'`: unsigned value of an assembled pair of words. -/
theorem ofwords_add' (lo hi : Int32) :
    unsigned (ofwords hi lo) = I32.unsigned hi * 2 ^ 32 + I32.unsigned lo := by
  rw [ofwords_add]
  apply unsigned_repr
  · have hh := I32.unsigned_range hi
    have hl := I32.unsigned_range lo
    omega
  · have hh := I32.unsigned_range hi
    have hl := I32.unsigned_range lo
    simp only [I32.modulus] at hh hl
    simp only [max_unsigned]
    omega

/-- `Int64.decompose_and`: bitwise conjunction distributes over the two
    32-bit halves of an assembled word. -/
theorem decompose_and (xh xl yh yl : Int32) :
    and (ofwords xh xl) (ofwords yh yl) =
      ofwords (I32.and xh yh) (I32.and xl yl) := by
  simp only [ofwords_eq_append, and, I32.and]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
  split <;> rfl

/-- `Int64.decompose_or`: bitwise disjunction distributes over the two
    32-bit halves of an assembled word. -/
theorem decompose_or (xh xl yh yl : Int32) :
    or (ofwords xh xl) (ofwords yh yl) =
      ofwords (I32.or xh yh) (I32.or xl yl) := by
  simp only [ofwords_eq_append, or, I32.or]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_append]
  split <;> rfl

/-- `Int64.decompose_xor`: bitwise exclusive-or distributes over the two
    32-bit halves of an assembled word. -/
theorem decompose_xor (xh xl yh yl : Int32) :
    xor (ofwords xh xl) (ofwords yh yl) =
      ofwords (I32.xor xh yh) (I32.xor xl yl) := by
  simp only [ofwords_eq_append, xor, I32.xor]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]
  split <;> rfl

/-- `Int64.decompose_not`: bitwise complement distributes over the two
    32-bit halves of an assembled word. -/
theorem decompose_not (xh xl : Int32) :
    not (ofwords xh xl) = ofwords (I32.not xh) (I32.not xl) := by
  unfold not I32.not
  rw [← decompose_xor]
  have hm : mone = ofwords I32.mone I32.mone := by decide
  rw [hm]

/-- `Int64.decompose_ltu`: unsigned comparison of assembled words is
    lexicographic comparison of their high and low halves. -/
theorem decompose_ltu (xh xl yh yl : Int32) :
    ltu (ofwords xh xl) (ofwords yh yl) =
      if I32.eq xh yh then I32.ltu xl yl else I32.ltu xh yh := by
  by_cases he : xh = yh
  · subst yh
    rw [I32.eq_true, if_pos rfl]
    unfold ltu I32.ltu
    rw [BitVec.ult_eq_decide, BitVec.ult_eq_decide,
      ofwords_eq_append, ofwords_eq_append, BitVec.toNat_append,
      BitVec.toNat_append]
    rw [← Nat.shiftLeft_add_eq_or_of_lt xl.isLt xh.toNat,
      ← Nat.shiftLeft_add_eq_or_of_lt yl.isLt xh.toNat]
    simp only [Nat.shiftLeft_eq]
    simp only [decide_eq_decide]
    omega
  · rw [I32.eq_false _ _ he, if_neg (by simp)]
    unfold ltu I32.ltu
    rw [BitVec.ult_eq_decide, BitVec.ult_eq_decide,
      ofwords_eq_append, ofwords_eq_append, BitVec.toNat_append,
      BitVec.toNat_append]
    rw [← Nat.shiftLeft_add_eq_or_of_lt xl.isLt xh.toNat,
      ← Nat.shiftLeft_add_eq_or_of_lt yl.isLt yh.toNat]
    simp only [Nat.shiftLeft_eq]
    simp only [decide_eq_decide]
    have hne : xh.toNat ≠ yh.toNat := fun h => he (BitVec.eq_of_toNat_eq h)
    have hxl := xl.isLt
    have hyl := yl.isLt
    omega

/-- Equality of assembled 64-bit words is componentwise equality of their
    32-bit halves; the injectivity counterpart used by the CompCert
    `decompose_*` family. -/
theorem ofwords_eq_iff (xh xl yh yl : Int32) :
    ofwords xh xl = ofwords yh yl ↔ xh = yh ∧ xl = yl := by
  constructor
  · intro h
    constructor
    · have hh := congrArg hiword h
      simpa only [hi_ofwords] using hh
    · have hl := congrArg loword h
      simpa only [lo_ofwords] using hl
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Two 64-bit words are equal exactly when both of their 32-bit halves
    are equal. -/
theorem eq_iff_hiword_loword (x y : Int64) :
    x = y ↔ hiword x = hiword y ∧ loword x = loword y := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hh, hl⟩
    rw [← ofwords_recompose x, ← ofwords_recompose y, hh, hl]

/-- An assembled word is zero exactly when both halves are zero. -/
theorem ofwords_eq_zero_iff (xh xl : Int32) :
    ofwords xh xl = zero ↔ xh = I32.zero ∧ xl = I32.zero := by
  have hz : zero = ofwords I32.zero I32.zero := by decide
  rw [hz, ofwords_eq_iff]

/-- An assembled word is all ones exactly when both halves are all ones. -/
theorem ofwords_eq_mone_iff (xh xl : Int32) :
    ofwords xh xl = mone ↔ xh = I32.mone ∧ xl = I32.mone := by
  have hm : mone = ofwords I32.mone I32.mone := by decide
  rw [hm, ofwords_eq_iff]

-- TODO: the remaining `decompose_*` arithmetic theorems.

end I64

end LCC
