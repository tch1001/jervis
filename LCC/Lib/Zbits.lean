/-
  LCC — Lean C Compiler
  Port of CompCert `lib/Zbits.v`.

  Additional arithmetic and bit-manipulation facts over mathematical
  integers.  The declarations live in `Zbits` so they do not collide with
  the fixed-width integer APIs (`I32`/`I64`).
-/

import LCC.Lib.Coqlib

namespace LCC
namespace Zbits

/-! ## Congruence modulo a positive integer -/

/-- `Zbits.eqmod`. -/
def eqmod (modul x y : Int) : Prop := ∃ k, x = k * modul + y

/-- `Zbits.eqmod_refl`. -/
theorem eqmod_refl (modul x : Int) : eqmod modul x x :=
  ⟨0, by simp⟩

/-- `Zbits.eqmod_refl2`. -/
theorem eqmod_refl2 (modul x y : Int) (h : x = y) : eqmod modul x y := by
  subst y
  exact eqmod_refl modul x

/-- `Zbits.eqmod_sym`. -/
theorem eqmod_sym {modul x y : Int} (h : eqmod modul x y) :
    eqmod modul y x := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨-k, ?_⟩
  simp only [Int.neg_mul]
  omega

/-- `Zbits.eqmod_trans`. -/
theorem eqmod_trans {modul x y z : Int}
    (hxy : eqmod modul x y) (hyz : eqmod modul y z) :
    eqmod modul x z := by
  obtain ⟨k₁, rfl⟩ := hxy
  obtain ⟨k₂, rfl⟩ := hyz
  refine ⟨k₁ + k₂, ?_⟩
  simp [Int.add_mul, Int.add_assoc]

/-- `Zbits.eqmod_mod_eq`. -/
theorem eqmod_mod_eq {modul x y : Int} (h : eqmod modul x y) :
    x % modul = y % modul := by
  obtain ⟨k, rfl⟩ := h
  simp

/-- `Zbits.eqmod_mod`. -/
theorem eqmod_mod (modul x : Int) : eqmod modul x (x % modul) := by
  refine ⟨x / modul, ?_⟩
  exact (Int.ediv_mul_add_emod x modul).symm

/-- `Zbits.eqmod_small_eq`. -/
theorem eqmod_small_eq {modul x y : Int} (h : eqmod modul x y)
    (hx : 0 ≤ x ∧ x < modul) (hy : 0 ≤ y ∧ y < modul) : x = y := by
  have hmod := eqmod_mod_eq h
  rw [Int.emod_eq_of_lt hx.1 hx.2, Int.emod_eq_of_lt hy.1 hy.2] at hmod
  exact hmod

/-- `Zbits.eqmod_add`. -/
theorem eqmod_add {modul a b c d : Int}
    (hab : eqmod modul a b) (hcd : eqmod modul c d) :
    eqmod modul (a + c) (b + d) := by
  obtain ⟨k₁, rfl⟩ := hab
  obtain ⟨k₂, rfl⟩ := hcd
  refine ⟨k₁ + k₂, ?_⟩
  simp [Int.add_mul, Int.add_assoc, Int.add_comm, Int.add_left_comm]

/-- `Zbits.eqmod_neg`. -/
theorem eqmod_neg {modul x y : Int} (h : eqmod modul x y) :
    eqmod modul (-x) (-y) := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨-k, ?_⟩
  simp only [Int.neg_add, Int.neg_mul]

/-- `Zbits.eqmod_sub`. -/
theorem eqmod_sub {modul a b c d : Int}
    (hab : eqmod modul a b) (hcd : eqmod modul c d) :
    eqmod modul (a - c) (b - d) := by
  exact eqmod_add hab (eqmod_neg hcd)

/-- `Zbits.eqmod_mult`. -/
theorem eqmod_mult {modul a b c d : Int}
    (hac : eqmod modul a c) (hbd : eqmod modul b d) :
    eqmod modul (a * b) (c * d) := by
  obtain ⟨k₁, rfl⟩ := hac
  obtain ⟨k₂, rfl⟩ := hbd
  refine ⟨k₁ * k₂ * modul + c * k₂ + k₁ * d, ?_⟩
  simp [Int.mul_add, Int.add_assoc,
    Int.add_comm, Int.add_left_comm, Int.mul_comm, Int.mul_left_comm]

/-- `Zbits.eqmod_divides`. -/
theorem eqmod_divides {n m x y : Int} (hxy : eqmod n x y)
    (hdiv : m ∣ n) : eqmod m x y := by
  obtain ⟨k₁, hxy⟩ := hxy
  obtain ⟨k₂, rfl⟩ := hdiv
  refine ⟨k₁ * k₂, ?_⟩
  simpa [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hxy

/-! ## Fast normalization modulo `2^n` -/

/-- `Zbits.P_mod_two_p`: retain the low `n` bits of a positive integer. -/
def P_mod_two_p : Pos → Nat → Int
  | _, 0 => 0
  | .xH, _ + 1 => 1
  | .xO q, n + 1 => 2 * P_mod_two_p q n
  | .xI q, n + 1 => 2 * P_mod_two_p q n + 1

/-- `Zbits.P_mod_two_p_range`. -/
theorem P_mod_two_p_range (p : Pos) (n : Nat) :
    0 ≤ P_mod_two_p p n ∧ P_mod_two_p p n < (2 : Int) ^ n := by
  induction n generalizing p with
  | zero => simp [P_mod_two_p]
  | succ n ih =>
    cases p with
    | xH =>
      simp only [P_mod_two_p]
      have hp : (1 : Int) < 2 ^ (n + 1) := by
        have hpos : (0 : Int) < 2 ^ (n + 1) := Int.pow_pos (by decide)
        rw [Int.pow_succ] at hpos ⊢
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

private theorem P_mod_two_p_eqmod (p : Pos) (n : Nat) :
    eqmod ((2 : Int) ^ n) (p.toNat : Int) (P_mod_two_p p n) := by
  induction n generalizing p with
  | zero =>
    refine ⟨(p.toNat : Int), ?_⟩
    simp [P_mod_two_p]
  | succ n ih =>
    cases p with
    | xH =>
      refine ⟨0, ?_⟩
      simp [P_mod_two_p, Pos.toNat]
    | xO p =>
      obtain ⟨k, hk⟩ := ih p
      refine ⟨k, ?_⟩
      change (2 : Int) * (p.toNat : Int) =
        k * ((2 : Int) ^ n * 2) + 2 * P_mod_two_p p n
      rw [hk]
      simp [Int.mul_add, Int.mul_comm, Int.mul_left_comm]
    | xI p =>
      obtain ⟨k, hk⟩ := ih p
      refine ⟨k, ?_⟩
      change (2 : Int) * (p.toNat : Int) + 1 =
        k * ((2 : Int) ^ n * 2) + (2 * P_mod_two_p p n + 1)
      rw [hk]
      simp [Int.mul_add, Int.mul_comm, Int.mul_left_comm]
      omega

/-- `Zbits.P_mod_two_p_eq`. -/
theorem P_mod_two_p_eq (p : Pos) (n : Nat) :
    P_mod_two_p p n = (p.toNat : Int) % (2 : Int) ^ n := by
  have hmod := eqmod_mod_eq (P_mod_two_p_eqmod p n)
  obtain ⟨h0, hlt⟩ := P_mod_two_p_range p n
  rw [Int.emod_eq_of_lt h0 hlt] at hmod
  exact hmod.symm

private theorem Pos.toNat_ofNat_succ_zbits (n : Nat) :
    (Pos.ofNat (n + 1)).toNat = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Pos.ofNat, Pos.toNat_succ, ih]

/-- `Zbits.Z_mod_two_p`: fast normalization of a signed integer to its
    representative in `[0, 2^n)`. -/
def Z_mod_two_p : Int → Nat → Int
  | .ofNat 0, _ => 0
  | .ofNat (k + 1), n => P_mod_two_p (Pos.ofNat (k + 1)) n
  | .negSucc k, n =>
      let r := P_mod_two_p (Pos.ofNat (k + 1)) n
      if r = 0 then 0 else (2 : Int) ^ n - r

/-- `Zbits.Z_mod_two_p_range`. -/
theorem Z_mod_two_p_range (x : Int) (n : Nat) :
    0 ≤ Z_mod_two_p x n ∧ Z_mod_two_p x n < (2 : Int) ^ n := by
  have hpow : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  cases x with
  | ofNat k =>
    cases k with
    | zero => simp [Z_mod_two_p, hpow]
    | succ k => simpa [Z_mod_two_p] using P_mod_two_p_range (Pos.ofNat (k + 1)) n
  | negSucc k =>
    let r := P_mod_two_p (Pos.ofNat (k + 1)) n
    have hrange : 0 ≤ r ∧ r < (2 : Int) ^ n :=
      P_mod_two_p_range (Pos.ofNat (k + 1)) n
    by_cases hr : r = 0
    · simp [Z_mod_two_p, r, hr, hpow]
    · simp [Z_mod_two_p, r, hr]
      omega

private theorem Z_mod_two_p_eqmod (x : Int) (n : Nat) :
    eqmod ((2 : Int) ^ n) x (Z_mod_two_p x n) := by
  cases x with
  | ofNat k =>
    cases k with
    | zero => exact eqmod_refl _ 0
    | succ k =>
      have h := P_mod_two_p_eqmod (Pos.ofNat (k + 1)) n
      rw [Pos.toNat_ofNat_succ_zbits] at h
      simpa [Z_mod_two_p] using h
  | negSucc k =>
    let r := P_mod_two_p (Pos.ofNat (k + 1)) n
    have hpos := P_mod_two_p_eqmod (Pos.ofNat (k + 1)) n
    rw [Pos.toNat_ofNat_succ_zbits] at hpos
    have hneg := eqmod_neg hpos
    by_cases hr : r = 0
    · rw [show P_mod_two_p (Pos.ofNat (k + 1)) n = r from rfl, hr] at hneg
      simpa [Z_mod_two_p, r, hr, Int.negSucc_eq] using hneg
    · have hstep : eqmod ((2 : Int) ^ n) (-r) ((2 : Int) ^ n - r) := by
        refine ⟨-1, ?_⟩
        omega
      have h := eqmod_trans hneg hstep
      simpa [Z_mod_two_p, r, hr, Int.negSucc_eq] using h

/-- `Zbits.Z_mod_two_p_eq`. -/
theorem Z_mod_two_p_eq (x : Int) (n : Nat) :
    Z_mod_two_p x n = x % (2 : Int) ^ n := by
  have hmod := eqmod_mod_eq (Z_mod_two_p_eqmod x n)
  obtain ⟨h0, hlt⟩ := Z_mod_two_p_range x n
  rw [Int.emod_eq_of_lt h0 hlt] at hmod
  exact hmod.symm

/-! ## Bit-level decomposition -/

/-- Shift `x` left by one bit and insert `b` as its low bit
    (`Zbits.Zshiftin`). -/
def Zshiftin (b : Bool) (x : Int) : Int :=
  2 * x + if b then 1 else 0

/-- Arithmetic division by two, corresponding to Coq's `Z.div2`. -/
def Zdiv2 (x : Int) : Int := x >>> 1

/-- The low bit of an integer. -/
def Zodd (x : Int) : Bool := decide (x % 2 = 1)

/-- Coq's infinite two's-complement `Z.testbit`, with a natural bit index. -/
def Ztestbit (x : Int) (n : Nat) : Bool :=
  decide ((x >>> n) % 2 = 1)

/-- On nonnegative integers, `Ztestbit` is Lean's `Nat.testBit`. -/
theorem Ztestbit_natCast (x i : Nat) : Ztestbit (x : Int) i = x.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change decide (((((x >>> i) : Nat) : Int) % 2) = 1) =
    decide (x / 2 ^ i % 2 = 1)
  rw [Nat.shiftRight_eq_div_pow]
  congr 1
  norm_cast

/-- `Zbits.Ztestbit_0`. -/
@[simp] theorem Ztestbit_0 (n : Nat) : Ztestbit 0 n = false := by
  simp [Ztestbit]

/-- `Zbits.Ztestbit_1`. -/
theorem Ztestbit_1 (n : Nat) : Ztestbit 1 n = decide (n = 0) := by
  cases n with
  | zero => decide
  | succ n =>
    change decide ((((1 : Nat) >>> (n + 1) : Nat) : Int) % 2 = 1) = false
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.one_lt_two_pow' n)]
    decide

/-- `Zbits.Ztestbit_m1`. -/
@[simp] theorem Ztestbit_m1 (n : Nat) : Ztestbit (-1) n = true := by
  have hs : (-1 : Int) >>> n = -1 := by
    change Int.negSucc (0 >>> n) = Int.negSucc 0
    rw [Nat.zero_shiftRight]
  unfold Ztestbit
  rw [hs]
  decide

/-- `Zbits.Zshiftin_spec`. -/
theorem Zshiftin_spec (b : Bool) (x : Int) :
    Zshiftin b x = 2 * x + if b then 1 else 0 := rfl

/-- One arithmetic right shift removes a bit inserted by `Zshiftin`. -/
private theorem Zshiftin_shiftr_one (b : Bool) (x : Int) :
    Zshiftin b x >>> 1 = x := by
  rw [Int.shiftRight_eq_div_pow]
  cases b <;> simp [Zshiftin, Int.mul_add_ediv_left]

/-- `Zbits.Zshiftin_inj`. -/
theorem Zshiftin_inj {b₁ b₂ : Bool} {x₁ x₂ : Int}
    (h : Zshiftin b₁ x₁ = Zshiftin b₂ x₂) : b₁ = b₂ ∧ x₁ = x₂ := by
  cases b₁ <;> cases b₂ <;> simp [Zshiftin] at h ⊢ <;> omega

/-- `Zbits.Zdecomp`. -/
theorem Zdecomp (x : Int) : x = Zshiftin (Zodd x) (Zdiv2 x) := by
  have hdiv := Int.ediv_mul_add_emod x 2
  have hnonneg := Int.emod_nonneg x (by decide : (2 : Int) ≠ 0)
  have hlt := Int.emod_lt_of_pos x (by decide : (0 : Int) < 2)
  have hcases : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rw [Zdiv2, Int.shiftRight_eq_div_pow]
  rcases hcases with hzero | hone
  · simp [Zodd, Zshiftin, hzero]
    omega
  · simp [Zodd, Zshiftin, hone]
    omega

/-- `Zbits.Ztestbit_shiftin_base`. -/
@[simp] theorem Ztestbit_shiftin_base (b : Bool) (x : Int) :
    Ztestbit (Zshiftin b x) 0 = b := by
  cases b <;> simp [Ztestbit, Zshiftin]

/-- `Zbits.Ztestbit_shiftin_succ`. -/
@[simp] theorem Ztestbit_shiftin_succ (b : Bool) (x : Int) (n : Nat) :
    Ztestbit (Zshiftin b x) (n + 1) = Ztestbit x n := by
  unfold Ztestbit
  rw [show n + 1 = 1 + n by omega, Int.shiftRight_add,
    Zshiftin_shiftr_one]

/-- `Zbits.Ztestbit_base`. -/
@[simp] theorem Ztestbit_base (x : Int) : Ztestbit x 0 = Zodd x := by
  simp [Ztestbit, Zodd]

/-- `Zbits.Ztestbit_succ`. -/
@[simp] theorem Ztestbit_succ (x : Int) (n : Nat) :
    Ztestbit x (n + 1) = Ztestbit (Zdiv2 x) n := by
  unfold Ztestbit Zdiv2
  rw [show n + 1 = 1 + n by omega, Int.shiftRight_add]

/-- `Zbits.eqmod_same_bits`: equality of the low `n` bits implies
    congruence modulo `2^n`. -/
theorem eqmod_same_bits (n : Nat) (x y : Int)
    (hbits : ∀ i, i < n → Ztestbit x i = Ztestbit y i) :
    eqmod ((2 : Int) ^ n) x y := by
  induction n generalizing x y with
  | zero =>
    refine ⟨x - y, ?_⟩
    simp
  | succ n ih =>
    have hlow : Zodd x = Zodd y := by
      simpa using hbits 0 (by omega)
    have hhigh : eqmod ((2 : Int) ^ n) (Zdiv2 x) (Zdiv2 y) := by
      apply ih
      intro i hi
      rw [← Ztestbit_succ x i, ← Ztestbit_succ y i]
      exact hbits (i + 1) (by omega)
    obtain ⟨k, hk⟩ := hhigh
    refine ⟨k, ?_⟩
    rw [Zdecomp x, Zdecomp y]
    rw [hlow, hk, Int.pow_succ]
    simp [Zshiftin, Int.mul_add, Int.mul_comm, Int.mul_left_comm]
    omega

private theorem eqmod_succ_low {n : Nat} {x y : Int}
    (h : eqmod ((2 : Int) ^ (n + 1)) x y) : Zodd x = Zodd y := by
  have hdvd : (2 : Int) ∣ (2 : Int) ^ (n + 1) := by
    refine ⟨(2 : Int) ^ n, ?_⟩
    simp [Int.pow_succ, Int.mul_comm]
  have hmod := eqmod_mod_eq (eqmod_divides h hdvd)
  unfold Zodd
  rw [hmod]

private theorem eqmod_succ_high {n : Nat} {x y : Int}
    (h : eqmod ((2 : Int) ^ (n + 1)) x y) :
    eqmod ((2 : Int) ^ n) (Zdiv2 x) (Zdiv2 y) := by
  obtain ⟨k, hk⟩ := h
  have hlow : Zodd x = Zodd y := eqmod_succ_low ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [Zdecomp x, Zdecomp y, hlow, Int.pow_succ] at hk
  simp only [Zshiftin] at hk
  have hmul : k * ((2 : Int) ^ n * 2) = 2 * (k * (2 : Int) ^ n) := by
    calc
      k * ((2 : Int) ^ n * 2) = (k * (2 : Int) ^ n) * 2 :=
        (Int.mul_assoc _ _ _).symm
      _ = 2 * (k * (2 : Int) ^ n) := Int.mul_comm _ _
  rw [hmul] at hk
  omega

/-- `Zbits.same_bits_eqmod`: congruent integers have equal low bits. -/
theorem same_bits_eqmod (n : Nat) (x y : Int) (i : Nat)
    (h : eqmod ((2 : Int) ^ n) x y) (hi : i < n) :
    Ztestbit x i = Ztestbit y i := by
  induction n generalizing x y i with
  | zero => omega
  | succ n ih =>
    by_cases hz : i = 0
    · subst i
      simpa using eqmod_succ_low h
    · have hi' : i - 1 < n := by omega
      have hhigh := eqmod_succ_high h
      have hbit := ih (Zdiv2 x) (Zdiv2 y) (i - 1) hhigh hi'
      rw [← Ztestbit_succ x (i - 1), ← Ztestbit_succ y (i - 1)] at hbit
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hbit

/-! ## Size of nonnegative integers -/

/-- `Zbits.Zsize`: number of significant bits of a positive integer;
    nonpositive integers have size zero. -/
def Zsize : Int → Int
  | .ofNat 0 => 0
  | .ofNat (n + 1) => ((n + 1).log2 + 1 : Nat)
  | .negSucc _ => 0

/-- `Zbits.Zsize_pos`. -/
theorem Zsize_pos (x : Int) : 0 ≤ Zsize x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => simp [Zsize]
    | succ n =>
      simpa [Zsize] using Int.natCast_nonneg ((n + 1).log2 + 1)
  | negSucc n => simp [Zsize]

/-- `Zbits.Zsize_pos'`. -/
theorem Zsize_pos' (x : Int) (hx : 0 < x) : 0 < Zsize x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => simp at hx
    | succ n =>
      simp only [Zsize]
      exact Int.natCast_pos.2 (Nat.succ_pos (n + 1).log2)
  | negSucc n =>
    exact (Int.not_lt_of_ge (Int.le_of_lt (Int.negSucc_lt_zero n)) hx).elim

private theorem Nat.log2_two_mul_add_one {n : Nat} (hn : n ≠ 0) :
    (2 * n + 1).log2 = n.log2 + 1 := by
  apply (Nat.log2_eq_iff (by omega : 2 * n + 1 ≠ 0)).2
  have hlo := Nat.log2_self_le hn
  have hhi := Nat.lt_log2_self (n := n)
  simp only [Nat.pow_succ]
  omega

/-- `Zbits.Zsize_shiftin`. -/
theorem Zsize_shiftin (b : Bool) (x : Int) (hx : 0 < x) :
    Zsize (Zshiftin b x) = Zsize x + 1 := by
  cases x with
  | negSucc n =>
    exact (Int.not_lt_of_ge (Int.le_of_lt (Int.negSucc_lt_zero n)) hx).elim
  | ofNat n =>
    cases n with
    | zero => simp at hx
    | succ n =>
      have hn : n + 1 ≠ 0 := by omega
      cases b with
      | false =>
        change ((((2 * (n + 1)).log2 + 1 : Nat) : Int)) =
          (((((n + 1).log2 + 1 : Nat) : Int)) + 1)
        rw [Nat.log2_two_mul hn]
        omega
      | true =>
        change ((((2 * (n + 1) + 1).log2 + 1 : Nat) : Int)) =
          (((((n + 1).log2 + 1 : Nat) : Int)) + 1)
        rw [Nat.log2_two_mul_add_one hn]
        omega

/-- `Zbits.Zsize_interval_1`. -/
theorem Zsize_interval_1 (x : Int) (hx : 0 ≤ x) :
    0 ≤ x ∧ x < (2 : Int) ^ (Zsize x).toNat := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => simp [Zsize]
    | succ n =>
      constructor
      · omega
      · simp only [Zsize, Int.toNat_natCast]
        have hcast : (((2 : Nat) ^ ((n + 1).log2 + 1) : Nat) : Int) =
            (2 : Int) ^ ((n + 1).log2 + 1) := by
          rw [Int.natCast_pow]
          rfl
        rw [← hcast]
        exact Int.ofNat_lt.2 Nat.lt_log2_self
  | negSucc n =>
    exact (Int.not_le_of_gt (Int.negSucc_lt_zero n) hx).elim

/-- `Zbits.Zsize_interval_2`. -/
theorem Zsize_interval_2 (x : Int) (n : Nat) (hx : 0 ≤ x)
    (hbound : x < (2 : Int) ^ n) : Zsize x ≤ (n : Int) := by
  cases x with
  | ofNat m =>
    cases m with
    | zero => simp [Zsize]
    | succ m =>
      have hnat : m + 1 < 2 ^ n := by
        have hcast : (((2 : Nat) ^ n : Nat) : Int) = (2 : Int) ^ n := by
          rw [Int.natCast_pow]
          rfl
        rw [← hcast] at hbound
        exact Int.ofNat_lt.1 hbound
      have hlog : (m + 1).log2 < n :=
        (Nat.log2_lt (by omega : m + 1 ≠ 0)).2 hnat
      simp only [Zsize]
      exact Int.ofNat_le.2 (by omega)
  | negSucc m =>
    exact (Int.not_le_of_gt (Int.negSucc_lt_zero m) hx).elim

/-- `Zbits.Zsize_monotone`. -/
theorem Zsize_monotone {x y : Int} (hxy : 0 ≤ x ∧ x ≤ y) :
    Zsize x ≤ Zsize y := by
  cases x with
  | negSucc m =>
    exact (Int.not_le_of_gt (Int.negSucc_lt_zero m) hxy.1).elim
  | ofNat a =>
    cases y with
    | negSucc m =>
      have hlt : Int.negSucc m < Int.ofNat a :=
        Int.lt_of_lt_of_le (Int.negSucc_lt_zero m) (Int.natCast_nonneg a)
      exact (Int.not_le_of_gt hlt hxy.2).elim
    | ofNat b =>
      have hab : a ≤ b := Int.ofNat_le.1 hxy.2
      cases a with
      | zero => exact Zsize_pos (Int.ofNat b)
      | succ a =>
        have hb : b ≠ 0 := by omega
        have ha : a + 1 ≠ 0 := by omega
        have hlog : (a + 1).log2 ≤ b.log2 :=
          (Nat.le_log2 hb).2 (Nat.le_trans (Nat.log2_self_le ha) hab)
        cases b with
        | zero => omega
        | succ b =>
          simp only [Zsize]
          exact Int.ofNat_le.2 (by omega)

end Zbits
end LCC
