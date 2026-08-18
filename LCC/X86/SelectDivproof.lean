/-
  LCC — Lean C Compiler
  Port of CompCert `backend/SelectDivproof.v`.
-/
import LCC.X86.SelectDiv
import LCC.X86.SelectOpproof
import LCC.X86.SplitLongproof
import Std.Tactic.BVDecide

namespace LCC
namespace SelectDivproof

open CminorSel SelectDiv Flocq

/-! ## Main approximation theorems -/

/-- Coq's `two_p`, for the nonnegative exponents occurring below. -/
private def two_p (p : Int) : Int := (2 : Int) ^ p.toNat

private theorem two_p_pos (p : Int) : 0 < two_p p := by
  exact Int.pow_pos (by decide)

private theorem two_p_add (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    two_p (a + b) = two_p a * two_p b := by
  unfold two_p
  have hab : (a + b).toNat = a.toNat + b.toNat := by omega
  rw [hab, Int.pow_add]

private theorem ediv_eq_of_bounds {x y q : Int} (hy : 0 < y)
    (hlo : q * y ≤ x) (hhi : x < q * y + y) : x / y = q := by
  exact (Int.ediv_eq_iff_of_pos hy).2 ⟨hlo, hhi⟩

/-- `SelectDivproof.Zdiv_mul_pos`, theorem 4.2 of Granlund–Montgomery. -/
theorem Zdiv_mul_pos (N d m l n : Int)
    (hN : 0 ≤ N) (hd : 0 < d) (hl : 0 ≤ l)
    (hmlo : two_p (N + l) ≤ m * d)
    (hmhi : m * d ≤ two_p (N + l) + two_p l)
    (hnlo : 0 ≤ n) (hnhi : n < two_p N) :
    n / d = (m * n) / two_p (N + l) := by
  let D := two_p (N + l)
  let L := two_p l
  let P := two_p N
  let q := n / d
  let r := n % d
  let k := m * d - D
  have hD : 0 < D := two_p_pos _
  have hL : 0 < L := two_p_pos _
  have hpow : D = P * L := by
    dsimp [D, P, L]
    rw [Int.add_comm N l, two_p_add l N hl hN, Int.mul_comm]
  have hr0 : 0 ≤ r := by
    exact Int.emod_nonneg n (by omega)
  have hrd : r < d := Int.emod_lt_of_pos n hd
  have heucl : q * d + r = n := by
    simpa [q, r] using Int.ediv_mul_add_emod n d
  have hk0 : 0 ≤ k := by dsimp [k, D]; omega
  have hkL : k ≤ L := by dsimp [k, D, L]; omega
  have hkn0 : 0 ≤ k * n := Int.mul_nonneg hk0 hnlo
  have hDr0 : 0 ≤ D * r := Int.mul_nonneg (by omega) hr0
  have hkn : k * n ≤ D - L := by
    have h1 : k * n ≤ L * n :=
      Int.mul_le_mul_of_nonneg_right hkL hnlo
    have h2 : L * n ≤ L * (P - 1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    calc
      k * n ≤ L * (P - 1) := Int.le_trans h1 h2
      _ = D - L := by
        rw [hpow, Int.mul_sub, Int.mul_one, Int.mul_comm L P]
  have hDr : D * r ≤ D * (d - 1) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have heq : (m * n - D * q) * d = k * n + D * r := by
    rw [← heucl]
    dsimp [k]
    simp only [Int.mul_add, Int.add_mul, Int.sub_mul]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  have hdiff0 : 0 ≤ m * n - D * q := by
    apply (Int.mul_nonneg_iff_of_pos_right hd).mp
    rw [heq]
    omega
  have hdiffD : m * n - D * q < D := by
    apply (Int.mul_lt_mul_right hd).mp
    rw [heq]
    rw [Int.mul_sub, Int.mul_one] at hDr
    omega
  have hmagic : (m * n) / D = q := by
    apply ediv_eq_of_bounds hD
    · rw [Int.mul_comm q D]
      omega
    · rw [Int.mul_comm q D]
      omega
  simpa [q, D] using hmagic.symm

/-- `SelectDivproof.Zdiv_unique_2`. -/
theorem Zdiv_unique_2 (x y q : Int) (hy : 0 < y)
    (hlo : 0 < y * q - x) (hhi : y * q - x ≤ y) :
    x / y = q - 1 := by
  apply ediv_eq_of_bounds hy
  · rw [Int.sub_mul, Int.one_mul]
    rw [Int.mul_comm y q] at hlo hhi
    omega
  · rw [Int.sub_mul, Int.one_mul]
    rw [Int.mul_comm y q] at hlo hhi
    omega

/-- `SelectDivproof.Zdiv_mul_opp`. -/
theorem Zdiv_mul_opp (N d m l n : Int)
    (hN : 0 ≤ N) (hd : 0 < d) (hl : 0 ≤ l)
    (hmlo : two_p (N + l) < m * d)
    (hmhi : m * d ≤ two_p (N + l) + two_p l)
    (hnlo : 0 < n) (hnhi : n ≤ two_p N) :
    n / d = - ((m * (-n)) / two_p (N + l)) - 1 := by
  let D := two_p (N + l)
  let L := two_p l
  let P := two_p N
  let q := n / d
  let r := n % d
  let k := m * d - D
  have hD : 0 < D := two_p_pos _
  have hL : 0 < L := two_p_pos _
  have hpow : D = P * L := by
    dsimp [D, P, L]
    rw [Int.add_comm N l, two_p_add l N hl hN, Int.mul_comm]
  have hr0 : 0 ≤ r := Int.emod_nonneg n (by omega)
  have hrd : r < d := Int.emod_lt_of_pos n hd
  have heucl : q * d + r = n := by
    simpa [q, r] using Int.ediv_mul_add_emod n d
  have hk0 : 0 < k := by dsimp [k, D]; omega
  have hkL : k ≤ L := by dsimp [k, D, L]; omega
  have hkn0 : 0 < k * n := Int.mul_pos hk0 hnlo
  have hDr0 : 0 ≤ D * r := Int.mul_nonneg (by omega) hr0
  have hkn : k * n ≤ D := by
    have h1 : k * n ≤ L * n :=
      Int.mul_le_mul_of_nonneg_right hkL (by omega)
    have h2 : L * n ≤ L * P :=
      Int.mul_le_mul_of_nonneg_left hnhi (by omega)
    calc
      k * n ≤ L * P := Int.le_trans h1 h2
      _ = D := by rw [hpow, Int.mul_comm]
  have hDr : D * r ≤ D * (d - 1) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have heq : (m * n - D * q) * d = k * n + D * r := by
    rw [← heucl]
    dsimp [k]
    simp only [Int.mul_add, Int.add_mul, Int.sub_mul]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  have hdiff0 : 0 < m * n - D * q := by
    apply (Int.mul_lt_mul_right hd).mp
    rw [heq]
    omega
  have hdiffD : m * n - D * q ≤ D := by
    have hprod : (m * n - D * q) * d ≤ D * d := by
      rw [heq]
      rw [Int.mul_sub, Int.mul_one] at hDr
      omega
    exact (Int.mul_le_mul_right hd).mp hprod
  have hneg : (-(m * n)) / D = -q - 1 := by
    apply Zdiv_unique_2 (-(m * n)) D (-q) hD
    · simp only [Int.mul_neg, Int.sub_neg]
      omega
    · simp only [Int.mul_neg, Int.sub_neg]
      omega
  dsimp [D, q] at hneg ⊢
  rw [Int.mul_neg, hneg]
  omega

/-- `SelectDivproof.Zquot_mul`, theorem 5.1 of Granlund–Montgomery. -/
theorem Zquot_mul (N d m l n : Int)
    (hN : 0 ≤ N) (hd : 0 < d) (hl : 0 ≤ l)
    (hmlo : two_p (N + l) < m * d)
    (hmhi : m * d ≤ two_p (N + l) + two_p l)
    (hnlo : -two_p N ≤ n) (hnhi : n < two_p N) :
    n.tdiv d = (m * n) / two_p (N + l) + (if n < 0 then 1 else 0) := by
  by_cases hn : n < 0
  · have hopp := Zdiv_mul_opp N d m l (-n) hN hd hl hmlo hmhi
        (by omega) (by omega)
    have ht : n.tdiv d = -((-n).tdiv d) := by
      simpa only [Int.neg_neg] using (Int.neg_tdiv (-n) d)
    have hnonneg : (-n).tdiv d = (-n) / d :=
      Int.tdiv_eq_ediv_of_nonneg (by omega)
    rw [if_pos hn, ht, hnonneg, hopp]
    simp only [Int.neg_neg]
    omega
  · have hnonneg : 0 ≤ n := by omega
    have hpos := Zdiv_mul_pos N d m l n hN hd hl (Int.le_of_lt hmlo) hmhi
      hnonneg hnhi
    simpa only [if_neg hn, Int.tdiv_eq_ediv_of_nonneg hnonneg, Int.add_zero]
      using hpos

/-! ## Correctness of the division parameters -/

/-- `SelectDivproof.divs_mul_params_sound`. -/
theorem divs_mul_params_sound (d m p : Int)
    (hparams : SelectDiv.divs_mul_params d = some (p, m)) :
    (0 ≤ m ∧ m < I32.modulus) ∧ (0 ≤ p ∧ p < 32) ∧
      ∀ n, (I32.min_signed ≤ n ∧ n ≤ I32.max_signed) →
        n.tdiv d = (m * n) / two_p (32 + p) +
          (if n < 0 then 1 else 0) := by
  unfold SelectDiv.divs_mul_params at hparams
  cases hfind : SelectDiv.find_div_mul_params I32.wordsize
      (I32.half_modulus - I32.half_modulus % d - 1) d 32 with
  | none => simp [hfind] at hparams
  | some pm =>
      rcases pm with ⟨p₀, m₀⟩
      simp only [hfind] at hparams
      split at hparams
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hparams
        rcases hparams with ⟨hp, hm⟩
        subst p
        subst m
        rcases hc with ⟨hd, hlo, hhi, hm0, hmmax, hp0, hpmax⟩
        refine ⟨⟨hm0, hmmax⟩, ⟨hp0, hpmax⟩, ?_⟩
        intro n hn
        have hp31 : two_p 31 = I32.half_modulus := by decide
        have hrange : -two_p 31 ≤ n ∧ n < two_p 31 := by
          simp only [hp31, I32.min_signed, I32.max_signed,
            I32.half_modulus] at hn ⊢
          omega
        have hz := Zquot_mul 31 d m₀ (p₀ - 32 + 1) n
          (by omega) hd (by omega)
        have hexp : 31 + (p₀ - 32 + 1) = 32 + (p₀ - 32) := by omega
        rw [← hexp]
        apply hz
        · rw [hexp]
          change two_p (32 + (p₀ - 32)) < m₀ * d
          exact hlo
        · rw [hexp]
          change m₀ * d ≤
            two_p (32 + (p₀ - 32)) + two_p (p₀ - 32 + 1)
          exact hhi
        · exact hrange.1
        · exact hrange.2
      · simp at hparams

/-- `SelectDivproof.divu_mul_params_sound`. -/
theorem divu_mul_params_sound (d m p : Int)
    (hparams : SelectDiv.divu_mul_params d = some (p, m)) :
    (0 ≤ m ∧ m < I32.modulus) ∧ (0 ≤ p ∧ p < 32) ∧
      ∀ n, (0 ≤ n ∧ n < I32.modulus) →
        n / d = (m * n) / two_p (32 + p) := by
  unfold SelectDiv.divu_mul_params at hparams
  cases hfind : SelectDiv.find_div_mul_params I32.wordsize
      (I32.modulus - I32.modulus % d - 1) d 32 with
  | none => simp [hfind] at hparams
  | some pm =>
      rcases pm with ⟨p₀, m₀⟩
      simp only [hfind] at hparams
      split at hparams
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hparams
        rcases hparams with ⟨hp, hm⟩
        subst p
        subst m
        rcases hc with ⟨hd, hlo, hhi, hm0, hmmax, hp0, hpmax⟩
        refine ⟨⟨hm0, hmmax⟩, ⟨hp0, hpmax⟩, ?_⟩
        intro n hn
        have hp32 : two_p 32 = I32.modulus := by decide
        apply Zdiv_mul_pos 32 d m₀ (p₀ - 32) n (by omega) hd hp0
        · change two_p (32 + (p₀ - 32)) ≤ m₀ * d
          exact hlo
        · change m₀ * d ≤
            two_p (32 + (p₀ - 32)) + two_p (p₀ - 32)
          exact hhi
        · exact hn.1
        · simpa only [hp32] using hn.2
      · simp at hparams

private theorem i32_repr_add (a b : Int) :
    I32.add (I32.repr a) (I32.repr b) = I32.repr (a + b) := by
  unfold I32.add I32.repr
  rw [BitVec.ofInt_add]

private theorem i32_shru_sign (x : Int32) :
    I32.shru x (I32.repr 31) =
      I32.repr (if I32.signed x < 0 then 1 else 0) := by
  have h31 : (31 : Int) = I32.wordsize - 1 := by decide
  rw [h31, I32.shru_lt_zero]
  unfold I32.lt I32.zero I32.one I32.signed
  simp only [I32.repr, BitVec.slt, BitVec.toInt_ofInt,
    show Int.bmod 0 (2 ^ 32) = 0 by decide]
  by_cases hn : x.toInt < 0 <;> simp [hn]

/-- `SelectDivproof.divs_mul_shift_gen`. -/
theorem divs_mul_shift_gen (x y : Int32) (m p : Int)
    (hparams : SelectDiv.divs_mul_params (I32.signed y) = some (p, m)) :
    (0 ≤ m ∧ m < I32.modulus) ∧ (0 ≤ p ∧ p < 32) ∧
      I32.divs x y =
        I32.add
          (I32.shr
            (I32.repr ((I32.signed x * m) / I32.modulus))
            (I32.repr p))
          (I32.shru x (I32.repr 31)) := by
  obtain ⟨hm, hp, hquot⟩ :=
    divs_mul_params_sound (I32.signed y) m p hparams
  refine ⟨hm, hp, ?_⟩
  let n := I32.signed x
  let q := (n * m) / I32.modulus
  have hnrange : I32.min_signed ≤ n ∧ n ≤ I32.max_signed := by
    exact I32.signed_range x
  have hmod : 0 < I32.modulus := I32.modulus_pos
  have hmle : m ≤ I32.modulus - 1 := by omega
  have hqlo : I32.min_signed ≤ q := by
    apply (Int.le_ediv_iff_mul_le hmod).2
    have h1 : I32.min_signed * I32.modulus ≤ I32.min_signed * m :=
      Int.mul_le_mul_of_nonpos_left (by exact Int.le_of_lt I32.min_signed_neg)
        (by omega)
    have h2 : I32.min_signed * m ≤ n * m :=
      Int.mul_le_mul_of_nonneg_right hnrange.1 hm.1
    exact Int.le_trans h1 h2
  have hqhalf : q < I32.half_modulus := by
    apply (Int.ediv_lt_iff_lt_mul hmod).2
    have h1 : n * m ≤ I32.max_signed * m :=
      Int.mul_le_mul_of_nonneg_right hnrange.2 hm.1
    have h2 : I32.max_signed * m ≤
        I32.max_signed * (I32.modulus - 1) :=
      Int.mul_le_mul_of_nonneg_left hmle (by
        exact I32.max_signed_pos)
    have h3 : I32.max_signed * (I32.modulus - 1) <
        I32.half_modulus * I32.modulus := by
      simp only [I32.max_signed, I32.modulus, I32.half_modulus]
      omega
    exact Int.lt_of_le_of_lt (Int.le_trans h1 h2) h3
  have hqhi : q ≤ I32.max_signed := by
    simp only [I32.max_signed, I32.half_modulus] at hqhalf ⊢
    omega
  have hsignedq : I32.signed (I32.repr q) = q :=
    I32.signed_repr q hqlo hqhi
  have hpU : I32.unsigned (I32.repr p) = p :=
    I32.unsigned_repr p hp.1 (by
      simp only [I32.max_unsigned]
      omega)
  have hpNat : (I32.repr p).toNat = p.toNat := by
    change ((I32.repr p).toNat : Int) = p at hpU
    have hcast : (p.toNat : Int) = p := Int.toNat_of_nonneg hp.1
    omega
  have hshift : I32.shr (I32.repr q) (I32.repr p) =
      I32.repr (q / two_p p) := by
    rw [I32.shr_div_two_p, hsignedq]
    congr 1
    unfold two_p
    rw [hpNat, Int.natCast_pow]
    rfl
  have hp32 : two_p 32 = I32.modulus := by decide
  have hsplit : (m * n) / two_p (32 + p) = q / two_p p := by
    rw [two_p_add 32 p (by omega) hp.1, hp32]
    dsimp [q]
    rw [Int.mul_comm m n]
    exact (Int.ediv_ediv_of_nonneg (x := n * m)
      (y := I32.modulus) (z := two_p p) (by omega)).symm
  have hmain := hquot n hnrange
  dsimp [n] at hmain ⊢
  rw [I32.divs_signed, hshift, i32_shru_sign, i32_repr_add]
  congr 1
  dsimp [q] at hsplit ⊢
  rw [← hsplit]
  exact hmain

/-- `SelectDivproof.divs_mul_shift_1`. -/
theorem divs_mul_shift_1 (x y : Int32) (m p : Int)
    (hparams : SelectDiv.divs_mul_params (I32.signed y) = some (p, m))
    (hmlt : m < I32.half_modulus) :
    (0 ≤ p ∧ p < 32) ∧
      I32.divs x y =
        I32.add
          (I32.shr (I32.mulhs x (I32.repr m)) (I32.repr p))
          (I32.shru x (I32.repr 31)) := by
  obtain ⟨hm, hp, hgen⟩ := divs_mul_shift_gen x y m p hparams
  refine ⟨hp, ?_⟩
  have hmhi : m ≤ I32.max_signed := by
    simp only [I32.half_modulus, I32.max_signed] at hmlt ⊢
    omega
  have hsigned : I32.signed (I32.repr m) = m :=
    I32.signed_repr m (by
      exact Int.le_trans (Int.le_of_lt I32.min_signed_neg) hm.1) hmhi
  have hmulhs : I32.mulhs x (I32.repr m) =
      I32.repr ((I32.signed x * m) / I32.modulus) := by
    unfold I32.mulhs
    rw [hsigned, Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt I32.modulus_pos)]
  rw [hmulhs]
  exact hgen

/-- `SelectDivproof.divs_mul_shift_2`. -/
theorem divs_mul_shift_2 (x y : Int32) (m p : Int)
    (hparams : SelectDiv.divs_mul_params (I32.signed y) = some (p, m))
    (hmge : I32.half_modulus ≤ m) :
    (0 ≤ p ∧ p < 32) ∧
      I32.divs x y =
        I32.add
          (I32.shr
            (I32.add (I32.mulhs x (I32.repr m)) x)
            (I32.repr p))
          (I32.shru x (I32.repr 31)) := by
  obtain ⟨hm, hp, hgen⟩ := divs_mul_shift_gen x y m p hparams
  refine ⟨hp, ?_⟩
  have hrepr : I32.repr m = I32.repr (m - I32.modulus) := by
    unfold I32.repr
    have he : m = (m - I32.modulus) + I32.modulus := by omega
    have hz : BitVec.ofInt 32 I32.modulus = 0#32 := by decide
    calc
      BitVec.ofInt 32 m =
          BitVec.ofInt 32 ((m - I32.modulus) + I32.modulus) :=
        congrArg (BitVec.ofInt 32) he
      _ = BitVec.ofInt 32 (m - I32.modulus) +
          BitVec.ofInt 32 I32.modulus := BitVec.ofInt_add _ _
      _ = BitVec.ofInt 32 (m - I32.modulus) := by
        rw [hz, BitVec.add_zero]
  have hsigned : I32.signed (I32.repr m) = m - I32.modulus := by
    rw [hrepr]
    apply I32.signed_repr
    · simp only [I32.min_signed, I32.modulus, I32.half_modulus] at hmge ⊢
      omega
    · have hmmax := hm.2
      simp only [I32.modulus] at hmmax
      simp only [I32.max_signed, I32.modulus]
      omega
  have hmulhs : I32.mulhs x (I32.repr m) =
      I32.repr ((I32.signed x * (m - I32.modulus)) / I32.modulus) := by
    unfold I32.mulhs
    rw [hsigned, Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt I32.modulus_pos)]
  have hdiv :
      (I32.signed x * (m - I32.modulus)) / I32.modulus + I32.signed x =
        (I32.signed x * m) / I32.modulus := by
    have he : I32.signed x * (m - I32.modulus) =
        I32.signed x * m + (-I32.signed x) * I32.modulus := by
      simp only [Int.mul_sub, Int.neg_mul]
      omega
    rw [he, Int.add_mul_ediv_right _ _ (Int.ne_of_gt I32.modulus_pos)]
    omega
  have hadd : I32.add (I32.mulhs x (I32.repr m)) x =
      I32.repr ((I32.signed x * m) / I32.modulus) := by
    calc
      I32.add (I32.mulhs x (I32.repr m)) x =
          I32.add
            (I32.repr
              ((I32.signed x * (m - I32.modulus)) / I32.modulus))
            (I32.repr (I32.signed x)) :=
        Eq.trans
          (congrArg (fun z => I32.add z x) hmulhs)
          (congrArg
            (fun z => I32.add
              (I32.repr
                ((I32.signed x * (m - I32.modulus)) / I32.modulus)) z)
            (I32.repr_signed x).symm)
      _ = I32.repr
          ((I32.signed x * (m - I32.modulus)) / I32.modulus +
            I32.signed x) := i32_repr_add _ _
      _ = I32.repr ((I32.signed x * m) / I32.modulus) :=
        congrArg I32.repr hdiv
  rw [hadd]
  exact hgen

private theorem i32_divu_repr (x y : Int32) :
    I32.divu x y = I32.repr (I32.unsigned x / I32.unsigned y) := by
  unfold I32.divu I32.repr I32.unsigned
  rw [show (x.toNat : Int) / (y.toNat : Int) =
      ((x.toNat / y.toNat : Nat) : Int) from rfl,
    BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)).symm

/-- `SelectDivproof.divu_mul_shift`. -/
theorem divu_mul_shift (x y : Int32) (m p : Int)
    (hparams : SelectDiv.divu_mul_params (I32.unsigned y) = some (p, m)) :
    (0 ≤ p ∧ p < 32) ∧
      I32.divu x y = I32.shru (I32.mulhu x (I32.repr m)) (I32.repr p) := by
  obtain ⟨hm, hp, hquot⟩ :=
    divu_mul_params_sound (I32.unsigned y) m p hparams
  refine ⟨hp, ?_⟩
  let u := I32.unsigned x
  let q := (u * m) / I32.modulus
  have hurange : 0 ≤ u ∧ u < I32.modulus := I32.unsigned_range x
  have hmod : 0 < I32.modulus := I32.modulus_pos
  have hmle : m ≤ I32.modulus - 1 := by omega
  have hule : u ≤ I32.modulus - 1 := by omega
  have hq0 : 0 ≤ q := by
    apply Int.ediv_nonneg (Int.mul_nonneg hurange.1 hm.1)
    exact Int.le_of_lt hmod
  have hqmod : q < I32.modulus := by
    apply (Int.ediv_lt_iff_lt_mul hmod).2
    have h1 : u * m ≤ (I32.modulus - 1) * m :=
      Int.mul_le_mul_of_nonneg_right hule hm.1
    have h2 : (I32.modulus - 1) * m ≤
        (I32.modulus - 1) * (I32.modulus - 1) :=
      Int.mul_le_mul_of_nonneg_left hmle (by omega)
    have h3 : (I32.modulus - 1) * (I32.modulus - 1) <
        I32.modulus * I32.modulus := by decide
    exact Int.lt_of_le_of_lt (Int.le_trans h1 h2) h3
  have hqU : I32.unsigned (I32.repr q) = q :=
    I32.unsigned_repr q hq0 (by
      simp only [I32.max_unsigned, I32.modulus] at hqmod ⊢
      omega)
  have hmU : I32.unsigned (I32.repr m) = m :=
    I32.unsigned_repr m hm.1 (by
      simp only [I32.max_unsigned, I32.modulus] at hm ⊢
      omega)
  have hpU : I32.unsigned (I32.repr p) = p :=
    I32.unsigned_repr p hp.1 (by
      simp only [I32.max_unsigned]
      omega)
  have hpNat : (I32.repr p).toNat = p.toNat := by
    change ((I32.repr p).toNat : Int) = p at hpU
    have hcast : (p.toNat : Int) = p := Int.toNat_of_nonneg hp.1
    omega
  have hmulhu : I32.mulhu x (I32.repr m) = I32.repr q := by
    unfold I32.mulhu
    rw [hmU, Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt hmod)]
  have hshift : I32.shru (I32.repr q) (I32.repr p) =
      I32.repr (q / two_p p) := by
    rw [I32.shru_div_two_p, hqU]
    congr 1
    unfold two_p
    rw [hpNat, Int.natCast_pow]
    rfl
  have hp32 : two_p 32 = I32.modulus := by decide
  have hsplit : (m * u) / two_p (32 + p) = q / two_p p := by
    rw [two_p_add 32 p (by omega) hp.1, hp32]
    dsimp [q]
    rw [Int.mul_comm m u]
    exact (Int.ediv_ediv_of_nonneg (x := u * m)
      (y := I32.modulus) (z := two_p p) (by omega)).symm
  have hmain := hquot u hurange
  rw [i32_divu_repr]
  dsimp [u] at hmain ⊢
  rw [hmulhu, hshift]
  congr 1
  dsimp [q] at hsplit ⊢
  rw [← hsplit]
  exact hmain

/-! ## The same arithmetic facts for 64-bit integers -/

/-- `SelectDivproof.divls_mul_params_sound`. -/
theorem divls_mul_params_sound (d m p : Int)
    (hparams : SelectDiv.divls_mul_params d = some (p, m)) :
    (0 ≤ m ∧ m < I64.modulus) ∧ (0 ≤ p ∧ p < 64) ∧
      ∀ n, (I64.min_signed ≤ n ∧ n ≤ I64.max_signed) →
        n.tdiv d = (m * n) / two_p (64 + p) +
          (if n < 0 then 1 else 0) := by
  unfold SelectDiv.divls_mul_params at hparams
  cases hfind : SelectDiv.find_div_mul_params I64.wordsize
      (I64.half_modulus - I64.half_modulus % d - 1) d 64 with
  | none => simp [hfind] at hparams
  | some pm =>
      rcases pm with ⟨p₀, m₀⟩
      simp only [hfind] at hparams
      split at hparams
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hparams
        rcases hparams with ⟨hp, hm⟩
        subst p
        subst m
        rcases hc with ⟨hd, hlo, hhi, hm0, hmmax, hp0, hpmax⟩
        refine ⟨⟨hm0, hmmax⟩, ⟨hp0, hpmax⟩, ?_⟩
        intro n hn
        have hp63 : two_p 63 = I64.half_modulus := by decide
        have hrange : -two_p 63 ≤ n ∧ n < two_p 63 := by
          simp only [hp63, I64.min_signed, I64.max_signed,
            I64.half_modulus] at hn ⊢
          omega
        have hz := Zquot_mul 63 d m₀ (p₀ - 64 + 1) n
          (by omega) hd (by omega)
        have hexp : 63 + (p₀ - 64 + 1) = 64 + (p₀ - 64) := by omega
        rw [← hexp]
        apply hz
        · rw [hexp]
          change two_p (64 + (p₀ - 64)) < m₀ * d
          exact hlo
        · rw [hexp]
          change m₀ * d ≤
            two_p (64 + (p₀ - 64)) + two_p (p₀ - 64 + 1)
          exact hhi
        · exact hrange.1
        · exact hrange.2
      · simp at hparams

/-- `SelectDivproof.divlu_mul_params_sound`. -/
theorem divlu_mul_params_sound (d m p : Int)
    (hparams : SelectDiv.divlu_mul_params d = some (p, m)) :
    (0 ≤ m ∧ m < I64.modulus) ∧ (0 ≤ p ∧ p < 64) ∧
      ∀ n, (0 ≤ n ∧ n < I64.modulus) →
        n / d = (m * n) / two_p (64 + p) := by
  unfold SelectDiv.divlu_mul_params at hparams
  cases hfind : SelectDiv.find_div_mul_params I64.wordsize
      (I64.modulus - I64.modulus % d - 1) d 64 with
  | none => simp [hfind] at hparams
  | some pm =>
      rcases pm with ⟨p₀, m₀⟩
      simp only [hfind] at hparams
      split at hparams
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hparams
        rcases hparams with ⟨hp, hm⟩
        subst p
        subst m
        rcases hc with ⟨hd, hlo, hhi, hm0, hmmax, hp0, hpmax⟩
        refine ⟨⟨hm0, hmmax⟩, ⟨hp0, hpmax⟩, ?_⟩
        intro n hn
        have hp64 : two_p 64 = I64.modulus := by decide
        apply Zdiv_mul_pos 64 d m₀ (p₀ - 64) n (by omega) hd hp0
        · change two_p (64 + (p₀ - 64)) ≤ m₀ * d
          exact hlo
        · change m₀ * d ≤
            two_p (64 + (p₀ - 64)) + two_p (p₀ - 64)
          exact hhi
        · exact hn.1
        · simpa only [hp64] using hn.2
      · simp at hparams

/-- `SelectDivproof.int64_shr'_div_two_p`. -/
theorem int64_shr'_div_two_p (x : Int64) (y : Int32) :
    I64.shr' x y = I64.repr (I64.signed x / two_p (I32.unsigned y)) := by
  unfold I64.shr'
  rw [I64.shr_div_two_p]
  have hy64 : I64.unsigned (I64.repr (I32.unsigned y)) = I32.unsigned y :=
    I64.unsigned_repr (I32.unsigned y) (I32.unsigned_range y).1 (by
      have hy := (I32.unsigned_range y).2
      simp only [I32.modulus, I64.max_unsigned] at hy ⊢
      omega)
  have hNat : (I64.repr (I32.unsigned y)).toNat = y.toNat := by
    change ((I64.repr (I32.unsigned y)).toNat : Int) =
      (y.toNat : Int) at hy64
    omega
  congr 1
  unfold two_p
  rw [hNat, Int.natCast_pow]
  rfl

private theorem i64_shru_div_two_p (x y : Int64) :
    I64.shru x y = I64.repr (I64.unsigned x / two_p (I64.unsigned y)) := by
  unfold I64.shru I64.repr I64.unsigned two_p
  simp only [Int.toNat_natCast]
  rw [show (x.toNat : Int) / (2 : Int) ^ y.toNat =
      ((x.toNat / 2 ^ y.toNat : Nat) : Int) from rfl,
    BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)).symm

/-- `SelectDivproof.int64_shru'_div_two_p`. -/
theorem int64_shru'_div_two_p (x : Int64) (y : Int32) :
    I64.shru' x y = I64.repr (I64.unsigned x / two_p (I32.unsigned y)) := by
  unfold I64.shru'
  rw [i64_shru_div_two_p]
  have hy64 : I64.unsigned (I64.repr (I32.unsigned y)) = I32.unsigned y :=
    I64.unsigned_repr (I32.unsigned y) (I32.unsigned_range y).1 (by
      have hy := (I32.unsigned_range y).2
      simp only [I32.modulus, I64.max_unsigned] at hy ⊢
      omega)
  rw [hy64]

private theorem i64_signed_neg_iff (x : Int64) :
    I64.signed x < 0 ↔ I64.half_modulus ≤ I64.unsigned x := by
  have hx := x.isLt
  unfold I64.signed I64.unsigned
  rw [BitVec.toInt_eq_toNat_cond]
  split <;>
    simp only [I64.half_modulus, show (2 : Nat) ^ 64 = 18446744073709551616 by decide] at * <;>
    omega

private theorem i64_shru'_sign (x : Int64) :
    I64.shru' x (I32.repr 63) =
      I64.repr (if I64.signed x < 0 then 1 else 0) := by
  rw [int64_shru'_div_two_p]
  have hu63 : I32.unsigned (I32.repr 63) = 63 :=
    I32.unsigned_repr 63 (by omega) (by
      simp only [I32.max_unsigned]
      omega)
  rw [hu63]
  have hp63 : two_p 63 = I64.half_modulus := by decide
  rw [hp63]
  by_cases hn : I64.signed x < 0
  · rw [if_pos hn]
    congr 1
    apply ediv_eq_of_bounds (by decide : 0 < I64.half_modulus)
    · simp only [Int.one_mul]
      exact (i64_signed_neg_iff x).mp hn
    · have hu := (I64.unsigned_range x).2
      have htwice : I64.modulus = I64.half_modulus + I64.half_modulus := by
        decide
      rw [htwice] at hu
      omega
  · rw [if_neg hn]
    congr 1
    apply Int.ediv_eq_zero_of_lt (I64.unsigned_range x).1
    have := (i64_signed_neg_iff x)
    omega

private theorem i64_repr_add (a b : Int) :
    I64.add (I64.repr a) (I64.repr b) = I64.repr (a + b) := by
  unfold I64.add I64.repr
  rw [BitVec.ofInt_add]

/-- `SelectDivproof.divls_mul_shift_gen`. -/
theorem divls_mul_shift_gen (x y : Int64) (m p : Int)
    (hparams : SelectDiv.divls_mul_params (I64.signed y) = some (p, m)) :
    (0 ≤ m ∧ m < I64.modulus) ∧ (0 ≤ p ∧ p < 64) ∧
      I64.divs x y =
        I64.add
          (I64.shr'
            (I64.repr ((I64.signed x * m) / I64.modulus))
            (I32.repr p))
          (I64.shru' x (I32.repr 63)) := by
  obtain ⟨hm, hp, hquot⟩ :=
    divls_mul_params_sound (I64.signed y) m p hparams
  refine ⟨hm, hp, ?_⟩
  let n := I64.signed x
  let q := (n * m) / I64.modulus
  have hnrange : I64.min_signed ≤ n ∧ n ≤ I64.max_signed :=
    I64.signed_range x
  have hmod : 0 < I64.modulus := by decide
  have hmle : m ≤ I64.modulus - 1 := by omega
  have hqlo : I64.min_signed ≤ q := by
    apply (Int.le_ediv_iff_mul_le hmod).2
    have h1 : I64.min_signed * I64.modulus ≤ I64.min_signed * m :=
      Int.mul_le_mul_of_nonpos_left (by decide)
        (by omega)
    have h2 : I64.min_signed * m ≤ n * m :=
      Int.mul_le_mul_of_nonneg_right hnrange.1 hm.1
    exact Int.le_trans h1 h2
  have hqhalf : q < I64.half_modulus := by
    apply (Int.ediv_lt_iff_lt_mul hmod).2
    have h1 : n * m ≤ I64.max_signed * m :=
      Int.mul_le_mul_of_nonneg_right hnrange.2 hm.1
    have h2 : I64.max_signed * m ≤
        I64.max_signed * (I64.modulus - 1) :=
      Int.mul_le_mul_of_nonneg_left hmle (by
        simp only [I64.max_signed]
        omega)
    have h3 : I64.max_signed * (I64.modulus - 1) <
        I64.half_modulus * I64.modulus := by decide
    exact Int.lt_of_le_of_lt (Int.le_trans h1 h2) h3
  have hqhi : q ≤ I64.max_signed := by
    simp only [I64.max_signed, I64.half_modulus] at hqhalf ⊢
    omega
  have hsignedq : I64.signed (I64.repr q) = q :=
    I64.signed_repr q hqlo hqhi
  have hpU : I32.unsigned (I32.repr p) = p :=
    I32.unsigned_repr p hp.1 (by
      simp only [I32.max_unsigned]
      omega)
  have hshift : I64.shr' (I64.repr q) (I32.repr p) =
      I64.repr (q / two_p p) := by
    rw [int64_shr'_div_two_p, hpU, hsignedq]
  have hp64 : two_p 64 = I64.modulus := by decide
  have hsplit : (m * n) / two_p (64 + p) = q / two_p p := by
    rw [two_p_add 64 p (by omega) hp.1, hp64]
    dsimp [q]
    rw [Int.mul_comm m n]
    exact (Int.ediv_ediv_of_nonneg (x := n * m)
      (y := I64.modulus) (z := two_p p) (by omega)).symm
  have hmain := hquot n hnrange
  dsimp [n] at hmain ⊢
  rw [I64.divs_signed, hshift, i64_shru'_sign, i64_repr_add]
  congr 1
  dsimp [q] at hsplit ⊢
  rw [← hsplit]
  exact hmain

/-- `SelectDivproof.divls_mul_shift_1`. -/
theorem divls_mul_shift_1 (x y : Int64) (m p : Int)
    (hparams : SelectDiv.divls_mul_params (I64.signed y) = some (p, m))
    (hmlt : m < I64.half_modulus) :
    (0 ≤ p ∧ p < 64) ∧
      I64.divs x y =
        I64.add
          (I64.shr' (I64.mulhs x (I64.repr m)) (I32.repr p))
          (I64.shru' x (I32.repr 63)) := by
  obtain ⟨hm, hp, hgen⟩ := divls_mul_shift_gen x y m p hparams
  refine ⟨hp, ?_⟩
  have hmhi : m ≤ I64.max_signed := by
    simp only [I64.half_modulus, I64.max_signed] at hmlt ⊢
    omega
  have hsigned : I64.signed (I64.repr m) = m :=
    I64.signed_repr m (by
      have hmin : I64.min_signed < 0 := by decide
      exact Int.le_trans (Int.le_of_lt hmin) hm.1) hmhi
  have hmulhs : I64.mulhs x (I64.repr m) =
      I64.repr ((I64.signed x * m) / I64.modulus) := by
    unfold I64.mulhs
    rw [hsigned, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  rw [hmulhs]
  exact hgen

/-- `SelectDivproof.divls_mul_shift_2`. -/
theorem divls_mul_shift_2 (x y : Int64) (m p : Int)
    (hparams : SelectDiv.divls_mul_params (I64.signed y) = some (p, m))
    (hmge : I64.half_modulus ≤ m) :
    (0 ≤ p ∧ p < 64) ∧
      I64.divs x y =
        I64.add
          (I64.shr'
            (I64.add (I64.mulhs x (I64.repr m)) x)
            (I32.repr p))
          (I64.shru' x (I32.repr 63)) := by
  obtain ⟨hm, hp, hgen⟩ := divls_mul_shift_gen x y m p hparams
  refine ⟨hp, ?_⟩
  have hrepr : I64.repr m = I64.repr (m - I64.modulus) := by
    unfold I64.repr
    have he : m = (m - I64.modulus) + I64.modulus := by omega
    have hz : BitVec.ofInt 64 I64.modulus = 0#64 := by decide
    calc
      BitVec.ofInt 64 m =
          BitVec.ofInt 64 ((m - I64.modulus) + I64.modulus) :=
        congrArg (BitVec.ofInt 64) he
      _ = BitVec.ofInt 64 (m - I64.modulus) +
          BitVec.ofInt 64 I64.modulus := BitVec.ofInt_add _ _
      _ = BitVec.ofInt 64 (m - I64.modulus) := by
        rw [hz, BitVec.add_zero]
  have hsigned : I64.signed (I64.repr m) = m - I64.modulus := by
    rw [hrepr]
    apply I64.signed_repr
    · simp only [I64.min_signed, I64.modulus, I64.half_modulus] at hmge ⊢
      omega
    · have hmmax := hm.2
      simp only [I64.modulus] at hmmax
      simp only [I64.max_signed, I64.modulus]
      omega
  have hmulhs : I64.mulhs x (I64.repr m) =
      I64.repr ((I64.signed x * (m - I64.modulus)) / I64.modulus) := by
    unfold I64.mulhs
    rw [hsigned, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  have hdiv :
      (I64.signed x * (m - I64.modulus)) / I64.modulus + I64.signed x =
        (I64.signed x * m) / I64.modulus := by
    have he : I64.signed x * (m - I64.modulus) =
        I64.signed x * m + (-I64.signed x) * I64.modulus := by
      simp only [Int.mul_sub, Int.neg_mul]
      omega
    rw [he, Int.add_mul_ediv_right _ _ (by decide : I64.modulus ≠ 0)]
    omega
  have hadd : I64.add (I64.mulhs x (I64.repr m)) x =
      I64.repr ((I64.signed x * m) / I64.modulus) := by
    calc
      I64.add (I64.mulhs x (I64.repr m)) x =
          I64.add
            (I64.repr
              ((I64.signed x * (m - I64.modulus)) / I64.modulus))
            (I64.repr (I64.signed x)) :=
        Eq.trans
          (congrArg (fun z => I64.add z x) hmulhs)
          (congrArg
            (fun z => I64.add
              (I64.repr
                ((I64.signed x * (m - I64.modulus)) / I64.modulus)) z)
            (I64.repr_signed x).symm)
      _ = I64.repr
          ((I64.signed x * (m - I64.modulus)) / I64.modulus +
            I64.signed x) := i64_repr_add _ _
      _ = I64.repr ((I64.signed x * m) / I64.modulus) :=
        congrArg I64.repr hdiv
  rw [hadd]
  exact hgen

private theorem i64_divu_repr (x y : Int64) :
    I64.divu x y = I64.repr (I64.unsigned x / I64.unsigned y) := by
  unfold I64.divu I64.repr I64.unsigned
  rw [show (x.toNat : Int) / (y.toNat : Int) =
      ((x.toNat / y.toNat : Nat) : Int) from rfl,
    BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)).symm

/-- `SelectDivproof.divlu_mul_shift`. -/
theorem divlu_mul_shift (x y : Int64) (m p : Int)
    (hparams : SelectDiv.divlu_mul_params (I64.unsigned y) = some (p, m)) :
    (0 ≤ p ∧ p < 64) ∧
      I64.divu x y = I64.shru' (I64.mulhu x (I64.repr m)) (I32.repr p) := by
  obtain ⟨hm, hp, hquot⟩ :=
    divlu_mul_params_sound (I64.unsigned y) m p hparams
  refine ⟨hp, ?_⟩
  let u := I64.unsigned x
  let q := (u * m) / I64.modulus
  have hurange : 0 ≤ u ∧ u < I64.modulus := I64.unsigned_range x
  have hmod : 0 < I64.modulus := by decide
  have hmle : m ≤ I64.modulus - 1 := by omega
  have hule : u ≤ I64.modulus - 1 := by omega
  have hq0 : 0 ≤ q := by
    apply Int.ediv_nonneg (Int.mul_nonneg hurange.1 hm.1)
    exact Int.le_of_lt hmod
  have hqmod : q < I64.modulus := by
    apply (Int.ediv_lt_iff_lt_mul hmod).2
    have h1 : u * m ≤ (I64.modulus - 1) * m :=
      Int.mul_le_mul_of_nonneg_right hule hm.1
    have h2 : (I64.modulus - 1) * m ≤
        (I64.modulus - 1) * (I64.modulus - 1) :=
      Int.mul_le_mul_of_nonneg_left hmle (by omega)
    have h3 : (I64.modulus - 1) * (I64.modulus - 1) <
        I64.modulus * I64.modulus := by decide
    exact Int.lt_of_le_of_lt (Int.le_trans h1 h2) h3
  have hqU : I64.unsigned (I64.repr q) = q :=
    I64.unsigned_repr q hq0 (by
      simp only [I64.max_unsigned, I64.modulus] at hqmod ⊢
      omega)
  have hmU : I64.unsigned (I64.repr m) = m :=
    I64.unsigned_repr m hm.1 (by
      simp only [I64.max_unsigned, I64.modulus] at hm ⊢
      omega)
  have hpU : I32.unsigned (I32.repr p) = p :=
    I32.unsigned_repr p hp.1 (by
      simp only [I32.max_unsigned]
      omega)
  have hmulhu : I64.mulhu x (I64.repr m) = I64.repr q := by
    unfold I64.mulhu
    rw [hmU, Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt hmod)]
  have hshift : I64.shru' (I64.repr q) (I32.repr p) =
      I64.repr (q / two_p p) := by
    rw [int64_shru'_div_two_p, hpU, hqU]
  have hp64 : two_p 64 = I64.modulus := by decide
  have hsplit : (m * u) / two_p (64 + p) = q / two_p p := by
    rw [two_p_add 64 p (by omega) hp.1, hp64]
    dsimp [q]
    rw [Int.mul_comm m u]
    exact (Int.ediv_ediv_of_nonneg (x := u * m)
      (y := I64.modulus) (z := two_p p) (by omega)).symm
  have hmain := hquot u hurange
  rw [i64_divu_repr]
  dsimp [u] at hmain ⊢
  rw [hmulhu, hshift]
  congr 1
  dsimp [q] at hsplit ⊢
  rw [← hsplit]
  exact hmain

/-! ## Correctness of the smart constructors for division and modulus -/


private theorem pos_shift_toNat (m : Pos) (n : Nat) :
    (m.shiftl_nat n).toNat = m.toNat * 2 ^ n := by
  induction n with
  | zero => simp [Pos.shiftl_nat]
  | succ n ih =>
      simp only [Pos.shiftl_nat, Pos.toNat, ih, Nat.pow_succ]
      simp only [Nat.mul_assoc, Nat.mul_comm]

private theorem pos_shift_digits (m : Pos) (n : Nat) :
    (m.shiftl_nat n).digits2.toNat = m.digits2.toNat + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Pos.shiftl_nat, Pos.digits2, Pos.toNat_succ, ih]
      omega

private theorem zdigits_pos (m : Pos) :
    Zdigits2 (m.toNat : Int) = (m.digits2.toNat : Int) := by
  have hm : (m.toNat : Int) ≠ 0 := by
    have := Pos.toNat_pos m
    omega
  unfold Zdigits2
  rw [if_neg hm]
  change ((Pos.ofNat2 m.toNat).digits2.toNat : Int) = _
  rw [Pos.ofNat2_toNat]

private theorem zdigits_nat_le (n k : Nat) (h : n < 2 ^ k) :
    Zdigits2 (n : Int) ≤ k := by
  by_cases hn : n = 0
  · subst n
    simp [Zdigits2]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    unfold Zdigits2
    rw [if_neg (by omega : (n : Int) ≠ 0)]
    apply Int.ofNat_le.mpr
    apply Pos.digits2_le_iff.mpr
    simp only [Int.natAbs_natCast]
    rw [Pos.toNat_ofNat2 n hnpos]
    exact h

private theorem iter_eq_shift (n : Nat) (m : Pos) :
    Pos.iterXO n m = m.shiftl_nat n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Pos.iterXO, Pos.shiftl_nat, ih]

private theorem zdigits_mul_pow (m : Pos) (n : Nat) :
    Zdigits2 ((m.toNat : Int) * (2 : Int) ^ n) =
      (m.digits2.toNat : Int) + n := by
  have he : (m.toNat : Int) * (2 : Int) ^ n =
      ((m.shiftl_nat n).toNat : Int) := by
    rw [pos_shift_toNat]
    simp only [Int.natCast_mul, Int.natCast_pow]
    rfl
  rw [he, zdigits_pos, pos_shift_digits]
  omega

private theorem zdigits_mul_pow52 (m : Pos) :
    Zdigits2 ((m.toNat : Int) * 4503599627370496) =
      (m.digits2.toNat : Int) + 52 := by
  rw [show (4503599627370496 : Int) = (2 : Int) ^ 52 by decide]
  exact zdigits_mul_pow m 52


private theorem repeat_shr_formula (m n : Nat) :
    Nat.repeat shr_1 (n + 1) ⟨(m : Int), false, false⟩ =
      ⟨((m / 2 ^ (n + 1) : Nat) : Int),
        ((m / 2 ^ n % 2 : Nat) : Int) != 0,
        ((m % 2 ^ n : Nat) : Int) != 0⟩ := by
  induction n with
  | zero =>
      simp [Nat.repeat, shr_1, Int.tdiv_eq_ediv_of_nonneg,
        Int.tmod_eq_emod_of_nonneg]
  | succ n ih =>
      rw [Nat.repeat, ih]
      simp only [shr_1]
      congr 1
      · rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
        change (((m / 2 ^ (n + 1)) / 2 : Nat) : Int) =
          ((m / 2 ^ (n + 1 + 1) : Nat) : Int)
        congr 1
        rw [Nat.div_div_eq_div_mul]
        simp only [Nat.pow_succ, Nat.mul_assoc]
      · apply Bool.eq_iff_iff.mpr
        rw [Bool.or_eq_true]
        simp only [bne_iff_ne]
        simp only [Int.natCast_ne_zero]
        have hmod := Nat.mod_pow_succ (x := m) (b := 2) (k := n)
        have hpow : 0 < 2 ^ n := Nat.pow_pos (by decide)
        have hzero : m % 2 ^ (n + 1) = 0 ↔
            m % 2 ^ n = 0 ∧ m / 2 ^ n % 2 = 0 := by
          rw [hmod]
          constructor
          · intro hz
            have hlo : m % 2 ^ n = 0 := by omega
            have hmul : 2 ^ n * (m / 2 ^ n % 2) = 0 := by omega
            exact ⟨hlo,
              (Nat.mul_eq_zero.mp hmul).resolve_left (Nat.ne_of_gt hpow)⟩
          · rintro ⟨hlo, hbit⟩
            simp [hlo, hbit]
        omega



private theorem shr_record_of_loc_m (m : Int) (l : Location) :
    (shr_record_of_loc m l).shr_m = m := by
  cases l with
  | loc_Exact => rfl
  | loc_Inexact o => cases o <;> rfl

private theorem shr_record_loc_roundtrip (m : Int) (r s : Bool) :
    shr_record_of_loc m (loc_of_shr_record ⟨m, r, s⟩) = ⟨m, r, s⟩ := by
  cases r <;> cases s <;> rfl

private theorem div_pow_record (m k : Nat) :
    shr_record_of_loc ((m / 2 ^ (k + 1) : Nat) : Int)
        (new_location ((2 ^ (k + 1) : Nat) : Int)
          ((m % 2 ^ (k + 1) : Nat) : Int)) =
      Nat.repeat shr_1 (k + 1) ⟨(m : Int), false, false⟩ := by
  rw [repeat_shr_formula]
  let q : Int := ((m / 2 ^ (k + 1) : Nat) : Int)
  let r : Bool := ((m / 2 ^ k % 2 : Nat) : Int) != 0
  let s : Bool := ((m % 2 ^ k : Nat) : Int) != 0
  have hpow : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hmod := Nat.mod_pow_succ (x := m) (b := 2) (k := k)
  have hlow := Nat.mod_lt m hpow
  have hdivmodCast : (m : Int) / (2 ^ k : Nat) % 2 =
      ((m / 2 ^ k % 2 : Nat) : Int) := by
    rw [← Int.natCast_ediv]
    rw [show (2 : Int) = ((2 : Nat) : Int) by rfl,
      ← Int.natCast_emod]
  have hremCast : (m : Int) % (2 ^ k : Nat) =
      ((m % 2 ^ k : Nat) : Int) := by
    rw [← Int.natCast_emod]
  have hremSuccCast : (m : Int) % (2 ^ (k + 1) : Nat) =
      ((m % 2 ^ (k + 1) : Nat) : Int) := by
    rw [← Int.natCast_emod]
  have heven : ((2 ^ (k + 1) : Nat) : Int) % 2 = 0 := by
    rw [show (2 : Int) = ((2 : Nat) : Int) by rfl,
      ← Int.natCast_emod]
    simp [Nat.pow_succ]
  have hloc : new_location ((2 ^ (k + 1) : Nat) : Int)
      ((m % 2 ^ (k + 1) : Nat) : Int) =
      loc_of_shr_record ⟨q, r, s⟩ := by
    unfold new_location
    simp only [heven, beq_self_eq_true, if_true]
    unfold new_location_even q r s
    by_cases hb : m / 2 ^ k % 2 = 0
    · have hr : m % 2 ^ (k + 1) = m % 2 ^ k := by
        rw [hmod, hb]
        omega
      by_cases hl : m % 2 ^ k = 0
      · rw [hr, hl, hb]
        simp [loc_of_shr_record]
      · have hltNat : 2 * (m % 2 ^ (k + 1)) < 2 ^ (k + 1) := by
          rw [hr, Nat.pow_succ]
          omega
        have hlt : (2 : Int) * (m % 2 ^ (k + 1) : Nat) <
            (2 ^ (k + 1) : Nat) := by
          calc
            (2 : Int) * (m % 2 ^ (k + 1) : Nat) =
                ((2 * (m % 2 ^ (k + 1)) : Nat) : Int) := by
              simpa only [show ((2 : Nat) : Int) = 2 by rfl] using
                (Int.natCast_mul 2 (m % 2 ^ (k + 1))).symm
            _ < ((2 ^ (k + 1) : Nat) : Int) := Int.ofNat_lt.mpr hltNat
        have hrneNat : m % 2 ^ (k + 1) ≠ 0 := by
          rw [hr]
          exact hl
        have hrne : ((m % 2 ^ (k + 1) : Nat) : Int) ≠ 0 :=
          Int.natCast_ne_zero.mpr hrneNat
        rw [if_neg (by
          rw [Bool.not_eq_true]
          exact beq_eq_false_iff_ne.mpr hrne)]
        unfold Zcompare
        rw [if_pos hlt]
        have hbr : (((m / 2 ^ k % 2 : Nat) : Int) != 0) = false := by
          rw [hb]
          decide
        have hbs : (((m % 2 ^ k : Nat) : Int) != 0) = true :=
          bne_iff_ne.mpr (Int.natCast_ne_zero.mpr hl)
        rw [hbr, hbs]
        rfl
    · have hb1 : m / 2 ^ k % 2 = 1 :=
        Nat.mod_two_not_eq_zero.mp hb
      have hr : m % 2 ^ (k + 1) = m % 2 ^ k + 2 ^ k := by
        rw [hmod, hb1]
        omega
      by_cases hl : m % 2 ^ k = 0
      · have heqNat : 2 * (m % 2 ^ (k + 1)) = 2 ^ (k + 1) := by
          rw [hr, hl, Nat.pow_succ]
          omega
        have heq : (2 : Int) * (m % 2 ^ (k + 1) : Nat) =
            (2 ^ (k + 1) : Nat) := by
          calc
            (2 : Int) * (m % 2 ^ (k + 1) : Nat) =
                ((2 * (m % 2 ^ (k + 1)) : Nat) : Int) := by
              simpa only [show ((2 : Nat) : Int) = 2 by rfl] using
                (Int.natCast_mul 2 (m % 2 ^ (k + 1))).symm
            _ = ((2 ^ (k + 1) : Nat) : Int) :=
              Int.natCast_inj.mpr heqNat
        have hrneNat : m % 2 ^ (k + 1) ≠ 0 := by
          rw [hr, hl]
          omega
        have hrne : ((m % 2 ^ (k + 1) : Nat) : Int) ≠ 0 :=
          Int.natCast_ne_zero.mpr hrneNat
        rw [if_neg (by
          rw [Bool.not_eq_true]
          exact beq_eq_false_iff_ne.mpr hrne)]
        unfold Zcompare
        rw [if_neg (by omega), if_pos heq]
        have hbr : (((m / 2 ^ k % 2 : Nat) : Int) != 0) = true := by
          rw [hb1]
          decide
        have hbs : (((m % 2 ^ k : Nat) : Int) != 0) = false := by
          rw [hl]
          decide
        rw [hbr, hbs]
        rfl
      · have hgtNat : 2 ^ (k + 1) < 2 * (m % 2 ^ (k + 1)) := by
          rw [hr, Nat.pow_succ]
          omega
        have hgt : (2 ^ (k + 1) : Nat) <
            (2 : Int) * (m % 2 ^ (k + 1) : Nat) := by
          calc
            ((2 ^ (k + 1) : Nat) : Int) <
                ((2 * (m % 2 ^ (k + 1)) : Nat) : Int) :=
              Int.ofNat_lt.mpr hgtNat
            _ = (2 : Int) * (m % 2 ^ (k + 1) : Nat) := by
              simpa only [show ((2 : Nat) : Int) = 2 by rfl] using
                (Int.natCast_mul 2 (m % 2 ^ (k + 1)))
        have hrneNat : m % 2 ^ (k + 1) ≠ 0 := by
          rw [hr]
          omega
        have hrne : ((m % 2 ^ (k + 1) : Nat) : Int) ≠ 0 :=
          Int.natCast_ne_zero.mpr hrneNat
        rw [if_neg (by
          rw [Bool.not_eq_true]
          exact beq_eq_false_iff_ne.mpr hrne)]
        unfold Zcompare
        rw [if_neg (by omega), if_neg (by omega)]
        have hbr : (((m / 2 ^ k % 2 : Nat) : Int) != 0) = true := by
          rw [hb1]
          decide
        have hbs : (((m % 2 ^ k : Nat) : Int) != 0) = true :=
          bne_iff_ne.mpr (Int.natCast_ne_zero.mpr hl)
        rw [hbr, hbs]
        rfl
  rw [hloc]
  exact shr_record_loc_roundtrip q r s


private theorem repeat_apply {A : Type} (f : A → A) (n : Nat) (x : A) :
    Nat.repeat f n (f x) = f (Nat.repeat f n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Nat.repeat]
      rw [ih]

private theorem repeat_add {A : Type} (f : A → A) (a b : Nat) (x : A) :
    Nat.repeat f (a + b) x = Nat.repeat f a (Nat.repeat f b x) := by
  induction a with
  | zero => simp [Nat.repeat]
  | succ a ih =>
      simp only [Nat.succ_add, Nat.repeat]
      rw [ih]

private theorem shr_1_double (m : Nat) :
    shr_1 ⟨((m * 2 : Nat) : Int), false, false⟩ =
      ⟨(m : Int), false, false⟩ := by
  unfold shr_1
  congr 1
  · rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
    change ((m * 2 : Nat) : Int) / ((2 : Nat) : Int) = (m : Int)
    rw [← Int.natCast_ediv]
    simp
  · rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
    rw [show (2 : Int) = ((2 : Nat) : Int) by rfl,
      ← Int.natCast_emod]
    simp

private theorem repeat_shift_cancel (m n : Nat) :
    Nat.repeat shr_1 n ⟨((m * 2 ^ n : Nat) : Int), false, false⟩ =
      ⟨(m : Int), false, false⟩ := by
  induction n with
  | zero => simp [Nat.repeat]
  | succ n ih =>
      rw [Nat.repeat]
      have harg : m * 2 ^ (n + 1) = (m * 2 ^ n) * 2 := by
        simp only [Nat.pow_succ, Nat.mul_assoc]
      rw [harg, ← repeat_apply shr_1 n
        ⟨(((m * 2 ^ n) * 2 : Nat) : Int), false, false⟩,
        shr_1_double]
      exact ih

private theorem repeat_shift_prefix (m k n : Nat) :
    Nat.repeat shr_1 (k + n)
        ⟨((m * 2 ^ n : Nat) : Int), false, false⟩ =
      Nat.repeat shr_1 k ⟨(m : Int), false, false⟩ := by
  rw [repeat_add, repeat_shift_cancel]

private theorem repeat_shift_suffix (m k n : Nat) :
    Nat.repeat shr_1 k
        ⟨((m * 2 ^ (k + n) : Nat) : Int), false, false⟩ =
      ⟨((m * 2 ^ n : Nat) : Int), false, false⟩ := by
  have hmul : m * 2 ^ (k + n) = (m * 2 ^ n) * 2 ^ k := by
    rw [Nat.pow_add]
    ac_rfl
  rw [hmul, repeat_shift_cancel]

private theorem shr_of_nonneg (mrs : ShrRecord) (e n : Int) (hn : 0 ≤ n) :
    shr mrs e n = (Nat.repeat shr_1 n.toNat mrs, e + n) := by
  unfold shr
  by_cases hp : 0 < n
  · rw [if_pos hp]
  · have hz : n = 0 := by omega
    subst n
    simp [Nat.repeat]

private theorem coretest (mx : Pos) (ex ey : Int)
    (hbx : bounded 53 1024 mx ex = true)
    (hby : bounded 53 1024 (Pos.iterXO 52 .xH) ey = true)
    (hbz : bounded 53 1024 (Pos.iterXO 52 .xH) (-ey - 104) = true) :
    let core := SFdiv_core_binary 53 1024 (mx.toNat : Int) ex
      ((Pos.iterXO 52 .xH).toNat : Int) ey
    shr_fexp 53 1024 core.1 core.2.1 core.2.2 =
      shr_fexp 53 1024 ((mx.toNat : Int) * 4503599627370496)
        (ex - ey - 104) .loc_Exact := by
  simp only [bounded, Bool.and_eq_true, decide_eq_true_eq,
    canonical_mantissa, fexp, emin] at hbx hby hbz
  have hiNat : ((Pos.iterXO 52 .xH).toNat : Int) = 4503599627370496 := by
    decide
  have hiDigits : (Pos.iterXO 52 .xH).digits2.toNat = 53 := by
    decide
  have hdxpos : 0 < mx.digits2.toNat := Pos.toNat_pos _
  have hdx : mx.digits2.toNat ≤ 53 := by
    rcases hbx with ⟨hcan, _⟩
    have hcan' : max ((mx.digits2.toNat : Int) + ex - 53)
        (-1074 : Int) = ex := by simpa using hcan
    have hle := Int.le_max_left
      ((mx.digits2.toNat : Int) + ex - 53) (-1074 : Int)
    rw [hcan'] at hle
    omega
  have hey : -1074 ≤ ey ∧ ey ≤ 970 := by
    rw [hiDigits] at hby hbz
    rcases hby with ⟨h1, h2⟩
    rcases hbz with ⟨h3, h4⟩
    have ha1 : (53 : Int) + ey - 53 = ey := by omega
    have ha3 : (53 : Int) + (-ey - 104) - 53 = -ey - 104 := by omega
    have hemin : (3 : Int) - 1024 - 53 = -1074 := by decide
    simp only [show ((53 : Nat) : Int) = 53 by rfl,
      show ((1024 : Nat) : Int) = 1024 by rfl] at h1 h2 h3 h4
    rw [ha1, hemin] at h1
    rw [ha3, hemin] at h3
    have h1' : max ey (-1074 : Int) = ey := h1
    have h3' : max (-ey - 104) (-1074 : Int) = -ey - 104 := h3
    have hlo := Int.le_max_right (ey : Int) (-1074 : Int)
    rw [h1'] at hlo
    have hhi := Int.le_max_right (-ey - 104 : Int) (-1074 : Int)
    rw [h3'] at hhi
    omega
  dsimp only
  unfold SFdiv_core_binary
  rw [zdigits_pos]
  rw [hiNat]
  have hzi : Zdigits2 4503599627370496 = 53 := by
    rw [← hiNat, zdigits_pos, hiDigits]
    rfl
  rw [hzi]
  dsimp only
  -- expose the core and both alignments
  unfold shr_fexp
  rw [zdigits_mul_pow52]
  simp only [fexp, emin]
  let M := mx.toNat
  let d : Int := mx.digits2.toNat
  let t : Int := ex - ey
  have hE : (3 : Int) - 1024 - 53 = -1074 := by decide
  simp only [show ((53 : Nat) : Int) = 53 by rfl,
    show ((1024 : Nat) : Int) = 1024 by rfl, hE]
  rw [show d + ex - (53 + ey) - 53 = d + t - 106 by
    dsimp only [d, t]; omega]
  rw [show (mx.digits2.toNat : Int) + 52 + (ex - ey - 104) - 53 =
      d + t - 105 by dsimp only [d, t]; omega]
  rw [show ex - ey = t by rfl, show ex - ey - 104 = t - 104 by rfl]
  let fd := max (d + t - 106) (-1074)
  let qe := min fd t
  let sh := t - qe
  change shr
      (shr_record_of_loc
        ((if 0 < sh then (M : Int) * 2 ^ sh.toNat
          else if sh == 0 then (M : Int) else 0) / 4503599627370496)
        (new_location 4503599627370496
          ((if 0 < sh then (M : Int) * 2 ^ sh.toNat
            else if sh == 0 then (M : Int) else 0) % 4503599627370496)))
      qe
      (max
        (Zdigits2
          ((if 0 < sh then (M : Int) * 2 ^ sh.toNat
            else if sh == 0 then (M : Int) else 0) / 4503599627370496) +
          qe - 53) (-1074) - qe) =
    shr (shr_record_of_loc ((M : Int) * 4503599627370496) .loc_Exact)
      (t - 104) (max (d + t - 105) (-1074) - (t - 104))
  have hMpos : 0 < M := by
    dsimp only [M]
    exact Pos.toNat_pos mx
  have hdI : 0 < d ∧ d ≤ 53 := by
    dsimp only [d]
    omega
  have hDnat : (2 : Nat) ^ 52 = 4503599627370496 := by decide
  have hDint : (4503599627370496 : Int) = ((2 ^ 52 : Nat) : Int) := by
    rw [hDnat]
    rfl
  have hrec52 :
      shr_record_of_loc ((M : Int) / 4503599627370496)
          (new_location 4503599627370496
            ((M : Int) % 4503599627370496)) =
        Nat.repeat shr_1 52 ⟨(M : Int), false, false⟩ := by
    rw [hDint, ← Int.natCast_ediv, ← Int.natCast_emod]
    simpa using div_pow_record M 51
  have hprod52 : (M : Int) * 4503599627370496 =
      ((M * 2 ^ 52 : Nat) : Int) := by
    rw [hDint, Int.natCast_mul]
  by_cases htlow : t < -1074
  · have hfd : fd = -1074 := by
      unfold fd
      rw [Int.max_def, if_pos (by omega)]
    have hqe : qe = t := by
      unfold qe
      rw [hfd, Int.min_def, if_neg (by omega)]
    have hsh : sh = 0 := by unfold sh; omega
    rw [hqe, hsh]
    simp only [Int.lt_irrefl, ↓reduceIte, beq_self_eq_true]
    have hMlt : M < 2 ^ 53 := by
      dsimp only [M]
      exact Pos.digits2_le_iff.mp hdx
    have hqLt : M / 2 ^ 52 < 2 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 52)).2
      rw [show 2 * 2 ^ 52 = 2 ^ 53 by decide]
      exact hMlt
    have hzq : Zdigits2 ((M / 2 ^ 52 : Nat) : Int) ≤ 1 :=
      zdigits_nat_le (M / 2 ^ 52) 1 hqLt
    have hqcast : (M : Int) / 4503599627370496 =
        ((M / 2 ^ 52 : Nat) : Int) := by
      rw [hDint, ← Int.natCast_ediv]
    have hfq : max
        (Zdigits2 ((M : Int) / 4503599627370496) + t - 53) (-1074) =
        -1074 := by
      rw [hqcast, Int.max_def, if_pos (by omega)]
    rw [hfq]
    have hfm : max (d + t - 105) (-1074) = -1074 := by
      rw [Int.max_def, if_pos (by omega)]
    rw [hfm]
    unfold shr
    rw [if_pos (by omega), if_pos (by omega)]
    apply Prod.ext
    ·
      rw [hrec52, hprod52]
      simp only [shr_record_of_loc]
      let k := (-1074 - t).toNat
      have hk : (k : Int) = -1074 - t := by
        dsimp only [k]
        rw [Int.toNat_of_nonneg (by omega)]
      have hcountL : (-1074 - t).toNat = k := rfl
      have hcountR : (-1074 - (t - 104)).toNat = k + 104 := by
        omega
      rw [hcountL, hcountR]
      rw [← repeat_add shr_1 k 52]
      have hc : k + 104 = (k + 52) + 52 := by omega
      rw [hc, repeat_shift_prefix]
    ·
      omega
  · have htge : -1074 ≤ t := by omega
    by_cases halow : d + t - 106 < -1074
    · have hfd : fd = -1074 := by
        unfold fd
        rw [Int.max_def, if_pos (by omega)]
      have hqe : qe = -1074 := by
        unfold qe
        rw [hfd, Int.min_def, if_pos htge]
      have hsh : sh = t + 1074 := by unfold sh; omega
      rw [hqe, hsh]
      have hshnonneg : 0 ≤ t + 1074 := by omega
      let sn := (t + 1074).toNat
      let N := M * 2 ^ sn
      let dn := mx.digits2.toNat
      have hdn : (dn : Int) = d := by rfl
      have hsnCast : (sn : Int) = t + 1074 := by
        dsimp only [sn]
        rw [Int.toNat_of_nonneg hshnonneg]
      have hsumbound : dn + sn ≤ 105 := by omega
      have hsn104 : sn ≤ 104 := by omega
      have hmprime :
          (if 0 < t + 1074 then (M : Int) * 2 ^ (t + 1074).toNat
            else if t + 1074 == 0 then (M : Int) else 0) =
          (N : Int) := by
        have hmcast : (M : Int) * (2 : Int) ^ sn = (N : Int) := by
          dsimp only [N]
          rw [Int.natCast_mul, Int.natCast_pow]
          rfl
        by_cases hp : 0 < t + 1074
        · simp only [if_pos hp]
          rw [show (t + 1074).toNat = sn by rfl, hmcast]
        · have hz : t + 1074 = 0 := by omega
          simp only [if_neg hp]
          rw [← hmcast]
          simp [sn, hz]
      rw [hmprime]
      have hrecN :
          shr_record_of_loc ((N : Int) / 4503599627370496)
              (new_location 4503599627370496
                ((N : Int) % 4503599627370496)) =
            Nat.repeat shr_1 52 ⟨(N : Int), false, false⟩ := by
        rw [hDint, ← Int.natCast_ediv, ← Int.natCast_emod]
        simpa using div_pow_record N 51
      have hqNatCast : (N : Int) / 4503599627370496 =
          ((N / 2 ^ 52 : Nat) : Int) := by
        rw [hDint, ← Int.natCast_ediv]
      have hfm : max (d + t - 105) (-1074) = -1074 := by
        rw [Int.max_def, if_pos (by omega)]
      by_cases hsle : sn ≤ 52
      · have hsplit : 52 = (52 - sn) + sn := by omega
        have hinit :
            shr_record_of_loc ((N : Int) / 4503599627370496)
                (new_location 4503599627370496
                  ((N : Int) % 4503599627370496)) =
              Nat.repeat shr_1 (52 - sn) ⟨(M : Int), false, false⟩ := by
          rw [hrecN]
          dsimp only [N]
          rw [hsplit]
          simpa only [show 52 - sn + sn - sn = 52 - sn by omega] using
            repeat_shift_prefix M (52 - sn) sn
        have hMlt : M < 2 ^ 53 := by
          dsimp only [M]
          exact Pos.digits2_le_iff.mp hdx
        have hpowle : 2 ^ sn ≤ 2 ^ 52 :=
          Nat.pow_le_pow_right (by decide) hsle
        have hNlt : N < 2 ^ 53 * 2 ^ 52 := by
          dsimp only [N]
          exact Nat.lt_of_lt_of_le
            (Nat.mul_lt_mul_of_pos_right hMlt (Nat.pow_pos (by decide)))
            (Nat.mul_le_mul_left (2 ^ 53) hpowle)
        have hqLt : N / 2 ^ 52 < 2 ^ 53 :=
          (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2 (by
            simpa only [Nat.mul_comm] using hNlt)
        have hzq : Zdigits2 ((N : Int) / 4503599627370496) ≤ 53 := by
          rw [hqNatCast]
          exact zdigits_nat_le (N / 2 ^ 52) 53 hqLt
        have hfq : max
            (Zdigits2 ((N : Int) / 4503599627370496) + (-1074) - 53)
              (-1074) = -1074 := by
          rw [Int.max_def, if_pos (by omega)]
        rw [hfq, hfm]
        rw [shr_of_nonneg _ _ _ (by omega), shr_of_nonneg _ _ _ (by omega)]
        apply Prod.ext
        ·
          rw [hinit, hprod52]
          simp only [shr_record_of_loc]
          simp only [Int.sub_self, Int.toNat_zero, Nat.repeat]
          have hcountR : (-1074 - (t - 104)).toNat = 104 - sn := by
            omega
          rw [hcountR]
          have hc : 104 - sn = (52 - sn) + 52 := by omega
          simpa only [hc] using
            (repeat_shift_prefix M (52 - sn) 52).symm
        ·
          omega
      · have hs53 : 53 ≤ sn := by omega
        have hsplit : sn = 52 + (sn - 52) := by omega
        have hinit :
            shr_record_of_loc ((N : Int) / 4503599627370496)
                (new_location 4503599627370496
                  ((N : Int) % 4503599627370496)) =
              ⟨((M * 2 ^ (sn - 52) : Nat) : Int), false, false⟩ := by
          rw [hrecN]
          dsimp only [N]
          rw [hsplit]
          simpa only [show 52 + (sn - 52) - 52 = sn - 52 by omega] using
            repeat_shift_suffix M 52 (sn - 52)
        have hqcast : (N : Int) / 4503599627370496 =
            ((M * 2 ^ (sn - 52) : Nat) : Int) := by
          calc
            (N : Int) / 4503599627370496 =
                (shr_record_of_loc ((N : Int) / 4503599627370496)
                  (new_location 4503599627370496
                    ((N : Int) % 4503599627370496))).shr_m :=
              (shr_record_of_loc_m _ _).symm
            _ = ((M * 2 ^ (sn - 52) : Nat) : Int) :=
              congrArg ShrRecord.shr_m hinit
        have hzq : Zdigits2 ((N : Int) / 4503599627370496) ≤ 53 := by
          rw [hqcast]
          have hcast : ((M * 2 ^ (sn - 52) : Nat) : Int) =
              (mx.toNat : Int) * (2 : Int) ^ (sn - 52) := by
            dsimp only [M]
            rw [Int.natCast_mul, Int.natCast_pow]
            rfl
          rw [hcast, zdigits_mul_pow]
          omega
        have hfq : max
            (Zdigits2 ((N : Int) / 4503599627370496) + (-1074) - 53)
              (-1074) = -1074 := by
          rw [Int.max_def, if_pos (by omega)]
        rw [hfq, hfm]
        rw [shr_of_nonneg _ _ _ (by omega), shr_of_nonneg _ _ _ (by omega)]
        apply Prod.ext
        ·
          rw [hinit, hprod52]
          simp only [shr_record_of_loc]
          simp only [Int.sub_self, Int.toNat_zero, Nat.repeat]
          have hcountR : (-1074 - (t - 104)).toNat = 104 - sn := by
            omega
          rw [hcountR]
          have hc : (104 - sn) + (sn - 52) = 52 := by omega
          simpa only [hc] using
            (repeat_shift_suffix M (104 - sn) (sn - 52)).symm
        ·
          omega
    · have hfd : fd = d + t - 106 := by
        unfold fd
        rw [Int.max_def]
        split <;> omega
      have hqe : qe = d + t - 106 := by
        unfold qe
        rw [hfd, Int.min_def, if_pos (by omega)]
      have hsh : sh = 106 - d := by unfold sh; omega
      rw [hqe, hsh]
      have hshpos : 0 < 106 - d := by omega
      simp only [if_pos hshpos]
      let sn := (106 - d).toNat
      let N := M * 2 ^ sn
      have hsnCast : (sn : Int) = 106 - d := by
        dsimp only [sn]
        rw [Int.toNat_of_nonneg (by omega)]
      have hsn53 : 53 ≤ sn := by omega
      have hmcast : (M : Int) * (2 : Int) ^ sn = (N : Int) := by
        dsimp only [N]
        rw [Int.natCast_mul, Int.natCast_pow]
        rfl
      rw [show (106 - d).toNat = sn by rfl, hmcast]
      have hrecN :
          shr_record_of_loc ((N : Int) / 4503599627370496)
              (new_location 4503599627370496
                ((N : Int) % 4503599627370496)) =
            Nat.repeat shr_1 52 ⟨(N : Int), false, false⟩ := by
        rw [hDint, ← Int.natCast_ediv, ← Int.natCast_emod]
        simpa using div_pow_record N 51
      have hsplit : sn = 52 + (sn - 52) := by omega
      have hinit :
          shr_record_of_loc ((N : Int) / 4503599627370496)
              (new_location 4503599627370496
                ((N : Int) % 4503599627370496)) =
            ⟨((M * 2 ^ (sn - 52) : Nat) : Int), false, false⟩ := by
        rw [hrecN]
        dsimp only [N]
        rw [hsplit]
        simpa only [show 52 + (sn - 52) - 52 = sn - 52 by omega] using
          repeat_shift_suffix M 52 (sn - 52)
      have hqcast : (N : Int) / 4503599627370496 =
          ((M * 2 ^ (sn - 52) : Nat) : Int) := by
        calc
          (N : Int) / 4503599627370496 =
              (shr_record_of_loc ((N : Int) / 4503599627370496)
                (new_location 4503599627370496
                  ((N : Int) % 4503599627370496))).shr_m :=
            (shr_record_of_loc_m _ _).symm
          _ = ((M * 2 ^ (sn - 52) : Nat) : Int) :=
            congrArg ShrRecord.shr_m hinit
      have hzq : Zdigits2 ((N : Int) / 4503599627370496) = 54 := by
        rw [hqcast]
        have hcast : ((M * 2 ^ (sn - 52) : Nat) : Int) =
            (mx.toNat : Int) * (2 : Int) ^ (sn - 52) := by
          dsimp only [M]
          rw [Int.natCast_mul, Int.natCast_pow]
          rfl
        rw [hcast, zdigits_mul_pow]
        dsimp only [d] at hsnCast
        omega
      have hfq : max
          (Zdigits2 ((N : Int) / 4503599627370496) +
            (d + t - 106) - 53) (-1074) = d + t - 105 := by
        rw [hzq, Int.max_def]
        split <;> omega
      rw [hfq]
      have hfm : max (d + t - 105) (-1074) = d + t - 105 := by
        rw [Int.max_def]
        split <;> omega
      rw [hfm]
      rw [shr_of_nonneg _ _ _ (by omega), shr_of_nonneg _ _ _ (by omega)]
      apply Prod.ext
      ·
        rw [hinit, hprod52]
        simp only [shr_record_of_loc]
        let dn := mx.digits2.toNat
        have hdn : (dn : Int) = d := by rfl
        have hsnNat : sn = 106 - dn := by omega
        have hcountR : (d + t - 105 - (t - 104)).toNat = dn - 1 := by
          omega
        rw [show (d + t - 105 - (d + t - 106)).toNat = 1 by
          congr 1 <;> omega, hcountR]
        have hleft : sn - 52 = 1 + (sn - 53) := by omega
        rw [hleft, repeat_shift_suffix]
        have hright : 52 = (dn - 1) + (53 - dn) := by omega
        rw [hright, repeat_shift_suffix]
        rw [show sn - 53 = 53 - dn by omega]
      ·
        omega

private theorem zdigits_mul_pow23 (m : Pos) :
    Zdigits2 ((m.toNat : Int) * 8388608) =
      (m.digits2.toNat : Int) + 23 := by
  rw [show (8388608 : Int) = (2 : Int) ^ 23 by decide]
  exact zdigits_mul_pow m 23

private theorem coretest32 (mx : Pos) (ex ey : Int)
    (hbx : bounded 24 128 mx ex = true)
    (hby : bounded 24 128 (Pos.iterXO 23 .xH) ey = true)
    (hbz : bounded 24 128 (Pos.iterXO 23 .xH) (-ey - 46) = true) :
    let core := SFdiv_core_binary 24 128 (mx.toNat : Int) ex
      ((Pos.iterXO 23 .xH).toNat : Int) ey
    shr_fexp 24 128 core.1 core.2.1 core.2.2 =
      shr_fexp 24 128 ((mx.toNat : Int) * 8388608)
        (ex - ey - 46) .loc_Exact := by
  simp only [bounded, Bool.and_eq_true, decide_eq_true_eq,
    canonical_mantissa, fexp, emin] at hbx hby hbz
  have hiNat : ((Pos.iterXO 23 .xH).toNat : Int) = 8388608 := by
    decide
  have hiDigits : (Pos.iterXO 23 .xH).digits2.toNat = 24 := by
    decide
  have hdxpos : 0 < mx.digits2.toNat := Pos.toNat_pos _
  have hdx : mx.digits2.toNat ≤ 24 := by
    rcases hbx with ⟨hcan, _⟩
    have hcan' : max ((mx.digits2.toNat : Int) + ex - 24)
        (-149 : Int) = ex := by simpa using hcan
    have hle := Int.le_max_left
      ((mx.digits2.toNat : Int) + ex - 24) (-149 : Int)
    rw [hcan'] at hle
    omega
  have hey : -149 ≤ ey ∧ ey ≤ 103 := by
    rw [hiDigits] at hby hbz
    rcases hby with ⟨h1, h2⟩
    rcases hbz with ⟨h3, h4⟩
    have ha1 : (24 : Int) + ey - 24 = ey := by omega
    have ha3 : (24 : Int) + (-ey - 46) - 24 = -ey - 46 := by omega
    have hemin : (3 : Int) - 128 - 24 = -149 := by decide
    simp only [show ((24 : Nat) : Int) = 24 by rfl,
      show ((128 : Nat) : Int) = 128 by rfl] at h1 h2 h3 h4
    rw [ha1, hemin] at h1
    rw [ha3, hemin] at h3
    have h1' : max ey (-149 : Int) = ey := h1
    have h3' : max (-ey - 46) (-149 : Int) = -ey - 46 := h3
    have hlo := Int.le_max_right (ey : Int) (-149 : Int)
    rw [h1'] at hlo
    have hhi := Int.le_max_right (-ey - 46 : Int) (-149 : Int)
    rw [h3'] at hhi
    omega
  dsimp only
  unfold SFdiv_core_binary
  rw [zdigits_pos]
  rw [hiNat]
  have hzi : Zdigits2 8388608 = 24 := by
    rw [← hiNat, zdigits_pos, hiDigits]
    rfl
  rw [hzi]
  dsimp only
  -- expose the core and both alignments
  unfold shr_fexp
  rw [zdigits_mul_pow23]
  simp only [fexp, emin]
  let M := mx.toNat
  let d : Int := mx.digits2.toNat
  let t : Int := ex - ey
  have hE : (3 : Int) - 128 - 24 = -149 := by decide
  simp only [show ((24 : Nat) : Int) = 24 by rfl,
    show ((128 : Nat) : Int) = 128 by rfl, hE]
  rw [show d + ex - (24 + ey) - 24 = d + t - 48 by
    dsimp only [d, t]; omega]
  rw [show (mx.digits2.toNat : Int) + 23 + (ex - ey - 46) - 24 =
      d + t - 47 by dsimp only [d, t]; omega]
  rw [show ex - ey = t by rfl, show ex - ey - 46 = t - 46 by rfl]
  let fd := max (d + t - 48) (-149)
  let qe := min fd t
  let sh := t - qe
  change shr
      (shr_record_of_loc
        ((if 0 < sh then (M : Int) * 2 ^ sh.toNat
          else if sh == 0 then (M : Int) else 0) / 8388608)
        (new_location 8388608
          ((if 0 < sh then (M : Int) * 2 ^ sh.toNat
            else if sh == 0 then (M : Int) else 0) % 8388608)))
      qe
      (max
        (Zdigits2
          ((if 0 < sh then (M : Int) * 2 ^ sh.toNat
            else if sh == 0 then (M : Int) else 0) / 8388608) +
          qe - 24) (-149) - qe) =
    shr (shr_record_of_loc ((M : Int) * 8388608) .loc_Exact)
      (t - 46) (max (d + t - 47) (-149) - (t - 46))
  have hMpos : 0 < M := by
    dsimp only [M]
    exact Pos.toNat_pos mx
  have hdI : 0 < d ∧ d ≤ 24 := by
    dsimp only [d]
    omega
  have hDnat : (2 : Nat) ^ 23 = 8388608 := by decide
  have hDint : (8388608 : Int) = ((2 ^ 23 : Nat) : Int) := by
    rw [hDnat]
    rfl
  have hrec23 :
      shr_record_of_loc ((M : Int) / 8388608)
          (new_location 8388608
            ((M : Int) % 8388608)) =
        Nat.repeat shr_1 23 ⟨(M : Int), false, false⟩ := by
    rw [hDint, ← Int.natCast_ediv, ← Int.natCast_emod]
    simpa using div_pow_record M 22
  have hprod23 : (M : Int) * 8388608 =
      ((M * 2 ^ 23 : Nat) : Int) := by
    rw [hDint, Int.natCast_mul]
  by_cases htlow : t < -149
  · have hfd : fd = -149 := by
      unfold fd
      rw [Int.max_def, if_pos (by omega)]
    have hqe : qe = t := by
      unfold qe
      rw [hfd, Int.min_def, if_neg (by omega)]
    have hsh : sh = 0 := by unfold sh; omega
    rw [hqe, hsh]
    simp only [Int.lt_irrefl, ↓reduceIte, beq_self_eq_true]
    have hMlt : M < 2 ^ 24 := by
      dsimp only [M]
      exact Pos.digits2_le_iff.mp hdx
    have hqLt : M / 2 ^ 23 < 2 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 23)).2
      rw [show 2 * 2 ^ 23 = 2 ^ 24 by decide]
      exact hMlt
    have hzq : Zdigits2 ((M / 2 ^ 23 : Nat) : Int) ≤ 1 :=
      zdigits_nat_le (M / 2 ^ 23) 1 hqLt
    have hqcast : (M : Int) / 8388608 =
        ((M / 2 ^ 23 : Nat) : Int) := by
      rw [hDint, ← Int.natCast_ediv]
    have hfq : max
        (Zdigits2 ((M : Int) / 8388608) + t - 24) (-149) =
        -149 := by
      rw [hqcast, Int.max_def, if_pos (by omega)]
    rw [hfq]
    have hfm : max (d + t - 47) (-149) = -149 := by
      rw [Int.max_def, if_pos (by omega)]
    rw [hfm]
    unfold shr
    rw [if_pos (by omega), if_pos (by omega)]
    apply Prod.ext
    ·
      rw [hrec23, hprod23]
      simp only [shr_record_of_loc]
      let k := (-149 - t).toNat
      have hk : (k : Int) = -149 - t := by
        dsimp only [k]
        rw [Int.toNat_of_nonneg (by omega)]
      have hcountL : (-149 - t).toNat = k := rfl
      have hcountR : (-149 - (t - 46)).toNat = k + 46 := by
        omega
      rw [hcountL, hcountR]
      rw [← repeat_add shr_1 k 23]
      have hc : k + 46 = (k + 23) + 23 := by omega
      rw [hc, repeat_shift_prefix]
    ·
      omega
  · have htge : -149 ≤ t := by omega
    by_cases halow : d + t - 48 < -149
    · have hfd : fd = -149 := by
        unfold fd
        rw [Int.max_def, if_pos (by omega)]
      have hqe : qe = -149 := by
        unfold qe
        rw [hfd, Int.min_def, if_pos htge]
      have hsh : sh = t + 149 := by unfold sh; omega
      rw [hqe, hsh]
      have hshnonneg : 0 ≤ t + 149 := by omega
      let sn := (t + 149).toNat
      let N := M * 2 ^ sn
      let dn := mx.digits2.toNat
      have hdn : (dn : Int) = d := by rfl
      have hsnCast : (sn : Int) = t + 149 := by
        dsimp only [sn]
        rw [Int.toNat_of_nonneg hshnonneg]
      have hsumbound : dn + sn ≤ 47 := by omega
      have hsn46 : sn ≤ 46 := by omega
      have hmprime :
          (if 0 < t + 149 then (M : Int) * 2 ^ (t + 149).toNat
            else if t + 149 == 0 then (M : Int) else 0) =
          (N : Int) := by
        have hmcast : (M : Int) * (2 : Int) ^ sn = (N : Int) := by
          dsimp only [N]
          rw [Int.natCast_mul, Int.natCast_pow]
          rfl
        by_cases hp : 0 < t + 149
        · simp only [if_pos hp]
          rw [show (t + 149).toNat = sn by rfl, hmcast]
        · have hz : t + 149 = 0 := by omega
          simp only [if_neg hp]
          rw [← hmcast]
          simp [sn, hz]
      rw [hmprime]
      have hrecN :
          shr_record_of_loc ((N : Int) / 8388608)
              (new_location 8388608
                ((N : Int) % 8388608)) =
            Nat.repeat shr_1 23 ⟨(N : Int), false, false⟩ := by
        rw [hDint, ← Int.natCast_ediv, ← Int.natCast_emod]
        simpa using div_pow_record N 22
      have hqNatCast : (N : Int) / 8388608 =
          ((N / 2 ^ 23 : Nat) : Int) := by
        rw [hDint, ← Int.natCast_ediv]
      have hfm : max (d + t - 47) (-149) = -149 := by
        rw [Int.max_def, if_pos (by omega)]
      by_cases hsle : sn ≤ 23
      · have hsplit : 23 = (23 - sn) + sn := by omega
        have hinit :
            shr_record_of_loc ((N : Int) / 8388608)
                (new_location 8388608
                  ((N : Int) % 8388608)) =
              Nat.repeat shr_1 (23 - sn) ⟨(M : Int), false, false⟩ := by
          rw [hrecN]
          dsimp only [N]
          rw [hsplit]
          simpa only [show 23 - sn + sn - sn = 23 - sn by omega] using
            repeat_shift_prefix M (23 - sn) sn
        have hMlt : M < 2 ^ 24 := by
          dsimp only [M]
          exact Pos.digits2_le_iff.mp hdx
        have hpowle : 2 ^ sn ≤ 2 ^ 23 :=
          Nat.pow_le_pow_right (by decide) hsle
        have hNlt : N < 2 ^ 24 * 2 ^ 23 := by
          dsimp only [N]
          exact Nat.lt_of_lt_of_le
            (Nat.mul_lt_mul_of_pos_right hMlt (Nat.pow_pos (by decide)))
            (Nat.mul_le_mul_left (2 ^ 24) hpowle)
        have hqLt : N / 2 ^ 23 < 2 ^ 24 :=
          (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2 (by
            simpa only [Nat.mul_comm] using hNlt)
        have hzq : Zdigits2 ((N : Int) / 8388608) ≤ 24 := by
          rw [hqNatCast]
          exact zdigits_nat_le (N / 2 ^ 23) 24 hqLt
        have hfq : max
            (Zdigits2 ((N : Int) / 8388608) + (-149) - 24)
              (-149) = -149 := by
          rw [Int.max_def, if_pos (by omega)]
        rw [hfq, hfm]
        rw [shr_of_nonneg _ _ _ (by omega), shr_of_nonneg _ _ _ (by omega)]
        apply Prod.ext
        ·
          rw [hinit, hprod23]
          simp only [shr_record_of_loc]
          simp only [Int.sub_self, Int.toNat_zero, Nat.repeat]
          have hcountR : (-149 - (t - 46)).toNat = 46 - sn := by
            omega
          rw [hcountR]
          have hc : 46 - sn = (23 - sn) + 23 := by omega
          simpa only [hc] using
            (repeat_shift_prefix M (23 - sn) 23).symm
        ·
          omega
      · have hs24 : 24 ≤ sn := by omega
        have hsplit : sn = 23 + (sn - 23) := by omega
        have hinit :
            shr_record_of_loc ((N : Int) / 8388608)
                (new_location 8388608
                  ((N : Int) % 8388608)) =
              ⟨((M * 2 ^ (sn - 23) : Nat) : Int), false, false⟩ := by
          rw [hrecN]
          dsimp only [N]
          rw [hsplit]
          simpa only [show 23 + (sn - 23) - 23 = sn - 23 by omega] using
            repeat_shift_suffix M 23 (sn - 23)
        have hqcast : (N : Int) / 8388608 =
            ((M * 2 ^ (sn - 23) : Nat) : Int) := by
          calc
            (N : Int) / 8388608 =
                (shr_record_of_loc ((N : Int) / 8388608)
                  (new_location 8388608
                    ((N : Int) % 8388608))).shr_m :=
              (shr_record_of_loc_m _ _).symm
            _ = ((M * 2 ^ (sn - 23) : Nat) : Int) :=
              congrArg ShrRecord.shr_m hinit
        have hzq : Zdigits2 ((N : Int) / 8388608) ≤ 24 := by
          rw [hqcast]
          have hcast : ((M * 2 ^ (sn - 23) : Nat) : Int) =
              (mx.toNat : Int) * (2 : Int) ^ (sn - 23) := by
            dsimp only [M]
            rw [Int.natCast_mul, Int.natCast_pow]
            rfl
          rw [hcast, zdigits_mul_pow]
          omega
        have hfq : max
            (Zdigits2 ((N : Int) / 8388608) + (-149) - 24)
              (-149) = -149 := by
          rw [Int.max_def, if_pos (by omega)]
        rw [hfq, hfm]
        rw [shr_of_nonneg _ _ _ (by omega), shr_of_nonneg _ _ _ (by omega)]
        apply Prod.ext
        ·
          rw [hinit, hprod23]
          simp only [shr_record_of_loc]
          simp only [Int.sub_self, Int.toNat_zero, Nat.repeat]
          have hcountR : (-149 - (t - 46)).toNat = 46 - sn := by
            omega
          rw [hcountR]
          have hc : (46 - sn) + (sn - 23) = 23 := by omega
          simpa only [hc] using
            (repeat_shift_suffix M (46 - sn) (sn - 23)).symm
        ·
          omega
    · have hfd : fd = d + t - 48 := by
        unfold fd
        rw [Int.max_def]
        split <;> omega
      have hqe : qe = d + t - 48 := by
        unfold qe
        rw [hfd, Int.min_def, if_pos (by omega)]
      have hsh : sh = 48 - d := by unfold sh; omega
      rw [hqe, hsh]
      have hshpos : 0 < 48 - d := by omega
      simp only [if_pos hshpos]
      let sn := (48 - d).toNat
      let N := M * 2 ^ sn
      have hsnCast : (sn : Int) = 48 - d := by
        dsimp only [sn]
        rw [Int.toNat_of_nonneg (by omega)]
      have hsn24 : 24 ≤ sn := by omega
      have hmcast : (M : Int) * (2 : Int) ^ sn = (N : Int) := by
        dsimp only [N]
        rw [Int.natCast_mul, Int.natCast_pow]
        rfl
      rw [show (48 - d).toNat = sn by rfl, hmcast]
      have hrecN :
          shr_record_of_loc ((N : Int) / 8388608)
              (new_location 8388608
                ((N : Int) % 8388608)) =
            Nat.repeat shr_1 23 ⟨(N : Int), false, false⟩ := by
        rw [hDint, ← Int.natCast_ediv, ← Int.natCast_emod]
        simpa using div_pow_record N 22
      have hsplit : sn = 23 + (sn - 23) := by omega
      have hinit :
          shr_record_of_loc ((N : Int) / 8388608)
              (new_location 8388608
                ((N : Int) % 8388608)) =
            ⟨((M * 2 ^ (sn - 23) : Nat) : Int), false, false⟩ := by
        rw [hrecN]
        dsimp only [N]
        rw [hsplit]
        simpa only [show 23 + (sn - 23) - 23 = sn - 23 by omega] using
          repeat_shift_suffix M 23 (sn - 23)
      have hqcast : (N : Int) / 8388608 =
          ((M * 2 ^ (sn - 23) : Nat) : Int) := by
        calc
          (N : Int) / 8388608 =
              (shr_record_of_loc ((N : Int) / 8388608)
                (new_location 8388608
                  ((N : Int) % 8388608))).shr_m :=
            (shr_record_of_loc_m _ _).symm
          _ = ((M * 2 ^ (sn - 23) : Nat) : Int) :=
            congrArg ShrRecord.shr_m hinit
      have hzq : Zdigits2 ((N : Int) / 8388608) = 25 := by
        rw [hqcast]
        have hcast : ((M * 2 ^ (sn - 23) : Nat) : Int) =
            (mx.toNat : Int) * (2 : Int) ^ (sn - 23) := by
          dsimp only [M]
          rw [Int.natCast_mul, Int.natCast_pow]
          rfl
        rw [hcast, zdigits_mul_pow]
        dsimp only [d] at hsnCast
        omega
      have hfq : max
          (Zdigits2 ((N : Int) / 8388608) +
            (d + t - 48) - 24) (-149) = d + t - 47 := by
        rw [hzq, Int.max_def]
        split <;> omega
      rw [hfq]
      have hfm : max (d + t - 47) (-149) = d + t - 47 := by
        rw [Int.max_def]
        split <;> omega
      rw [hfm]
      rw [shr_of_nonneg _ _ _ (by omega), shr_of_nonneg _ _ _ (by omega)]
      apply Prod.ext
      ·
        rw [hinit, hprod23]
        simp only [shr_record_of_loc]
        let dn := mx.digits2.toNat
        have hdn : (dn : Int) = d := by rfl
        have hsnNat : sn = 48 - dn := by omega
        have hcountR : (d + t - 47 - (t - 46)).toNat = dn - 1 := by
          omega
        rw [show (d + t - 47 - (d + t - 48)).toNat = 1 by
          congr 1 <;> omega, hcountR]
        have hleft : sn - 23 = 1 + (sn - 24) := by omega
        rw [hleft, repeat_shift_suffix]
        have hright : 23 = (dn - 1) + (24 - dn) := by omega
        rw [hright, repeat_shift_suffix]
        rw [show sn - 24 = 24 - dn by omega]
      ·
        omega


private def exactInverse {prec emax : Nat}
    (f : BinaryFloat prec emax) : Option (BinaryFloat prec emax) :=
  match f with
  | .B754_finite s m e _ =>
      let inverseMantissa := Pos.iterXO (prec - 1) .xH
      if m = inverseMantissa then
        let e' := -e - ((prec : Int) - 1) * 2
        if h : bounded prec emax m e' = true then
          some (.B754_finite s m e' h)
        else none
      else none
  | _ => none

private theorem binary_round_aux_congr_first {prec emax : Nat}
    (s : Bool) (mx₁ mx₂ ex₁ ex₂ : Int) (lx₁ lx₂ : Location)
    (h : shr_fexp prec emax mx₁ ex₁ lx₁ =
      shr_fexp prec emax mx₂ ex₂ lx₂) :
    binary_round_aux prec emax .mode_NE s mx₁ ex₁ lx₁ =
      binary_round_aux prec emax .mode_NE s mx₂ ex₂ lx₂ := by
  unfold binary_round_aux
  rw [h]

private theorem float_div_mul_inverse (x y z : Float)
    (h : exactInverse y = some z) :
    Float.div x y = Float.mul x z := by
  unfold exactInverse at h
  cases y with
  | B754_zero sy => simp at h
  | B754_infinity sy => simp at h
  | B754_nan sy p hp => simp at h
  | B754_finite sy my ey hby =>
      simp only at h
      split at h <;> rename_i hm
      · subst my
        split at h <;> rename_i hbz
        · cases h
          cases x with
          | B754_zero sx =>
              rfl
          | B754_infinity sx =>
              rfl
          | B754_nan sx p hp =>
              rfl
          | B754_finite sx mx ex hbx =>
              unfold Float.div Float.mul BinaryFloat.Bdiv BinaryFloat.Bmult
              simp only [BinaryFloat.B2SF, SFdiv, SFmul]
              have hround := binary_round_aux_congr_first (Bool.xor sx sy)
                _ _ _ _ _ _
                (coretest mx ex ey hbx hby hbz)
              rw [hround]
              rw [show (((Pos.iterXO (53 - 1) .xH).toNat : Nat) : Int) =
                4503599627370496 by decide]
              rw [show ex + (-ey - (((53 : Nat) : Int) - 1) * 2) =
                ex - ey - 104 by omega]
              rfl
        · contradiction
      · contradiction

private theorem float32_div_mul_inverse (x y z : Float32')
    (h : exactInverse y = some z) :
    Float32'.div x y = Float32'.mul x z := by
  unfold exactInverse at h
  cases y with
  | B754_zero sy => simp at h
  | B754_infinity sy => simp at h
  | B754_nan sy p hp => simp at h
  | B754_finite sy my ey hby =>
      simp only at h
      split at h <;> rename_i hm
      · subst my
        split at h <;> rename_i hbz
        · cases h
          cases x with
          | B754_zero sx => rfl
          | B754_infinity sx => rfl
          | B754_nan sx p hp => rfl
          | B754_finite sx mx ex hbx =>
              unfold Float32'.div Float32'.mul BinaryFloat.Bdiv
                BinaryFloat.Bmult
              simp only [BinaryFloat.B2SF, SFdiv, SFmul]
              have hround := binary_round_aux_congr_first (Bool.xor sx sy)
                _ _ _ _ _ _
                (coretest32 mx ex ey hbx hby hbz)
              rw [hround]
              rw [show (((Pos.iterXO (24 - 1) .xH).toNat : Nat) : Int) =
                8388608 by decide]
              rw [show ex + (-ey - (((24 : Nat) : Int) - 1) * 2) =
                ex - ey - 46 by omega]
              rfl
        · contradiction
      · contradiction


section SmartConstructors

variable [ExternalCalls]
variable (ge : CminorSel.genv) (sp : Val) (e : CminorSel.env) (mem : Mem)

private theorem eval_op0 (le : Letenv) (op : Operation) (v : Val)
    (hop : eval_operation ge sp op [] mem = some v) :
    EvalExpr ge sp e mem le (.Eop op .Enil) v :=
  .eval_Eop le op .Enil [] v (.eval_Enil le) hop

private theorem eval_op1 (le : Letenv) (op : Operation) (a : Expr)
    (x v : Val) (ha : EvalExpr ge sp e mem le a x)
    (hop : eval_operation ge sp op [x] mem = some v) :
    EvalExpr ge sp e mem le (.Eop op (.Econs a .Enil)) v :=
  .eval_Eop le op _ [x] v
    (.eval_Econs le a .Enil x [] ha (.eval_Enil le)) hop

private theorem eval_op2 (le : Letenv) (op : Operation) (a b : Expr)
    (x y v : Val) (ha : EvalExpr ge sp e mem le a x)
    (hb : EvalExpr ge sp e mem le b y)
    (hop : eval_operation ge sp op [x, y] mem = some v) :
    EvalExpr ge sp e mem le (.Eop op (.Econs a (.Econs b .Enil))) v :=
  .eval_Eop le op _ [x, y] v
    (.eval_Econs le a _ x [y] ha
      (.eval_Econs le b .Enil y [] hb (.eval_Enil le))) hop

private theorem eval_op_inv (le : Letenv) (op : Operation) (args : ExprList)
    (v : Val) (h : EvalExpr ge sp e mem le (.Eop op args) v) :
    ∃ values, EvalExprList ge sp e mem le args values ∧
      eval_operation ge sp op values mem = some v := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop => exact ⟨values, hargs, hop⟩

private theorem eval_intconst (le : Letenv) (n : Int32) :
    EvalExpr ge sp e mem le (.Eop (.Ointconst n) .Enil) (.Vint n) :=
  eval_op0 ge sp e mem le (.Ointconst n) (.Vint n) rfl

/-- `SelectDivproof.is_intconst_sound`. -/
theorem is_intconst_sound (le : Letenv) (a : Expr) (v : Val) (n : Int32)
    (hc : SelectDiv.is_intconst a = some n)
    (ha : EvalExpr ge sp e mem le a v) : v = .Vint n := by
  cases a with
  | Eop op args =>
      cases op <;> simp only [SelectDiv.is_intconst] at hc <;>
        try contradiction
      rename_i n'
      have hn : n' = n := Option.some.inj hc
      subst n'
      obtain ⟨values, _hargs, hop⟩ :=
        eval_op_inv ge sp e mem le (.Ointconst n) args v ha
      cases values with
      | nil =>
          change some (.Vint n) = some v at hop
          exact (Option.some.inj hop).symm
      | cons head tail =>
          change none = some v at hop
          contradiction
  | _ => simp only [SelectDiv.is_intconst] at hc; contradiction

/-- `SelectDivproof.eval_divu_mul`. -/
theorem eval_divu_mul (le : Letenv) (x y : Int32) (p multiplier : Int)
    (hparams : SelectDiv.divu_mul_params (I32.unsigned y) =
      some (p, multiplier))
    (hle : le[0]? = some (.Vint x)) :
    EvalExpr ge sp e mem le (SelectDiv.divu_mul p multiplier)
      (.Vint (I32.divu x y)) := by
  obtain ⟨hp, hresult⟩ := divu_mul_shift x y multiplier p hparams
  have hx : EvalExpr ge sp e mem le (.Eletvar 0) (.Vint x) :=
    .eval_Eletvar le 0 (.Vint x) hle
  have hm := eval_intconst ge sp e mem le (I32.repr multiplier)
  obtain ⟨high, hhigh, lhigh⟩ :=
    SelectOpproof.eval_mulhu ge sp e mem le (.Eletvar 0) (.Vint x)
      (.Eop (.Ointconst (I32.repr multiplier)) .Enil)
      (.Vint (I32.repr multiplier)) hx hm
  change Val.lessdef
    (.Vint (I32.mulhu x (I32.repr multiplier))) high at lhigh
  cases lhigh with
  | lessdef_refl _ =>
      obtain ⟨shifted, hshifted, lshifted⟩ :=
        SelectOpproof.eval_shruimm ge sp e mem (I32.repr p) le
          (SelectOp.mulhu (.Eletvar 0)
            (.Eop (.Ointconst (I32.repr multiplier)) .Enil))
          (.Vint (I32.mulhu x (I32.repr multiplier))) hhigh
      have hpU : I32.unsigned (I32.repr p) = p :=
        I32.unsigned_repr p hp.1 (by
          simp only [I32.max_unsigned]
          omega)
      have hlt : I32.ltu (I32.repr p) I32.iwordsize = true := by
        simp only [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq]
        have hpNat : (I32.repr p).toNat = p.toNat := by
          change ((I32.repr p).toNat : Int) = p at hpU
          omega
        rw [hpNat, show I32.iwordsize.toNat = 32 by decide]
        omega
      change Val.lessdef
        (Val.shru (.Vint (I32.mulhu x (I32.repr multiplier)))
          (.Vint (I32.repr p))) shifted at lshifted
      simp only [Val.shru, hlt, if_true] at lshifted
      cases lshifted with
      | lessdef_refl _ => simpa only [SelectDiv.divu_mul, hresult] using hshifted

variable [CompilerOptions]

/-- `SelectDivproof.eval_divuimm`. -/
theorem eval_divuimm (le : Letenv) (e₁ : Expr) (x : Val) (n₂ : Int32)
    (z : Val) (he₁ : EvalExpr ge sp e mem le e₁ x)
    (hdiv : Val.divu x (.Vint n₂) = some z) :
    ∃ v, EvalExpr ge sp e mem le (SelectDiv.divuimm e₁ n₂) v ∧
      Val.lessdef z v := by
  cases x with
  | Vint i =>
      simp only [Val.divu] at hdiv
      split at hdiv <;> rename_i hzero
      · contradiction
      · cases hdiv
        cases hp : I32.is_power2 n₂ with
        | some shift =>
            simp only [SelectDiv.divuimm, hp]
            obtain ⟨v, hv, lv⟩ :=
              SelectOpproof.eval_shruimm ge sp e mem shift le e₁ (.Vint i) he₁
            have hsem :
                Val.shru (.Vint i) (.Vint shift) =
                  .Vint (I32.divu i n₂) := by
              exact Val.divu_pow2 (.Vint i) n₂ shift
                (.Vint (I32.divu i n₂)) hp (by simp [Val.divu, hzero])
            exact ⟨v, hv, hsem ▸ lv⟩
        | none =>
            simp only [SelectDiv.divuimm, hp]
            split <;> rename_i hsize
            · exact SelectOpproof.eval_divu_base ge sp e mem le e₁
                (.Eop (.Ointconst n₂) .Enil) (.Vint i) (.Vint n₂)
                (.Vint (I32.divu i n₂)) he₁
                (eval_intconst ge sp e mem le n₂) (by simp [Val.divu, hzero])
            · cases hparams : SelectDiv.divu_mul_params (I32.unsigned n₂) with
              | none =>
                  exact SelectOpproof.eval_divu_base ge sp e mem le e₁
                    (.Eop (.Ointconst n₂) .Enil) (.Vint i) (.Vint n₂)
                    (.Vint (I32.divu i n₂)) he₁
                    (eval_intconst ge sp e mem le n₂)
                    (by simp [Val.divu, hzero])
              | some params =>
                  obtain ⟨p, multiplier⟩ := params
                  refine ⟨.Vint (I32.divu i n₂), ?_, .lessdef_refl _⟩
                  exact .eval_Elet le e₁ (SelectDiv.divu_mul p multiplier)
                    (.Vint i) (.Vint (I32.divu i n₂)) he₁
                    (eval_divu_mul ge sp e mem (.Vint i :: le) i n₂ p
                      multiplier hparams rfl)
  | Vundef => simp only [Val.divu] at hdiv; contradiction
  | Vlong i => simp only [Val.divu] at hdiv; contradiction
  | Vfloat f => simp only [Val.divu] at hdiv; contradiction
  | Vsingle f => simp only [Val.divu] at hdiv; contradiction
  | Vptr b ofs => simp only [Val.divu] at hdiv; contradiction

/-- `SelectDivproof.eval_divu`. -/
theorem eval_divu (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e mem le a x)
    (hb : EvalExpr ge sp e mem le b y)
    (hdiv : Val.divu x y = some z) :
    ∃ v, EvalExpr ge sp e mem le (SelectDiv.divu a b) v ∧
      Val.lessdef z v := by
  cases hbconst : SelectDiv.is_intconst b with
  | none =>
      simp only [SelectDiv.divu, hbconst]
      exact SelectOpproof.eval_divu_base ge sp e mem le a b x y z ha hb hdiv
  | some n₂ =>
      have hy := is_intconst_sound ge sp e mem le b y n₂ hbconst hb
      subst y
      cases haconst : SelectDiv.is_intconst a with
      | none =>
          simp only [SelectDiv.divu, hbconst, haconst]
          exact eval_divuimm ge sp e mem le a x n₂ z ha hdiv
      | some n₁ =>
          have hx := is_intconst_sound ge sp e mem le a x n₁ haconst ha
          subst x
          simp only [SelectDiv.divu, hbconst, haconst]
          split <;> rename_i hzero
          · exact SelectOpproof.eval_divu_base ge sp e mem le a b
              (.Vint n₁) (.Vint n₂) z ha hb hdiv
          · have hzero' : I32.eq n₂ I32.zero = false := by
              cases h : I32.eq n₂ I32.zero <;> simp_all
            simp only [Val.divu, hzero'] at hdiv
            cases hdiv
            exact ⟨.Vint (I32.divu n₁ n₂),
              eval_intconst ge sp e mem le (I32.divu n₁ n₂),
              .lessdef_refl _⟩

omit [CompilerOptions] in
/-- `SelectDivproof.eval_mod_from_div`. -/
theorem eval_mod_from_div (le : Letenv) (a : Expr) (n x y : Int32)
    (ha : EvalExpr ge sp e mem le a (.Vint y))
    (hle : le[0]? = some (.Vint x)) :
    EvalExpr ge sp e mem le (SelectDiv.mod_from_div a n)
      (.Vint (I32.sub x (I32.mul y n))) := by
  obtain ⟨product, hproduct, lproduct⟩ :=
    SelectOpproof.eval_mulimm ge sp e mem n le a (.Vint y) ha
  change Val.lessdef (.Vint (I32.mul y n)) product at lproduct
  cases lproduct with
  | lessdef_refl _ =>
      have hx : EvalExpr ge sp e mem le (.Eletvar 0) (.Vint x) :=
        .eval_Eletvar le 0 (.Vint x) hle
      exact eval_op2 ge sp e mem le .Osub (.Eletvar 0)
        (SelectOp.mulimm n a) (.Vint x) (.Vint (I32.mul y n))
        (.Vint (I32.sub x (I32.mul y n))) hx hproduct rfl

/-- `SelectDivproof.eval_moduimm`. -/
theorem eval_moduimm (le : Letenv) (e₁ : Expr) (x : Val) (n₂ : Int32)
    (z : Val) (he₁ : EvalExpr ge sp e mem le e₁ x)
    (hmod : Val.modu x (.Vint n₂) = some z) :
    ∃ v, EvalExpr ge sp e mem le (SelectDiv.moduimm e₁ n₂) v ∧
      Val.lessdef z v := by
  cases x with
  | Vint i =>
      simp only [Val.modu] at hmod
      split at hmod <;> rename_i hzero
      · contradiction
      · cases hmod
        have hzero' : I32.eq n₂ I32.zero = false := by
          cases h : I32.eq n₂ I32.zero <;> simp_all
        have hnzero : n₂ ≠ I32.zero := by
          intro hn
          subst n₂
          simp only [I32.eq_true] at hzero'
          contradiction
        cases hp : I32.is_power2 n₂ with
        | some shift =>
            simp only [SelectDiv.moduimm, hp]
            obtain ⟨v, hv, lv⟩ :=
              SelectOpproof.eval_andimm ge sp e mem
                (I32.sub n₂ I32.one) le e₁ (.Vint i) he₁
            have hsem :
                Val.and (.Vint i) (.Vint (I32.sub n₂ I32.one)) =
                  .Vint (I32.modu i n₂) := by
              exact Val.modu_pow2 (.Vint i) n₂ shift
                (.Vint (I32.modu i n₂)) hp (by simp [Val.modu, hzero'])
            exact ⟨v, hv, hsem ▸ lv⟩
        | none =>
            simp only [SelectDiv.moduimm, hp]
            split <;> rename_i hsize
            · exact SelectOpproof.eval_modu_base ge sp e mem le e₁
                (.Eop (.Ointconst n₂) .Enil) (.Vint i) (.Vint n₂)
                (.Vint (I32.modu i n₂)) he₁
                (eval_intconst ge sp e mem le n₂) (by simp [Val.modu, hzero'])
            · cases hparams : SelectDiv.divu_mul_params (I32.unsigned n₂) with
              | none =>
                  exact SelectOpproof.eval_modu_base ge sp e mem le e₁
                    (.Eop (.Ointconst n₂) .Enil) (.Vint i) (.Vint n₂)
                    (.Vint (I32.modu i n₂)) he₁
                    (eval_intconst ge sp e mem le n₂)
                    (by simp [Val.modu, hzero'])
              | some params =>
                  obtain ⟨p, multiplier⟩ := params
                  let quotient := I32.divu i n₂
                  have hquot : EvalExpr ge sp e mem (.Vint i :: le)
                      (SelectDiv.divu_mul p multiplier) (.Vint quotient) :=
                    eval_divu_mul ge sp e mem (.Vint i :: le) i n₂ p
                      multiplier hparams rfl
                  have hbody : EvalExpr ge sp e mem (.Vint i :: le)
                      (SelectDiv.mod_from_div (SelectDiv.divu_mul p multiplier) n₂)
                      (.Vint (I32.sub i (I32.mul quotient n₂))) :=
                    eval_mod_from_div ge sp e mem (.Vint i :: le)
                      (SelectDiv.divu_mul p multiplier) n₂ i quotient hquot rfl
                  refine ⟨.Vint (I32.modu i n₂), ?_, .lessdef_refl _⟩
                  rw [I32.modu_divu i n₂ hnzero]
                  exact .eval_Elet le e₁ _ (.Vint i) _ he₁ hbody
  | Vundef => simp only [Val.modu] at hmod; contradiction
  | Vlong i => simp only [Val.modu] at hmod; contradiction
  | Vfloat f => simp only [Val.modu] at hmod; contradiction
  | Vsingle f => simp only [Val.modu] at hmod; contradiction
  | Vptr b ofs => simp only [Val.modu] at hmod; contradiction

/-- `SelectDivproof.eval_modu`. -/
theorem eval_modu (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e mem le a x)
    (hb : EvalExpr ge sp e mem le b y)
    (hmod : Val.modu x y = some z) :
    ∃ v, EvalExpr ge sp e mem le (SelectDiv.modu a b) v ∧
      Val.lessdef z v := by
  cases hbconst : SelectDiv.is_intconst b with
  | none =>
      simp only [SelectDiv.modu, hbconst]
      exact SelectOpproof.eval_modu_base ge sp e mem le a b x y z ha hb hmod
  | some n₂ =>
      have hy := is_intconst_sound ge sp e mem le b y n₂ hbconst hb
      subst y
      cases haconst : SelectDiv.is_intconst a with
      | none =>
          simp only [SelectDiv.modu, hbconst, haconst]
          exact eval_moduimm ge sp e mem le a x n₂ z ha hmod
      | some n₁ =>
          have hx := is_intconst_sound ge sp e mem le a x n₁ haconst ha
          subst x
          simp only [SelectDiv.modu, hbconst, haconst]
          split <;> rename_i hzero
          · exact SelectOpproof.eval_modu_base ge sp e mem le a b
              (.Vint n₁) (.Vint n₂) z ha hb hmod
          · have hzero' : I32.eq n₂ I32.zero = false := by
              cases h : I32.eq n₂ I32.zero <;> simp_all
            simp only [Val.modu, hzero'] at hmod
            cases hmod
            exact ⟨.Vint (I32.modu n₁ n₂),
              eval_intconst ge sp e mem le (I32.modu n₁ n₂),
              .lessdef_refl _⟩

omit [ExternalCalls] [CompilerOptions] in
private theorem i32_ltu_repr_wordsize (p : Int) (hp : 0 ≤ p ∧ p < 32) :
    I32.ltu (I32.repr p) I32.iwordsize = true := by
  have hpU : I32.unsigned (I32.repr p) = p :=
    I32.unsigned_repr p hp.1 (by
      simp only [I32.max_unsigned]
      omega)
  have hpNat : (I32.repr p).toNat = p.toNat := by
    change ((I32.repr p).toNat : Int) = p at hpU
    omega
  simp only [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq]
  rw [hpNat, show I32.iwordsize.toNat = 32 by decide]
  omega

omit [CompilerOptions] in
/-- `SelectDivproof.eval_divs_mul`. -/
theorem eval_divs_mul (le : Letenv) (x y : Int32) (p multiplier : Int)
    (hparams : SelectDiv.divs_mul_params (I32.signed y) =
      some (p, multiplier))
    (hle : le[0]? = some (.Vint x)) :
    EvalExpr ge sp e mem le (SelectDiv.divs_mul p multiplier)
      (.Vint (I32.divs x y)) := by
  have hx : EvalExpr ge sp e mem le (.Eletvar 0) (.Vint x) :=
    .eval_Eletvar le 0 (.Vint x) hle
  have hm := eval_intconst ge sp e mem le (I32.repr multiplier)
  obtain ⟨high, hhigh, lhigh⟩ :=
    SelectOpproof.eval_mulhs ge sp e mem le (.Eletvar 0) (.Vint x)
      (.Eop (.Ointconst (I32.repr multiplier)) .Enil)
      (.Vint (I32.repr multiplier)) hx hm
  change Val.lessdef
    (.Vint (I32.mulhs x (I32.repr multiplier))) high at lhigh
  cases lhigh with
  | lessdef_refl _ =>
      obtain ⟨sign, hsign, lsign⟩ :=
        SelectOpproof.eval_shruimm ge sp e mem (I32.repr 31) le
          (.Eletvar 0) (.Vint x) hx
      have h31 : I32.ltu (I32.repr 31) I32.iwordsize = true := by decide
      change Val.lessdef
        (Val.shru (.Vint x) (.Vint (I32.repr 31))) sign at lsign
      simp only [Val.shru, h31, if_true] at lsign
      cases lsign with
      | lessdef_refl _ =>
          simp only [SelectDiv.divs_mul]
          split <;> rename_i hhalf
          · obtain ⟨hp, hresult⟩ :=
              divs_mul_shift_1 x y multiplier p hparams hhalf
            obtain ⟨shifted, hshifted, lshifted⟩ :=
              SelectOpproof.eval_shrimm ge sp e mem (I32.repr p) le
                (SelectOp.mulhs (.Eletvar 0)
                  (.Eop (.Ointconst (I32.repr multiplier)) .Enil))
                (.Vint (I32.mulhs x (I32.repr multiplier))) hhigh
            have hlt := i32_ltu_repr_wordsize p hp
            change Val.lessdef
              (Val.shr (.Vint (I32.mulhs x (I32.repr multiplier)))
                (.Vint (I32.repr p))) shifted at lshifted
            simp only [Val.shr, hlt, if_true] at lshifted
            cases lshifted with
            | lessdef_refl _ =>
                obtain ⟨result, hresultEval, lresult⟩ :=
                  SelectOpproof.eval_add ge sp e mem le
                    (SelectOp.shrimm
                      (SelectOp.mulhs (.Eletvar 0)
                        (.Eop (.Ointconst (I32.repr multiplier)) .Enil))
                      (I32.repr p))
                    (.Vint (I32.shr (I32.mulhs x (I32.repr multiplier))
                      (I32.repr p)))
                    (SelectOp.shruimm (.Eletvar 0) (I32.repr 31))
                    (.Vint (I32.shru x (I32.repr 31))) hshifted hsign
                change Val.lessdef (.Vint
                  (I32.add
                    (I32.shr (I32.mulhs x (I32.repr multiplier))
                      (I32.repr p))
                    (I32.shru x (I32.repr 31)))) result at lresult
                cases lresult with
                | lessdef_refl _ => simpa only [hresult] using hresultEval
          · obtain ⟨hp, hresult⟩ :=
              divs_mul_shift_2 x y multiplier p hparams (by omega)
            obtain ⟨adjusted, hadjusted, ladjusted⟩ :=
              SelectOpproof.eval_add ge sp e mem le
                (SelectOp.mulhs (.Eletvar 0)
                  (.Eop (.Ointconst (I32.repr multiplier)) .Enil))
                (.Vint (I32.mulhs x (I32.repr multiplier)))
                (.Eletvar 0) (.Vint x) hhigh hx
            change Val.lessdef (.Vint
              (I32.add (I32.mulhs x (I32.repr multiplier)) x))
              adjusted at ladjusted
            cases ladjusted with
            | lessdef_refl _ =>
                obtain ⟨shifted, hshifted, lshifted⟩ :=
                  SelectOpproof.eval_shrimm ge sp e mem (I32.repr p) le
                    (SelectOp.add
                      (SelectOp.mulhs (.Eletvar 0)
                        (.Eop (.Ointconst (I32.repr multiplier)) .Enil))
                      (.Eletvar 0))
                    (.Vint (I32.add (I32.mulhs x (I32.repr multiplier)) x))
                    hadjusted
                have hlt := i32_ltu_repr_wordsize p hp
                change Val.lessdef
                  (Val.shr (.Vint
                    (I32.add (I32.mulhs x (I32.repr multiplier)) x))
                    (.Vint (I32.repr p))) shifted at lshifted
                simp only [Val.shr, hlt, if_true] at lshifted
                cases lshifted with
                | lessdef_refl _ =>
                    obtain ⟨result, hresultEval, lresult⟩ :=
                      SelectOpproof.eval_add ge sp e mem le
                        (SelectOp.shrimm
                          (SelectOp.add
                            (SelectOp.mulhs (.Eletvar 0)
                              (.Eop (.Ointconst (I32.repr multiplier)) .Enil))
                            (.Eletvar 0)) (I32.repr p))
                        (.Vint (I32.shr
                          (I32.add (I32.mulhs x (I32.repr multiplier)) x)
                          (I32.repr p)))
                        (SelectOp.shruimm (.Eletvar 0) (I32.repr 31))
                        (.Vint (I32.shru x (I32.repr 31))) hshifted hsign
                    change Val.lessdef (.Vint
                      (I32.add
                        (I32.shr
                          (I32.add (I32.mulhs x (I32.repr multiplier)) x)
                          (I32.repr p))
                        (I32.shru x (I32.repr 31)))) result at lresult
                    cases lresult with
                    | lessdef_refl _ => simpa only [hresult] using hresultEval

/-- `SelectDivproof.eval_divsimm`. -/
theorem eval_divsimm (le : Letenv) (e₁ : Expr) (x : Val) (n₂ : Int32)
    (z : Val) (he₁ : EvalExpr ge sp e mem le e₁ x)
    (hdiv : Val.divs x (.Vint n₂) = some z) :
    ∃ v, EvalExpr ge sp e mem le (SelectDiv.divsimm e₁ n₂) v ∧
      Val.lessdef z v := by
  cases x with
  | Vint i =>
      simp only [Val.divs] at hdiv
      split at hdiv <;> rename_i hbad
      · contradiction
      · have hbad' :
            (I32.eq n₂ I32.zero ||
              (I32.eq i (I32.repr I32.min_signed) && I32.eq n₂ I32.mone)) =
              false := by
          cases h : (I32.eq n₂ I32.zero ||
            (I32.eq i (I32.repr I32.min_signed) && I32.eq n₂ I32.mone)) <;>
            simp_all
        cases hdiv
        cases hp : I32.is_power2 n₂ with
        | some shift =>
            simp only [SelectDiv.divsimm, hp]
            split <;> rename_i hlt
            · exact SelectOpproof.eval_shrximm ge sp e mem le e₁ shift
                (.Vint i) (.Vint (I32.divs i n₂)) he₁
                (Val.divs_pow2 (.Vint i) n₂ shift
                  (.Vint (I32.divs i n₂)) hp hlt
                  (by simp [Val.divs, hbad']))
            · exact SelectOpproof.eval_divs_base ge sp e mem le e₁
                (.Eop (.Ointconst n₂) .Enil) (.Vint i) (.Vint n₂)
                (.Vint (I32.divs i n₂)) he₁
                (eval_intconst ge sp e mem le n₂)
                (by simp [Val.divs, hbad'])
        | none =>
            simp only [SelectDiv.divsimm, hp]
            split <;> rename_i hsize
            · exact SelectOpproof.eval_divs_base ge sp e mem le e₁
                (.Eop (.Ointconst n₂) .Enil) (.Vint i) (.Vint n₂)
                (.Vint (I32.divs i n₂)) he₁
                (eval_intconst ge sp e mem le n₂)
                (by simp [Val.divs, hbad'])
            · cases hparams : SelectDiv.divs_mul_params (I32.signed n₂) with
              | none =>
                  exact SelectOpproof.eval_divs_base ge sp e mem le e₁
                    (.Eop (.Ointconst n₂) .Enil) (.Vint i) (.Vint n₂)
                    (.Vint (I32.divs i n₂)) he₁
                    (eval_intconst ge sp e mem le n₂)
                    (by simp [Val.divs, hbad'])
              | some params =>
                  obtain ⟨p, multiplier⟩ := params
                  refine ⟨.Vint (I32.divs i n₂), ?_, .lessdef_refl _⟩
                  exact .eval_Elet le e₁ (SelectDiv.divs_mul p multiplier)
                    (.Vint i) (.Vint (I32.divs i n₂)) he₁
                    (eval_divs_mul ge sp e mem (.Vint i :: le) i n₂ p
                      multiplier hparams rfl)
  | Vundef => simp only [Val.divs] at hdiv; contradiction
  | Vlong i => simp only [Val.divs] at hdiv; contradiction
  | Vfloat f => simp only [Val.divs] at hdiv; contradiction
  | Vsingle f => simp only [Val.divs] at hdiv; contradiction
  | Vptr b ofs => simp only [Val.divs] at hdiv; contradiction

/-- `SelectDivproof.eval_divs`. -/
theorem eval_divs (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e mem le a x)
    (hb : EvalExpr ge sp e mem le b y)
    (hdiv : Val.divs x y = some z) :
    ∃ v, EvalExpr ge sp e mem le (SelectDiv.divs a b) v ∧
      Val.lessdef z v := by
  cases hbconst : SelectDiv.is_intconst b with
  | none =>
      simp only [SelectDiv.divs, hbconst]
      exact SelectOpproof.eval_divs_base ge sp e mem le a b x y z ha hb hdiv
  | some n₂ =>
      have hy := is_intconst_sound ge sp e mem le b y n₂ hbconst hb
      subst y
      cases haconst : SelectDiv.is_intconst a with
      | none =>
          simp only [SelectDiv.divs, hbconst, haconst]
          exact eval_divsimm ge sp e mem le a x n₂ z ha hdiv
      | some n₁ =>
          have hx := is_intconst_sound ge sp e mem le a x n₁ haconst ha
          subst x
          simp only [SelectDiv.divs, hbconst, haconst]
          split <;> rename_i hzero
          · exact SelectOpproof.eval_divs_base ge sp e mem le a b
              (.Vint n₁) (.Vint n₂) z ha hb hdiv
          · simp only [Val.divs] at hdiv
            split at hdiv
            · contradiction
            · cases hdiv
              exact ⟨.Vint (I32.divs n₁ n₂),
                eval_intconst ge sp e mem le (I32.divs n₁ n₂),
                .lessdef_refl _⟩

/-- `SelectDivproof.eval_modsimm`. -/
theorem eval_modsimm (le : Letenv) (e₁ : Expr) (x : Val) (n₂ : Int32)
    (z : Val) (he₁ : EvalExpr ge sp e mem le e₁ x)
    (hmod : Val.mods x (.Vint n₂) = some z) :
    ∃ v, EvalExpr ge sp e mem le (SelectDiv.modsimm e₁ n₂) v ∧
      Val.lessdef z v := by
  cases x with
  | Vint i =>
      simp only [Val.mods] at hmod
      split at hmod <;> rename_i hbad
      · contradiction
      · have hbad' :
            (I32.eq n₂ I32.zero ||
              (I32.eq i (I32.repr I32.min_signed) && I32.eq n₂ I32.mone)) =
              false := by
          cases h : (I32.eq n₂ I32.zero ||
            (I32.eq i (I32.repr I32.min_signed) && I32.eq n₂ I32.mone)) <;>
            simp_all
        cases hmod
        cases hp : I32.is_power2 n₂ with
        | some shift =>
            simp only [SelectDiv.modsimm, hp]
            split <;> rename_i hlt
            · have hxlet : EvalExpr ge sp e mem (.Vint i :: le)
                  (.Eletvar 0) (.Vint i) := .eval_Eletvar _ 0 _ rfl
              obtain ⟨quotient, hquotient, lquotient⟩ :=
                SelectOpproof.eval_shrximm ge sp e mem (.Vint i :: le)
                  (.Eletvar 0) shift (.Vint i) (.Vint (I32.divs i n₂))
                  hxlet
                  (Val.divs_pow2 (.Vint i) n₂ shift
                    (.Vint (I32.divs i n₂)) hp hlt
                    (by simp [Val.divs, hbad']))
              cases lquotient with
              | lessdef_refl _ =>
                  have hbody := eval_mod_from_div ge sp e mem (.Vint i :: le)
                    (SelectOp.shrximm (.Eletvar 0) shift) n₂ i
                    (I32.divs i n₂) hquotient rfl
                  refine ⟨.Vint (I32.mods i n₂), ?_, .lessdef_refl _⟩
                  rw [I32.mods_divs]
                  exact .eval_Elet le e₁ _ (.Vint i) _ he₁ hbody
            · exact SelectOpproof.eval_mods_base ge sp e mem le e₁
                (.Eop (.Ointconst n₂) .Enil) (.Vint i) (.Vint n₂)
                (.Vint (I32.mods i n₂)) he₁
                (eval_intconst ge sp e mem le n₂)
                (by simp [Val.mods, hbad'])
        | none =>
            simp only [SelectDiv.modsimm, hp]
            split <;> rename_i hsize
            · exact SelectOpproof.eval_mods_base ge sp e mem le e₁
                (.Eop (.Ointconst n₂) .Enil) (.Vint i) (.Vint n₂)
                (.Vint (I32.mods i n₂)) he₁
                (eval_intconst ge sp e mem le n₂)
                (by simp [Val.mods, hbad'])
            · cases hparams : SelectDiv.divs_mul_params (I32.signed n₂) with
              | none =>
                  exact SelectOpproof.eval_mods_base ge sp e mem le e₁
                    (.Eop (.Ointconst n₂) .Enil) (.Vint i) (.Vint n₂)
                    (.Vint (I32.mods i n₂)) he₁
                    (eval_intconst ge sp e mem le n₂)
                    (by simp [Val.mods, hbad'])
              | some params =>
                  obtain ⟨p, multiplier⟩ := params
                  let quotient := I32.divs i n₂
                  have hquot : EvalExpr ge sp e mem (.Vint i :: le)
                      (SelectDiv.divs_mul p multiplier) (.Vint quotient) :=
                    eval_divs_mul ge sp e mem (.Vint i :: le) i n₂ p
                      multiplier hparams rfl
                  have hbody := eval_mod_from_div ge sp e mem (.Vint i :: le)
                    (SelectDiv.divs_mul p multiplier) n₂ i quotient hquot rfl
                  refine ⟨.Vint (I32.mods i n₂), ?_, .lessdef_refl _⟩
                  rw [I32.mods_divs]
                  exact .eval_Elet le e₁ _ (.Vint i) _ he₁ hbody
  | Vundef => simp only [Val.mods] at hmod; contradiction
  | Vlong i => simp only [Val.mods] at hmod; contradiction
  | Vfloat f => simp only [Val.mods] at hmod; contradiction
  | Vsingle f => simp only [Val.mods] at hmod; contradiction
  | Vptr b ofs => simp only [Val.mods] at hmod; contradiction

/-- `SelectDivproof.eval_mods`. -/
theorem eval_mods (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e mem le a x)
    (hb : EvalExpr ge sp e mem le b y)
    (hmod : Val.mods x y = some z) :
    ∃ v, EvalExpr ge sp e mem le (SelectDiv.mods a b) v ∧
      Val.lessdef z v := by
  cases hbconst : SelectDiv.is_intconst b with
  | none =>
      simp only [SelectDiv.mods, hbconst]
      exact SelectOpproof.eval_mods_base ge sp e mem le a b x y z ha hb hmod
  | some n₂ =>
      have hy := is_intconst_sound ge sp e mem le b y n₂ hbconst hb
      subst y
      cases haconst : SelectDiv.is_intconst a with
      | none =>
          simp only [SelectDiv.mods, hbconst, haconst]
          exact eval_modsimm ge sp e mem le a x n₂ z ha hmod
      | some n₁ =>
          have hx := is_intconst_sound ge sp e mem le a x n₁ haconst ha
          subst x
          simp only [SelectDiv.mods, hbconst, haconst]
          split <;> rename_i hzero
          · exact SelectOpproof.eval_mods_base ge sp e mem le a b
              (.Vint n₁) (.Vint n₂) z ha hb hmod
          · simp only [Val.mods] at hmod
            split at hmod
            · contradiction
            · cases hmod
              exact ⟨.Vint (I32.mods n₁ n₂),
                eval_intconst ge sp e mem le (I32.mods n₁ n₂),
                .lessdef_refl _⟩

omit [CompilerOptions] in
private theorem eval_longconst64 (le : Letenv) (n : Int64) :
    EvalExpr ge sp e mem le (SelectLong.longconst n) (.Vlong n) := by
  simpa only [SelectLong.longconst, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false] using
    (eval_op0 ge sp e mem le (.Olongconst n) (.Vlong n) rfl)

omit [CompilerOptions] in
private theorem is_longconst64_sound (le : Letenv) (a : Expr) (v : Val)
    (n : Int64) (hc : SelectLong.is_longconst a = some n)
    (ha : EvalExpr ge sp e mem le a v) : v = .Vlong n := by
  simp only [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false] at hc
  cases a with
  | Eop op args =>
      cases op <;> try contradiction
      rename_i n'
      cases args with
      | Enil =>
          have hn : n' = n := Option.some.inj hc
          subst n'
          obtain ⟨values, _hargs, hop⟩ :=
            eval_op_inv ge sp e mem le (.Olongconst n) .Enil v ha
          cases values with
          | nil =>
              change some (.Vlong n) = some v at hop
              exact (Option.some.inj hop).symm
          | cons head tail =>
              change none = some v at hop
              contradiction
      | Econs head tail => contradiction
  | _ => contradiction

variable [SplitLong.HelperFunctions]

omit [CompilerOptions] in
private theorem eval_divlu_base64 (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e mem le a x)
    (hb : EvalExpr ge sp e mem le b y)
    (hdiv : Val.divlu x y = some z) :
    ∃ v, EvalExpr ge sp e mem le (SelectLong.divlu_base a b) v ∧
      Val.lessdef z v := by
  refine ⟨z, ?_, .lessdef_refl _⟩
  simpa only [SelectLong.divlu_base, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false] using
    (eval_op2 ge sp e mem le .Odivlu a b x y z ha hb hdiv)

omit [CompilerOptions] in
private theorem eval_modlu_base64 (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e mem le a x)
    (hb : EvalExpr ge sp e mem le b y)
    (hmod : Val.modlu x y = some z) :
    ∃ v, EvalExpr ge sp e mem le (SelectLong.modlu_base a b) v ∧
      Val.lessdef z v := by
  refine ⟨z, ?_, .lessdef_refl _⟩
  simpa only [SelectLong.modlu_base, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false] using
    (eval_op2 ge sp e mem le .Omodlu a b x y z ha hb hmod)

omit [CompilerOptions] in
private theorem eval_divls_base64 (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e mem le a x)
    (hb : EvalExpr ge sp e mem le b y)
    (hdiv : Val.divls x y = some z) :
    ∃ v, EvalExpr ge sp e mem le (SelectLong.divls_base a b) v ∧
      Val.lessdef z v := by
  refine ⟨z, ?_, .lessdef_refl _⟩
  simpa only [SelectLong.divls_base, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false] using
    (eval_op2 ge sp e mem le .Odivl a b x y z ha hb hdiv)

omit [CompilerOptions] in
private theorem eval_modls_base64 (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e mem le a x)
    (hb : EvalExpr ge sp e mem le b y)
    (hmod : Val.modls x y = some z) :
    ∃ v, EvalExpr ge sp e mem le (SelectLong.modls_base a b) v ∧
      Val.lessdef z v := by
  refine ⟨z, ?_, .lessdef_refl _⟩
  simpa only [SelectLong.modls_base, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false] using
    (eval_op2 ge sp e mem le .Omodl a b x y z ha hb hmod)

omit [CompilerOptions] in
private theorem eval_shrluimm64 (le : Letenv) (a : Expr) (n : Int32)
    (x : Val) (ha : EvalExpr ge sp e mem le a x) :
    ∃ v, EvalExpr ge sp e mem le (SelectLong.shrluimm a n) v ∧
      Val.lessdef (Val.shrlu x (.Vint n)) v := by
  simp only [SelectLong.shrluimm, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  split <;> rename_i hzero
  · have hn : n = I32.zero := I32.same_if_eq n I32.zero hzero
    subst n
    refine ⟨x, ha, ?_⟩
    cases x <;> simp only [Val.shrlu] <;> try exact .lessdef_undef _
    case Vlong value =>
      simp only [show I32.ltu I32.zero I64.iwordsize' = true by decide,
        if_true, I64.shru'_zero]
      exact .lessdef_refl _
  · split <;> rename_i hout
    · have hn := eval_intconst ge sp e mem le n
      exact ⟨Val.shrlu x (.Vint n),
        eval_op2 ge sp e mem le .Oshrlu a
          (.Eop (.Ointconst n) .Enil) x (.Vint n)
          (Val.shrlu x (.Vint n)) ha hn rfl,
        .lessdef_refl _⟩
    · have hdefault : EvalExpr ge sp e mem le
          (.Eop (.Oshrluimm n) (.Econs a .Enil))
          (Val.shrlu x (.Vint n)) :=
        eval_op1 ge sp e mem le (.Oshrluimm n) a x
          (Val.shrlu x (.Vint n)) ha rfl
      split
      · rename_i n₁
        have hx := is_longconst64_sound ge sp e mem le
          (.Eop (.Olongconst n₁) .Enil) x n₁ (by
            simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
        subst x
        have hlt : I32.ltu n I64.iwordsize' = true := by
          cases h : I32.ltu n I64.iwordsize' <;> simp_all
        refine ⟨.Vlong (I64.shru' n₁ n),
          eval_longconst64 ge sp e mem le (I64.shru' n₁ n), ?_⟩
        simp only [Val.shrlu, hlt, if_true]
        exact .lessdef_refl _
      · rename_i n₁ t₁
        split <;> rename_i hsum
        · obtain ⟨values, hargs, hop⟩ := eval_op_inv ge sp e mem le
            (.Oshrluimm n₁) (.Econs t₁ .Enil) x ha
          cases hargs with
          | eval_Econs _ _ _ inner tailValues hinner htail =>
              cases htail
              change some (Val.shrlu inner (.Vint n₁)) = some x at hop
              have hx : x = Val.shrlu inner (.Vint n₁) :=
                (Option.some.inj hop).symm
              subst x
              let combined := Val.shrlu inner (.Vint (I32.add n n₁))
              have hcombined : EvalExpr ge sp e mem le
                  (.Eop (.Oshrluimm (I32.add n n₁)) (.Econs t₁ .Enil))
                  combined := eval_op1 ge sp e mem le
                    (.Oshrluimm (I32.add n n₁)) t₁ inner combined hinner rfl
              refine ⟨combined, hcombined, ?_⟩
              have hlt : I32.ltu n I64.iwordsize' = true := by
                cases h : I32.ltu n I64.iwordsize' <;> simp_all
              cases inner with
              | Vlong value =>
                  cases hlt₁ : I32.ltu n₁ I64.iwordsize'
                  · simp only [Val.shrlu, hlt₁]
                    exact .lessdef_undef _
                  · have hsum' :
                        I32.ltu (I32.add n₁ n) I64.iwordsize' = true := by
                      simpa only [I32.add_commut n₁ n] using hsum
                    simp only [combined, Val.shrlu, hlt₁, hlt, hsum,
                      if_true]
                    rw [I64.shru'_shru' value n₁ n hlt₁ hlt hsum']
                    rw [I32.add_commut n₁ n]
                    exact .lessdef_refl _
              | Vundef => exact .lessdef_undef _
              | Vint value => exact .lessdef_undef _
              | Vfloat value => exact .lessdef_undef _
              | Vsingle value => exact .lessdef_undef _
              | Vptr b ofs => exact .lessdef_undef _
        · exact ⟨Val.shrlu x (.Vint n), hdefault, .lessdef_refl _⟩
      · exact ⟨Val.shrlu x (.Vint n), hdefault, .lessdef_refl _⟩

omit [CompilerOptions] in
private theorem eval_shrlimm64 (le : Letenv) (a : Expr) (n : Int32)
    (x : Val) (ha : EvalExpr ge sp e mem le a x) :
    ∃ v, EvalExpr ge sp e mem le (SelectLong.shrlimm a n) v ∧
      Val.lessdef (Val.shrl x (.Vint n)) v := by
  simp only [SelectLong.shrlimm, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  split <;> rename_i hzero
  · have hn : n = I32.zero := I32.same_if_eq n I32.zero hzero
    subst n
    refine ⟨x, ha, ?_⟩
    cases x <;> simp only [Val.shrl] <;> try exact .lessdef_undef _
    case Vlong value =>
      simp only [show I32.ltu I32.zero I64.iwordsize' = true by decide,
        if_true, I64.shr'_zero]
      exact .lessdef_refl _
  · split <;> rename_i hout
    · have hn := eval_intconst ge sp e mem le n
      exact ⟨Val.shrl x (.Vint n),
        eval_op2 ge sp e mem le .Oshrl a
          (.Eop (.Ointconst n) .Enil) x (.Vint n)
          (Val.shrl x (.Vint n)) ha hn rfl,
        .lessdef_refl _⟩
    · have hdefault : EvalExpr ge sp e mem le
          (.Eop (.Oshrlimm n) (.Econs a .Enil))
          (Val.shrl x (.Vint n)) :=
        eval_op1 ge sp e mem le (.Oshrlimm n) a x
          (Val.shrl x (.Vint n)) ha rfl
      split
      · rename_i n₁
        have hx := is_longconst64_sound ge sp e mem le
          (.Eop (.Olongconst n₁) .Enil) x n₁ (by
            simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
        subst x
        have hlt : I32.ltu n I64.iwordsize' = true := by
          cases h : I32.ltu n I64.iwordsize' <;> simp_all
        refine ⟨.Vlong (I64.shr' n₁ n),
          eval_longconst64 ge sp e mem le (I64.shr' n₁ n), ?_⟩
        simp only [Val.shrl, hlt, if_true]
        exact .lessdef_refl _
      · rename_i n₁ t₁
        split <;> rename_i hsum
        · obtain ⟨values, hargs, hop⟩ := eval_op_inv ge sp e mem le
            (.Oshrlimm n₁) (.Econs t₁ .Enil) x ha
          cases hargs with
          | eval_Econs _ _ _ inner tailValues hinner htail =>
              cases htail
              change some (Val.shrl inner (.Vint n₁)) = some x at hop
              have hx : x = Val.shrl inner (.Vint n₁) :=
                (Option.some.inj hop).symm
              subst x
              let combined := Val.shrl inner (.Vint (I32.add n n₁))
              have hcombined : EvalExpr ge sp e mem le
                  (.Eop (.Oshrlimm (I32.add n n₁)) (.Econs t₁ .Enil))
                  combined := eval_op1 ge sp e mem le
                    (.Oshrlimm (I32.add n n₁)) t₁ inner combined hinner rfl
              refine ⟨combined, hcombined, ?_⟩
              have hlt : I32.ltu n I64.iwordsize' = true := by
                cases h : I32.ltu n I64.iwordsize' <;> simp_all
              cases inner with
              | Vlong value =>
                  cases hlt₁ : I32.ltu n₁ I64.iwordsize'
                  · simp only [Val.shrl, hlt₁]
                    exact .lessdef_undef _
                  · have hsum' :
                        I32.ltu (I32.add n₁ n) I64.iwordsize' = true := by
                      simpa only [I32.add_commut n₁ n] using hsum
                    simp only [combined, Val.shrl, hlt₁, hlt, hsum,
                      if_true]
                    rw [I64.shr'_shr' value n₁ n hlt₁ hlt hsum']
                    rw [I32.add_commut n₁ n]
                    exact .lessdef_refl _
              | Vundef => exact .lessdef_undef _
              | Vint value => exact .lessdef_undef _
              | Vfloat value => exact .lessdef_undef _
              | Vsingle value => exact .lessdef_undef _
              | Vptr b ofs => exact .lessdef_undef _
        · exact ⟨Val.shrl x (.Vint n), hdefault, .lessdef_refl _⟩
      · exact ⟨Val.shrl x (.Vint n), hdefault, .lessdef_refl _⟩

omit [CompilerOptions] in
private theorem eval_shrxlimm64 (le : Letenv) (a : Expr) (n : Int32)
    (x z : Val) (ha : EvalExpr ge sp e mem le a x)
    (hshift : Val.shrxl x (.Vint n) = some z) :
    ∃ v, EvalExpr ge sp e mem le (SelectLong.shrxlimm a n) v ∧
      Val.lessdef z v := by
  simp only [SelectLong.shrxlimm, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  split <;> rename_i hzero
  · have hn : n = I32.zero := I32.same_if_eq n I32.zero hzero
    subst n
    cases x with
    | Vlong value =>
        simp only [Val.shrxl,
          show I32.ltu I32.zero (I32.repr 63) = true by decide,
          if_true, I64.shrx'_zero] at hshift
        cases hshift
        exact ⟨.Vlong value, ha, .lessdef_refl _⟩
    | Vundef => simp only [Val.shrxl] at hshift; contradiction
    | Vint value => simp only [Val.shrxl] at hshift; contradiction
    | Vfloat value => simp only [Val.shrxl] at hshift; contradiction
    | Vsingle value => simp only [Val.shrxl] at hshift; contradiction
    | Vptr b ofs => simp only [Val.shrxl] at hshift; contradiction
  · exact ⟨z,
      eval_op1 ge sp e mem le (.Oshrxlimm n) a x z ha hshift,
      .lessdef_refl _⟩

omit [CompilerOptions] in
private theorem eval_mullhu64 (le : Letenv) (a : Expr) (n : Int64)
    (x : Val) (ha : EvalExpr ge sp e mem le a x) :
    ∃ v, EvalExpr ge sp e mem le (SelectLong.mullhu a n) v ∧
      Val.lessdef (Val.mullhu x (.Vlong n)) v := by
  refine ⟨Val.mullhu x (.Vlong n), ?_, .lessdef_refl _⟩
  simpa only [SelectLong.mullhu, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false, SelectLong.longconst] using
    (eval_op2 ge sp e mem le .Omullhu a
      (.Eop (.Olongconst n) .Enil) x (.Vlong n)
      (Val.mullhu x (.Vlong n)) ha (eval_longconst64 ge sp e mem le n) rfl)

omit [CompilerOptions] in
private theorem eval_mullhs64 (le : Letenv) (a : Expr) (n : Int64)
    (x : Val) (ha : EvalExpr ge sp e mem le a x) :
    ∃ v, EvalExpr ge sp e mem le (SelectLong.mullhs a n) v ∧
      Val.lessdef (Val.mullhs x (.Vlong n)) v := by
  refine ⟨Val.mullhs x (.Vlong n), ?_, .lessdef_refl _⟩
  simpa only [SelectLong.mullhs, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false, SelectLong.longconst] using
    (eval_op2 ge sp e mem le .Omullhs a
      (.Eop (.Olongconst n) .Enil) x (.Vlong n)
      (Val.mullhs x (.Vlong n)) ha (eval_longconst64 ge sp e mem le n) rfl)

omit [ExternalCalls] [CompilerOptions] [SplitLong.HelperFunctions] in
private theorem i64_ltu_repr_wordsize (p : Int) (hp : 0 ≤ p ∧ p < 64) :
    I32.ltu (I32.repr p) I64.iwordsize' = true := by
  have hpU : I32.unsigned (I32.repr p) = p :=
    I32.unsigned_repr p hp.1 (by
      simp only [I32.max_unsigned]
      omega)
  have hpNat : (I32.repr p).toNat = p.toNat := by
    change ((I32.repr p).toNat : Int) = p at hpU
    omega
  simp only [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq]
  rw [hpNat, show I64.iwordsize'.toNat = 64 by decide]
  omega

omit [CompilerOptions] in
/-- `SelectDivproof.eval_divlu_mull`. -/
theorem eval_divlu_mull (le : Letenv) (x y : Int64) (p multiplier : Int)
    (hparams : SelectDiv.divlu_mul_params (I64.unsigned y) =
      some (p, multiplier))
    (hle : le[0]? = some (.Vlong x)) :
    EvalExpr ge sp e mem le (SelectDiv.divlu_mull p multiplier)
      (.Vlong (I64.divu x y)) := by
  obtain ⟨hp, hresult⟩ := divlu_mul_shift x y multiplier p hparams
  have hx : EvalExpr ge sp e mem le (.Eletvar 0) (.Vlong x) :=
    .eval_Eletvar le 0 (.Vlong x) hle
  obtain ⟨high, hhigh, lhigh⟩ :=
    eval_mullhu64 ge sp e mem le (.Eletvar 0) (I64.repr multiplier)
      (.Vlong x) hx
  change Val.lessdef
    (.Vlong (I64.mulhu x (I64.repr multiplier))) high at lhigh
  cases lhigh with
  | lessdef_refl _ =>
      obtain ⟨shifted, hshifted, lshifted⟩ :=
        eval_shrluimm64 ge sp e mem le
          (SelectLong.mullhu (.Eletvar 0) (I64.repr multiplier))
          (I32.repr p) (.Vlong (I64.mulhu x (I64.repr multiplier))) hhigh
      have hlt := i64_ltu_repr_wordsize p hp
      change Val.lessdef
        (Val.shrlu (.Vlong (I64.mulhu x (I64.repr multiplier)))
          (.Vint (I32.repr p))) shifted at lshifted
      simp only [Val.shrlu, hlt, if_true] at lshifted
      cases lshifted with
      | lessdef_refl _ =>
          simpa only [SelectDiv.divlu_mull, hresult] using hshifted

/-- `SelectDivproof.eval_divlu`. -/
theorem eval_divlu (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e mem le a x)
    (hb : EvalExpr ge sp e mem le b y)
    (hdiv : Val.divlu x y = some z) :
    ∃ v, EvalExpr ge sp e mem le (SelectDiv.divlu a b) v ∧
      Val.lessdef z v := by
  cases hbconst : SelectLong.is_longconst b with
  | none =>
      simp only [SelectDiv.divlu, hbconst]
      exact eval_divlu_base64 ge sp e mem le a b x y z ha hb hdiv
  | some n₂ =>
      have hy := is_longconst64_sound ge sp e mem le b y n₂ hbconst hb
      subst y
      cases haconst : SelectLong.is_longconst a with
      | some n₁ =>
          have hx := is_longconst64_sound ge sp e mem le a x n₁ haconst ha
          subst x
          simp only [SelectDiv.divlu, hbconst, haconst]
          simp only [Val.divlu] at hdiv
          split at hdiv
          · contradiction
          · cases hdiv
            exact ⟨.Vlong (I64.divu n₁ n₂),
              eval_longconst64 ge sp e mem le (I64.divu n₁ n₂),
              .lessdef_refl _⟩
      | none =>
          simp only [SelectDiv.divlu, hbconst, haconst]
          cases hp : I64.is_power2' n₂ with
          | some shift =>
              simp only
              obtain ⟨v, hv, lv⟩ :=
                eval_shrluimm64 ge sp e mem le a shift x ha
              have hsem : Val.shrlu x (.Vint shift) = z :=
                Val.divlu_pow2 x n₂ shift z hp hdiv
              exact ⟨v, hv, hsem ▸ lv⟩
          | none =>
              simp only
              split <;> rename_i hsize
              · exact eval_divlu_base64 ge sp e mem le a b x (.Vlong n₂)
                  z ha hb hdiv
              · cases hparams : SelectDiv.divlu_mul_params (I64.unsigned n₂) with
                | none =>
                    exact eval_divlu_base64 ge sp e mem le a b x (.Vlong n₂)
                      z ha hb hdiv
                | some params =>
                    obtain ⟨p, multiplier⟩ := params
                    cases x with
                    | Vlong i =>
                        simp only [Val.divlu] at hdiv
                        split at hdiv
                        · contradiction
                        · cases hdiv
                          refine ⟨.Vlong (I64.divu i n₂), ?_, .lessdef_refl _⟩
                          exact .eval_Elet le a
                            (SelectDiv.divlu_mull p multiplier) (.Vlong i)
                            (.Vlong (I64.divu i n₂)) ha
                            (eval_divlu_mull ge sp e mem (.Vlong i :: le)
                              i n₂ p multiplier hparams rfl)
                    | Vundef => simp only [Val.divlu] at hdiv; contradiction
                    | Vint i => simp only [Val.divlu] at hdiv; contradiction
                    | Vfloat f => simp only [Val.divlu] at hdiv; contradiction
                    | Vsingle f => simp only [Val.divlu] at hdiv; contradiction
                    | Vptr block ofs => simp only [Val.divlu] at hdiv; contradiction

omit [CompilerOptions] [SplitLong.HelperFunctions] in
private theorem eval_andlimm64 (le : Letenv) (n : Int64) (a : Expr)
    (x : Val) (ha : EvalExpr ge sp e mem le a x) :
    ∃ v, EvalExpr ge sp e mem le (SelectLong.andlimm n a) v ∧
      Val.lessdef (Val.andl x (.Vlong n)) v := by
  simp only [SelectLong.andlimm]
  split <;> rename_i hzero
  · have hn : n = I64.zero := I64.same_if_eq n I64.zero hzero
    subst n
    refine ⟨.Vlong I64.zero, eval_longconst64 ge sp e mem le I64.zero, ?_⟩
    cases x <;> simp only [Val.andl] <;> try exact .lessdef_undef _
    case Vlong value =>
      change Val.lessdef (.Vlong (value &&& 0#64)) (.Vlong 0#64)
      rw [BitVec.and_zero]
      exact .lessdef_refl _
  · split <;> rename_i hone
    · have hn : n = I64.mone := I64.same_if_eq n I64.mone hone
      subst n
      refine ⟨x, ha, ?_⟩
      cases x <;> simp only [Val.andl] <;> try exact .lessdef_undef _
      case Vlong value =>
        change Val.lessdef (.Vlong (value &&& BitVec.allOnes 64)) (.Vlong value)
        rw [BitVec.and_allOnes]
        exact .lessdef_refl _
    · have hdefault : EvalExpr ge sp e mem le
          (.Eop (.Oandlimm n) (.Econs a .Enil))
          (Val.andl x (.Vlong n)) :=
        eval_op1 ge sp e mem le (.Oandlimm n) a x
          (Val.andl x (.Vlong n)) ha rfl
      split
      · rename_i n₂
        have hx := is_longconst64_sound ge sp e mem le
          (.Eop (.Olongconst n₂) .Enil) x n₂ (by
            simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
        subst x
        refine ⟨.Vlong (I64.and n n₂),
          eval_longconst64 ge sp e mem le (I64.and n n₂), ?_⟩
        simp only [Val.andl]
        change Val.lessdef (.Vlong (n₂ &&& n)) (.Vlong (n &&& n₂))
        rw [BitVec.and_comm]
        exact .lessdef_refl _
      · rename_i n₂ t₂
        obtain ⟨values, hargs, hop⟩ := eval_op_inv ge sp e mem le
          (.Oandlimm n₂) (.Econs t₂ .Enil) x ha
        cases hargs with
        | eval_Econs _ _ _ inner tailValues hinner htail =>
            cases htail
            change some (Val.andl inner (.Vlong n₂)) = some x at hop
            have hx : x = Val.andl inner (.Vlong n₂) :=
              (Option.some.inj hop).symm
            subst x
            let combined := Val.andl inner (.Vlong (I64.and n n₂))
            have hcombined : EvalExpr ge sp e mem le
                (.Eop (.Oandlimm (I64.and n n₂)) (.Econs t₂ .Enil))
                combined := eval_op1 ge sp e mem le
                  (.Oandlimm (I64.and n n₂)) t₂ inner combined hinner rfl
            refine ⟨combined, hcombined, ?_⟩
            rw [Val.andl_assoc]
            have hc : Val.andl (.Vlong n₂) (.Vlong n) =
                .Vlong (I64.and n n₂) := by
              simp only [Val.andl]
              exact congrArg Val.Vlong (BitVec.and_comm n₂ n)
            rw [hc]
            exact .lessdef_refl _
      · exact ⟨Val.andl x (.Vlong n), hdefault, .lessdef_refl _⟩

omit [CompilerOptions] [SplitLong.HelperFunctions] in
private theorem eval_andl64 (le : Letenv) (a b : Expr) (x y : Val)
    (ha : EvalExpr ge sp e mem le a x)
    (hb : EvalExpr ge sp e mem le b y) :
    ∃ v, EvalExpr ge sp e mem le (SelectLong.andl a b) v ∧
      Val.lessdef (Val.andl x y) v := by
  simp only [SelectLong.andl, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  have hdefault : EvalExpr ge sp e mem le
      (.Eop .Oandl (.Econs a (.Econs b .Enil))) (Val.andl x y) :=
    eval_op2 ge sp e mem le .Oandl a b x y (Val.andl x y) ha hb rfl
  split
  · rename_i e₁ e₂ n₁
    have hx := is_longconst64_sound ge sp e mem le
      (.Eop (.Olongconst n₁) .Enil) x n₁ (by
        simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
    subst x
    obtain ⟨v, hv, lv⟩ := eval_andlimm64 ge sp e mem le n₁ b y hb
    rw [Val.andl_commut]
    exact ⟨v, hv, lv⟩
  · rename_i e₁ e₂ n₂ hnot
    have hy := is_longconst64_sound ge sp e mem le
      (.Eop (.Olongconst n₂) .Enil) y n₂ (by
        simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) hb
    subst y
    exact eval_andlimm64 ge sp e mem le n₂ a x ha
  · exact ⟨Val.andl x y, hdefault, .lessdef_refl _⟩

omit [CompilerOptions] [SplitLong.HelperFunctions] in
private theorem eval_addlimm64 (le : Letenv) (n : Int64) (a : Expr)
    (x : Val) (ha : EvalExpr ge sp e mem le a x) :
    ∃ v, EvalExpr ge sp e mem le (SelectLong.addlimm n a) v ∧
      Val.lessdef (Val.addl x (.Vlong n)) v := by
  simp only [SelectLong.addlimm]
  split <;> rename_i hzero
  · have hn : n = I64.zero := I64.same_if_eq n I64.zero hzero
    subst n
    refine ⟨x, ha, ?_⟩
    cases x with
    | Vlong value =>
        simp only [Val.addl, I64.add_zero]
        exact .lessdef_refl _
    | Vptr b ofs =>
        simp only [Val.addl, Archi.ptr64, if_true,
          POfs.of_int64_eq]
        change Val.lessdef (.Vptr b (POfs.add ofs POfs.zero)) (.Vptr b ofs)
        rw [POfs.add_zero]
        exact .lessdef_refl _
    | Vundef => exact .lessdef_undef _
    | Vint value => exact .lessdef_undef _
    | Vfloat value => exact .lessdef_undef _
    | Vsingle value => exact .lessdef_undef _
  · split
    · rename_i n₂
      have hx := is_longconst64_sound ge sp e mem le
        (.Eop (.Olongconst n₂) .Enil) x n₂ (by
          simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
      subst x
      refine ⟨.Vlong (I64.add n n₂),
        eval_longconst64 ge sp e mem le (I64.add n n₂), ?_⟩
      simp only [Val.addl, I64.add]
      rw [BitVec.add_comm]
      exact .lessdef_refl _
    · rename_i addr args
      obtain ⟨values, hargs, hop⟩ := eval_op_inv ge sp e mem le
        (.Oleal addr) args x ha
      change eval_addressing64 ge sp addr values = some x at hop
      have hoff := eval_offset_addressing_total_64 ge sp addr values
        (I64.signed n) x hop
      rw [I64.repr_signed] at hoff
      refine ⟨Val.addl x (.Vlong n), ?_, .lessdef_refl _⟩
      exact .eval_Eop le (.Oleal (offset_addressing_total addr (I64.signed n)))
        args values (Val.addl x (.Vlong n)) hargs hoff
    · refine ⟨Val.addl x (.Vlong n), ?_, .lessdef_refl _⟩
      apply eval_op1 ge sp e mem le (.Oleal (.Aindexed (I64.signed n)))
        a x (Val.addl x (.Vlong n)) ha
      change some (Val.addl x (.Vlong (I64.repr (I64.signed n)))) =
        some (Val.addl x (.Vlong n))
      rw [I64.repr_signed]

omit [CompilerOptions] [SplitLong.HelperFunctions] in
private theorem eval_oleal1_inv (le : Letenv) (addr : Addressing)
    (a : Expr) (x : Val)
    (ha : EvalExpr ge sp e mem le (.Eop (.Oleal addr) (.Econs a .Enil)) x) :
    ∃ v, EvalExpr ge sp e mem le a v ∧
      eval_addressing64 ge sp addr [v] = some x := by
  obtain ⟨values, hargs, hop⟩ := eval_op_inv ge sp e mem le
    (.Oleal addr) (.Econs a .Enil) x ha
  cases hargs with
  | eval_Econs _ _ _ v tailValues hv htail =>
      cases htail
      exact ⟨v, hv, hop⟩

omit [ExternalCalls] [CompilerOptions] [SplitLong.HelperFunctions] in
private theorem addl_zero_lessdef (x y : Val) :
    Val.lessdef (Val.addl x y)
      (Val.addl (Val.addl x y) (.Vlong (I64.repr 0))) := by
  generalize _hv : Val.addl x y = v
  cases v with
  | Vlong n =>
      simp only [Val.addl, show I64.repr 0 = I64.zero by rfl,
        I64.add_zero]
      exact .lessdef_refl _
  | Vptr b ofs =>
      simp only [Val.addl, Archi.ptr64, if_true,
        POfs.of_int64_eq]
      change Val.lessdef (.Vptr b ofs) (.Vptr b (POfs.add ofs POfs.zero))
      rw [POfs.add_zero]
      exact .lessdef_refl _
  | Vundef => exact .lessdef_undef _
  | Vint n => cases x <;> cases y <;> simp [Val.addl, Archi.ptr64] at _hv
  | Vfloat f => cases x <;> cases y <;> simp [Val.addl, Archi.ptr64] at _hv
  | Vsingle f => cases x <;> cases y <;> simp [Val.addl, Archi.ptr64] at _hv

omit [CompilerOptions] [SplitLong.HelperFunctions] in
private theorem eval_addl64 (le : Letenv) (a b : Expr) (x y : Val)
    (ha : EvalExpr ge sp e mem le a x)
    (hb : EvalExpr ge sp e mem le b y) :
    ∃ v, EvalExpr ge sp e mem le (SelectLong.addl a b) v ∧
      Val.lessdef (Val.addl x y) v := by
  simp only [SelectLong.addl, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  let fallback := Val.addl (Val.addl x y) (.Vlong (I64.repr 0))
  have hfallback : EvalExpr ge sp e mem le
      (.Eop (.Oleal (.Aindexed2 0)) (.Econs a (.Econs b .Enil))) fallback :=
    eval_op2 ge sp e mem le (.Oleal (.Aindexed2 0)) a b x y fallback ha hb rfl
  split
  · rename_i e₁ e₂ n₁
    have hx := is_longconst64_sound ge sp e mem le
      (.Eop (.Olongconst n₁) .Enil) x n₁ (by
        simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
    subst x
    obtain ⟨v, hv, lv⟩ := eval_addlimm64 ge sp e mem le n₁ b y hb
    rw [Val.addl_commut]
    exact ⟨v, hv, lv⟩
  · rename_i e₁ e₂ n₂ hnot
    have hy := is_longconst64_sound ge sp e mem le
      (.Eop (.Olongconst n₂) .Enil) y n₂ (by
        simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) hb
    subst y
    exact eval_addlimm64 ge sp e mem le n₂ a x ha
  · rename_i e₁ e₂ n₁ t₁ n₂ t₂
    obtain ⟨v₁, ht₁, hx⟩ := eval_oleal1_inv ge sp e mem le
      (.Aindexed n₁) t₁ x ha
    obtain ⟨v₂, ht₂, hy⟩ := eval_oleal1_inv ge sp e mem le
      (.Aindexed n₂) t₂ y hb
    change some (Val.addl v₁ (.Vlong (I64.repr n₁))) = some x at hx
    change some (Val.addl v₂ (.Vlong (I64.repr n₂))) = some y at hy
    have hx' := (Option.some.inj hx).symm
    have hy' := (Option.some.inj hy).symm
    subst x
    subst y
    let result := Val.addl (Val.addl v₁ v₂) (.Vlong (I64.repr (n₁ + n₂)))
    refine ⟨result,
      eval_op2 ge sp e mem le (.Oleal (.Aindexed2 (n₁ + n₂)))
        t₁ t₂ v₁ v₂ result ht₁ ht₂ rfl, ?_⟩
    have hrepr : I64.repr (n₁ + n₂) =
        I64.add (I64.repr n₁) (I64.repr n₂) := by
      unfold I64.repr I64.add
      exact BitVec.ofInt_add (n := 64) n₁ n₂
    dsimp only [result]
    rw [hrepr, Val.addl_permut_4]
    exact .lessdef_refl _
  · rename_i e₁ e₂ n₁ t₁ scale n₂ t₂
    obtain ⟨v₁, ht₁, hx⟩ := eval_oleal1_inv ge sp e mem le
      (.Aindexed n₁) t₁ x ha
    obtain ⟨v₂, ht₂, hy⟩ := eval_oleal1_inv ge sp e mem le
      (.Ascaled scale n₂) t₂ y hb
    change some (Val.addl v₁ (.Vlong (I64.repr n₁))) = some x at hx
    change some (Val.addl (Val.mull v₂ (.Vlong (I64.repr scale)))
      (.Vlong (I64.repr n₂))) = some y at hy
    have hx' := (Option.some.inj hx).symm
    have hy' := (Option.some.inj hy).symm
    subst x
    subst y
    let result := Val.addl v₁
      (Val.addl (Val.mull v₂ (.Vlong (I64.repr scale)))
        (.Vlong (I64.repr (n₁ + n₂))))
    refine ⟨result,
      eval_op2 ge sp e mem le
        (.Oleal (.Aindexed2scaled scale (n₁ + n₂)))
        t₁ t₂ v₁ v₂ result ht₁ ht₂ rfl, ?_⟩
    have hc : (.Vlong (I64.repr (n₁ + n₂)) : Val) =
        Val.addl (.Vlong (I64.repr n₁)) (.Vlong (I64.repr n₂)) := by
      apply congrArg Val.Vlong
      unfold I64.repr I64.add
      exact BitVec.ofInt_add (n := 64) n₁ n₂
    dsimp only [result]
    rw [hc]
    apply Val.lessdef_same
    rw [Val.addl_assoc]
    exact congrArg (Val.addl v₁)
      (Val.addl_permut (.Vlong (I64.repr n₁))
        (Val.mull v₂ (.Vlong (I64.repr scale))) (.Vlong (I64.repr n₂)))
  · rename_i e₁ e₂ scale n₁ t₁ n₂ t₂
    obtain ⟨v₁, ht₁, hx⟩ := eval_oleal1_inv ge sp e mem le
      (.Ascaled scale n₁) t₁ x ha
    obtain ⟨v₂, ht₂, hy⟩ := eval_oleal1_inv ge sp e mem le
      (.Aindexed n₂) t₂ y hb
    change some (Val.addl (Val.mull v₁ (.Vlong (I64.repr scale)))
      (.Vlong (I64.repr n₁))) = some x at hx
    change some (Val.addl v₂ (.Vlong (I64.repr n₂))) = some y at hy
    have hx' := (Option.some.inj hx).symm
    have hy' := (Option.some.inj hy).symm
    subst x
    subst y
    let result := Val.addl v₂
      (Val.addl (Val.mull v₁ (.Vlong (I64.repr scale)))
        (.Vlong (I64.repr (n₁ + n₂))))
    refine ⟨result,
      eval_op2 ge sp e mem le
        (.Oleal (.Aindexed2scaled scale (n₁ + n₂)))
        t₂ t₁ v₂ v₁ result ht₂ ht₁ rfl, ?_⟩
    have hc : (.Vlong (I64.repr (n₁ + n₂)) : Val) =
        Val.addl (.Vlong (I64.repr n₁)) (.Vlong (I64.repr n₂)) := by
      apply congrArg Val.Vlong
      unfold I64.repr I64.add
      exact BitVec.ofInt_add (n := 64) n₁ n₂
    dsimp only [result]
    rw [hc]
    apply Val.lessdef_same
    let product := Val.mull v₁ (.Vlong (I64.repr scale))
    let c₁ : Val := .Vlong (I64.repr n₁)
    let c₂ : Val := .Vlong (I64.repr n₂)
    calc
      Val.addl (Val.addl product c₁) (Val.addl v₂ c₂) =
          Val.addl (Val.addl product v₂) (Val.addl c₁ c₂) :=
        Val.addl_permut_4 product c₁ v₂ c₂
      _ = Val.addl product (Val.addl v₂ (Val.addl c₁ c₂)) :=
        Val.addl_assoc product v₂ (Val.addl c₁ c₂)
      _ = Val.addl v₂ (Val.addl product (Val.addl c₁ c₂)) :=
        Val.addl_permut product v₂ (Val.addl c₁ c₂)
  · rename_i e₁ e₂ scale n t₁ hnotConst hnotIndex
    obtain ⟨v₁, ht₁, hx⟩ := eval_oleal1_inv ge sp e mem le
      (.Ascaled scale n) t₁ x ha
    change some (Val.addl (Val.mull v₁ (.Vlong (I64.repr scale)))
      (.Vlong (I64.repr n))) = some x at hx
    have hx' := (Option.some.inj hx).symm
    subst x
    let result := Val.addl y
      (Val.addl (Val.mull v₁ (.Vlong (I64.repr scale)))
        (.Vlong (I64.repr n)))
    refine ⟨result,
      eval_op2 ge sp e mem le (.Oleal (.Aindexed2scaled scale n))
        b t₁ y v₁ result hb ht₁ rfl, ?_⟩
    dsimp only [result]
    rw [Val.addl_commut]
    exact .lessdef_refl _
  · rename_i e₁ e₂ scale n t₂ hnotConst hnotIndex hnotScaled
    obtain ⟨v₂, ht₂, hy⟩ := eval_oleal1_inv ge sp e mem le
      (.Ascaled scale n) t₂ y hb
    change some (Val.addl (Val.mull v₂ (.Vlong (I64.repr scale)))
      (.Vlong (I64.repr n))) = some y at hy
    have hy' := (Option.some.inj hy).symm
    subst y
    let result := Val.addl x
      (Val.addl (Val.mull v₂ (.Vlong (I64.repr scale)))
        (.Vlong (I64.repr n)))
    exact ⟨result,
      eval_op2 ge sp e mem le (.Oleal (.Aindexed2scaled scale n))
        a t₂ x v₂ result ha ht₂ rfl, .lessdef_refl _⟩
  · rename_i e₁ e₂ n t₁ hnotConst hnotIndex hnotScaled
    obtain ⟨v₁, ht₁, hx⟩ := eval_oleal1_inv ge sp e mem le
      (.Aindexed n) t₁ x ha
    change some (Val.addl v₁ (.Vlong (I64.repr n))) = some x at hx
    have hx' := (Option.some.inj hx).symm
    subst x
    let result := Val.addl (Val.addl v₁ y) (.Vlong (I64.repr n))
    refine ⟨result,
      eval_op2 ge sp e mem le (.Oleal (.Aindexed2 n))
        t₁ b v₁ y result ht₁ hb rfl, ?_⟩
    dsimp only [result]
    rw [Val.addl_assoc, Val.addl_commut (.Vlong (I64.repr n)) y,
      ← Val.addl_assoc]
    exact .lessdef_refl _
  · rename_i e₁ e₂ n t₂ hnotConst hnotIndex hnotScaled
    obtain ⟨v₂, ht₂, hy⟩ := eval_oleal1_inv ge sp e mem le
      (.Aindexed n) t₂ y hb
    change some (Val.addl v₂ (.Vlong (I64.repr n))) = some y at hy
    have hy' := (Option.some.inj hy).symm
    subst y
    let result := Val.addl (Val.addl x v₂) (.Vlong (I64.repr n))
    refine ⟨result,
      eval_op2 ge sp e mem le (.Oleal (.Aindexed2 n))
        a t₂ x v₂ result ha ht₂ rfl, ?_⟩
    dsimp only [result]
    rw [Val.addl_assoc]
    exact .lessdef_refl _
  all_goals try exact ⟨fallback, hfallback, addl_zero_lessdef x y⟩

omit [CompilerOptions] in
private theorem eval_shllimm64 (le : Letenv) (a : Expr) (n : Int32)
    (x : Val) (ha : EvalExpr ge sp e mem le a x) :
    ∃ v, EvalExpr ge sp e mem le (SelectLong.shllimm a n) v ∧
      Val.lessdef (Val.shll x (.Vint n)) v := by
  simp only [SelectLong.shllimm, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  split <;> rename_i hzero
  · have hn : n = I32.zero := I32.same_if_eq n I32.zero hzero
    subst n
    refine ⟨x, ha, ?_⟩
    cases x <;> simp only [Val.shll] <;> try exact .lessdef_undef _
    case Vlong value =>
      simp only [show I32.ltu I32.zero I64.iwordsize' = true by decide,
        if_true, I64.shl'_zero]
      exact .lessdef_refl _
  · split <;> rename_i hout
    · have hn := eval_intconst ge sp e mem le n
      exact ⟨Val.shll x (.Vint n),
        eval_op2 ge sp e mem le .Oshll a
          (.Eop (.Ointconst n) .Enil) x (.Vint n)
          (Val.shll x (.Vint n)) ha hn rfl,
        .lessdef_refl _⟩
    · have hdefault : EvalExpr ge sp e mem le
          (.Eop (.Oshllimm n) (.Econs a .Enil))
          (Val.shll x (.Vint n)) :=
        eval_op1 ge sp e mem le (.Oshllimm n) a x
          (Val.shll x (.Vint n)) ha rfl
      split
      · rename_i n₁
        have hx := is_longconst64_sound ge sp e mem le
          (.Eop (.Olongconst n₁) .Enil) x n₁ (by
            simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
        subst x
        have hlt : I32.ltu n I64.iwordsize' = true := by
          cases h : I32.ltu n I64.iwordsize' <;> simp_all
        refine ⟨.Vlong (I64.shl' n₁ n),
          eval_longconst64 ge sp e mem le (I64.shl' n₁ n), ?_⟩
        simp only [Val.shll, hlt, if_true]
        exact .lessdef_refl _
      · rename_i n₁ t₁
        split <;> rename_i hsum
        · obtain ⟨values, hargs, hop⟩ := eval_op_inv ge sp e mem le
            (.Oshllimm n₁) (.Econs t₁ .Enil) x ha
          cases hargs with
          | eval_Econs _ _ _ inner tailValues hinner htail =>
              cases htail
              change some (Val.shll inner (.Vint n₁)) = some x at hop
              have hx : x = Val.shll inner (.Vint n₁) :=
                (Option.some.inj hop).symm
              subst x
              let combined := Val.shll inner (.Vint (I32.add n n₁))
              have hcombined : EvalExpr ge sp e mem le
                  (.Eop (.Oshllimm (I32.add n n₁)) (.Econs t₁ .Enil))
                  combined := eval_op1 ge sp e mem le
                    (.Oshllimm (I32.add n n₁)) t₁ inner combined hinner rfl
              refine ⟨combined, hcombined, ?_⟩
              have hlt : I32.ltu n I64.iwordsize' = true := by
                cases h : I32.ltu n I64.iwordsize' <;> simp_all
              cases inner with
              | Vlong value =>
                  cases hlt₁ : I32.ltu n₁ I64.iwordsize'
                  · simp only [Val.shll, hlt₁]
                    exact .lessdef_undef _
                  · have hsum' :
                        I32.ltu (I32.add n₁ n) I64.iwordsize' = true := by
                      simpa only [I32.add_commut n₁ n] using hsum
                    simp only [combined, Val.shll, hlt₁, hlt, hsum,
                      if_true]
                    rw [I64.shl'_shl' value n₁ n hlt₁ hlt hsum']
                    rw [I32.add_commut n₁ n]
                    exact .lessdef_refl _
              | Vundef => exact .lessdef_undef _
              | Vint value => exact .lessdef_undef _
              | Vfloat value => exact .lessdef_undef _
              | Vsingle value => exact .lessdef_undef _
              | Vptr b ofs => exact .lessdef_undef _
        · exact ⟨Val.shll x (.Vint n), hdefault, .lessdef_refl _⟩
      · rename_i e₁ n₁ t₁
        split <;> rename_i hscale
        · obtain ⟨inner, hinner, hx⟩ := eval_oleal1_inv ge sp e mem le
            (.Aindexed n₁) t₁ x ha
          change some (Val.addl inner (.Vlong (I64.repr n₁))) = some x at hx
          have hx' := (Option.some.inj hx).symm
          subst x
          let scale := I64.shl' I64.one n
          let offset := I64.shl' (I64.repr n₁) n
          let result := Val.addl (Val.mull inner (.Vlong scale)) (.Vlong offset)
          have hresult : EvalExpr ge sp e mem le
              (.Eop (.Oleal (.Ascaled (I64.unsigned scale) (I64.unsigned offset)))
                (.Econs t₁ .Enil)) result := by
            apply eval_op1 ge sp e mem le
              (.Oleal (.Ascaled (I64.unsigned scale) (I64.unsigned offset)))
              t₁ inner result hinner
            change some (Val.addl
              (Val.mull inner (.Vlong (I64.repr (I64.unsigned scale))))
              (.Vlong (I64.repr (I64.unsigned offset)))) = some result
            rw [I64.repr_unsigned, I64.repr_unsigned]
          refine ⟨result, hresult, ?_⟩
          have hlt : I32.ltu n I64.iwordsize' = true := by
            cases h : I32.ltu n I64.iwordsize' <;> simp_all
          cases inner with
          | Vlong value =>
              simp only [result, scale, offset, Val.addl, Val.mull,
                Val.shll, hlt, if_true]
              rw [I64.shl'_mul, I64.mul_add_distr_l,
                ← I64.shl'_mul, ← I64.shl'_mul]
              exact .lessdef_refl _
          | Vundef => exact .lessdef_undef _
          | Vint value => exact .lessdef_undef _
          | Vfloat value => exact .lessdef_undef _
          | Vsingle value => exact .lessdef_undef _
          | Vptr b ofs => exact .lessdef_undef _
        · exact ⟨Val.shll x (.Vint n), hdefault, .lessdef_refl _⟩
      · rename_i e₁ hnotConst hnotShift hnotIndexed
        split <;> rename_i hscale
        · let scale := I64.shl' I64.one n
          let result := Val.addl (Val.mull x (.Vlong scale)) (.Vlong (I64.repr 0))
          have hresult : EvalExpr ge sp e mem le
              (.Eop (.Oleal (.Ascaled (I64.unsigned scale) 0))
                (.Econs a .Enil)) result := by
            apply eval_op1 ge sp e mem le
              (.Oleal (.Ascaled (I64.unsigned scale) 0)) a x result ha
            change some (Val.addl
              (Val.mull x (.Vlong (I64.repr (I64.unsigned scale))))
              (.Vlong (I64.repr 0))) = some result
            rw [I64.repr_unsigned]
          refine ⟨result, hresult, ?_⟩
          have hlt : I32.ltu n I64.iwordsize' = true := by
            cases h : I32.ltu n I64.iwordsize' <;> simp_all
          cases x with
          | Vlong value =>
              simp only [result, scale, Val.addl, Val.mull, Val.shll,
                hlt, if_true, show I64.repr 0 = I64.zero by rfl,
                I64.add_zero]
              rw [I64.shl'_mul]
              exact .lessdef_refl _
          | Vundef => exact .lessdef_undef _
          | Vint value => exact .lessdef_undef _
          | Vfloat value => exact .lessdef_undef _
          | Vsingle value => exact .lessdef_undef _
          | Vptr b ofs => exact .lessdef_undef _
        · exact ⟨Val.shll x (.Vint n), hdefault, .lessdef_refl _⟩

omit [ExternalCalls] [CompilerOptions] [SplitLong.HelperFunctions] in
private def one_bits64 (n : Int64) : List Int32 :=
  ((List.range I64.wordsize).filter fun bit => I64.testbit n bit).map
    fun (bit : Nat) => I32.repr (bit : Int)

omit [ExternalCalls] [CompilerOptions] [SplitLong.HelperFunctions] in
private theorem one_bits64_range (n : Int64) (i : Int32)
    (hi : i ∈ one_bits64 n) : I32.ltu i I64.iwordsize' = true := by
  simp only [one_bits64, List.mem_map, List.mem_filter, List.mem_range] at hi
  obtain ⟨j, ⟨hj, _⟩, rfl⟩ := hi
  simp only [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq]
  have hj' : j < 64 := hj
  have heq : (I32.repr (j : Int)).toNat = j := by
    simp only [I32.repr, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hj' (by decide))
  rw [heq, show I64.iwordsize'.toNat = 64 by decide]
  exact hj'

omit [ExternalCalls] [CompilerOptions] [SplitLong.HelperFunctions] in
private theorem one_bits64_decomp (n : Int64) :
    (one_bits64 n).foldr
      (fun i acc => I64.add (I64.shl' I64.one i) acc) I64.zero = n := by
  rw [one_bits64, List.foldr_map, List.foldr_filter]
  simp only [I64.wordsize, List.range, List.range.loop, List.foldr_cons,
    List.foldr_nil]
  simp only [I64.testbit, I64.add, I64.shl', I64.shl, I64.one, I64.zero,
    I64.repr, I32.repr, I32.unsigned]
  bv_decide

omit [ExternalCalls] [CompilerOptions] [SplitLong.HelperFunctions] in
private theorem val_mull_shl_one (x : Val) (i : Int32)
    (hi : I32.ltu i I64.iwordsize' = true) :
    Val.mull x (.Vlong (I64.shl' I64.one i)) = Val.shll x (.Vint i) := by
  cases x with
  | Vlong value =>
      simp only [Val.mull, Val.shll, hi, if_true]
      exact congrArg Val.Vlong (I64.shl'_mul value i).symm
  | _ => rfl

omit [CompilerOptions] in
private theorem eval_mullimm_base64 (le : Letenv) (n : Int64)
    (a : Expr) (x : Val) (ha : EvalExpr ge sp e mem le a x) :
    ∃ v, EvalExpr ge sp e mem le (SelectLong.mullimm_base n a) v ∧
      Val.lessdef (Val.mull x (.Vlong n)) v := by
  unfold SelectLong.mullimm_base
  change ∃ v, EvalExpr ge sp e mem le
      (match one_bits64 n with
      | [i] => SelectLong.shllimm a i
      | [i, j] =>
          .Elet a (SelectLong.addl
            (SelectLong.shllimm (.Eletvar 0) i)
            (SelectLong.shllimm (.Eletvar 0) j))
      | _ => .Eop (.Omullimm n) (.Econs a .Enil)) v ∧
    Val.lessdef (Val.mull x (.Vlong n)) v
  generalize hbits : one_bits64 n = bits
  cases bits with
  | nil =>
      exact ⟨Val.mull x (.Vlong n),
        eval_op1 ge sp e mem le (.Omullimm n) a x
          (Val.mull x (.Vlong n)) ha rfl, .lessdef_refl _⟩
  | cons i rest =>
      cases rest with
      | nil =>
          have hi := one_bits64_range n i (by simp [hbits])
          have hdecomp := one_bits64_decomp n
          rw [hbits] at hdecomp
          simp only [List.foldr_cons, List.foldr_nil, I64.add_zero] at hdecomp
          obtain ⟨v, hv, lv⟩ := eval_shllimm64 ge sp e mem le a i x ha
          have hsem : Val.mull x (.Vlong n) = Val.shll x (.Vint i) := by
            rw [← hdecomp, val_mull_shl_one x i hi]
          exact ⟨v, hv, hsem ▸ lv⟩
      | cons j rest =>
          cases rest with
          | nil =>
              have hi := one_bits64_range n i (by simp [hbits])
              have hj := one_bits64_range n j (by simp [hbits])
              have hdecomp := one_bits64_decomp n
              rw [hbits] at hdecomp
              simp only [List.foldr_cons, List.foldr_nil, I64.add_zero] at hdecomp
              have hlet : EvalExpr ge sp e mem (x :: le) (.Eletvar 0) x :=
                .eval_Eletvar _ 0 _ rfl
              obtain ⟨v₁, hv₁, lv₁⟩ :=
                eval_shllimm64 ge sp e mem (x :: le) (.Eletvar 0) i x hlet
              obtain ⟨v₂, hv₂, lv₂⟩ :=
                eval_shllimm64 ge sp e mem (x :: le) (.Eletvar 0) j x hlet
              obtain ⟨v₃, hv₃, lv₃⟩ := eval_addl64 ge sp e mem (x :: le)
                (SelectLong.shllimm (.Eletvar 0) i)
                (SelectLong.shllimm (.Eletvar 0) j) v₁ v₂ hv₁ hv₂
              refine ⟨v₃, .eval_Elet le a _ x v₃ ha hv₃, ?_⟩
              have hsem : Val.mull x (.Vlong n) =
                  Val.addl (Val.shll x (.Vint i)) (Val.shll x (.Vint j)) := by
                have hpowers : (.Vlong n : Val) =
                    Val.addl (.Vlong (I64.shl' I64.one i))
                      (.Vlong (I64.shl' I64.one j)) := by
                  rw [← hdecomp]
                  rfl
                rw [hpowers, Val.mull_addl_distr_r,
                  val_mull_shl_one x i hi, val_mull_shl_one x j hj]
              rw [hsem]
              exact Val.lessdef_trans _ _ _
                (Val.addl_lessdef _ _ _ _ lv₁ lv₂) lv₃
          | cons k rest =>
              exact ⟨Val.mull x (.Vlong n),
                eval_op1 ge sp e mem le (.Omullimm n) a x
                  (Val.mull x (.Vlong n)) ha rfl, .lessdef_refl _⟩

omit [CompilerOptions] in
private theorem eval_mullimm64 (le : Letenv) (n : Int64)
    (a : Expr) (x : Val) (ha : EvalExpr ge sp e mem le a x) :
    ∃ v, EvalExpr ge sp e mem le (SelectLong.mullimm n a) v ∧
      Val.lessdef (Val.mull x (.Vlong n)) v := by
  simp only [SelectLong.mullimm, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  split <;> rename_i hzero
  · have hn : n = I64.zero := I64.same_if_eq n I64.zero hzero
    subst n
    refine ⟨.Vlong I64.zero, eval_longconst64 ge sp e mem le I64.zero, ?_⟩
    cases x <;> simp only [Val.mull] <;> try exact .lessdef_undef _
    case Vlong value =>
      rw [I64.mul_zero]
      exact .lessdef_refl _
  · split <;> rename_i hone
    · have hn : n = I64.one := I64.same_if_eq n I64.one hone
      subst n
      refine ⟨x, ha, ?_⟩
      cases x <;> simp only [Val.mull] <;> try exact .lessdef_undef _
      case Vlong value =>
        rw [I64.mul_one]
        exact .lessdef_refl _
    · split
      · rename_i n₂
        have hx := is_longconst64_sound ge sp e mem le
          (.Eop (.Olongconst n₂) .Enil) x n₂ (by
            simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
        subst x
        refine ⟨.Vlong (I64.mul n n₂),
          eval_longconst64 ge sp e mem le (I64.mul n n₂), ?_⟩
        simp only [Val.mull, I64.mul]
        rw [BitVec.mul_comm]
        exact .lessdef_refl _
      · rename_i n₂ t₂
        obtain ⟨inner, hinner, hx⟩ := eval_oleal1_inv ge sp e mem le
          (.Aindexed n₂) t₂ x ha
        change some (Val.addl inner (.Vlong (I64.repr n₂))) = some x at hx
        have hx' := (Option.some.inj hx).symm
        subst x
        obtain ⟨product, hproduct, lproduct⟩ :=
          eval_mullimm_base64 ge sp e mem le n t₂ inner hinner
        let offset := I64.mul n (I64.repr n₂)
        obtain ⟨result, hresult, lresult⟩ :=
          eval_addlimm64 ge sp e mem le offset
            (SelectLong.mullimm_base n t₂) product hproduct
        refine ⟨result, hresult, ?_⟩
        have hsem :
            Val.mull (Val.addl inner (.Vlong (I64.repr n₂))) (.Vlong n) =
              Val.addl (Val.mull inner (.Vlong n)) (.Vlong offset) := by
          rw [Val.mull_addl_distr_l]
          congr 2
          simp only [offset, Val.mull]
          exact congrArg Val.Vlong (I64.mul_commut (I64.repr n₂) n)
        rw [hsem]
        exact Val.lessdef_trans _ _ _
          (Val.addl_lessdef _ _ _ _ lproduct (.lessdef_refl _)) lresult
      · exact eval_mullimm_base64 ge sp e mem le n a x ha

omit [CompilerOptions] [SplitLong.HelperFunctions] in
private theorem eval_subl64 (le : Letenv) (a b : Expr) (x y : Val)
    (ha : EvalExpr ge sp e mem le a x)
    (hb : EvalExpr ge sp e mem le b y) :
    ∃ v, EvalExpr ge sp e mem le (SelectLong.subl a b) v ∧
      Val.lessdef (Val.subl x y) v := by
  simp only [SelectLong.subl, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  split
  · rename_i t₁ n₂
    have hy := is_longconst64_sound ge sp e mem le
      (.Eop (.Olongconst n₂) .Enil) y n₂ (by
        simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) hb
    subst y
    simpa only [Val.subl_addl_opp] using
      (eval_addlimm64 ge sp e mem le (I64.neg n₂) a x ha)
  · rename_i n₁ t₁ n₂ t₂
    obtain ⟨v₁, ht₁, hx⟩ := eval_oleal1_inv ge sp e mem le
      (.Aindexed n₁) t₁ x ha
    obtain ⟨v₂, ht₂, hy⟩ := eval_oleal1_inv ge sp e mem le
      (.Aindexed n₂) t₂ y hb
    change some (Val.addl v₁ (.Vlong (I64.repr n₁))) = some x at hx
    change some (Val.addl v₂ (.Vlong (I64.repr n₂))) = some y at hy
    have hx' := (Option.some.inj hx).symm
    have hy' := (Option.some.inj hy).symm
    subst x
    subst y
    have hcore : EvalExpr ge sp e mem le
        (.Eop .Osubl (.Econs t₁ (.Econs t₂ .Enil))) (Val.subl v₁ v₂) :=
      eval_op2 ge sp e mem le .Osubl t₁ t₂ v₁ v₂
        (Val.subl v₁ v₂) ht₁ ht₂ rfl
    obtain ⟨result, hresult, lresult⟩ :=
      eval_addlimm64 ge sp e mem le (I64.repr (n₁ - n₂))
        (.Eop .Osubl (.Econs t₁ (.Econs t₂ .Enil))) (Val.subl v₁ v₂) hcore
    refine ⟨result, hresult, ?_⟩
    have hrepr : I64.repr (n₁ - n₂) =
        I64.sub (I64.repr n₁) (I64.repr n₂) := by
      unfold I64.repr I64.sub
      rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
        BitVec.sub_eq_add_neg]
    rw [Val.subl_addl_l, Val.subl_addl_r, Val.addl_assoc]
    have hc : Val.addl (.Vlong (I64.neg (I64.repr n₂)))
        (.Vlong (I64.repr n₁)) = .Vlong (I64.repr (n₁ - n₂)) := by
      simp only [Val.addl]
      apply congrArg Val.Vlong
      rw [I64.add_commut, ← I64.sub_add_opp, ← hrepr]
    rw [hc]
    exact lresult
  · rename_i e₁ e₂ n₁ t₁ hnotConst hnotIndex
    obtain ⟨v₁, ht₁, hx⟩ := eval_oleal1_inv ge sp e mem le
      (.Aindexed n₁) t₁ x ha
    change some (Val.addl v₁ (.Vlong (I64.repr n₁))) = some x at hx
    have hx' := (Option.some.inj hx).symm
    subst x
    have hcore : EvalExpr ge sp e mem le
        (.Eop .Osubl (.Econs t₁ (.Econs b .Enil))) (Val.subl v₁ y) :=
      eval_op2 ge sp e mem le .Osubl t₁ b v₁ y (Val.subl v₁ y) ht₁ hb rfl
    obtain ⟨result, hresult, lresult⟩ :=
      eval_addlimm64 ge sp e mem le (I64.repr n₁)
        (.Eop .Osubl (.Econs t₁ (.Econs b .Enil))) (Val.subl v₁ y) hcore
    rw [Val.subl_addl_l]
    exact ⟨result, hresult, lresult⟩
  · rename_i e₁ e₂ t₁ n₂ t₂ hnot
    obtain ⟨v₂, ht₂, hy⟩ := eval_oleal1_inv ge sp e mem le
      (.Aindexed n₂) t₂ y hb
    change some (Val.addl v₂ (.Vlong (I64.repr n₂))) = some y at hy
    have hy' := (Option.some.inj hy).symm
    subst y
    have hcore : EvalExpr ge sp e mem le
        (.Eop .Osubl (.Econs a (.Econs t₂ .Enil))) (Val.subl x v₂) :=
      eval_op2 ge sp e mem le .Osubl a t₂ x v₂ (Val.subl x v₂) ha ht₂ rfl
    obtain ⟨result, hresult, lresult⟩ :=
      eval_addlimm64 ge sp e mem le (I64.repr (-n₂))
        (.Eop .Osubl (.Econs a (.Econs t₂ .Enil))) (Val.subl x v₂) hcore
    have hrepr : I64.repr (-n₂) = I64.neg (I64.repr n₂) := by
      exact (I64.neg_repr n₂).symm
    rw [Val.subl_addl_r, ← hrepr]
    exact ⟨result, hresult, lresult⟩
  · exact ⟨Val.subl x y,
      eval_op2 ge sp e mem le .Osubl a b x y (Val.subl x y) ha hb rfl,
      .lessdef_refl _⟩

omit [CompilerOptions] in
/-- `SelectDivproof.eval_modl_from_divl`. -/
theorem eval_modl_from_divl (le : Letenv) (a : Expr) (n x y : Int64)
    (ha : EvalExpr ge sp e mem le a (.Vlong y))
    (hle : le[0]? = some (.Vlong x)) :
    EvalExpr ge sp e mem le (SelectDiv.modl_from_divl a n)
      (.Vlong (I64.sub x (I64.mul y n))) := by
  obtain ⟨product, hproduct, lproduct⟩ :=
    eval_mullimm64 ge sp e mem le n a (.Vlong y) ha
  change Val.lessdef (.Vlong (I64.mul y n)) product at lproduct
  cases lproduct with
  | lessdef_refl _ =>
      have hx : EvalExpr ge sp e mem le (.Eletvar 0) (.Vlong x) :=
        .eval_Eletvar le 0 (.Vlong x) hle
      obtain ⟨result, hresult, lresult⟩ :=
        eval_subl64 ge sp e mem le (.Eletvar 0)
          (SelectLong.mullimm n a) (.Vlong x) (.Vlong (I64.mul y n))
          hx hproduct
      change Val.lessdef (.Vlong (I64.sub x (I64.mul y n))) result at lresult
      cases lresult with
      | lessdef_refl _ =>
          simpa only [SelectDiv.modl_from_divl] using hresult

/-- `SelectDivproof.eval_modlu`. -/
theorem eval_modlu (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e mem le a x)
    (hb : EvalExpr ge sp e mem le b y)
    (hmod : Val.modlu x y = some z) :
    ∃ v, EvalExpr ge sp e mem le (SelectDiv.modlu a b) v ∧
      Val.lessdef z v := by
  cases hbconst : SelectLong.is_longconst b with
  | none =>
      simp only [SelectDiv.modlu, hbconst]
      exact eval_modlu_base64 ge sp e mem le a b x y z ha hb hmod
  | some n₂ =>
      have hy := is_longconst64_sound ge sp e mem le b y n₂ hbconst hb
      subst y
      cases haconst : SelectLong.is_longconst a with
      | some n₁ =>
          have hx := is_longconst64_sound ge sp e mem le a x n₁ haconst ha
          subst x
          simp only [SelectDiv.modlu, hbconst, haconst]
          simp only [Val.modlu] at hmod
          split at hmod
          · contradiction
          · cases hmod
            exact ⟨.Vlong (I64.modu n₁ n₂),
              eval_longconst64 ge sp e mem le (I64.modu n₁ n₂),
              .lessdef_refl _⟩
      | none =>
          simp only [SelectDiv.modlu, hbconst, haconst]
          cases hp : I64.is_power2 n₂ with
          | some shift =>
              simp only
              let mask := I64.sub n₂ I64.one
              obtain ⟨v, hv, lv⟩ := eval_andl64 ge sp e mem le a
                (SelectLong.longconst mask) x (.Vlong mask) ha
                (eval_longconst64 ge sp e mem le mask)
              have hsem : Val.andl x (.Vlong mask) = z :=
                Val.modlu_pow2 x n₂ shift z hp hmod
              exact ⟨v, hv, hsem ▸ lv⟩
          | none =>
              simp only
              split <;> rename_i hsize
              · exact eval_modlu_base64 ge sp e mem le a b x (.Vlong n₂)
                  z ha hb hmod
              · cases hparams : SelectDiv.divlu_mul_params (I64.unsigned n₂) with
                | none =>
                    exact eval_modlu_base64 ge sp e mem le a b x (.Vlong n₂)
                      z ha hb hmod
                | some params =>
                    obtain ⟨p, multiplier⟩ := params
                    cases x with
                    | Vlong i =>
                        simp only [Val.modlu] at hmod
                        split at hmod <;> rename_i hzero
                        · contradiction
                        · cases hmod
                          have hquot : EvalExpr ge sp e mem (.Vlong i :: le)
                              (SelectDiv.divlu_mull p multiplier)
                              (.Vlong (I64.divu i n₂)) :=
                            eval_divlu_mull ge sp e mem (.Vlong i :: le)
                              i n₂ p multiplier hparams rfl
                          have hbody := eval_modl_from_divl ge sp e mem
                            (.Vlong i :: le) (SelectDiv.divlu_mull p multiplier)
                            n₂ i (I64.divu i n₂) hquot rfl
                          obtain ⟨quotient, hdiv, hrem⟩ :=
                            Val.modlu_divlu (.Vlong i) (.Vlong n₂)
                              (.Vlong (I64.modu i n₂))
                              (by
                                have hzero' : I64.eq n₂ I64.zero = false := by
                                  cases h : I64.eq n₂ I64.zero <;> simp_all
                                simp [Val.modlu, hzero'])
                          simp only [Val.divlu] at hdiv
                          split at hdiv
                          · contradiction
                          · cases hdiv
                            simp only [Val.subl, Val.mull] at hrem
                            refine ⟨.Vlong
                              (I64.sub i (I64.mul (I64.divu i n₂) n₂)), ?_,
                              ?_⟩
                            · exact .eval_Elet le a _ (.Vlong i) _ ha hbody
                            · exact Val.lessdef_same _ _ hrem
                    | Vundef => simp only [Val.modlu] at hmod; contradiction
                    | Vint i => simp only [Val.modlu] at hmod; contradiction
                    | Vfloat f => simp only [Val.modlu] at hmod; contradiction
                    | Vsingle f => simp only [Val.modlu] at hmod; contradiction
                    | Vptr block ofs => simp only [Val.modlu] at hmod; contradiction

omit [CompilerOptions] in
/-- `SelectDivproof.eval_divls_mull`. -/
theorem eval_divls_mull (le : Letenv) (x y : Int64) (p multiplier : Int)
    (hparams : SelectDiv.divls_mul_params (I64.signed y) =
      some (p, multiplier))
    (hle : le[0]? = some (.Vlong x)) :
    EvalExpr ge sp e mem le (SelectDiv.divls_mull p multiplier)
      (.Vlong (I64.divs x y)) := by
  have hx : EvalExpr ge sp e mem le (.Eletvar 0) (.Vlong x) :=
    .eval_Eletvar le 0 (.Vlong x) hle
  obtain ⟨high, hhigh, lhigh⟩ :=
    eval_mullhs64 ge sp e mem le (.Eletvar 0) (I64.repr multiplier)
      (.Vlong x) hx
  change Val.lessdef
    (.Vlong (I64.mulhs x (I64.repr multiplier))) high at lhigh
  cases lhigh with
  | lessdef_refl _ =>
      obtain ⟨adjusted, hadjusted, ladjusted⟩ :=
        eval_addl64 ge sp e mem le
          (SelectLong.mullhs (.Eletvar 0) (I64.repr multiplier))
          (.Eletvar 0) (.Vlong (I64.mulhs x (I64.repr multiplier)))
          (.Vlong x) hhigh hx
      change Val.lessdef
        (.Vlong (I64.add (I64.mulhs x (I64.repr multiplier)) x))
        adjusted at ladjusted
      cases ladjusted with
      | lessdef_refl _ =>
          obtain ⟨sign, hsign, lsign⟩ :=
            eval_shrluimm64 ge sp e mem le (.Eletvar 0) (I32.repr 63)
              (.Vlong x) hx
          have hlt63 : I32.ltu (I32.repr 63) I64.iwordsize' = true := by
            decide
          change Val.lessdef
            (Val.shrlu (.Vlong x) (.Vint (I32.repr 63))) sign at lsign
          simp only [Val.shrlu, hlt63, if_true] at lsign
          cases lsign with
          | lessdef_refl _ =>
              by_cases hmlt : multiplier < I64.half_modulus
              · obtain ⟨hp, hsem⟩ :=
                  divls_mul_shift_1 x y multiplier p hparams hmlt
                obtain ⟨shifted, hshifted, lshifted⟩ :=
                  eval_shrlimm64 ge sp e mem le
                    (SelectLong.mullhs (.Eletvar 0) (I64.repr multiplier))
                    (I32.repr p)
                    (.Vlong (I64.mulhs x (I64.repr multiplier))) hhigh
                have hltp := i64_ltu_repr_wordsize p hp
                change Val.lessdef
                  (Val.shrl (.Vlong (I64.mulhs x (I64.repr multiplier)))
                    (.Vint (I32.repr p))) shifted at lshifted
                simp only [Val.shrl, hltp, if_true] at lshifted
                cases lshifted with
                | lessdef_refl _ =>
                    obtain ⟨result, hresult, lresult⟩ :=
                      eval_addl64 ge sp e mem le
                        (SelectLong.shrlimm
                          (SelectLong.mullhs (.Eletvar 0)
                            (I64.repr multiplier)) (I32.repr p))
                        (SelectLong.shrluimm (.Eletvar 0) (I32.repr 63))
                        (.Vlong (I64.shr'
                          (I64.mulhs x (I64.repr multiplier)) (I32.repr p)))
                        (.Vlong (I64.shru' x (I32.repr 63))) hshifted hsign
                    change Val.lessdef
                      (.Vlong (I64.add
                        (I64.shr' (I64.mulhs x (I64.repr multiplier))
                          (I32.repr p))
                        (I64.shru' x (I32.repr 63)))) result at lresult
                    cases lresult with
                    | lessdef_refl _ =>
                        simpa only [SelectDiv.divls_mull, if_pos hmlt,
                          hsem] using hresult
              · have hmge : I64.half_modulus ≤ multiplier := by omega
                obtain ⟨hp, hsem⟩ :=
                  divls_mul_shift_2 x y multiplier p hparams hmge
                obtain ⟨shifted, hshifted, lshifted⟩ :=
                  eval_shrlimm64 ge sp e mem le
                    (SelectLong.addl
                      (SelectLong.mullhs (.Eletvar 0) (I64.repr multiplier))
                      (.Eletvar 0)) (I32.repr p)
                    (.Vlong (I64.add
                      (I64.mulhs x (I64.repr multiplier)) x)) hadjusted
                have hltp := i64_ltu_repr_wordsize p hp
                change Val.lessdef
                  (Val.shrl
                    (.Vlong (I64.add
                      (I64.mulhs x (I64.repr multiplier)) x))
                    (.Vint (I32.repr p))) shifted at lshifted
                simp only [Val.shrl, hltp, if_true] at lshifted
                cases lshifted with
                | lessdef_refl _ =>
                    obtain ⟨result, hresult, lresult⟩ :=
                      eval_addl64 ge sp e mem le
                        (SelectLong.shrlimm
                          (SelectLong.addl
                            (SelectLong.mullhs (.Eletvar 0)
                              (I64.repr multiplier)) (.Eletvar 0))
                          (I32.repr p))
                        (SelectLong.shrluimm (.Eletvar 0) (I32.repr 63))
                        (.Vlong (I64.shr'
                          (I64.add (I64.mulhs x (I64.repr multiplier)) x)
                          (I32.repr p)))
                        (.Vlong (I64.shru' x (I32.repr 63))) hshifted hsign
                    change Val.lessdef
                      (.Vlong (I64.add
                        (I64.shr'
                          (I64.add (I64.mulhs x (I64.repr multiplier)) x)
                          (I32.repr p))
                        (I64.shru' x (I32.repr 63)))) result at lresult
                    cases lresult with
                    | lessdef_refl _ =>
                        simpa only [SelectDiv.divls_mull, if_neg hmlt,
                          hsem] using hresult

/-- `SelectDivproof.eval_divls`. -/
theorem eval_divls (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e mem le a x)
    (hb : EvalExpr ge sp e mem le b y)
    (hdiv : Val.divls x y = some z) :
    ∃ v, EvalExpr ge sp e mem le (SelectDiv.divls a b) v ∧
      Val.lessdef z v := by
  cases hbconst : SelectLong.is_longconst b with
  | none =>
      simp only [SelectDiv.divls, hbconst]
      exact eval_divls_base64 ge sp e mem le a b x y z ha hb hdiv
  | some n₂ =>
      have hy := is_longconst64_sound ge sp e mem le b y n₂ hbconst hb
      subst y
      cases haconst : SelectLong.is_longconst a with
      | some n₁ =>
          have hx := is_longconst64_sound ge sp e mem le a x n₁ haconst ha
          subst x
          simp only [SelectDiv.divls, hbconst, haconst]
          simp only [Val.divls] at hdiv
          split at hdiv
          · contradiction
          · cases hdiv
            exact ⟨.Vlong (I64.divs n₁ n₂),
              eval_longconst64 ge sp e mem le (I64.divs n₁ n₂),
              .lessdef_refl _⟩
      | none =>
          simp only [SelectDiv.divls, hbconst, haconst]
          cases hp : I64.is_power2' n₂ with
          | some shift =>
              simp only
              split <;> rename_i hlt
              · obtain ⟨v, hv, lv⟩ :=
                  eval_shrxlimm64 ge sp e mem le a shift x z ha
                    (Val.divls_pow2 x n₂ shift z hp hlt hdiv)
                exact ⟨v, hv, lv⟩
              · exact eval_divls_base64 ge sp e mem le a b x (.Vlong n₂)
                  z ha hb hdiv
          | none =>
              simp only
              split <;> rename_i hsize
              · exact eval_divls_base64 ge sp e mem le a b x (.Vlong n₂)
                  z ha hb hdiv
              · cases hparams : SelectDiv.divls_mul_params (I64.signed n₂) with
                | none =>
                    exact eval_divls_base64 ge sp e mem le a b x (.Vlong n₂)
                      z ha hb hdiv
                | some params =>
                    obtain ⟨p, multiplier⟩ := params
                    cases x with
                    | Vlong i =>
                        simp only [Val.divls] at hdiv
                        split at hdiv
                        · contradiction
                        · cases hdiv
                          refine ⟨.Vlong (I64.divs i n₂), ?_, .lessdef_refl _⟩
                          exact .eval_Elet le a
                            (SelectDiv.divls_mull p multiplier) (.Vlong i)
                            (.Vlong (I64.divs i n₂)) ha
                            (eval_divls_mull ge sp e mem (.Vlong i :: le)
                              i n₂ p multiplier hparams rfl)
                    | Vundef => simp only [Val.divls] at hdiv; contradiction
                    | Vint i => simp only [Val.divls] at hdiv; contradiction
                    | Vfloat f => simp only [Val.divls] at hdiv; contradiction
                    | Vsingle f => simp only [Val.divls] at hdiv; contradiction
                    | Vptr block ofs => simp only [Val.divls] at hdiv; contradiction

/-- `SelectDivproof.eval_modls`. -/
theorem eval_modls (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e mem le a x)
    (hb : EvalExpr ge sp e mem le b y)
    (hmod : Val.modls x y = some z) :
    ∃ v, EvalExpr ge sp e mem le (SelectDiv.modls a b) v ∧
      Val.lessdef z v := by
  cases hbconst : SelectLong.is_longconst b with
  | none =>
      simp only [SelectDiv.modls, hbconst]
      exact eval_modls_base64 ge sp e mem le a b x y z ha hb hmod
  | some n₂ =>
      have hy := is_longconst64_sound ge sp e mem le b y n₂ hbconst hb
      subst y
      cases haconst : SelectLong.is_longconst a with
      | some n₁ =>
          have hx := is_longconst64_sound ge sp e mem le a x n₁ haconst ha
          subst x
          simp only [SelectDiv.modls, hbconst, haconst]
          simp only [Val.modls] at hmod
          split at hmod
          · contradiction
          · cases hmod
            exact ⟨.Vlong (I64.mods n₁ n₂),
              eval_longconst64 ge sp e mem le (I64.mods n₁ n₂),
              .lessdef_refl _⟩
      | none =>
          simp only [SelectDiv.modls, hbconst, haconst]
          cases hp : I64.is_power2' n₂ with
          | some shift =>
              simp only
              split <;> rename_i hlt
              · cases x with
                | Vlong i =>
                    simp only [Val.modls] at hmod
                    split at hmod <;> rename_i hbad
                    · contradiction
                    · have hbad' :
                          (I64.eq n₂ I64.zero ||
                            (I64.eq i (I64.repr I64.min_signed) &&
                              I64.eq n₂ I64.mone)) = false := by
                          cases h : (I64.eq n₂ I64.zero ||
                            (I64.eq i (I64.repr I64.min_signed) &&
                              I64.eq n₂ I64.mone)) <;> simp_all
                      cases hmod
                      have hxlet : EvalExpr ge sp e mem (.Vlong i :: le)
                          (.Eletvar 0) (.Vlong i) :=
                        .eval_Eletvar _ 0 _ rfl
                      obtain ⟨quotient, hquotient, lquotient⟩ :=
                        eval_shrxlimm64 ge sp e mem (.Vlong i :: le)
                          (.Eletvar 0) shift (.Vlong i)
                          (.Vlong (I64.divs i n₂)) hxlet
                          (Val.divls_pow2 (.Vlong i) n₂ shift
                            (.Vlong (I64.divs i n₂)) hp hlt
                            (by simp [Val.divls, hbad']))
                      change Val.lessdef (.Vlong (I64.divs i n₂))
                        quotient at lquotient
                      cases lquotient with
                      | lessdef_refl _ =>
                          have hbody := eval_modl_from_divl ge sp e mem
                            (.Vlong i :: le)
                            (SelectLong.shrxlimm (.Eletvar 0) shift)
                            n₂ i (I64.divs i n₂) hquotient rfl
                          refine ⟨.Vlong (I64.mods i n₂), ?_,
                            .lessdef_refl _⟩
                          rw [I64.mods_divs]
                          exact .eval_Elet le a _ (.Vlong i) _ ha hbody
                | Vundef => simp only [Val.modls] at hmod; contradiction
                | Vint i => simp only [Val.modls] at hmod; contradiction
                | Vfloat f => simp only [Val.modls] at hmod; contradiction
                | Vsingle f => simp only [Val.modls] at hmod; contradiction
                | Vptr block ofs => simp only [Val.modls] at hmod; contradiction
              · exact eval_modls_base64 ge sp e mem le a b x (.Vlong n₂)
                  z ha hb hmod
          | none =>
              simp only
              split <;> rename_i hsize
              · exact eval_modls_base64 ge sp e mem le a b x (.Vlong n₂)
                  z ha hb hmod
              · cases hparams : SelectDiv.divls_mul_params (I64.signed n₂) with
                | none =>
                    exact eval_modls_base64 ge sp e mem le a b x (.Vlong n₂)
                      z ha hb hmod
                | some params =>
                    obtain ⟨p, multiplier⟩ := params
                    cases x with
                    | Vlong i =>
                        simp only [Val.modls] at hmod
                        split at hmod
                        · contradiction
                        · cases hmod
                          have hquot : EvalExpr ge sp e mem (.Vlong i :: le)
                              (SelectDiv.divls_mull p multiplier)
                              (.Vlong (I64.divs i n₂)) :=
                            eval_divls_mull ge sp e mem (.Vlong i :: le)
                              i n₂ p multiplier hparams rfl
                          have hbody := eval_modl_from_divl ge sp e mem
                            (.Vlong i :: le) (SelectDiv.divls_mull p multiplier)
                            n₂ i (I64.divs i n₂) hquot rfl
                          refine ⟨.Vlong (I64.mods i n₂), ?_,
                            .lessdef_refl _⟩
                          rw [I64.mods_divs]
                          exact .eval_Elet le a _ (.Vlong i) _ ha hbody
                    | Vundef => simp only [Val.modls] at hmod; contradiction
                    | Vint i => simp only [Val.modls] at hmod; contradiction
                    | Vfloat f => simp only [Val.modls] at hmod; contradiction
                    | Vsingle f => simp only [Val.modls] at hmod; contradiction
                    | Vptr block ofs => simp only [Val.modls] at hmod; contradiction

omit [ExternalCalls] [CompilerOptions] [SplitLong.HelperFunctions] in
private theorem divf_shape (a b : Expr) :
    (∃ n, b = .Eop (.Ofloatconst n) .Enil) ∨
      SelectDiv.divf a b =
        .Eop .Odivf (.Econs a (.Econs b .Enil)) := by
  cases b <;> try exact .inr rfl
  case Eop op args =>
    cases op <;> try exact .inr rfl
    case Ofloatconst n =>
      cases args with
      | Enil => exact .inl ⟨n, rfl⟩
      | Econs head tail => exact .inr rfl

omit [ExternalCalls] [CompilerOptions] [SplitLong.HelperFunctions] in
private theorem divfimm_eq (a : Expr) (n : Float) :
    SelectDiv.divfimm a n =
      match exactInverse n with
      | some n' =>
          .Eop .Omulf
            (.Econs a (.Econs (.Eop (.Ofloatconst n') .Enil) .Enil))
      | none =>
          .Eop .Odivf
            (.Econs a (.Econs (.Eop (.Ofloatconst n) .Enil) .Enil)) := by
  rfl

omit [CompilerOptions] [SplitLong.HelperFunctions] in
private theorem eval_floatconst_inv (le : Letenv) (n : Float) (y : Val)
    (h : EvalExpr ge sp e mem le (.Eop (.Ofloatconst n) .Enil) y) :
    y = .Vfloat n := by
  obtain ⟨values, hvalues, hop⟩ :=
    eval_op_inv ge sp e mem le (.Ofloatconst n) .Enil y h
  cases hvalues
  change some (.Vfloat n) = some y at hop
  exact (Option.some.inj hop).symm

omit [CompilerOptions] [SplitLong.HelperFunctions] in
/-- `SelectDivproof.eval_divf`. -/
theorem eval_divf (le : Letenv) (a b : Expr) (x y : Val)
    (ha : EvalExpr ge sp e mem le a x)
    (hb : EvalExpr ge sp e mem le b y) :
    ∃ v, EvalExpr ge sp e mem le (SelectDiv.divf a b) v ∧
      Val.lessdef (Val.divf x y) v := by
  rcases divf_shape a b with hconst | hbase
  · obtain ⟨n, rfl⟩ := hconst
    have hy := eval_floatconst_inv ge sp e mem le n y hb
    subst y
    simp only [SelectDiv.divf]
    rw [divfimm_eq]
    cases hinv : exactInverse n with
    | none =>
        simp only
        exact ⟨Val.divf x (.Vfloat n),
          eval_op2 ge sp e mem le .Odivf a
            (.Eop (.Ofloatconst n) .Enil) x (.Vfloat n)
            (Val.divf x (.Vfloat n)) ha hb rfl,
          .lessdef_refl _⟩
    | some n' =>
        simp only
        have hn' : EvalExpr ge sp e mem le
            (.Eop (.Ofloatconst n') .Enil) (.Vfloat n') :=
          eval_op0 ge sp e mem le (.Ofloatconst n') (.Vfloat n') rfl
        refine ⟨Val.mulf x (.Vfloat n'),
          eval_op2 ge sp e mem le .Omulf a
            (.Eop (.Ofloatconst n') .Enil) x (.Vfloat n')
            (Val.mulf x (.Vfloat n')) ha hn' rfl, ?_⟩
        cases x with
        | Vfloat f =>
            exact Val.lessdef_same _ _ (congrArg Val.Vfloat
              (float_div_mul_inverse f n n' hinv))
        | Vundef => exact .lessdef_refl _
        | Vint i => exact .lessdef_refl _
        | Vlong i => exact .lessdef_refl _
        | Vsingle f => exact .lessdef_refl _
        | Vptr block ofs => exact .lessdef_refl _
  · rw [hbase]
    exact ⟨Val.divf x y,
      eval_op2 ge sp e mem le .Odivf a b x y (Val.divf x y) ha hb rfl,
      .lessdef_refl _⟩

omit [ExternalCalls] [CompilerOptions] [SplitLong.HelperFunctions] in
private theorem divfs_shape (a b : Expr) :
    (∃ n, b = .Eop (.Osingleconst n) .Enil) ∨
      SelectDiv.divfs a b =
        .Eop .Odivfs (.Econs a (.Econs b .Enil)) := by
  cases b <;> try exact .inr rfl
  case Eop op args =>
    cases op <;> try exact .inr rfl
    case Osingleconst n =>
      cases args with
      | Enil => exact .inl ⟨n, rfl⟩
      | Econs head tail => exact .inr rfl

omit [ExternalCalls] [CompilerOptions] [SplitLong.HelperFunctions] in
private theorem divfsimm_eq (a : Expr) (n : Float32') :
    SelectDiv.divfsimm a n =
      match exactInverse n with
      | some n' =>
          .Eop .Omulfs
            (.Econs a (.Econs (.Eop (.Osingleconst n') .Enil) .Enil))
      | none =>
          .Eop .Odivfs
            (.Econs a (.Econs (.Eop (.Osingleconst n) .Enil) .Enil)) := by
  rfl

omit [CompilerOptions] [SplitLong.HelperFunctions] in
private theorem eval_singleconst_inv (le : Letenv) (n : Float32') (y : Val)
    (h : EvalExpr ge sp e mem le (.Eop (.Osingleconst n) .Enil) y) :
    y = .Vsingle n := by
  obtain ⟨values, hvalues, hop⟩ :=
    eval_op_inv ge sp e mem le (.Osingleconst n) .Enil y h
  cases hvalues
  change some (.Vsingle n) = some y at hop
  exact (Option.some.inj hop).symm

omit [CompilerOptions] [SplitLong.HelperFunctions] in
/-- `SelectDivproof.eval_divfs`. -/
theorem eval_divfs (le : Letenv) (a b : Expr) (x y : Val)
    (ha : EvalExpr ge sp e mem le a x)
    (hb : EvalExpr ge sp e mem le b y) :
    ∃ v, EvalExpr ge sp e mem le (SelectDiv.divfs a b) v ∧
      Val.lessdef (Val.divfs x y) v := by
  rcases divfs_shape a b with hconst | hbase
  · obtain ⟨n, rfl⟩ := hconst
    have hy := eval_singleconst_inv ge sp e mem le n y hb
    subst y
    simp only [SelectDiv.divfs]
    rw [divfsimm_eq]
    cases hinv : exactInverse n with
    | none =>
        simp only
        exact ⟨Val.divfs x (.Vsingle n),
          eval_op2 ge sp e mem le .Odivfs a
            (.Eop (.Osingleconst n) .Enil) x (.Vsingle n)
            (Val.divfs x (.Vsingle n)) ha hb rfl,
          .lessdef_refl _⟩
    | some n' =>
        simp only
        have hn' : EvalExpr ge sp e mem le
            (.Eop (.Osingleconst n') .Enil) (.Vsingle n') :=
          eval_op0 ge sp e mem le (.Osingleconst n') (.Vsingle n') rfl
        refine ⟨Val.mulfs x (.Vsingle n'),
          eval_op2 ge sp e mem le .Omulfs a
            (.Eop (.Osingleconst n') .Enil) x (.Vsingle n')
            (Val.mulfs x (.Vsingle n')) ha hn' rfl, ?_⟩
        cases x with
        | Vsingle f =>
            exact Val.lessdef_same _ _ (congrArg Val.Vsingle
              (float32_div_mul_inverse f n n' hinv))
        | Vundef => exact .lessdef_refl _
        | Vint i => exact .lessdef_refl _
        | Vlong i => exact .lessdef_refl _
        | Vfloat f => exact .lessdef_refl _
        | Vptr block ofs => exact .lessdef_refl _
  · rw [hbase]
    exact ⟨Val.divfs x y,
      eval_op2 ge sp e mem le .Odivfs a b x y (Val.divfs x y) ha hb rfl,
      .lessdef_refl _⟩

end SmartConstructors

end SelectDivproof
end LCC
