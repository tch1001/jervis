/-
  Constructive theorem layer for the two single/double conversion identities
  used by the x86 selection proof.  These are the format-specialized
  counterparts of CompCert IEEE754_extra.v `Bconv_BofZ` and
  `ZofB_range_Bconv`, avoiding any real-number axiomatization.
-/

import LCC.Lib.Floats

namespace LCC
namespace Float32'

open Flocq

private theorem bounded32_ranges (m : Pos) (e : Int)
    (h : bounded 24 128 m e = true) :
    m.digits2.toNat ≤ 24 ∧ -149 ≤ e ∧ e ≤ 104 := by
  simp only [bounded, Bool.and_eq_true, decide_eq_true_eq,
    canonical_mantissa, fexp, emin] at h
  omega

private theorem toNat_shiftl_nat (m : Pos) (n : Nat) :
    (m.shiftl_nat n).toNat = m.toNat * 2 ^ n := by
  induction n with
  | zero => simp [Pos.shiftl_nat]
  | succ n ih =>
      simp only [Pos.shiftl_nat, Pos.toNat, ih, Nat.pow_succ]
      simp only [Nat.mul_assoc, Nat.mul_comm]

private theorem digits2_shiftl_nat (m : Pos) (n : Nat) :
    (m.shiftl_nat n).digits2.toNat = m.digits2.toNat + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Pos.shiftl_nat, Pos.digits2, Pos.toNat_succ]
      rw [ih]
      omega

private theorem widened_bounded (m : Pos) (e : Int)
    (h : bounded 24 128 m e = true) :
    bounded 53 1024
      (m.shiftl_nat (53 - m.digits2.toNat))
      (e - (53 - m.digits2.toNat : Nat)) = true := by
  obtain ⟨hd, hemin, hemax⟩ := bounded32_ranges m e h
  have hdpos : 0 < m.digits2.toNat := Pos.toNat_pos _
  simp only [bounded, Bool.and_eq_true, decide_eq_true_eq,
    canonical_mantissa, fexp, emin, digits2_shiftl_nat]
  constructor <;> omega

private theorem Zdigits2_pos (m : Pos) :
    Zdigits2 (m.toNat : Int) = (m.digits2.toNat : Int) := by
  have hm : (m.toNat : Int) ≠ 0 := by
    have := Pos.toNat_pos m
    omega
  unfold Zdigits2
  rw [if_neg hm]
  change ((Pos.ofNat2 m.toNat).digits2.toNat : Int) = _
  rw [Pos.ofNat2_toNat]

private theorem shr_fexp_exact {prec emax : Nat} (m : Pos) (e : Int)
    (h : bounded prec emax m e = true) :
    shr_fexp prec emax (m.toNat : Int) e .loc_Exact =
      (⟨(m.toNat : Int), false, false⟩, e) := by
  have hb : canonical_mantissa prec emax m e = true ∧
      decide (e ≤ (emax : Int) - (prec : Int)) = true := by
    simpa only [bounded, Bool.and_eq_true] using h
  have hcan : fexp prec emax ((m.digits2.toNat : Int) + e) = e := by
    simpa only [canonical_mantissa, decide_eq_true_eq] using hb.1
  simp [shr_fexp, Zdigits2_pos, hcan, shr, shr_record_of_loc]

private theorem binary_round_aux_exact {prec emax : Nat} (s : Bool)
    (m : Pos) (e : Int) (h : bounded prec emax m e = true) :
    binary_round_aux prec emax .mode_NE s (m.toNat : Int) e .loc_Exact =
      .S754_finite s m e := by
  have hmpos : 0 < m.toNat := Pos.toNat_pos m
  have hmne : m.toNat ≠ 0 := Nat.ne_of_gt hmpos
  have hb : canonical_mantissa prec emax m e = true ∧
      decide (e ≤ (emax : Int) - (prec : Int)) = true := by
    simpa only [bounded, Bool.and_eq_true] using h
  have hemax : e ≤ (emax : Int) - (prec : Int) := by
    simpa only [decide_eq_true_eq] using hb.2
  have hshr : shr_fexp prec emax (m.toNat : Int) e .loc_Exact =
      (⟨(m.toNat : Int), false, false⟩, e) := shr_fexp_exact m e h
  unfold binary_round_aux
  rw [hshr]
  simp only [choice_mode, round_N, cond_incr, loc_of_shr_record,
    Bool.false_eq_true, if_false]
  rw [hshr]
  simp [hmpos, hmne, binary_fit_aux, hemax, Pos.ofNat2_toNat]

private theorem shl_align_fexp_widen (m : Pos) (e : Int)
    (h : bounded 24 128 m e = true) :
    shl_align_fexp 53 1024 m e =
      (m.shiftl_nat (53 - m.digits2.toNat),
        e - (53 - m.digits2.toNat : Nat)) := by
  obtain ⟨hd, hemin, hemax⟩ := bounded32_ranges m e h
  have hdpos : 0 < m.digits2.toNat := Pos.toNat_pos _
  have hf :
      max ((m.digits2.toNat : Int) + e - ((53 : Nat) : Int))
          (3 - ((1024 : Nat) : Int) - ((53 : Nat) : Int)) =
        (m.digits2.toNat : Int) + e - ((53 : Nat) : Int) := by
    omega
  unfold shl_align_fexp shl_align fexp emin
  simp only [hf]
  have hlt : (m.digits2.toNat : Int) + e - ((53 : Nat) : Int) < e := by
    omega
  rw [if_pos hlt]
  have hk :
      (e - ((m.digits2.toNat : Int) + e - ((53 : Nat) : Int))).toNat =
        53 - m.digits2.toNat := by
    omega
  have heq :
      (m.digits2.toNat : Int) + e - ((53 : Nat) : Int) =
        e - (53 - m.digits2.toNat : Nat) := by
    omega
  rw [hk, heq]

private theorem spec_binary_normalize_widen (s : Bool) (m : Pos) (e : Int)
    (h : bounded 24 128 m e = true) :
    Flocq.binary_normalize 53 1024 .mode_NE
        (cond_Zopp s (m.toNat : Int)) e s =
      .S754_finite s
        (m.shiftl_nat (53 - m.digits2.toNat))
        (e - (53 - m.digits2.toNat : Nat)) := by
  have hmposNat : 0 < m.toNat := Pos.toNat_pos m
  have hmposInt : 0 < (m.toNat : Int) := by omega
  have hmneInt : (m.toNat : Int) ≠ 0 := by omega
  have htoNat : (m.toNat : Int).toNat = m.toNat := Int.toNat_natCast m.toNat
  have hround (sign : Bool) : binary_round 53 1024 .mode_NE sign m e =
      .S754_finite sign
        (m.shiftl_nat (53 - m.digits2.toNat))
        (e - (53 - m.digits2.toNat : Nat)) := by
    unfold binary_round
    rw [shl_align_fexp_widen m e h]
    exact binary_round_aux_exact sign _ _ (widened_bounded m e h)
  cases s with
  | false =>
      unfold Flocq.binary_normalize cond_Zopp
      simp only [Bool.false_eq_true, if_false]
      rw [if_neg hmneInt, if_pos hmposInt, htoNat, Pos.ofNat2_toNat,
        hround false]
  | true =>
      unfold Flocq.binary_normalize cond_Zopp
      simp only [if_true]
      rw [if_neg (by omega : -(m.toNat : Int) ≠ 0),
        if_neg (by omega : ¬ 0 < -(m.toNat : Int))]
      simp only [Int.neg_neg]
      rw [htoNat, Pos.ofNat2_toNat, hround true]

private theorem binary_normalize_widen (s : Bool) (m : Pos) (e : Int)
    (h : bounded 24 128 m e = true) :
    BinaryFloat.binary_normalize .mode_NE
        (cond_Zopp s (m.toNat : Int)) e s =
      .B754_finite s
        (m.shiftl_nat (53 - m.digits2.toNat))
        (e - (53 - m.digits2.toNat : Nat))
        (widened_bounded m e h) := by
  unfold BinaryFloat.binary_normalize
  rw [spec_binary_normalize_widen s m e h]
  simp only
  rw [dif_pos (widened_bounded m e h)]

private theorem shiftl_nat_add (m : Pos) (a b : Nat) :
    m.shiftl_nat (a + b) = (m.shiftl_nat b).shiftl_nat a := by
  induction a with
  | zero => simp [Pos.shiftl_nat]
  | succ a ih =>
      simp only [Nat.succ_add, Pos.shiftl_nat]
      rw [ih]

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

private theorem shr_1_shift (m : Pos) :
    shr_1 ⟨((Pos.xO m).toNat : Int), false, false⟩ =
      ⟨(m.toNat : Int), false, false⟩ := by
  have hmpos : 0 < m.toNat := Pos.toNat_pos m
  simp [shr_1, Pos.toNat]

private theorem repeat_shr_shift (m : Pos) (n : Nat) :
    Nat.repeat shr_1 n
        ⟨((m.shiftl_nat n).toNat : Int), false, false⟩ =
      ⟨(m.toNat : Int), false, false⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [show m.shiftl_nat (n + 1) =
          Pos.xO (m.shiftl_nat n) by rfl]
      simp only [Nat.repeat]
      rw [← repeat_apply (f := shr_1) (n := n), shr_1_shift, ih]

private theorem repeat29_shift (m : Pos) (hd : m.digits2.toNat ≤ 32) :
    Nat.repeat shr_1 29
        ⟨((m.shiftl_nat (53 - m.digits2.toNat)).toNat : Int),
          false, false⟩ =
      if m.digits2.toNat ≤ 24 then
        ⟨((m.shiftl_nat (24 - m.digits2.toNat)).toNat : Int),
          false, false⟩
      else
        Nat.repeat shr_1 (m.digits2.toNat - 24)
          ⟨(m.toNat : Int), false, false⟩ := by
  have hdpos : 0 < m.digits2.toNat := Pos.toNat_pos _
  by_cases hsmall : m.digits2.toNat ≤ 24
  · rw [if_pos hsmall]
    have hk : 53 - m.digits2.toNat =
        29 + (24 - m.digits2.toNat) := by omega
    rw [hk, shiftl_nat_add]
    exact repeat_shr_shift (m.shiftl_nat (24 - m.digits2.toNat)) 29
  · rw [if_neg hsmall]
    let k := 53 - m.digits2.toNat
    have hk : k ≤ 29 := by dsimp [k]; omega
    have hsum : 29 = (29 - k) + k := by omega
    have hdiff : 29 - k = m.digits2.toNat - 24 := by
      dsimp [k]
      omega
    calc
      Nat.repeat shr_1 29
          ⟨((m.shiftl_nat (53 - m.digits2.toNat)).toNat : Int),
            false, false⟩ =
        Nat.repeat shr_1 ((29 - k) + k)
          ⟨((m.shiftl_nat k).toNat : Int), false, false⟩ := by
            exact congrArg (fun n => Nat.repeat shr_1 n
              ⟨((m.shiftl_nat (53 - m.digits2.toNat)).toNat : Int),
                false, false⟩) hsum
      _ = Nat.repeat shr_1 (29 - k)
          (Nat.repeat shr_1 k
            ⟨((m.shiftl_nat k).toNat : Int), false, false⟩) :=
        repeat_add shr_1 _ _ _
      _ = Nat.repeat shr_1 (29 - k)
          ⟨(m.toNat : Int), false, false⟩ := by
        rw [repeat_shr_shift]
      _ = Nat.repeat shr_1 (m.digits2.toNat - 24)
          ⟨(m.toNat : Int), false, false⟩ := by
        rw [hdiff]

private theorem normalized64_bounded (m : Pos)
    (hd : m.digits2.toNat ≤ 32) :
    bounded 53 1024
      (m.shiftl_nat (53 - m.digits2.toNat))
      (-((53 - m.digits2.toNat : Nat) : Int)) = true := by
  have hdpos : 0 < m.digits2.toNat := Pos.toNat_pos _
  simp only [bounded, Bool.and_eq_true, decide_eq_true_eq,
    canonical_mantissa, fexp, emin, digits2_shiftl_nat]
  constructor <;> omega

private theorem shl_align_fexp64_of_small (m : Pos)
    (hd : m.digits2.toNat ≤ 32) :
    shl_align_fexp 53 1024 m 0 =
      (m.shiftl_nat (53 - m.digits2.toNat),
        -((53 - m.digits2.toNat : Nat) : Int)) := by
  have hdpos : 0 < m.digits2.toNat := Pos.toNat_pos _
  have hf :
      max ((m.digits2.toNat : Int) - ((53 : Nat) : Int))
          (3 - ((1024 : Nat) : Int) - ((53 : Nat) : Int)) =
        (m.digits2.toNat : Int) - ((53 : Nat) : Int) := by
    omega
  unfold shl_align_fexp shl_align fexp emin
  simp only [Int.add_zero, hf]
  rw [if_pos (by omega)]
  have hk :
      (0 - ((m.digits2.toNat : Int) - ((53 : Nat) : Int))).toNat =
        53 - m.digits2.toNat := by
    omega
  have he :
      (m.digits2.toNat : Int) - ((53 : Nat) : Int) =
        -((53 - m.digits2.toNat : Nat) : Int) := by
    omega
  rw [hk, he]

private theorem binary_normalize64_of_small (m : Pos)
    (hd : m.digits2.toNat ≤ 32) :
    (BinaryFloat.binary_normalize .mode_NE (m.toNat : Int) 0 false : Float) =
      .B754_finite false
        (m.shiftl_nat (53 - m.digits2.toNat))
        (-((53 - m.digits2.toNat : Nat) : Int))
        (normalized64_bounded m hd) := by
  have hmposNat : 0 < m.toNat := Pos.toNat_pos m
  have hmposInt : 0 < (m.toNat : Int) := by omega
  have hmneInt : (m.toNat : Int) ≠ 0 := by omega
  have htoNat : (m.toNat : Int).toNat = m.toNat := Int.toNat_natCast m.toNat
  have hround : binary_round 53 1024 .mode_NE false m 0 =
      .S754_finite false
        (m.shiftl_nat (53 - m.digits2.toNat))
        (-((53 - m.digits2.toNat : Nat) : Int)) := by
    unfold binary_round
    rw [shl_align_fexp64_of_small m hd]
    exact binary_round_aux_exact false _ _ (normalized64_bounded m hd)
  unfold BinaryFloat.binary_normalize Flocq.binary_normalize
  rw [if_neg hmneInt, if_pos hmposInt, htoNat, Pos.ofNat2_toNat, hround]
  simp only
  rw [dif_pos (normalized64_bounded m hd)]

private def roundInput32 (m : Pos) : ShrRecord × Int :=
  if m.digits2.toNat ≤ 24 then
    (⟨((m.shiftl_nat (24 - m.digits2.toNat)).toNat : Int),
      false, false⟩,
      -((24 - m.digits2.toNat : Nat) : Int))
  else
    (Nat.repeat shr_1 (m.digits2.toNat - 24)
      ⟨(m.toNat : Int), false, false⟩,
      (m.digits2.toNat : Int) - 24)

private theorem normalized32_bounded (m : Pos)
    (hd : m.digits2.toNat ≤ 24) :
    bounded 24 128
      (m.shiftl_nat (24 - m.digits2.toNat))
      (-((24 - m.digits2.toNat : Nat) : Int)) = true := by
  have hdpos : 0 < m.digits2.toNat := Pos.toNat_pos _
  simp only [bounded, Bool.and_eq_true, decide_eq_true_eq,
    canonical_mantissa, fexp, emin, digits2_shiftl_nat]
  constructor <;> omega

private theorem shl_align_fexp32_of_small (m : Pos)
    (hd : m.digits2.toNat ≤ 32) :
    shl_align_fexp 24 128 m 0 =
      if m.digits2.toNat ≤ 24 then
        (m.shiftl_nat (24 - m.digits2.toNat),
          -((24 - m.digits2.toNat : Nat) : Int))
      else (m, 0) := by
  have hdpos : 0 < m.digits2.toNat := Pos.toNat_pos _
  have hf :
      fexp 24 128 (m.digits2.toNat : Int) =
        (m.digits2.toNat : Int) - 24 := by
    unfold fexp emin
    omega
  unfold shl_align_fexp shl_align
  rw [show (m.digits2.toNat : Int) + 0 = (m.digits2.toNat : Int) by omega,
    hf]
  by_cases hsmall : m.digits2.toNat ≤ 24
  · rw [if_pos hsmall]
    by_cases heq : m.digits2.toNat = 24
    · rw [if_neg (by omega)]
      simp [heq, Pos.shiftl_nat]
    · rw [if_pos (by omega)]
      have hk : (0 - ((m.digits2.toNat : Int) - 24)).toNat =
          24 - m.digits2.toNat := by omega
      have he : (m.digits2.toNat : Int) - 24 =
          -((24 - m.digits2.toNat : Nat) : Int) := by omega
      rw [hk, he]
  · rw [if_neg hsmall, if_neg (by omega)]

private theorem shr_fexp32_direct (m : Pos)
    (hd : m.digits2.toNat ≤ 32) :
    let a := shl_align_fexp 24 128 m 0
    shr_fexp 24 128 (a.1.toNat : Int) a.2 .loc_Exact =
      roundInput32 m := by
  rw [shl_align_fexp32_of_small m hd]
  by_cases hsmall : m.digits2.toNat ≤ 24
  · rw [if_pos hsmall]
    dsimp
    rw [shr_fexp_exact _ _ (normalized32_bounded m hsmall)]
    unfold roundInput32
    rw [if_pos hsmall]
  · rw [if_neg hsmall]
    dsimp
    have hdpos : 0 < m.digits2.toNat := Pos.toNat_pos _
    have hf :
        fexp 24 128 (m.digits2.toNat : Int) =
          (m.digits2.toNat : Int) - 24 := by
      unfold fexp emin
      omega
    unfold shr_fexp
    rw [Zdigits2_pos, show (m.digits2.toNat : Int) + 0 =
      (m.digits2.toNat : Int) by omega, hf]
    unfold shr
    simp only [Int.sub_zero, Int.zero_add]
    rw [if_pos (by omega : 0 < (m.digits2.toNat : Int) - 24)]
    have hn : ((m.digits2.toNat : Int) - 24).toNat =
        m.digits2.toNat - 24 := by omega
    simp only [shr_record_of_loc]
    rw [hn]
    unfold roundInput32
    rw [if_neg hsmall]

private theorem shr_fexp32_scaled (m : Pos)
    (hd : m.digits2.toNat ≤ 32) :
    shr_fexp 24 128
        ((m.shiftl_nat (53 - m.digits2.toNat)).toNat : Int)
        (-((53 - m.digits2.toNat : Nat) : Int)) .loc_Exact =
      roundInput32 m := by
  have hdpos : 0 < m.digits2.toNat := Pos.toNat_pos _
  have hz := Zdigits2_pos (m.shiftl_nat (53 - m.digits2.toNat))
  rw [digits2_shiftl_nat] at hz
  have hf :
      fexp 24 128 (m.digits2.toNat : Int) =
        (m.digits2.toNat : Int) - 24 := by
    unfold fexp emin
    omega
  unfold shr_fexp
  rw [hz]
  have hmag :
      ((m.digits2.toNat + (53 - m.digits2.toNat) : Nat) : Int) +
          -((53 - m.digits2.toNat : Nat) : Int) =
        (m.digits2.toNat : Int) := by
    omega
  rw [hmag, hf]
  unfold shr
  rw [if_pos (by omega :
    0 < (m.digits2.toNat : Int) - 24 -
      -((53 - m.digits2.toNat : Nat) : Int))]
  have hn :
      ((m.digits2.toNat : Int) - 24 -
        -((53 - m.digits2.toNat : Nat) : Int)).toNat = 29 := by
    omega
  have he :
      -((53 - m.digits2.toNat : Nat) : Int) +
          ((m.digits2.toNat : Int) - 24 -
            -((53 - m.digits2.toNat : Nat) : Int)) =
        (m.digits2.toNat : Int) - 24 := by
    omega
  simp only [shr_record_of_loc]
  rw [hn, repeat29_shift m hd, he]
  unfold roundInput32
  by_cases hsmall : m.digits2.toNat ≤ 24
  · rw [if_pos hsmall, if_pos hsmall]
    congr 1
    omega
  · rw [if_neg hsmall, if_neg hsmall]

private theorem shl_align_fexp32_scaled (m : Pos)
    (hd : m.digits2.toNat ≤ 32) :
    shl_align_fexp 24 128
        (m.shiftl_nat (53 - m.digits2.toNat))
        (-((53 - m.digits2.toNat : Nat) : Int)) =
      (m.shiftl_nat (53 - m.digits2.toNat),
        -((53 - m.digits2.toNat : Nat) : Int)) := by
  have hdpos : 0 < m.digits2.toNat := Pos.toNat_pos _
  have hf :
      fexp 24 128 (m.digits2.toNat : Int) =
        (m.digits2.toNat : Int) - 24 := by
    unfold fexp emin
    omega
  unfold shl_align_fexp shl_align
  rw [digits2_shiftl_nat]
  have hmag :
      ((m.digits2.toNat + (53 - m.digits2.toNat) : Nat) : Int) +
          -((53 - m.digits2.toNat : Nat) : Int) =
        (m.digits2.toNat : Int) := by
    omega
  rw [hmag, hf, if_neg (by omega)]

private theorem binary_round_aux_congr_first {prec emax : Nat}
    (s : Bool) (mx₁ mx₂ ex₁ ex₂ : Int)
    (h : shr_fexp prec emax mx₁ ex₁ .loc_Exact =
      shr_fexp prec emax mx₂ ex₂ .loc_Exact) :
    binary_round_aux prec emax .mode_NE s mx₁ ex₁ .loc_Exact =
      binary_round_aux prec emax .mode_NE s mx₂ ex₂ .loc_Exact := by
  unfold binary_round_aux
  rw [h]

private theorem binary_round32_scale (m : Pos)
    (hd : m.digits2.toNat ≤ 32) :
    binary_round 24 128 .mode_NE false
        (m.shiftl_nat (53 - m.digits2.toNat))
        (-((53 - m.digits2.toNat : Nat) : Int)) =
      binary_round 24 128 .mode_NE false m 0 := by
  have hfirst :
      shr_fexp 24 128
          ((m.shiftl_nat (53 - m.digits2.toNat)).toNat : Int)
          (-((53 - m.digits2.toNat : Nat) : Int)) .loc_Exact =
        let a := shl_align_fexp 24 128 m 0
        shr_fexp 24 128 (a.1.toNat : Int) a.2 .loc_Exact := by
    rw [shr_fexp32_scaled m hd, shr_fexp32_direct m hd]
  unfold binary_round
  rw [shl_align_fexp32_scaled m hd]
  exact binary_round_aux_congr_first false _ _ _ _ hfirst

private theorem spec_binary_normalize_pos {prec emax : Nat}
    (m : Pos) (e : Int) :
    Flocq.binary_normalize prec emax .mode_NE (m.toNat : Int) e false =
      binary_round prec emax .mode_NE false m e := by
  have hmposNat : 0 < m.toNat := Pos.toNat_pos m
  have hmposInt : 0 < (m.toNat : Int) := by omega
  have hmneInt : (m.toNat : Int) ≠ 0 := by omega
  have htoNat : (m.toNat : Int).toNat = m.toNat := Int.toNat_natCast m.toNat
  unfold Flocq.binary_normalize
  rw [if_neg hmneInt, if_pos hmposInt, htoNat, Pos.ofNat2_toNat]

private theorem binary_normalize32_scale (m : Pos)
    (hd : m.digits2.toNat ≤ 32) :
    (BinaryFloat.binary_normalize .mode_NE
        ((m.shiftl_nat (53 - m.digits2.toNat)).toNat : Int)
        (-((53 - m.digits2.toNat : Nat) : Int)) false : Float32') =
      BinaryFloat.binary_normalize .mode_NE (m.toNat : Int) 0 false := by
  unfold BinaryFloat.binary_normalize
  rw [spec_binary_normalize_pos, spec_binary_normalize_pos,
    binary_round32_scale m hd]

private def truncMag (m : Int) (e : Int) : Int :=
  if e = 0 then m
  else if 0 < e then m * 2 ^ e.toNat
  else m / 2 ^ (-e).toNat

private theorem truncMag_scale (m : Int) (e : Int) (k : Nat) :
    truncMag (m * 2 ^ k) (e - k) = truncMag m e := by
  by_cases hk0 : k = 0
  · subst k
    simp [truncMag]
  by_cases he0 : e = 0
  · subst e
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    unfold truncMag
    simp only [Int.zero_sub]
    rw [if_neg (by omega : -(k : Int) ≠ 0),
      if_neg (by omega : ¬ 0 < -(k : Int))]
    simp only [if_true, Int.neg_neg, Int.toNat_natCast]
    exact Int.mul_ediv_cancel m
      (Int.pow_ne_zero (by decide : (2 : Int) ≠ 0))
  by_cases hepos : 0 < e
  · by_cases heltk : e < (k : Int)
    · unfold truncMag
      rw [if_neg (by omega : e - (k : Int) ≠ 0),
        if_neg (by omega : ¬ 0 < e - (k : Int)),
        if_neg he0, if_pos hepos]
      have hneg : (-(e - (k : Int))).toNat = k - e.toNat := by omega
      have hk : k = e.toNat + (k - e.toNat) := by omega
      have hkpow : (2 : Int) ^ k =
          2 ^ e.toNat * 2 ^ (k - e.toNat) := by
        calc
          (2 : Int) ^ k = 2 ^ (e.toNat + (k - e.toNat)) :=
            congrArg (fun n : Nat => (2 : Int) ^ n) hk
          _ = 2 ^ e.toNat * 2 ^ (k - e.toNat) := Int.pow_add _ _ _
      rw [hneg, hkpow, ← Int.mul_assoc]
      exact Int.mul_ediv_cancel (m * 2 ^ e.toNat)
        (Int.pow_ne_zero (by decide : (2 : Int) ≠ 0))
    · by_cases hek : e = (k : Int)
      · subst e
        simp [truncMag, hk0]
      · have hklt : (k : Int) < e := by omega
        unfold truncMag
        rw [if_neg (by omega : e - (k : Int) ≠ 0),
          if_pos (by omega : 0 < e - (k : Int)),
          if_neg he0, if_pos hepos]
        have hsub : (e - (k : Int)).toNat = e.toNat - k := by omega
        have he : e.toNat = k + (e.toNat - k) := by omega
        have hepow : (2 : Int) ^ e.toNat =
            2 ^ k * 2 ^ (e.toNat - k) := by
          calc
            (2 : Int) ^ e.toNat = 2 ^ (k + (e.toNat - k)) :=
              congrArg (fun n : Nat => (2 : Int) ^ n) he
            _ = 2 ^ k * 2 ^ (e.toNat - k) := Int.pow_add _ _ _
        rw [hsub, hepow, Int.mul_assoc]
  · have heneg : e < 0 := by omega
    unfold truncMag
    rw [if_neg (by omega : e - (k : Int) ≠ 0),
      if_neg (by omega : ¬ 0 < e - (k : Int)),
      if_neg he0, if_neg hepos]
    have hsum : (-(e - (k : Int))).toNat = k + (-e).toNat := by omega
    rw [hsum, Int.pow_add, Int.mul_comm m (2 ^ k)]
    exact Int.mul_ediv_mul_of_pos m (2 ^ (-e).toNat)
      (Int.pow_pos (by decide : (0 : Int) < 2))

private theorem ZofB_finite_eq_truncMag (s : Bool) (m : Pos) (e : Int)
    (h : bounded 53 1024 m e = true) :
    BinaryFloat.ZofB (.B754_finite s m e h) =
      some (cond_Zopp s (truncMag (m.toNat : Int) e)) := by
  cases s <;> by_cases he : e = 0 <;> by_cases hp : 0 < e <;>
    simp [BinaryFloat.ZofB, truncMag, cond_Zopp, Int.neg_mul, he, hp]

private theorem ZofB_finite32_eq_truncMag (s : Bool) (m : Pos) (e : Int)
    (h : bounded 24 128 m e = true) :
    BinaryFloat.ZofB (.B754_finite s m e h) =
      some (cond_Zopp s (truncMag (m.toNat : Int) e)) := by
  cases s <;> by_cases he : e = 0 <;> by_cases hp : 0 < e <;>
    simp [BinaryFloat.ZofB, truncMag, cond_Zopp, Int.neg_mul, he, hp]

private theorem ZofB_widen (s : Bool) (m : Pos) (e : Int)
    (h : bounded 24 128 m e = true) :
    BinaryFloat.ZofB
        (BinaryFloat.binary_normalize .mode_NE
          (cond_Zopp s (m.toNat : Int)) e s : Float) =
      BinaryFloat.ZofB (.B754_finite s m e h) := by
  rw [binary_normalize_widen s m e h,
    ZofB_finite_eq_truncMag, ZofB_finite32_eq_truncMag]
  have hmshift :
      ((m.shiftl_nat (53 - m.digits2.toNat)).toNat : Int) =
        (m.toNat : Int) * (2 : Int) ^ (53 - m.digits2.toNat) := by
    rw [toNat_shiftl_nat, Int.natCast_mul, Int.natCast_pow]
    rw [show ((2 : Nat) : Int) = (2 : Int) by rfl]
  rw [hmshift, truncMag_scale]

/-- Floats.v `Float32.to_intu_double`: widening a binary32 value to binary64
    preserves every successful conversion to an unsigned 32-bit integer. -/
theorem to_intu_double (f : Float32') (n : Int32)
    (h : to_intu f = some n) : Float.to_intu (to_double f) = some n := by
  cases f with
  | B754_zero s =>
      simpa [to_intu, Float.to_intu, to_double, Float.of_single,
        BinaryFloat.Bconv, BinaryFloat.ZofB_range, BinaryFloat.ZofB] using h
  | B754_infinity s =>
      simp [to_intu, BinaryFloat.ZofB_range, BinaryFloat.ZofB] at h
  | B754_nan s p hp =>
      simp [to_intu, BinaryFloat.ZofB_range, BinaryFloat.ZofB] at h
  | B754_finite s m e hb =>
      have hrange :
          BinaryFloat.ZofB_range
              (Float.of_single (.B754_finite s m e hb))
              0 I32.max_unsigned =
            BinaryFloat.ZofB_range (.B754_finite s m e hb)
              0 I32.max_unsigned := by
        unfold Float.of_single BinaryFloat.Bconv BinaryFloat.ZofB_range
        rw [ZofB_widen s m e hb]
      change (BinaryFloat.ZofB_range (.B754_finite s m e hb)
        0 I32.max_unsigned).map I32.repr = some n at h
      change (BinaryFloat.ZofB_range
        (Float.of_single (.B754_finite s m e hb))
        0 I32.max_unsigned).map I32.repr = some n
      rw [hrange]
      exact h

/-- Floats.v `Float32.of_intu_double`: unsigned 32-bit integer conversion to
    binary32 equals exact conversion to binary64 followed by narrowing. -/
theorem of_intu_double (n : Int32) :
    of_intu n = of_double (Float.of_intu n) := by
  let u := n.toNat
  by_cases hu : u = 0
  · simp [of_intu, of_double, Float.of_intu, Float.to_single,
      BinaryFloat.BofZ, BinaryFloat.binary_normalize,
      Flocq.binary_normalize, BinaryFloat.Bconv, I32.unsigned, u, hu]
  · have hupos : 0 < u := Nat.pos_of_ne_zero hu
    let p := Pos.ofNat2 u
    have hpnat : p.toNat = u := by
      dsimp [p]
      exact Pos.toNat_ofNat2 u hupos
    have hpnat' : p.toNat = n.toNat := by
      simpa [u] using hpnat
    have hd : p.digits2.toNat ≤ 32 :=
      Pos.digits2_le_iff.mpr (by
        rw [hpnat]
        exact n.isLt)
    have h64 : Float.of_intu n =
        .B754_finite false
          (p.shiftl_nat (53 - p.digits2.toNat))
          (-((53 - p.digits2.toNat : Nat) : Int))
          (normalized64_bounded p hd) := by
      unfold Float.of_intu BinaryFloat.BofZ
      change (BinaryFloat.binary_normalize .mode_NE (n.toNat : Int)
        0 false : Float) = _
      rw [← hpnat']
      exact binary_normalize64_of_small p hd
    rw [h64]
    change of_intu n =
      (BinaryFloat.binary_normalize .mode_NE
        ((p.shiftl_nat (53 - p.digits2.toNat)).toNat : Int)
        (-((53 - p.digits2.toNat : Nat) : Int)) false : Float32')
    rw [binary_normalize32_scale p hd]
    unfold of_intu BinaryFloat.BofZ
    change (BinaryFloat.binary_normalize .mode_NE (n.toNat : Int)
      0 false : Float32') =
        BinaryFloat.binary_normalize .mode_NE (p.toNat : Int) 0 false
    rw [hpnat']

end Float32'
end LCC
