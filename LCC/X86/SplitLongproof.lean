/-
  LCC — Lean C Compiler
  Port of CompCert `backend/SplitLongproof.v`.
-/
import LCC.X86.SplitLong
import LCC.X86.SelectOpproof
import Std.Tactic.BVDecide

namespace LCC
namespace SplitLongproof

open CminorSel SplitLong SelectOp
open Flocq

/-! ### Exact binary32-to-binary64 integer conversion bridge

The shared conversion layer currently exposes the unsigned 32-bit instance of
CompCert's `Float32.to_intu_double`.  The two split-long constructors need the
same exact-widening fact at signed and unsigned 64-bit bounds.  The following
private lemmas prove the format-independent core constructively: widening a
finite binary32 value leaves `ZofB` unchanged. -/

private theorem float32_bounded_ranges (m : Pos) (e : Int)
    (h : bounded 24 128 m e = true) :
    m.digits2.toNat ≤ 24 ∧ -149 ≤ e ∧ e ≤ 104 := by
  simp only [bounded, Bool.and_eq_true, decide_eq_true_eq,
    canonical_mantissa, fexp, emin] at h
  omega

private theorem pos_toNat_shiftl_nat (m : Pos) (n : Nat) :
    (m.shiftl_nat n).toNat = m.toNat * 2 ^ n := by
  induction n with
  | zero => simp [Pos.shiftl_nat]
  | succ n ih =>
      simp only [Pos.shiftl_nat, Pos.toNat, ih, Nat.pow_succ]
      simp only [Nat.mul_assoc, Nat.mul_comm]

private theorem pos_digits2_shiftl_nat (m : Pos) (n : Nat) :
    (m.shiftl_nat n).digits2.toNat = m.digits2.toNat + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Pos.shiftl_nat, Pos.digits2, Pos.toNat_succ]
      rw [ih]
      omega

private theorem float32_widened_bounded (m : Pos) (e : Int)
    (h : bounded 24 128 m e = true) :
    bounded 53 1024
      (m.shiftl_nat (53 - m.digits2.toNat))
      (e - (53 - m.digits2.toNat : Nat)) = true := by
  obtain ⟨hd, _hemin, _hemax⟩ := float32_bounded_ranges m e h
  have hdpos : 0 < m.digits2.toNat := Pos.toNat_pos _
  simp only [bounded, Bool.and_eq_true, decide_eq_true_eq,
    canonical_mantissa, fexp, emin, pos_digits2_shiftl_nat]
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
  simp [shr_fexp, Zdigits2_pos, hcan, Flocq.shr, shr_record_of_loc]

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
  obtain ⟨hd, _hemin, _hemax⟩ := float32_bounded_ranges m e h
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
    exact binary_round_aux_exact sign _ _ (float32_widened_bounded m e h)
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
        (float32_widened_bounded m e h) := by
  unfold BinaryFloat.binary_normalize
  rw [spec_binary_normalize_widen s m e h]
  simp only
  rw [dif_pos (float32_widened_bounded m e h)]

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
    rw [pos_toNat_shiftl_nat, Int.natCast_mul, Int.natCast_pow]
    rw [show ((2 : Nat) : Int) = (2 : Int) by rfl]
  rw [hmshift, truncMag_scale]

private theorem float32_to_long_double (f : Float32') (n : Int64)
    (h : Float32'.to_long f = some n) :
    Float.to_long (Float32'.to_double f) = some n := by
  cases f with
  | B754_zero s =>
      simpa [Float32'.to_long, Float.to_long, Float32'.to_double,
        Float.of_single, BinaryFloat.Bconv, BinaryFloat.ZofB_range,
        BinaryFloat.ZofB] using h
  | B754_infinity s =>
      simp [Float32'.to_long, BinaryFloat.ZofB_range, BinaryFloat.ZofB] at h
  | B754_nan s p hp =>
      simp [Float32'.to_long, BinaryFloat.ZofB_range, BinaryFloat.ZofB] at h
  | B754_finite s m e hb =>
      have hrange :
          BinaryFloat.ZofB_range
              (Float.of_single (.B754_finite s m e hb))
              I64.min_signed I64.max_signed =
            BinaryFloat.ZofB_range (.B754_finite s m e hb)
              I64.min_signed I64.max_signed := by
        unfold Float.of_single BinaryFloat.Bconv BinaryFloat.ZofB_range
        rw [ZofB_widen s m e hb]
      change (BinaryFloat.ZofB_range (.B754_finite s m e hb)
        I64.min_signed I64.max_signed).map I64.repr = some n at h
      change (BinaryFloat.ZofB_range
        (Float.of_single (.B754_finite s m e hb))
        I64.min_signed I64.max_signed).map I64.repr = some n
      rw [hrange]
      exact h

private theorem float32_to_longu_double (f : Float32') (n : Int64)
    (h : Float32'.to_longu f = some n) :
    Float.to_longu (Float32'.to_double f) = some n := by
  cases f with
  | B754_zero s =>
      simpa [Float32'.to_longu, Float.to_longu, Float32'.to_double,
        Float.of_single, BinaryFloat.Bconv, BinaryFloat.ZofB_range,
        BinaryFloat.ZofB] using h
  | B754_infinity s =>
      simp [Float32'.to_longu, BinaryFloat.ZofB_range, BinaryFloat.ZofB] at h
  | B754_nan s p hp =>
      simp [Float32'.to_longu, BinaryFloat.ZofB_range, BinaryFloat.ZofB] at h
  | B754_finite s m e hb =>
      have hrange :
          BinaryFloat.ZofB_range
              (Float.of_single (.B754_finite s m e hb))
              0 I64.max_unsigned =
            BinaryFloat.ZofB_range (.B754_finite s m e hb)
              0 I64.max_unsigned := by
        unfold Float.of_single BinaryFloat.Bconv BinaryFloat.ZofB_range
        rw [ZofB_widen s m e hb]
      change (BinaryFloat.ZofB_range (.B754_finite s m e hb)
        0 I64.max_unsigned).map I64.repr = some n at h
      change (BinaryFloat.ZofB_range
        (Float.of_single (.B754_finite s m e hb))
        0 I64.max_unsigned).map I64.repr = some n
      rw [hrange]
      exact h

/-! ## Properties of the helper functions -/

/-- `SplitLongproof.helper_declared`. -/
def helper_declared {F V : Type} (p : Program (Fundef F) V)
    (id : Ident) (name : String) (sg : Signature) : Prop :=
  PTree.get id (prog_defmap p) =
    some (.Gfun (.External (.EF_runtime name sg)))

/-- `SplitLongproof.helper_functions_declared`. -/
def helper_functions_declared (p : CminorSel.program)
    (hf : HelperFunctions) : Prop :=
  helper_declared p hf.i64_dtos "__compcert_i64_dtos" sig_f_l ∧
  helper_declared p hf.i64_dtou "__compcert_i64_dtou" sig_f_l ∧
  helper_declared p hf.i64_stod "__compcert_i64_stod" sig_l_f ∧
  helper_declared p hf.i64_utod "__compcert_i64_utod" sig_l_f ∧
  helper_declared p hf.i64_stof "__compcert_i64_stof" sig_l_s ∧
  helper_declared p hf.i64_utof "__compcert_i64_utof" sig_l_s ∧
  helper_declared p hf.i64_sdiv "__compcert_i64_sdiv" sig_ll_l ∧
  helper_declared p hf.i64_udiv "__compcert_i64_udiv" sig_ll_l ∧
  helper_declared p hf.i64_smod "__compcert_i64_smod" sig_ll_l ∧
  helper_declared p hf.i64_umod "__compcert_i64_umod" sig_ll_l ∧
  helper_declared p hf.i64_shl "__compcert_i64_shl" sig_li_l ∧
  helper_declared p hf.i64_shr "__compcert_i64_shr" sig_li_l ∧
  helper_declared p hf.i64_sar "__compcert_i64_sar" sig_li_l ∧
  helper_declared p hf.i64_umulh "__compcert_i64_umulh" sig_ll_l ∧
  helper_declared p hf.i64_smulh "__compcert_i64_smulh" sig_ll_l

section SmartConstructors

variable [ExternalCalls]
variable (prog : CminorSel.program) (hf : HelperFunctions)
variable (sp : Val) (e : CminorSel.env) (m : Mem)
variable (HELPERS : helper_functions_declared prog hf)

local notation "ge" => Genv.globalenv prog

/-- `SplitLongproof.eval_helper`. -/
theorem eval_helper (bf : builtin_function) (le : Letenv)
    (id : Ident) (name : String) (sg : Signature)
    (args : ExprList) (vargs : List Val) (vres : Val)
    (hargs : EvalExprList ge sp e m le args vargs)
    (hdecl : helper_declared prog id name sg)
    (hlookup : lookup_builtin_function name sg = some bf)
    (hsem : builtin_function_sem bf vargs = some vres) :
    EvalExpr ge sp e m le (.Eexternal id sg args) vres := by
  obtain ⟨b, hsymbol, hdef⟩ := (Genv.find_def_symbol prog).mp hdecl
  exact .eval_Eexternal le id sg args b (.EF_runtime name sg) vargs vres
    hsymbol (Genv.find_funct_ptr_iff.mpr hdef) rfl hargs
    (by
      simp only [external_call, builtin_or_external_sem, hlookup]
      exact .intro vargs vres m hsem)

/-- `SplitLongproof.eval_helper_1`. -/
theorem eval_helper_1 (bf : builtin_function) (le : Letenv)
    (id : Ident) (name : String) (sg : Signature)
    (arg : Expr) (varg vres : Val)
    (harg : EvalExpr ge sp e m le arg varg)
    (hdecl : helper_declared prog id name sg)
    (hlookup : lookup_builtin_function name sg = some bf)
    (hsem : builtin_function_sem bf [varg] = some vres) :
    EvalExpr ge sp e m le (.Eexternal id sg (.Econs arg .Enil)) vres := by
  apply eval_helper prog sp e m bf le id name sg _ [varg] vres
  · exact .eval_Econs le arg .Enil varg [] harg (.eval_Enil le)
  · exact hdecl
  · exact hlookup
  · exact hsem

/-- `SplitLongproof.eval_helper_2`. -/
theorem eval_helper_2 (bf : builtin_function) (le : Letenv)
    (id : Ident) (name : String) (sg : Signature)
    (arg₁ arg₂ : Expr) (varg₁ varg₂ vres : Val)
    (harg₁ : EvalExpr ge sp e m le arg₁ varg₁)
    (harg₂ : EvalExpr ge sp e m le arg₂ varg₂)
    (hdecl : helper_declared prog id name sg)
    (hlookup : lookup_builtin_function name sg = some bf)
    (hsem : builtin_function_sem bf [varg₁, varg₂] = some vres) :
    EvalExpr ge sp e m le
      (.Eexternal id sg (.Econs arg₁ (.Econs arg₂ .Enil))) vres := by
  apply eval_helper prog sp e m bf le id name sg _
    [varg₁, varg₂] vres
  · exact .eval_Econs le arg₁ _ varg₁ [varg₂] harg₁
      (.eval_Econs le arg₂ .Enil varg₂ [] harg₂ (.eval_Enil le))
  · exact hdecl
  · exact hlookup
  · exact hsem

private theorem eval_builtin_1 (bf : builtin_function) (le : Letenv)
    (name : String) (sg : Signature) (arg : Expr) (varg vres : Val)
    (harg : EvalExpr ge sp e m le arg varg)
    (hlookup : lookup_builtin_function name sg = some bf)
    (hsem : builtin_function_sem bf [varg] = some vres) :
    EvalExpr ge sp e m le
      (.Ebuiltin (.EF_builtin name sg) (.Econs arg .Enil)) vres := by
  exact .eval_Ebuiltin le (.EF_builtin name sg) _ [varg] vres
    (.eval_Econs le arg .Enil varg [] harg (.eval_Enil le))
    (by
      simp only [external_call, builtin_or_external_sem, hlookup]
      exact .intro [varg] vres m hsem)

private theorem eval_builtin_2 (bf : builtin_function) (le : Letenv)
    (name : String) (sg : Signature) (arg₁ arg₂ : Expr)
    (varg₁ varg₂ vres : Val)
    (harg₁ : EvalExpr ge sp e m le arg₁ varg₁)
    (harg₂ : EvalExpr ge sp e m le arg₂ varg₂)
    (hlookup : lookup_builtin_function name sg = some bf)
    (hsem : builtin_function_sem bf [varg₁, varg₂] = some vres) :
    EvalExpr ge sp e m le
      (.Ebuiltin (.EF_builtin name sg) (.Econs arg₁ (.Econs arg₂ .Enil))) vres := by
  exact .eval_Ebuiltin le (.EF_builtin name sg) _ [varg₁, varg₂] vres
    (.eval_Econs le arg₁ _ varg₁ [varg₂] harg₁
      (.eval_Econs le arg₂ .Enil varg₂ [] harg₂ (.eval_Enil le)))
    (by
      simp only [external_call, builtin_or_external_sem, hlookup]
      exact .intro [varg₁, varg₂] vres m hsem)

/-- `SplitLongproof.unary_constructor_sound`. -/
def unary_constructor_sound (cstr : Expr → Expr) (sem : Val → Val) : Prop :=
  ∀ le a x, EvalExpr ge sp e m le a x →
    ∃ v, EvalExpr ge sp e m le (cstr a) v ∧ Val.lessdef (sem x) v

/-- `SplitLongproof.binary_constructor_sound`. -/
def binary_constructor_sound (cstr : Expr → Expr → Expr)
    (sem : Val → Val → Val) : Prop :=
  ∀ le a x b y, EvalExpr ge sp e m le a x → EvalExpr ge sp e m le b y →
    ∃ v, EvalExpr ge sp e m le (cstr a b) v ∧ Val.lessdef (sem x y) v

private theorem eval_op0 (le : Letenv) (op : Operation) (v : Val)
    (hop : eval_operation ge sp op [] m = some v) :
    EvalExpr ge sp e m le (.Eop op .Enil) v :=
  .eval_Eop le op .Enil [] v (.eval_Enil le) hop

private theorem eval_op1 (le : Letenv) (op : Operation) (a : Expr)
    (x v : Val) (ha : EvalExpr ge sp e m le a x)
    (hop : eval_operation ge sp op [x] m = some v) :
    EvalExpr ge sp e m le (.Eop op (.Econs a .Enil)) v :=
  .eval_Eop le op _ [x] v
    (.eval_Econs le a .Enil x [] ha (.eval_Enil le)) hop

private theorem eval_op2 (le : Letenv) (op : Operation) (a b : Expr)
    (x y v : Val) (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le b y)
    (hop : eval_operation ge sp op [x, y] m = some v) :
    EvalExpr ge sp e m le (.Eop op (.Econs a (.Econs b .Enil))) v :=
  .eval_Eop le op _ [x, y] v
    (.eval_Econs le a _ x [y] ha
      (.eval_Econs le b .Enil y [] hb (.eval_Enil le))) hop

private theorem eval_letvar_zero (le : Letenv) (v : Val) :
    EvalExpr ge sp e m (v :: le) (.Eletvar 0) v :=
  .eval_Eletvar (v :: le) 0 v rfl

private theorem eval_loword (le : Letenv) (a : Expr) (x : Val)
    (ha : EvalExpr ge sp e m le a x) :
    EvalExpr ge sp e m le (.Eop .Olowlong (.Econs a .Enil)) (Val.loword x) :=
  eval_op1 prog sp e m le .Olowlong a x (Val.loword x) ha rfl

private theorem eval_hiword (le : Letenv) (a : Expr) (x : Val)
    (ha : EvalExpr ge sp e m le a x) :
    EvalExpr ge sp e m le (.Eop .Ohighlong (.Econs a .Enil)) (Val.hiword x) :=
  eval_op1 prog sp e m le .Ohighlong a x (Val.hiword x) ha rfl

private theorem eval_makelong (le : Letenv) (a b : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y) :
    EvalExpr ge sp e m le (.Eop .Omakelong (.Econs a (.Econs b .Enil)))
      (Val.longofwords x y) :=
  eval_op2 prog sp e m le .Omakelong a b x y (Val.longofwords x y) ha hb rfl

private theorem eval_exprlist_two_inv (genv : CminorSel.genv)
    (sp : Val) (e : CminorSel.env) (m : Mem)
    (le : Letenv) (a b : Expr)
    (values : List Val)
    (h : EvalExprList genv sp e m le (.Econs a (.Econs b .Enil)) values) :
    ∃ x y, values = [x, y] ∧ EvalExpr genv sp e m le a x ∧
      EvalExpr genv sp e m le b y := by
  cases h with
  | eval_Econs _ _ _ x tailValues hx htail =>
      cases htail with
      | eval_Econs _ _ _ y tailValues hy hnil =>
          cases hnil
          exact ⟨x, y, rfl, hx, hy⟩

private theorem eval_op_inv (genv : CminorSel.genv)
    (sp : Val) (e : CminorSel.env) (m : Mem) (le : Letenv)
    (op : Operation) (args : ExprList) (v : Val)
    (h : EvalExpr genv sp e m le (.Eop op args) v) :
    ∃ values, EvalExprList genv sp e m le args values ∧
      eval_operation genv sp op values m = some v := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop => exact ⟨values, hargs, hop⟩

private theorem eval_makelong_inv (genv : CminorSel.genv)
    (sp : Val) (e : CminorSel.env) (m : Mem)
    (le : Letenv) (a b : Expr) (v : Val)
    (h : EvalExpr genv sp e m le
      (.Eop .Omakelong (.Econs a (.Econs b .Enil))) v) :
    ∃ x y, EvalExpr genv sp e m le a x ∧ EvalExpr genv sp e m le b y ∧
      v = Val.longofwords x y := by
  obtain ⟨values, hargs, hop⟩ :=
    eval_op_inv genv sp e m le .Omakelong _ v h
  obtain ⟨x, y, rfl, hx, hy⟩ :=
    eval_exprlist_two_inv genv sp e m le a b values hargs
  change some (Val.longofwords x y) = some v at hop
  exact ⟨x, y, hx, hy, (Option.some.inj hop).symm⟩

omit [ExternalCalls] in
private theorem longofwords_eq_long {x y : Val} {n : Int64}
    (h : Val.longofwords x y = .Vlong n) :
    ∃ p q, x = .Vint p ∧ y = .Vint q ∧ n = I64.ofwords p q := by
  cases x <;> cases y <;> simp_all [Val.longofwords]

omit [ExternalCalls] in
private def long_parts (v hi lo : Val) : Prop :=
  match v with
  | .Vlong n => ∃ p q, hi = .Vint p ∧ lo = .Vint q ∧ I64.ofwords p q = n
  | _ => True

omit [ExternalCalls] in
private theorem long_parts_of_words (v hi lo : Val)
    (h : v = Val.longofwords hi lo) : long_parts v hi lo := by
  cases v with
  | Vlong n =>
      obtain ⟨p, q, hhi, hlo, hn⟩ := longofwords_eq_long h.symm
      exact ⟨p, q, hhi, hlo, hn.symm⟩
  | Vundef => trivial
  | Vint n => trivial
  | Vfloat n => trivial
  | Vsingle n => trivial
  | Vptr b ofs => trivial

omit [ExternalCalls] in
private theorem long_parts_hi_low (v : Val) :
    long_parts v (Val.hiword v) (Val.loword v) := by
  cases v with
  | Vlong n =>
      exact ⟨I64.hiword n, I64.loword n, rfl, rfl, I64.ofwords_recompose n⟩
  | Vundef => trivial
  | Vint n => trivial
  | Vfloat n => trivial
  | Vsingle n => trivial
  | Vptr b ofs => trivial

omit [ExternalCalls] in
private theorem splitlong2_sem_lessdef (va vb result : Val)
    (sem : Val → Val → Val)
    (hundef : match va, vb with
      | .Vlong _, .Vlong _ => True
      | _, _ => sem va vb = .Vundef)
    {x₁ x₂ y₁ y₂ : Val}
    (hpa : long_parts va x₁ x₂) (hpb : long_parts vb y₁ y₂)
    (hspec : ∀ p₁ p₂ q₁ q₂,
      x₁ = .Vint p₁ → x₂ = .Vint p₂ →
      y₁ = .Vint q₁ → y₂ = .Vint q₂ →
      result = sem (.Vlong (I64.ofwords p₁ p₂))
        (.Vlong (I64.ofwords q₁ q₂))) :
    Val.lessdef (sem va vb) result := by
  cases va <;> cases vb
  all_goals try { rw [hundef]; exact .lessdef_undef result }
  rename_i na nb
  obtain ⟨p₁, p₂, hx₁, hx₂, hna⟩ := hpa
  obtain ⟨q₁, q₂, hy₁, hy₂, hnb⟩ := hpb
  rw [← hna, ← hnb, hspec p₁ p₂ q₁ q₂ hx₁ hx₂ hy₁ hy₂]
  exact .lessdef_refl _

omit [ExternalCalls] in
private theorem sem_undef_lessdef (sem : Val → Val) (v : Val)
    (h : sem v = .Vundef) (target : Val) : Val.lessdef (sem v) target := by
  rw [h]
  exact .lessdef_undef target

/-! ## Splitting long values -/

omit [ExternalCalls] in
private theorem splitlong_sem_lessdef (x y v result : Val) (sem : Val → Val)
    (hundef : match v with | .Vlong _ => True | _ => sem v = .Vundef)
    (hv : v = Val.longofwords x y)
    (hspec : ∀ p q, x = .Vint p → y = .Vint q →
      result = sem (.Vlong (I64.ofwords p q))) :
    Val.lessdef (sem v) result := by
  cases v with
  | Vlong n =>
      obtain ⟨p, q, hx, hy, hn⟩ := longofwords_eq_long hv.symm
      rw [hn, hspec p q hx hy]
      exact .lessdef_refl _
  | Vundef => rw [hundef]; exact .lessdef_undef result
  | Vint n => rw [hundef]; exact .lessdef_undef result
  | Vfloat n => rw [hundef]; exact .lessdef_undef result
  | Vsingle n => rw [hundef]; exact .lessdef_undef result
  | Vptr b ofs => rw [hundef]; exact .lessdef_undef result

private theorem eval_splitlong_makelong (le : Letenv) (hi lo : Expr)
    (f : Expr → Expr → Expr) (v : Val) (sem : Val → Val)
    (hexec : ∀ le a b x y,
      EvalExpr ge sp e m le a x → EvalExpr ge sp e m le b y →
      ∃ v, EvalExpr ge sp e m le (f a b) v ∧
        ∀ p q, x = .Vint p → y = .Vint q →
          v = sem (.Vlong (I64.ofwords p q)))
    (hundef : match v with | .Vlong _ => True | _ => sem v = .Vundef)
    (ha : EvalExpr ge sp e m le
      (.Eop .Omakelong (.Econs hi (.Econs lo .Enil))) v) :
    ∃ result, EvalExpr ge sp e m le (f hi lo) result ∧
      Val.lessdef (sem v) result := by
  obtain ⟨values, hargs, hop⟩ :=
    eval_op_inv ge sp e m le .Omakelong _ v ha
  obtain ⟨x, y, rfl, hx, hy⟩ :=
    eval_exprlist_two_inv ge sp e m le hi lo values hargs
  change some (Val.longofwords x y) = some v at hop
  have hv : v = Val.longofwords x y := (Option.some.inj hop).symm
  obtain ⟨result, hresult, hspec⟩ := hexec le hi lo x y hx hy
  exact ⟨result, hresult,
    splitlong_sem_lessdef x y v result sem hundef hv hspec⟩

private theorem eval_splitlong_fallback (le : Letenv) (a : Expr)
    (f : Expr → Expr → Expr) (v : Val) (sem : Val → Val)
    (hexec : ∀ le a b x y,
      EvalExpr ge sp e m le a x → EvalExpr ge sp e m le b y →
      ∃ v, EvalExpr ge sp e m le (f a b) v ∧
        ∀ p q, x = .Vint p → y = .Vint q →
          v = sem (.Vlong (I64.ofwords p q)))
    (hundef : match v with | .Vlong _ => True | _ => sem v = .Vundef)
    (ha : EvalExpr ge sp e m le a v) :
    let high : Expr := .Eop .Ohighlong (.Econs (.Eletvar 0) .Enil)
    let low : Expr := .Eop .Olowlong (.Econs (.Eletvar 0) .Enil)
    ∃ result, EvalExpr ge sp e m le (.Elet a (f high low)) result ∧
      Val.lessdef (sem v) result := by
  dsimp only
  let high : Expr := .Eop .Ohighlong (.Econs (.Eletvar 0) .Enil)
  let low : Expr := .Eop .Olowlong (.Econs (.Eletvar 0) .Enil)
  have hv0 : EvalExpr ge sp e m (v :: le) (.Eletvar 0) v :=
    eval_letvar_zero prog sp e m le v
  have hhigh : EvalExpr ge sp e m (v :: le) high (Val.hiword v) :=
    eval_hiword prog sp e m (v :: le) (.Eletvar 0) v hv0
  have hlow : EvalExpr ge sp e m (v :: le) low (Val.loword v) :=
    eval_loword prog sp e m (v :: le) (.Eletvar 0) v hv0
  obtain ⟨result, hresult, hspec⟩ :=
    hexec (v :: le) high low (Val.hiword v) (Val.loword v) hhigh hlow
  refine ⟨result, .eval_Elet le a (f high low) v result ha hresult, ?_⟩
  cases v with
  | Vlong n =>
      rw [hspec (I64.hiword n) (I64.loword n) rfl rfl,
        I64.ofwords_recompose]
      exact .lessdef_refl _
  | Vundef => exact sem_undef_lessdef _ _ hundef result
  | Vint n => exact sem_undef_lessdef _ _ hundef result
  | Vfloat n => exact sem_undef_lessdef _ _ hundef result
  | Vsingle n => exact sem_undef_lessdef _ _ hundef result
  | Vptr b ofs => exact sem_undef_lessdef _ _ hundef result

/-- `SplitLongproof.eval_splitlong`. -/
theorem eval_splitlong (le : Letenv) (a : Expr) (f : Expr → Expr → Expr)
    (v : Val) (sem : Val → Val)
    (hexec : ∀ le a b x y,
      EvalExpr ge sp e m le a x → EvalExpr ge sp e m le b y →
      ∃ v, EvalExpr ge sp e m le (f a b) v ∧
        ∀ p q, x = .Vint p → y = .Vint q →
          v = sem (.Vlong (I64.ofwords p q)))
    (hundef : match v with | .Vlong _ => True | _ => sem v = .Vundef)
    (ha : EvalExpr ge sp e m le a v) :
    ∃ v', EvalExpr ge sp e m le (splitlong a f) v' ∧
      Val.lessdef (sem v) v' := by
  by_cases hshape : ∃ hi lo,
      a = .Eop .Omakelong (.Econs hi (.Econs lo .Enil))
  · obtain ⟨hi, lo, hshape⟩ := hshape
    have ha' : EvalExpr ge sp e m le
        (.Eop .Omakelong (.Econs hi (.Econs lo .Enil))) v := by
      exact hshape ▸ ha
    have hspl : splitlong a f = f hi lo := by
      rw [hshape]
      exact splitlong.eq_1 f hi lo
    obtain ⟨result, hresult, hless⟩ :=
      eval_splitlong_makelong prog sp e m le hi lo f v sem
        hexec hundef ha'
    exact ⟨result, hspl.symm ▸ hresult, hless⟩
  · have hnot : ∀ hi lo,
        a = .Eop .Omakelong (.Econs hi (.Econs lo .Enil)) → False := by
      intro hi lo heq
      exact hshape ⟨hi, lo, heq⟩
    have hspl := splitlong.eq_2 a f hnot
    obtain ⟨result, hresult, hless⟩ :=
      eval_splitlong_fallback prog sp e m le a f v sem hexec hundef ha
    exact ⟨result, hspl.symm ▸ hresult, hless⟩

/-- `SplitLongproof.eval_splitlong_strict`. -/
theorem eval_splitlong_strict (le : Letenv) (a : Expr)
    (f : Expr → Expr → Expr) (va : Int64) (v : Val)
    (ha : EvalExpr ge sp e m le a (.Vlong va))
    (hf : ∀ le a₁ a₂,
      EvalExpr ge sp e m le a₁ (.Vint (I64.hiword va)) →
      EvalExpr ge sp e m le a₂ (.Vint (I64.loword va)) →
      EvalExpr ge sp e m le (f a₁ a₂) v) :
    EvalExpr ge sp e m le (splitlong a f) v := by
  by_cases hshape : ∃ hi lo,
      a = .Eop .Omakelong (.Econs hi (.Econs lo .Enil))
  · obtain ⟨hi, lo, hshape⟩ := hshape
    have ha' : EvalExpr ge sp e m le
        (.Eop .Omakelong (.Econs hi (.Econs lo .Enil))) (.Vlong va) := by
      exact hshape ▸ ha
    have hspl : splitlong a f = f hi lo := by
      rw [hshape]
      exact splitlong.eq_1 f hi lo
    obtain ⟨values, hargs, hop⟩ :=
      eval_op_inv ge sp e m le .Omakelong _ (.Vlong va) ha'
    obtain ⟨x, y, rfl, hx, hy⟩ :=
      eval_exprlist_two_inv ge sp e m le hi lo values hargs
    change some (Val.longofwords x y) = some (.Vlong va) at hop
    have hv : .Vlong va = Val.longofwords x y := (Option.some.inj hop).symm
    obtain ⟨p, q, rfl, rfl, hva⟩ := longofwords_eq_long hv.symm
    subst va
    rw [I64.hi_ofwords, I64.lo_ofwords] at hf
    exact hspl.symm ▸ hf le hi lo hx hy
  · have hnot : ∀ hi lo,
        a = .Eop .Omakelong (.Econs hi (.Econs lo .Enil)) → False := by
      intro hi lo heq
      exact hshape ⟨hi, lo, heq⟩
    rw [splitlong.eq_2 a f hnot]
    let high : Expr := .Eop .Ohighlong (.Econs (.Eletvar 0) .Enil)
    let low : Expr := .Eop .Olowlong (.Econs (.Eletvar 0) .Enil)
    have hv0 : EvalExpr ge sp e m (.Vlong va :: le) (.Eletvar 0) (.Vlong va) :=
      eval_letvar_zero prog sp e m le (.Vlong va)
    have hhigh : EvalExpr ge sp e m (.Vlong va :: le) high
        (.Vint (I64.hiword va)) :=
      eval_hiword prog sp e m _ _ _ hv0
    have hlow : EvalExpr ge sp e m (.Vlong va :: le) low
        (.Vint (I64.loword va)) :=
      eval_loword prog sp e m _ _ _ hv0
    exact .eval_Elet le a (f high low) (.Vlong va) v ha
      (hf (.Vlong va :: le) high low hhigh hlow)

/-- `SplitLongproof.eval_splitlong2`. -/
theorem eval_splitlong2 (le : Letenv) (a b : Expr)
    (f : Expr → Expr → Expr → Expr → Expr)
    (va vb : Val) (sem : Val → Val → Val)
    (hexec : ∀ le a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂,
      EvalExpr ge sp e m le a₁ x₁ → EvalExpr ge sp e m le a₂ x₂ →
      EvalExpr ge sp e m le b₁ y₁ → EvalExpr ge sp e m le b₂ y₂ →
      ∃ v, EvalExpr ge sp e m le (f a₁ a₂ b₁ b₂) v ∧
        ∀ p₁ p₂ q₁ q₂,
          x₁ = .Vint p₁ → x₂ = .Vint p₂ →
          y₁ = .Vint q₁ → y₂ = .Vint q₂ →
          v = sem (.Vlong (I64.ofwords p₁ p₂))
            (.Vlong (I64.ofwords q₁ q₂)))
    (hundef : match va, vb with
      | .Vlong _, .Vlong _ => True
      | _, _ => sem va vb = .Vundef)
    (ha : EvalExpr ge sp e m le a va)
    (hb : EvalExpr ge sp e m le b vb) :
    ∃ v, EvalExpr ge sp e m le (splitlong2 a b f) v ∧
      Val.lessdef (sem va vb) v := by
  by_cases hsa : ∃ hi lo,
    a = .Eop .Omakelong (.Econs hi (.Econs lo .Enil))
  · obtain ⟨ahi, alo, hsa⟩ := hsa
    have ha' : EvalExpr ge sp e m le
        (.Eop .Omakelong (.Econs ahi (.Econs alo .Enil))) va := hsa ▸ ha
    obtain ⟨x₁, x₂, hx₁, hx₂, hva⟩ :=
      eval_makelong_inv ge sp e m le ahi alo va ha'
    by_cases hsb : ∃ hi lo,
      b = .Eop .Omakelong (.Econs hi (.Econs lo .Enil))
    · obtain ⟨bhi, blo, hsb⟩ := hsb
      have hb' : EvalExpr ge sp e m le
          (.Eop .Omakelong (.Econs bhi (.Econs blo .Enil))) vb := hsb ▸ hb
      obtain ⟨y₁, y₂, hy₁, hy₂, hvb⟩ :=
        eval_makelong_inv ge sp e m le bhi blo vb hb'
      obtain ⟨result, hresult, hspec⟩ :=
        hexec le ahi alo bhi blo x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂
      have hspl : splitlong2 a b f = f ahi alo bhi blo := by
        rw [hsa, hsb]
        exact splitlong2.eq_1 f ahi alo bhi blo
      exact ⟨result, hspl.symm ▸ hresult,
        splitlong2_sem_lessdef va vb result sem hundef
          (long_parts_of_words va x₁ x₂ hva)
          (long_parts_of_words vb y₁ y₂ hvb) hspec⟩
    · have hnotb : ∀ hi lo,
          b = .Eop .Omakelong (.Econs hi (.Econs lo .Enil)) → False := by
        intro hi lo heq
        exact hsb ⟨hi, lo, heq⟩
      let high : Expr := .Eop .Ohighlong (.Econs (.Eletvar 0) .Enil)
      let low : Expr := .Eop .Olowlong (.Econs (.Eletvar 0) .Enil)
      have hv0 : EvalExpr ge sp e m (vb :: le) (.Eletvar 0) vb :=
        eval_letvar_zero prog sp e m le vb
      have hy₁ : EvalExpr ge sp e m (vb :: le) high (Val.hiword vb) :=
        eval_hiword prog sp e m _ _ _ hv0
      have hy₂ : EvalExpr ge sp e m (vb :: le) low (Val.loword vb) :=
        eval_loword prog sp e m _ _ _ hv0
      have hx₁' := CminorSel.eval_lift (w := vb) hx₁
      have hx₂' := CminorSel.eval_lift (w := vb) hx₂
      obtain ⟨result, hresult, hspec⟩ :=
        hexec (vb :: le) (lift ahi) (lift alo) high low
          x₁ x₂ (Val.hiword vb) (Val.loword vb) hx₁' hx₂' hy₁ hy₂
      have heval : EvalExpr ge sp e m le
          (.Elet b (f (lift ahi) (lift alo) high low)) result :=
        .eval_Elet le b _ vb result hb hresult
      have hspl : splitlong2 a b f =
          .Elet b (f (lift ahi) (lift alo) high low) := by
        rw [hsa]
        simpa only [high, low] using splitlong2.eq_2 b f ahi alo hnotb
      exact ⟨result, hspl.symm ▸ heval,
        splitlong2_sem_lessdef va vb result sem hundef
          (long_parts_of_words va x₁ x₂ hva)
          (long_parts_hi_low vb) hspec⟩
  · have hnota : ∀ hi lo,
        a = .Eop .Omakelong (.Econs hi (.Econs lo .Enil)) → False := by
      intro hi lo heq
      exact hsa ⟨hi, lo, heq⟩
    by_cases hsb : ∃ hi lo,
      b = .Eop .Omakelong (.Econs hi (.Econs lo .Enil))
    · obtain ⟨bhi, blo, hsb⟩ := hsb
      have hb' : EvalExpr ge sp e m le
          (.Eop .Omakelong (.Econs bhi (.Econs blo .Enil))) vb := hsb ▸ hb
      obtain ⟨y₁, y₂, hy₁, hy₂, hvb⟩ :=
        eval_makelong_inv ge sp e m le bhi blo vb hb'
      let high : Expr := .Eop .Ohighlong (.Econs (.Eletvar 0) .Enil)
      let low : Expr := .Eop .Olowlong (.Econs (.Eletvar 0) .Enil)
      have hv0 : EvalExpr ge sp e m (va :: le) (.Eletvar 0) va :=
        eval_letvar_zero prog sp e m le va
      have hx₁ : EvalExpr ge sp e m (va :: le) high (Val.hiword va) :=
        eval_hiword prog sp e m _ _ _ hv0
      have hx₂ : EvalExpr ge sp e m (va :: le) low (Val.loword va) :=
        eval_loword prog sp e m _ _ _ hv0
      have hy₁' := CminorSel.eval_lift (w := va) hy₁
      have hy₂' := CminorSel.eval_lift (w := va) hy₂
      obtain ⟨result, hresult, hspec⟩ :=
        hexec (va :: le) high low (lift bhi) (lift blo)
          (Val.hiword va) (Val.loword va) y₁ y₂ hx₁ hx₂ hy₁' hy₂'
      have heval : EvalExpr ge sp e m le
          (.Elet a (f high low (lift bhi) (lift blo))) result :=
        .eval_Elet le a _ va result ha hresult
      have hspl : splitlong2 a b f =
          .Elet a (f high low (lift bhi) (lift blo)) := by
        rw [hsb]
        simpa only [high, low] using splitlong2.eq_3 a f bhi blo hnota
      exact ⟨result, hspl.symm ▸ heval,
        splitlong2_sem_lessdef va vb result sem hundef
          (long_parts_hi_low va)
          (long_parts_of_words vb y₁ y₂ hvb) hspec⟩
    · have hnotb : ∀ hi lo,
          b = .Eop .Omakelong (.Econs hi (.Econs lo .Enil)) → False := by
        intro hi lo heq
        exact hsb ⟨hi, lo, heq⟩
      let ahigh : Expr := .Eop .Ohighlong (.Econs (.Eletvar 1) .Enil)
      let alow : Expr := .Eop .Olowlong (.Econs (.Eletvar 1) .Enil)
      let bhigh : Expr := .Eop .Ohighlong (.Econs (.Eletvar 0) .Enil)
      let blow : Expr := .Eop .Olowlong (.Econs (.Eletvar 0) .Enil)
      have hb' : EvalExpr ge sp e m (va :: le) (lift b) vb :=
        CminorSel.eval_lift (w := va) hb
      have hva1 : EvalExpr ge sp e m (vb :: va :: le) (.Eletvar 1) va :=
        .eval_Eletvar (vb :: va :: le) 1 va rfl
      have hvb0 : EvalExpr ge sp e m (vb :: va :: le) (.Eletvar 0) vb :=
        eval_letvar_zero prog sp e m (va :: le) vb
      have hax₁ : EvalExpr ge sp e m (vb :: va :: le) ahigh (Val.hiword va) :=
        eval_hiword prog sp e m _ _ _ hva1
      have hax₂ : EvalExpr ge sp e m (vb :: va :: le) alow (Val.loword va) :=
        eval_loword prog sp e m _ _ _ hva1
      have hby₁ : EvalExpr ge sp e m (vb :: va :: le) bhigh (Val.hiword vb) :=
        eval_hiword prog sp e m _ _ _ hvb0
      have hby₂ : EvalExpr ge sp e m (vb :: va :: le) blow (Val.loword vb) :=
        eval_loword prog sp e m _ _ _ hvb0
      obtain ⟨result, hresult, hspec⟩ :=
        hexec (vb :: va :: le) ahigh alow bhigh blow
          (Val.hiword va) (Val.loword va) (Val.hiword vb) (Val.loword vb)
          hax₁ hax₂ hby₁ hby₂
      have heval : EvalExpr ge sp e m le
          (.Elet a (.Elet (lift b) (f ahigh alow bhigh blow))) result :=
        .eval_Elet le a _ va result ha
          (.eval_Elet (va :: le) (lift b) _ vb result hb' hresult)
      have hboth : ∀ ahi alo bhi blo,
          a = .Eop .Omakelong (.Econs ahi (.Econs alo .Enil)) →
          b = .Eop .Omakelong (.Econs bhi (.Econs blo .Enil)) → False := by
        intro ahi alo bhi blo hea _
        exact hnota ahi alo hea
      have hspl : splitlong2 a b f =
          .Elet a (.Elet (lift b) (f ahigh alow bhigh blow)) := by
        simpa only [ahigh, alow, bhigh, blow] using
          splitlong2.eq_4 a b f hnota hnotb hboth
      exact ⟨result, hspl.symm ▸ heval,
        splitlong2_sem_lessdef va vb result sem hundef
          (long_parts_hi_low va) (long_parts_hi_low vb) hspec⟩

private theorem eval_makelong_parts_strict (le : Letenv) (hi lo : Expr)
    (n : Int64)
    (h : EvalExpr ge sp e m le
      (.Eop .Omakelong (.Econs hi (.Econs lo .Enil))) (.Vlong n)) :
    EvalExpr ge sp e m le hi (.Vint (I64.hiword n)) ∧
      EvalExpr ge sp e m le lo (.Vint (I64.loword n)) := by
  obtain ⟨x, y, hx, hy, hv⟩ :=
    eval_makelong_inv ge sp e m le hi lo (.Vlong n) h
  obtain ⟨p, q, hxp, hyq, hn⟩ := longofwords_eq_long hv.symm
  rw [hxp] at hx
  rw [hyq] at hy
  rw [hn, I64.hi_ofwords, I64.lo_ofwords]
  exact ⟨hx, hy⟩

/-- `SplitLongproof.eval_splitlong2_strict`. -/
theorem eval_splitlong2_strict (le : Letenv) (a b : Expr)
    (f : Expr → Expr → Expr → Expr → Expr)
    (va vb : Int64) (v : Val)
    (ha : EvalExpr ge sp e m le a (.Vlong va))
    (hb : EvalExpr ge sp e m le b (.Vlong vb))
    (hf : ∀ le a₁ a₂ b₁ b₂,
      EvalExpr ge sp e m le a₁ (.Vint (I64.hiword va)) →
      EvalExpr ge sp e m le a₂ (.Vint (I64.loword va)) →
      EvalExpr ge sp e m le b₁ (.Vint (I64.hiword vb)) →
      EvalExpr ge sp e m le b₂ (.Vint (I64.loword vb)) →
      EvalExpr ge sp e m le b₂ (.Vint (I64.loword vb)) →
      EvalExpr ge sp e m le (f a₁ a₂ b₁ b₂) v) :
    EvalExpr ge sp e m le (splitlong2 a b f) v := by
  by_cases hsa : ∃ hi lo,
    a = .Eop .Omakelong (.Econs hi (.Econs lo .Enil))
  · obtain ⟨ahi, alo, hsa⟩ := hsa
    have ha' : EvalExpr ge sp e m le
        (.Eop .Omakelong (.Econs ahi (.Econs alo .Enil))) (.Vlong va) := hsa ▸ ha
    obtain ⟨hahi, halo⟩ :=
      eval_makelong_parts_strict prog sp e m le ahi alo va ha'
    by_cases hsb : ∃ hi lo,
      b = .Eop .Omakelong (.Econs hi (.Econs lo .Enil))
    · obtain ⟨bhi, blo, hsb⟩ := hsb
      have hb' : EvalExpr ge sp e m le
          (.Eop .Omakelong (.Econs bhi (.Econs blo .Enil))) (.Vlong vb) := hsb ▸ hb
      obtain ⟨hbhi, hblo⟩ :=
        eval_makelong_parts_strict prog sp e m le bhi blo vb hb'
      have hspl : splitlong2 a b f = f ahi alo bhi blo := by
        rw [hsa, hsb]
        exact splitlong2.eq_1 f ahi alo bhi blo
      exact hspl.symm ▸ hf le ahi alo bhi blo hahi halo hbhi hblo hblo
    · have hnotb : ∀ hi lo,
          b = .Eop .Omakelong (.Econs hi (.Econs lo .Enil)) → False := by
        intro hi lo heq
        exact hsb ⟨hi, lo, heq⟩
      let high : Expr := .Eop .Ohighlong (.Econs (.Eletvar 0) .Enil)
      let low : Expr := .Eop .Olowlong (.Econs (.Eletvar 0) .Enil)
      have hv0 : EvalExpr ge sp e m (.Vlong vb :: le) (.Eletvar 0) (.Vlong vb) :=
        eval_letvar_zero prog sp e m le (.Vlong vb)
      have hbhi : EvalExpr ge sp e m (.Vlong vb :: le) high
          (.Vint (I64.hiword vb)) := eval_hiword prog sp e m _ _ _ hv0
      have hblo : EvalExpr ge sp e m (.Vlong vb :: le) low
          (.Vint (I64.loword vb)) := eval_loword prog sp e m _ _ _ hv0
      have hahi' := CminorSel.eval_lift (w := .Vlong vb) hahi
      have halo' := CminorSel.eval_lift (w := .Vlong vb) halo
      have hbody := hf (.Vlong vb :: le) (lift ahi) (lift alo) high low
        hahi' halo' hbhi hblo hblo
      have heval : EvalExpr ge sp e m le
          (.Elet b (f (lift ahi) (lift alo) high low)) v :=
        .eval_Elet le b _ (.Vlong vb) v hb hbody
      have hspl : splitlong2 a b f =
          .Elet b (f (lift ahi) (lift alo) high low) := by
        rw [hsa]
        simpa only [high, low] using splitlong2.eq_2 b f ahi alo hnotb
      exact hspl.symm ▸ heval

  · have hnota : ∀ hi lo,
        a = .Eop .Omakelong (.Econs hi (.Econs lo .Enil)) → False := by
      intro hi lo heq
      exact hsa ⟨hi, lo, heq⟩
    by_cases hsb : ∃ hi lo,
      b = .Eop .Omakelong (.Econs hi (.Econs lo .Enil))
    · obtain ⟨bhi, blo, hsb⟩ := hsb
      have hb' : EvalExpr ge sp e m le
          (.Eop .Omakelong (.Econs bhi (.Econs blo .Enil))) (.Vlong vb) := hsb ▸ hb
      obtain ⟨hbhi, hblo⟩ :=
        eval_makelong_parts_strict prog sp e m le bhi blo vb hb'
      let high : Expr := .Eop .Ohighlong (.Econs (.Eletvar 0) .Enil)
      let low : Expr := .Eop .Olowlong (.Econs (.Eletvar 0) .Enil)
      have hv0 : EvalExpr ge sp e m (.Vlong va :: le) (.Eletvar 0) (.Vlong va) :=
        eval_letvar_zero prog sp e m le (.Vlong va)
      have hahi : EvalExpr ge sp e m (.Vlong va :: le) high
          (.Vint (I64.hiword va)) := eval_hiword prog sp e m _ _ _ hv0
      have halo : EvalExpr ge sp e m (.Vlong va :: le) low
          (.Vint (I64.loword va)) := eval_loword prog sp e m _ _ _ hv0
      have hbhi' := CminorSel.eval_lift (w := .Vlong va) hbhi
      have hblo' := CminorSel.eval_lift (w := .Vlong va) hblo
      have hbody := hf (.Vlong va :: le) high low (lift bhi) (lift blo)
        hahi halo hbhi' hblo' hblo'
      have heval : EvalExpr ge sp e m le
          (.Elet a (f high low (lift bhi) (lift blo))) v :=
        .eval_Elet le a _ (.Vlong va) v ha hbody
      have hspl : splitlong2 a b f =
          .Elet a (f high low (lift bhi) (lift blo)) := by
        rw [hsb]
        simpa only [high, low] using splitlong2.eq_3 a f bhi blo hnota
      exact hspl.symm ▸ heval
    · have hnotb : ∀ hi lo,
          b = .Eop .Omakelong (.Econs hi (.Econs lo .Enil)) → False := by
        intro hi lo heq
        exact hsb ⟨hi, lo, heq⟩
      let ahigh : Expr := .Eop .Ohighlong (.Econs (.Eletvar 1) .Enil)
      let alow : Expr := .Eop .Olowlong (.Econs (.Eletvar 1) .Enil)
      let bhigh : Expr := .Eop .Ohighlong (.Econs (.Eletvar 0) .Enil)
      let blow : Expr := .Eop .Olowlong (.Econs (.Eletvar 0) .Enil)
      have hb' : EvalExpr ge sp e m (.Vlong va :: le) (lift b) (.Vlong vb) :=
        CminorSel.eval_lift (w := .Vlong va) hb
      have hva1 : EvalExpr ge sp e m (.Vlong vb :: .Vlong va :: le)
          (.Eletvar 1) (.Vlong va) := .eval_Eletvar _ 1 _ rfl
      have hvb0 : EvalExpr ge sp e m (.Vlong vb :: .Vlong va :: le)
          (.Eletvar 0) (.Vlong vb) := eval_letvar_zero prog sp e m _ _
      have hahi : EvalExpr ge sp e m (.Vlong vb :: .Vlong va :: le) ahigh
          (.Vint (I64.hiword va)) := eval_hiword prog sp e m _ _ _ hva1
      have halo : EvalExpr ge sp e m (.Vlong vb :: .Vlong va :: le) alow
          (.Vint (I64.loword va)) := eval_loword prog sp e m _ _ _ hva1
      have hbhi : EvalExpr ge sp e m (.Vlong vb :: .Vlong va :: le) bhigh
          (.Vint (I64.hiword vb)) := eval_hiword prog sp e m _ _ _ hvb0
      have hblo : EvalExpr ge sp e m (.Vlong vb :: .Vlong va :: le) blow
          (.Vint (I64.loword vb)) := eval_loword prog sp e m _ _ _ hvb0
      have hbody := hf (.Vlong vb :: .Vlong va :: le) ahigh alow bhigh blow
        hahi halo hbhi hblo hblo
      have heval : EvalExpr ge sp e m le
          (.Elet a (.Elet (lift b) (f ahigh alow bhigh blow))) v :=
        .eval_Elet le a _ (.Vlong va) v ha
          (.eval_Elet (.Vlong va :: le) (lift b) _ (.Vlong vb) v hb' hbody)
      have hboth : ∀ ahi alo bhi blo,
          a = .Eop .Omakelong (.Econs ahi (.Econs alo .Enil)) →
          b = .Eop .Omakelong (.Econs bhi (.Econs blo .Enil)) → False := by
        intro ahi alo bhi blo hea _
        exact hnota ahi alo hea
      have hspl : splitlong2 a b f =
          .Elet a (.Elet (lift b) (f ahigh alow bhigh blow)) := by
        simpa only [ahigh, alow, bhigh, blow] using
          splitlong2.eq_4 a b f hnota hnotb hboth
      exact hspl.symm ▸ heval

/-! ## Basic long constructors -/

private theorem eval_intconst (le : Letenv) (n : Int32) :
    EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) (.Vint n) :=
  eval_op0 prog sp e m le (.Ointconst n) (.Vint n) rfl

private theorem eval_intconst_inv (le : Letenv) (n : Int32) (v : Val)
    (h : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) v) :
    v = .Vint n := by
  obtain ⟨values, hargs, hop⟩ := eval_op_inv ge sp e m le (.Ointconst n) .Enil v h
  cases hargs
  change some (.Vint n) = some v at hop
  exact (Option.some.inj hop).symm

/-- `SplitLongproof.is_longconst_sound`. -/
theorem is_longconst_sound (le : Letenv) (a : Expr) (x : Val) (n : Int64)
    (hlc : is_longconst a = some n)
    (ha : EvalExpr ge sp e m le a x) : x = .Vlong n := by
  by_cases hshape : ∃ hi lo,
    a = .Eop .Omakelong
      (.Econs (.Eop (.Ointconst hi) .Enil)
        (.Econs (.Eop (.Ointconst lo) .Enil) .Enil))
  · obtain ⟨hi, lo, hshape⟩ := hshape
    rw [hshape, is_longconst.eq_1] at hlc
    have hn : n = I64.ofwords hi lo := (Option.some.inj hlc).symm
    have ha' : EvalExpr ge sp e m le
        (.Eop .Omakelong
          (.Econs (.Eop (.Ointconst hi) .Enil)
            (.Econs (.Eop (.Ointconst lo) .Enil) .Enil))) x := hshape ▸ ha
    obtain ⟨vhi, vlo, hhi, hlo, hx⟩ :=
      eval_makelong_inv ge sp e m le _ _ x ha'
    have hvhi := eval_intconst_inv prog sp e m le hi vhi hhi
    have hvlo := eval_intconst_inv prog sp e m le lo vlo hlo
    rw [hx, hvhi, hvlo, Val.longofwords, hn]
  · have hnot : ∀ hi lo,
        a = .Eop .Omakelong
          (.Econs (.Eop (.Ointconst hi) .Enil)
            (.Econs (.Eop (.Ointconst lo) .Enil) .Enil)) → False := by
      intro hi lo heq
      exact hshape ⟨hi, lo, heq⟩
    rw [is_longconst.eq_2 a hnot] at hlc
    cases hlc

/-- `SplitLongproof.is_longconst_zero_sound`. -/
theorem is_longconst_zero_sound (le : Letenv) (a : Expr) (x : Val)
    (hzero : is_longconst_zero a = true)
    (ha : EvalExpr ge sp e m le a x) : x = .Vlong I64.zero := by
  unfold is_longconst_zero at hzero
  cases hlc : is_longconst a with
  | none => simp only [hlc, Bool.false_eq_true] at hzero
  | some n =>
      simp only [hlc] at hzero
      have hn : n = I64.zero := by
        exact I64.same_if_eq n I64.zero hzero
      rw [← hn]
      exact is_longconst_sound prog sp e m le a x n hlc ha

omit [ExternalCalls] in
private theorem loword_longofwords_lessdef (x y : Val) :
    Val.lessdef (Val.loword (Val.longofwords x y)) y := by
  cases x <;> cases y <;>
    simp only [Val.longofwords, Val.loword, I64.lo_ofwords]
  all_goals first | exact .lessdef_refl _ | exact .lessdef_undef _

omit [ExternalCalls] in
private theorem hiword_longofwords_lessdef (x y : Val) :
    Val.lessdef (Val.hiword (Val.longofwords x y)) x := by
  cases x <;> cases y <;>
    simp only [Val.longofwords, Val.hiword, I64.hi_ofwords]
  all_goals first | exact .lessdef_refl _ | exact .lessdef_undef _

/-- `SplitLongproof.eval_lowlong`. -/
theorem eval_lowlong :
    unary_constructor_sound prog sp e m lowlong Val.loword := by
  intro le a x ha
  by_cases hshape : ∃ hi lo,
    a = .Eop .Omakelong (.Econs hi (.Econs lo .Enil))
  · obtain ⟨hi, lo, hshape⟩ := hshape
    have ha' : EvalExpr ge sp e m le
        (.Eop .Omakelong (.Econs hi (.Econs lo .Enil))) x := hshape ▸ ha
    obtain ⟨vhi, vlo, hhi, hlo, hx⟩ :=
      eval_makelong_inv ge sp e m le hi lo x ha'
    have heq : lowlong a = lo := by rw [hshape]; exact lowlong.eq_1 hi lo
    exact ⟨vlo, heq.symm ▸ hlo, hx ▸ loword_longofwords_lessdef vhi vlo⟩
  · have hnot : ∀ hi lo,
        a = .Eop .Omakelong (.Econs hi (.Econs lo .Enil)) → False := by
      intro hi lo heq
      exact hshape ⟨hi, lo, heq⟩
    have heq := lowlong.eq_2 a hnot
    exact ⟨Val.loword x,
      heq.symm ▸ eval_loword prog sp e m le a x ha, .lessdef_refl _⟩

/-- `SplitLongproof.eval_highlong`. -/
theorem eval_highlong :
    unary_constructor_sound prog sp e m highlong Val.hiword := by
  intro le a x ha
  by_cases hshape : ∃ hi lo,
    a = .Eop .Omakelong (.Econs hi (.Econs lo .Enil))
  · obtain ⟨hi, lo, hshape⟩ := hshape
    have ha' : EvalExpr ge sp e m le
        (.Eop .Omakelong (.Econs hi (.Econs lo .Enil))) x := hshape ▸ ha
    obtain ⟨vhi, vlo, hhi, hlo, hx⟩ :=
      eval_makelong_inv ge sp e m le hi lo x ha'
    have heq : highlong a = hi := by rw [hshape]; exact highlong.eq_1 hi lo
    exact ⟨vhi, heq.symm ▸ hhi, hx ▸ hiword_longofwords_lessdef vhi vlo⟩
  · have hnot : ∀ hi lo,
        a = .Eop .Omakelong (.Econs hi (.Econs lo .Enil)) → False := by
      intro hi lo heq
      exact hshape ⟨hi, lo, heq⟩
    have heq := highlong.eq_2 a hnot
    exact ⟨Val.hiword x,
      heq.symm ▸ eval_hiword prog sp e m le a x ha, .lessdef_refl _⟩

/-- `SplitLongproof.eval_longconst`. -/
theorem eval_longconst (le : Letenv) (n : Int64) :
    EvalExpr ge sp e m le (longconst n) (.Vlong n) := by
  have h := eval_makelong prog sp e m le
    (.Eop (.Ointconst (I64.hiword n)) .Enil)
    (.Eop (.Ointconst (I64.loword n)) .Enil)
    (.Vint (I64.hiword n)) (.Vint (I64.loword n))
    (eval_intconst prog sp e m le (I64.hiword n))
    (eval_intconst prog sp e m le (I64.loword n))
  simpa only [longconst, makelong, Val.longofwords, I64.ofwords_recompose] using h

/-- `SplitLongproof.eval_intoflong`. -/
theorem eval_intoflong :
    unary_constructor_sound prog sp e m intoflong Val.loword := by
  simpa only [unary_constructor_sound, intoflong] using
    eval_lowlong prog sp e m

omit [ExternalCalls] in
private theorem repr_unsigned32_ofwords (n : Int32) :
    I64.repr (I32.unsigned n) = I64.ofwords I32.zero n := by
  rw [I64.ofwords_add]
  congr 1
  simp [I32.unsigned, I32.zero, I32.repr]

/-- `SplitLongproof.eval_longofintu`. -/
theorem eval_longofintu :
    unary_constructor_sound prog sp e m longofintu Val.longofintu := by
  intro le a x ha
  have heval := eval_makelong prog sp e m le
    (.Eop (.Ointconst I32.zero) .Enil) a (.Vint I32.zero) x
    (eval_intconst prog sp e m le I32.zero) ha
  refine ⟨Val.longofwords (.Vint I32.zero) x, ?_, ?_⟩
  · simpa only [longofintu, makelong] using heval
  · cases x with
    | Vint n =>
        simp only [Val.longofintu, Val.longofwords]
        rw [repr_unsigned32_ofwords]
        exact .lessdef_refl _
    | Vundef => exact .lessdef_undef _
    | Vlong n => exact .lessdef_undef _
    | Vfloat n => exact .lessdef_undef _
    | Vsingle n => exact .lessdef_undef _
    | Vptr b ofs => exact .lessdef_undef _

omit [ExternalCalls] in
private theorem repr_signed32_ofwords (i : Int32) :
    I64.repr (I32.signed i) =
      I64.ofwords (I32.shr i (I32.repr 31)) i := by
  rw [I64.ofwords_add]
  have hshr : I32.shr i (I32.repr 31) =
      (if I32.lt i I32.zero = true then I32.mone else I32.zero) := by
    simpa [I32.wordsize] using I32.shr_lt_zero i
  rw [hshr]
  split <;> rename_i hs
  · rw [I32.unsigned_mone]
    have hsigned : I32.signed i = I32.unsigned i - I32.modulus := by
      simp only [I32.lt, I32.zero, BitVec.slt_eq_decide,
        decide_eq_true_eq] at hs
      have hz : (I32.repr 0).toInt = 0 := by decide
      rw [hz] at hs
      simp only [I32.signed, I32.unsigned, I32.modulus]
      rw [BitVec.toInt_eq_toNat_cond] at hs ⊢
      split at * <;> omega
    have heq : (I32.modulus - 1) * 2 ^ 32 + I32.unsigned i =
        I32.signed i + (2 ^ 64 : Int) := by
      rw [hsigned]
      simp only [I32.modulus]
      omega
    rw [heq]
    simp only [I64.repr, BitVec.ofInt_add]
    have hz64 : BitVec.ofInt 64 (2 ^ 64 : Int) = 0 := by decide
    rw [hz64]
    simp
  · rw [I32.unsigned_zero]
    have hnonneg : 0 ≤ I32.signed i := by
      simp only [I32.lt, I32.zero, BitVec.slt_eq_decide] at hs
      have hz : (I32.repr 0).toInt = 0 := by decide
      rw [hz] at hs
      exact Int.le_of_not_gt (fun hlt => hs (decide_eq_true hlt))
    have hsigned :=
      I32.signed_eq_unsigned i ((I32.signed_positive i).mp hnonneg)
    rw [hsigned]
    congr 1
    simp only [Int.zero_mul, Int.zero_add]

omit [ExternalCalls] in
private theorem longofint_makelong_lessdef (x hi : Val)
    (hhi : Val.lessdef (Val.shr x (.Vint (I32.repr 31))) hi) :
    Val.lessdef (Val.longofint x) (Val.longofwords hi x) := by
  cases x with
  | Vint n =>
      change Val.lessdef (.Vint (I32.shr n (I32.repr 31))) hi at hhi
      cases hhi with
      | lessdef_refl _ =>
          simp only [Val.longofint, Val.longofwords]
          rw [repr_signed32_ofwords]
          exact .lessdef_refl _
  | Vundef => exact .lessdef_undef _
  | Vlong n => exact .lessdef_undef _
  | Vfloat n => exact .lessdef_undef _
  | Vsingle n => exact .lessdef_undef _
  | Vptr b ofs => exact .lessdef_undef _

/-- `SplitLongproof.eval_longofint`. -/
theorem eval_longofint :
    unary_constructor_sound prog sp e m longofint Val.longofint := by
  intro le a x ha
  by_cases hshape : ∃ n, a = .Eop (.Ointconst n) .Enil
  · obtain ⟨n, hshape⟩ := hshape
    have ha' : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) x :=
      hshape ▸ ha
    have hx := eval_intconst_inv prog sp e m le n x ha'
    have heq : longofint a = longconst (I64.repr (I32.signed n)) := by
      rw [hshape]
      exact longofint.eq_1 n
    refine ⟨.Vlong (I64.repr (I32.signed n)),
      heq.symm ▸ eval_longconst prog sp e m le _, ?_⟩
    rw [hx]
    exact .lessdef_refl _
  · have hnot : ∀ n, a = .Eop (.Ointconst n) .Enil → False := by
      intro n heq
      exact hshape ⟨n, heq⟩
    let highExpr : Expr := SelectOp.shrimm (.Eletvar 0) (I32.repr 31)
    have hv0 : EvalExpr ge sp e m (x :: le) (.Eletvar 0) x :=
      eval_letvar_zero prog sp e m le x
    obtain ⟨hi, hhigh, hless⟩ :=
      SelectOpproof.eval_shrimm ge sp e m (I32.repr 31)
        (x :: le) (.Eletvar 0) x hv0
    have hbody := eval_makelong prog sp e m (x :: le) highExpr (.Eletvar 0)
      hi x hhigh hv0
    have heval : EvalExpr ge sp e m le
        (.Elet a (makelong highExpr (.Eletvar 0)))
        (Val.longofwords hi x) :=
      .eval_Elet le a _ x _ ha hbody
    have heq : longofint a =
        .Elet a (makelong highExpr (.Eletvar 0)) := by
      simpa only [highExpr] using longofint.eq_2 a hnot
    exact ⟨Val.longofwords hi x, heq.symm ▸ heval,
      longofint_makelong_lessdef x hi hless⟩

/-- `SplitLongproof.eval_negl`. -/
theorem eval_negl :
    unary_constructor_sound prog sp e m negl Val.negl := by
  intro le a x ha
  cases hlc : is_longconst a with
  | some n =>
      have hx := is_longconst_sound prog sp e m le a x n hlc ha
      refine ⟨.Vlong (I64.neg n), ?_, ?_⟩
      · simpa only [negl, hlc] using
          eval_longconst prog sp e m le (I64.neg n)
      · rw [hx]
        exact .lessdef_refl _
  | none =>
      refine ⟨Val.negl x, ?_, .lessdef_refl _⟩
      simpa only [negl, hlc] using
        eval_builtin_1 prog sp e m (.BI_standard .BI_negl) le
          "__builtin_negl" sig_l_l a x (Val.negl x) ha rfl rfl

/-- `SplitLongproof.eval_notl`. -/
theorem eval_notl :
    unary_constructor_sound prog sp e m notl Val.notl := by
  intro le a x ha
  unfold notl
  apply eval_splitlong prog sp e m le a
    (fun hi lo => makelong (SelectOp.notint hi) (SelectOp.notint lo))
    x Val.notl
  · intro le hi lo vhi vlo hhi hlo
    obtain ⟨rhi, erhi, lrhi⟩ :=
      SelectOpproof.eval_notint ge sp e m le hi vhi hhi
    obtain ⟨rlo, erlo, lrlo⟩ :=
      SelectOpproof.eval_notint ge sp e m le lo vlo hlo
    refine ⟨Val.longofwords rhi rlo,
      eval_makelong prog sp e m le _ _ _ _ erhi erlo, ?_⟩
    intro p q hp hq
    subst vhi
    subst vlo
    change Val.lessdef (.Vint (I32.not p)) rhi at lrhi
    change Val.lessdef (.Vint (I32.not q)) rlo at lrlo
    cases lrhi with
    | lessdef_refl _ =>
        cases lrlo with
        | lessdef_refl _ =>
            simp only [Val.longofwords, Val.notl]
            rw [I64.decompose_not]
  · cases x <;> simp only [Val.notl] <;> trivial
  · exact ha

omit [ExternalCalls] in
private theorem declared_i64_dtos
    (hhelpers : helper_functions_declared prog hf) :
    helper_declared prog hf.i64_dtos "__compcert_i64_dtos" sig_f_l :=
  hhelpers.1

omit [ExternalCalls] in
private theorem declared_i64_dtou
    (hhelpers : helper_functions_declared prog hf) :
    helper_declared prog hf.i64_dtou "__compcert_i64_dtou" sig_f_l :=
  hhelpers.2.1

omit [ExternalCalls] in
private theorem declared_i64_stod
    (hhelpers : helper_functions_declared prog hf) :
    helper_declared prog hf.i64_stod "__compcert_i64_stod" sig_l_f :=
  hhelpers.2.2.1

omit [ExternalCalls] in
private theorem declared_i64_utod
    (hhelpers : helper_functions_declared prog hf) :
    helper_declared prog hf.i64_utod "__compcert_i64_utod" sig_l_f :=
  hhelpers.2.2.2.1

omit [ExternalCalls] in
private theorem declared_i64_stof
    (hhelpers : helper_functions_declared prog hf) :
    helper_declared prog hf.i64_stof "__compcert_i64_stof" sig_l_s :=
  hhelpers.2.2.2.2.1

omit [ExternalCalls] in
private theorem declared_i64_utof
    (hhelpers : helper_functions_declared prog hf) :
    helper_declared prog hf.i64_utof "__compcert_i64_utof" sig_l_s :=
  hhelpers.2.2.2.2.2.1

omit [ExternalCalls] in
private theorem builtin_i64_stod_sound (x y : Val)
    (h : Val.floatoflong x = some y) :
    builtin_function_sem (.BI_standard .BI_i64_stod) [x] = some y := by
  cases x <;> simp [Val.floatoflong] at h
  next n => cases h; rfl

omit [ExternalCalls] in
private theorem builtin_i64_utod_sound (x y : Val)
    (h : Val.floatoflongu x = some y) :
    builtin_function_sem (.BI_standard .BI_i64_utod) [x] = some y := by
  cases x <;> simp [Val.floatoflongu] at h
  next n => cases h; rfl

omit [ExternalCalls] in
private theorem builtin_i64_stof_sound (x y : Val)
    (h : Val.singleoflong x = some y) :
    builtin_function_sem (.BI_standard .BI_i64_stof) [x] = some y := by
  cases x <;> simp [Val.singleoflong] at h
  next n => cases h; rfl

omit [ExternalCalls] in
private theorem builtin_i64_utof_sound (x y : Val)
    (h : Val.singleoflongu x = some y) :
    builtin_function_sem (.BI_standard .BI_i64_utof) [x] = some y := by
  cases x <;> simp [Val.singleoflongu] at h
  next n => cases h; rfl

/-- `SplitLongproof.eval_longoffloat`. -/
theorem eval_longoffloat (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x)
    (hconv : Val.longoffloat x = some y)
    (hhelpers : helper_functions_declared prog hf) :
    ∃ v, EvalExpr ge sp e m le (longoffloat (hf := hf) a) v ∧
      Val.lessdef y v := by
  refine ⟨y, ?_, .lessdef_refl _⟩
  apply eval_helper_1 prog sp e m (.BI_standard .BI_i64_dtos) le
    hf.i64_dtos "__compcert_i64_dtos" sig_f_l a x y ha
    (declared_i64_dtos prog hf hhelpers) rfl
  exact hconv

/-- `SplitLongproof.eval_longuoffloat`. -/
theorem eval_longuoffloat (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x)
    (hconv : Val.longuoffloat x = some y)
    (hhelpers : helper_functions_declared prog hf) :
    ∃ v, EvalExpr ge sp e m le (longuoffloat (hf := hf) a) v ∧
      Val.lessdef y v := by
  refine ⟨y, ?_, .lessdef_refl _⟩
  apply eval_helper_1 prog sp e m (.BI_standard .BI_i64_dtou) le
    hf.i64_dtou "__compcert_i64_dtou" sig_f_l a x y ha
    (declared_i64_dtou prog hf hhelpers) rfl
  exact hconv

/-- `SplitLongproof.eval_floatoflong`. -/
theorem eval_floatoflong (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x)
    (hconv : Val.floatoflong x = some y)
    (hhelpers : helper_functions_declared prog hf) :
    ∃ v, EvalExpr ge sp e m le (floatoflong (hf := hf) a) v ∧
      Val.lessdef y v := by
  refine ⟨y, ?_, .lessdef_refl _⟩
  apply eval_helper_1 prog sp e m (.BI_standard .BI_i64_stod) le
    hf.i64_stod "__compcert_i64_stod" sig_l_f a x y ha
    (declared_i64_stod prog hf hhelpers) rfl
  exact builtin_i64_stod_sound x y hconv

/-- `SplitLongproof.eval_floatoflongu`. -/
theorem eval_floatoflongu (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x)
    (hconv : Val.floatoflongu x = some y)
    (hhelpers : helper_functions_declared prog hf) :
    ∃ v, EvalExpr ge sp e m le (floatoflongu (hf := hf) a) v ∧
      Val.lessdef y v := by
  refine ⟨y, ?_, .lessdef_refl _⟩
  apply eval_helper_1 prog sp e m (.BI_standard .BI_i64_utod) le
    hf.i64_utod "__compcert_i64_utod" sig_l_f a x y ha
    (declared_i64_utod prog hf hhelpers) rfl
  exact builtin_i64_utod_sound x y hconv

/-- `SplitLongproof.eval_longofsingle`. -/
theorem eval_longofsingle (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x)
    (hconv : Val.longofsingle x = some y)
    (hhelpers : helper_functions_declared prog hf) :
    ∃ v, EvalExpr ge sp e m le (@longofsingle hf a) v ∧
      Val.lessdef y v := by
  cases x with
  | Vsingle f =>
      cases hto : Float32'.to_long f with
      | none => simp [Val.longofsingle, hto] at hconv
      | some n =>
          simp only [Val.longofsingle, hto, Option.map_some,
            Option.some.injEq] at hconv
          subst y
          obtain ⟨v, hv, hlv⟩ :=
            SelectOpproof.eval_floatofsingle ge sp e m le a (.Vsingle f) ha
          change Val.lessdef (.Vfloat (Float32'.to_double f)) v at hlv
          cases hlv with
          | lessdef_refl _ =>
              have hdouble : Val.longoffloat
                  (.Vfloat (Float32'.to_double f)) = some (.Vlong n) := by
                change (Float.to_long (Float32'.to_double f)).map Val.Vlong =
                  some (.Vlong n)
                rw [float32_to_long_double f n hto]
                rfl
              simpa only [SplitLong.longofsingle] using
                (eval_longoffloat prog hf sp e m le
                  (SelectOp.floatofsingle a)
                  (.Vfloat (Float32'.to_double f)) (.Vlong n) hv hdouble
                  hhelpers)
  | Vundef => simp [Val.longofsingle] at hconv
  | Vint n => simp [Val.longofsingle] at hconv
  | Vlong n => simp [Val.longofsingle] at hconv
  | Vfloat f => simp [Val.longofsingle] at hconv
  | Vptr b ofs => simp [Val.longofsingle] at hconv

/-- `SplitLongproof.eval_longuofsingle`. -/
theorem eval_longuofsingle (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x)
    (hconv : Val.longuofsingle x = some y)
    (hhelpers : helper_functions_declared prog hf) :
    ∃ v, EvalExpr ge sp e m le (@longuofsingle hf a) v ∧
      Val.lessdef y v := by
  cases x with
  | Vsingle f =>
      cases hto : Float32'.to_longu f with
      | none => simp [Val.longuofsingle, hto] at hconv
      | some n =>
          simp only [Val.longuofsingle, hto, Option.map_some,
            Option.some.injEq] at hconv
          subst y
          obtain ⟨v, hv, hlv⟩ :=
            SelectOpproof.eval_floatofsingle ge sp e m le a (.Vsingle f) ha
          change Val.lessdef (.Vfloat (Float32'.to_double f)) v at hlv
          cases hlv with
          | lessdef_refl _ =>
              have hdouble : Val.longuoffloat
                  (.Vfloat (Float32'.to_double f)) = some (.Vlong n) := by
                change (Float.to_longu (Float32'.to_double f)).map Val.Vlong =
                  some (.Vlong n)
                rw [float32_to_longu_double f n hto]
                rfl
              simpa only [SplitLong.longuofsingle] using
                (eval_longuoffloat prog hf sp e m le
                  (SelectOp.floatofsingle a)
                  (.Vfloat (Float32'.to_double f)) (.Vlong n) hv hdouble
                  hhelpers)
  | Vundef => simp [Val.longuofsingle] at hconv
  | Vint n => simp [Val.longuofsingle] at hconv
  | Vlong n => simp [Val.longuofsingle] at hconv
  | Vfloat f => simp [Val.longuofsingle] at hconv
  | Vptr b ofs => simp [Val.longuofsingle] at hconv

/-- `SplitLongproof.eval_singleoflong`. -/
theorem eval_singleoflong (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x)
    (hconv : Val.singleoflong x = some y)
    (hhelpers : helper_functions_declared prog hf) :
    ∃ v, EvalExpr ge sp e m le (singleoflong (hf := hf) a) v ∧
      Val.lessdef y v := by
  refine ⟨y, ?_, .lessdef_refl _⟩
  apply eval_helper_1 prog sp e m (.BI_standard .BI_i64_stof) le
    hf.i64_stof "__compcert_i64_stof" sig_l_s a x y ha
    (declared_i64_stof prog hf hhelpers) rfl
  exact builtin_i64_stof_sound x y hconv

/-- `SplitLongproof.eval_singleoflongu`. -/
theorem eval_singleoflongu (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x)
    (hconv : Val.singleoflongu x = some y)
    (hhelpers : helper_functions_declared prog hf) :
    ∃ v, EvalExpr ge sp e m le (singleoflongu (hf := hf) a) v ∧
      Val.lessdef y v := by
  refine ⟨y, ?_, .lessdef_refl _⟩
  apply eval_helper_1 prog sp e m (.BI_standard .BI_i64_utof) le
    hf.i64_utof "__compcert_i64_utof" sig_l_s a x y ha
    (declared_i64_utof prog hf hhelpers) rfl
  exact builtin_i64_utof_sound x y hconv

/-! ## Bitwise operations -/

/-- `SplitLongproof.eval_andl`. -/
theorem eval_andl :
    binary_constructor_sound prog sp e m andl Val.andl := by
  intro le a x b y ha hb
  unfold andl
  apply eval_splitlong2 prog sp e m le a b _ x y Val.andl
  · intro le a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂
    obtain ⟨rhi, erhi, lrhi⟩ :=
      SelectOpproof.eval_and ge sp e m le a₁ x₁ b₁ y₁ hx₁ hy₁
    obtain ⟨rlo, erlo, lrlo⟩ :=
      SelectOpproof.eval_and ge sp e m le a₂ x₂ b₂ y₂ hx₂ hy₂
    refine ⟨Val.longofwords rhi rlo,
      eval_makelong prog sp e m le _ _ _ _ erhi erlo, ?_⟩
    intro p₁ p₂ q₁ q₂ hp₁ hp₂ hq₁ hq₂
    subst x₁; subst x₂; subst y₁; subst y₂
    change Val.lessdef (.Vint (I32.and p₁ q₁)) rhi at lrhi
    change Val.lessdef (.Vint (I32.and p₂ q₂)) rlo at lrlo
    cases lrhi with
    | lessdef_refl _ =>
        cases lrlo with
        | lessdef_refl _ =>
            simp only [Val.longofwords, Val.andl]
            rw [I64.decompose_and]
  · cases x <;> cases y <;> simp only [Val.andl] <;> trivial
  · exact ha
  · exact hb

/-- `SplitLongproof.eval_orl`. -/
theorem eval_orl :
    binary_constructor_sound prog sp e m orl Val.orl := by
  intro le a x b y ha hb
  unfold orl
  apply eval_splitlong2 prog sp e m le a b _ x y Val.orl
  · intro le a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂
    obtain ⟨rhi, erhi, lrhi⟩ :=
      SelectOpproof.eval_or ge sp e m le a₁ x₁ b₁ y₁ hx₁ hy₁
    obtain ⟨rlo, erlo, lrlo⟩ :=
      SelectOpproof.eval_or ge sp e m le a₂ x₂ b₂ y₂ hx₂ hy₂
    refine ⟨Val.longofwords rhi rlo,
      eval_makelong prog sp e m le _ _ _ _ erhi erlo, ?_⟩
    intro p₁ p₂ q₁ q₂ hp₁ hp₂ hq₁ hq₂
    subst x₁; subst x₂; subst y₁; subst y₂
    change Val.lessdef (.Vint (I32.or p₁ q₁)) rhi at lrhi
    change Val.lessdef (.Vint (I32.or p₂ q₂)) rlo at lrlo
    cases lrhi with
    | lessdef_refl _ =>
        cases lrlo with
        | lessdef_refl _ =>
            simp only [Val.longofwords, Val.orl]
            rw [I64.decompose_or]
  · cases x <;> cases y <;> simp only [Val.orl] <;> trivial
  · exact ha
  · exact hb

/-- `SplitLongproof.eval_xorl`. -/
theorem eval_xorl :
    binary_constructor_sound prog sp e m xorl Val.xorl := by
  intro le a x b y ha hb
  unfold xorl
  apply eval_splitlong2 prog sp e m le a b _ x y Val.xorl
  · intro le a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂
    obtain ⟨rhi, erhi, lrhi⟩ :=
      SelectOpproof.eval_xor ge sp e m le a₁ x₁ b₁ y₁ hx₁ hy₁
    obtain ⟨rlo, erlo, lrlo⟩ :=
      SelectOpproof.eval_xor ge sp e m le a₂ x₂ b₂ y₂ hx₂ hy₂
    refine ⟨Val.longofwords rhi rlo,
      eval_makelong prog sp e m le _ _ _ _ erhi erlo, ?_⟩
    intro p₁ p₂ q₁ q₂ hp₁ hp₂ hq₁ hq₂
    subst x₁; subst x₂; subst y₁; subst y₂
    change Val.lessdef (.Vint (I32.xor p₁ q₁)) rhi at lrhi
    change Val.lessdef (.Vint (I32.xor p₂ q₂)) rlo at lrlo
    cases lrhi with
    | lessdef_refl _ =>
        cases lrlo with
        | lessdef_refl _ =>
            simp only [Val.longofwords, Val.xorl]
            rw [I64.decompose_xor]
  · cases x <;> cases y <;> simp only [Val.xorl] <;> trivial
  · exact ha
  · exact hb

/-- `SplitLongproof.is_intconst_sound`. -/
theorem is_intconst_sound (le : Letenv) (a : Expr) (x : Val) (n : Int32)
    (hic : is_intconst a = some n)
    (ha : EvalExpr ge sp e m le a x) : x = .Vint n := by
  by_cases hshape : ∃ k, a = .Eop (.Ointconst k) .Enil
  · obtain ⟨k, hshape⟩ := hshape
    rw [hshape, is_intconst] at hic
    have hn : n = k := (Option.some.inj hic).symm
    rw [hn]
    exact eval_intconst_inv prog sp e m le k x (hshape ▸ ha)
  · have hnot : ∀ k, a = .Eop (.Ointconst k) .Enil → False := by
      intro k heq
      exact hshape ⟨k, heq⟩
    rw [is_intconst.eq_2 a hnot] at hic
    cases hic

omit [ExternalCalls] in
private theorem sub_iwordsize_toNat_pos (n : Int32)
    (hnpos : 0 < n.toNat) (hnlt : n.toNat < 32) :
    (I32.sub I32.iwordsize n).toNat = 32 - n.toNat := by
  change (I32.iwordsize - n).toNat = 32 - n.toNat
  rw [BitVec.toNat_sub]
  have hi : I32.iwordsize.toNat = 32 := by decide
  rw [hi]
  have hn := n.isLt
  omega

omit [ExternalCalls] in
private theorem sub_wordsize_toNat (n : Int32)
    (hnlo : 32 ≤ n.toNat) (hnhi : n.toNat < 64) :
    (I32.sub n I32.iwordsize).toNat = n.toNat - 32 := by
  change (n - I32.iwordsize).toNat = n.toNat - 32
  rw [BitVec.toNat_sub]
  have hi : I32.iwordsize.toNat = 32 := by decide
  rw [hi]
  have hn := n.isLt
  omega

omit [ExternalCalls] in
/-- `SplitLongproof.eval_shift_imm`. -/
theorem eval_shift_imm (P : Expr → Prop) (n : Int32)
    (a₀ a₁ a₂ a₃ : Expr)
    (h₀ : n = I32.zero → P a₀)
    (h₁ : (0 ≤ I32.unsigned n ∧ I32.unsigned n < 32) →
      I32.ltu n I32.iwordsize = true →
      I32.ltu (I32.sub I32.iwordsize n) I32.iwordsize = true →
      I32.ltu n I64.iwordsize' = true → P a₁)
    (h₂ : (32 ≤ I32.unsigned n ∧ I32.unsigned n < 64) →
      I32.ltu (I32.sub n I32.iwordsize) I32.iwordsize = true → P a₂)
    (h₃ : P a₃) :
    P (if I32.eq n I32.zero then a₀
       else if I32.ltu n I32.iwordsize then a₁
       else if I32.ltu n I64.iwordsize' then a₂ else a₃) := by
  by_cases hz : I32.eq n I32.zero = true
  · rw [hz]
    exact h₀ (I32.same_if_eq n I32.zero hz)
  · rw [show I32.eq n I32.zero = false by cases h : I32.eq n I32.zero <;>
      simp_all]
    by_cases h32 : I32.ltu n I32.iwordsize = true
    · rw [h32]
      have hnlt : n.toNat < 32 := I32.ltu_iwordsize_inv n h32
      have hnne : n.toNat ≠ 0 := by
        intro hn
        apply hz
        have heq : n = I32.zero := by
          apply BitVec.eq_of_toNat_eq
          rw [hn]
          decide
        subst n
        exact I32.eq_true I32.zero
      have hsubNat := sub_iwordsize_toNat_pos n (Nat.pos_of_ne_zero hnne) hnlt
      have hsub : I32.ltu (I32.sub I32.iwordsize n) I32.iwordsize = true := by
        simp only [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq]
        have hi : I32.iwordsize.toNat = 32 := by decide
        rw [hi, hsubNat]
        omega
      have h64 : I32.ltu n I64.iwordsize' = true := by
        simp only [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq]
        have hi : I64.iwordsize'.toNat = 64 := by decide
        rw [hi]
        omega
      apply h₁
      · have hr := I32.unsigned_range n
        simp only [I32.unsigned] at *
        omega
      · exact h32
      · exact hsub
      · exact h64
    · have h32f : I32.ltu n I32.iwordsize = false := by
        cases h : I32.ltu n I32.iwordsize <;> simp_all
      rw [h32f]
      by_cases h64 : I32.ltu n I64.iwordsize' = true
      · rw [h64]
        have hnhi : n.toNat < 64 := by
          simpa only [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq,
            show I64.iwordsize'.toNat = 64 by decide] using h64
        have hnlo : 32 ≤ n.toNat := by
          simp only [I32.ltu, BitVec.ult_eq_decide] at h32f
          have hi : I32.iwordsize.toNat = 32 := by decide
          rw [hi] at h32f
          have : ¬ n.toNat < 32 := by
            intro hlt
            have : decide (n.toNat < 32) = true := decide_eq_true hlt
            simp_all
          omega
        have hsubNat := sub_wordsize_toNat n hnlo hnhi
        have hsub : I32.ltu (I32.sub n I32.iwordsize) I32.iwordsize = true := by
          simp only [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq]
          have hi : I32.iwordsize.toNat = 32 := by decide
          rw [hi, hsubNat]
          omega
        apply h₂
        · simp only [I32.unsigned]
          omega
        · exact hsub
      · have h64f : I32.ltu n I64.iwordsize' = false := by
          cases h : I32.ltu n I64.iwordsize' <;> simp_all
        rw [h64f]
        exact h₃

omit [ExternalCalls] in
private theorem mixed_count_toNat (n : Int32) :
    (I64.repr (I32.unsigned n)).toNat = n.toNat := by
  simp only [I64.repr, I32.unsigned, BitVec.toNat_ofInt]
  rw [Int.emod_eq_of_lt (by omega)
    (by norm_cast; exact Nat.lt_of_lt_of_le n.isLt (by omega)),
    Int.toNat_natCast]

omit [ExternalCalls] in
private theorem sub_iwordsize_count (n : Int32) (hn : n.toNat < 32) :
    (I32.sub I32.iwordsize n).toNat = 32 - n.toNat := by
  change (I32.iwordsize - n).toNat = 32 - n.toNat
  rw [BitVec.toNat_sub]
  have hi : I32.iwordsize.toNat = 32 := by decide
  rw [hi]
  have hr := n.isLt
  omega

omit [ExternalCalls] in
private theorem decompose_shl_1 (hi lo n : Int32)
    (hn : I32.ltu n I32.iwordsize = true) :
    I64.shl' (I64.ofwords hi lo) n =
      I64.ofwords (I32.or (I32.shl hi n)
        (I32.shru lo (I32.sub I32.iwordsize n))) (I32.shl lo n) := by
  have hnt : n.toNat < 32 := I32.ltu_iwordsize_inv n hn
  have hsub := sub_iwordsize_count n hnt
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  rw [I64.ofwords_eq_append]
  simp only [I64.shl', I64.shl, BitVec.shiftLeft_eq', mixed_count_toNat]
  rw [BitVec.getLsbD_shiftLeft]
  rw [I64.ofwords_eq_append]
  simp only [BitVec.getLsbD_append, I32.or, BitVec.getLsbD_or,
    I32.shl, BitVec.shiftLeft_eq', I32.shru, BitVec.ushiftRight_eq']
  by_cases hilow : i < 32
  · have hin : i < 64 := hi64
    have hsubi : i - n.toNat < 32 := by omega
    simp only [hilow, if_pos, hin, decide_true, Bool.true_and]
    by_cases hinlt : i < n.toNat
    · simp [hinlt]
    · simp [hinlt, hsubi]
      exact fun _ => hilow
  · have hj : i - 32 < 32 := by omega
    have hin : i < 64 := hi64
    simp only [hilow, if_false, hin, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hsub]
    by_cases hjn : i - 32 < n.toNat
    · have h1 : ¬ i < n.toNat := by omega
      have h3 : i - 32 + (32 - n.toNat) < 32 := by omega
      have h4 : i - n.toNat = i - 32 + (32 - n.toNat) := by omega
      simp [h1, h3, h4, hjn, hj]
      congr 1
      omega
    · have h1 : ¬ i < n.toNat := by omega
      have h2 : ¬ i - n.toNat < 32 := by omega
      have h4 : i - n.toNat - 32 = i - 32 - n.toNat := by omega
      have hcross : 32 ≤ 32 - n.toNat + (i - 32) := by omega
      rw [BitVec.getLsbD_of_ge lo _ hcross]
      simp [h1, h2, h4, hjn, hj]

omit [ExternalCalls] in
private theorem decompose_shl_2 (x : Int64) (n : Int32)
    (hnlo : 32 ≤ n.toNat) (hnhi : n.toNat < 64) :
    I64.shl' x n = I64.ofwords
      (I32.shl (I64.loword x) (I32.sub n I32.iwordsize)) I32.zero := by
  have hsub := sub_wordsize_toNat n hnlo hnhi
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  simp only [I64.shl', I64.shl, BitVec.shiftLeft_eq', mixed_count_toNat]
  rw [BitVec.getLsbD_shiftLeft, I64.ofwords_eq_append]
  simp only [BitVec.getLsbD_append, I32.shl, BitVec.shiftLeft_eq',
    I32.zero, I32.repr, I64.loword]
  by_cases hilow : i < 32
  · have hinlt : i < n.toNat := by omega
    simp [hilow, hinlt]
  · have hj : i - 32 < 32 := by omega
    have hin : i < 64 := hi64
    rw [hsub]
    by_cases hinlt : i < n.toNat
    · have hjlt : i - 32 < n.toNat - 32 := by omega
      simp [hilow, hin, hinlt, hjlt]
    · have hjnot : ¬ i - 32 < n.toNat - 32 := by omega
      have heq : i - n.toNat = i - 32 - (n.toNat - 32) := by omega
      simp [hilow, hin, hinlt, hjnot, hj, heq]

omit [ExternalCalls] in
private theorem declared_i64_shl
    (hhelpers : helper_functions_declared prog hf) :
    helper_declared prog hf.i64_shl "__compcert_i64_shl" sig_li_l :=
  hhelpers.2.2.2.2.2.2.2.2.2.2.1

/-- `SplitLongproof.eval_shllimm`. -/
theorem eval_shllimm (n : Int32)
    (hhelpers : helper_functions_declared prog hf) :
    unary_constructor_sound prog sp e m
      (fun a => shllimm (hf := hf) a n)
      (fun v => Val.shll v (.Vint n)) := by
  intro le a x ha
  unfold shllimm
  dsimp only
  apply eval_shift_imm (P := fun expr =>
    ∃ v, EvalExpr ge sp e m le expr v ∧
      Val.lessdef (Val.shll x (.Vint n)) v)
  · intro hn
    subst n
    refine ⟨x, ha, ?_⟩
    cases x with
    | Vlong value =>
        simp only [Val.shll, show I32.ltu I32.zero I64.iwordsize' = true by decide,
          if_true, I64.shl'_zero]
        exact .lessdef_refl _
    | Vundef => exact .lessdef_undef _
    | Vint value => exact .lessdef_undef _
    | Vfloat value => exact .lessdef_undef _
    | Vsingle value => exact .lessdef_undef _
    | Vptr b ofs => exact .lessdef_undef _
  · intro hrange hn32 hsub hn64
    apply eval_splitlong prog sp e m le a _ x
      (fun v => Val.shll v (.Vint n))
    · intro le hi lo vhi vlo hhi hlo
      obtain ⟨shi, eshi, lshi⟩ :=
        SelectOpproof.eval_shlimm ge sp e m n le hi vhi hhi
      obtain ⟨slo, eslo, lslo⟩ :=
        SelectOpproof.eval_shlimm ge sp e m n le lo vlo hlo
      obtain ⟨cross, ecross, lcross⟩ :=
        SelectOpproof.eval_shruimm ge sp e m (I32.sub I32.iwordsize n)
          le lo vlo hlo
      obtain ⟨rhi, erhi, lrhi⟩ :=
        SelectOpproof.eval_or ge sp e m le (SelectOp.shlimm hi n) shi
          (SelectOp.shruimm lo (I32.sub I32.iwordsize n)) cross eshi ecross
      refine ⟨Val.longofwords rhi slo,
        eval_makelong prog sp e m le _ _ _ _ erhi eslo, ?_⟩
      intro p q hp hq
      subst vhi; subst vlo
      have lshi' : Val.lessdef (.Vint (I32.shl p n)) shi := by
        simpa only [Val.shl, hn32, if_true] using lshi
      have lslo' : Val.lessdef (.Vint (I32.shl q n)) slo := by
        simpa only [Val.shl, hn32, if_true] using lslo
      have lcross' : Val.lessdef
          (.Vint (I32.shru q (I32.sub I32.iwordsize n))) cross := by
        simpa only [Val.shru, hsub, if_true] using lcross
      cases lshi' with
      | lessdef_refl _ =>
          cases lslo' with
          | lessdef_refl _ =>
              cases lcross' with
              | lessdef_refl _ =>
                  change Val.lessdef
                    (.Vint (I32.or (I32.shl p n)
                      (I32.shru q (I32.sub I32.iwordsize n)))) rhi at lrhi
                  cases lrhi with
                  | lessdef_refl _ =>
                      simp only [Val.longofwords, Val.shll, hn64, if_true]
                      rw [decompose_shl_1 p q n hn32]
    · cases x <;> simp only [Val.shll] <;> trivial
    · exact ha
  · intro hrange hsub
    obtain ⟨vlo, hlo, llo⟩ := eval_lowlong prog sp e m le a x ha
    obtain ⟨shifted, hshifted, lshifted⟩ :=
      SelectOpproof.eval_shlimm ge sp e m (I32.sub n I32.iwordsize)
        le (lowlong a) vlo hlo
    have hzero := eval_intconst prog sp e m le I32.zero
    refine ⟨Val.longofwords shifted (.Vint I32.zero),
      eval_makelong prog sp e m le _ _ _ _ hshifted hzero, ?_⟩
    cases x with
    | Vlong value =>
        change Val.lessdef (.Vint (I64.loword value)) vlo at llo
        cases llo with
        | lessdef_refl _ =>
            have lshifted' : Val.lessdef
                (.Vint (I32.shl (I64.loword value) (I32.sub n I32.iwordsize)))
                shifted := by
              simpa only [Val.shl, hsub, if_true] using lshifted
            cases lshifted' with
            | lessdef_refl _ =>
                have hnlo : 32 ≤ n.toNat := by
                  simp only [I32.unsigned] at hrange
                  omega
                have hnhi : n.toNat < 64 := by
                  simp only [I32.unsigned] at hrange
                  omega
                have hn64 : I32.ltu n I64.iwordsize' = true := by
                  simp only [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq]
                  simpa only [show I64.iwordsize'.toNat = 64 by decide]
                simp only [Val.shll, hn64, if_true, Val.longofwords]
                rw [decompose_shl_2 value n hnlo hnhi]
                exact .lessdef_refl _
    | Vundef => exact .lessdef_undef _
    | Vint value => exact .lessdef_undef _
    | Vfloat value => exact .lessdef_undef _
    | Vsingle value => exact .lessdef_undef _
    | Vptr b ofs => exact .lessdef_undef _
  · refine ⟨Val.shll x (.Vint n), ?_, .lessdef_refl _⟩
    apply eval_helper_2 prog sp e m (.BI_standard .BI_i64_shl) le
      hf.i64_shl "__compcert_i64_shl" sig_li_l a
      (.Eop (.Ointconst n) .Enil) x (.Vint n) (Val.shll x (.Vint n)) ha
      (eval_intconst prog sp e m le n) (declared_i64_shl prog hf hhelpers) rfl
    rfl

omit [ExternalCalls] in
private theorem decompose_shru_1 (hi lo n : Int32)
    (hn : I32.ltu n I32.iwordsize = true) :
    I64.shru' (I64.ofwords hi lo) n =
      I64.ofwords (I32.shru hi n)
        (I32.or (I32.shru lo n)
          (I32.shl hi (I32.sub I32.iwordsize n))) := by
  have hnt : n.toNat < 32 := I32.ltu_iwordsize_inv n hn
  have hsub := sub_iwordsize_count n hnt
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  rw [I64.ofwords_eq_append]
  simp only [I64.shru', I64.shru, BitVec.ushiftRight_eq',
    mixed_count_toNat]
  rw [BitVec.getLsbD_ushiftRight]
  rw [I64.ofwords_eq_append]
  simp only [BitVec.getLsbD_append, I32.or, BitVec.getLsbD_or,
    I32.shru, BitVec.ushiftRight_eq', I32.shl, BitVec.shiftLeft_eq']
  rw [BitVec.getLsbD_ushiftRight, hsub]
  have hadd : n.toNat + i = i + n.toNat := Nat.add_comm _ _
  rw [hadd]
  by_cases hilow : i < 32
  · simp only [hilow, if_pos]
    by_cases hcross : i + n.toNat < 32
    · have hshift : i < 32 - n.toNat := by omega
      simp [hcross, hshift]
    · have hshift : ¬ i < 32 - n.toNat := by omega
      have heq : i + n.toNat - 32 = i - (32 - n.toNat) := by omega
      have hloout : 32 ≤ i + n.toNat := by omega
      rw [BitVec.getLsbD_of_ge lo _ hloout]
      simp [hcross, hshift, heq]
      exact fun _ => hilow
  · have hj : i - 32 < 32 := by omega
    simp only [hilow, if_false]
    rw [BitVec.getLsbD_ushiftRight]
    by_cases hrange : i + n.toNat < 64
    · have hjrange : i - 32 + n.toNat < 32 := by omega
      have hif : ¬ i + n.toNat < 32 := by omega
      have heq : i + n.toNat - 32 = i - 32 + n.toNat := by omega
      have hadd2 : n.toNat + (i - 32) = i - 32 + n.toNat :=
        Nat.add_comm _ _
      simp [hif, hjrange, heq, hadd2]
    · have hjrange : ¬ i - 32 + n.toNat < 32 := by omega
      have hif : ¬ i + n.toNat < 32 := by omega
      have hout : 32 ≤ i + n.toNat - 32 := by omega
      rw [BitVec.getLsbD_of_ge hi _ hout]
      simp [hif]
      have hout2 : 32 ≤ n.toNat + (i - 32) := by omega
      exact BitVec.getLsbD_of_ge hi _ hout2

omit [ExternalCalls] in
private theorem decompose_shru_2 (x : Int64) (n : Int32)
    (hnlo : 32 ≤ n.toNat) (hnhi : n.toNat < 64) :
    I64.shru' x n = I64.ofwords I32.zero
      (I32.shru (I64.hiword x) (I32.sub n I32.iwordsize)) := by
  have hsub := sub_wordsize_toNat n hnlo hnhi
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  simp only [I64.shru', I64.shru, BitVec.ushiftRight_eq',
    mixed_count_toNat]
  rw [BitVec.getLsbD_ushiftRight, I64.ofwords_eq_append]
  simp only [BitVec.getLsbD_append, I32.zero, I32.repr, I32.shru,
    BitVec.ushiftRight_eq', I64.hiword]
  rw [BitVec.getLsbD_ushiftRight, hsub]
  have hadd : n.toNat + i = i + n.toNat := Nat.add_comm _ _
  rw [hadd]
  by_cases hilow : i < 32
  · by_cases hrange : i + n.toNat < 64
    · have hc : n.toNat - 32 + i < 32 := by omega
      have heq : 32 + (n.toNat - 32 + i) = i + n.toNat := by omega
      simp [hilow, hrange, hc, heq]
    · have hc : ¬ n.toNat - 32 + i < 32 := by omega
      have hout : 64 ≤ i + n.toNat := by omega
      rw [BitVec.getLsbD_of_ge x _ hout]
      simp [hilow, hc]
  · have hout : 64 ≤ i + n.toNat := by omega
    rw [BitVec.getLsbD_of_ge x _ hout]
    simp [hilow]

omit [ExternalCalls] in
private theorem declared_i64_shr
    (hhelpers : helper_functions_declared prog hf) :
    helper_declared prog hf.i64_shr "__compcert_i64_shr" sig_li_l :=
  hhelpers.2.2.2.2.2.2.2.2.2.2.2.1

/-- `SplitLongproof.eval_shrluimm`. -/
theorem eval_shrluimm (n : Int32)
    (hhelpers : helper_functions_declared prog hf) :
    unary_constructor_sound prog sp e m
      (fun a => shrluimm (hf := hf) a n)
      (fun v => Val.shrlu v (.Vint n)) := by
  intro le a x ha
  unfold shrluimm
  dsimp only
  apply eval_shift_imm (P := fun expr =>
    ∃ v, EvalExpr ge sp e m le expr v ∧
      Val.lessdef (Val.shrlu x (.Vint n)) v)
  · intro hn
    subst n
    refine ⟨x, ha, ?_⟩
    cases x with
    | Vlong value =>
        simp only [Val.shrlu,
          show I32.ltu I32.zero I64.iwordsize' = true by decide,
          if_true, I64.shru'_zero]
        exact .lessdef_refl _
    | Vundef => exact .lessdef_undef _
    | Vint value => exact .lessdef_undef _
    | Vfloat value => exact .lessdef_undef _
    | Vsingle value => exact .lessdef_undef _
    | Vptr b ofs => exact .lessdef_undef _
  · intro hrange hn32 hsub hn64
    apply eval_splitlong prog sp e m le a _ x
      (fun v => Val.shrlu v (.Vint n))
    · intro le hi lo vhi vlo hhi hlo
      obtain ⟨slo, eslo, lslo⟩ :=
        SelectOpproof.eval_shruimm ge sp e m n le lo vlo hlo
      obtain ⟨shi, eshi, lshi⟩ :=
        SelectOpproof.eval_shruimm ge sp e m n le hi vhi hhi
      obtain ⟨cross, ecross, lcross⟩ :=
        SelectOpproof.eval_shlimm ge sp e m (I32.sub I32.iwordsize n)
          le hi vhi hhi
      obtain ⟨rlo, erlo, lrlo⟩ :=
        SelectOpproof.eval_or ge sp e m le (SelectOp.shruimm lo n) slo
          (SelectOp.shlimm hi (I32.sub I32.iwordsize n)) cross eslo ecross
      refine ⟨Val.longofwords shi rlo,
        eval_makelong prog sp e m le _ _ _ _ eshi erlo, ?_⟩
      intro p q hp hq
      subst vhi; subst vlo
      have lslo' : Val.lessdef (.Vint (I32.shru q n)) slo := by
        simpa only [Val.shru, hn32, if_true] using lslo
      have lshi' : Val.lessdef (.Vint (I32.shru p n)) shi := by
        simpa only [Val.shru, hn32, if_true] using lshi
      have lcross' : Val.lessdef
          (.Vint (I32.shl p (I32.sub I32.iwordsize n))) cross := by
        simpa only [Val.shl, hsub, if_true] using lcross
      cases lslo' with
      | lessdef_refl _ =>
          cases lshi' with
          | lessdef_refl _ =>
              cases lcross' with
              | lessdef_refl _ =>
                  change Val.lessdef
                    (.Vint (I32.or (I32.shru q n)
                      (I32.shl p (I32.sub I32.iwordsize n)))) rlo at lrlo
                  cases lrlo with
                  | lessdef_refl _ =>
                      simp only [Val.longofwords, Val.shrlu, hn64, if_true]
                      rw [decompose_shru_1 p q n hn32]
    · cases x <;> simp only [Val.shrlu] <;> trivial
    · exact ha
  · intro hrange hsub
    obtain ⟨vhi, hhi, lhi⟩ := eval_highlong prog sp e m le a x ha
    obtain ⟨shifted, hshifted, lshifted⟩ :=
      SelectOpproof.eval_shruimm ge sp e m (I32.sub n I32.iwordsize)
        le (highlong a) vhi hhi
    have hzero := eval_intconst prog sp e m le I32.zero
    refine ⟨Val.longofwords (.Vint I32.zero) shifted,
      eval_makelong prog sp e m le _ _ _ _ hzero hshifted, ?_⟩
    cases x with
    | Vlong value =>
        change Val.lessdef (.Vint (I64.hiword value)) vhi at lhi
        cases lhi with
        | lessdef_refl _ =>
            have lshifted' : Val.lessdef
                (.Vint (I32.shru (I64.hiword value)
                  (I32.sub n I32.iwordsize))) shifted := by
              simpa only [Val.shru, hsub, if_true] using lshifted
            cases lshifted' with
            | lessdef_refl _ =>
                have hnlo : 32 ≤ n.toNat := by
                  simp only [I32.unsigned] at hrange
                  omega
                have hnhi : n.toNat < 64 := by
                  simp only [I32.unsigned] at hrange
                  omega
                have hn64 : I32.ltu n I64.iwordsize' = true := by
                  simp only [I32.ltu, BitVec.ult_eq_decide,
                    decide_eq_true_eq]
                  simpa only [show I64.iwordsize'.toNat = 64 by decide]
                simp only [Val.shrlu, hn64, if_true, Val.longofwords]
                rw [decompose_shru_2 value n hnlo hnhi]
                exact .lessdef_refl _
    | Vundef => exact .lessdef_undef _
    | Vint value => exact .lessdef_undef _
    | Vfloat value => exact .lessdef_undef _
    | Vsingle value => exact .lessdef_undef _
    | Vptr b ofs => exact .lessdef_undef _
  · refine ⟨Val.shrlu x (.Vint n), ?_, .lessdef_refl _⟩
    apply eval_helper_2 prog sp e m (.BI_standard .BI_i64_shr) le
      hf.i64_shr "__compcert_i64_shr" sig_li_l a
      (.Eop (.Ointconst n) .Enil) x (.Vint n) (Val.shrlu x (.Vint n)) ha
      (eval_intconst prog sp e m le n) (declared_i64_shr prog hf hhelpers) rfl
    rfl

/-- `SplitLongproof.eval_shll`. -/
theorem eval_shll (hhelpers : helper_functions_declared prog hf) :
    binary_constructor_sound prog sp e m
      (shll (hf := hf)) Val.shll := by
  intro le a x b y ha hb
  unfold shll
  split <;> rename_i hic
  · have hy := is_intconst_sound prog sp e m le b y _ hic hb
    subst y
    exact eval_shllimm prog hf sp e m _ hhelpers le a x ha
  · refine ⟨Val.shll x y, ?_, .lessdef_refl _⟩
    apply eval_helper_2 prog sp e m (.BI_standard .BI_i64_shl) le
      hf.i64_shl "__compcert_i64_shl" sig_li_l a b x y (Val.shll x y)
      ha hb (declared_i64_shl prog hf hhelpers) rfl
    rfl

/-- `SplitLongproof.eval_shrlu`. -/
theorem eval_shrlu (hhelpers : helper_functions_declared prog hf) :
    binary_constructor_sound prog sp e m
      (shrlu (hf := hf)) Val.shrlu := by
  intro le a x b y ha hb
  unfold shrlu
  split <;> rename_i hic
  · have hy := is_intconst_sound prog sp e m le b y _ hic hb
    subst y
    exact eval_shrluimm prog hf sp e m _ hhelpers le a x ha
  · refine ⟨Val.shrlu x y, ?_, .lessdef_refl _⟩
    apply eval_helper_2 prog sp e m (.BI_standard .BI_i64_shr) le
      hf.i64_shr "__compcert_i64_shr" sig_li_l a b x y (Val.shrlu x y)
      ha hb (declared_i64_shr prog hf hhelpers) rfl
    rfl

omit [ExternalCalls] in
private theorem decompose_shr_1 (hi lo n : Int32)
    (hn : I32.ltu n I32.iwordsize = true) :
    I64.shr' (I64.ofwords hi lo) n =
      I64.ofwords (I32.shr hi n)
        (I32.or (I32.shru lo n)
          (I32.shl hi (I32.sub I32.iwordsize n))) := by
  have hnt : n.toNat < 32 := I32.ltu_iwordsize_inv n hn
  have hsub := sub_iwordsize_count n hnt
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  rw [I64.ofwords_eq_append]
  simp only [I64.shr', I64.shr, BitVec.sshiftRight_eq',
    mixed_count_toNat]
  rw [BitVec.getLsbD_sshiftRight]
  rw [I64.ofwords_eq_append]
  simp only [BitVec.getLsbD_append, I32.or, BitVec.getLsbD_or,
    I32.shru, BitVec.ushiftRight_eq', I32.shl, BitVec.shiftLeft_eq',
    I32.shr, BitVec.sshiftRight_eq']
  rw [BitVec.getLsbD_ushiftRight, hsub]
  have hadd : n.toNat + i = i + n.toNat := Nat.add_comm _ _
  rw [hadd]
  by_cases hilow : i < 32
  · have hiin : ¬ 64 ≤ i := by omega
    have htotal : i + n.toNat < 64 := by omega
    simp only [hilow, if_pos]
    by_cases hcross : i + n.toNat < 32
    · have hshift : i < 32 - n.toNat := by omega
      simp [hcross, hshift, hiin, htotal]
    · have hshift : ¬ i < 32 - n.toNat := by omega
      have heq : i + n.toNat - 32 = i - (32 - n.toNat) := by omega
      have hloout : 32 ≤ i + n.toNat := by omega
      rw [BitVec.getLsbD_of_ge lo _ hloout]
      simp [hcross, hshift, heq, hiin, htotal]
      exact fun _ => hilow
  · have hj : i - 32 < 32 := by omega
    have hiin : ¬ 64 ≤ i := by omega
    have hjin : ¬ 32 ≤ i - 32 := by omega
    simp only [hilow, if_false]
    rw [BitVec.getLsbD_sshiftRight]
    by_cases hrange : i + n.toNat < 64
    · have hjrange : i - 32 + n.toNat < 32 := by omega
      have hif : ¬ i + n.toNat < 32 := by omega
      have heq : i + n.toNat - 32 = i - 32 + n.toNat := by omega
      have hadd2 : n.toNat + (i - 32) = i - 32 + n.toNat :=
        Nat.add_comm _ _
      simp [hif, hrange, hjrange, heq, hadd2, hiin, hjin]
    · have hjrange' : ¬ n.toNat + (i - 32) < 32 := by omega
      have hif : ¬ i + n.toNat < 32 := by omega
      have hmsb : (hi ++ lo).msb = hi.msb := by
        rw [BitVec.msb_append]
        simp
      simp [hrange, hjrange', hiin, hjin, hmsb,
        BitVec.msb_eq_getLsbD_last]

omit [ExternalCalls] in
private theorem decompose_shr_2 (x : Int64) (n : Int32)
    (hnlo : 32 ≤ n.toNat) (hnhi : n.toNat < 64) :
    I64.shr' x n = I64.ofwords
      (I32.shr (I64.hiword x) (I32.repr 31))
      (I32.shr (I64.hiword x) (I32.sub n I32.iwordsize)) := by
  have hsub := sub_wordsize_toNat n hnlo hnhi
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  simp only [I64.shr', I64.shr, BitVec.sshiftRight_eq',
    mixed_count_toNat]
  rw [BitVec.getLsbD_sshiftRight, I64.ofwords_eq_append]
  simp only [BitVec.getLsbD_append, I32.shr, BitVec.sshiftRight_eq',
    I64.hiword]
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_sshiftRight, hsub]
  have h31 : (I32.repr 31).toNat = 31 := by decide
  rw [h31]
  have hadd : n.toNat + i = i + n.toNat := Nat.add_comm _ _
  rw [hadd]
  have hiin : ¬ 64 ≤ i := by omega
  have hmsb : x.msb = (x.extractLsb' 32 32).msb := by
    rw [BitVec.msb_extractLsb']
    simp only [show decide (0 < 32) = true by decide,
      show decide (32 + 32 ≤ 64) = true by decide,
      Bool.true_and, show 64 - (32 + 32) = 0 by decide]
    exact BitVec.msb_eq_getMsbD_zero x
  by_cases hilow : i < 32
  · have hin : ¬ 32 ≤ i := by omega
    by_cases hrange : i + n.toNat < 64
    · have hc : n.toNat - 32 + i < 32 := by omega
      have heq : 32 + (n.toNat - 32 + i) = i + n.toNat := by omega
      simp [hilow, hiin, hin, hrange, hc, heq]
    · have hc : ¬ n.toNat - 32 + i < 32 := by omega
      simp [hilow, hiin, hin, hrange, hc, hmsb,
        BitVec.msb_eq_getLsbD_last]
  · have hj : i - 32 < 32 := by omega
    have hjin : ¬ 32 ≤ i - 32 := by omega
    have hrange : ¬ i + n.toNat < 64 := by omega
    by_cases hjzero : i - 32 = 0
    · simp [hilow, hiin, hrange, hjzero, hmsb,
        BitVec.msb_eq_getLsbD_last]
    · have h31range : ¬ 31 + (i - 32) < 32 := by omega
      simp [hilow, hiin, hjin, hrange, h31range, hmsb,
        BitVec.msb_eq_getLsbD_last]

omit [ExternalCalls] in
private theorem declared_i64_sar
    (hhelpers : helper_functions_declared prog hf) :
    helper_declared prog hf.i64_sar "__compcert_i64_sar" sig_li_l :=
  hhelpers.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `SplitLongproof.eval_shrlimm`. -/
theorem eval_shrlimm (n : Int32)
    (hhelpers : helper_functions_declared prog hf) :
    unary_constructor_sound prog sp e m
      (fun a => shrlimm (hf := hf) a n)
      (fun v => Val.shrl v (.Vint n)) := by
  intro le a x ha
  unfold shrlimm
  dsimp only
  apply eval_shift_imm (P := fun expr =>
    ∃ v, EvalExpr ge sp e m le expr v ∧
      Val.lessdef (Val.shrl x (.Vint n)) v)
  · intro hn
    subst n
    refine ⟨x, ha, ?_⟩
    cases x with
    | Vlong value =>
        simp only [Val.shrl,
          show I32.ltu I32.zero I64.iwordsize' = true by decide,
          if_true, I64.shr'_zero]
        exact .lessdef_refl _
    | Vundef => exact .lessdef_undef _
    | Vint value => exact .lessdef_undef _
    | Vfloat value => exact .lessdef_undef _
    | Vsingle value => exact .lessdef_undef _
    | Vptr b ofs => exact .lessdef_undef _
  · intro hrange hn32 hsub hn64
    apply eval_splitlong prog sp e m le a _ x
      (fun v => Val.shrl v (.Vint n))
    · intro le hi lo vhi vlo hhi hlo
      obtain ⟨slo, eslo, lslo⟩ :=
        SelectOpproof.eval_shruimm ge sp e m n le lo vlo hlo
      obtain ⟨shi, eshi, lshi⟩ :=
        SelectOpproof.eval_shrimm ge sp e m n le hi vhi hhi
      obtain ⟨cross, ecross, lcross⟩ :=
        SelectOpproof.eval_shlimm ge sp e m (I32.sub I32.iwordsize n)
          le hi vhi hhi
      obtain ⟨rlo, erlo, lrlo⟩ :=
        SelectOpproof.eval_or ge sp e m le (SelectOp.shruimm lo n) slo
          (SelectOp.shlimm hi (I32.sub I32.iwordsize n)) cross eslo ecross
      refine ⟨Val.longofwords shi rlo,
        eval_makelong prog sp e m le _ _ _ _ eshi erlo, ?_⟩
      intro p q hp hq
      subst vhi; subst vlo
      have lslo' : Val.lessdef (.Vint (I32.shru q n)) slo := by
        simpa only [Val.shru, hn32, if_true] using lslo
      have lshi' : Val.lessdef (.Vint (I32.shr p n)) shi := by
        simpa only [Val.shr, hn32, if_true] using lshi
      have lcross' : Val.lessdef
          (.Vint (I32.shl p (I32.sub I32.iwordsize n))) cross := by
        simpa only [Val.shl, hsub, if_true] using lcross
      cases lslo' with
      | lessdef_refl _ =>
          cases lshi' with
          | lessdef_refl _ =>
              cases lcross' with
              | lessdef_refl _ =>
                  change Val.lessdef
                    (.Vint (I32.or (I32.shru q n)
                      (I32.shl p (I32.sub I32.iwordsize n)))) rlo at lrlo
                  cases lrlo with
                  | lessdef_refl _ =>
                      simp only [Val.longofwords, Val.shrl, hn64, if_true]
                      rw [decompose_shr_1 p q n hn32]
    · cases x <;> simp only [Val.shrl] <;> trivial
    · exact ha
  · intro hrange hsub
    obtain ⟨vhi, hhi, lhi⟩ := eval_highlong prog sp e m le a x ha
    have hv0 : EvalExpr ge sp e m (vhi :: le) (.Eletvar 0) vhi :=
      eval_letvar_zero prog sp e m le vhi
    obtain ⟨shifted, hshifted, lshifted⟩ :=
      SelectOpproof.eval_shrimm ge sp e m (I32.sub n I32.iwordsize)
        (vhi :: le) (.Eletvar 0) vhi hv0
    obtain ⟨sign, hsign, lsign⟩ :=
      SelectOpproof.eval_shrimm ge sp e m (I32.repr 31)
        (vhi :: le) (.Eletvar 0) vhi hv0
    have hbody : EvalExpr ge sp e m (vhi :: le)
        (makelong (SelectOp.shrimm (.Eletvar 0) (I32.repr 31))
          (SelectOp.shrimm (.Eletvar 0) (I32.sub n I32.iwordsize)))
        (Val.longofwords sign shifted) :=
      eval_makelong prog sp e m (vhi :: le) _ _ _ _ hsign hshifted
    refine ⟨Val.longofwords sign shifted,
      .eval_Elet le (highlong a) _ vhi _ hhi hbody, ?_⟩
    cases x with
    | Vlong value =>
        change Val.lessdef (.Vint (I64.hiword value)) vhi at lhi
        cases lhi with
        | lessdef_refl _ =>
            have lshifted' : Val.lessdef
                (.Vint (I32.shr (I64.hiword value)
                  (I32.sub n I32.iwordsize))) shifted := by
              simpa only [Val.shr, hsub, if_true] using lshifted
            have h31 : I32.ltu (I32.repr 31) I32.iwordsize = true := by decide
            have lsign' : Val.lessdef
                (.Vint (I32.shr (I64.hiword value) (I32.repr 31))) sign := by
              simpa only [Val.shr, h31, if_true] using lsign
            cases lshifted' with
            | lessdef_refl _ =>
                cases lsign' with
                | lessdef_refl _ =>
                    have hnlo : 32 ≤ n.toNat := by
                      simp only [I32.unsigned] at hrange
                      omega
                    have hnhi : n.toNat < 64 := by
                      simp only [I32.unsigned] at hrange
                      omega
                    have hn64 : I32.ltu n I64.iwordsize' = true := by
                      simp only [I32.ltu, BitVec.ult_eq_decide,
                        decide_eq_true_eq]
                      simpa only [show I64.iwordsize'.toNat = 64 by decide]
                    simp only [Val.shrl, hn64, if_true, Val.longofwords]
                    rw [decompose_shr_2 value n hnlo hnhi]
                    exact .lessdef_refl _
    | Vundef => exact .lessdef_undef _
    | Vint value => exact .lessdef_undef _
    | Vfloat value => exact .lessdef_undef _
    | Vsingle value => exact .lessdef_undef _
    | Vptr b ofs => exact .lessdef_undef _
  · refine ⟨Val.shrl x (.Vint n), ?_, .lessdef_refl _⟩
    apply eval_helper_2 prog sp e m (.BI_standard .BI_i64_sar) le
      hf.i64_sar "__compcert_i64_sar" sig_li_l a
      (.Eop (.Ointconst n) .Enil) x (.Vint n) (Val.shrl x (.Vint n)) ha
      (eval_intconst prog sp e m le n) (declared_i64_sar prog hf hhelpers) rfl
    rfl

/-- `SplitLongproof.eval_shrl`. -/
theorem eval_shrl (hhelpers : helper_functions_declared prog hf) :
    binary_constructor_sound prog sp e m
      (shrl (hf := hf)) Val.shrl := by
  intro le a x b y ha hb
  unfold shrl
  split <;> rename_i hic
  · have hy := is_intconst_sound prog sp e m le b y _ hic hb
    subst y
    exact eval_shrlimm prog hf sp e m _ hhelpers le a x ha
  · refine ⟨Val.shrl x y, ?_, .lessdef_refl _⟩
    apply eval_helper_2 prog sp e m (.BI_standard .BI_i64_sar) le
      hf.i64_sar "__compcert_i64_sar" sig_li_l a b x y (Val.shrl x y)
      ha hb (declared_i64_sar prog hf hhelpers) rfl
    rfl

/-- `SplitLongproof.eval_addl`.  On this X86 configuration `ptr64` is
    definitionally true, so the source theorem's 32-bit premise is impossible. -/
theorem eval_addl (hptr : Archi.ptr64 = false) :
    binary_constructor_sound prog sp e m addl Val.addl := by
  simp [Archi.ptr64] at hptr

/-- `SplitLongproof.eval_subl`.  On this X86 configuration `ptr64` is
    definitionally true, so the source theorem's 32-bit premise is impossible. -/
theorem eval_subl (hptr : Archi.ptr64 = false) :
    binary_constructor_sound prog sp e m subl Val.subl := by
  simp [Archi.ptr64] at hptr

omit [ExternalCalls] in
private def low64 (x : Int32) : Int64 := x.setWidth 64

omit [ExternalCalls] in
private def high64 (x : Int32) : Int64 := x.setWidth 64 <<< 32

omit [ExternalCalls] in
private theorem hiword_eq_extract (x : Int64) :
    I64.hiword x = x.extractLsb' 32 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [I64.hiword, BitVec.getLsbD_extractLsb']

omit [ExternalCalls] in
private theorem mul'_eq_low64 (x y : Int32) :
    I64.mul' x y = low64 x * low64 y := by
  unfold I64.mul' I64.repr I32.unsigned low64
  rw [BitVec.ofInt_mul]
  congr 1 <;> apply BitVec.eq_of_toNat_eq <;> simp

omit [ExternalCalls] in
private theorem high64_mul_high64 (x y : Int32) :
    high64 x * high64 y = (0#64) := by
  unfold high64
  bv_decide

omit [ExternalCalls] in
private theorem high64_mul_low64 (x y : Int32) :
    high64 x * low64 y = high64 (I32.mul x y) := by
  unfold high64 low64 I32.mul
  bv_decide

omit [ExternalCalls] in
private theorem low64_mul_high64 (x y : Int32) :
    low64 x * high64 y = high64 (I32.mul x y) := by
  unfold high64 low64 I32.mul
  bv_decide

omit [ExternalCalls] in
private theorem ofwords_sum (hi lo : Int32) :
    I64.ofwords hi lo = high64 hi + low64 lo := by
  unfold I64.ofwords high64 low64
  bv_decide

omit [ExternalCalls] in
private theorem add_high_words (p : Int64) (c d : Int32) :
    I64.ofwords (I32.add (I32.add (I64.hiword p) c) d)
        (I64.loword p) = p + high64 c + high64 d := by
  rw [hiword_eq_extract]
  unfold I64.ofwords I64.loword I32.add high64
  bv_decide

omit [ExternalCalls] in
private theorem add_reorder (a b p : Int64) :
    a + (b + p) = p + b + a := by
  rw [← BitVec.add_assoc, BitVec.add_comm (a + b) p,
    BitVec.add_comm a b, ← BitVec.add_assoc]

omit [ExternalCalls] in
private theorem decompose_mul (hi₁ lo₁ hi₂ lo₂ : Int32) :
    I64.mul (I64.ofwords hi₁ lo₁) (I64.ofwords hi₂ lo₂) =
      I64.ofwords
        (I32.add
          (I32.add (I64.hiword (I64.mul' lo₁ lo₂)) (I32.mul lo₁ hi₂))
          (I32.mul hi₁ lo₂))
        (I64.loword (I64.mul' lo₁ lo₂)) := by
  unfold I64.mul
  rw [ofwords_sum hi₁ lo₁, ofwords_sum hi₂ lo₂]
  rw [BitVec.add_mul, BitVec.mul_add, BitVec.mul_add]
  rw [high64_mul_high64, high64_mul_low64, low64_mul_high64,
    ← mul'_eq_low64]
  rw [add_high_words]
  simp only [BitVec.zero_add]
  exact add_reorder _ _ _

/-- `SplitLongproof.eval_mull_base`. -/
theorem eval_mull_base :
    binary_constructor_sound prog sp e m mull_base Val.mull := by
  intro le a x b y ha hb
  unfold mull_base
  apply eval_splitlong2 prog sp e m le a b _ x y Val.mull
  · intro le a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂
    let product := Val.mull' x₂ y₂
    have hproduct : EvalExpr ge sp e m le
        (.Ebuiltin (.EF_builtin "__builtin_mull" sig_ii_l)
          (.Econs a₂ (.Econs b₂ .Enil))) product := by
      apply eval_builtin_2 prog sp e m (.BI_standard .BI_mull) le
        "__builtin_mull" sig_ii_l a₂ b₂ x₂ y₂ product hx₂ hy₂ rfl
      rfl
    have hv0 : EvalExpr ge sp e m (product :: le) (.Eletvar 0) product :=
      eval_letvar_zero prog sp e m le product
    have hlow : EvalExpr ge sp e m (product :: le)
        (.Eop .Olowlong (.Econs (.Eletvar 0) .Enil))
        (Val.loword product) :=
      eval_loword prog sp e m (product :: le) (.Eletvar 0) product hv0
    have hhigh : EvalExpr ge sp e m (product :: le)
        (.Eop .Ohighlong (.Econs (.Eletvar 0) .Enil))
        (Val.hiword product) :=
      eval_hiword prog sp e m (product :: le) (.Eletvar 0) product hv0
    have hx₁' := CminorSel.eval_lift (w := product) hx₁
    have hx₂' := CminorSel.eval_lift (w := product) hx₂
    have hy₁' := CminorSel.eval_lift (w := product) hy₁
    have hy₂' := CminorSel.eval_lift (w := product) hy₂
    obtain ⟨cross₁, hcross₁, lcross₁⟩ :=
      SelectOpproof.eval_mul ge sp e m (product :: le)
        (lift a₂) x₂ (lift b₁) y₁ hx₂' hy₁'
    obtain ⟨cross₂, hcross₂, lcross₂⟩ :=
      SelectOpproof.eval_mul ge sp e m (product :: le)
        (lift a₁) x₁ (lift b₂) y₂ hx₁' hy₂'
    obtain ⟨sum₁, hsum₁, lsum₁⟩ :=
      SelectOpproof.eval_add ge sp e m (product :: le)
        (.Eop .Ohighlong (.Econs (.Eletvar 0) .Enil))
        (Val.hiword product)
        (SelectOp.mul (lift a₂) (lift b₁)) cross₁ hhigh hcross₁
    obtain ⟨sum₂, hsum₂, lsum₂⟩ :=
      SelectOpproof.eval_add ge sp e m (product :: le)
        (SelectOp.add
          (.Eop .Ohighlong (.Econs (.Eletvar 0) .Enil))
          (SelectOp.mul (lift a₂) (lift b₁))) sum₁
        (SelectOp.mul (lift a₁) (lift b₂)) cross₂ hsum₁ hcross₂
    have hbody : EvalExpr ge sp e m (product :: le)
        (makelong
          (SelectOp.add
            (SelectOp.add
              (.Eop .Ohighlong (.Econs (.Eletvar 0) .Enil))
              (SelectOp.mul (lift a₂) (lift b₁)))
            (SelectOp.mul (lift a₁) (lift b₂)))
          (.Eop .Olowlong (.Econs (.Eletvar 0) .Enil)))
        (Val.longofwords sum₂ (Val.loword product)) :=
      eval_makelong prog sp e m (product :: le) _ _ _ _ hsum₂ hlow
    refine ⟨Val.longofwords sum₂ (Val.loword product),
      .eval_Elet le
        (.Ebuiltin (.EF_builtin "__builtin_mull" sig_ii_l)
          (.Econs a₂ (.Econs b₂ .Enil))) _ product _ hproduct hbody, ?_⟩
    intro p₁ p₂ q₁ q₂ hp₁ hp₂ hq₁ hq₂
    subst x₁; subst x₂; subst y₁; subst y₂
    dsimp only [product] at lcross₁ lcross₂ lsum₁ lsum₂ ⊢
    change Val.lessdef (.Vint (I32.mul p₂ q₁)) cross₁ at lcross₁
    change Val.lessdef (.Vint (I32.mul p₁ q₂)) cross₂ at lcross₂
    cases lcross₁ with
    | lessdef_refl _ =>
        cases lcross₂ with
        | lessdef_refl _ =>
            change Val.lessdef
              (.Vint (I32.add (I64.hiword (I64.mul' p₂ q₂))
                (I32.mul p₂ q₁))) sum₁ at lsum₁
            cases lsum₁ with
            | lessdef_refl _ =>
                change Val.lessdef
                  (.Vint (I32.add
                    (I32.add (I64.hiword (I64.mul' p₂ q₂))
                      (I32.mul p₂ q₁))
                    (I32.mul p₁ q₂))) sum₂ at lsum₂
                cases lsum₂ with
                | lessdef_refl _ =>
                    simp only [Val.longofwords, Val.loword, Val.mull,
                      Val.mull']
                    rw [decompose_mul p₁ p₂ q₁ q₂]
  · cases x <;> cases y <;> simp only [Val.mull] <;> trivial
  · exact ha
  · exact hb

/-- `SplitLongproof.eval_mullimm`. -/
theorem eval_mullimm (n : Int64)
    (hhelpers : helper_functions_declared prog hf) :
    unary_constructor_sound prog sp e m
      (@mullimm hf n) (fun v => Val.mull v (.Vlong n)) := by
  intro le a x ha
  unfold mullimm
  by_cases hz : I64.eq n I64.zero = true
  · rw [hz]
    have hn := I64.same_if_eq n I64.zero hz
    subst n
    refine ⟨.Vlong I64.zero, eval_longconst prog sp e m le I64.zero, ?_⟩
    cases x <;> simp only [Val.mull] <;> try exact .lessdef_undef _
    case Vlong value =>
      rw [I64.mul_zero]
      exact .lessdef_refl _
  · rw [show I64.eq n I64.zero = false by
      cases h : I64.eq n I64.zero <;> simp_all]
    by_cases ho : I64.eq n I64.one = true
    · rw [ho]
      have hn := I64.same_if_eq n I64.one ho
      subst n
      refine ⟨x, ha, ?_⟩
      cases x <;> simp only [Val.mull] <;> try exact .lessdef_undef _
      case Vlong value =>
        rw [I64.mul_one]
        exact .lessdef_refl _
    · rw [show I64.eq n I64.one = false by
        cases h : I64.eq n I64.one <;> simp_all]
      cases hp : I64.is_power2' n with
      | some shift =>
          dsimp only
          obtain ⟨v, hv, lv⟩ :=
            eval_shllimm prog hf sp e m shift hhelpers le a x ha
          refine ⟨v, hv, ?_⟩
          have hrange := I64.is_power2'_range n shift hp
          cases x with
          | Vlong value =>
              simp only [Val.mull, Val.shll, hrange, if_true] at lv ⊢
              rw [I64.mul_pow2' value n shift hp]
              exact lv
          | Vundef => exact .lessdef_undef _
          | Vint value => exact .lessdef_undef _
          | Vfloat value => exact .lessdef_undef _
          | Vsingle value => exact .lessdef_undef _
          | Vptr b ofs => exact .lessdef_undef _
      | none =>
          exact eval_mull_base prog sp e m le a x (longconst n) (.Vlong n)
            ha (eval_longconst prog sp e m le n)

/-- `SplitLongproof.eval_mull`. -/
theorem eval_mull (hhelpers : helper_functions_declared prog hf) :
    binary_constructor_sound prog sp e m
      (@mull hf) Val.mull := by
  intro le a x b y ha hb
  unfold mull
  cases hca : is_longconst a with
  | some p =>
      have hx := is_longconst_sound prog sp e m le a x p hca ha
      subst x
      cases hcb : is_longconst b with
      | some q =>
          have hy := is_longconst_sound prog sp e m le b y q hcb hb
          subst y
          refine ⟨.Vlong (I64.mul p q),
            eval_longconst prog sp e m le (I64.mul p q), .lessdef_refl _⟩
      | none =>
          obtain ⟨v, hv, lv⟩ :=
            eval_mullimm prog hf sp e m p hhelpers le b y hb
          refine ⟨v, hv, ?_⟩
          rw [show Val.mull (.Vlong p) y = Val.mull y (.Vlong p) by
            cases y <;> simp only [Val.mull] <;> try rfl
            rw [I64.mul_commut]]
          exact lv
  | none =>
      cases hcb : is_longconst b with
      | some q =>
          have hy := is_longconst_sound prog sp e m le b y q hcb hb
          subst y
          exact eval_mullimm prog hf sp e m q hhelpers le a x ha
      | none =>
          exact eval_mull_base prog sp e m le a x b y ha hb

omit [ExternalCalls] in
private theorem declared_i64_umulh
    (hhelpers : helper_functions_declared prog hf) :
    helper_declared prog hf.i64_umulh "__compcert_i64_umulh" sig_ll_l := by
  rcases hhelpers with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, humulh, _⟩
  exact humulh

omit [ExternalCalls] in
private theorem declared_i64_smulh
    (hhelpers : helper_functions_declared prog hf) :
    helper_declared prog hf.i64_smulh "__compcert_i64_smulh" sig_ll_l := by
  rcases hhelpers with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hsmulh⟩
  exact hsmulh

/-- `SplitLongproof.eval_mullhu`. -/
theorem eval_mullhu (n : Int64)
    (hhelpers : helper_functions_declared prog hf) :
    unary_constructor_sound prog sp e m
      (fun a => mullhu (hf := hf) a n)
      (fun v => Val.mullhu v (.Vlong n)) := by
  intro le a x ha
  unfold mullhu
  refine ⟨Val.mullhu x (.Vlong n), ?_, .lessdef_refl _⟩
  apply eval_helper_2 prog sp e m (.BI_standard .BI_i64_umulh) le
    hf.i64_umulh "__compcert_i64_umulh" sig_ll_l a (longconst n)
    x (.Vlong n) (Val.mullhu x (.Vlong n)) ha
    (eval_longconst prog sp e m le n)
    (declared_i64_umulh prog hf hhelpers) rfl
  cases x <;> rfl

/-- `SplitLongproof.eval_mullhs`. -/
theorem eval_mullhs (n : Int64)
    (hhelpers : helper_functions_declared prog hf) :
    unary_constructor_sound prog sp e m
      (fun a => mullhs (hf := hf) a n)
      (fun v => Val.mullhs v (.Vlong n)) := by
  intro le a x ha
  unfold mullhs
  refine ⟨Val.mullhs x (.Vlong n), ?_, .lessdef_refl _⟩
  apply eval_helper_2 prog sp e m (.BI_standard .BI_i64_smulh) le
    hf.i64_smulh "__compcert_i64_smulh" sig_ll_l a (longconst n)
    x (.Vlong n) (Val.mullhs x (.Vlong n)) ha
    (eval_longconst prog sp e m le n)
    (declared_i64_smulh prog hf hhelpers) rfl
  cases x <;> rfl

/-- `SplitLongproof.eval_shrxlimm`.  The source statement is conditional
    on a 32-bit pointer target, which is impossible in this X86 configuration. -/
theorem eval_shrxlimm (le : Letenv) (a : Expr) (n : Int32) (x z : Val)
    (hptr : Archi.ptr64 = false)
    (_ha : EvalExpr ge sp e m le a x)
    (_hshrx : Val.shrxl x (.Vint n) = some z) :
    ∃ v, EvalExpr ge sp e m le (@shrxlimm hf a n) v ∧
      Val.lessdef z v := by
  simp [Archi.ptr64] at hptr

omit [ExternalCalls] in
private theorem declared_i64_sdiv
    (hhelpers : helper_functions_declared prog hf) :
    helper_declared prog hf.i64_sdiv "__compcert_i64_sdiv" sig_ll_l := by
  rcases hhelpers with ⟨_, _, _, _, _, _, hsdiv, _⟩
  exact hsdiv

omit [ExternalCalls] in
private theorem declared_i64_udiv
    (hhelpers : helper_functions_declared prog hf) :
    helper_declared prog hf.i64_udiv "__compcert_i64_udiv" sig_ll_l := by
  rcases hhelpers with ⟨_, _, _, _, _, _, _, hudiv, _⟩
  exact hudiv

omit [ExternalCalls] in
private theorem declared_i64_smod
    (hhelpers : helper_functions_declared prog hf) :
    helper_declared prog hf.i64_smod "__compcert_i64_smod" sig_ll_l := by
  rcases hhelpers with ⟨_, _, _, _, _, _, _, _, hsmod, _⟩
  exact hsmod

omit [ExternalCalls] in
private theorem declared_i64_umod
    (hhelpers : helper_functions_declared prog hf) :
    helper_declared prog hf.i64_umod "__compcert_i64_umod" sig_ll_l := by
  rcases hhelpers with ⟨_, _, _, _, _, _, _, _, _, humod, _⟩
  exact humod

/-- `SplitLongproof.eval_divlu_base`. -/
theorem eval_divlu_base (hhelpers : helper_functions_declared prog hf)
    (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le b y)
    (hdiv : Val.divlu x y = some z) :
    ∃ v, EvalExpr ge sp e m le (divlu_base (hf := hf) a b) v ∧
      Val.lessdef z v := by
  unfold divlu_base
  refine ⟨z, ?_, .lessdef_refl _⟩
  apply eval_helper_2 prog sp e m (.BI_standard .BI_i64_udiv) le
    hf.i64_udiv "__compcert_i64_udiv" sig_ll_l a b x y z ha hb
    (declared_i64_udiv prog hf hhelpers) rfl
  exact hdiv

/-- `SplitLongproof.eval_modlu_base`. -/
theorem eval_modlu_base (hhelpers : helper_functions_declared prog hf)
    (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le b y)
    (hmod : Val.modlu x y = some z) :
    ∃ v, EvalExpr ge sp e m le (modlu_base (hf := hf) a b) v ∧
      Val.lessdef z v := by
  unfold modlu_base
  refine ⟨z, ?_, .lessdef_refl _⟩
  apply eval_helper_2 prog sp e m (.BI_standard .BI_i64_umod) le
    hf.i64_umod "__compcert_i64_umod" sig_ll_l a b x y z ha hb
    (declared_i64_umod prog hf hhelpers) rfl
  exact hmod

/-- `SplitLongproof.eval_divls_base`. -/
theorem eval_divls_base (hhelpers : helper_functions_declared prog hf)
    (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le b y)
    (hdiv : Val.divls x y = some z) :
    ∃ v, EvalExpr ge sp e m le (divls_base (hf := hf) a b) v ∧
      Val.lessdef z v := by
  unfold divls_base
  refine ⟨z, ?_, .lessdef_refl _⟩
  apply eval_helper_2 prog sp e m (.BI_standard .BI_i64_sdiv) le
    hf.i64_sdiv "__compcert_i64_sdiv" sig_ll_l a b x y z ha hb
    (declared_i64_sdiv prog hf hhelpers) rfl
  exact hdiv

/-- `SplitLongproof.eval_modls_base`. -/
theorem eval_modls_base (hhelpers : helper_functions_declared prog hf)
    (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le b y)
    (hmod : Val.modls x y = some z) :
    ∃ v, EvalExpr ge sp e m le (modls_base (hf := hf) a b) v ∧
      Val.lessdef z v := by
  unfold modls_base
  refine ⟨z, ?_, .lessdef_refl _⟩
  apply eval_helper_2 prog sp e m (.BI_standard .BI_i64_smod) le
    hf.i64_smod "__compcert_i64_smod" sig_ll_l a b x y z ha hb
    (declared_i64_smod prog hf hhelpers) rfl
  exact hmod

omit [ExternalCalls] in
/-- `SplitLongproof.decompose_cmpl_eq_zero`. -/
theorem decompose_cmpl_eq_zero (hi lo : Int32) :
    I64.eq (I64.ofwords hi lo) I64.zero =
      I32.eq (I32.or hi lo) I32.zero := by
  apply Bool.eq_iff_iff.mpr
  simp only [I64.eq, I32.eq, beq_iff_eq]
  rw [I64.ofwords_eq_zero_iff]
  exact BitVec.or_eq_zero_iff.symm

omit [ExternalCalls] in
private theorem val_cmp_int (c : Comparison) (x y : Int32) :
    Val.cmp c (.Vint x) (.Vint y) = Val.of_bool (I32.cmp c x y) := by
  cases h : I32.cmp c x y <;>
    simp [Val.cmp, Val.cmp_bool, Val.of_optbool, Val.of_bool, h]

omit [ExternalCalls] in
private theorem val_cmpu_int (valid : Block → Int → Bool)
    (c : Comparison) (x y : Int32) :
    Val.cmpu valid c (.Vint x) (.Vint y) = Val.of_bool (I32.cmpu c x y) := by
  cases h : I32.cmpu c x y <;>
    simp [Val.cmpu, Val.cmpu_bool, Val.of_optbool, Val.of_bool, h]

omit [ExternalCalls] in
private theorem lessdef_of_bool_eq (b : Bool) (v : Val)
    (h : Val.lessdef (Val.of_bool b) v) : v = Val.of_bool b := by
  cases b <;> simp only [Val.of_bool, if_true] at h ⊢ <;>
    cases h <;> rfl

/-- `SplitLongproof.eval_cmpl_eq_zero`. -/
theorem eval_cmpl_eq_zero (le : Letenv) (a : Expr) (x : Int64)
    (ha : EvalExpr ge sp e m le a (.Vlong x)) :
    EvalExpr ge sp e m le (cmpl_eq_zero a)
      (Val.of_bool (I64.eq x I64.zero)) := by
  unfold cmpl_eq_zero
  apply eval_splitlong_strict prog sp e m le a _ x _ ha
  intro le hi lo hhi hlo
  obtain ⟨vor, hor, lor⟩ :=
    SelectOpproof.eval_or ge sp e m le hi (.Vint (I64.hiword x))
      lo (.Vint (I64.loword x)) hhi hlo
  change Val.lessdef
    (.Vint (I32.or (I64.hiword x) (I64.loword x))) vor at lor
  cases lor with
  | lessdef_refl _ =>
      obtain ⟨v, hv, lv⟩ :=
        SelectOpproof.eval_comp ge sp e m .Ceq le
          (SelectOp.or hi lo)
          (.Vint (I32.or (I64.hiword x) (I64.loword x)))
          (.Eop (.Ointconst I32.zero) .Enil) (.Vint I32.zero)
          hor (eval_intconst prog sp e m le I32.zero)
      rw [val_cmp_int] at lv
      change Val.lessdef
        (Val.of_bool
          (I32.eq (I32.or (I64.hiword x) (I64.loword x)) I32.zero)) v at lv
      have hrel : I64.eq x I64.zero =
          I32.eq (I32.or (I64.hiword x) (I64.loword x)) I32.zero := by
        calc
          I64.eq x I64.zero =
              I64.eq (I64.ofwords (I64.hiword x) (I64.loword x)) I64.zero := by
            rw [I64.ofwords_recompose]
          _ = _ := decompose_cmpl_eq_zero _ _
      cases hb : I32.eq (I32.or (I64.hiword x) (I64.loword x)) I32.zero <;>
        simp only [hb, Val.of_bool, if_true] at lv
      · cases lv with
        | lessdef_refl _ =>
            rw [hrel, hb]
            exact hv
      · cases lv with
        | lessdef_refl _ =>
            rw [hrel, hb]
            exact hv

/-- `SplitLongproof.eval_cmpl_ne_zero`. -/
theorem eval_cmpl_ne_zero (le : Letenv) (a : Expr) (x : Int64)
    (ha : EvalExpr ge sp e m le a (.Vlong x)) :
    EvalExpr ge sp e m le (cmpl_ne_zero a)
      (Val.of_bool (!(I64.eq x I64.zero))) := by
  unfold cmpl_ne_zero
  apply eval_splitlong_strict prog sp e m le a _ x _ ha
  intro le hi lo hhi hlo
  obtain ⟨vor, hor, lor⟩ :=
    SelectOpproof.eval_or ge sp e m le hi (.Vint (I64.hiword x))
      lo (.Vint (I64.loword x)) hhi hlo
  change Val.lessdef
    (.Vint (I32.or (I64.hiword x) (I64.loword x))) vor at lor
  cases lor with
  | lessdef_refl _ =>
      obtain ⟨v, hv, lv⟩ :=
        SelectOpproof.eval_comp ge sp e m .Cne le
          (SelectOp.or hi lo)
          (.Vint (I32.or (I64.hiword x) (I64.loword x)))
          (.Eop (.Ointconst I32.zero) .Enil) (.Vint I32.zero)
          hor (eval_intconst prog sp e m le I32.zero)
      rw [val_cmp_int] at lv
      change Val.lessdef
        (Val.of_bool
          (!(I32.eq (I32.or (I64.hiword x) (I64.loword x)) I32.zero))) v at lv
      have hrel : I64.eq x I64.zero =
          I32.eq (I32.or (I64.hiword x) (I64.loword x)) I32.zero := by
        calc
          I64.eq x I64.zero =
              I64.eq (I64.ofwords (I64.hiword x) (I64.loword x)) I64.zero := by
            rw [I64.ofwords_recompose]
          _ = _ := decompose_cmpl_eq_zero _ _
      cases hb : I32.eq (I32.or (I64.hiword x) (I64.loword x)) I32.zero <;>
        simp only [hb, Bool.not_false, Bool.not_true, Val.of_bool,
          if_true] at lv
      · cases lv with
        | lessdef_refl _ =>
            rw [hrel, hb]
            exact hv
      · cases lv with
        | lessdef_refl _ =>
            rw [hrel, hb]
            exact hv

/-- `SplitLongproof.eval_cmplu_gen`. -/
theorem eval_cmplu_gen (highCmp lowCmp : Comparison)
    (a b : Expr) (le : Letenv) (x y : Int64)
    (ha : EvalExpr ge sp e m le a (.Vlong x))
    (hb : EvalExpr ge sp e m le b (.Vlong y)) :
    EvalExpr ge sp e m le (cmplu_gen highCmp lowCmp a b)
      (Val.of_bool
        (if I32.eq (I64.hiword x) (I64.hiword y) then
          I32.cmpu lowCmp (I64.loword x) (I64.loword y)
        else I32.cmpu highCmp (I64.hiword x) (I64.hiword y))) := by
  unfold cmplu_gen
  apply eval_splitlong2_strict prog sp e m le a b _ x y _ ha hb
  intro le ahi alo bhi blo hahi halo hbhi hblo _hblo
  let choice := I32.eq (I64.hiword x) (I64.hiword y)
  have hargs : EvalExprList ge sp e m le
      (.Econs ahi (.Econs bhi .Enil))
      [.Vint (I64.hiword x), .Vint (I64.hiword y)] :=
    .eval_Econs le ahi _ _ [_] hahi
      (.eval_Econs le bhi .Enil _ [] hbhi (.eval_Enil le))
  have hcond : EvalCondExpr ge sp e m le
      (.CEcond (.Ccomp .Ceq) (.Econs ahi (.Econs bhi .Enil))) choice :=
    .eval_CEcond le (.Ccomp .Ceq) _ _ choice hargs rfl
  cases hc : I32.eq (I64.hiword x) (I64.hiword y) with
  | false =>
      have hcond' := hcond
      simp only [choice, hc] at hcond'
      have hbranch : EvalExpr ge sp e m le
          (.Eop (.Ocmp (.Ccompu highCmp))
            (.Econs ahi (.Econs bhi .Enil)))
          (Val.cmpu (Mem.valid_pointer m) highCmp
            (.Vint (I64.hiword x)) (.Vint (I64.hiword y))) :=
        eval_op2 prog sp e m le (.Ocmp (.Ccompu highCmp)) ahi bhi
          _ _ _ hahi hbhi rfl
      have hbranch' : EvalExpr ge sp e m le
          (.Eop (.Ocmp (.Ccompu highCmp))
            (.Econs ahi (.Econs bhi .Enil)))
          (Val.of_bool
            (I32.cmpu highCmp (I64.hiword x) (I64.hiword y))) := by
        rw [← val_cmpu_int (Mem.valid_pointer m)]
        exact hbranch
      simpa [choice, hc] using
        (EvalExpr.eval_Econdition le
          (.CEcond (.Ccomp .Ceq) (.Econs ahi (.Econs bhi .Enil)))
          (.Eop (.Ocmp (.Ccompu lowCmp)) (.Econs alo (.Econs blo .Enil)))
          (.Eop (.Ocmp (.Ccompu highCmp)) (.Econs ahi (.Econs bhi .Enil)))
          false _ hcond' hbranch')
  | true =>
      have hcond' := hcond
      simp only [choice, hc] at hcond'
      have hbranch : EvalExpr ge sp e m le
          (.Eop (.Ocmp (.Ccompu lowCmp))
            (.Econs alo (.Econs blo .Enil)))
          (Val.cmpu (Mem.valid_pointer m) lowCmp
            (.Vint (I64.loword x)) (.Vint (I64.loword y))) :=
        eval_op2 prog sp e m le (.Ocmp (.Ccompu lowCmp)) alo blo
          _ _ _ halo hblo rfl
      have hbranch' : EvalExpr ge sp e m le
          (.Eop (.Ocmp (.Ccompu lowCmp))
            (.Econs alo (.Econs blo .Enil)))
          (Val.of_bool
            (I32.cmpu lowCmp (I64.loword x) (I64.loword y))) := by
        rw [← val_cmpu_int (Mem.valid_pointer m)]
        exact hbranch
      simpa [choice, hc] using
        (EvalExpr.eval_Econdition le
          (.CEcond (.Ccomp .Ceq) (.Econs ahi (.Econs bhi .Enil)))
          (.Eop (.Ocmp (.Ccompu lowCmp)) (.Econs alo (.Econs blo .Enil)))
          (.Eop (.Ocmp (.Ccompu highCmp)) (.Econs ahi (.Econs bhi .Enil)))
          true _ hcond' hbranch')

omit [ExternalCalls] in
/-- `SplitLongproof.int64_eq_xor`. -/
theorem int64_eq_xor (p q : Int64) :
    I64.eq p q = I64.eq (I64.xor p q) I64.zero := by
  apply Bool.eq_iff_iff.mpr
  simp only [I64.eq, beq_iff_eq, I64.zero_def, I64.xor]
  exact BitVec.xor_eq_zero_iff.symm

/-- `SplitLongproof.eval_cmplu`.  Its source statement assumes a 32-bit
    pointer target; this X86 configuration has 64-bit pointers. -/
theorem eval_cmplu (c : Comparison) (le : Letenv)
    (a : Expr) (x : Val) (b : Expr) (y v : Val)
    (_ha : EvalExpr ge sp e m le a x)
    (_hb : EvalExpr ge sp e m le b y)
    (_hcmp : Val.cmplu (Mem.valid_pointer m) c x y = some v)
    (hptr : Archi.ptr64 = false) :
    EvalExpr ge sp e m le (cmplu c a b) v := by
  simp [Archi.ptr64] at hptr

/-- `SplitLongproof.eval_cmpl_gen`. -/
theorem eval_cmpl_gen (highCmp lowCmp : Comparison)
    (a b : Expr) (le : Letenv) (x y : Int64)
    (ha : EvalExpr ge sp e m le a (.Vlong x))
    (hb : EvalExpr ge sp e m le b (.Vlong y)) :
    EvalExpr ge sp e m le (cmpl_gen highCmp lowCmp a b)
      (Val.of_bool
        (if I32.eq (I64.hiword x) (I64.hiword y) then
          I32.cmpu lowCmp (I64.loword x) (I64.loword y)
        else I32.cmp highCmp (I64.hiword x) (I64.hiword y))) := by
  unfold cmpl_gen
  apply eval_splitlong2_strict prog sp e m le a b _ x y _ ha hb
  intro le ahi alo bhi blo hahi halo hbhi hblo _hblo
  let choice := I32.eq (I64.hiword x) (I64.hiword y)
  have hargs : EvalExprList ge sp e m le
      (.Econs ahi (.Econs bhi .Enil))
      [.Vint (I64.hiword x), .Vint (I64.hiword y)] :=
    .eval_Econs le ahi _ _ [_] hahi
      (.eval_Econs le bhi .Enil _ [] hbhi (.eval_Enil le))
  have hcond : EvalCondExpr ge sp e m le
      (.CEcond (.Ccomp .Ceq) (.Econs ahi (.Econs bhi .Enil))) choice :=
    .eval_CEcond le (.Ccomp .Ceq) _ _ choice hargs rfl
  cases hc : I32.eq (I64.hiword x) (I64.hiword y) with
  | false =>
      have hcond' := hcond
      simp only [choice, hc] at hcond'
      have hbranch : EvalExpr ge sp e m le
          (.Eop (.Ocmp (.Ccomp highCmp))
            (.Econs ahi (.Econs bhi .Enil)))
          (Val.cmp highCmp
            (.Vint (I64.hiword x)) (.Vint (I64.hiword y))) :=
        eval_op2 prog sp e m le (.Ocmp (.Ccomp highCmp)) ahi bhi
          _ _ _ hahi hbhi rfl
      have hbranch' : EvalExpr ge sp e m le
          (.Eop (.Ocmp (.Ccomp highCmp))
            (.Econs ahi (.Econs bhi .Enil)))
          (Val.of_bool
            (I32.cmp highCmp (I64.hiword x) (I64.hiword y))) := by
        rw [← val_cmp_int]
        exact hbranch
      simpa [choice, hc] using
        (EvalExpr.eval_Econdition le
          (.CEcond (.Ccomp .Ceq) (.Econs ahi (.Econs bhi .Enil)))
          (.Eop (.Ocmp (.Ccompu lowCmp)) (.Econs alo (.Econs blo .Enil)))
          (.Eop (.Ocmp (.Ccomp highCmp)) (.Econs ahi (.Econs bhi .Enil)))
          false _ hcond' hbranch')
  | true =>
      have hcond' := hcond
      simp only [choice, hc] at hcond'
      have hbranch : EvalExpr ge sp e m le
          (.Eop (.Ocmp (.Ccompu lowCmp))
            (.Econs alo (.Econs blo .Enil)))
          (Val.cmpu (Mem.valid_pointer m) lowCmp
            (.Vint (I64.loword x)) (.Vint (I64.loword y))) :=
        eval_op2 prog sp e m le (.Ocmp (.Ccompu lowCmp)) alo blo
          _ _ _ halo hblo rfl
      have hbranch' : EvalExpr ge sp e m le
          (.Eop (.Ocmp (.Ccompu lowCmp))
            (.Econs alo (.Econs blo .Enil)))
          (Val.of_bool
            (I32.cmpu lowCmp (I64.loword x) (I64.loword y))) := by
        rw [← val_cmpu_int (Mem.valid_pointer m)]
        exact hbranch
      simpa [choice, hc] using
        (EvalExpr.eval_Econdition le
          (.CEcond (.Ccomp .Ceq) (.Econs ahi (.Econs bhi .Enil)))
          (.Eop (.Ocmp (.Ccompu lowCmp)) (.Econs alo (.Econs blo .Enil)))
          (.Eop (.Ocmp (.Ccomp highCmp)) (.Econs ahi (.Econs bhi .Enil)))
          true _ hcond' hbranch')

omit [ExternalCalls] in
private theorem i32_eq_decide (x y : Int32) :
    I32.eq x y = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp [I32.eq]

omit [ExternalCalls] in
private theorem i64_eq_decide (x y : Int64) :
    I64.eq x y = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp [I64.eq]

omit [ExternalCalls] in
private def split_high_comparison : Comparison → Comparison
  | .Cle => .Clt
  | .Cge => .Cgt
  | c => c

omit [ExternalCalls] in
private theorem decompose_cmp (c : Comparison)
    (hi₁ lo₁ hi₂ lo₂ : Int32) :
    I64.cmp c (I64.ofwords hi₁ lo₁) (I64.ofwords hi₂ lo₂) =
      if I32.eq hi₁ hi₂ then I32.cmpu c lo₁ lo₂
      else I32.cmp (split_high_comparison c) hi₁ hi₂ := by
  cases c <;>
    simp only [I64.cmp, I32.cmpu, I32.cmp, i64_eq_decide,
      i32_eq_decide, I64.lt, I32.ltu, I32.lt,
      I64.ofwords_eq_append, split_high_comparison] <;>
    bv_decide

omit [ExternalCalls] in
/-- `SplitLongproof.decompose_cmpl_lt_zero`. -/
theorem decompose_cmpl_lt_zero (hi lo : Int32) :
    I64.lt (I64.ofwords hi lo) I64.zero = I32.lt hi I32.zero := by
  unfold I64.lt I32.lt
  rw [I64.zero_def, I32.zero_def, BitVec.slt_zero_eq_msb,
    BitVec.slt_zero_eq_msb, I64.ofwords_eq_append, BitVec.msb_append]
  rfl

omit [ExternalCalls] in
private theorem cmpl_some_inv (c : Comparison) (x y v : Val)
    (h : Val.cmpl c x y = some v) :
    ∃ p q, x = .Vlong p ∧ y = .Vlong q ∧
      v = Val.of_bool (I64.cmp c p q) := by
  cases x <;> cases y <;> simp [Val.cmpl, Val.cmpl_bool] at h
  case Vlong.Vlong p q =>
    exact ⟨p, q, rfl, rfl, h.symm⟩

omit [ExternalCalls] in
private theorem decompose_cmp_recompose (c : Comparison) (x y : Int64) :
    I64.cmp c x y =
      if I32.eq (I64.hiword x) (I64.hiword y) then
        I32.cmpu c (I64.loword x) (I64.loword y)
      else I32.cmp (split_high_comparison c)
        (I64.hiword x) (I64.hiword y) := by
  calc
    I64.cmp c x y =
        I64.cmp c
          (I64.ofwords (I64.hiword x) (I64.loword x))
          (I64.ofwords (I64.hiword y) (I64.loword y)) := by
      rw [I64.ofwords_recompose, I64.ofwords_recompose]
    _ = _ := decompose_cmp c _ _ _ _

/-- `SplitLongproof.eval_cmpl`. -/
theorem eval_cmpl (c : Comparison) (le : Letenv)
    (a : Expr) (x : Val) (b : Expr) (y v : Val)
    (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le b y)
    (hcmp : Val.cmpl c x y = some v) :
    EvalExpr ge sp e m le (cmpl c a b) v := by
  obtain ⟨p, q, hx, hy, hv⟩ := cmpl_some_inv c x y v hcmp
  subst x; subst y; subst v
  unfold cmpl
  cases c with
  | Ceq =>
      simp only [I64.cmp]
      obtain ⟨vx, hex, lex⟩ := eval_xorl prog sp e m le a (.Vlong p)
        b (.Vlong q) ha hb
      change Val.lessdef (.Vlong (I64.xor p q)) vx at lex
      cases lex with
      | lessdef_refl _ =>
          rw [int64_eq_xor]
          exact eval_cmpl_eq_zero prog sp e m le (xorl a b)
            (I64.xor p q) hex
  | Cne =>
      simp only [I64.cmp]
      obtain ⟨vx, hex, lex⟩ := eval_xorl prog sp e m le a (.Vlong p)
        b (.Vlong q) ha hb
      change Val.lessdef (.Vlong (I64.xor p q)) vx at lex
      cases lex with
      | lessdef_refl _ =>
          rw [int64_eq_xor]
          exact eval_cmpl_ne_zero prog sp e m le (xorl a b)
            (I64.xor p q) hex
  | Clt =>
      simp only [I64.cmp]
      by_cases hz : is_longconst_zero b = true
      · simp [hz]
        have hy0 := is_longconst_zero_sound prog sp e m le b (.Vlong q) hz hb
        have hq : q = I64.zero := by injection hy0
        subst q
        obtain ⟨vhi, ehi, lhi⟩ :=
          eval_highlong prog sp e m le a (.Vlong p) ha
        change Val.lessdef (.Vint (I64.hiword p)) vhi at lhi
        cases lhi with
        | lessdef_refl _ =>
            obtain ⟨vc, ec, lc⟩ :=
              SelectOpproof.eval_comp ge sp e m .Clt le (highlong a)
                (.Vint (I64.hiword p))
                (.Eop (.Ointconst I32.zero) .Enil) (.Vint I32.zero)
                ehi (eval_intconst prog sp e m le I32.zero)
            rw [val_cmp_int] at lc
            have hvc := lessdef_of_bool_eq _ _ lc
            subst vc
            have hrel : I64.lt p I64.zero =
                I32.lt (I64.hiword p) I32.zero := by
              calc
                I64.lt p I64.zero =
                    I64.lt (I64.ofwords (I64.hiword p) (I64.loword p))
                      I64.zero := by rw [I64.ofwords_recompose]
                _ = _ := decompose_cmpl_lt_zero _ _
            rw [hrel]
            simpa only [I32.cmp] using ec
      · have hz' : is_longconst_zero b = false := by
          cases h : is_longconst_zero b <;> simp_all
        simp only [hz', Bool.false_eq_true, if_false]
        have hev := eval_cmpl_gen prog sp e m .Clt .Clt a b le p q ha hb
        have hrel := decompose_cmp_recompose .Clt p q
        simp only [I64.cmp] at hrel
        rw [hrel]
        exact hev
  | Cle =>
      simp only [I64.cmp]
      have hev := eval_cmpl_gen prog sp e m .Clt .Cle a b le p q ha hb
      have hrel := decompose_cmp_recompose .Cle p q
      simp only [I64.cmp] at hrel
      rw [hrel]
      exact hev
  | Cgt =>
      simp only [I64.cmp]
      have hev := eval_cmpl_gen prog sp e m .Cgt .Cgt a b le p q ha hb
      have hrel := decompose_cmp_recompose .Cgt p q
      simp only [I64.cmp] at hrel
      rw [hrel]
      exact hev
  | Cge =>
      simp only [I64.cmp]
      by_cases hz : is_longconst_zero b = true
      · simp [hz]
        have hy0 := is_longconst_zero_sound prog sp e m le b (.Vlong q) hz hb
        have hq : q = I64.zero := by injection hy0
        subst q
        obtain ⟨vhi, ehi, lhi⟩ :=
          eval_highlong prog sp e m le a (.Vlong p) ha
        change Val.lessdef (.Vint (I64.hiword p)) vhi at lhi
        cases lhi with
        | lessdef_refl _ =>
            obtain ⟨vc, ec, lc⟩ :=
              SelectOpproof.eval_comp ge sp e m .Cge le (highlong a)
                (.Vint (I64.hiword p))
                (.Eop (.Ointconst I32.zero) .Enil) (.Vint I32.zero)
                ehi (eval_intconst prog sp e m le I32.zero)
            rw [val_cmp_int] at lc
            have hvc := lessdef_of_bool_eq _ _ lc
            subst vc
            have hrel : I64.lt p I64.zero =
                I32.lt (I64.hiword p) I32.zero := by
              calc
                I64.lt p I64.zero =
                    I64.lt (I64.ofwords (I64.hiword p) (I64.loword p))
                      I64.zero := by rw [I64.ofwords_recompose]
                _ = _ := decompose_cmpl_lt_zero _ _
            rw [hrel]
            simpa only [I32.cmp] using ec
      · have hz' : is_longconst_zero b = false := by
          cases h : is_longconst_zero b <;> simp_all
        simp only [hz', Bool.false_eq_true, if_false]
        have hev := eval_cmpl_gen prog sp e m .Cgt .Cge a b le p q ha hb
        have hrel := decompose_cmp_recompose .Cge p q
        simp only [I64.cmp] at hrel
        rw [hrel]
        exact hev

omit [ExternalCalls] in
/-- `SplitLongproof.select_int_supported`. -/
theorem select_int_supported : SelectOp.select_supported .Tint = true := rfl

omit [ExternalCalls] in
/-- `SplitLongproof.select_long_unsupported`. -/
theorem select_long_unsupported
    (h : SelectOp.select_supported .Tlong = false) :
    Archi.ptr64 = false := by
  exact h

/-- `SplitLongproof.eval_select_long`. -/
theorem eval_select_long (le : Letenv) (cond : Condition)
    (args : ExprList) (values : List Val)
    (ifso : Expr) (v₁ : Val) (ifnot : Expr) (v₂ : Val)
    (hargs : EvalExprList ge sp e m le args values)
    (hifso : EvalExpr ge sp e m le ifso v₁)
    (hifnot : EvalExpr ge sp e m le ifnot v₂) :
    ∃ v, EvalExpr ge sp e m le (select_long cond args ifso ifnot) v ∧
      Val.lessdef
        (Val.select (eval_condition cond values m) v₁ v₂ .Tlong) v := by
  have hsupported : SelectOp.select_supported .Tlong = true := by decide
  obtain ⟨v, hv, lv⟩ :=
    SelectOpproof.eval_select ge sp e m le .Tlong cond args values
      ifso v₁ ifnot v₂ hsupported hargs hifso hifnot
  refine ⟨v, ?_, lv⟩
  simpa [select_long, hsupported] using hv

end SmartConstructors

end SplitLongproof
end LCC
