/-
  LCC — Lean C Compiler
  Port of CompCert `x86/ConstpropOpproof.v`.
-/
import LCC.X86.ConstpropOp

namespace LCC

/-! These four floating-point algebra facts are source declarations from
`Floats.v` needed only by constant-propagation correctness.  They remain in
this consumer module until the shared Flocq layer exposes proofs with small
enough kernel terms for its own compilation boundary. -/

open Flocq BinaryFloat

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

private theorem shr_of_nonneg (mrs : ShrRecord) (e n : Int) (hn : 0 ≤ n) :
    shr mrs e n = (Nat.repeat shr_1 n.toNat mrs, e + n) := by
  unfold shr
  by_cases hp : 0 < n
  · rw [if_pos hp]
  · have hz : n = 0 := by omega
    subst n
    simp [Nat.repeat]

private theorem shr_fexp_shift {prec emax : Nat} (p : Pos) (e : Int)
    (k : Nat)
    (hn : 0 ≤ fexp prec emax ((p.digits2.toNat : Int) + e) - e) :
    shr_fexp prec emax (p.toNat : Int) e .loc_Exact =
      shr_fexp prec emax ((p.shiftl_nat k).toNat : Int)
        (e - (k : Int)) .loc_Exact := by
  unfold shr_fexp
  rw [zdigits_pos, zdigits_pos, pos_shift_digits]
  let n := fexp prec emax ((p.digits2.toNat : Int) + e) - e
  have harg :
      ((p.digits2.toNat + k : Nat) : Int) + (e - (k : Int)) =
        (p.digits2.toNat : Int) + e := by
    omega
  have hcount :
      fexp prec emax
          (((p.digits2.toNat + k : Nat) : Int) + (e - (k : Int))) -
          (e - (k : Int)) = n + (k : Int) := by
    rw [harg]
    dsimp only [n]
    omega
  rw [hcount, shr_of_nonneg _ _ _ hn,
    shr_of_nonneg _ _ _ (by omega : 0 ≤ n + (k : Int))]
  apply Prod.ext
  · have hnat : (n + (k : Int)).toNat = n.toNat + k := by omega
    rw [hnat, pos_shift_toNat]
    exact (repeat_shift_prefix p.toNat n.toNat k).symm
  · omega

private theorem binary_round_aux_shift {prec emax : Nat} (s : Bool)
    (p : Pos) (e : Int) (k : Nat)
    (hn : 0 ≤ fexp prec emax ((p.digits2.toNat : Int) + e) - e) :
    binary_round_aux prec emax .mode_NE s (p.toNat : Int) e .loc_Exact =
      binary_round_aux prec emax .mode_NE s
        ((p.shiftl_nat k).toNat : Int) (e - (k : Int)) .loc_Exact := by
  unfold binary_round_aux
  rw [shr_fexp_shift p e k hn]

private theorem double_fexp_nonneg {prec emax : Nat} (p : Pos) (e : Int)
    (hb : bounded prec emax p e = true) :
    0 ≤ fexp prec emax (((Pos.xO p).digits2.toNat : Int) + e) - e := by
  have hcan : fexp prec emax ((p.digits2.toNat : Int) + e) = e := by
    simpa only [bounded, Bool.and_eq_true, canonical_mantissa,
      decide_eq_true_eq] using (Bool.and_eq_true_iff.mp hb).1
  simp only [Pos.digits2, Pos.toNat_succ]
  unfold fexp at hcan ⊢
  rw [Int.max_def] at hcan ⊢
  split at hcan <;> split <;> omega

private theorem binary_normalize_double_core {prec emax : Nat} (s : Bool)
    (p : Pos) (e : Int) (hb : bounded prec emax p e = true) :
    Flocq.binary_normalize prec emax .mode_NE
        (cond_Zopp s (p.toNat : Int) + cond_Zopp s (p.toNat : Int)) e false =
      binary_round_aux prec emax .mode_NE s
        ((Pos.xO p).toNat : Int) e .loc_Exact := by
  have hpNat : 0 < p.toNat := Pos.toNat_pos p
  have hdoubleNat : 0 < (Pos.xO p).toNat := Pos.toNat_pos (.xO p)
  have hdouble : 0 < ((Pos.xO p).toNat : Int) := by omega
  have hfe : e ≤ fexp prec emax (((Pos.xO p).digits2.toNat : Int) + e) := by
    have := double_fexp_nonneg p e hb
    omega
  have hsum : (p.toNat : Int) + (p.toNat : Int) =
      ((Pos.xO p).toNat : Int) := by
    simp only [Pos.toNat]
    omega
  cases s with
  | false =>
      simp only [cond_Zopp, Bool.false_eq_true, if_false, hsum]
      unfold Flocq.binary_normalize
      rw [if_neg (by omega : ((Pos.xO p).toNat : Int) ≠ 0),
        if_pos hdouble, Int.toNat_natCast, Pos.ofNat2_toNat]
      unfold binary_round shl_align_fexp shl_align
      rw [if_neg (by omega)]
  | true =>
      simp only [cond_Zopp, if_true, ← Int.neg_add, hsum]
      unfold Flocq.binary_normalize
      rw [if_neg (by omega : -((Pos.xO p).toNat : Int) ≠ 0),
        if_neg (by omega : ¬ 0 < -((Pos.xO p).toNat : Int))]
      simp only [Int.neg_neg, Int.toNat_natCast, Pos.ofNat2_toNat]
      unfold binary_round shl_align_fexp shl_align
      rw [if_neg (by omega)]

namespace Float

private def two : Float :=
  .B754_finite false (Pos.ofNat2 (2 ^ 52)) (-51) (by native_decide)

private theorem of_int_two : of_int (I32.repr 2) = two := by
  native_decide

/-- Floats.v `Float.mul_commut`. -/
theorem mul_commut (x y : Float)
    (h : x.is_nan = false ∨ y.is_nan = false) :
    mul x y = mul y x := by
  cases x <;> cases y <;>
    simp_all [BinaryFloat.is_nan, mul, Bmult, B2SF, SFmul, SF2B, binop_nan, cons_pl,
      Bool.xor_comm, Int.mul_comm, Int.add_comm]

private theorem mul2_add_zero (s : Bool) :
    add (.B754_zero s) (.B754_zero s) =
      mul (.B754_zero s) (of_int (I32.repr 2)) := by
  rw [of_int_two]
  simp [add, mul, two, Bplus, Bmult, B2SF, SF2B, SFadd, SFmul]

private theorem mul2_add_infinity (s : Bool) :
    add (.B754_infinity s) (.B754_infinity s) =
      mul (.B754_infinity s) (of_int (I32.repr 2)) := by
  rw [of_int_two]
  simp [add, mul, two, Bplus, Bmult, B2SF, SF2B, SFadd, SFmul]

private theorem mul2_add_nan (s : Bool) (p : Pos)
    (hp : nan_pl 53 p = true) :
    add (.B754_nan s p hp) (.B754_nan s p hp) =
      mul (.B754_nan s p hp) (of_int (I32.repr 2)) := by
  rw [of_int_two]
  simp [add, mul, two, Bplus, Bmult, B2SF, SF2B, SFadd, SFmul,
    binop_nan, cons_pl, Archi.choose_nan_64]

private theorem mul2_add_finite (s : Bool) (mant : Pos) (exp : Int)
    (hb : bounded 53 1024 mant exp = true) :
    add (.B754_finite s mant exp hb) (.B754_finite s mant exp hb) =
      mul (.B754_finite s mant exp hb) (of_int (I32.repr 2)) := by
  rw [of_int_two]
  have hnan :
      binop_nan (.B754_finite s mant exp hb)
          (.B754_finite s mant exp hb) =
        binop_nan (.B754_finite s mant exp hb) two := by
    rfl
  simp only [add, mul, Bplus, Bmult, B2SF, SFadd, SFmul, Int.min_self,
    Fplus_naive, shl_align, Int.lt_irrefl, if_false, two, Bool.xor_false]
  rw [hnan]
  apply congrArg (SF2B (binop_nan (.B754_finite s mant exp hb) two))
  have hnorm :
      Flocq.binary_normalize 53 1024 .mode_NE
          ((if s = true then -(mant.toNat : Int) else mant.toNat) +
            if s = true then -(mant.toNat : Int) else mant.toNat)
          exp false =
        binary_round_aux 53 1024 .mode_NE s
          ((Pos.xO mant).toNat : Int) exp .loc_Exact := by
    simpa only [cond_Zopp] using binary_normalize_double_core s mant exp hb
  simp only [cond_Zopp,
    show (Mode.mode_NE == Mode.mode_DN) = false by rfl]
  rw [hnorm]
  rw [binary_round_aux_shift s (.xO mant) exp 51
    (double_fexp_nonneg mant exp hb)]
  have hmant : ((mant.xO.shiftl_nat 51).toNat : Int) =
      (mant.toNat : Int) * (Pos.ofNat2 4503599627370496).toNat := by
    rw [pos_shift_toNat]
    have hc : (Pos.ofNat2 4503599627370496).toNat =
        4503599627370496 := by native_decide
    rw [hc]
    simp only [Pos.toNat, Int.natCast_mul, Int.natCast_pow]
    change (2 : Int) * (mant.toNat : Int) * (2 : Int) ^ 51 =
      (mant.toNat : Int) * 4503599627370496
    rw [show (2 : Int) ^ 51 = 2251799813685248 by native_decide]
    omega
  have hexp : exp - ((51 : Nat) : Int) = exp + -51 := by omega
  rw [hmant, hexp]

/-- Floats.v `Float.mul2_add`. -/
theorem mul2_add (f : Float) :
    add f f = mul f (of_int (I32.repr 2)) := by
  cases f with
  | B754_zero s => exact mul2_add_zero s
  | B754_infinity s => exact mul2_add_infinity s
  | B754_nan s p hp => exact mul2_add_nan s p hp
  | B754_finite s mant exp hb => exact mul2_add_finite s mant exp hb

end Float

namespace Float32'

private def two : Float32' :=
  .B754_finite false (Pos.ofNat2 (2 ^ 23)) (-22) (by native_decide)

private theorem of_int_two : of_int (I32.repr 2) = two := by
  native_decide

/-- Floats.v `Float32.mul_commut`. -/
theorem mul_commut (x y : Float32')
    (h : x.is_nan = false ∨ y.is_nan = false) :
    mul x y = mul y x := by
  cases x <;> cases y <;>
    simp_all [BinaryFloat.is_nan, mul, Bmult, B2SF, SFmul, SF2B, binop_nan, cons_pl,
      Bool.xor_comm, Int.mul_comm, Int.add_comm]

private theorem mul2_add_zero (s : Bool) :
    add (.B754_zero s) (.B754_zero s) =
      mul (.B754_zero s) (of_int (I32.repr 2)) := by
  rw [of_int_two]
  simp [add, mul, two, Bplus, Bmult, B2SF, SF2B, SFadd, SFmul]

private theorem mul2_add_infinity (s : Bool) :
    add (.B754_infinity s) (.B754_infinity s) =
      mul (.B754_infinity s) (of_int (I32.repr 2)) := by
  rw [of_int_two]
  simp [add, mul, two, Bplus, Bmult, B2SF, SF2B, SFadd, SFmul]

private theorem mul2_add_nan (s : Bool) (p : Pos)
    (hp : nan_pl 24 p = true) :
    add (.B754_nan s p hp) (.B754_nan s p hp) =
      mul (.B754_nan s p hp) (of_int (I32.repr 2)) := by
  rw [of_int_two]
  simp [add, mul, two, Bplus, Bmult, B2SF, SF2B, SFadd, SFmul,
    binop_nan, cons_pl, Archi.choose_nan_32]

private theorem mul2_add_finite (s : Bool) (mant : Pos) (exp : Int)
    (hb : bounded 24 128 mant exp = true) :
    add (.B754_finite s mant exp hb) (.B754_finite s mant exp hb) =
      mul (.B754_finite s mant exp hb) (of_int (I32.repr 2)) := by
  rw [of_int_two]
  have hnan :
      binop_nan (.B754_finite s mant exp hb)
          (.B754_finite s mant exp hb) =
        binop_nan (.B754_finite s mant exp hb) two := by
    rfl
  simp only [add, mul, Bplus, Bmult, B2SF, SFadd, SFmul, Int.min_self,
    Fplus_naive, shl_align, Int.lt_irrefl, if_false, two, Bool.xor_false]
  rw [hnan]
  apply congrArg (SF2B (binop_nan (.B754_finite s mant exp hb) two))
  have hnorm :
      Flocq.binary_normalize 24 128 .mode_NE
          ((if s = true then -(mant.toNat : Int) else mant.toNat) +
            if s = true then -(mant.toNat : Int) else mant.toNat)
          exp false =
        binary_round_aux 24 128 .mode_NE s
          ((Pos.xO mant).toNat : Int) exp .loc_Exact := by
    simpa only [cond_Zopp] using binary_normalize_double_core s mant exp hb
  simp only [cond_Zopp,
    show (Mode.mode_NE == Mode.mode_DN) = false by rfl]
  rw [hnorm]
  rw [binary_round_aux_shift s (.xO mant) exp 22
    (double_fexp_nonneg mant exp hb)]
  have hmant : ((mant.xO.shiftl_nat 22).toNat : Int) =
      (mant.toNat : Int) * (Pos.ofNat2 8388608).toNat := by
    rw [pos_shift_toNat]
    have hc : (Pos.ofNat2 8388608).toNat = 8388608 := by native_decide
    rw [hc]
    simp only [Pos.toNat, Int.natCast_mul, Int.natCast_pow]
    change (2 : Int) * (mant.toNat : Int) * (2 : Int) ^ 22 =
      (mant.toNat : Int) * 8388608
    rw [show (2 : Int) ^ 22 = 4194304 by native_decide]
    omega
  have hexp : exp - ((22 : Nat) : Int) = exp + -22 := by omega
  rw [hmant, hexp]

/-- Floats.v `Float32.mul2_add`. -/
theorem mul2_add (f : Float32') :
    add f f = mul f (of_int (I32.repr 2)) := by
  cases f with
  | B754_zero s => exact mul2_add_zero s
  | B754_infinity s => exact mul2_add_infinity s
  | B754_nan s p hp => exact mul2_add_nan s p hp
  | B754_finite s mant exp hb => exact mul2_add_finite s mant exp hb

end Float32'

namespace ConstpropOpproof

open ValueDomain ValueAOp ConstpropOp

section Prefix


private theorem vmatch_I_iff {bc : block_classification} {v : Val} {n : Int32} :
    vmatch bc v (.I n) ↔ v = .Vint n := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .vmatch_i n

private theorem vmatch_L_iff {bc : block_classification} {v : Val} {n : Int64} :
    vmatch bc v (.L n) ↔ v = .Vlong n := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .vmatch_l n

private theorem repr_signed_add32 (x : Int32) (y : Int) :
    I32.repr (I32.signed x + y) = I32.add x (I32.repr y) := by
  change BitVec.ofInt 32 (x.toInt + y) = x + BitVec.ofInt 32 y
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt]

private theorem repr_signed_mul_add32 (x : Int32) (y z : Int) :
    I32.repr (I32.signed x * y + z) =
      I32.add (I32.mul x (I32.repr y)) (I32.repr z) := by
  change BitVec.ofInt 32 (x.toInt * y + z) =
    x * BitVec.ofInt 32 y + BitVec.ofInt 32 z
  rw [BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt]

private theorem combine_indexed32 (x : Val) (n : Int32) (ofs : Int) :
    Val.add x (.Vint (I32.repr (I32.signed n + ofs))) =
      Val.add (.Vint n) (Val.add x (.Vint (I32.repr ofs))) := by
  rw [repr_signed_add32]
  change Val.add x (Val.add (.Vint n) (.Vint (I32.repr ofs))) = _
  rw [Val.add_permut]

private theorem combine_scaled32 (x : Val) (n : Int32) (sc ofs : Int) :
    Val.add x (.Vint (I32.repr (I32.signed n * sc + ofs))) =
      Val.add x (Val.add (Val.mul (.Vint n) (.Vint (I32.repr sc)))
        (.Vint (I32.repr ofs))) := by
  rw [repr_signed_mul_add32]
  rfl

private theorem repr_signed_add64 (x : Int64) (y : Int) :
    I64.repr (I64.signed x + y) = I64.add x (I64.repr y) := by
  change BitVec.ofInt 64 (x.toInt + y) = x + BitVec.ofInt 64 y
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt]

private theorem repr_signed_mul_add64 (x : Int64) (y z : Int) :
    I64.repr (I64.signed x * y + z) =
      I64.add (I64.mul x (I64.repr y)) (I64.repr z) := by
  change BitVec.ofInt 64 (x.toInt * y + z) =
    x * BitVec.ofInt 64 y + BitVec.ofInt 64 z
  rw [BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt]

private theorem combine_indexed64 (x : Val) (n : Int64) (ofs : Int) :
    Val.addl x (.Vlong (I64.repr (I64.signed n + ofs))) =
      Val.addl (.Vlong n) (Val.addl x (.Vlong (I64.repr ofs))) := by
  rw [repr_signed_add64]
  change Val.addl x (Val.addl (.Vlong n) (.Vlong (I64.repr ofs))) = _
  rw [Val.addl_permut]

private theorem combine_scaled64 (x : Val) (n : Int64) (sc ofs : Int) :
    Val.addl x (.Vlong (I64.repr (I64.signed n * sc + ofs))) =
      Val.addl x (Val.addl (Val.mull (.Vlong n) (.Vlong (I64.repr sc)))
        (.Vlong (I64.repr ofs))) := by
  rw [repr_signed_mul_add64]
  rfl

private theorem regs_match [CompilerOptions] {bc : block_classification}
    {ae : AE.t} {e : RTL.regset} (args : List reg) (hmatch : ematch bc e ae) :
    ListForall2 (vmatch bc) (e ## args) (args.map (fun r => AE.get r ae)) := by
  induction args with
  | nil => exact .nil
  | cons r args ih => exact .cons (hmatch r) ih

private theorem signed_eq_one (x : Val) (m : Mem)
    (hx : x = .Vundef ∨ x = .Vint I32.zero ∨ x = .Vint I32.one) :
    Val.lessdef
      (Val.of_optbool (eval_condition (.Ccompimm .Ceq I32.one) [x] m)) x := by
  rcases hx with rfl | rfl | rfl <;>
    simp [eval_condition, Val.cmp_bool, Val.of_optbool, I32.cmp,
      I32.eq, I32.zero, I32.one] <;> constructor

private theorem signed_eq_zero (x : Val) (m : Mem)
    (hx : x = .Vundef ∨ x = .Vint I32.zero ∨ x = .Vint I32.one) :
    Val.lessdef
      (Val.of_optbool (eval_condition (.Ccompimm .Ceq I32.zero) [x] m))
      (Val.xor x (.Vint I32.one)) := by
  rcases hx with rfl | rfl | rfl <;>
    simp [eval_condition, Val.cmp_bool, Val.of_optbool, Val.xor,
      I32.cmp, I32.eq, I32.xor, I32.zero, I32.one] <;> constructor

private theorem signed_ne_zero (x : Val) (m : Mem)
    (hx : x = .Vundef ∨ x = .Vint I32.zero ∨ x = .Vint I32.one) :
    Val.lessdef
      (Val.of_optbool (eval_condition (.Ccompimm .Cne I32.zero) [x] m)) x := by
  rcases hx with rfl | rfl | rfl <;>
    simp [eval_condition, Val.cmp_bool, Val.of_optbool, I32.cmp,
      I32.eq, I32.zero, I32.one] <;> constructor

private theorem signed_ne_one (x : Val) (m : Mem)
    (hx : x = .Vundef ∨ x = .Vint I32.zero ∨ x = .Vint I32.one) :
    Val.lessdef
      (Val.of_optbool (eval_condition (.Ccompimm .Cne I32.one) [x] m))
      (Val.xor x (.Vint I32.one)) := by
  rcases hx with rfl | rfl | rfl <;>
    simp [eval_condition, Val.cmp_bool, Val.of_optbool, Val.xor,
      I32.cmp, I32.eq, I32.xor, I32.zero, I32.one] <;> constructor

private theorem unsigned_eq_one (x : Val) (m : Mem)
    (hx : x = .Vundef ∨ x = .Vint I32.zero ∨ x = .Vint I32.one) :
    Val.lessdef
      (Val.of_optbool (eval_condition (.Ccompuimm .Ceq I32.one) [x] m)) x := by
  rcases hx with rfl | rfl | rfl <;>
    simp [eval_condition, Val.cmpu_bool, Val.of_optbool, I32.cmpu,
      I32.eq, I32.zero, I32.one] <;> constructor

private theorem unsigned_eq_zero (x : Val) (m : Mem)
    (hx : x = .Vundef ∨ x = .Vint I32.zero ∨ x = .Vint I32.one) :
    Val.lessdef
      (Val.of_optbool (eval_condition (.Ccompuimm .Ceq I32.zero) [x] m))
      (Val.xor x (.Vint I32.one)) := by
  rcases hx with rfl | rfl | rfl <;>
    simp [eval_condition, Val.cmpu_bool, Val.of_optbool, Val.xor,
      I32.cmpu, I32.eq, I32.xor, I32.zero, I32.one] <;> constructor

private theorem unsigned_ne_zero (x : Val) (m : Mem)
    (hx : x = .Vundef ∨ x = .Vint I32.zero ∨ x = .Vint I32.one) :
    Val.lessdef
      (Val.of_optbool (eval_condition (.Ccompuimm .Cne I32.zero) [x] m)) x := by
  rcases hx with rfl | rfl | rfl <;>
    simp [eval_condition, Val.cmpu_bool, Val.of_optbool, I32.cmpu,
      I32.eq, I32.zero, I32.one] <;> constructor

private theorem unsigned_ne_one (x : Val) (m : Mem)
    (hx : x = .Vundef ∨ x = .Vint I32.zero ∨ x = .Vint I32.one) :
    Val.lessdef
      (Val.of_optbool (eval_condition (.Ccompuimm .Cne I32.one) [x] m))
      (Val.xor x (.Vint I32.one)) := by
  rcases hx with rfl | rfl | rfl <;>
    simp [eval_condition, Val.cmpu_bool, Val.of_optbool, Val.xor,
      I32.cmpu, I32.eq, I32.xor, I32.zero, I32.one] <;> constructor

private theorem one_bit_of_vincl {bc : block_classification} {v : Val}
    {x : aval} (hmatch : vmatch bc v x)
    (hincl : vincl x (.Uns .Ptop 1) = true) :
    v = .Vundef ∨ v = .Vint I32.zero ∨ v = .Vint I32.one :=
  vmatch_Uns_1 (vmatch_ge (vincl_ge hincl) hmatch)

variable [CompilerOptions]
variable (bc : block_classification) (ge : RTL.genv)
variable (GENV : genv_match bc ge)
variable (sp : Block) (STACK : bc sp = .BCstack)
variable (ae : AE.t) (e : RTL.regset) (m : Mem)
variable (MATCH : ematch bc e ae)

include GENV MATCH in
/-- `ConstpropOpproof.match_G`. -/
theorem match_G (r : reg) (id : Ident) (ofs : Ptrofs)
    (hget : AE.get r ae = .Ptr (.Gl id ofs)) :
    Val.lessdef (Regmap.get r e) (Genv.symbol_address ge id ofs) := by
  apply vmatch_ptr_gl GENV
  rw [← hget]
  exact MATCH r

include STACK MATCH in
/-- `ConstpropOpproof.match_S`. -/
theorem match_S (r : reg) (ofs : Ptrofs)
    (hget : AE.get r ae = .Ptr (.Stk ofs)) :
    Val.lessdef (Regmap.get r e) (.Vptr sp ofs) := by
  apply vmatch_ptr_stk (hsp := STACK)
  rw [← hget]
  exact MATCH r

omit [CompilerOptions] in
/-- `ConstpropOpproof.eval_Olea_ptr`. -/
theorem eval_Olea_ptr (a : Addressing) (el : List Val) :
    eval_operation ge (.Vptr sp POfs.zero) (Olea_ptr a) el m =
      eval_addressing ge (.Vptr sp POfs.zero) a el := by
  rfl

variable [SelectOp.SymbolRelocationOracle]

include GENV STACK in
/-- `ConstpropOpproof.const_for_result_correct`. -/
theorem const_for_result_correct (a : aval) (op : Operation) (v : Val)
    (hconst : const_for_result a = some op)
    (hmatch : vmatch bc v a) :
    ∃ v', eval_operation ge (.Vptr sp POfs.zero) op [] m = some v' ∧
      Val.lessdef v v' := by
  cases a with
  | Vbot | Uns | Sgn | Num | Ifptr =>
      simp [const_for_result] at hconst
  | I n =>
      simp [const_for_result] at hconst
      subst op
      cases hmatch
      exact ⟨.Vint n, rfl, .lessdef_refl _⟩
  | IU n =>
      simp [const_for_result] at hconst
      subst op
      cases hmatch with
      | vmatch_iu => exact ⟨.Vint n, rfl, .lessdef_refl _⟩
      | vmatch_iu_undef => exact ⟨.Vint n, rfl, .lessdef_undef _⟩
  | L n =>
      simp [const_for_result, Archi.ptr64] at hconst
      subst op
      cases hmatch
      exact ⟨.Vlong n, rfl, .lessdef_refl _⟩
  | F f =>
      cases hgen : generate_float_constants () <;>
        simp [const_for_result, hgen] at hconst
      subst op
      cases hmatch
      exact ⟨.Vfloat f, rfl, .lessdef_refl _⟩
  | FS f =>
      cases hgen : generate_float_constants () <;>
        simp [const_for_result, hgen] at hconst
      subst op
      cases hmatch
      exact ⟨.Vsingle f, rfl, .lessdef_refl _⟩
  | Ptr p =>
      cases p with
      | Gl id ofs =>
          cases hreloc : SelectOp.symbol_is_relocatable id with
          | false =>
              simp [const_for_result, hreloc] at hconst
              subst op
              refine ⟨Genv.symbol_address ge id ofs, ?_,
                vmatch_ptr_gl GENV hmatch⟩
              exact eval_addressing_Aglobal ge (.Vptr sp POfs.zero) id ofs
          | true =>
              cases heq : POfs.eq ofs POfs.zero with
              | false => simp [const_for_result, hreloc, heq] at hconst
              | true =>
                  simp [const_for_result, hreloc, heq] at hconst
                  subst op
                  have hof : ofs = POfs.zero := by
                    exact I64.same_if_eq ofs POfs.zero heq
                  subst ofs
                  exact ⟨Genv.symbol_address ge id POfs.zero, rfl,
                    vmatch_ptr_gl GENV hmatch⟩
      | Stk ofs =>
          simp [const_for_result] at hconst
          subst op
          refine ⟨.Vptr sp ofs, ?_, vmatch_ptr_stk hmatch STACK⟩
          simpa [eval_Olea_ptr, Val.offset_ptr, POfs.add_commut,
            POfs.add_zero] using
            (eval_addressing_Ainstack ge (.Vptr sp POfs.zero) ofs)
      | Pbot | Glo | Glob | Stack | Nonstack | Ptop =>
          simp [const_for_result] at hconst

omit [SelectOp.SymbolRelocationOracle] in
include MATCH in
/-- `ConstpropOpproof.cond_strength_reduction_correct`. -/
theorem cond_strength_reduction_correct
    (cond : Condition) (args : List reg) (vl : List aval)
    (hvl : vl = args.map (fun r => AE.get r ae)) :
    let (cond', args') := cond_strength_reduction cond args vl
    eval_condition cond' (e ## args') m = eval_condition cond (e ## args) m := by
  subst vl
  cases cond
  all_goals first
    | rfl
    | (rename_i c
       cases args with
       | nil => rfl
       | cons r₁ args =>
         cases args with
         | nil => rfl
         | cons r₂ args =>
           cases args with
           | cons r₃ args => rfl
           | nil =>
             have hm₁ := MATCH r₁
             have hm₂ := MATCH r₂
             cases h₁ : AE.get r₁ ae <;>
               cases h₂ : AE.get r₂ ae <;>
               simp_all only [vmatch_I_iff, vmatch_L_iff,
                 cond_strength_reduction, List.map, eval_condition,
                 Val.swap_cmp_bool, Val.swap_cmpu_bool,
                 Val.swap_cmpl_bool, Val.swap_cmplu_bool])

omit [SelectOp.SymbolRelocationOracle] in
include MATCH in
/-- `ConstpropOpproof.addr_strength_reduction_32_generic_correct`. -/
theorem addr_strength_reduction_32_generic_correct
    (addr : Addressing) (args : List reg) (vl : List aval) (res : Val)
    (hvl : vl = args.map (fun r => AE.get r ae))
    (heval : eval_addressing32 ge (.Vptr sp POfs.zero) addr (e ## args) =
      some res) :
    let (addr', args') := addr_strength_reduction_32_generic addr args vl
    ∃ res',
      eval_addressing32 ge (.Vptr sp POfs.zero) addr' (e ## args') = some res' ∧
      Val.lessdef res res' := by
  subst vl
  cases addr <;> first
    | exact ⟨res, heval, .lessdef_refl res⟩
    | (rename_i ofs
       cases args with
       | nil => exact ⟨res, heval, .lessdef_refl res⟩
       | cons r₁ args =>
         cases args with
         | nil => exact ⟨res, heval, .lessdef_refl res⟩
         | cons r₂ args =>
           cases args with
           | cons r₃ args => exact ⟨res, heval, .lessdef_refl res⟩
           | nil =>
             have hm₁ := MATCH r₁
             have hm₂ := MATCH r₂
             cases h₁ : AE.get r₁ ae <;>
               cases h₂ : AE.get r₂ ae <;>
               refine ⟨res, ?_, .lessdef_refl res⟩ <;>
               simp_all only [vmatch_I_iff, List.map,
                 eval_addressing32, combine_indexed32, combine_scaled32,
                 Val.add_assoc, Val.add_permut])

omit [SelectOp.SymbolRelocationOracle] in
include MATCH in
/-- `ConstpropOpproof.addr_strength_reduction_32_correct`. -/
theorem addr_strength_reduction_32_correct
    (addr : Addressing) (args : List reg) (vl : List aval) (res : Val)
    (hvl : vl = args.map (fun r => AE.get r ae))
    (heval : eval_addressing32 ge (.Vptr sp POfs.zero) addr (e ## args) =
      some res) :
    let (addr', args') := addr_strength_reduction_32 addr args vl
    ∃ res',
      eval_addressing32 ge (.Vptr sp POfs.zero) addr' (e ## args') = some res' ∧
      Val.lessdef res res' := by
  simpa [addr_strength_reduction_32, Archi.ptr64] using
    addr_strength_reduction_32_generic_correct bc ge sp ae e MATCH
      addr args vl res hvl heval

omit [SelectOp.SymbolRelocationOracle] in
include MATCH in
/-- `ConstpropOpproof.addr_strength_reduction_64_generic_correct`. -/
theorem addr_strength_reduction_64_generic_correct
    (addr : Addressing) (args : List reg) (vl : List aval) (res : Val)
    (hvl : vl = args.map (fun r => AE.get r ae))
    (heval : eval_addressing64 ge (.Vptr sp POfs.zero) addr (e ## args) =
      some res) :
    let (addr', args') := addr_strength_reduction_64_generic addr args vl
    ∃ res',
      eval_addressing64 ge (.Vptr sp POfs.zero) addr' (e ## args') = some res' ∧
      Val.lessdef res res' := by
  subst vl
  cases addr <;> first
    | exact ⟨res, heval, .lessdef_refl res⟩
    | (rename_i ofs
       cases args with
       | nil => exact ⟨res, heval, .lessdef_refl res⟩
       | cons r₁ args =>
         cases args with
         | nil => exact ⟨res, heval, .lessdef_refl res⟩
         | cons r₂ args =>
           cases args with
           | cons r₃ args => exact ⟨res, heval, .lessdef_refl res⟩
           | nil =>
             have hm₁ := MATCH r₁
             have hm₂ := MATCH r₂
             cases h₁ : AE.get r₁ ae <;>
               cases h₂ : AE.get r₂ ae <;>
               refine ⟨res, ?_, .lessdef_refl res⟩ <;>
               simp_all only [vmatch_L_iff, List.map,
                 eval_addressing64, combine_indexed64, combine_scaled64,
                 Val.addl_assoc, Val.addl_permut])

omit [SelectOp.SymbolRelocationOracle] in
include GENV STACK MATCH in
/-- `ConstpropOpproof.addr_strength_reduction_64_correct`. -/
theorem addr_strength_reduction_64_correct
    (addr : Addressing) (args : List reg) (vl : List aval) (res : Val)
    (hvl : vl = args.map (fun r => AE.get r ae))
    (heval : eval_addressing64 ge (.Vptr sp POfs.zero) addr (e ## args) =
      some res) :
    let (addr', args') := addr_strength_reduction_64 addr args vl
    ∃ res',
      eval_addressing64 ge (.Vptr sp POfs.zero) addr' (e ## args') = some res' ∧
      Val.lessdef res res' := by
  subst vl
  have hstatic := eval_static_addressing_64_sound bc ge GENV sp STACK addr
    (e ## args) res (args.map (fun r => AE.get r ae)) heval
    (regs_match args MATCH)
  simp only [addr_strength_reduction_64, Archi.ptr64, Bool.not_true,
    Bool.false_eq_true, if_false]
  cases addr with
  | Aindexed ofs =>
      cases args with
      | nil => exact ⟨res, heval, .lessdef_refl res⟩
      | cons r args =>
          cases args with
          | cons r₂ args => exact ⟨res, heval, .lessdef_refl res⟩
          | nil =>
              cases hget : AE.get r ae with
              | Ptr p =>
                  cases p with
                  | Gl id n =>
                      simp only [List.map, hget]
                      refine ⟨Genv.symbol_address ge id
                        (POfs.add n (POfs.repr ofs)), rfl,
                        vmatch_ptr_gl GENV ?_⟩
                      simpa [eval_static_addressing_64, ValueDomain.addl,
                        padd, Archi.ptr64, POfs.add, POfs.repr,
                        POfs.of_int64_eq, I64.add_assoc, I64.add_commut,
                        hget] using hstatic
                  | Stk n =>
                      simp only [List.map, hget]
                      refine ⟨.Vptr sp (POfs.add n (POfs.repr ofs)), ?_,
                        vmatch_ptr_stk ?_ STACK⟩
                      · simp [eval_addressing64, Archi.ptr64, Val.offset_ptr,
                          POfs.add, POfs.zero, I64.add_zero_l]
                      simpa [eval_static_addressing_64, ValueDomain.addl,
                        padd, Archi.ptr64, POfs.add, POfs.repr,
                        POfs.of_int64_eq, I64.add_assoc, I64.add_commut,
                        hget] using hstatic
                  | Pbot | Glo | Glob | Stack | Nonstack | Ptop =>
                      simp only [List.map, hget]
                      exact ⟨res, heval, .lessdef_refl res⟩
              | Vbot | I | IU | Uns | Sgn | L | F | FS | Num | Ifptr =>
                  simp only [List.map, hget]
                  exact ⟨res, heval, .lessdef_refl res⟩
  | Aindexed2 ofs =>
      cases args with
      | nil =>
          simpa using addr_strength_reduction_64_generic_correct
            bc ge sp ae e MATCH (.Aindexed2 ofs) [] [] res rfl heval
      | cons r₁ args =>
          cases args with
          | nil =>
              simpa using addr_strength_reduction_64_generic_correct
                bc ge sp ae e MATCH (.Aindexed2 ofs) [r₁]
                  [AE.get r₁ ae] res rfl heval
          | cons r₂ args =>
              cases args with
              | cons r₃ args =>
                  simpa using addr_strength_reduction_64_generic_correct
                    bc ge sp ae e MATCH (.Aindexed2 ofs) (r₁ :: r₂ :: r₃ :: args)
                      ((r₁ :: r₂ :: r₃ :: args).map (fun r => AE.get r ae))
                      res rfl heval
              | nil =>
                  cases h₁ : AE.get r₁ ae with
                  | Ptr p₁ =>
                      cases p₁ with
                      | Gl id n₁ =>
                          cases h₂ : AE.get r₂ ae with
                          | L n₂ =>
                              simp only [List.map, h₁, h₂]
                              refine ⟨Genv.symbol_address ge id
                                (POfs.add (POfs.add n₁ (POfs.of_int64 n₂))
                                  (POfs.repr ofs)), rfl, vmatch_ptr_gl GENV ?_⟩
                              simpa [eval_static_addressing_64, ValueDomain.addl,
                                padd, Archi.ptr64, POfs.add, POfs.repr,
                                POfs.of_int64_eq, I64.add_assoc, I64.add_commut,
                                h₁, h₂] using hstatic
                          | Vbot | I | IU | Uns | Sgn | F | FS | Num | Ptr | Ifptr =>
                              simpa [List.map, h₁, h₂] using
                                addr_strength_reduction_64_generic_correct
                                  bc ge sp ae e MATCH (.Aindexed2 ofs) [r₁, r₂]
                                    [AE.get r₁ ae, AE.get r₂ ae] res rfl heval
                      | Stk n₁ =>
                          cases h₂ : AE.get r₂ ae with
                          | L n₂ =>
                              simp only [List.map, h₁, h₂]
                              refine ⟨.Vptr sp
                                (POfs.add (POfs.add n₁ (POfs.of_int64 n₂))
                                  (POfs.repr ofs)), ?_, vmatch_ptr_stk ?_ STACK⟩
                              · simp [eval_addressing64, Archi.ptr64, Val.offset_ptr,
                                  POfs.add, POfs.zero, I64.add_zero_l]
                              simpa [eval_static_addressing_64, ValueDomain.addl,
                                padd, Archi.ptr64, POfs.add, POfs.repr,
                                POfs.of_int64_eq, I64.add_assoc, I64.add_commut,
                                h₁, h₂] using hstatic
                          | Vbot | I | IU | Uns | Sgn | F | FS | Num | Ptr | Ifptr =>
                              simpa [List.map, h₁, h₂] using
                                addr_strength_reduction_64_generic_correct
                                  bc ge sp ae e MATCH (.Aindexed2 ofs) [r₁, r₂]
                                    [AE.get r₁ ae, AE.get r₂ ae] res rfl heval
                      | Pbot | Glo | Glob | Stack | Nonstack | Ptop =>
                          simpa [List.map, h₁] using
                            addr_strength_reduction_64_generic_correct
                              bc ge sp ae e MATCH (.Aindexed2 ofs) [r₁, r₂]
                                [AE.get r₁ ae, AE.get r₂ ae] res rfl heval
                  | L n₁ =>
                      cases h₂ : AE.get r₂ ae with
                      | Ptr p₂ =>
                          cases p₂ with
                          | Gl id n₂ =>
                              simp only [List.map, h₁, h₂]
                              refine ⟨Genv.symbol_address ge id
                                (POfs.add (POfs.add n₂ (POfs.of_int64 n₁))
                                  (POfs.repr ofs)), rfl, vmatch_ptr_gl GENV ?_⟩
                              simpa [eval_static_addressing_64, ValueDomain.addl,
                                padd, Archi.ptr64, POfs.add, POfs.repr,
                                POfs.of_int64_eq, I64.add_assoc, I64.add_commut,
                                h₁, h₂] using hstatic
                          | Stk n₂ =>
                              simp only [List.map, h₁, h₂]
                              refine ⟨.Vptr sp
                                (POfs.add (POfs.add (POfs.of_int64 n₁) n₂)
                                  (POfs.repr ofs)), ?_, vmatch_ptr_stk ?_ STACK⟩
                              · simp [eval_addressing64, Archi.ptr64, Val.offset_ptr,
                                  POfs.add, POfs.zero, I64.add_zero_l]
                              simpa [eval_static_addressing_64, ValueDomain.addl,
                                padd, Archi.ptr64, POfs.add, POfs.repr,
                                POfs.of_int64_eq, I64.add_assoc, I64.add_commut,
                                h₁, h₂] using hstatic
                          | Pbot | Glo | Glob | Stack | Nonstack | Ptop =>
                              simpa [List.map, h₁, h₂] using
                                addr_strength_reduction_64_generic_correct
                                  bc ge sp ae e MATCH (.Aindexed2 ofs) [r₁, r₂]
                                    [AE.get r₁ ae, AE.get r₂ ae] res rfl heval
                      | Vbot | I | IU | Uns | Sgn | L | F | FS | Num | Ifptr =>
                          simpa [List.map, h₁, h₂] using
                            addr_strength_reduction_64_generic_correct
                              bc ge sp ae e MATCH (.Aindexed2 ofs) [r₁, r₂]
                                [AE.get r₁ ae, AE.get r₂ ae] res rfl heval
                  | Vbot | I | IU | Uns | Sgn | F | FS | Num | Ifptr =>
                      simpa [List.map, h₁] using
                        addr_strength_reduction_64_generic_correct
                          bc ge sp ae e MATCH (.Aindexed2 ofs) [r₁, r₂]
                            [AE.get r₁ ae, AE.get r₂ ae] res rfl heval
  | Aindexed2scaled sc ofs =>
      cases args with
      | nil =>
          simpa using addr_strength_reduction_64_generic_correct
            bc ge sp ae e MATCH (.Aindexed2scaled sc ofs) [] [] res rfl heval
      | cons r₁ args =>
          cases args with
          | nil =>
              simpa using addr_strength_reduction_64_generic_correct
                bc ge sp ae e MATCH (.Aindexed2scaled sc ofs) [r₁]
                  [AE.get r₁ ae] res rfl heval
          | cons r₂ args =>
              cases args with
              | cons r₃ args =>
                  simpa using addr_strength_reduction_64_generic_correct
                    bc ge sp ae e MATCH (.Aindexed2scaled sc ofs)
                      (r₁ :: r₂ :: r₃ :: args)
                      ((r₁ :: r₂ :: r₃ :: args).map (fun r => AE.get r ae))
                      res rfl heval
              | nil =>
                  cases h₁ : AE.get r₁ ae with
                  | Ptr p₁ =>
                      cases p₁ with
                      | Gl id n₁ =>
                          cases h₂ : AE.get r₂ ae with
                          | L n₂ =>
                              simp only [List.map, h₁, h₂]
                              refine ⟨Genv.symbol_address ge id
                                (POfs.add
                                  (POfs.add n₁
                                    (POfs.of_int64 (I64.mul n₂ (I64.repr sc))))
                                  (POfs.repr ofs)), rfl, vmatch_ptr_gl GENV ?_⟩
                              simpa [eval_static_addressing_64, ValueDomain.addl,
                                ValueDomain.mull, binop_long, padd, Archi.ptr64,
                                POfs.add, POfs.repr, POfs.of_int64_eq,
                                I64.add_assoc, I64.add_commut, h₁, h₂] using hstatic
                          | Vbot | I | IU | Uns | Sgn | F | FS | Num | Ptr | Ifptr =>
                              simpa [List.map, h₁, h₂] using
                                addr_strength_reduction_64_generic_correct
                                  bc ge sp ae e MATCH (.Aindexed2scaled sc ofs)
                                    [r₁, r₂] [AE.get r₁ ae, AE.get r₂ ae]
                                    res rfl heval
                      | Pbot | Glo | Glob | Stk | Stack | Nonstack | Ptop =>
                          simpa [List.map, h₁] using
                            addr_strength_reduction_64_generic_correct
                              bc ge sp ae e MATCH (.Aindexed2scaled sc ofs)
                                [r₁, r₂] [AE.get r₁ ae, AE.get r₂ ae]
                                res rfl heval
                  | Vbot | I | IU | Uns | Sgn | L | F | FS | Num | Ifptr =>
                      simpa [List.map, h₁] using
                        addr_strength_reduction_64_generic_correct
                          bc ge sp ae e MATCH (.Aindexed2scaled sc ofs)
                            [r₁, r₂] [AE.get r₁ ae, AE.get r₂ ae]
                            res rfl heval
  | Ascaled | Aglobal | Abased | Abasedscaled | Ainstack =>
      exact ⟨res, heval, .lessdef_refl res⟩

omit [SelectOp.SymbolRelocationOracle] in
include GENV STACK MATCH in
/-- `ConstpropOpproof.addr_strength_reduction_correct`. -/
theorem addr_strength_reduction_correct
    (addr : Addressing) (args : List reg) (vl : List aval) (res : Val)
    (hvl : vl = args.map (fun r => AE.get r ae))
    (heval : eval_addressing ge (.Vptr sp POfs.zero) addr (e ## args) =
      some res) :
    let (addr', args') := addr_strength_reduction addr args vl
    ∃ res',
      eval_addressing ge (.Vptr sp POfs.zero) addr' (e ## args') = some res' ∧
      Val.lessdef res res' := by
  unfold addr_strength_reduction
  simp only [Archi.ptr64, if_true]
  cases hvalid : addressing_valid (addr_strength_reduction_64 addr args vl).1 with
  | false =>
      simp only [Bool.false_eq_true, if_false]
      exact ⟨res, heval, .lessdef_refl res⟩
  | true =>
      simp only [if_true]
      simpa [eval_addressing, Archi.ptr64] using
        addr_strength_reduction_64_correct bc ge GENV sp STACK ae e MATCH
          addr args vl res hvl
            (by simpa [eval_addressing, Archi.ptr64] using heval)

omit [SelectOp.SymbolRelocationOracle] in
include MATCH in
/-- `ConstpropOpproof.make_cmp_base_correct`. -/
theorem make_cmp_base_correct (c : Condition) (args : List reg)
    (vl : List aval) (hvl : vl = args.map (fun r => AE.get r ae)) :
    let (op', args') := make_cmp_base c args vl
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op' (e ## args') m = some v ∧
      Val.lessdef (Val.of_optbool (eval_condition c (e ## args) m)) v := by
  unfold make_cmp_base
  cases hred : cond_strength_reduction c args vl with
  | mk c' args' =>
      refine ⟨Val.of_optbool (eval_condition c' (e ## args') m), rfl, ?_⟩
      have hc := cond_strength_reduction_correct bc ae e m MATCH c args vl hvl
      rw [hred] at hc
      rw [hc]
      exact .lessdef_refl _

omit [SelectOp.SymbolRelocationOracle] in
include MATCH in
/-- `ConstpropOpproof.make_cmp_correct`. -/
theorem make_cmp_correct (c : Condition) (args : List reg) (vl : List aval)
    (hvl : vl = args.map (fun r => AE.get r ae)) :
    let (op', args') := make_cmp c args vl
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op' (e ## args') m = some v ∧
      Val.lessdef (Val.of_optbool (eval_condition c (e ## args) m)) v := by
  subst vl
  cases c with
  | Ccompimm cmp n =>
      cases args with
      | nil =>
          simpa [make_cmp] using
            make_cmp_base_correct bc ge sp ae e m MATCH
              (.Ccompimm cmp n) [] [] rfl
      | cons r args =>
          cases args with
          | cons r₂ args =>
              simpa [make_cmp] using
                make_cmp_base_correct bc ge sp ae e m MATCH
                  (.Ccompimm cmp n) (r :: r₂ :: args)
                    ((r :: r₂ :: args).map (fun r => AE.get r ae)) rfl
          | nil =>
              cases cmp with
              | Ceq =>
                  simp only [List.map, make_cmp, make_cmp_imm_eq]
                  cases hone : I32.eq n I32.one &&
                    vincl (AE.get r ae) (.Uns .Ptop 1) with
                  | true =>
                      simp only [if_true]
                      rcases Bool.and_eq_true_iff.mp hone with ⟨hn, hincl⟩
                      have hne : n = I32.one := I32.same_if_eq n I32.one hn
                      subst n
                      exact ⟨e # r, rfl,
                        signed_eq_one (e # r) m
                          (one_bit_of_vincl (MATCH r) hincl)⟩
                  | false =>
                      simp only [Bool.false_eq_true, if_false]
                      cases hzero : I32.eq n I32.zero &&
                        vincl (AE.get r ae) (.Uns .Ptop 1) with
                      | true =>
                          simp only [if_true]
                          rcases Bool.and_eq_true_iff.mp hzero with ⟨hn, hincl⟩
                          have hne : n = I32.zero := I32.same_if_eq n I32.zero hn
                          subst n
                          exact ⟨Val.xor (e # r) (.Vint I32.one), rfl,
                            signed_eq_zero (e # r) m
                              (one_bit_of_vincl (MATCH r) hincl)⟩
                      | false =>
                          simp only [Bool.false_eq_true, if_false]
                          exact make_cmp_base_correct bc ge sp ae e m MATCH
                            (.Ccompimm .Ceq n) [r] [AE.get r ae] rfl
              | Cne =>
                  simp only [List.map, make_cmp, make_cmp_imm_ne]
                  cases hzero : I32.eq n I32.zero &&
                    vincl (AE.get r ae) (.Uns .Ptop 1) with
                  | true =>
                      simp only [if_true]
                      rcases Bool.and_eq_true_iff.mp hzero with ⟨hn, hincl⟩
                      have hne : n = I32.zero := I32.same_if_eq n I32.zero hn
                      subst n
                      exact ⟨e # r, rfl,
                        signed_ne_zero (e # r) m
                          (one_bit_of_vincl (MATCH r) hincl)⟩
                  | false =>
                      simp only [Bool.false_eq_true, if_false]
                      cases hone : I32.eq n I32.one &&
                        vincl (AE.get r ae) (.Uns .Ptop 1) with
                      | true =>
                          simp only [if_true]
                          rcases Bool.and_eq_true_iff.mp hone with ⟨hn, hincl⟩
                          have hne : n = I32.one := I32.same_if_eq n I32.one hn
                          subst n
                          exact ⟨Val.xor (e # r) (.Vint I32.one), rfl,
                            signed_ne_one (e # r) m
                              (one_bit_of_vincl (MATCH r) hincl)⟩
                      | false =>
                          simp only [Bool.false_eq_true, if_false]
                          exact make_cmp_base_correct bc ge sp ae e m MATCH
                            (.Ccompimm .Cne n) [r] [AE.get r ae] rfl
              | Clt | Cle | Cgt | Cge =>
                  simpa [make_cmp] using
                    make_cmp_base_correct bc ge sp ae e m MATCH
                      (.Ccompimm _ n) [r] [AE.get r ae] rfl
  | Ccompuimm cmp n =>
      cases args with
      | nil =>
          simpa [make_cmp] using
            make_cmp_base_correct bc ge sp ae e m MATCH
              (.Ccompuimm cmp n) [] [] rfl
      | cons r args =>
          cases args with
          | cons r₂ args =>
              simpa [make_cmp] using
                make_cmp_base_correct bc ge sp ae e m MATCH
                  (.Ccompuimm cmp n) (r :: r₂ :: args)
                    ((r :: r₂ :: args).map (fun r => AE.get r ae)) rfl
          | nil =>
              cases cmp with
              | Ceq =>
                  simp only [List.map, make_cmp, make_cmp_imm_eq]
                  cases hone : I32.eq n I32.one &&
                    vincl (AE.get r ae) (.Uns .Ptop 1) with
                  | true =>
                      simp only [if_true]
                      rcases Bool.and_eq_true_iff.mp hone with ⟨hn, hincl⟩
                      have hne : n = I32.one := I32.same_if_eq n I32.one hn
                      subst n
                      exact ⟨e # r, rfl,
                        unsigned_eq_one (e # r) m
                          (one_bit_of_vincl (MATCH r) hincl)⟩
                  | false =>
                      simp only [Bool.false_eq_true, if_false]
                      cases hzero : I32.eq n I32.zero &&
                        vincl (AE.get r ae) (.Uns .Ptop 1) with
                      | true =>
                          simp only [if_true]
                          rcases Bool.and_eq_true_iff.mp hzero with ⟨hn, hincl⟩
                          have hne : n = I32.zero := I32.same_if_eq n I32.zero hn
                          subst n
                          exact ⟨Val.xor (e # r) (.Vint I32.one), rfl,
                            unsigned_eq_zero (e # r) m
                              (one_bit_of_vincl (MATCH r) hincl)⟩
                      | false =>
                          simp only [Bool.false_eq_true, if_false]
                          exact make_cmp_base_correct bc ge sp ae e m MATCH
                            (.Ccompuimm .Ceq n) [r] [AE.get r ae] rfl
              | Cne =>
                  simp only [List.map, make_cmp, make_cmp_imm_ne]
                  cases hzero : I32.eq n I32.zero &&
                    vincl (AE.get r ae) (.Uns .Ptop 1) with
                  | true =>
                      simp only [if_true]
                      rcases Bool.and_eq_true_iff.mp hzero with ⟨hn, hincl⟩
                      have hne : n = I32.zero := I32.same_if_eq n I32.zero hn
                      subst n
                      exact ⟨e # r, rfl,
                        unsigned_ne_zero (e # r) m
                          (one_bit_of_vincl (MATCH r) hincl)⟩
                  | false =>
                      simp only [Bool.false_eq_true, if_false]
                      cases hone : I32.eq n I32.one &&
                        vincl (AE.get r ae) (.Uns .Ptop 1) with
                      | true =>
                          simp only [if_true]
                          rcases Bool.and_eq_true_iff.mp hone with ⟨hn, hincl⟩
                          have hne : n = I32.one := I32.same_if_eq n I32.one hn
                          subst n
                          exact ⟨Val.xor (e # r) (.Vint I32.one), rfl,
                            unsigned_ne_one (e # r) m
                              (one_bit_of_vincl (MATCH r) hincl)⟩
                      | false =>
                          simp only [Bool.false_eq_true, if_false]
                          exact make_cmp_base_correct bc ge sp ae e m MATCH
                            (.Ccompuimm .Cne n) [r] [AE.get r ae] rfl
              | Clt | Cle | Cgt | Cge =>
                  simpa [make_cmp] using
                    make_cmp_base_correct bc ge sp ae e m MATCH
                      (.Ccompuimm _ n) [r] [AE.get r ae] rfl
  | Ccomp _ | Ccompu _ | Ccompl _ | Ccomplu _ | Ccomplimm _ _
  | Ccompluimm _ _ | Ccompf _ | Cnotcompf _ | Ccompfs _ | Cnotcompfs _
  | Cmaskzero _ | Cmasknotzero _ =>
      simpa [make_cmp] using
        make_cmp_base_correct bc ge sp ae e m MATCH _ args
          (args.map (fun r => AE.get r ae)) rfl

omit [SelectOp.SymbolRelocationOracle] in
include MATCH in
/-- `ConstpropOpproof.make_select_correct`. -/
theorem make_select_correct (c : Condition) (ty : Typ) (r₁ r₂ : reg)
    (args : List reg) (vl : List aval)
    (hvl : vl = args.map (fun r => AE.get r ae)) :
    let (op', args') := make_select c ty r₁ r₂ args vl
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op' (e ## args') m = some v ∧
      Val.lessdef
        (Val.select (eval_condition c (e ## args) m) (e # r₁) (e # r₂) ty) v := by
  unfold make_select
  cases hresolve : resolve_branch (eval_static_condition c vl) with
  | some b =>
      refine ⟨if b then e # r₁ else e # r₂, ?_, ?_⟩
      · cases b <;> rfl
      · cases heval : eval_condition c (e ## args) m with
        | none =>
            simp only [Val.select]
            exact .lessdef_undef _
        | some b' =>
            have hstatic : cmatch (some b') (eval_static_condition c vl) := by
              rw [← heval]
              apply eval_static_condition_sound bc c (e ## args) m vl
              simpa only [hvl] using regs_match args MATCH
            have hb : b = b' := resolve_branch_sound hstatic hresolve
            subst b'
            simpa only [Val.select, heval] using
              Val.lessdef_normalize (if b then e # r₁ else e # r₂) ty
  | none =>
      cases hred : cond_strength_reduction c args vl with
      | mk c' args' =>
          refine ⟨Val.select (eval_condition c' (e ## args') m)
            (e # r₁) (e # r₂) ty, rfl, ?_⟩
          have hc := cond_strength_reduction_correct bc ae e m MATCH c args vl hvl
          rw [hred] at hc
          rw [hc]
          exact .lessdef_refl _

end Prefix

section StrengthReduction

variable (ge : RTL.genv) (sp : Block) (e : RTL.regset) (m : Mem)

private theorem eval_Olea_indexed (ofs : Int) (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) (.Olea (.Aindexed ofs)) [x] m =
      some (Val.add x (.Vint (I32.repr ofs))) := rfl

private theorem eval_shl (x y : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Oshl [x, y] m =
      some (Val.shl x y) := rfl

private theorem eval_shlimm (n : Int32) (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) (.Oshlimm n) [x] m =
      some (Val.shl x (.Vint n)) := rfl

private theorem eval_shr (x y : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Oshr [x, y] m =
      some (Val.shr x y) := rfl

private theorem eval_shrimm (n : Int32) (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) (.Oshrimm n) [x] m =
      some (Val.shr x (.Vint n)) := rfl

private theorem eval_shru (x y : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Oshru [x, y] m =
      some (Val.shru x y) := rfl

private theorem eval_shruimm (n : Int32) (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) (.Oshruimm n) [x] m =
      some (Val.shru x (.Vint n)) := rfl

private theorem eval_intconst (n : Int32) :
    eval_operation ge (.Vptr sp POfs.zero) (.Ointconst n) [] m =
      some (.Vint n) := rfl

private theorem eval_move (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Omove [x] m = some x := rfl

private theorem eval_mulimm (n : Int32) (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) (.Omulimm n) [x] m =
      some (Val.mul x (.Vint n)) := rfl

private theorem eval_orimm (n : Int32) (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) (.Oorimm n) [x] m =
      some (Val.or x (.Vint n)) := rfl

private theorem eval_xorimm (n : Int32) (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) (.Oxorimm n) [x] m =
      some (Val.xor x (.Vint n)) := rfl

private theorem eval_not (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Onot [x] m =
      some (Val.notint x) := rfl

private theorem eval_Oleal_indexed (ofs : Int) (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) (.Oleal (.Aindexed ofs)) [x] m =
      some (Val.addl x (.Vlong (I64.repr ofs))) := rfl

private theorem eval_shll (x y : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Oshll [x, y] m =
      some (Val.shll x y) := rfl

private theorem eval_shllimm (n : Int32) (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) (.Oshllimm n) [x] m =
      some (Val.shll x (.Vint n)) := rfl

private theorem eval_shrl (x y : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Oshrl [x, y] m =
      some (Val.shrl x y) := rfl

private theorem eval_shrlimm (n : Int32) (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) (.Oshrlimm n) [x] m =
      some (Val.shrl x (.Vint n)) := rfl

private theorem eval_shrlu (x y : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Oshrlu [x, y] m =
      some (Val.shrlu x y) := rfl

private theorem eval_shrluimm (n : Int32) (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) (.Oshrluimm n) [x] m =
      some (Val.shrlu x (.Vint n)) := rfl

private theorem eval_longconst (n : Int64) :
    eval_operation ge (.Vptr sp POfs.zero) (.Olongconst n) [] m =
      some (.Vlong n) := rfl

private theorem eval_mullimm (n : Int64) (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) (.Omullimm n) [x] m =
      some (Val.mull x (.Vlong n)) := rfl

private theorem eval_andlimm (n : Int64) (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) (.Oandlimm n) [x] m =
      some (Val.andl x (.Vlong n)) := rfl

private theorem eval_orlimm (n : Int64) (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) (.Oorlimm n) [x] m =
      some (Val.orl x (.Vlong n)) := rfl

private theorem eval_xorlimm (n : Int64) (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) (.Oxorlimm n) [x] m =
      some (Val.xorl x (.Vlong n)) := rfl

private theorem eval_notl (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Onotl [x] m =
      some (Val.notl x) := rfl

private theorem eval_div (x y : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Odiv [x, y] m =
      Val.divs x y := rfl

private theorem eval_divu (x y : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Odivu [x, y] m =
      Val.divu x y := rfl

private theorem eval_modu (x y : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Omodu [x, y] m =
      Val.modu x y := rfl

private theorem eval_shrximm (n : Int32) (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) (.Oshrximm n) [x] m =
      Val.shrx x (.Vint n) := rfl

private theorem eval_andimm (n : Int32) (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) (.Oandimm n) [x] m =
      some (Val.and x (.Vint n)) := rfl

private theorem eval_divl (x y : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Odivl [x, y] m =
      Val.divls x y := rfl

private theorem eval_divlu (x y : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Odivlu [x, y] m =
      Val.divlu x y := rfl

private theorem eval_modlu (x y : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Omodlu [x, y] m =
      Val.modlu x y := rfl

private theorem eval_shrxlimm (n : Int32) (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) (.Oshrxlimm n) [x] m =
      Val.shrxl x (.Vint n) := rfl

private theorem eval_cast8signed (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Ocast8signed [x] m =
      some (Val.sign_ext 8 x) := rfl

private theorem eval_cast8unsigned (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Ocast8unsigned [x] m =
      some (Val.zero_ext 8 x) := rfl

private theorem eval_cast16signed (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Ocast16signed [x] m =
      some (Val.sign_ext 16 x) := rfl

private theorem eval_cast16unsigned (x : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Ocast16unsigned [x] m =
      some (Val.zero_ext 16 x) := rfl

private theorem and_eq_left_of_is_uns_zero_ext_not {i n : Int32} {width : Nat}
    (hi : is_uns width i)
    (hmask : I32.zero_ext width (I32.not n) = I32.zero) :
    I32.and i n = i := by
  apply I32.same_bits_eq
  intro bit hbit
  rw [I32.bits_and]
  by_cases hlow : bit < width
  · have hb := congrArg (fun x => I32.testbit x bit) hmask
    rw [I32.bits_zero_ext, if_pos hlow, I32.bits_not _ _ hbit,
      I32.bits_zero] at hb
    cases hn : I32.testbit n bit <;> simp [hn] at hb ⊢
  · rw [hi bit hbit (Nat.le_of_not_gt hlow)]
    rfl

theorem make_addimm_correct (n : Int32) (r : reg) :
    let (op, args) := make_addimm n r
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.add (Regmap.get r e) (.Vint n)) v := by
  by_cases hz : n = I32.zero
  · subst n
    simp only [make_addimm, I32.eq_true, if_true]
    refine ⟨Regmap.get r e, rfl, ?_⟩
    cases Regmap.get r e <;>
      simp [Val.add, I32.add_zero] <;> constructor
  · simp only [make_addimm, I32.eq_false _ _ hz, Bool.false_eq_true,
      if_false]
    refine ⟨Val.add (Regmap.get r e) (.Vint n), ?_, .lessdef_refl _⟩
    simpa only [List.map, I32.repr_signed] using
      eval_Olea_indexed ge sp m (I32.signed n) (Regmap.get r e)

theorem make_shlimm_correct (n : Int32) (r₁ r₂ : reg)
    (hreg : Regmap.get r₂ e = .Vint n) :
    let (op, args) := make_shlimm n r₁ r₂
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.shl (Regmap.get r₁ e) (.Vint n)) v := by
  by_cases hz : n = I32.zero
  · subst n
    simp only [make_shlimm, I32.eq_true, if_true]
    refine ⟨Regmap.get r₁ e, rfl, ?_⟩
    cases Regmap.get r₁ e <;>
      simp [Val.shl, I32.shl_zero, show I32.ltu I32.zero I32.iwordsize = true by decide] <;>
      constructor
  · simp only [make_shlimm, I32.eq_false _ _ hz, Bool.false_eq_true,
      if_false]
    cases hlt : I32.ltu n I32.iwordsize
    · simp only [Bool.false_eq_true, if_false, List.map]
      refine ⟨Val.shl (Regmap.get r₁ e) (.Vint n), ?_, .lessdef_refl _⟩
      simpa only [hreg] using eval_shl ge sp m (Regmap.get r₁ e) (Regmap.get r₂ e)
    · simp only [if_true, List.map]
      refine ⟨Val.shl (Regmap.get r₁ e) (.Vint n), ?_, .lessdef_refl _⟩
      exact eval_shlimm ge sp m n (Regmap.get r₁ e)

theorem make_shrimm_correct (n : Int32) (r₁ r₂ : reg)
    (hreg : Regmap.get r₂ e = .Vint n) :
    let (op, args) := make_shrimm n r₁ r₂
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.shr (Regmap.get r₁ e) (.Vint n)) v := by
  by_cases hz : n = I32.zero
  · subst n
    simp only [make_shrimm, I32.eq_true, if_true]
    refine ⟨Regmap.get r₁ e, rfl, ?_⟩
    cases Regmap.get r₁ e <;>
      simp [Val.shr, I32.shr_zero, show I32.ltu I32.zero I32.iwordsize = true by decide] <;>
      constructor
  · simp only [make_shrimm, I32.eq_false _ _ hz, Bool.false_eq_true,
      if_false]
    cases hlt : I32.ltu n I32.iwordsize
    · simp only [Bool.false_eq_true, if_false, List.map]
      refine ⟨Val.shr (Regmap.get r₁ e) (.Vint n), ?_, .lessdef_refl _⟩
      simpa only [hreg] using eval_shr ge sp m (Regmap.get r₁ e) (Regmap.get r₂ e)
    · simp only [if_true, List.map]
      refine ⟨Val.shr (Regmap.get r₁ e) (.Vint n), ?_, .lessdef_refl _⟩
      exact eval_shrimm ge sp m n (Regmap.get r₁ e)

theorem make_shruimm_correct (n : Int32) (r₁ r₂ : reg)
    (hreg : Regmap.get r₂ e = .Vint n) :
    let (op, args) := make_shruimm n r₁ r₂
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.shru (Regmap.get r₁ e) (.Vint n)) v := by
  by_cases hz : n = I32.zero
  · subst n
    simp only [make_shruimm, I32.eq_true, if_true]
    refine ⟨Regmap.get r₁ e, rfl, ?_⟩
    cases Regmap.get r₁ e <;>
      simp [Val.shru, I32.shru_zero, show I32.ltu I32.zero I32.iwordsize = true by decide] <;>
      constructor
  · simp only [make_shruimm, I32.eq_false _ _ hz, Bool.false_eq_true,
      if_false]
    cases hlt : I32.ltu n I32.iwordsize
    · simp only [Bool.false_eq_true, if_false, List.map]
      refine ⟨Val.shru (Regmap.get r₁ e) (.Vint n), ?_, .lessdef_refl _⟩
      simpa only [hreg] using eval_shru ge sp m (Regmap.get r₁ e) (Regmap.get r₂ e)
    · simp only [if_true, List.map]
      refine ⟨Val.shru (Regmap.get r₁ e) (.Vint n), ?_, .lessdef_refl _⟩
      exact eval_shruimm ge sp m n (Regmap.get r₁ e)

theorem make_mulimm_correct (n : Int32) (r : reg) :
    let (op, args) := make_mulimm n r
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.mul (Regmap.get r e) (.Vint n)) v := by
  by_cases hz : n = I32.zero
  · subst n
    simp only [make_mulimm, I32.eq_true, if_true, List.map]
    refine ⟨.Vint I32.zero, eval_intconst ge sp m I32.zero, ?_⟩
    cases Regmap.get r e <;> simp [Val.mul, I32.mul_zero] <;> constructor
  · simp only [make_mulimm, I32.eq_false _ _ hz, Bool.false_eq_true,
      if_false]
    by_cases ho : n = I32.one
    · subst n
      simp only [I32.eq_true, if_true, List.map]
      refine ⟨Regmap.get r e, eval_move ge sp m _, ?_⟩
      cases Regmap.get r e <;> simp [Val.mul, I32.mul_one] <;> constructor
    · simp only [I32.eq_false _ _ ho, Bool.false_eq_true, if_false]
      cases hp : I32.is_power2 n with
      | none =>
          simp only [List.map]
          exact ⟨Val.mul (Regmap.get r e) (.Vint n),
            eval_mulimm ge sp m n _, .lessdef_refl _⟩
      | some l =>
          simp only [List.map]
          refine ⟨Val.shl (Regmap.get r e) (.Vint l),
            eval_shlimm ge sp m l _, ?_⟩
          rw [Val.mul_pow2 _ n l hp]
          exact .lessdef_refl _

theorem make_orimm_correct (n : Int32) (r : reg) :
    let (op, args) := make_orimm n r
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.or (Regmap.get r e) (.Vint n)) v := by
  by_cases hz : n = I32.zero
  · subst n
    simp only [make_orimm, I32.eq_true, if_true, List.map]
    refine ⟨Regmap.get r e, eval_move ge sp m _, ?_⟩
    cases Regmap.get r e <;> simp [Val.or, I32.or_zero] <;> constructor
  · simp only [make_orimm, I32.eq_false _ _ hz, Bool.false_eq_true,
      if_false]
    by_cases hm : n = I32.mone
    · subst n
      simp only [I32.eq_true, if_true, List.map]
      refine ⟨.Vint I32.mone, eval_intconst ge sp m I32.mone, ?_⟩
      cases Regmap.get r e <;> simp [Val.or, I32.or_mone] <;> constructor
    · simp only [I32.eq_false _ _ hm, Bool.false_eq_true, if_false, List.map]
      exact ⟨Val.or (Regmap.get r e) (.Vint n), eval_orimm ge sp m n _,
        .lessdef_refl _⟩

theorem make_xorimm_correct (n : Int32) (r : reg) :
    let (op, args) := make_xorimm n r
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.xor (Regmap.get r e) (.Vint n)) v := by
  by_cases hz : n = I32.zero
  · subst n
    simp only [make_xorimm, I32.eq_true, if_true, List.map]
    refine ⟨Regmap.get r e, eval_move ge sp m _, ?_⟩
    cases Regmap.get r e <;> simp [Val.xor, I32.xor_zero] <;> constructor
  · simp only [make_xorimm, I32.eq_false _ _ hz, Bool.false_eq_true,
      if_false]
    by_cases hm : n = I32.mone
    · subst n
      simp only [I32.eq_true, if_true, List.map]
      refine ⟨Val.notint (Regmap.get r e), eval_not ge sp m _, ?_⟩
      rw [← Val.not_xor]
      exact .lessdef_refl _
    · simp only [I32.eq_false _ _ hm, Bool.false_eq_true, if_false, List.map]
      exact ⟨Val.xor (Regmap.get r e) (.Vint n), eval_xorimm ge sp m n _,
        .lessdef_refl _⟩

theorem make_divimm_correct (n : Int32) (r₁ r₂ : reg) (v : Val)
    (hdiv : Val.divs (Regmap.get r₁ e) (Regmap.get r₂ e) = some v)
    (hreg : Regmap.get r₂ e = .Vint n) :
    let (op, args) := make_divimm n r₁ r₂
    ∃ w, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some w ∧
      Val.lessdef v w := by
  by_cases ho : n = I32.one
  · subst n
    simp only [make_divimm, I32.eq_true, if_true, List.map]
    rw [hreg] at hdiv
    cases hx : Regmap.get r₁ e
    all_goals simp [Val.divs, hx] at hdiv
    case Vint i =>
      have hv := hdiv.2
      rw [I32.divs_one] at hv
      subst v
      exact ⟨.Vint i, by simpa only [hx] using eval_move ge sp m (.Vint i),
        .lessdef_refl _⟩
  · simp only [make_divimm, I32.eq_false _ _ ho, Bool.false_eq_true,
      if_false]
    cases hp : I32.is_power2 n with
    | none =>
        simp only [List.map]
        refine ⟨v, ?_, .lessdef_refl _⟩
        rw [eval_div]
        simpa only [hreg] using hdiv
    | some l =>
        cases hr : I32.ltu l (I32.repr 31)
        · simp only [hr, Bool.false_eq_true, if_false, List.map]
          refine ⟨v, ?_, .lessdef_refl _⟩
          rw [eval_div]
          simpa only [hreg] using hdiv
        · simp only [hr, if_true, List.map]
          refine ⟨v, ?_, .lessdef_refl _⟩
          rw [eval_shrximm]
          exact Val.divs_pow2 (Regmap.get r₁ e) n l v hp hr (by
            simpa only [hreg] using hdiv)

theorem make_divuimm_correct (n : Int32) (r₁ r₂ : reg) (v : Val)
    (hdiv : Val.divu (Regmap.get r₁ e) (Regmap.get r₂ e) = some v)
    (hreg : Regmap.get r₂ e = .Vint n) :
    let (op, args) := make_divuimm n r₁ r₂
    ∃ w, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some w ∧
      Val.lessdef v w := by
  by_cases ho : n = I32.one
  · subst n
    simp only [make_divuimm, I32.eq_true, if_true, List.map]
    rw [hreg] at hdiv
    cases hx : Regmap.get r₁ e
    all_goals simp [Val.divu, hx] at hdiv
    case Vint i =>
      have hv := hdiv.2
      rw [I32.divu_one] at hv
      subst v
      exact ⟨.Vint i, by simpa only [hx] using eval_move ge sp m (.Vint i),
        .lessdef_refl _⟩
  · simp only [make_divuimm, I32.eq_false _ _ ho, Bool.false_eq_true,
      if_false]
    cases hp : I32.is_power2 n with
    | none =>
        simp only [List.map]
        refine ⟨v, ?_, .lessdef_refl _⟩
        rw [eval_divu]
        simpa only [hreg] using hdiv
    | some l =>
        simp only [List.map]
        refine ⟨v, ?_, .lessdef_refl _⟩
        rw [eval_shruimm]
        congr 1
        exact Val.divu_pow2 (Regmap.get r₁ e) n l v hp (by
          simpa only [hreg] using hdiv)

theorem make_moduimm_correct (n : Int32) (r₁ r₂ : reg) (v : Val)
    (hmod : Val.modu (Regmap.get r₁ e) (Regmap.get r₂ e) = some v)
    (hreg : Regmap.get r₂ e = .Vint n) :
    let (op, args) := make_moduimm n r₁ r₂
    ∃ w, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some w ∧
      Val.lessdef v w := by
  cases hp : I32.is_power2 n with
  | none =>
      simp only [make_moduimm, hp, List.map]
      refine ⟨v, ?_, .lessdef_refl _⟩
      rw [eval_modu]
      simpa only [hreg] using hmod
  | some l =>
      simp only [make_moduimm, hp, List.map]
      refine ⟨v, ?_, .lessdef_refl _⟩
      rw [eval_andimm]
      congr 1
      exact Val.modu_pow2 (Regmap.get r₁ e) n l v hp (by
        simpa only [hreg] using hmod)

theorem make_andimm_correct (bc : block_classification)
    (n : Int32) (r : reg) (x : aval)
    (hmatch : vmatch bc (Regmap.get r e) x) :
    let (op, args) := make_andimm n r x
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.and (Regmap.get r e) (.Vint n)) v := by
  by_cases hz : n = I32.zero
  · subst n
    simp only [make_andimm, I32.eq_true, if_true, List.map]
    refine ⟨.Vint I32.zero, eval_intconst ge sp m I32.zero, ?_⟩
    cases Regmap.get r e <;> simp [Val.and, I32.and_zero] <;> constructor
  · simp only [make_andimm, I32.eq_false _ _ hz, Bool.false_eq_true,
      if_false]
    by_cases hm : n = I32.mone
    · subst n
      simp only [I32.eq_true, if_true, List.map]
      refine ⟨Regmap.get r e, eval_move ge sp m _, ?_⟩
      cases Regmap.get r e <;> simp [Val.and, I32.and_mone] <;> constructor
    · simp only [I32.eq_false _ _ hm, Bool.false_eq_true, if_false]
      have hdefault (y : aval)
          (hcond : (match y with
            | .Uns _ width => I32.eq (I32.zero_ext width (I32.not n)) I32.zero
            | _ => false) = false) :
          let (op, args) :=
            if match y with
              | .Uns _ width => I32.eq (I32.zero_ext width (I32.not n)) I32.zero
              | _ => false
            then (.Omove, [r])
            else (.Oandimm n, [r])
          ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
            Val.lessdef (Val.and (Regmap.get r e) (.Vint n)) v := by
        simp only [hcond, Bool.false_eq_true, if_false, List.map]
        exact ⟨Val.and (Regmap.get r e) (.Vint n), eval_andimm ge sp m n _,
          .lessdef_refl _⟩
      cases x with
      | Uns p width =>
          cases hcond : I32.eq (I32.zero_ext width (I32.not n)) I32.zero
          · exact hdefault (.Uns p width) hcond
          · simp only [hcond, if_true, List.map]
            refine ⟨Regmap.get r e, eval_move ge sp m _, ?_⟩
            generalize hval : Regmap.get r e = value at hmatch ⊢
            cases hmatch with
            | vmatch_Uns _ i _ hi =>
                simp only [Val.and]
                rw [and_eq_left_of_is_uns_zero_ext_not hi
                  (I32.same_if_eq _ _ hcond)]
                exact .lessdef_refl _
            | vmatch_Uns_undef => exact .lessdef_undef _
      | Vbot => exact hdefault .Vbot rfl
      | I i => exact hdefault (.I i) rfl
      | IU i => exact hdefault (.IU i) rfl
      | Sgn p width => exact hdefault (.Sgn p width) rfl
      | L i => exact hdefault (.L i) rfl
      | F f => exact hdefault (.F f) rfl
      | FS f => exact hdefault (.FS f) rfl
      | Num p => exact hdefault (.Num p) rfl
      | Ptr p => exact hdefault (.Ptr p) rfl
      | Ifptr p => exact hdefault (.Ifptr p) rfl

theorem make_addlimm_correct (n : Int64) (r : reg) :
    let (op, args) := make_addlimm n r
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.addl (Regmap.get r e) (.Vlong n)) v := by
  by_cases hz : n = I64.zero
  · subst n
    simp only [make_addlimm, I64.eq_true, if_true]
    refine ⟨Regmap.get r e, rfl, ?_⟩
    cases hp : Archi.ptr64 <;> cases Regmap.get r e <;>
      simp [Val.addl, hp, I64.add_zero, POfs.of_int64_eq, POfs.add] <;>
      constructor
  · simp only [make_addlimm, I64.eq_false _ _ hz, Bool.false_eq_true,
      if_false]
    refine ⟨Val.addl (Regmap.get r e) (.Vlong n), ?_, .lessdef_refl _⟩
    simpa only [List.map, I64.repr_signed] using
      eval_Oleal_indexed ge sp m (I64.signed n) (Regmap.get r e)

theorem make_shllimm_correct (n : Int32) (r₁ r₂ : reg)
    (hreg : Regmap.get r₂ e = .Vint n) :
    let (op, args) := make_shllimm n r₁ r₂
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.shll (Regmap.get r₁ e) (.Vint n)) v := by
  by_cases hz : n = I32.zero
  · subst n
    simp only [make_shllimm, I32.eq_true, if_true]
    refine ⟨Regmap.get r₁ e, rfl, ?_⟩
    cases Regmap.get r₁ e <;>
      simp [Val.shll, I64.shl'_zero,
        show I32.ltu I32.zero I64.iwordsize' = true by decide] <;>
      constructor
  · simp only [make_shllimm, I32.eq_false _ _ hz, Bool.false_eq_true,
      if_false]
    cases hlt : I32.ltu n I64.iwordsize'
    · simp only [Bool.false_eq_true, if_false, List.map]
      refine ⟨Val.shll (Regmap.get r₁ e) (.Vint n), ?_, .lessdef_refl _⟩
      simpa only [hreg] using eval_shll ge sp m (Regmap.get r₁ e) (Regmap.get r₂ e)
    · simp only [if_true, List.map]
      refine ⟨Val.shll (Regmap.get r₁ e) (.Vint n), ?_, .lessdef_refl _⟩
      exact eval_shllimm ge sp m n (Regmap.get r₁ e)

theorem make_shrlimm_correct (n : Int32) (r₁ r₂ : reg)
    (hreg : Regmap.get r₂ e = .Vint n) :
    let (op, args) := make_shrlimm n r₁ r₂
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.shrl (Regmap.get r₁ e) (.Vint n)) v := by
  by_cases hz : n = I32.zero
  · subst n
    simp only [make_shrlimm, I32.eq_true, if_true]
    refine ⟨Regmap.get r₁ e, rfl, ?_⟩
    cases Regmap.get r₁ e <;>
      simp [Val.shrl, I64.shr'_zero,
        show I32.ltu I32.zero I64.iwordsize' = true by decide] <;>
      constructor
  · simp only [make_shrlimm, I32.eq_false _ _ hz, Bool.false_eq_true,
      if_false]
    cases hlt : I32.ltu n I64.iwordsize'
    · simp only [Bool.false_eq_true, if_false, List.map]
      refine ⟨Val.shrl (Regmap.get r₁ e) (.Vint n), ?_, .lessdef_refl _⟩
      simpa only [hreg] using eval_shrl ge sp m (Regmap.get r₁ e) (Regmap.get r₂ e)
    · simp only [if_true, List.map]
      refine ⟨Val.shrl (Regmap.get r₁ e) (.Vint n), ?_, .lessdef_refl _⟩
      exact eval_shrlimm ge sp m n (Regmap.get r₁ e)

theorem make_shrluimm_correct (n : Int32) (r₁ r₂ : reg)
    (hreg : Regmap.get r₂ e = .Vint n) :
    let (op, args) := make_shrluimm n r₁ r₂
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.shrlu (Regmap.get r₁ e) (.Vint n)) v := by
  by_cases hz : n = I32.zero
  · subst n
    simp only [make_shrluimm, I32.eq_true, if_true]
    refine ⟨Regmap.get r₁ e, rfl, ?_⟩
    cases Regmap.get r₁ e <;>
      simp [Val.shrlu, I64.shru'_zero,
        show I32.ltu I32.zero I64.iwordsize' = true by decide] <;>
      constructor
  · simp only [make_shrluimm, I32.eq_false _ _ hz, Bool.false_eq_true,
      if_false]
    cases hlt : I32.ltu n I64.iwordsize'
    · simp only [Bool.false_eq_true, if_false, List.map]
      refine ⟨Val.shrlu (Regmap.get r₁ e) (.Vint n), ?_, .lessdef_refl _⟩
      simpa only [hreg] using eval_shrlu ge sp m (Regmap.get r₁ e) (Regmap.get r₂ e)
    · simp only [if_true, List.map]
      refine ⟨Val.shrlu (Regmap.get r₁ e) (.Vint n), ?_, .lessdef_refl _⟩
      exact eval_shrluimm ge sp m n (Regmap.get r₁ e)

theorem make_mullimm_correct (n : Int64) (r : reg) :
    let (op, args) := make_mullimm n r
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.mull (Regmap.get r e) (.Vlong n)) v := by
  by_cases hz : n = I64.zero
  · subst n
    simp only [make_mullimm, I64.eq_true, if_true, List.map]
    refine ⟨.Vlong I64.zero, eval_longconst ge sp m I64.zero, ?_⟩
    cases Regmap.get r e <;> simp [Val.mull, I64.mul_zero] <;> constructor
  · simp only [make_mullimm, I64.eq_false _ _ hz, Bool.false_eq_true,
      if_false]
    by_cases ho : n = I64.one
    · subst n
      simp only [I64.eq_true, if_true, List.map]
      refine ⟨Regmap.get r e, eval_move ge sp m _, ?_⟩
      cases Regmap.get r e <;> simp [Val.mull, I64.mul_one] <;> constructor
    · simp only [I64.eq_false _ _ ho, Bool.false_eq_true, if_false]
      cases hp : I64.is_power2' n with
      | none =>
          simp only [List.map]
          exact ⟨Val.mull (Regmap.get r e) (.Vlong n),
            eval_mullimm ge sp m n _, .lessdef_refl _⟩
      | some l =>
          simp only [List.map]
          refine ⟨Val.shll (Regmap.get r e) (.Vint l),
            eval_shllimm ge sp m l _, ?_⟩
          have hrange := I64.is_power2'_range n l hp
          cases Regmap.get r e with
          | Vlong value =>
              simp only [Val.mull, Val.shll, hrange, if_true]
              rw [I64.mul_pow2' value n l hp]
              exact .lessdef_refl _
          | Vundef => exact .lessdef_undef _
          | Vint value => exact .lessdef_undef _
          | Vfloat value => exact .lessdef_undef _
          | Vsingle value => exact .lessdef_undef _
          | Vptr b ofs => exact .lessdef_undef _

theorem make_andlimm_correct (n : Int64) (r : reg) (x : aval) :
    let (op, args) := make_andlimm n r x
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.andl (Regmap.get r e) (.Vlong n)) v := by
  by_cases hz : n = I64.zero
  · subst n
    simp only [make_andlimm, I64.eq_true, if_true, List.map]
    refine ⟨.Vlong I64.zero, eval_longconst ge sp m I64.zero, ?_⟩
    cases Regmap.get r e <;>
      simp [Val.andl, I64.and, I64.zero_def] <;> constructor
  · simp only [make_andlimm, I64.eq_false _ _ hz, Bool.false_eq_true,
      if_false]
    by_cases hm : n = I64.mone
    · subst n
      simp only [I64.eq_true, if_true, List.map]
      refine ⟨Regmap.get r e, eval_move ge sp m _, ?_⟩
      cases Regmap.get r e <;> simp only [Val.andl] <;>
        try exact .lessdef_undef _
      case Vlong value =>
        simp only [I64.and, I64.mone_allOnes]
        rw [BitVec.and_allOnes]
        exact .lessdef_refl _
    · simp only [I64.eq_false _ _ hm, Bool.false_eq_true, if_false, List.map]
      exact ⟨Val.andl (Regmap.get r e) (.Vlong n), eval_andlimm ge sp m n _,
        .lessdef_refl _⟩

theorem make_orlimm_correct (n : Int64) (r : reg) :
    let (op, args) := make_orlimm n r
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.orl (Regmap.get r e) (.Vlong n)) v := by
  by_cases hz : n = I64.zero
  · subst n
    simp only [make_orlimm, I64.eq_true, if_true, List.map]
    refine ⟨Regmap.get r e, eval_move ge sp m _, ?_⟩
    cases Regmap.get r e <;>
      simp [Val.orl, I64.or, I64.zero_def] <;> constructor
  · simp only [make_orlimm, I64.eq_false _ _ hz, Bool.false_eq_true,
      if_false]
    by_cases hm : n = I64.mone
    · subst n
      simp only [I64.eq_true, if_true, List.map]
      refine ⟨.Vlong I64.mone, eval_longconst ge sp m I64.mone, ?_⟩
      cases Regmap.get r e <;> simp only [Val.orl] <;>
        try exact .lessdef_undef _
      case Vlong value =>
        simp only [I64.or, I64.mone_allOnes]
        rw [BitVec.or_allOnes]
        exact .lessdef_refl _
    · simp only [I64.eq_false _ _ hm, Bool.false_eq_true, if_false, List.map]
      exact ⟨Val.orl (Regmap.get r e) (.Vlong n), eval_orlimm ge sp m n _,
        .lessdef_refl _⟩

theorem make_xorlimm_correct (n : Int64) (r : reg) :
    let (op, args) := make_xorlimm n r
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.xorl (Regmap.get r e) (.Vlong n)) v := by
  by_cases hz : n = I64.zero
  · subst n
    simp only [make_xorlimm, I64.eq_true, if_true, List.map]
    refine ⟨Regmap.get r e, eval_move ge sp m _, ?_⟩
    cases Regmap.get r e <;>
      simp [Val.xorl, I64.xor, I64.zero_def] <;> constructor
  · simp only [make_xorlimm, I64.eq_false _ _ hz, Bool.false_eq_true,
      if_false]
    by_cases hm : n = I64.mone
    · subst n
      simp only [I64.eq_true, if_true, List.map]
      refine ⟨Val.notl (Regmap.get r e), eval_notl ge sp m _, ?_⟩
      rw [Val.notl_xorl]
      exact .lessdef_refl _
    · simp only [I64.eq_false _ _ hm, Bool.false_eq_true, if_false, List.map]
      exact ⟨Val.xorl (Regmap.get r e) (.Vlong n), eval_xorlimm ge sp m n _,
        .lessdef_refl _⟩

theorem make_divlimm_correct (n : Int64) (r₁ r₂ : reg) (v : Val)
    (hdiv : Val.divls (Regmap.get r₁ e) (Regmap.get r₂ e) = some v)
    (hreg : Regmap.get r₂ e = .Vlong n) :
    let (op, args) := make_divlimm n r₁ r₂
    ∃ w, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some w ∧
      Val.lessdef v w := by
  cases hp : I64.is_power2' n with
  | none =>
      simp only [make_divlimm, hp, List.map]
      refine ⟨v, ?_, .lessdef_refl _⟩
      rw [eval_divl]
      simpa only [hreg] using hdiv
  | some l =>
      cases hr : I32.ltu l (I32.repr 63)
      · simp only [make_divlimm, hp, hr, Bool.false_eq_true, if_false,
          List.map]
        refine ⟨v, ?_, .lessdef_refl _⟩
        rw [eval_divl]
        simpa only [hreg] using hdiv
      · simp only [make_divlimm, hp, hr, if_true, List.map]
        refine ⟨v, ?_, .lessdef_refl _⟩
        rw [eval_shrxlimm]
        exact Val.divls_pow2 (Regmap.get r₁ e) n l v hp hr (by
          simpa only [hreg] using hdiv)

theorem make_divluimm_correct (n : Int64) (r₁ r₂ : reg) (v : Val)
    (hdiv : Val.divlu (Regmap.get r₁ e) (Regmap.get r₂ e) = some v)
    (hreg : Regmap.get r₂ e = .Vlong n) :
    let (op, args) := make_divluimm n r₁ r₂
    ∃ w, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some w ∧
      Val.lessdef v w := by
  cases hp : I64.is_power2' n with
  | none =>
      simp only [make_divluimm, hp, List.map]
      refine ⟨v, ?_, .lessdef_refl _⟩
      rw [eval_divlu]
      simpa only [hreg] using hdiv
  | some l =>
      simp only [make_divluimm, hp, List.map]
      refine ⟨v, ?_, .lessdef_refl _⟩
      rw [eval_shrluimm]
      congr 1
      exact Val.divlu_pow2 (Regmap.get r₁ e) n l v hp (by
        simpa only [hreg] using hdiv)

theorem make_modluimm_correct (n : Int64) (r₁ r₂ : reg) (v : Val)
    (hmod : Val.modlu (Regmap.get r₁ e) (Regmap.get r₂ e) = some v)
    (hreg : Regmap.get r₂ e = .Vlong n) :
    let (op, args) := make_modluimm n r₁ r₂
    ∃ w, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some w ∧
      Val.lessdef v w := by
  cases hp : I64.is_power2 n with
  | none =>
      simp only [make_modluimm, hp, List.map]
      refine ⟨v, ?_, .lessdef_refl _⟩
      rw [eval_modlu]
      simpa only [hreg] using hmod
  | some l =>
      simp only [make_modluimm, hp, List.map]
      refine ⟨v, ?_, .lessdef_refl _⟩
      rw [eval_andlimm]
      congr 1
      exact Val.modlu_pow2 (Regmap.get r₁ e) n l v hp (by
        simpa only [hreg] using hmod)

private theorem eval_addf (x y : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Oaddf [x, y] m =
      some (Val.addf x y) := rfl

private theorem eval_mulf (x y : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Omulf [x, y] m =
      some (Val.mulf x y) := rfl

private theorem eval_addfs (x y : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Oaddfs [x, y] m =
      some (Val.addfs x y) := rfl

private theorem eval_mulfs (x y : Val) :
    eval_operation ge (.Vptr sp POfs.zero) .Omulfs [x, y] m =
      some (Val.mulfs x y) := rfl

/-- `ConstpropOpproof.make_mulfimm_correct`. -/
theorem make_mulfimm_correct (n : Float) (r₁ r₂ : reg)
    (hreg : Regmap.get r₂ e = .Vfloat n) :
    let (op, args) := make_mulfimm n r₁ r₁ r₂
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.mulf (Regmap.get r₁ e) (Regmap.get r₂ e)) v := by
  by_cases hn : n = Float.of_int (I32.repr 2)
  · subst n
    simp only [make_mulfimm, if_true, List.map]
    refine ⟨Val.addf (Regmap.get r₁ e) (Regmap.get r₁ e),
      eval_addf ge sp m _ _, ?_⟩
    rw [hreg]
    cases Regmap.get r₁ e with
    | Vfloat f =>
        simp only [Val.mulf, Val.addf]
        rw [Float.mul2_add f]
        exact .lessdef_refl _
    | Vundef => exact .lessdef_undef _
    | Vint i => exact .lessdef_undef _
    | Vlong i => exact .lessdef_undef _
    | Vsingle f => exact .lessdef_undef _
    | Vptr b ofs => exact .lessdef_undef _
  · simp only [make_mulfimm, hn, if_false, List.map]
    exact ⟨Val.mulf (Regmap.get r₁ e) (Regmap.get r₂ e),
      eval_mulf ge sp m _ _, .lessdef_refl _⟩

/-- `ConstpropOpproof.make_mulfimm_correct_2`. -/
theorem make_mulfimm_correct_2 (n : Float) (r₁ r₂ : reg)
    (hreg : Regmap.get r₁ e = .Vfloat n) :
    let (op, args) := make_mulfimm n r₂ r₁ r₂
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.mulf (Regmap.get r₁ e) (Regmap.get r₂ e)) v := by
  by_cases hn : n = Float.of_int (I32.repr 2)
  · subst n
    simp only [make_mulfimm, if_true, List.map]
    refine ⟨Val.addf (Regmap.get r₂ e) (Regmap.get r₂ e),
      eval_addf ge sp m _ _, ?_⟩
    rw [hreg]
    cases Regmap.get r₂ e with
    | Vfloat f =>
        simp only [Val.mulf, Val.addf]
        have htwo : (Float.of_int (I32.repr 2)).is_nan = false := by
          native_decide
        rw [Float.mul_commut _ _ (Or.inl htwo), Float.mul2_add f]
        exact .lessdef_refl _
    | Vundef => exact .lessdef_undef _
    | Vint i => exact .lessdef_undef _
    | Vlong i => exact .lessdef_undef _
    | Vsingle f => exact .lessdef_undef _
    | Vptr b ofs => exact .lessdef_undef _
  · simp only [make_mulfimm, hn, if_false, List.map]
    exact ⟨Val.mulf (Regmap.get r₁ e) (Regmap.get r₂ e),
      eval_mulf ge sp m _ _, .lessdef_refl _⟩

/-- `ConstpropOpproof.make_mulfsimm_correct`. -/
theorem make_mulfsimm_correct (n : Float32') (r₁ r₂ : reg)
    (hreg : Regmap.get r₂ e = .Vsingle n) :
    let (op, args) := make_mulfsimm n r₁ r₁ r₂
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.mulfs (Regmap.get r₁ e) (Regmap.get r₂ e)) v := by
  by_cases hn : n = Float32'.of_int (I32.repr 2)
  · subst n
    simp only [make_mulfsimm, if_true, List.map]
    refine ⟨Val.addfs (Regmap.get r₁ e) (Regmap.get r₁ e),
      eval_addfs ge sp m _ _, ?_⟩
    rw [hreg]
    cases Regmap.get r₁ e with
    | Vsingle f =>
        simp only [Val.mulfs, Val.addfs]
        rw [Float32'.mul2_add f]
        exact .lessdef_refl _
    | Vundef => exact .lessdef_undef _
    | Vint i => exact .lessdef_undef _
    | Vlong i => exact .lessdef_undef _
    | Vfloat f => exact .lessdef_undef _
    | Vptr b ofs => exact .lessdef_undef _
  · simp only [make_mulfsimm, hn, if_false, List.map]
    exact ⟨Val.mulfs (Regmap.get r₁ e) (Regmap.get r₂ e),
      eval_mulfs ge sp m _ _, .lessdef_refl _⟩

/-- `ConstpropOpproof.make_mulfsimm_correct_2`. -/
theorem make_mulfsimm_correct_2 (n : Float32') (r₁ r₂ : reg)
    (hreg : Regmap.get r₁ e = .Vsingle n) :
    let (op, args) := make_mulfsimm n r₂ r₁ r₂
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.mulfs (Regmap.get r₁ e) (Regmap.get r₂ e)) v := by
  by_cases hn : n = Float32'.of_int (I32.repr 2)
  · subst n
    simp only [make_mulfsimm, if_true, List.map]
    refine ⟨Val.addfs (Regmap.get r₂ e) (Regmap.get r₂ e),
      eval_addfs ge sp m _ _, ?_⟩
    rw [hreg]
    cases Regmap.get r₂ e with
    | Vsingle f =>
        simp only [Val.mulfs, Val.addfs]
        have htwo : (Float32'.of_int (I32.repr 2)).is_nan = false := by
          native_decide
        rw [Float32'.mul_commut _ _ (Or.inl htwo), Float32'.mul2_add f]
        exact .lessdef_refl _
    | Vundef => exact .lessdef_undef _
    | Vint i => exact .lessdef_undef _
    | Vlong i => exact .lessdef_undef _
    | Vfloat f => exact .lessdef_undef _
    | Vptr b ofs => exact .lessdef_undef _
  · simp only [make_mulfsimm, hn, if_false, List.map]
    exact ⟨Val.mulfs (Regmap.get r₁ e) (Regmap.get r₂ e),
      eval_mulfs ge sp m _ _, .lessdef_refl _⟩

theorem make_cast8signed_correct (bc : block_classification)
    (r : reg) (x : aval) (hmatch : vmatch bc (Regmap.get r e) x) :
    let (op, args) := make_cast8signed r x
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.sign_ext 8 (Regmap.get r e)) v := by
  cases hinc : vincl x (.Sgn .Ptop 8)
  · simp only [make_cast8signed, hinc, Bool.false_eq_true, if_false, List.map]
    exact ⟨Val.sign_ext 8 (Regmap.get r e), eval_cast8signed ge sp m _,
      .lessdef_refl _⟩
  · simp only [make_cast8signed, hinc, if_true, List.map]
    refine ⟨Regmap.get r e, eval_move ge sp m _, ?_⟩
    have hv : vmatch bc (Regmap.get r e) (.Sgn .Ptop 8) :=
      vmatch_ge (vincl_ge hinc) hmatch
    generalize hval : Regmap.get r e = value at hv ⊢
    cases hv with
    | vmatch_Sgn _ i _ hn hi =>
        simp only [Val.sign_ext]
        rw [(is_sgn_sign_ext 8 i hn).1 hi]
        exact .lessdef_refl _
    | vmatch_Sgn_undef => exact .lessdef_undef _

theorem make_cast8unsigned_correct (bc : block_classification)
    (r : reg) (x : aval) (hmatch : vmatch bc (Regmap.get r e) x) :
    let (op, args) := make_cast8unsigned r x
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.zero_ext 8 (Regmap.get r e)) v := by
  cases hinc : vincl x (.Uns .Ptop 8)
  · simp only [make_cast8unsigned, hinc, Bool.false_eq_true, if_false,
      List.map]
    exact ⟨Val.zero_ext 8 (Regmap.get r e), eval_cast8unsigned ge sp m _,
      .lessdef_refl _⟩
  · simp only [make_cast8unsigned, hinc, if_true, List.map]
    refine ⟨Regmap.get r e, eval_move ge sp m _, ?_⟩
    have hv : vmatch bc (Regmap.get r e) (.Uns .Ptop 8) :=
      vmatch_ge (vincl_ge hinc) hmatch
    generalize hval : Regmap.get r e = value at hv ⊢
    cases hv with
    | vmatch_Uns _ i _ hi =>
        simp only [Val.zero_ext]
        rw [(is_uns_zero_ext 8 i).1 hi]
        exact .lessdef_refl _
    | vmatch_Uns_undef => exact .lessdef_undef _

theorem make_cast16signed_correct (bc : block_classification)
    (r : reg) (x : aval) (hmatch : vmatch bc (Regmap.get r e) x) :
    let (op, args) := make_cast16signed r x
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.sign_ext 16 (Regmap.get r e)) v := by
  cases hinc : vincl x (.Sgn .Ptop 16)
  · simp only [make_cast16signed, hinc, Bool.false_eq_true, if_false,
      List.map]
    exact ⟨Val.sign_ext 16 (Regmap.get r e), eval_cast16signed ge sp m _,
      .lessdef_refl _⟩
  · simp only [make_cast16signed, hinc, if_true, List.map]
    refine ⟨Regmap.get r e, eval_move ge sp m _, ?_⟩
    have hv : vmatch bc (Regmap.get r e) (.Sgn .Ptop 16) :=
      vmatch_ge (vincl_ge hinc) hmatch
    generalize hval : Regmap.get r e = value at hv ⊢
    cases hv with
    | vmatch_Sgn _ i _ hn hi =>
        simp only [Val.sign_ext]
        rw [(is_sgn_sign_ext 16 i hn).1 hi]
        exact .lessdef_refl _
    | vmatch_Sgn_undef => exact .lessdef_undef _

theorem make_cast16unsigned_correct (bc : block_classification)
    (r : reg) (x : aval) (hmatch : vmatch bc (Regmap.get r e) x) :
    let (op, args) := make_cast16unsigned r x
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v ∧
      Val.lessdef (Val.zero_ext 16 (Regmap.get r e)) v := by
  cases hinc : vincl x (.Uns .Ptop 16)
  · simp only [make_cast16unsigned, hinc, Bool.false_eq_true, if_false,
      List.map]
    exact ⟨Val.zero_ext 16 (Regmap.get r e), eval_cast16unsigned ge sp m _,
      .lessdef_refl _⟩
  · simp only [make_cast16unsigned, hinc, if_true, List.map]
    refine ⟨Regmap.get r e, eval_move ge sp m _, ?_⟩
    have hv : vmatch bc (Regmap.get r e) (.Uns .Ptop 16) :=
      vmatch_ge (vincl_ge hinc) hmatch
    generalize hval : Regmap.get r e = value at hv ⊢
    cases hv with
    | vmatch_Uns _ i _ hi =>
        simp only [Val.zero_ext]
        rw [(is_uns_zero_ext 16 i).1 hi]
        exact .lessdef_refl _
    | vmatch_Uns_undef => exact .lessdef_undef _

end StrengthReduction

private theorem reg_vmatch_of_eq [CompilerOptions]
    {bc : block_classification} {ae : AE.t} {e : RTL.regset}
    (MATCH : ematch bc e ae) {r : reg} {x : aval}
    (h : x = AE.get r ae) : vmatch bc (e # r) x := by
  rw [h]
  exact MATCH r

private theorem vmatch_I_iff' {bc : block_classification} {v : Val} {n : Int32} :
    vmatch bc v (.I n) ↔ v = .Vint n := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .vmatch_i n

private theorem vmatch_L_iff' {bc : block_classification} {v : Val} {n : Int64} :
    vmatch bc v (.L n) ↔ v = .Vlong n := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .vmatch_l n

private theorem vmatch_F_iff' {bc : block_classification} {v : Val} {f : Float} :
    vmatch bc v (.F f) ↔ v = .Vfloat f := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .vmatch_f f

private theorem vmatch_FS_iff' {bc : block_classification} {v : Val}
    {f : Float32'} : vmatch bc v (.FS f) ↔ v = .Vsingle f := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .vmatch_s f

private theorem reg_I_of_eq [CompilerOptions]
    {bc : block_classification} {ae : AE.t} {e : RTL.regset}
    (MATCH : ematch bc e ae) {r : reg} {n : Int32}
    (h : aval.I n = AE.get r ae) : e # r = .Vint n := by
  exact vmatch_I_iff'.mp (reg_vmatch_of_eq MATCH h)

private theorem reg_L_of_eq [CompilerOptions]
    {bc : block_classification} {ae : AE.t} {e : RTL.regset}
    (MATCH : ematch bc e ae) {r : reg} {n : Int64}
    (h : aval.L n = AE.get r ae) : e # r = .Vlong n := by
  exact vmatch_L_iff'.mp (reg_vmatch_of_eq MATCH h)

private theorem reg_F_of_eq [CompilerOptions]
    {bc : block_classification} {ae : AE.t} {e : RTL.regset}
    (MATCH : ematch bc e ae) {r : reg} {n : Float}
    (h : aval.F n = AE.get r ae) : e # r = .Vfloat n := by
  exact vmatch_F_iff'.mp (reg_vmatch_of_eq MATCH h)

private theorem reg_FS_of_eq [CompilerOptions]
    {bc : block_classification} {ae : AE.t} {e : RTL.regset}
    (MATCH : ematch bc e ae) {r : reg} {n : Float32'}
    (h : aval.FS n = AE.get r ae) : e # r = .Vsingle n := by
  exact vmatch_FS_iff'.mp (reg_vmatch_of_eq MATCH h)

private theorem eval_Olea_eq (ge : RTL.genv) (sp : Block) (m : Mem)
    (addr : Addressing) (values : List Val) :
    eval_operation ge (.Vptr sp POfs.zero) (.Olea addr) values m =
      eval_addressing32 ge (.Vptr sp POfs.zero) addr values := rfl

private theorem eval_Oleal_eq (ge : RTL.genv) (sp : Block) (m : Mem)
    (addr : Addressing) (values : List Val) :
    eval_operation ge (.Vptr sp POfs.zero) (.Oleal addr) values m =
      eval_addressing64 ge (.Vptr sp POfs.zero) addr values := rfl

section Dispatcher

variable [CompilerOptions]
variable (bc : block_classification) (ge : RTL.genv)
variable (GENV : genv_match bc ge)
variable (sp : Block) (STACK : bc sp = .BCstack)
variable (ae : AE.t) (e : RTL.regset) (m : Mem)
variable (MATCH : ematch bc e ae)

include GENV STACK MATCH in
theorem op_strength_reduction_correct
    (op : Operation) (args : List reg) (vl : List aval) (v : Val)
    (hvl : vl = args.map (fun r => AE.get r ae))
    (heval : eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v) :
    let (op', args') := op_strength_reduction op args vl
    ∃ w, eval_operation ge (.Vptr sp POfs.zero) op' (e ## args') m = some w ∧
      Val.lessdef v w := by
  fun_cases op_strength_reduction op args vl with
  | case1 r₁ v₁ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hm := reg_vmatch_of_eq MATCH hvl
      change some (Val.sign_ext 8 (e # r₁)) = some v at heval
      cases heval
      simpa only [op_strength_reduction] using
        make_cast8signed_correct ge sp e m bc r₁ v₁ hm
  | case2 r₁ v₁ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hm := reg_vmatch_of_eq MATCH hvl
      change some (Val.zero_ext 8 (e # r₁)) = some v at heval
      cases heval
      simpa only [op_strength_reduction] using
        make_cast8unsigned_correct ge sp e m bc r₁ v₁ hm
  | case3 r₁ v₁ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hm := reg_vmatch_of_eq MATCH hvl
      change some (Val.sign_ext 16 (e # r₁)) = some v at heval
      cases heval
      simpa only [op_strength_reduction] using
        make_cast16signed_correct ge sp e m bc r₁ v₁ hm
  | case4 r₁ v₁ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hm := reg_vmatch_of_eq MATCH hvl
      change some (Val.zero_ext 16 (e # r₁)) = some v at heval
      cases heval
      simpa only [op_strength_reduction] using
        make_cast16unsigned_correct ge sp e m bc r₁ v₁ hm
  | case5 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_I_of_eq MATCH hvl.2
      change some (Val.sub (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₂, Val.sub_add_opp]
      simpa only [op_strength_reduction] using
        make_addimm_correct ge sp e m (I32.neg n₂) r₁
  | case6 r₁ r₂ n₁ v₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₁ := reg_I_of_eq MATCH hvl.1
      change some (Val.mul (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₁, Val.mul_commut]
      simpa only [op_strength_reduction] using
        make_mulimm_correct ge sp e m n₁ r₂
  | case7 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_I_of_eq MATCH hvl.2
      change some (Val.mul (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₂]
      simpa only [op_strength_reduction] using
        make_mulimm_correct ge sp e m n₂ r₁
  | case8 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_I_of_eq MATCH hvl.2
      simpa only [op_strength_reduction] using
        make_divimm_correct ge sp e m n₂ r₁ r₂ v heval hr₂
  | case9 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_I_of_eq MATCH hvl.2
      simpa only [op_strength_reduction] using
        make_divuimm_correct ge sp e m n₂ r₁ r₂ v heval hr₂
  | case10 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_I_of_eq MATCH hvl.2
      simpa only [op_strength_reduction] using
        make_moduimm_correct ge sp e m n₂ r₁ r₂ v heval hr₂
  | case11 r₁ r₂ n₁ v₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₁ := reg_I_of_eq MATCH hvl.1
      have hm₂ := reg_vmatch_of_eq MATCH hvl.2
      change some (Val.and (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₁, Val.and_commut]
      simpa only [op_strength_reduction] using
        make_andimm_correct ge sp e m bc n₁ r₂ v₂ hm₂
  | case12 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hm₁ := reg_vmatch_of_eq MATCH hvl.1
      have hr₂ := reg_I_of_eq MATCH hvl.2
      change some (Val.and (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₂]
      simpa only [op_strength_reduction] using
        make_andimm_correct ge sp e m bc n₂ r₁ v₁ hm₁
  | case13 n r₁ v₁ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hm₁ := reg_vmatch_of_eq MATCH hvl
      change some (Val.and (e # r₁) (.Vint n)) = some v at heval
      cases heval
      simpa only [op_strength_reduction] using
        make_andimm_correct ge sp e m bc n r₁ v₁ hm₁
  | case14 r₁ r₂ n₁ v₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₁ := reg_I_of_eq MATCH hvl.1
      change some (Val.or (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₁, Val.or_commut]
      simpa only [op_strength_reduction] using
        make_orimm_correct ge sp e m n₁ r₂
  | case15 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_I_of_eq MATCH hvl.2
      change some (Val.or (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₂]
      simpa only [op_strength_reduction] using
        make_orimm_correct ge sp e m n₂ r₁
  | case16 r₁ r₂ n₁ v₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₁ := reg_I_of_eq MATCH hvl.1
      change some (Val.xor (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₁, Val.xor_commut]
      simpa only [op_strength_reduction] using
        make_xorimm_correct ge sp e m n₁ r₂
  | case17 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_I_of_eq MATCH hvl.2
      change some (Val.xor (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₂]
      simpa only [op_strength_reduction] using
        make_xorimm_correct ge sp e m n₂ r₁
  | case18 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_I_of_eq MATCH hvl.2
      change some (Val.shl (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₂]
      simpa only [op_strength_reduction] using
        make_shlimm_correct ge sp e m n₂ r₁ r₂ hr₂
  | case19 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_I_of_eq MATCH hvl.2
      change some (Val.shr (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₂]
      simpa only [op_strength_reduction] using
        make_shrimm_correct ge sp e m n₂ r₁ r₂ hr₂
  | case20 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_I_of_eq MATCH hvl.2
      change some (Val.shru (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₂]
      simpa only [op_strength_reduction] using
        make_shruimm_correct ge sp e m n₂ r₁ r₂ hr₂
  | case21 =>
      rename_i hred
      have h := addr_strength_reduction_32_correct bc ge sp ae e MATCH
        (addr := _) args vl v hvl (by simpa only [eval_Olea_eq] using heval)
      rw [hred] at h
      rcases h with ⟨w, hw, hless⟩
      change (match addr_strength_reduction_32 _ args vl with
        | (addr', args') =>
          ∃ w, eval_operation ge (.Vptr sp POfs.zero) (.Olea addr')
            (e ## args') m = some w ∧ Val.lessdef v w)
      rw [hred]
      exact ⟨w, by simpa only [eval_Olea_eq] using hw, hless⟩
  | case22 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_L_of_eq MATCH hvl.2
      change some (Val.subl (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₂, Val.subl_addl_opp]
      simpa only [op_strength_reduction] using
        make_addlimm_correct ge sp e m (I64.neg n₂) r₁
  | case23 r₁ r₂ n₁ v₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₁ := reg_L_of_eq MATCH hvl.1
      change some (Val.mull (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₁, Val.mull_commut]
      simpa only [op_strength_reduction] using
        make_mullimm_correct ge sp e m n₁ r₂
  | case24 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_L_of_eq MATCH hvl.2
      change some (Val.mull (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₂]
      simpa only [op_strength_reduction] using
        make_mullimm_correct ge sp e m n₂ r₁
  | case25 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_L_of_eq MATCH hvl.2
      simpa only [op_strength_reduction] using
        make_divlimm_correct ge sp e m n₂ r₁ r₂ v heval hr₂
  | case26 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_L_of_eq MATCH hvl.2
      simpa only [op_strength_reduction] using
        make_divluimm_correct ge sp e m n₂ r₁ r₂ v heval hr₂
  | case27 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_L_of_eq MATCH hvl.2
      simpa only [op_strength_reduction] using
        make_modluimm_correct ge sp e m n₂ r₁ r₂ v heval hr₂
  | case28 r₁ r₂ n₁ v₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₁ := reg_L_of_eq MATCH hvl.1
      change some (Val.andl (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₁, Val.andl_commut]
      simpa only [op_strength_reduction] using
        make_andlimm_correct ge sp e m n₁ r₂ v₂
  | case29 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_L_of_eq MATCH hvl.2
      change some (Val.andl (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₂]
      simpa only [op_strength_reduction] using
        make_andlimm_correct ge sp e m n₂ r₁ v₁
  | case30 n r₁ v₁ =>
      change some (Val.andl (e # r₁) (.Vlong n)) = some v at heval
      cases heval
      simpa only [op_strength_reduction] using
        make_andlimm_correct ge sp e m n r₁ v₁
  | case31 r₁ r₂ n₁ v₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₁ := reg_L_of_eq MATCH hvl.1
      change some (Val.orl (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₁, Val.orl_commut]
      simpa only [op_strength_reduction] using
        make_orlimm_correct ge sp e m n₁ r₂
  | case32 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_L_of_eq MATCH hvl.2
      change some (Val.orl (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₂]
      simpa only [op_strength_reduction] using
        make_orlimm_correct ge sp e m n₂ r₁
  | case33 r₁ r₂ n₁ v₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₁ := reg_L_of_eq MATCH hvl.1
      change some (Val.xorl (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₁, Val.xorl_commut]
      simpa only [op_strength_reduction] using
        make_xorlimm_correct ge sp e m n₁ r₂
  | case34 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_L_of_eq MATCH hvl.2
      change some (Val.xorl (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₂]
      simpa only [op_strength_reduction] using
        make_xorlimm_correct ge sp e m n₂ r₁
  | case35 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_I_of_eq MATCH hvl.2
      change some (Val.shll (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₂]
      simpa only [op_strength_reduction] using
        make_shllimm_correct ge sp e m n₂ r₁ r₂ hr₂
  | case36 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_I_of_eq MATCH hvl.2
      change some (Val.shrl (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₂]
      simpa only [op_strength_reduction] using
        make_shrlimm_correct ge sp e m n₂ r₁ r₂ hr₂
  | case37 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_I_of_eq MATCH hvl.2
      change some (Val.shrlu (e # r₁) (e # r₂)) = some v at heval
      cases heval
      rw [hr₂]
      simpa only [op_strength_reduction] using
        make_shrluimm_correct ge sp e m n₂ r₁ r₂ hr₂
  | case38 =>
      rename_i hred
      have h := addr_strength_reduction_64_correct bc ge GENV sp STACK ae e MATCH
        (addr := _) args vl v hvl (by simpa only [eval_Oleal_eq] using heval)
      rw [hred] at h
      rcases h with ⟨w, hw, hless⟩
      change (match addr_strength_reduction_64 _ args vl with
        | (addr', args') =>
          ∃ w, eval_operation ge (.Vptr sp POfs.zero) (.Oleal addr')
            (e ## args') m = some w ∧ Val.lessdef v w)
      rw [hred]
      exact ⟨w, by simpa only [eval_Oleal_eq] using hw, hless⟩
  | case39 =>
      rename_i c
      change some (Val.of_optbool (eval_condition c (e ## args) m)) = some v at heval
      cases heval
      simpa only [op_strength_reduction] using
        make_cmp_correct bc ge sp ae e m MATCH c args vl hvl
  | case40 c ty r₁ r₂ condArgs v₁ v₂ condVals =>
      simp only [List.map, List.cons.injEq] at hvl
      change some (Val.select (eval_condition c (e ## condArgs) m)
        (e # r₁) (e # r₂) ty) = some v at heval
      cases heval
      simpa only [op_strength_reduction] using
        make_select_correct bc ge sp ae e m MATCH c ty r₁ r₂ condArgs condVals hvl.2.2
  | case41 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_F_of_eq MATCH hvl.2
      change some (Val.mulf (e # r₁) (e # r₂)) = some v at heval
      cases heval
      simpa only [op_strength_reduction] using
        make_mulfimm_correct ge sp e m n₂ r₁ r₂ hr₂
  | case42 r₁ r₂ n₁ v₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₁ := reg_F_of_eq MATCH hvl.1
      change some (Val.mulf (e # r₁) (e # r₂)) = some v at heval
      cases heval
      simpa only [op_strength_reduction] using
        make_mulfimm_correct_2 ge sp e m n₁ r₁ r₂ hr₁
  | case43 r₁ r₂ v₁ n₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₂ := reg_FS_of_eq MATCH hvl.2
      change some (Val.mulfs (e # r₁) (e # r₂)) = some v at heval
      cases heval
      simpa only [op_strength_reduction] using
        make_mulfsimm_correct ge sp e m n₂ r₁ r₂ hr₂
  | case44 r₁ r₂ n₁ v₂ =>
      simp only [List.map, List.cons.injEq, and_true] at hvl
      have hr₁ := reg_FS_of_eq MATCH hvl.1
      change some (Val.mulfs (e # r₁) (e # r₂)) = some v at heval
      cases heval
      simpa only [op_strength_reduction] using
        make_mulfsimm_correct_2 ge sp e m n₁ r₁ r₂ hr₁
  | case45 op args vl =>
      exact ⟨v, heval, .lessdef_refl _⟩

end Dispatcher

end ConstpropOpproof
end LCC
