/-
  LCC — Lean C Compiler
  Port of CompCert `x86/CombineOpproof.v`.
-/
import LCC.X86.CombineOp

namespace LCC
namespace CombineOpproof

open CSEdomain CombineOp

section Combine

variable (ge : RTL.genv) (sp : Val) (m : Mem)
variable (get : valnum → Option rhs) (valu : valnum → Val)
variable (get_sound : ∀ v rhs, get v = some rhs →
  rhs_eval_to valu ge sp m rhs (valu v))

include get_sound

/-- `CombineOpproof.get_op_sound`. -/
theorem get_op_sound (v : valnum) (op : Operation) (vl : List valnum)
    (hget : get v = some (.Op op vl)) :
    eval_operation ge sp op (vl.map valu) m = some (valu v) := by
  have hs := get_sound v (.Op op vl) hget
  cases hs with
  | op_eval_to _ _ _ heval => exact heval

omit get_sound in
private theorem of_optbool_cmp_ne_zero
    (valid : Block → Int → Bool) (ob : Option Bool) :
    Val.cmp_bool .Cne (Val.of_optbool ob) (.Vint I32.zero) = ob ∧
      Val.cmpu_bool valid .Cne (Val.of_optbool ob) (.Vint I32.zero) = ob := by
  cases ob with
  | none => exact ⟨rfl, rfl⟩
  | some b =>
      cases b <;> simp [Val.of_optbool, Vtrue, Vfalse,
        Val.cmp_bool, Val.cmpu_bool, I32.cmp, I32.cmpu, I32.eq] <;> decide

omit get_sound in
private theorem of_optbool_cmp_eq_zero
    (valid : Block → Int → Bool) (ob : Option Bool) :
    Val.cmp_bool .Ceq (Val.of_optbool ob) (.Vint I32.zero) =
        ob.map Bool.not ∧
      Val.cmpu_bool valid .Ceq (Val.of_optbool ob) (.Vint I32.zero) =
        ob.map Bool.not := by
  cases ob with
  | none => exact ⟨rfl, rfl⟩
  | some b =>
      cases b <;> simp [Val.of_optbool, Vtrue, Vfalse,
        Val.cmp_bool, Val.cmpu_bool, I32.cmp, I32.cmpu, I32.eq] <;> decide

omit get_sound in
private theorem of_optbool_cmp_eq_one
    (valid : Block → Int → Bool) (ob : Option Bool) :
    Val.cmp_bool .Ceq (Val.of_optbool ob) (.Vint I32.one) = ob ∧
      Val.cmpu_bool valid .Ceq (Val.of_optbool ob) (.Vint I32.one) = ob := by
  cases ob with
  | none => exact ⟨rfl, rfl⟩
  | some b =>
      cases b <;> simp [Val.of_optbool, Vtrue, Vfalse,
        Val.cmp_bool, Val.cmpu_bool, I32.cmp, I32.cmpu, I32.eq] <;> decide

omit get_sound in
private theorem of_optbool_cmp_ne_one
    (valid : Block → Int → Bool) (ob : Option Bool) :
    Val.cmp_bool .Cne (Val.of_optbool ob) (.Vint I32.one) =
        ob.map Bool.not ∧
      Val.cmpu_bool valid .Cne (Val.of_optbool ob) (.Vint I32.one) =
        ob.map Bool.not := by
  cases ob with
  | none => exact ⟨rfl, rfl⟩
  | some b =>
      cases b <;> simp [Val.of_optbool, Vtrue, Vfalse,
        Val.cmp_bool, Val.cmpu_bool, I32.cmp, I32.cmpu, I32.eq] <;> decide

omit get_sound in
private theorem masknotzero_sound (valid : Block → Int → Bool)
    (v : Val) (n : Int32) :
    eval_condition (.Cmasknotzero n) [v] m =
        Val.cmp_bool .Cne (Val.and v (.Vint n)) (.Vint I32.zero) ∧
      eval_condition (.Cmasknotzero n) [v] m =
        Val.cmpu_bool valid .Cne (Val.and v (.Vint n)) (.Vint I32.zero) := by
  cases v <;> constructor <;> rfl

omit get_sound in
private theorem maskzero_sound (valid : Block → Int → Bool)
    (v : Val) (n : Int32) :
    eval_condition (.Cmaskzero n) [v] m =
        Val.cmp_bool .Ceq (Val.and v (.Vint n)) (.Vint I32.zero) ∧
      eval_condition (.Cmaskzero n) [v] m =
        Val.cmpu_bool valid .Ceq (Val.and v (.Vint n)) (.Vint I32.zero) := by
  cases v <;> constructor <;> rfl

omit get_sound in
private theorem xor_ne_zero_sound (valid : Block → Int → Bool)
    (v : Val) (n : Int32) :
    eval_condition (.Ccompimm .Cne n) [v] m =
        Val.cmp_bool .Cne (Val.xor v (.Vint n)) (.Vint I32.zero) ∧
      eval_condition (.Ccompimm .Cne n) [v] m =
        Val.cmpu_bool valid .Cne (Val.xor v (.Vint n)) (.Vint I32.zero) := by
  cases v <;> simp [eval_condition, Val.xor, Val.cmp_bool, Val.cmpu_bool,
    I32.cmp, I32.cmpu, I32.xor_is_zero]

omit get_sound in
private theorem xor_eq_zero_sound (valid : Block → Int → Bool)
    (v : Val) (n : Int32) :
    eval_condition (.Ccompimm .Ceq n) [v] m =
        Val.cmp_bool .Ceq (Val.xor v (.Vint n)) (.Vint I32.zero) ∧
      eval_condition (.Ccompimm .Ceq n) [v] m =
        Val.cmpu_bool valid .Ceq (Val.xor v (.Vint n)) (.Vint I32.zero) := by
  cases v <;> simp [eval_condition, Val.xor, Val.cmp_bool, Val.cmpu_bool,
    I32.cmp, I32.cmpu, I32.xor_is_zero]

/-- `CombineOpproof.combine_compimm_ne_0_sound`. -/
theorem combine_compimm_ne_0_sound (x : valnum) (cond : Condition)
    (args : List valnum)
    (hcomb : combine_compimm_ne_0 get x = some (cond, args)) :
    eval_condition cond (args.map valu) m =
        Val.cmp_bool .Cne (valu x) (.Vint I32.zero) ∧
      eval_condition cond (args.map valu) m =
        Val.cmpu_bool (Mem.valid_pointer m) .Cne (valu x)
          (.Vint I32.zero) := by
  unfold combine_compimm_ne_0 at hcomb
  split at hcomb <;> rename_i hcase
  · cases hcomb
    have hop := get_op_sound ge sp m get valu get_sound x _ _ hcase
    change some (Val.of_optbool (eval_condition _ (args.map valu) m)) =
      some (valu x) at hop
    have hv : valu x = Val.of_optbool (eval_condition cond (args.map valu) m) :=
      (Option.some.inj hop).symm
    rw [hv]
    have hs := of_optbool_cmp_ne_zero (Mem.valid_pointer m)
      (eval_condition cond (args.map valu) m)
    exact ⟨hs.1.symm, hs.2.symm⟩
  · cases hcomb
    have hop := get_op_sound ge sp m get valu get_sound x _ _ hcase
    cases args with
    | nil => contradiction
    | cons y tail =>
        cases tail with
        | nil =>
            change some (Val.and (valu y) (.Vint _)) = some (valu x) at hop
            have hv : valu x = Val.and (valu y) (.Vint _ ) :=
              (Option.some.inj hop).symm
            rw [hv]
            exact masknotzero_sound m (Mem.valid_pointer m) (valu y) _
        | cons z tail => contradiction
  · cases hcomb
    have hop := get_op_sound ge sp m get valu get_sound x _ _ hcase
    cases args with
    | nil => contradiction
    | cons y tail =>
        cases tail with
        | nil =>
            change some (Val.xor (valu y) (.Vint _)) = some (valu x) at hop
            have hv : valu x = Val.xor (valu y) (.Vint _) :=
              (Option.some.inj hop).symm
            rw [hv]
            exact xor_ne_zero_sound m (Mem.valid_pointer m) (valu y) _
        | cons z tail => contradiction
  · contradiction

/-- `CombineOpproof.combine_compimm_eq_0_sound`. -/
theorem combine_compimm_eq_0_sound (x : valnum) (cond : Condition)
    (args : List valnum)
    (hcomb : combine_compimm_eq_0 get x = some (cond, args)) :
    eval_condition cond (args.map valu) m =
        Val.cmp_bool .Ceq (valu x) (.Vint I32.zero) ∧
      eval_condition cond (args.map valu) m =
        Val.cmpu_bool (Mem.valid_pointer m) .Ceq (valu x)
          (.Vint I32.zero) := by
  unfold combine_compimm_eq_0 at hcomb
  split at hcomb <;> rename_i hcase
  · cases hcomb
    have hop := get_op_sound ge sp m get valu get_sound x _ _ hcase
    change some (Val.of_optbool (eval_condition _ (args.map valu) m)) =
      some (valu x) at hop
    have hv : valu x = Val.of_optbool (eval_condition _ (args.map valu) m) :=
      (Option.some.inj hop).symm
    rw [eval_negate_condition, hv]
    constructor
    · exact (of_optbool_cmp_eq_zero (Mem.valid_pointer m) _).1.symm
    · exact (of_optbool_cmp_eq_zero (Mem.valid_pointer m) _).2.symm
  · cases hcomb
    have hop := get_op_sound ge sp m get valu get_sound x _ _ hcase
    cases args with
    | nil => contradiction
    | cons y tail =>
        cases tail with
        | nil =>
            change some (Val.and (valu y) (.Vint _)) = some (valu x) at hop
            have hv : valu x = Val.and (valu y) (.Vint _) :=
              (Option.some.inj hop).symm
            rw [hv]
            exact maskzero_sound m (Mem.valid_pointer m) (valu y) _
        | cons z tail => contradiction
  · cases hcomb
    have hop := get_op_sound ge sp m get valu get_sound x _ _ hcase
    cases args with
    | nil => contradiction
    | cons y tail =>
        cases tail with
        | nil =>
            change some (Val.xor (valu y) (.Vint _)) = some (valu x) at hop
            have hv : valu x = Val.xor (valu y) (.Vint _) :=
              (Option.some.inj hop).symm
            rw [hv]
            exact xor_eq_zero_sound m (Mem.valid_pointer m) (valu y) _
        | cons z tail => contradiction
  · contradiction

/-- `CombineOpproof.combine_compimm_eq_1_sound`. -/
theorem combine_compimm_eq_1_sound (x : valnum) (cond : Condition)
    (args : List valnum)
    (hcomb : combine_compimm_eq_1 get x = some (cond, args)) :
    eval_condition cond (args.map valu) m =
        Val.cmp_bool .Ceq (valu x) (.Vint I32.one) ∧
      eval_condition cond (args.map valu) m =
        Val.cmpu_bool (Mem.valid_pointer m) .Ceq (valu x)
          (.Vint I32.one) := by
  unfold combine_compimm_eq_1 at hcomb
  split at hcomb <;> rename_i hcase
  · cases hcomb
    have hop := get_op_sound ge sp m get valu get_sound x _ _ hcase
    change some (Val.of_optbool (eval_condition _ (args.map valu) m)) =
      some (valu x) at hop
    have hv : valu x = Val.of_optbool (eval_condition cond (args.map valu) m) :=
      (Option.some.inj hop).symm
    rw [hv]
    have hs := of_optbool_cmp_eq_one (Mem.valid_pointer m)
      (eval_condition cond (args.map valu) m)
    exact ⟨hs.1.symm, hs.2.symm⟩
  · contradiction

/-- `CombineOpproof.combine_compimm_ne_1_sound`. -/
theorem combine_compimm_ne_1_sound (x : valnum) (cond : Condition)
    (args : List valnum)
    (hcomb : combine_compimm_ne_1 get x = some (cond, args)) :
    eval_condition cond (args.map valu) m =
        Val.cmp_bool .Cne (valu x) (.Vint I32.one) ∧
      eval_condition cond (args.map valu) m =
        Val.cmpu_bool (Mem.valid_pointer m) .Cne (valu x)
          (.Vint I32.one) := by
  unfold combine_compimm_ne_1 at hcomb
  split at hcomb <;> rename_i hcase
  · cases hcomb
    have hop := get_op_sound ge sp m get valu get_sound x _ _ hcase
    change some (Val.of_optbool (eval_condition _ (args.map valu) m)) =
      some (valu x) at hop
    have hv : valu x = Val.of_optbool (eval_condition _ (args.map valu) m) :=
      (Option.some.inj hop).symm
    rw [eval_negate_condition, hv]
    constructor
    · exact (of_optbool_cmp_ne_one (Mem.valid_pointer m) _).1.symm
    · exact (of_optbool_cmp_ne_one (Mem.valid_pointer m) _).2.symm
  · contradiction

/-- `CombineOpproof.combine_cond_sound`. -/
theorem combine_cond_sound (cond : Condition) (args : List valnum)
    (cond' : Condition) (args' : List valnum)
    (hcomb : combine_cond get cond args = some (cond', args')) :
    eval_condition cond' (args'.map valu) m =
      eval_condition cond (args.map valu) m := by
  unfold combine_cond at hcomb
  split at hcomb <;> rename_i hcase
  · split at hcomb <;> rename_i hz
    · subst hz
      exact (combine_compimm_ne_0_sound ge sp m get valu get_sound
        hcase cond' args' hcomb).1
    · split at hcomb <;> rename_i ho
      · subst ho
        exact (combine_compimm_ne_1_sound ge sp m get valu get_sound
          hcase cond' args' hcomb).1
      · contradiction
  · split at hcomb <;> rename_i hz
    · subst hz
      exact (combine_compimm_eq_0_sound ge sp m get valu get_sound
        hcase cond' args' hcomb).1
    · split at hcomb <;> rename_i ho
      · subst ho
        exact (combine_compimm_eq_1_sound ge sp m get valu get_sound
          hcase cond' args' hcomb).1
      · contradiction
  · split at hcomb <;> rename_i hz
    · subst hz
      exact (combine_compimm_ne_0_sound ge sp m get valu get_sound
        hcase cond' args' hcomb).2
    · split at hcomb <;> rename_i ho
      · subst ho
        exact (combine_compimm_ne_1_sound ge sp m get valu get_sound
          hcase cond' args' hcomb).2
      · contradiction
  · split at hcomb <;> rename_i hz
    · subst hz
      exact (combine_compimm_eq_0_sound ge sp m get valu get_sound
        hcase cond' args' hcomb).2
    · split at hcomb <;> rename_i ho
      · subst ho
        exact (combine_compimm_eq_1_sound ge sp m get valu get_sound
          hcase cond' args' hcomb).2
      · contradiction
  · contradiction

omit get_sound in
/-- `CombineOpproof.combine_cond'_sound`. -/
theorem combine_cond'_sound (cond : Condition) (args : List valnum)
    (res res' : Bool) (hcomb : combine_cond' cond args = some res')
    (heval : eval_condition cond (args.map valu) m = some res) :
    res = res' := by
  unfold combine_cond' at hcomb
  split at hcomb <;> rename_i hcase
  · exact CSEdomain.combine_comparison_cmp_sound valu _ _ _ res res'
      hcomb (by simpa only [List.map, eval_condition] using heval)
  · exact CSEdomain.combine_comparison_cmpu_sound valu m _ _ _ res res'
      hcomb (by simpa only [List.map, eval_condition] using heval)
  · exact CSEdomain.combine_comparison_cmpl_sound valu _ _ _ res res'
      hcomb (by simpa only [List.map, eval_condition] using heval)
  · exact CSEdomain.combine_comparison_cmplu_sound valu m _ _ _ res res'
      hcomb (by simpa only [List.map, eval_condition] using heval)
  · contradiction

/-- `CombineOpproof.combine_addr_32_sound`. -/
theorem combine_addr_32_sound (addr : Addressing) (args : List valnum)
    (addr' : Addressing) (args' : List valnum)
    (hcomb : combine_addr_32 get addr args = some (addr', args')) :
    eval_addressing32 ge sp addr' (args'.map valu) =
      eval_addressing32 ge sp addr (args.map valu) := by
  unfold combine_addr_32 at hcomb
  split at hcomb <;> rename_i hcase
  · split at hcomb <;> rename_i hget
    · split at hcomb <;> rename_i hoffset
      · cases hcomb
        have hop := get_op_sound ge sp m get valu get_sound hcase _ _ hget
        change eval_addressing32 ge sp _ (args'.map valu) = some (valu hcase)
          at hop
        unfold offset_addressing at hoffset
        dsimp only at hoffset
        split at hoffset
        · cases hoffset
          simpa only [List.map, eval_addressing32] using
            (eval_offset_addressing_total_32 ge sp _ (args'.map valu) _ _ hop)
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- `CombineOpproof.combine_addr_64_sound`. -/
theorem combine_addr_64_sound (addr : Addressing) (args : List valnum)
    (addr' : Addressing) (args' : List valnum)
    (hcomb : combine_addr_64 get addr args = some (addr', args')) :
    eval_addressing64 ge sp addr' (args'.map valu) =
      eval_addressing64 ge sp addr (args.map valu) := by
  unfold combine_addr_64 at hcomb
  split at hcomb <;> rename_i hcase
  · split at hcomb <;> rename_i hget
    · split at hcomb <;> rename_i hoffset
      · cases hcomb
        have hop := get_op_sound ge sp m get valu get_sound hcase _ _ hget
        change eval_addressing64 ge sp _ (args'.map valu) = some (valu hcase)
          at hop
        unfold offset_addressing at hoffset
        dsimp only at hoffset
        split at hoffset
        · cases hoffset
          simpa only [List.map, eval_addressing64] using
            (eval_offset_addressing_total_64 ge sp _ (args'.map valu) _ _ hop)
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- `CombineOpproof.combine_addr_sound`. -/
theorem combine_addr_sound (addr : Addressing) (args : List valnum)
    (addr' : Addressing) (args' : List valnum)
    (hcomb : combine_addr get addr args = some (addr', args')) :
    eval_addressing ge sp addr' (args'.map valu) =
      eval_addressing ge sp addr (args.map valu) := by
  unfold combine_addr at hcomb
  unfold eval_addressing
  split at hcomb <;> rename_i hptr
  · simp only [if_pos hptr]
    exact combine_addr_64_sound ge sp m get valu get_sound
      addr args addr' args' hcomb
  · simp only [if_neg hptr]
    exact combine_addr_32_sound ge sp m get valu get_sound
      addr args addr' args' hcomb

omit get_sound in
private theorem andimm_fuse (v : Val) (a b : Int32) :
    Val.and v (.Vint (I32.and a b)) =
      Val.and (Val.and v (.Vint a)) (.Vint b) := by
  simpa only [Val.and] using (Val.and_assoc v (.Vint a) (.Vint b)).symm

omit get_sound in
private theorem orimm_fuse (v : Val) (a b : Int32) :
    Val.or v (.Vint (I32.or a b)) =
      Val.or (Val.or v (.Vint a)) (.Vint b) := by
  simpa only [Val.or] using (Val.or_assoc v (.Vint a) (.Vint b)).symm

omit get_sound in
private theorem xorimm_fuse (v : Val) (a b : Int32) :
    Val.xor v (.Vint (I32.xor a b)) =
      Val.xor (Val.xor v (.Vint a)) (.Vint b) := by
  simpa only [Val.xor] using (Val.xor_assoc v (.Vint a) (.Vint b)).symm

omit get_sound in
private theorem andlimm_fuse (v : Val) (a b : Int64) :
    Val.andl v (.Vlong (I64.and a b)) =
      Val.andl (Val.andl v (.Vlong a)) (.Vlong b) := by
  simpa only [Val.andl] using (Val.andl_assoc v (.Vlong a) (.Vlong b)).symm

omit get_sound in
private theorem orlimm_fuse (v : Val) (a b : Int64) :
    Val.orl v (.Vlong (I64.or a b)) =
      Val.orl (Val.orl v (.Vlong a)) (.Vlong b) := by
  simpa only [Val.orl] using (Val.orl_assoc v (.Vlong a) (.Vlong b)).symm

omit get_sound in
private theorem xorlimm_fuse (v : Val) (a b : Int64) :
    Val.xorl v (.Vlong (I64.xor a b)) =
      Val.xorl (Val.xorl v (.Vlong a)) (.Vlong b) := by
  simpa only [Val.xorl] using (Val.xorl_assoc v (.Vlong a) (.Vlong b)).symm

/-- `CombineOpproof.combine_op_sound`. -/
theorem combine_op_sound (op : Operation) (args : List valnum)
    (op' : Operation) (args' : List valnum) (r : Val)
    (hcomb : combine_op get op args = some (op', args'))
    (heval : eval_operation ge sp op (args.map valu) m = some r) :
    ∃ r', eval_operation ge sp op' (args'.map valu) m = some r' ∧
      Val.lessdef r r' := by
  unfold combine_op at hcomb
  split at hcomb <;> rename_i hcase
  · split at hcomb <;> rename_i haddr
    · cases hcomb
      refine ⟨r, ?_, .lessdef_refl _⟩
      change eval_addressing32 ge sp _ (args'.map valu) = some r
      rw [combine_addr_32_sound ge sp m get valu get_sound
        hcase args _ args' haddr]
      exact heval
    · contradiction
  · split at hcomb <;> rename_i haddr
    · cases hcomb
      refine ⟨r, ?_, .lessdef_refl _⟩
      change eval_addressing64 ge sp _ (args'.map valu) = some r
      rw [combine_addr_64_sound ge sp m get valu get_sound
        hcase args _ args' haddr]
      exact heval
    · contradiction
  · split at hcomb <;> rename_i hget
    · cases hcomb
      have hop := get_op_sound ge sp m get valu get_sound hcase _ _ hget
      change some (Val.and (valu hcase) (.Vint _)) = some r at heval
      cases args' with
      | nil => contradiction
      | cons y tail =>
          cases tail with
          | nil =>
              change some (Val.and (valu y) (.Vint _)) =
                some (valu hcase) at hop
              have hv : valu hcase = Val.and (valu y) (.Vint _) :=
                (Option.some.inj hop).symm
              refine ⟨r, ?_, .lessdef_refl _⟩
              change some (Val.and (valu y) (.Vint _)) = some r
              rw [← heval, hv]
              exact congrArg some (andimm_fuse (valu y) _ _)
          | cons z tail => contradiction
    · contradiction
  · split at hcomb <;> rename_i hget
    · cases hcomb
      have hop := get_op_sound ge sp m get valu get_sound hcase _ _ hget
      change some (Val.or (valu hcase) (.Vint _)) = some r at heval
      cases args' with
      | nil => contradiction
      | cons y tail =>
          cases tail with
          | nil =>
              change some (Val.or (valu y) (.Vint _)) =
                some (valu hcase) at hop
              have hv : valu hcase = Val.or (valu y) (.Vint _) :=
                (Option.some.inj hop).symm
              refine ⟨r, ?_, .lessdef_refl _⟩
              change some (Val.or (valu y) (.Vint _)) = some r
              rw [← heval, hv]
              exact congrArg some (orimm_fuse (valu y) _ _)
          | cons z tail => contradiction
    · contradiction
  · split at hcomb <;> rename_i hget
    · cases hcomb
      have hop := get_op_sound ge sp m get valu get_sound hcase _ _ hget
      change some (Val.xor (valu hcase) (.Vint _)) = some r at heval
      cases args' with
      | nil => contradiction
      | cons y tail =>
          cases tail with
          | nil =>
              change some (Val.xor (valu y) (.Vint _)) =
                some (valu hcase) at hop
              have hv : valu hcase = Val.xor (valu y) (.Vint _) :=
                (Option.some.inj hop).symm
              refine ⟨r, ?_, .lessdef_refl _⟩
              change some (Val.xor (valu y) (.Vint _)) = some r
              rw [← heval, hv]
              exact congrArg some (xorimm_fuse (valu y) _ _)
          | cons z tail => contradiction
    · contradiction
  · split at hcomb <;> rename_i hget
    · cases hcomb
      have hop := get_op_sound ge sp m get valu get_sound hcase _ _ hget
      change some (Val.andl (valu hcase) (.Vlong _)) = some r at heval
      cases args' with
      | nil => contradiction
      | cons y tail =>
          cases tail with
          | nil =>
              change some (Val.andl (valu y) (.Vlong _)) =
                some (valu hcase) at hop
              have hv : valu hcase = Val.andl (valu y) (.Vlong _) :=
                (Option.some.inj hop).symm
              refine ⟨r, ?_, .lessdef_refl _⟩
              change some (Val.andl (valu y) (.Vlong _)) = some r
              rw [← heval, hv]
              exact congrArg some (andlimm_fuse (valu y) _ _)
          | cons z tail => contradiction
    · contradiction
  · split at hcomb <;> rename_i hget
    · cases hcomb
      have hop := get_op_sound ge sp m get valu get_sound hcase _ _ hget
      change some (Val.orl (valu hcase) (.Vlong _)) = some r at heval
      cases args' with
      | nil => contradiction
      | cons y tail =>
          cases tail with
          | nil =>
              change some (Val.orl (valu y) (.Vlong _)) =
                some (valu hcase) at hop
              have hv : valu hcase = Val.orl (valu y) (.Vlong _) :=
                (Option.some.inj hop).symm
              refine ⟨r, ?_, .lessdef_refl _⟩
              change some (Val.orl (valu y) (.Vlong _)) = some r
              rw [← heval, hv]
              exact congrArg some (orlimm_fuse (valu y) _ _)
          | cons z tail => contradiction
    · contradiction
  · split at hcomb <;> rename_i hget
    · cases hcomb
      have hop := get_op_sound ge sp m get valu get_sound hcase _ _ hget
      change some (Val.xorl (valu hcase) (.Vlong _)) = some r at heval
      cases args' with
      | nil => contradiction
      | cons y tail =>
          cases tail with
          | nil =>
              change some (Val.xorl (valu y) (.Vlong _)) =
                some (valu hcase) at hop
              have hv : valu hcase = Val.xorl (valu y) (.Vlong _) :=
                (Option.some.inj hop).symm
              refine ⟨r, ?_, .lessdef_refl _⟩
              change some (Val.xorl (valu y) (.Vlong _)) = some r
              rw [← heval, hv]
              exact congrArg some (xorlimm_fuse (valu y) _ _)
          | cons z tail => contradiction
    · contradiction
  · split at hcomb <;> rename_i hconst
    · cases hcomb
      change some (Val.of_optbool (eval_condition hcase (args.map valu) m)) =
        some r at heval
      cases hcond : eval_condition hcase (args.map valu) m with
      | none =>
          rw [hcond] at heval
          have hr : r = .Vundef := (Option.some.inj heval).symm
          subst r
          split <;> exact ⟨_, rfl, .lessdef_undef _⟩
      | some actual =>
          rw [hcond] at heval
          have hr : r = Val.of_optbool (some actual) :=
            (Option.some.inj heval).symm
          subst r
          have hb := combine_cond'_sound m valu hcase args actual _ hconst hcond
          cases actual <;> cases hb <;>
            exact ⟨_, rfl, .lessdef_refl _⟩
    · split at hcomb <;> rename_i hreduce
      · cases hcomb
        refine ⟨r, ?_, .lessdef_refl _⟩
        change some (Val.of_optbool
          (eval_condition _ (args'.map valu) m)) = some r
        rw [combine_cond_sound ge sp m get valu get_sound
          hcase args _ args' hreduce]
        exact heval
      · contradiction
  · split at hcomb <;> rename_i hconst
    · cases hcomb
      change some (Val.select (eval_condition _ (hcase.map valu) m)
        (valu _) (valu _) _) = some r at heval
      cases hcond : eval_condition _ (hcase.map valu) m with
      | none =>
          rw [hcond] at heval
          have hr : r = .Vundef := (Option.some.inj heval).symm
          subst r
          split <;> exact ⟨_, rfl, .lessdef_undef _⟩
      | some actual =>
          rw [hcond] at heval
          have hr : r = Val.normalize (if actual then valu _ else valu _) _ :=
            (Option.some.inj heval).symm
          subst r
          have hb := combine_cond'_sound m valu _ hcase actual _ hconst hcond
          cases actual <;> cases hb <;>
            exact ⟨_, rfl, Val.lessdef_normalize _ _⟩
    · split at hcomb <;> rename_i hsame
      · cases hcomb
        subst hsame
        change some (Val.select (eval_condition _ (hcase.map valu) m)
          (valu _) (valu _) _) = some r at heval
        cases hcond : eval_condition _ (hcase.map valu) m with
        | none =>
            rw [hcond] at heval
            have hr : r = .Vundef := (Option.some.inj heval).symm
            subst r
            exact ⟨_, rfl, .lessdef_undef _⟩
        | some actual =>
            rw [hcond] at heval
            cases actual with
            | false =>
                change some (Val.normalize (valu _) _) = some r at heval
                have hr : r = Val.normalize (valu _) _ :=
                  (Option.some.inj heval).symm
                subst r
                exact ⟨_, rfl, Val.lessdef_normalize _ _⟩
            | true =>
                change some (Val.normalize (valu _) _) = some r at heval
                have hr : r = Val.normalize (valu _) _ :=
                  (Option.some.inj heval).symm
                subst r
                exact ⟨_, rfl, Val.lessdef_normalize _ _⟩
      · split at hcomb <;> rename_i hreduce
        · cases hcomb
          refine ⟨r, ?_, .lessdef_refl _⟩
          change some (Val.select (eval_condition _ (List.map valu _) m)
            (valu _) (valu _) _) = some r
          rw [combine_cond_sound ge sp m get valu get_sound
            _ hcase _ _ hreduce]
          exact heval
        · contradiction
  · contradiction

end Combine

end CombineOpproof
end LCC
