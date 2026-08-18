/-
  LCC — Lean C Compiler
  Port of CompCert `x86/SelectLongproof.v`.
-/
import LCC.X86.SelectLong
import LCC.X86.SelectOpproof
import LCC.X86.SplitLongproof
import Std.Tactic.BVDecide

namespace LCC
namespace SelectLongproof

open CminorSel SelectLong

section SmartConstructors

variable [ExternalCalls]
variable (prog : CminorSel.program) [hf : SplitLong.HelperFunctions]
variable (sp : Val) (e : CminorSel.env) (m : Mem)

local notation "ge" => Genv.globalenv prog

/-- Soundness predicate for unary smart constructors. -/
def unary_constructor_sound (cstr : Expr → Expr) (sem : Val → Val) : Prop :=
  ∀ le a x, EvalExpr ge sp e m le a x →
    ∃ v, EvalExpr ge sp e m le (cstr a) v ∧ Val.lessdef (sem x) v

/-- Soundness predicate for binary smart constructors. -/
def binary_constructor_sound (cstr : Expr → Expr → Expr)
    (sem : Val → Val → Val) : Prop :=
  ∀ le a x b y, EvalExpr ge sp e m le a x → EvalExpr ge sp e m le b y →
    ∃ v, EvalExpr ge sp e m le (cstr a b) v ∧ Val.lessdef (sem x y) v

/-- Soundness predicate for partial unary smart constructors. -/
def partial_unary_constructor_sound (cstr : Expr → Expr)
    (sem : Val → Option Val) : Prop :=
  ∀ le a x y, EvalExpr ge sp e m le a x → sem x = some y →
    ∃ v, EvalExpr ge sp e m le (cstr a) v ∧ Val.lessdef y v

/-- Soundness predicate for partial binary smart constructors. -/
def partial_binary_constructor_sound (cstr : Expr → Expr → Expr)
    (sem : Val → Val → Option Val) : Prop :=
  ∀ le a x b y z, EvalExpr ge sp e m le a x →
    EvalExpr ge sp e m le b y → sem x y = some z →
    ∃ v, EvalExpr ge sp e m le (cstr a b) v ∧ Val.lessdef z v

omit hf in
private theorem eval_op0 (le : Letenv) (op : Operation) (v : Val)
    (hop : eval_operation ge sp op [] m = some v) :
    EvalExpr ge sp e m le (.Eop op .Enil) v :=
  .eval_Eop le op .Enil [] v (.eval_Enil le) hop

omit hf in
private theorem eval_op1 (le : Letenv) (op : Operation) (a : Expr)
    (x v : Val) (ha : EvalExpr ge sp e m le a x)
    (hop : eval_operation ge sp op [x] m = some v) :
    EvalExpr ge sp e m le (.Eop op (.Econs a .Enil)) v :=
  .eval_Eop le op _ [x] v
    (.eval_Econs le a .Enil x [] ha (.eval_Enil le)) hop

omit hf in
private theorem eval_op2 (le : Letenv) (op : Operation) (a b : Expr)
    (x y v : Val) (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le b y)
    (hop : eval_operation ge sp op [x, y] m = some v) :
    EvalExpr ge sp e m le (.Eop op (.Econs a (.Econs b .Enil))) v :=
  .eval_Eop le op _ [x, y] v
    (.eval_Econs le a _ x [y] ha
      (.eval_Econs le b .Enil y [] hb (.eval_Enil le))) hop

omit hf in
private theorem eval_op_inv (le : Letenv) (op : Operation) (args : ExprList)
    (v : Val) (h : EvalExpr ge sp e m le (.Eop op args) v) :
    ∃ values, EvalExprList ge sp e m le args values ∧
      eval_operation ge sp op values m = some v := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop => exact ⟨values, hargs, hop⟩

omit hf in
private theorem eval_op1_inv (le : Letenv) (op : Operation) (a : Expr)
    (v : Val) (h : EvalExpr ge sp e m le (.Eop op (.Econs a .Enil)) v) :
    ∃ x, EvalExpr ge sp e m le a x ∧
      eval_operation ge sp op [x] m = some v := by
  obtain ⟨values, hargs, hop⟩ := eval_op_inv prog sp e m le op _ v h
  cases hargs with
  | eval_Econs _ _ _ x tailValues hx htail =>
      cases htail
      exact ⟨x, hx, hop⟩

omit hf in
private theorem eval_intconst (le : Letenv) (n : Int32) :
    EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) (.Vint n) :=
  eval_op0 prog sp e m le (.Ointconst n) (.Vint n) rfl

omit hf in
/-- Evaluation of a native 64-bit constant. -/
theorem eval_longconst (le : Letenv) (n : Int64) :
    EvalExpr ge sp e m le (SelectLong.longconst n) (.Vlong n) := by
  simpa only [SelectLong.longconst, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false] using
    (eval_op0 prog sp e m le (.Olongconst n) (.Vlong n) rfl)

omit hf in
/-- Recognizing a long constant is semantically exact. -/
theorem is_longconst_sound (le : Letenv) (a : Expr) (v : Val) (n : Int64)
    (hc : SelectLong.is_longconst a = some n)
    (ha : EvalExpr ge sp e m le a v) : v = .Vlong n := by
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
            eval_op_inv prog sp e m le (.Olongconst n) .Enil v ha
          cases values with
          | nil =>
              change some (.Vlong n) = some v at hop
              exact (Option.some.inj hop).symm
          | cons head tail =>
              change none = some v at hop
              contradiction
      | Econs head tail => contradiction
  | _ => contradiction

omit hf in
/-- Correctness of extraction of the low 32-bit word. -/
theorem eval_intoflong :
    unary_constructor_sound prog sp e m SelectLong.intoflong Val.loword := by
  intro le a x ha
  simp only [SelectLong.intoflong, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  cases hc : SelectLong.is_longconst a with
  | none =>
      exact ⟨Val.loword x,
        eval_op1 prog sp e m le .Olowlong a x (Val.loword x) ha rfl,
        .lessdef_refl _⟩
  | some n =>
      have hx := is_longconst_sound prog sp e m le a x n hc ha
      subst x
      refine ⟨.Vint (I32.repr (I64.unsigned n)),
        eval_intconst prog sp e m le (I32.repr (I64.unsigned n)), ?_⟩
      change Val.lessdef (.Vint (I64.loword n))
        (.Vint (I32.repr (I64.unsigned n)))
      simp [I64.loword, I64.unsigned, I32.repr]
      exact .lessdef_refl _

omit hf in
/-- Correctness of unsigned 32-to-64 conversion. -/
theorem eval_longofintu :
    unary_constructor_sound prog sp e m SelectLong.longofintu Val.longofintu := by
  intro le a x ha
  simp only [SelectLong.longofintu, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  cases hc : SplitLong.is_intconst a with
  | none =>
      exact ⟨Val.longofintu x,
        eval_op1 prog sp e m le .Ocast32unsigned a x (Val.longofintu x) ha rfl,
        .lessdef_refl _⟩
  | some n =>
      have hx := SplitLongproof.is_intconst_sound prog sp e m le a x n hc ha
      subst x
      exact ⟨.Vlong (I64.repr (I32.unsigned n)),
        eval_longconst prog sp e m le (I64.repr (I32.unsigned n)),
        .lessdef_refl _⟩

omit hf in
/-- Correctness of signed 32-to-64 conversion. -/
theorem eval_longofint :
    unary_constructor_sound prog sp e m SelectLong.longofint Val.longofint := by
  intro le a x ha
  simp only [SelectLong.longofint, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  cases hc : SplitLong.is_intconst a with
  | none =>
      exact ⟨Val.longofint x,
        eval_op1 prog sp e m le .Ocast32signed a x (Val.longofint x) ha rfl,
        .lessdef_refl _⟩
  | some n =>
      have hx := SplitLongproof.is_intconst_sound prog sp e m le a x n hc ha
      subst x
      exact ⟨.Vlong (I64.repr (I32.signed n)),
        eval_longconst prog sp e m le (I64.repr (I32.signed n)),
        .lessdef_refl _⟩

omit hf in
/-- Correctness of bitwise long negation. -/
theorem eval_notl :
    unary_constructor_sound prog sp e m SelectLong.notl Val.notl := by
  intro le a x ha
  simp only [SelectLong.notl, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  split
  · rename_i n
    have hx := is_longconst_sound prog sp e m le
      (.Eop (.Olongconst n) .Enil) x n (by
        simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
    subst x
    exact ⟨.Vlong (I64.not n), eval_longconst prog sp e m le (I64.not n),
      .lessdef_refl _⟩
  · rename_i t
    obtain ⟨inner, ht, hx⟩ :=
      eval_op1_inv prog sp e m le .Onotl t x ha
    change some (Val.notl inner) = some x at hx
    have hx' := (Option.some.inj hx).symm
    subst x
    refine ⟨inner, ht, ?_⟩
    cases inner with
    | Vlong n =>
        simp only [Val.notl]
        rw [I64.not_involutive]
        exact .lessdef_refl _
    | _ => exact .lessdef_undef _
  · exact ⟨Val.notl x,
      eval_op1 prog sp e m le .Onotl a x (Val.notl x) ha rfl,
      .lessdef_refl _⟩

omit hf in
/-- Correctness of immediate long conjunction. -/
theorem eval_andlimm (n : Int64) :
    unary_constructor_sound prog sp e m (SelectLong.andlimm n)
      (fun v => Val.andl v (.Vlong n)) := by
  intro le a x ha
  simp only [SelectLong.andlimm]
  split <;> rename_i hzero
  · have hn : n = I64.zero := I64.same_if_eq n I64.zero hzero
    subst n
    refine ⟨.Vlong I64.zero, eval_longconst prog sp e m le I64.zero, ?_⟩
    cases x <;> simp only [Val.andl] <;> try exact .lessdef_undef _
    case Vlong value =>
      change Val.lessdef (.Vlong (value &&& (0#64))) (.Vlong (0#64))
      rw [BitVec.and_zero]
      exact .lessdef_refl _
  · split <;> rename_i hone
    · have hn : n = I64.mone := I64.same_if_eq n I64.mone hone
      subst n
      refine ⟨x, ha, ?_⟩
      cases x <;> simp only [Val.andl] <;> try exact .lessdef_undef _
      case Vlong value =>
        simp only [I64.and, I64.mone_allOnes]
        rw [BitVec.and_allOnes]
        exact .lessdef_refl _
    · have hdefault : EvalExpr ge sp e m le
          (.Eop (.Oandlimm n) (.Econs a .Enil))
          (Val.andl x (.Vlong n)) :=
        eval_op1 prog sp e m le (.Oandlimm n) a x
          (Val.andl x (.Vlong n)) ha rfl
      split
      · rename_i n₂
        have hx := is_longconst_sound prog sp e m le
          (.Eop (.Olongconst n₂) .Enil) x n₂ (by
            simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
        subst x
        refine ⟨.Vlong (I64.and n n₂),
          eval_longconst prog sp e m le (I64.and n n₂), ?_⟩
        simp only [Val.andl, I64.and]
        rw [BitVec.and_comm]
        exact .lessdef_refl _
      · rename_i n₂ t₂
        obtain ⟨values, hargs, hop⟩ := eval_op_inv prog sp e m le
          (.Oandlimm n₂) (.Econs t₂ .Enil) x ha
        cases hargs with
        | eval_Econs _ _ _ inner tailValues hinner htail =>
            cases htail
            change some (Val.andl inner (.Vlong n₂)) = some x at hop
            have hx : x = Val.andl inner (.Vlong n₂) :=
              (Option.some.inj hop).symm
            subst x
            let combined := Val.andl inner (.Vlong (I64.and n n₂))
            have hcombined : EvalExpr ge sp e m le
                (.Eop (.Oandlimm (I64.and n n₂)) (.Econs t₂ .Enil))
                combined := eval_op1 prog sp e m le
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

omit hf in
/-- Correctness of long conjunction. -/
theorem eval_andl :
    binary_constructor_sound prog sp e m SelectLong.andl Val.andl := by
  intro le a x b y ha hb
  simp only [SelectLong.andl, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  have hdefault : EvalExpr ge sp e m le
      (.Eop .Oandl (.Econs a (.Econs b .Enil))) (Val.andl x y) :=
    eval_op2 prog sp e m le .Oandl a b x y (Val.andl x y) ha hb rfl
  split
  · rename_i e₁ e₂ n₁
    have hx := is_longconst_sound prog sp e m le
      (.Eop (.Olongconst n₁) .Enil) x n₁ (by
        simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
    subst x
    obtain ⟨v, hv, lv⟩ := eval_andlimm prog sp e m n₁ le b y hb
    rw [Val.andl_commut]
    exact ⟨v, hv, lv⟩
  · rename_i e₁ e₂ n₂ hnot
    have hy := is_longconst_sound prog sp e m le
      (.Eop (.Olongconst n₂) .Enil) y n₂ (by
        simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) hb
    subst y
    exact eval_andlimm prog sp e m n₂ le a x ha
  · exact ⟨Val.andl x y, hdefault, .lessdef_refl _⟩

omit [ExternalCalls] hf in
private theorem mixed_count_toNat64 (n : Int32) :
    (I64.repr (I32.unsigned n)).toNat = n.toNat := by
  simp only [I64.repr, I32.unsigned, BitVec.toNat_ofInt]
  rw [Int.emod_eq_of_lt (by omega)
    (by norm_cast; exact Nat.lt_of_lt_of_le n.isLt (by omega)),
    Int.toNat_natCast]

omit [ExternalCalls] hf in
private theorem i64_or_ror (x : Int64) (left right : Int32)
    (hleft : I32.ltu left I64.iwordsize' = true)
    (hright : I32.ltu right I64.iwordsize' = true)
    (hsum : I32.add left right = I64.iwordsize') :
    I64.ror' x right = I64.or (I64.shl' x left) (I64.shru' x right) := by
  have hleftU := I32.ltu_inv left I64.iwordsize' hleft
  have hrightU := I32.ltu_inv right I64.iwordsize' hright
  have hi : I32.unsigned I64.iwordsize' = 64 := by decide
  rw [hi] at hleftU hrightU
  simp only [I32.unsigned] at hleftU hrightU
  have hleftNat : left.toNat < 64 := by
    omega
  have hrightNat : right.toNat < 64 := by
    omega
  have hsumNat : left.toNat + right.toNat = 64 := by
    have h := congrArg BitVec.toNat hsum
    simp only [I32.add, BitVec.toNat_add] at h
    rw [show I64.iwordsize'.toNat = 64 by decide] at h
    have hsmall : left.toNat + right.toNat < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hsmall] at h
    exact h
  unfold I64.ror' I64.ror I64.shl' I64.shru' I64.shl I64.shru I64.or
  rw [BitVec.rotateRight_def]
  simp only [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
    mixed_count_toNat64]
  rw [Nat.mod_eq_of_lt hrightNat]
  have hcomplement : 64 - right.toNat = left.toNat := by omega
  rw [hcomplement, BitVec.or_comm]

omit [ExternalCalls] hf in
private theorem orl_shift_ror_lessdef (v : Val) (left right : Int32)
    (hsum : I32.add left right = I64.iwordsize') :
    Val.lessdef
      (Val.orl (Val.shll v (.Vint left)) (Val.shrlu v (.Vint right)))
      (Val.rorl v (.Vint right)) := by
  cases v with
  | Vlong value =>
      cases hleft : I32.ltu left I64.iwordsize'
      · simp only [Val.shll, hleft, Val.orl]
        exact .lessdef_undef _
      · cases hright : I32.ltu right I64.iwordsize'
        · simp only [Val.shll, hleft, if_true, Val.shrlu, hright, Val.orl]
          exact .lessdef_undef _
        · simp only [Val.shll, hleft, Val.shrlu, hright, if_true,
            Val.orl, Val.rorl]
          change Val.lessdef
            (.Vlong (I64.or (I64.shl' value left) (I64.shru' value right)))
            (.Vlong (I64.ror' value right))
          rw [i64_or_ror value left right hleft hright hsum]
          exact .lessdef_refl _
  | _ => exact .lessdef_refl _

omit hf in
private theorem eval_orl_shift_ror (le : Letenv) (left right : Int32)
    (a₁ a₂ : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le
      (.Eop (.Oshllimm left) (.Econs a₁ .Enil)) x)
    (hb : EvalExpr ge sp e m le
      (.Eop (.Oshrluimm right) (.Econs a₂ .Enil)) y)
    (hsum : I32.eq (I32.add left right) I64.iwordsize' = true)
    (hsame : SelectOp.same_expr_pure a₁ a₂ = true) :
    ∃ v, EvalExpr ge sp e m le
        (.Eop (.Ororlimm right) (.Econs a₁ .Enil)) v ∧
      Val.lessdef (Val.orl x y) v := by
  obtain ⟨v₁, ha₁, hop₁⟩ :=
    eval_op1_inv prog sp e m le (.Oshllimm left) a₁ x ha
  obtain ⟨v₂, ha₂, hop₂⟩ :=
    eval_op1_inv prog sp e m le (.Oshrluimm right) a₂ y hb
  change some (Val.shll v₁ (.Vint left)) = some x at hop₁
  change some (Val.shrlu v₂ (.Vint right)) = some y at hop₂
  have hx : x = Val.shll v₁ (.Vint left) := (Option.some.inj hop₁).symm
  have hy : y = Val.shrlu v₂ (.Vint right) := (Option.some.inj hop₂).symm
  obtain ⟨heq, hv⟩ := SelectOpproof.eval_same_expr ge sp e m
    a₁ a₂ le v₁ v₂ hsame ha₁ ha₂
  subst a₂
  subst v₂
  subst x
  subst y
  have hsum' : I32.add left right = I64.iwordsize' :=
    I32.same_if_eq _ _ hsum
  refine ⟨Val.rorl v₁ (.Vint right), ?_,
    orl_shift_ror_lessdef v₁ left right hsum'⟩
  exact eval_op1 prog sp e m le (.Ororlimm right) a₁ v₁
    (Val.rorl v₁ (.Vint right)) ha₁ rfl

omit hf in
/-- Correctness of immediate long disjunction. -/
theorem eval_orlimm (n : Int64) :
    unary_constructor_sound prog sp e m (SelectLong.orlimm n)
      (fun v => Val.orl v (.Vlong n)) := by
  intro le a x ha
  simp only [SelectLong.orlimm]
  split <;> rename_i hzero
  · have hn : n = I64.zero := I64.same_if_eq n I64.zero hzero
    subst n
    refine ⟨x, ha, ?_⟩
    cases x <;> simp only [Val.orl] <;> try exact .lessdef_undef _
    case Vlong value =>
      change Val.lessdef (.Vlong (value ||| (0#64))) (.Vlong value)
      rw [BitVec.or_zero]
      exact .lessdef_refl _
  · split <;> rename_i hone
    · have hn : n = I64.mone := I64.same_if_eq n I64.mone hone
      subst n
      refine ⟨.Vlong I64.mone, eval_longconst prog sp e m le I64.mone, ?_⟩
      cases x <;> simp only [Val.orl] <;> try exact .lessdef_undef _
      case Vlong value =>
        simp only [I64.or, I64.mone_allOnes]
        rw [BitVec.or_allOnes]
        exact .lessdef_refl _
    · have hdefault : EvalExpr ge sp e m le
          (.Eop (.Oorlimm n) (.Econs a .Enil))
          (Val.orl x (.Vlong n)) :=
        eval_op1 prog sp e m le (.Oorlimm n) a x
          (Val.orl x (.Vlong n)) ha rfl
      split
      · rename_i n₂
        have hx := is_longconst_sound prog sp e m le
          (.Eop (.Olongconst n₂) .Enil) x n₂ (by
            simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
        subst x
        refine ⟨.Vlong (I64.or n n₂),
          eval_longconst prog sp e m le (I64.or n n₂), ?_⟩
        simp only [Val.orl, I64.or]
        rw [BitVec.or_comm]
        exact .lessdef_refl _
      · rename_i n₂ t₂
        obtain ⟨values, hargs, hop⟩ := eval_op_inv prog sp e m le
          (.Oorlimm n₂) (.Econs t₂ .Enil) x ha
        cases hargs with
        | eval_Econs _ _ _ inner tailValues hinner htail =>
            cases htail
            change some (Val.orl inner (.Vlong n₂)) = some x at hop
            have hx : x = Val.orl inner (.Vlong n₂) :=
              (Option.some.inj hop).symm
            subst x
            let combined := Val.orl inner (.Vlong (I64.or n n₂))
            have hcombined : EvalExpr ge sp e m le
                (.Eop (.Oorlimm (I64.or n n₂)) (.Econs t₂ .Enil))
                combined := eval_op1 prog sp e m le
                  (.Oorlimm (I64.or n n₂)) t₂ inner combined hinner rfl
            refine ⟨combined, hcombined, ?_⟩
            rw [Val.orl_assoc]
            have hc : Val.orl (.Vlong n₂) (.Vlong n) =
                .Vlong (I64.or n n₂) := by
              simp only [Val.orl]
              exact congrArg Val.Vlong (BitVec.or_comm n₂ n)
            rw [hc]
            exact .lessdef_refl _
      · exact ⟨Val.orl x (.Vlong n), hdefault, .lessdef_refl _⟩

omit hf in
/-- Correctness of long disjunction, including rotate recognition. -/
theorem eval_orl :
    binary_constructor_sound prog sp e m SelectLong.orl Val.orl := by
  intro le a x b y ha hb
  simp only [SelectLong.orl, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  have hdefault : ∃ v, EvalExpr ge sp e m le
      (.Eop .Oorl (.Econs a (.Econs b .Enil))) v ∧
      Val.lessdef (Val.orl x y) v :=
    ⟨Val.orl x y,
      eval_op2 prog sp e m le .Oorl a b x y (Val.orl x y) ha hb rfl,
      .lessdef_refl _⟩
  split
  · rename_i e₁ e₂ n₁
    have hx := is_longconst_sound prog sp e m le
      (.Eop (.Olongconst n₁) .Enil) x n₁ (by
        simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
    subst x
    obtain ⟨v, hv, lv⟩ := eval_orlimm prog sp e m n₁ le b y hb
    rw [Val.orl_commut]
    exact ⟨v, hv, lv⟩
  · rename_i e₁ e₂ n₂ hnot
    have hy := is_longconst_sound prog sp e m le
      (.Eop (.Olongconst n₂) .Enil) y n₂ (by
        simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) hb
    subst y
    exact eval_orlimm prog sp e m n₂ le a x ha
  · rename_i e₁ e₂ left a₁ right a₂
    split <;> rename_i hopt
    · obtain ⟨hsum, hsame⟩ := Bool.and_eq_true_iff.mp hopt
      exact eval_orl_shift_ror prog sp e m le left right a₁ a₂ x y
        ha hb hsum hsame
    · exact hdefault
  · rename_i e₁ e₂ right a₂ left a₁
    split <;> rename_i hopt
    · obtain ⟨hsum, hsame⟩ := Bool.and_eq_true_iff.mp hopt
      obtain ⟨v, hv, lv⟩ := eval_orl_shift_ror prog sp e m le
        left right a₁ a₂ y x hb ha hsum hsame
      rw [Val.orl_commut]
      exact ⟨v, hv, lv⟩
    · exact hdefault
  · exact hdefault

omit hf in
/-- Correctness of immediate long exclusive disjunction. -/
theorem eval_xorlimm (n : Int64) :
    unary_constructor_sound prog sp e m (SelectLong.xorlimm n)
      (fun v => Val.xorl v (.Vlong n)) := by
  intro le a x ha
  simp only [SelectLong.xorlimm]
  split <;> rename_i hzero
  · have hn : n = I64.zero := I64.same_if_eq n I64.zero hzero
    subst n
    refine ⟨x, ha, ?_⟩
    cases x <;> simp only [Val.xorl] <;> try exact .lessdef_undef _
    case Vlong value =>
      change Val.lessdef (.Vlong (value ^^^ (0#64))) (.Vlong value)
      rw [BitVec.xor_zero]
      exact .lessdef_refl _
  · split <;> rename_i hone
    · have hn : n = I64.mone := I64.same_if_eq n I64.mone hone
      subst n
      simpa only [Val.notl_xorl] using
        (eval_notl prog sp e m (le := le) (a := a) (x := x) ha)
    · have hdefault : EvalExpr ge sp e m le
          (.Eop (.Oxorlimm n) (.Econs a .Enil))
          (Val.xorl x (.Vlong n)) :=
        eval_op1 prog sp e m le (.Oxorlimm n) a x
          (Val.xorl x (.Vlong n)) ha rfl
      split
      · rename_i n₂
        have hx := is_longconst_sound prog sp e m le
          (.Eop (.Olongconst n₂) .Enil) x n₂ (by
            simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
        subst x
        refine ⟨.Vlong (I64.xor n n₂),
          eval_longconst prog sp e m le (I64.xor n n₂), ?_⟩
        simp only [Val.xorl, I64.xor]
        rw [BitVec.xor_comm]
        exact .lessdef_refl _
      · rename_i n₂ t₂
        obtain ⟨values, hargs, hop⟩ := eval_op_inv prog sp e m le
          (.Oxorlimm n₂) (.Econs t₂ .Enil) x ha
        cases hargs with
        | eval_Econs _ _ _ inner tailValues hinner htail =>
            cases htail
            change some (Val.xorl inner (.Vlong n₂)) = some x at hop
            have hx : x = Val.xorl inner (.Vlong n₂) :=
              (Option.some.inj hop).symm
            subst x
            let combined := Val.xorl inner (.Vlong (I64.xor n n₂))
            have hcombined : EvalExpr ge sp e m le
                (.Eop (.Oxorlimm (I64.xor n n₂)) (.Econs t₂ .Enil))
                combined := eval_op1 prog sp e m le
                  (.Oxorlimm (I64.xor n n₂)) t₂ inner combined hinner rfl
            refine ⟨combined, hcombined, ?_⟩
            rw [Val.xorl_assoc]
            have hc : Val.xorl (.Vlong n₂) (.Vlong n) =
                .Vlong (I64.xor n n₂) := by
              simp only [Val.xorl]
              exact congrArg Val.Vlong (BitVec.xor_comm n₂ n)
            rw [hc]
            exact .lessdef_refl _
      · rename_i t₂
        obtain ⟨inner, hinner, hx⟩ :=
          eval_op1_inv prog sp e m le .Onotl t₂ x ha
        change some (Val.notl inner) = some x at hx
        have hx' := (Option.some.inj hx).symm
        subst x
        let result := Val.xorl inner (.Vlong (I64.not n))
        have hresult : EvalExpr ge sp e m le
            (.Eop (.Oxorlimm (I64.not n)) (.Econs t₂ .Enil)) result :=
          eval_op1 prog sp e m le (.Oxorlimm (I64.not n)) t₂ inner
            result hinner rfl
        refine ⟨result, hresult, ?_⟩
        cases inner with
        | Vlong value =>
            simp only [result, Val.notl, Val.xorl, I64.not, I64.xor]
            have hxor : value ^^^ I64.mone ^^^ n =
                value ^^^ (n ^^^ I64.mone) := by ac_rfl
            rw [hxor]
            exact .lessdef_refl _
        | _ => exact .lessdef_undef _
      · exact ⟨Val.xorl x (.Vlong n), hdefault, .lessdef_refl _⟩

omit hf in
/-- Correctness of long exclusive disjunction. -/
theorem eval_xorl :
    binary_constructor_sound prog sp e m SelectLong.xorl Val.xorl := by
  intro le a x b y ha hb
  simp only [SelectLong.xorl, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  have hdefault : EvalExpr ge sp e m le
      (.Eop .Oxorl (.Econs a (.Econs b .Enil))) (Val.xorl x y) :=
    eval_op2 prog sp e m le .Oxorl a b x y (Val.xorl x y) ha hb rfl
  split
  · rename_i e₁ e₂ n₁
    have hx := is_longconst_sound prog sp e m le
      (.Eop (.Olongconst n₁) .Enil) x n₁ (by
        simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
    subst x
    obtain ⟨v, hv, lv⟩ := eval_xorlimm prog sp e m n₁ le b y hb
    rw [Val.xorl_commut]
    exact ⟨v, hv, lv⟩
  · rename_i e₁ e₂ n₂ hnot
    have hy := is_longconst_sound prog sp e m le
      (.Eop (.Olongconst n₂) .Enil) y n₂ (by
        simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) hb
    subst y
    exact eval_xorlimm prog sp e m n₂ le a x ha
  · exact ⟨Val.xorl x y, hdefault, .lessdef_refl _⟩

/-- Correctness of immediate logical right shift. -/
theorem eval_shrluimm (n : Int32)
    (_hhelpers : SplitLongproof.helper_functions_declared prog hf) :
    unary_constructor_sound prog sp e m
      (fun a => SelectLong.shrluimm a n)
      (fun v => Val.shrlu v (.Vint n)) := by
  intro le a x ha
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
    · have hn := eval_intconst prog sp e m le n
      exact ⟨Val.shrlu x (.Vint n),
        eval_op2 prog sp e m le .Oshrlu a
          (.Eop (.Ointconst n) .Enil) x (.Vint n)
          (Val.shrlu x (.Vint n)) ha hn rfl,
        .lessdef_refl _⟩
    · have hdefault : EvalExpr ge sp e m le
          (.Eop (.Oshrluimm n) (.Econs a .Enil))
          (Val.shrlu x (.Vint n)) :=
        eval_op1 prog sp e m le (.Oshrluimm n) a x
          (Val.shrlu x (.Vint n)) ha rfl
      split
      · rename_i n₁
        have hx := is_longconst_sound prog sp e m le
          (.Eop (.Olongconst n₁) .Enil) x n₁ (by
            simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
        subst x
        have hlt : I32.ltu n I64.iwordsize' = true := by
          cases h : I32.ltu n I64.iwordsize' <;> simp_all
        refine ⟨.Vlong (I64.shru' n₁ n),
          eval_longconst prog sp e m le (I64.shru' n₁ n), ?_⟩
        simp only [Val.shrlu, hlt, if_true]
        exact .lessdef_refl _
      · rename_i n₁ t₁
        split <;> rename_i hsum
        · obtain ⟨values, hargs, hop⟩ := eval_op_inv prog sp e m le
            (.Oshrluimm n₁) (.Econs t₁ .Enil) x ha
          cases hargs with
          | eval_Econs _ _ _ inner tailValues hinner htail =>
              cases htail
              change some (Val.shrlu inner (.Vint n₁)) = some x at hop
              have hx : x = Val.shrlu inner (.Vint n₁) :=
                (Option.some.inj hop).symm
              subst x
              let combined := Val.shrlu inner (.Vint (I32.add n n₁))
              have hcombined : EvalExpr ge sp e m le
                  (.Eop (.Oshrluimm (I32.add n n₁)) (.Econs t₁ .Enil))
                  combined := eval_op1 prog sp e m le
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

/-- Correctness of immediate arithmetic right shift. -/
theorem eval_shrlimm (n : Int32)
    (_hhelpers : SplitLongproof.helper_functions_declared prog hf) :
    unary_constructor_sound prog sp e m
      (fun a => SelectLong.shrlimm a n)
      (fun v => Val.shrl v (.Vint n)) := by
  intro le a x ha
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
    · have hn := eval_intconst prog sp e m le n
      exact ⟨Val.shrl x (.Vint n),
        eval_op2 prog sp e m le .Oshrl a
          (.Eop (.Ointconst n) .Enil) x (.Vint n)
          (Val.shrl x (.Vint n)) ha hn rfl,
        .lessdef_refl _⟩
    · have hdefault : EvalExpr ge sp e m le
          (.Eop (.Oshrlimm n) (.Econs a .Enil))
          (Val.shrl x (.Vint n)) :=
        eval_op1 prog sp e m le (.Oshrlimm n) a x
          (Val.shrl x (.Vint n)) ha rfl
      split
      · rename_i n₁
        have hx := is_longconst_sound prog sp e m le
          (.Eop (.Olongconst n₁) .Enil) x n₁ (by
            simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
        subst x
        have hlt : I32.ltu n I64.iwordsize' = true := by
          cases h : I32.ltu n I64.iwordsize' <;> simp_all
        refine ⟨.Vlong (I64.shr' n₁ n),
          eval_longconst prog sp e m le (I64.shr' n₁ n), ?_⟩
        simp only [Val.shrl, hlt, if_true]
        exact .lessdef_refl _
      · rename_i n₁ t₁
        split <;> rename_i hsum
        · obtain ⟨values, hargs, hop⟩ := eval_op_inv prog sp e m le
            (.Oshrlimm n₁) (.Econs t₁ .Enil) x ha
          cases hargs with
          | eval_Econs _ _ _ inner tailValues hinner htail =>
              cases htail
              change some (Val.shrl inner (.Vint n₁)) = some x at hop
              have hx : x = Val.shrl inner (.Vint n₁) :=
                (Option.some.inj hop).symm
              subst x
              let combined := Val.shrl inner (.Vint (I32.add n n₁))
              have hcombined : EvalExpr ge sp e m le
                  (.Eop (.Oshrlimm (I32.add n n₁)) (.Econs t₁ .Enil))
                  combined := eval_op1 prog sp e m le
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

omit hf in
private theorem eval_oleal1_inv (le : Letenv) (addr : Addressing)
    (a : Expr) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Oleal addr) (.Econs a .Enil)) x) :
    ∃ v, EvalExpr ge sp e m le a v ∧
      eval_addressing64 ge sp addr [v] = some x := by
  obtain ⟨values, hargs, hop⟩ := eval_op_inv prog sp e m le
    (.Oleal addr) (.Econs a .Enil) x ha
  cases hargs with
  | eval_Econs _ _ _ v tailValues hv htail =>
      cases htail
      exact ⟨v, hv, hop⟩

/-- Correctness of immediate left shift. -/
theorem eval_shllimm (n : Int32)
    (_hhelpers : SplitLongproof.helper_functions_declared prog hf) :
    unary_constructor_sound prog sp e m
      (fun a => SelectLong.shllimm a n)
      (fun v => Val.shll v (.Vint n)) := by
  intro le a x ha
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
    · have hn := eval_intconst prog sp e m le n
      exact ⟨Val.shll x (.Vint n),
        eval_op2 prog sp e m le .Oshll a
          (.Eop (.Ointconst n) .Enil) x (.Vint n)
          (Val.shll x (.Vint n)) ha hn rfl,
        .lessdef_refl _⟩
    · have hdefault : EvalExpr ge sp e m le
          (.Eop (.Oshllimm n) (.Econs a .Enil))
          (Val.shll x (.Vint n)) :=
        eval_op1 prog sp e m le (.Oshllimm n) a x
          (Val.shll x (.Vint n)) ha rfl
      split
      · rename_i n₁
        have hx := is_longconst_sound prog sp e m le
          (.Eop (.Olongconst n₁) .Enil) x n₁ (by
            simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
        subst x
        have hlt : I32.ltu n I64.iwordsize' = true := by
          cases h : I32.ltu n I64.iwordsize' <;> simp_all
        refine ⟨.Vlong (I64.shl' n₁ n),
          eval_longconst prog sp e m le (I64.shl' n₁ n), ?_⟩
        simp only [Val.shll, hlt, if_true]
        exact .lessdef_refl _
      · rename_i n₁ t₁
        split <;> rename_i hsum
        · obtain ⟨values, hargs, hop⟩ := eval_op_inv prog sp e m le
            (.Oshllimm n₁) (.Econs t₁ .Enil) x ha
          cases hargs with
          | eval_Econs _ _ _ inner tailValues hinner htail =>
              cases htail
              change some (Val.shll inner (.Vint n₁)) = some x at hop
              have hx : x = Val.shll inner (.Vint n₁) :=
                (Option.some.inj hop).symm
              subst x
              let combined := Val.shll inner (.Vint (I32.add n n₁))
              have hcombined : EvalExpr ge sp e m le
                  (.Eop (.Oshllimm (I32.add n n₁)) (.Econs t₁ .Enil))
                  combined := eval_op1 prog sp e m le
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
        · obtain ⟨inner, hinner, hx⟩ := eval_oleal1_inv prog sp e m le
            (.Aindexed n₁) t₁ x ha
          change some (Val.addl inner (.Vlong (I64.repr n₁))) = some x at hx
          have hx' := (Option.some.inj hx).symm
          subst x
          let scale := I64.shl' I64.one n
          let offset := I64.shl' (I64.repr n₁) n
          let result := Val.addl (Val.mull inner (.Vlong scale)) (.Vlong offset)
          have hresult : EvalExpr ge sp e m le
              (.Eop (.Oleal (.Ascaled (I64.unsigned scale) (I64.unsigned offset)))
                (.Econs t₁ .Enil)) result := by
            apply eval_op1 prog sp e m le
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
          have hresult : EvalExpr ge sp e m le
              (.Eop (.Oleal (.Ascaled (I64.unsigned scale) 0))
                (.Econs a .Enil)) result := by
            apply eval_op1 prog sp e m le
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

/-- Correctness of a variable left shift. -/
theorem eval_shll
    (hhelpers : SplitLongproof.helper_functions_declared prog hf) :
    binary_constructor_sound prog sp e m SelectLong.shll Val.shll := by
  intro le a x b y ha hb
  simp only [SelectLong.shll, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  cases hc : SplitLong.is_intconst b with
  | none =>
      exact ⟨Val.shll x y,
        eval_op2 prog sp e m le .Oshll a b x y (Val.shll x y) ha hb rfl,
        .lessdef_refl _⟩
  | some n =>
      have hy := SplitLongproof.is_intconst_sound prog sp e m le b y n hc hb
      subst y
      exact eval_shllimm prog sp e m n hhelpers le a x ha

/-- Correctness of a variable logical right shift. -/
theorem eval_shrlu
    (hhelpers : SplitLongproof.helper_functions_declared prog hf) :
    binary_constructor_sound prog sp e m SelectLong.shrlu Val.shrlu := by
  intro le a x b y ha hb
  simp only [SelectLong.shrlu, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  cases hc : SplitLong.is_intconst b with
  | none =>
      exact ⟨Val.shrlu x y,
        eval_op2 prog sp e m le .Oshrlu a b x y (Val.shrlu x y) ha hb rfl,
        .lessdef_refl _⟩
  | some n =>
      have hy := SplitLongproof.is_intconst_sound prog sp e m le b y n hc hb
      subst y
      exact eval_shrluimm prog sp e m n hhelpers le a x ha

/-- Correctness of a variable arithmetic right shift. -/
theorem eval_shrl
    (hhelpers : SplitLongproof.helper_functions_declared prog hf) :
    binary_constructor_sound prog sp e m SelectLong.shrl Val.shrl := by
  intro le a x b y ha hb
  simp only [SelectLong.shrl, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  cases hc : SplitLong.is_intconst b with
  | none =>
      exact ⟨Val.shrl x y,
        eval_op2 prog sp e m le .Oshrl a b x y (Val.shrl x y) ha hb rfl,
        .lessdef_refl _⟩
  | some n =>
      have hy := SplitLongproof.is_intconst_sound prog sp e m le b y n hc hb
      subst y
      exact eval_shrlimm prog sp e m n hhelpers le a x ha

omit hf in
/-- Correctness of long negation. -/
theorem eval_negl :
    unary_constructor_sound prog sp e m SelectLong.negl Val.negl := by
  intro le a x ha
  simp only [SelectLong.negl, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  cases hc : SelectLong.is_longconst a with
  | none =>
      exact ⟨Val.negl x,
        eval_op1 prog sp e m le .Onegl a x (Val.negl x) ha rfl,
        .lessdef_refl _⟩
  | some n =>
      have hx := is_longconst_sound prog sp e m le a x n hc ha
      subst x
      exact ⟨.Vlong (I64.neg n),
        eval_longconst prog sp e m le (I64.neg n), .lessdef_refl _⟩

omit hf in
/-- Correctness of adding an immediate long. -/
theorem eval_addlimm (n : Int64) :
    unary_constructor_sound prog sp e m (SelectLong.addlimm n)
      (fun v => Val.addl v (.Vlong n)) := by
  intro le a x ha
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
        simp only [Val.addl, Archi.ptr64, if_true, POfs.of_int64_eq]
        change Val.lessdef (.Vptr b (POfs.add ofs POfs.zero)) (.Vptr b ofs)
        rw [POfs.add_zero]
        exact .lessdef_refl _
    | Vundef => exact .lessdef_undef _
    | Vint value => exact .lessdef_undef _
    | Vfloat value => exact .lessdef_undef _
    | Vsingle value => exact .lessdef_undef _
  · split
    · rename_i n₂
      have hx := is_longconst_sound prog sp e m le
        (.Eop (.Olongconst n₂) .Enil) x n₂ (by
          simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
      subst x
      refine ⟨.Vlong (I64.add n n₂),
        eval_longconst prog sp e m le (I64.add n n₂), ?_⟩
      simp only [Val.addl, I64.add]
      rw [BitVec.add_comm]
      exact .lessdef_refl _
    · rename_i addr args
      obtain ⟨values, hargs, hop⟩ := eval_op_inv prog sp e m le
        (.Oleal addr) args x ha
      change eval_addressing64 ge sp addr values = some x at hop
      have hoff := eval_offset_addressing_total_64 ge sp addr values
        (I64.signed n) x hop
      rw [I64.repr_signed] at hoff
      refine ⟨Val.addl x (.Vlong n), ?_, .lessdef_refl _⟩
      exact .eval_Eop le (.Oleal (offset_addressing_total addr (I64.signed n)))
        args values (Val.addl x (.Vlong n)) hargs hoff
    · refine ⟨Val.addl x (.Vlong n), ?_, .lessdef_refl _⟩
      apply eval_op1 prog sp e m le (.Oleal (.Aindexed (I64.signed n)))
        a x (Val.addl x (.Vlong n)) ha
      change some (Val.addl x (.Vlong (I64.repr (I64.signed n)))) =
        some (Val.addl x (.Vlong n))
      rw [I64.repr_signed]

omit [ExternalCalls] hf in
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
      simp only [Val.addl, Archi.ptr64, if_true, POfs.of_int64_eq]
      change Val.lessdef (.Vptr b ofs) (.Vptr b (POfs.add ofs POfs.zero))
      rw [POfs.add_zero]
      exact .lessdef_refl _
  | Vundef => exact .lessdef_undef _
  | Vint n => cases x <;> cases y <;> simp [Val.addl, Archi.ptr64] at _hv
  | Vfloat f => cases x <;> cases y <;> simp [Val.addl, Archi.ptr64] at _hv
  | Vsingle f => cases x <;> cases y <;> simp [Val.addl, Archi.ptr64] at _hv

omit hf in
/-- Correctness of long addition. -/
theorem eval_addl :
    binary_constructor_sound prog sp e m SelectLong.addl Val.addl := by
  intro le a x b y ha hb
  simp only [SelectLong.addl, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  let fallback := Val.addl (Val.addl x y) (.Vlong (I64.repr 0))
  have hfallback : EvalExpr ge sp e m le
      (.Eop (.Oleal (.Aindexed2 0)) (.Econs a (.Econs b .Enil))) fallback :=
    eval_op2 prog sp e m le (.Oleal (.Aindexed2 0)) a b x y fallback ha hb rfl
  split
  · rename_i e₁ e₂ n₁
    have hx := is_longconst_sound prog sp e m le
      (.Eop (.Olongconst n₁) .Enil) x n₁ (by
        simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
    subst x
    obtain ⟨v, hv, lv⟩ := eval_addlimm prog sp e m n₁ le b y hb
    rw [Val.addl_commut]
    exact ⟨v, hv, lv⟩
  · rename_i e₁ e₂ n₂ hnot
    have hy := is_longconst_sound prog sp e m le
      (.Eop (.Olongconst n₂) .Enil) y n₂ (by
        simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) hb
    subst y
    exact eval_addlimm prog sp e m n₂ le a x ha
  · rename_i e₁ e₂ n₁ t₁ n₂ t₂
    obtain ⟨v₁, ht₁, hx⟩ := eval_oleal1_inv prog sp e m le
      (.Aindexed n₁) t₁ x ha
    obtain ⟨v₂, ht₂, hy⟩ := eval_oleal1_inv prog sp e m le
      (.Aindexed n₂) t₂ y hb
    change some (Val.addl v₁ (.Vlong (I64.repr n₁))) = some x at hx
    change some (Val.addl v₂ (.Vlong (I64.repr n₂))) = some y at hy
    have hx' := (Option.some.inj hx).symm
    have hy' := (Option.some.inj hy).symm
    subst x
    subst y
    let result := Val.addl (Val.addl v₁ v₂) (.Vlong (I64.repr (n₁ + n₂)))
    refine ⟨result,
      eval_op2 prog sp e m le (.Oleal (.Aindexed2 (n₁ + n₂)))
        t₁ t₂ v₁ v₂ result ht₁ ht₂ rfl, ?_⟩
    have hrepr : I64.repr (n₁ + n₂) =
        I64.add (I64.repr n₁) (I64.repr n₂) := by
      unfold I64.repr I64.add
      exact BitVec.ofInt_add (n := 64) n₁ n₂
    dsimp only [result]
    rw [hrepr, Val.addl_permut_4]
    exact .lessdef_refl _
  · rename_i e₁ e₂ n₁ t₁ scale n₂ t₂
    obtain ⟨v₁, ht₁, hx⟩ := eval_oleal1_inv prog sp e m le
      (.Aindexed n₁) t₁ x ha
    obtain ⟨v₂, ht₂, hy⟩ := eval_oleal1_inv prog sp e m le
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
      eval_op2 prog sp e m le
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
    obtain ⟨v₁, ht₁, hx⟩ := eval_oleal1_inv prog sp e m le
      (.Ascaled scale n₁) t₁ x ha
    obtain ⟨v₂, ht₂, hy⟩ := eval_oleal1_inv prog sp e m le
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
      eval_op2 prog sp e m le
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
    obtain ⟨v₁, ht₁, hx⟩ := eval_oleal1_inv prog sp e m le
      (.Ascaled scale n) t₁ x ha
    change some (Val.addl (Val.mull v₁ (.Vlong (I64.repr scale)))
      (.Vlong (I64.repr n))) = some x at hx
    have hx' := (Option.some.inj hx).symm
    subst x
    let result := Val.addl y
      (Val.addl (Val.mull v₁ (.Vlong (I64.repr scale)))
        (.Vlong (I64.repr n)))
    refine ⟨result,
      eval_op2 prog sp e m le (.Oleal (.Aindexed2scaled scale n))
        b t₁ y v₁ result hb ht₁ rfl, ?_⟩
    dsimp only [result]
    rw [Val.addl_commut]
    exact .lessdef_refl _
  · rename_i e₁ e₂ scale n t₂ hnotConst hnotIndex hnotScaled
    obtain ⟨v₂, ht₂, hy⟩ := eval_oleal1_inv prog sp e m le
      (.Ascaled scale n) t₂ y hb
    change some (Val.addl (Val.mull v₂ (.Vlong (I64.repr scale)))
      (.Vlong (I64.repr n))) = some y at hy
    have hy' := (Option.some.inj hy).symm
    subst y
    let result := Val.addl x
      (Val.addl (Val.mull v₂ (.Vlong (I64.repr scale)))
        (.Vlong (I64.repr n)))
    exact ⟨result,
      eval_op2 prog sp e m le (.Oleal (.Aindexed2scaled scale n))
        a t₂ x v₂ result ha ht₂ rfl, .lessdef_refl _⟩
  · rename_i e₁ e₂ n t₁ hnotConst hnotIndex hnotScaled
    obtain ⟨v₁, ht₁, hx⟩ := eval_oleal1_inv prog sp e m le
      (.Aindexed n) t₁ x ha
    change some (Val.addl v₁ (.Vlong (I64.repr n))) = some x at hx
    have hx' := (Option.some.inj hx).symm
    subst x
    let result := Val.addl (Val.addl v₁ y) (.Vlong (I64.repr n))
    refine ⟨result,
      eval_op2 prog sp e m le (.Oleal (.Aindexed2 n))
        t₁ b v₁ y result ht₁ hb rfl, ?_⟩
    dsimp only [result]
    rw [Val.addl_assoc, Val.addl_commut (.Vlong (I64.repr n)) y,
      ← Val.addl_assoc]
    exact .lessdef_refl _
  · rename_i e₁ e₂ n t₂ hnotConst hnotIndex hnotScaled
    obtain ⟨v₂, ht₂, hy⟩ := eval_oleal1_inv prog sp e m le
      (.Aindexed n) t₂ y hb
    change some (Val.addl v₂ (.Vlong (I64.repr n))) = some y at hy
    have hy' := (Option.some.inj hy).symm
    subst y
    let result := Val.addl (Val.addl x v₂) (.Vlong (I64.repr n))
    refine ⟨result,
      eval_op2 prog sp e m le (.Oleal (.Aindexed2 n))
        a t₂ x v₂ result ha ht₂ rfl, ?_⟩
    dsimp only [result]
    rw [Val.addl_assoc]
    exact .lessdef_refl _
  all_goals try exact ⟨fallback, hfallback, addl_zero_lessdef x y⟩

omit hf in
/-- Correctness of long subtraction. -/
theorem eval_subl :
    binary_constructor_sound prog sp e m SelectLong.subl Val.subl := by
  intro le a x b y ha hb
  simp only [SelectLong.subl, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  split
  · rename_i t₁ n₂
    have hy := is_longconst_sound prog sp e m le
      (.Eop (.Olongconst n₂) .Enil) y n₂ (by
        simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) hb
    subst y
    simpa only [Val.subl_addl_opp] using
      (eval_addlimm prog sp e m (I64.neg n₂) le a x ha)
  · rename_i n₁ t₁ n₂ t₂
    obtain ⟨v₁, ht₁, hx⟩ := eval_oleal1_inv prog sp e m le
      (.Aindexed n₁) t₁ x ha
    obtain ⟨v₂, ht₂, hy⟩ := eval_oleal1_inv prog sp e m le
      (.Aindexed n₂) t₂ y hb
    change some (Val.addl v₁ (.Vlong (I64.repr n₁))) = some x at hx
    change some (Val.addl v₂ (.Vlong (I64.repr n₂))) = some y at hy
    have hx' := (Option.some.inj hx).symm
    have hy' := (Option.some.inj hy).symm
    subst x
    subst y
    have hcore : EvalExpr ge sp e m le
        (.Eop .Osubl (.Econs t₁ (.Econs t₂ .Enil))) (Val.subl v₁ v₂) :=
      eval_op2 prog sp e m le .Osubl t₁ t₂ v₁ v₂
        (Val.subl v₁ v₂) ht₁ ht₂ rfl
    obtain ⟨result, hresult, lresult⟩ :=
      eval_addlimm prog sp e m (I64.repr (n₁ - n₂)) le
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
    obtain ⟨v₁, ht₁, hx⟩ := eval_oleal1_inv prog sp e m le
      (.Aindexed n₁) t₁ x ha
    change some (Val.addl v₁ (.Vlong (I64.repr n₁))) = some x at hx
    have hx' := (Option.some.inj hx).symm
    subst x
    have hcore : EvalExpr ge sp e m le
        (.Eop .Osubl (.Econs t₁ (.Econs b .Enil))) (Val.subl v₁ y) :=
      eval_op2 prog sp e m le .Osubl t₁ b v₁ y (Val.subl v₁ y) ht₁ hb rfl
    obtain ⟨result, hresult, lresult⟩ :=
      eval_addlimm prog sp e m (I64.repr n₁) le
        (.Eop .Osubl (.Econs t₁ (.Econs b .Enil))) (Val.subl v₁ y) hcore
    rw [Val.subl_addl_l]
    exact ⟨result, hresult, lresult⟩
  · rename_i e₁ e₂ t₁ n₂ t₂ hnot
    obtain ⟨v₂, ht₂, hy⟩ := eval_oleal1_inv prog sp e m le
      (.Aindexed n₂) t₂ y hb
    change some (Val.addl v₂ (.Vlong (I64.repr n₂))) = some y at hy
    have hy' := (Option.some.inj hy).symm
    subst y
    have hcore : EvalExpr ge sp e m le
        (.Eop .Osubl (.Econs a (.Econs t₂ .Enil))) (Val.subl x v₂) :=
      eval_op2 prog sp e m le .Osubl a t₂ x v₂ (Val.subl x v₂) ha ht₂ rfl
    obtain ⟨result, hresult, lresult⟩ :=
      eval_addlimm prog sp e m (I64.repr (-n₂)) le
        (.Eop .Osubl (.Econs a (.Econs t₂ .Enil))) (Val.subl x v₂) hcore
    have hrepr : I64.repr (-n₂) = I64.neg (I64.repr n₂) := by
      exact (I64.neg_repr n₂).symm
    rw [Val.subl_addl_r, ← hrepr]
    exact ⟨result, hresult, lresult⟩
  · exact ⟨Val.subl x y,
      eval_op2 prog sp e m le .Osubl a b x y (Val.subl x y) ha hb rfl,
      .lessdef_refl _⟩

omit [ExternalCalls] hf in
private def one_bits64 (n : Int64) : List Int32 :=
  ((List.range I64.wordsize).filter fun bit => I64.testbit n bit).map
    fun (bit : Nat) => I32.repr (bit : Int)

omit [ExternalCalls] hf in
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

omit [ExternalCalls] hf in
private theorem one_bits64_decomp (n : Int64) :
    (one_bits64 n).foldr
      (fun i acc => I64.add (I64.shl' I64.one i) acc) I64.zero = n := by
  rw [one_bits64, List.foldr_map, List.foldr_filter]
  simp only [I64.wordsize, List.range, List.range.loop, List.foldr_cons,
    List.foldr_nil]
  simp only [I64.testbit, I64.add, I64.shl', I64.shl, I64.one, I64.zero,
    I64.repr, I32.repr, I32.unsigned]
  bv_decide

omit [ExternalCalls] hf in
private theorem val_mull_shl_one (x : Val) (i : Int32)
    (hi : I32.ltu i I64.iwordsize' = true) :
    Val.mull x (.Vlong (I64.shl' I64.one i)) = Val.shll x (.Vint i) := by
  cases x with
  | Vlong value =>
      simp only [Val.mull, Val.shll, hi, if_true]
      exact congrArg Val.Vlong (I64.shl'_mul value i).symm
  | _ => rfl

/-- Correctness of the base immediate long multiplication constructor. -/
theorem eval_mullimm_base (n : Int64)
    (hhelpers : SplitLongproof.helper_functions_declared prog hf) :
    unary_constructor_sound prog sp e m (SelectLong.mullimm_base n)
      (fun v => Val.mull v (.Vlong n)) := by
  intro le a x ha
  unfold SelectLong.mullimm_base
  change ∃ v, EvalExpr ge sp e m le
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
        eval_op1 prog sp e m le (.Omullimm n) a x
          (Val.mull x (.Vlong n)) ha rfl, .lessdef_refl _⟩
  | cons i rest =>
      cases rest with
      | nil =>
          have hi := one_bits64_range n i (by simp [hbits])
          have hdecomp := one_bits64_decomp n
          rw [hbits] at hdecomp
          simp only [List.foldr_cons, List.foldr_nil, I64.add_zero] at hdecomp
          obtain ⟨v, hv, lv⟩ :=
            eval_shllimm prog sp e m i hhelpers le a x ha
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
              have hlet : EvalExpr ge sp e m (x :: le) (.Eletvar 0) x :=
                .eval_Eletvar _ 0 _ rfl
              obtain ⟨v₁, hv₁, lv₁⟩ :=
                eval_shllimm prog sp e m i hhelpers
                  (x :: le) (.Eletvar 0) x hlet
              obtain ⟨v₂, hv₂, lv₂⟩ :=
                eval_shllimm prog sp e m j hhelpers
                  (x :: le) (.Eletvar 0) x hlet
              obtain ⟨v₃, hv₃, lv₃⟩ := eval_addl prog sp e m (x :: le)
                (SelectLong.shllimm (.Eletvar 0) i) v₁
                (SelectLong.shllimm (.Eletvar 0) j) v₂ hv₁ hv₂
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
                eval_op1 prog sp e m le (.Omullimm n) a x
                  (Val.mull x (.Vlong n)) ha rfl, .lessdef_refl _⟩

/-- Correctness of immediate long multiplication. -/
theorem eval_mullimm (n : Int64)
    (hhelpers : SplitLongproof.helper_functions_declared prog hf) :
    unary_constructor_sound prog sp e m (SelectLong.mullimm n)
      (fun v => Val.mull v (.Vlong n)) := by
  intro le a x ha
  simp only [SelectLong.mullimm, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  split <;> rename_i hzero
  · have hn : n = I64.zero := I64.same_if_eq n I64.zero hzero
    subst n
    refine ⟨.Vlong I64.zero, eval_longconst prog sp e m le I64.zero, ?_⟩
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
        have hx := is_longconst_sound prog sp e m le
          (.Eop (.Olongconst n₂) .Enil) x n₂ (by
            simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
        subst x
        refine ⟨.Vlong (I64.mul n n₂),
          eval_longconst prog sp e m le (I64.mul n n₂), ?_⟩
        simp only [Val.mull, I64.mul]
        rw [BitVec.mul_comm]
        exact .lessdef_refl _
      · rename_i n₂ t₂
        obtain ⟨inner, hinner, hx⟩ := eval_oleal1_inv prog sp e m le
          (.Aindexed n₂) t₂ x ha
        change some (Val.addl inner (.Vlong (I64.repr n₂))) = some x at hx
        have hx' := (Option.some.inj hx).symm
        subst x
        obtain ⟨product, hproduct, lproduct⟩ :=
          eval_mullimm_base prog sp e m n hhelpers le t₂ inner hinner
        let offset := I64.mul n (I64.repr n₂)
        obtain ⟨result, hresult, lresult⟩ :=
          eval_addlimm prog sp e m offset le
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
      · exact eval_mullimm_base prog sp e m n hhelpers le a x ha

/-- Correctness of long multiplication. -/
theorem eval_mull
    (hhelpers : SplitLongproof.helper_functions_declared prog hf) :
    binary_constructor_sound prog sp e m SelectLong.mull Val.mull := by
  intro le a x b y ha hb
  simp only [SelectLong.mull, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false]
  split
  · rename_i e₁ e₂ n₁
    have hx := is_longconst_sound prog sp e m le
      (.Eop (.Olongconst n₁) .Enil) x n₁ (by
        simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) ha
    subst x
    obtain ⟨v, hv, lv⟩ := eval_mullimm prog sp e m n₁ hhelpers le b y hb
    rw [Val.mull_commut]
    exact ⟨v, hv, lv⟩
  · rename_i e₁ e₂ n₂ hnot
    have hy := is_longconst_sound prog sp e m le
      (.Eop (.Olongconst n₂) .Enil) y n₂ (by
        simp [SelectLong.is_longconst, Archi.splitlong, Archi.ptr64]) hb
    subst y
    exact eval_mullimm prog sp e m n₂ hhelpers le a x ha
  · exact ⟨Val.mull x y,
      eval_op2 prog sp e m le .Omull a b x y (Val.mull x y) ha hb rfl,
      .lessdef_refl _⟩

/-- Correctness of unsigned high-half multiplication by a constant. -/
theorem eval_mullhu (n : Int64)
    (_hhelpers : SplitLongproof.helper_functions_declared prog hf) :
    unary_constructor_sound prog sp e m (fun a => SelectLong.mullhu a n)
      (fun v => Val.mullhu v (.Vlong n)) := by
  intro le a x ha
  refine ⟨Val.mullhu x (.Vlong n), ?_, .lessdef_refl _⟩
  simpa only [SelectLong.mullhu, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false, SelectLong.longconst] using
    (eval_op2 prog sp e m le .Omullhu a
      (.Eop (.Olongconst n) .Enil) x (.Vlong n)
      (Val.mullhu x (.Vlong n)) ha (eval_longconst prog sp e m le n) rfl)

/-- Correctness of signed high-half multiplication by a constant. -/
theorem eval_mullhs (n : Int64)
    (_hhelpers : SplitLongproof.helper_functions_declared prog hf) :
    unary_constructor_sound prog sp e m (fun a => SelectLong.mullhs a n)
      (fun v => Val.mullhs v (.Vlong n)) := by
  intro le a x ha
  refine ⟨Val.mullhs x (.Vlong n), ?_, .lessdef_refl _⟩
  simpa only [SelectLong.mullhs, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false, SelectLong.longconst] using
    (eval_op2 prog sp e m le .Omullhs a
      (.Eop (.Olongconst n) .Enil) x (.Vlong n)
      (Val.mullhs x (.Vlong n)) ha (eval_longconst prog sp e m le n) rfl)

/-- Correctness of immediate rounded signed right shift. -/
theorem eval_shrxlimm (le : Letenv) (a : Expr) (n : Int32) (x z : Val)
    (ha : EvalExpr ge sp e m le a x)
    (hshift : Val.shrxl x (.Vint n) = some z)
    (_hhelpers : SplitLongproof.helper_functions_declared prog hf) :
    ∃ v, EvalExpr ge sp e m le (SelectLong.shrxlimm a n) v ∧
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
      eval_op1 prog sp e m le (.Oshrxlimm n) a x z ha hshift,
      .lessdef_refl _⟩

/-- Correctness of the signed long division base constructor. -/
theorem eval_divls_base
    (_hhelpers : SplitLongproof.helper_functions_declared prog hf) :
    partial_binary_constructor_sound prog sp e m
      SelectLong.divls_base Val.divls := by
  intro le a x b y z ha hb hdiv
  refine ⟨z, ?_, .lessdef_refl _⟩
  simpa only [SelectLong.divls_base, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false] using
    (eval_op2 prog sp e m le .Odivl a b x y z ha hb hdiv)

/-- Correctness of the signed long remainder base constructor. -/
theorem eval_modls_base
    (_hhelpers : SplitLongproof.helper_functions_declared prog hf) :
    partial_binary_constructor_sound prog sp e m
      SelectLong.modls_base Val.modls := by
  intro le a x b y z ha hb hmod
  refine ⟨z, ?_, .lessdef_refl _⟩
  simpa only [SelectLong.modls_base, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false] using
    (eval_op2 prog sp e m le .Omodl a b x y z ha hb hmod)

/-- Correctness of the unsigned long division base constructor. -/
theorem eval_divlu_base
    (_hhelpers : SplitLongproof.helper_functions_declared prog hf) :
    partial_binary_constructor_sound prog sp e m
      SelectLong.divlu_base Val.divlu := by
  intro le a x b y z ha hb hdiv
  refine ⟨z, ?_, .lessdef_refl _⟩
  simpa only [SelectLong.divlu_base, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false] using
    (eval_op2 prog sp e m le .Odivlu a b x y z ha hb hdiv)

/-- Correctness of the unsigned long remainder base constructor. -/
theorem eval_modlu_base
    (_hhelpers : SplitLongproof.helper_functions_declared prog hf) :
    partial_binary_constructor_sound prog sp e m
      SelectLong.modlu_base Val.modlu := by
  intro le a x b y z ha hb hmod
  refine ⟨z, ?_, .lessdef_refl _⟩
  simpa only [SelectLong.modlu_base, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false] using
    (eval_op2 prog sp e m le .Omodlu a b x y z ha hb hmod)

omit hf in
/-- Correctness of unsigned long comparison. -/
theorem eval_cmplu (c : Comparison) (le : Letenv)
    (a : Expr) (x : Val) (b : Expr) (y v : Val)
    (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le b y)
    (hcmp : Val.cmplu (Mem.valid_pointer m) c x y = some v) :
    EvalExpr ge sp e m le (SelectLong.cmplu c a b) v := by
  simp only [Val.cmplu] at hcmp
  cases hc : Val.cmplu_bool (Mem.valid_pointer m) c x y with
  | none => simp [hc] at hcmp
  | some result =>
      simp only [hc, Option.map_some, Option.some.injEq] at hcmp
      subst v
      simp only [SelectLong.cmplu, Archi.splitlong, Archi.ptr64,
        Bool.not_true, Bool.false_eq_true, if_false]
      cases hca : SelectLong.is_longconst a with
      | some n₁ =>
          have hx := is_longconst_sound prog sp e m le a x n₁ hca ha
          subst x
          cases hcb : SelectLong.is_longconst b with
          | some n₂ =>
              have hy := is_longconst_sound prog sp e m le b y n₂ hcb hb
              subst y
              simp only [Val.cmplu_bool] at hc
              have hr : I64.cmpu c n₁ n₂ = result := Option.some.inj hc
              rw [← hr]
              cases hresult : I64.cmpu c n₁ n₂
              · simpa only [hresult, Bool.false_eq_true, if_false,
                  Val.of_bool, Vtrue, Vfalse] using
                  (eval_intconst prog sp e m le I32.zero)
              · simpa only [hresult, if_true, Val.of_bool, Vtrue, Vfalse] using
                  (eval_intconst prog sp e m le I32.one)
          | none =>
              have hop : eval_operation ge sp
                  (.Ocmp (.Ccompluimm (swapComparison c) n₁)) [y] m =
                  some (Val.of_bool result) := by
                change some (Val.of_optbool
                  (Val.cmplu_bool (Mem.valid_pointer m) (swapComparison c)
                    y (.Vlong n₁))) = some (Val.of_bool result)
                rw [Val.swap_cmplu_bool, hc]
                cases result <;> rfl
              exact eval_op1 prog sp e m le
                (.Ocmp (.Ccompluimm (swapComparison c) n₁)) b y
                (Val.of_bool result) hb hop
      | none =>
          cases hcb : SelectLong.is_longconst b with
          | some n₂ =>
              have hy := is_longconst_sound prog sp e m le b y n₂ hcb hb
              subst y
              have hop : eval_operation ge sp
                  (.Ocmp (.Ccompluimm c n₂)) [x] m =
                  some (Val.of_bool result) := by
                change some (Val.of_optbool
                  (Val.cmplu_bool (Mem.valid_pointer m) c x (.Vlong n₂))) =
                    some (Val.of_bool result)
                rw [hc]
                cases result <;> rfl
              exact eval_op1 prog sp e m le
                (.Ocmp (.Ccompluimm c n₂)) a x (Val.of_bool result) ha hop
          | none =>
              have hop : eval_operation ge sp (.Ocmp (.Ccomplu c)) [x, y] m =
                  some (Val.of_bool result) := by
                change some (Val.of_optbool
                  (Val.cmplu_bool (Mem.valid_pointer m) c x y)) =
                    some (Val.of_bool result)
                rw [hc]
                cases result <;> rfl
              exact eval_op2 prog sp e m le (.Ocmp (.Ccomplu c))
                a b x y (Val.of_bool result) ha hb hop

omit hf in
/-- Correctness of signed long comparison. -/
theorem eval_cmpl (c : Comparison) (le : Letenv)
    (a : Expr) (x : Val) (b : Expr) (y v : Val)
    (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le b y)
    (hcmp : Val.cmpl c x y = some v) :
    EvalExpr ge sp e m le (SelectLong.cmpl c a b) v := by
  simp only [Val.cmpl] at hcmp
  cases hc : Val.cmpl_bool c x y with
  | none => simp [hc] at hcmp
  | some result =>
      simp only [hc, Option.map_some, Option.some.injEq] at hcmp
      subst v
      simp only [SelectLong.cmpl, Archi.splitlong, Archi.ptr64,
        Bool.not_true, Bool.false_eq_true, if_false]
      cases hca : SelectLong.is_longconst a with
      | some n₁ =>
          have hx := is_longconst_sound prog sp e m le a x n₁ hca ha
          subst x
          cases hcb : SelectLong.is_longconst b with
          | some n₂ =>
              have hy := is_longconst_sound prog sp e m le b y n₂ hcb hb
              subst y
              simp only [Val.cmpl_bool] at hc
              have hr : I64.cmp c n₁ n₂ = result := Option.some.inj hc
              rw [← hr]
              cases hresult : I64.cmp c n₁ n₂
              · simpa only [hresult, Bool.false_eq_true, if_false,
                  Val.of_bool, Vtrue, Vfalse] using
                  (eval_intconst prog sp e m le I32.zero)
              · simpa only [hresult, if_true, Val.of_bool, Vtrue, Vfalse] using
                  (eval_intconst prog sp e m le I32.one)
          | none =>
              have hop : eval_operation ge sp
                  (.Ocmp (.Ccomplimm (swapComparison c) n₁)) [y] m =
                  some (Val.of_bool result) := by
                change some (Val.of_optbool
                  (Val.cmpl_bool (swapComparison c) y (.Vlong n₁))) =
                    some (Val.of_bool result)
                rw [Val.swap_cmpl_bool, hc]
                cases result <;> rfl
              exact eval_op1 prog sp e m le
                (.Ocmp (.Ccomplimm (swapComparison c) n₁)) b y
                (Val.of_bool result) hb hop
      | none =>
          cases hcb : SelectLong.is_longconst b with
          | some n₂ =>
              have hy := is_longconst_sound prog sp e m le b y n₂ hcb hb
              subst y
              have hop : eval_operation ge sp
                  (.Ocmp (.Ccomplimm c n₂)) [x] m =
                  some (Val.of_bool result) := by
                change some (Val.of_optbool
                  (Val.cmpl_bool c x (.Vlong n₂))) =
                    some (Val.of_bool result)
                rw [hc]
                cases result <;> rfl
              exact eval_op1 prog sp e m le
                (.Ocmp (.Ccomplimm c n₂)) a x (Val.of_bool result) ha hop
          | none =>
              have hop : eval_operation ge sp (.Ocmp (.Ccompl c)) [x, y] m =
                  some (Val.of_bool result) := by
                change some (Val.of_optbool (Val.cmpl_bool c x y)) =
                    some (Val.of_bool result)
                rw [hc]
                cases result <;> rfl
              exact eval_op2 prog sp e m le (.Ocmp (.Ccompl c))
                a b x y (Val.of_bool result) ha hb hop

/-- Correctness of conversion from double to signed long. -/
theorem eval_longoffloat
    (_hhelpers : SplitLongproof.helper_functions_declared prog hf) :
    partial_unary_constructor_sound prog sp e m
      SelectLong.longoffloat Val.longoffloat := by
  intro le a x y ha hconv
  refine ⟨y, ?_, .lessdef_refl _⟩
  simpa only [SelectLong.longoffloat, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false] using
    (eval_op1 prog sp e m le .Olongoffloat a x y ha hconv)

/-- Correctness of conversion from signed long to double. -/
theorem eval_floatoflong
    (_hhelpers : SplitLongproof.helper_functions_declared prog hf) :
    partial_unary_constructor_sound prog sp e m
      SelectLong.floatoflong Val.floatoflong := by
  intro le a x y ha hconv
  refine ⟨y, ?_, .lessdef_refl _⟩
  simpa only [SelectLong.floatoflong, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false] using
    (eval_op1 prog sp e m le .Ofloatoflong a x y ha hconv)

/-- Correctness of conversion from single to signed long. -/
theorem eval_longofsingle
    (_hhelpers : SplitLongproof.helper_functions_declared prog hf) :
    partial_unary_constructor_sound prog sp e m
      SelectLong.longofsingle Val.longofsingle := by
  intro le a x y ha hconv
  refine ⟨y, ?_, .lessdef_refl _⟩
  simpa only [SelectLong.longofsingle, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false] using
    (eval_op1 prog sp e m le .Olongofsingle a x y ha hconv)

/-- Correctness of conversion from signed long to single. -/
theorem eval_singleoflong
    (_hhelpers : SplitLongproof.helper_functions_declared prog hf) :
    partial_unary_constructor_sound prog sp e m
      SelectLong.singleoflong Val.singleoflong := by
  intro le a x y ha hconv
  refine ⟨y, ?_, .lessdef_refl _⟩
  simpa only [SelectLong.singleoflong, Archi.splitlong, Archi.ptr64,
    Bool.not_true, Bool.false_eq_true, if_false] using
    (eval_op1 prog sp e m le .Osingleoflong a x y ha hconv)

end SmartConstructors

end SelectLongproof
end LCC
