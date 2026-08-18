/-
  LCC — Lean C Compiler
  Port of CompCert `x86/SelectOpproof.v`.
-/
import LCC.X86.SelectOp
import LCC.Flocq.FloatConv
import Std.Tactic.BVDecide

namespace LCC
namespace SelectOpproof

open CminorSel SelectOp

section SmartConstructors

variable [ExternalCalls]
variable (ge : CminorSel.genv) (sp : Val) (e : CminorSel.env) (m : Mem)

/-- `SelectOpproof.unary_constructor_sound`. -/
def unary_constructor_sound (cstr : Expr → Expr) (sem : Val → Val) : Prop :=
  ∀ le a x, EvalExpr ge sp e m le a x →
    ∃ v, EvalExpr ge sp e m le (cstr a) v ∧ Val.lessdef (sem x) v

/-- `SelectOpproof.binary_constructor_sound`. -/
def binary_constructor_sound (cstr : Expr → Expr → Expr)
    (sem : Val → Val → Val) : Prop :=
  ∀ le a x b y, EvalExpr ge sp e m le a x → EvalExpr ge sp e m le b y →
    ∃ v, EvalExpr ge sp e m le (cstr a b) v ∧ Val.lessdef (sem x y) v

private theorem eval_op0 (le : Letenv) (op : Operation) (v : Val)
    (hop : eval_operation ge sp op [] m = some v) :
    EvalExpr ge sp e m le (.Eop op .Enil) v := by
  exact .eval_Eop le op .Enil [] v (.eval_Enil le) hop

private theorem eval_op1 (le : Letenv) (op : Operation) (a : Expr)
    (x v : Val) (ha : EvalExpr ge sp e m le a x)
    (hop : eval_operation ge sp op [x] m = some v) :
    EvalExpr ge sp e m le (.Eop op (.Econs a .Enil)) v := by
  exact .eval_Eop le op _ [x] v (.eval_Econs le a .Enil x [] ha (.eval_Enil le)) hop

private theorem eval_op2 (le : Letenv) (op : Operation) (a b : Expr)
    (x y v : Val) (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le b y)
    (hop : eval_operation ge sp op [x, y] m = some v) :
    EvalExpr ge sp e m le (.Eop op (.Econs a (.Econs b .Enil))) v := by
  exact .eval_Eop le op _ [x, y] v
    (.eval_Econs le a _ x [y] ha
      (.eval_Econs le b .Enil y [] hb (.eval_Enil le))) hop

private theorem eval_op0_inv (le : Letenv) (op : Operation) (v : Val)
    (h : EvalExpr ge sp e m le (.Eop op .Enil) v) :
    eval_operation ge sp op [] m = some v := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop =>
      cases hargs
      exact hop

private theorem eval_op1_inv (le : Letenv) (op : Operation) (a : Expr) (v : Val)
    (h : EvalExpr ge sp e m le (.Eop op (.Econs a .Enil)) v) :
    ∃ x, EvalExpr ge sp e m le a x ∧
      eval_operation ge sp op [x] m = some v := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop =>
      cases hargs with
      | eval_Econs _ _ _ x tailValues ha htail =>
          cases htail
          exact ⟨x, ha, hop⟩

private theorem eval_op_inv (le : Letenv) (op : Operation) (args : ExprList)
    (v : Val) (h : EvalExpr ge sp e m le (.Eop op args) v) :
    ∃ values, EvalExprList ge sp e m le args values ∧
      eval_operation ge sp op values m = some v := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop => exact ⟨values, hargs, hop⟩

omit [ExternalCalls] in
private theorem eval_operation_intconst (n : Int32) :
    eval_operation ge sp (.Ointconst n) [] m = some (.Vint n) := rfl

omit [ExternalCalls] in
private theorem eval_operation_xorimm (n : Int32) (x : Val) :
    eval_operation ge sp (.Oxorimm n) [x] m =
      some (Val.xor x (.Vint n)) := rfl

omit [ExternalCalls] in
private theorem eval_operation_select (cond : Condition) (ty : Typ)
    (v₁ v₂ : Val) (values : List Val) :
    eval_operation ge sp (.Osel cond ty) (v₁ :: v₂ :: values) m =
      some (Val.select (eval_condition cond values m) v₁ v₂ ty) := rfl

omit [ExternalCalls] in
private theorem eval_operation_Olea (addr : Addressing) (values : List Val) :
    eval_operation ge sp (.Olea addr) values m =
      eval_addressing32 ge sp addr values := rfl

omit [ExternalCalls] in
/-- `SelectOpproof.eval_Olea_ptr`. -/
theorem eval_Olea_ptr (addr : Addressing) (args : List Val) :
    eval_operation ge sp (Olea_ptr addr) args m = eval_addressing ge sp addr args := by
  rfl

omit [ExternalCalls] in
private theorem eval_operation_Olea_ptr_indexed (ofs : Int) (v : Val) :
    eval_operation ge sp (Olea_ptr (.Aindexed ofs)) [v] m =
      some (Val.addl v (.Vlong (I64.repr ofs))) := rfl

omit [ExternalCalls] in
private theorem addl_symbol_zero_unsigned (id : Ident) (ofs : Ptrofs) :
    Val.addl (Genv.symbol_address ge id POfs.zero)
        (.Vlong (I64.repr (POfs.unsigned ofs))) =
      Genv.symbol_address ge id ofs := by
  have hshift :=
    (Genv.shift_symbol_address_64 ge id POfs.zero
      (I64.repr (POfs.unsigned ofs)) rfl).symm
  simpa only [POfs.of_int64_eq, POfs.unsigned, I64.repr_unsigned,
    POfs.add_commut, POfs.add_zero] using hshift

section RelocatableSymbols

variable [SymbolRelocationOracle]

/-- `SelectOpproof.eval_addrsymbol`. -/
theorem eval_addrsymbol (le : Letenv) (id : Ident) (ofs : Ptrofs) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.addrsymbol id ofs) v ∧
      Val.lessdef (Genv.symbol_address ge id ofs) v := by
  simp only [SelectOp.addrsymbol]
  split <;> rename_i hreloc
  · split <;> rename_i hzero
    · have hof : ofs = POfs.zero := by
        simpa [POfs.eq, I64.eq] using hzero
      subst ofs
      exact ⟨Genv.symbol_address ge id POfs.zero,
        eval_op0 ge sp e m le (.Oindirectsymbol id) _ rfl,
        .lessdef_refl _⟩
    · let base : Expr := .Eop (.Oindirectsymbol id) .Enil
      have hbase : EvalExpr ge sp e m le base
          (Genv.symbol_address ge id POfs.zero) :=
        eval_op0 ge sp e m le (.Oindirectsymbol id) _ rfl
      refine ⟨Genv.symbol_address ge id ofs, ?_, .lessdef_refl _⟩
      apply eval_op1 ge sp e m le
        (Olea_ptr (.Aindexed (POfs.unsigned ofs))) base
        (Genv.symbol_address ge id POfs.zero)
        (Genv.symbol_address ge id ofs) hbase
      rw [eval_operation_Olea_ptr_indexed,
        addl_symbol_zero_unsigned ge id ofs]
  · exact ⟨Genv.symbol_address ge id ofs,
      eval_op0 ge sp e m le (Olea_ptr (.Aglobal id ofs)) _ rfl,
      .lessdef_refl _⟩

end RelocatableSymbols

/-- `SelectOpproof.eval_addrstack`. -/
theorem eval_addrstack (le : Letenv) (ofs : Ptrofs) :
    ∃ v, EvalExpr ge sp e m le (addrstack ofs) v ∧
      Val.lessdef (Val.offset_ptr sp ofs) v := by
  refine ⟨Val.offset_ptr sp ofs, ?_, .lessdef_refl _⟩
  apply eval_op0
  rfl

private theorem eval_notint_const (le : Letenv) (n : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) x) :
    ∃ v, EvalExpr ge sp e m le (.Eop (.Ointconst (I32.not n)) .Enil) v ∧
      Val.lessdef (Val.notint x) v := by
  have hop := @eval_op0_inv _ ge sp e m le (.Ointconst n) x ha
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = .Vint n := hop.symm
  subst x
  exact ⟨.Vint (I32.not n),
    .eval_Eop le (.Ointconst (I32.not n)) .Enil [] (.Vint (I32.not n))
      (.eval_Enil le) rfl,
    .lessdef_refl _⟩

private theorem eval_notint_xor (le : Letenv) (n : Int32) (a : Expr) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Oxorimm n) (.Econs a .Enil)) x) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Oxorimm (I32.not n)) (.Econs a .Enil)) v ∧
      Val.lessdef (Val.notint x) v := by
  obtain ⟨arg, harg, hop⟩ :=
    @eval_op1_inv _ ge sp e m le (.Oxorimm n) a x ha
  rw [eval_operation_xorimm] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = Val.xor arg (.Vint n) := hop.symm
  subst x
  refine ⟨Val.xor arg (.Vint (I32.not n)), ?_, ?_⟩
  · exact .eval_Eop le (.Oxorimm (I32.not n)) (.Econs a .Enil)
      [arg] _ (.eval_Econs le a .Enil arg [] harg (.eval_Enil le)) rfl
  · rw [Val.not_xor, Val.xor_assoc]
    exact .lessdef_refl _

private theorem eval_notint_default (le : Letenv) (a : Expr) (x : Val)
    (ha : EvalExpr ge sp e m le a x) :
    ∃ v, EvalExpr ge sp e m le (.Eop .Onot (.Econs a .Enil)) v ∧
      Val.lessdef (Val.notint x) v :=
  ⟨Val.notint x, eval_op1 ge sp e m le .Onot a x _ ha rfl,
    .lessdef_refl _⟩

private theorem eval_intconst_map (le : Letenv) (n : Int32) (x : Val)
    (map : Int32 → Int32) (sem : Val → Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) x)
    (hsem : sem (.Vint n) = .Vint (map n)) :
    ∃ v, EvalExpr ge sp e m le (.Eop (.Ointconst (map n)) .Enil) v ∧
      Val.lessdef (sem x) v := by
  have hop := @eval_op0_inv _ ge sp e m le (.Ointconst n) x ha
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = .Vint n := hop.symm
  subst x
  exact ⟨.Vint (map n),
    .eval_Eop le (.Ointconst (map n)) .Enil [] (.Vint (map n))
      (.eval_Enil le) rfl,
    Val.lessdef_same _ _ hsem⟩

private theorem eval_unary_default (le : Letenv) (op : Operation)
    (a : Expr) (x : Val) (sem : Val → Val)
    (ha : EvalExpr ge sp e m le a x)
    (hop : eval_operation ge sp op [x] m = some (sem x)) :
    ∃ v, EvalExpr ge sp e m le (.Eop op (.Econs a .Enil)) v ∧
      Val.lessdef (sem x) v :=
  ⟨sem x, eval_op1 ge sp e m le op a x _ ha hop, .lessdef_refl _⟩

private theorem unary_plain_sound (op : Operation) (sem : Val → Val)
    (hop : ∀ x, eval_operation ge sp op [x] m = some (sem x)) :
    unary_constructor_sound ge sp e m
      (fun a => .Eop op (.Econs a .Enil)) sem := by
  intro le a x ha
  exact ⟨sem x, eval_op1 ge sp e m le op a x (sem x) ha (hop x),
    .lessdef_refl _⟩

private theorem binary_plain_sound (op : Operation) (sem : Val → Val → Val)
    (hop : ∀ x y, eval_operation ge sp op [x, y] m = some (sem x y)) :
    binary_constructor_sound ge sp e m
      (fun a b => .Eop op (.Econs a (.Econs b .Enil))) sem := by
  intro le a x b y ha hb
  exact ⟨sem x y, eval_op2 ge sp e m le op a b x y (sem x y) ha hb (hop x y),
    .lessdef_refl _⟩

/-- `SelectOpproof.eval_notint`. -/
theorem eval_notint :
    unary_constructor_sound ge sp e m SelectOp.notint Val.notint := by
  intro le a x ha
  simp only [SelectOp.notint]
  split
  · exact eval_notint_const ge sp e m _ _ _ ha
  · exact eval_notint_xor ge sp e m _ _ _ _ ha
  · exact eval_notint_default ge sp e m le a x ha

omit [ExternalCalls] in
private theorem add_zero_lessdef (x : Val) :
    Val.lessdef (Val.add x (.Vint I32.zero)) x := by
  cases x <;> simp only [Val.add, Archi.ptr64, if_true, I32.add_zero]
  all_goals first | exact .lessdef_refl _ | exact .lessdef_undef _

private theorem eval_addimm_const (le : Letenv) (n n₁ : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n₁) .Enil) x) :
    ∃ v,
      EvalExpr ge sp e m le (.Eop (.Ointconst (I32.add n n₁)) .Enil) v ∧
      Val.lessdef (Val.add x (.Vint n)) v := by
  have hop := @eval_op0_inv _ ge sp e m le (.Ointconst n₁) x ha
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = .Vint n₁ := hop.symm
  subst x
  refine ⟨.Vint (I32.add n n₁), ?_, ?_⟩
  · exact .eval_Eop le (.Ointconst (I32.add n n₁)) .Enil [] _
      (.eval_Enil le) rfl
  · exact Val.lessdef_same _ _ (congrArg Val.Vint (I32.add_commut n₁ n))

private theorem eval_addimm_lea (le : Letenv) (n : Int32)
    (addr : Addressing) (args : ExprList) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Olea addr) args) x) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Olea (offset_addressing_total addr (I32.signed n))) args) v ∧
      Val.lessdef (Val.add x (.Vint n)) v := by
  obtain ⟨values, hargs, hop⟩ :=
    eval_op_inv ge sp e m le (.Olea addr) args x ha
  rw [eval_operation_Olea] at hop
  have hoffset := eval_offset_addressing_total_32 ge sp addr values
    (I32.signed n) x hop
  rw [I32.repr_signed] at hoffset
  refine ⟨Val.add x (.Vint n), ?_, .lessdef_refl _⟩
  exact .eval_Eop le _ args values _ hargs (by
    rw [eval_operation_Olea]
    exact hoffset)

private theorem eval_addimm_default (le : Letenv) (n : Int32)
    (a : Expr) (x : Val) (ha : EvalExpr ge sp e m le a x) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Olea (.Aindexed (I32.signed n))) (.Econs a .Enil)) v ∧
      Val.lessdef (Val.add x (.Vint n)) v := by
  refine ⟨Val.add x (.Vint n), ?_, .lessdef_refl _⟩
  apply EvalExpr.eval_Eop le (.Olea (.Aindexed (I32.signed n)))
    (.Econs a .Enil) [x] (Val.add x (.Vint n))
  · exact .eval_Econs le a .Enil x [] ha (.eval_Enil le)
  · rw [eval_operation_Olea]
    simp only [eval_addressing32, I32.repr_signed]

/-- `SelectOpproof.eval_addimm`. -/
theorem eval_addimm (n : Int32) :
    unary_constructor_sound ge sp e m (SelectOp.addimm n)
      (fun x => Val.add x (.Vint n)) := by
  intro le a x ha
  simp only [SelectOp.addimm]
  split <;> rename_i hzero
  · have hn : n = I32.zero := by simpa [I32.eq] using hzero
    subst n
    exact ⟨x, ha, add_zero_lessdef x⟩
  · split
    · exact eval_addimm_const ge sp e m _ _ _ _ ha
    · exact eval_addimm_lea ge sp e m _ _ _ _ _ ha
    · exact eval_addimm_default ge sp e m le n a x ha

omit [ExternalCalls] in
private theorem repr_add_int (x y : Int) :
    I32.repr (x + y) = I32.add (I32.repr x) (I32.repr y) := by
  change BitVec.ofInt 32 (x + y) = BitVec.ofInt 32 x + BitVec.ofInt 32 y
  exact BitVec.ofInt_add ..

private theorem eval_lea_indexed_inv (le : Letenv) (ofs : Int)
    (a : Expr) (x : Val)
    (h : EvalExpr ge sp e m le
      (.Eop (.Olea (.Aindexed ofs)) (.Econs a .Enil)) x) :
    ∃ v, EvalExpr ge sp e m le a v ∧
      x = Val.add v (.Vint (I32.repr ofs)) := by
  obtain ⟨v, ha, hop⟩ :=
    eval_op1_inv ge sp e m le (.Olea (.Aindexed ofs)) a x h
  rw [eval_operation_Olea] at hop
  simp only [eval_addressing32, Option.some.injEq] at hop
  exact ⟨v, ha, hop.symm⟩

private theorem eval_lea_scaled_inv (le : Letenv) (scale ofs : Int)
    (a : Expr) (x : Val)
    (h : EvalExpr ge sp e m le
      (.Eop (.Olea (.Ascaled scale ofs)) (.Econs a .Enil)) x) :
    ∃ v, EvalExpr ge sp e m le a v ∧
      x = Val.add (Val.mul v (.Vint (I32.repr scale)))
        (.Vint (I32.repr ofs)) := by
  obtain ⟨v, ha, hop⟩ :=
    eval_op1_inv ge sp e m le (.Olea (.Ascaled scale ofs)) a x h
  rw [eval_operation_Olea] at hop
  simp only [eval_addressing32, Option.some.injEq] at hop
  exact ⟨v, ha, hop.symm⟩

private theorem eval_lea_global_false (le : Letenv) (id : Ident)
    (ofs : Ptrofs) (x : Val)
    (h : EvalExpr ge sp e m le (.Eop (.Olea (.Aglobal id ofs)) .Enil) x) :
    False := by
  have hop := eval_op0_inv ge sp e m le (.Olea (.Aglobal id ofs)) x h
  rw [eval_operation_Olea] at hop
  simp [eval_addressing32, Archi.ptr64] at hop

private theorem eval_add_left_const (le : Letenv) (n : Int32)
    (x : Val) (b : Expr) (y : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) x)
    (hb : EvalExpr ge sp e m le b y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.addimm n b) v ∧
      Val.lessdef (Val.add x y) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n) x ha
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = .Vint n := hop.symm
  subst x
  obtain ⟨v, hev, hless⟩ := eval_addimm ge sp e m n le b y hb
  refine ⟨v, hev, ?_⟩
  rw [Val.add_commut (.Vint n) y]
  exact hless

private theorem eval_add_right_const (le : Letenv) (a : Expr) (x : Val)
    (n : Int32) (y : Val) (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.addimm n a) v ∧
      Val.lessdef (Val.add x y) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n) y hb
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hy : y = .Vint n := hop.symm
  subst y
  exact eval_addimm ge sp e m n le a x ha

private theorem eval_add_global_right_false {y : Val} {result : Expr}
    (le : Letenv) (a : Expr)
    (x : Val) (id : Ident) (ofs : Ptrofs)
    (_ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le (.Eop (.Olea (.Aglobal id ofs)) .Enil) y) :
    ∃ v, EvalExpr ge sp e m le result v ∧ Val.lessdef (Val.add x y) v := by
  exact False.elim (eval_lea_global_false ge sp e m le id ofs y hb)

private theorem eval_add_global_left_false {result : Expr}
    (le : Letenv) (id : Ident)
    (ofs : Ptrofs) (x : Val) (b : Expr) (y : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Olea (.Aglobal id ofs)) .Enil) x)
    (_hb : EvalExpr ge sp e m le b y) :
    ∃ v, EvalExpr ge sp e m le result v ∧ Val.lessdef (Val.add x y) v := by
  exact False.elim (eval_lea_global_false ge sp e m le id ofs x ha)

private theorem eval_add_indexed_indexed (le : Letenv) (n₁ n₂ : Int)
    (a₁ a₂ : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le
      (.Eop (.Olea (.Aindexed n₁)) (.Econs a₁ .Enil)) x)
    (hb : EvalExpr ge sp e m le
      (.Eop (.Olea (.Aindexed n₂)) (.Econs a₂ .Enil)) y) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Olea (.Aindexed2 (n₁ + n₂)))
          (.Econs a₁ (.Econs a₂ .Enil))) v ∧
      Val.lessdef (Val.add x y) v := by
  obtain ⟨v₁, ha₁, hx⟩ := eval_lea_indexed_inv ge sp e m le n₁ a₁ x ha
  obtain ⟨v₂, ha₂, hy⟩ := eval_lea_indexed_inv ge sp e m le n₂ a₂ y hb
  subst x
  subst y
  let result := Val.add (Val.add v₁ v₂) (.Vint (I32.repr (n₁ + n₂)))
  refine ⟨result, ?_, ?_⟩
  · apply EvalExpr.eval_Eop le (.Olea (.Aindexed2 (n₁ + n₂)))
      (.Econs a₁ (.Econs a₂ .Enil)) [v₁, v₂] result
    · exact .eval_Econs le a₁ _ v₁ [v₂] ha₁
        (.eval_Econs le a₂ .Enil v₂ [] ha₂ (.eval_Enil le))
    · rw [eval_operation_Olea]
      rfl
  · apply Val.lessdef_same
    simp only [result, repr_add_int]
    exact Val.add_permut_4 v₁ (.Vint (I32.repr n₁))
      v₂ (.Vint (I32.repr n₂))

private theorem eval_add_indexed_scaled (le : Letenv) (n₁ scale n₂ : Int)
    (a₁ a₂ : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le
      (.Eop (.Olea (.Aindexed n₁)) (.Econs a₁ .Enil)) x)
    (hb : EvalExpr ge sp e m le
      (.Eop (.Olea (.Ascaled scale n₂)) (.Econs a₂ .Enil)) y) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Olea (.Aindexed2scaled scale (n₁ + n₂)))
          (.Econs a₁ (.Econs a₂ .Enil))) v ∧
      Val.lessdef (Val.add x y) v := by
  obtain ⟨v₁, ha₁, hx⟩ := eval_lea_indexed_inv ge sp e m le n₁ a₁ x ha
  obtain ⟨v₂, ha₂, hy⟩ := eval_lea_scaled_inv ge sp e m le scale n₂ a₂ y hb
  subst x
  subst y
  let scaled := Val.mul v₂ (.Vint (I32.repr scale))
  let result := Val.add v₁
    (Val.add scaled (.Vint (I32.repr (n₁ + n₂))) )
  refine ⟨result, ?_, ?_⟩
  · apply EvalExpr.eval_Eop le
      (.Olea (.Aindexed2scaled scale (n₁ + n₂)))
      (.Econs a₁ (.Econs a₂ .Enil)) [v₁, v₂] result
    · exact .eval_Econs le a₁ _ v₁ [v₂] ha₁
        (.eval_Econs le a₂ .Enil v₂ [] ha₂ (.eval_Enil le))
    · rw [eval_operation_Olea]
      rfl
  · apply Val.lessdef_same
    simp only [result, scaled, repr_add_int]
    rw [Val.add_permut_4, Val.add_assoc]
    rw [show Val.add (.Vint (I32.repr n₁)) (.Vint (I32.repr n₂)) =
      .Vint (I32.add (I32.repr n₁) (I32.repr n₂)) by rfl]

private theorem eval_add_scaled_indexed (le : Letenv) (scale n₁ n₂ : Int)
    (a₁ a₂ : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le
      (.Eop (.Olea (.Ascaled scale n₁)) (.Econs a₁ .Enil)) x)
    (hb : EvalExpr ge sp e m le
      (.Eop (.Olea (.Aindexed n₂)) (.Econs a₂ .Enil)) y) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Olea (.Aindexed2scaled scale (n₁ + n₂)))
          (.Econs a₂ (.Econs a₁ .Enil))) v ∧
      Val.lessdef (Val.add x y) v := by
  obtain ⟨v₁, ha₁, hx⟩ := eval_lea_scaled_inv ge sp e m le scale n₁ a₁ x ha
  obtain ⟨v₂, ha₂, hy⟩ := eval_lea_indexed_inv ge sp e m le n₂ a₂ y hb
  subst x
  subst y
  let scaled := Val.mul v₁ (.Vint (I32.repr scale))
  let result := Val.add v₂
    (Val.add scaled (.Vint (I32.repr (n₁ + n₂))))
  refine ⟨result, ?_, ?_⟩
  · apply EvalExpr.eval_Eop le
      (.Olea (.Aindexed2scaled scale (n₁ + n₂)))
      (.Econs a₂ (.Econs a₁ .Enil)) [v₂, v₁] result
    · exact .eval_Econs le a₂ _ v₂ [v₁] ha₂
        (.eval_Econs le a₁ .Enil v₁ [] ha₁ (.eval_Enil le))
    · rw [eval_operation_Olea]
      rfl
  · apply Val.lessdef_same
    simp only [result, scaled, repr_add_int]
    rw [Val.add_permut_4, Val.add_commut scaled v₂, Val.add_assoc]
    rw [show Val.add (.Vint (I32.repr n₁)) (.Vint (I32.repr n₂)) =
      .Vint (I32.add (I32.repr n₁) (I32.repr n₂)) by rfl]

private theorem eval_add_scaled_left (le : Letenv) (scale ofs : Int)
    (a₁ b : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le
      (.Eop (.Olea (.Ascaled scale ofs)) (.Econs a₁ .Enil)) x)
    (hb : EvalExpr ge sp e m le b y) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Olea (.Aindexed2scaled scale ofs))
          (.Econs b (.Econs a₁ .Enil))) v ∧
      Val.lessdef (Val.add x y) v := by
  obtain ⟨v₁, ha₁, hx⟩ := eval_lea_scaled_inv ge sp e m le scale ofs a₁ x ha
  subst x
  let result := Val.add y
    (Val.add (Val.mul v₁ (.Vint (I32.repr scale))) (.Vint (I32.repr ofs)))
  refine ⟨result, ?_, ?_⟩
  · apply EvalExpr.eval_Eop le (.Olea (.Aindexed2scaled scale ofs))
      (.Econs b (.Econs a₁ .Enil)) [y, v₁] result
    · exact .eval_Econs le b _ y [v₁] hb
        (.eval_Econs le a₁ .Enil v₁ [] ha₁ (.eval_Enil le))
    · rw [eval_operation_Olea]
      rfl
  · apply Val.lessdef_same
    exact Val.add_commut _ _

private theorem eval_add_scaled_right (le : Letenv) (scale ofs : Int)
    (a a₂ : Expr) (x y : Val) (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le
      (.Eop (.Olea (.Ascaled scale ofs)) (.Econs a₂ .Enil)) y) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Olea (.Aindexed2scaled scale ofs))
          (.Econs a (.Econs a₂ .Enil))) v ∧
      Val.lessdef (Val.add x y) v := by
  obtain ⟨v₂, ha₂, hy⟩ := eval_lea_scaled_inv ge sp e m le scale ofs a₂ y hb
  subst y
  let result := Val.add x
    (Val.add (Val.mul v₂ (.Vint (I32.repr scale))) (.Vint (I32.repr ofs)))
  refine ⟨result, ?_, .lessdef_refl _⟩
  apply EvalExpr.eval_Eop le (.Olea (.Aindexed2scaled scale ofs))
    (.Econs a (.Econs a₂ .Enil)) [x, v₂] result
  · exact .eval_Econs le a _ x [v₂] ha
      (.eval_Econs le a₂ .Enil v₂ [] ha₂ (.eval_Enil le))
  · rw [eval_operation_Olea]
    rfl

private theorem eval_add_indexed_left (le : Letenv) (ofs : Int)
    (a₁ b : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le
      (.Eop (.Olea (.Aindexed ofs)) (.Econs a₁ .Enil)) x)
    (hb : EvalExpr ge sp e m le b y) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Olea (.Aindexed2 ofs))
          (.Econs a₁ (.Econs b .Enil))) v ∧
      Val.lessdef (Val.add x y) v := by
  obtain ⟨v₁, ha₁, hx⟩ := eval_lea_indexed_inv ge sp e m le ofs a₁ x ha
  subst x
  let result := Val.add (Val.add v₁ y) (.Vint (I32.repr ofs))
  refine ⟨result, ?_, ?_⟩
  · apply EvalExpr.eval_Eop le (.Olea (.Aindexed2 ofs))
      (.Econs a₁ (.Econs b .Enil)) [v₁, y] result
    · exact .eval_Econs le a₁ _ v₁ [y] ha₁
        (.eval_Econs le b .Enil y [] hb (.eval_Enil le))
    · rw [eval_operation_Olea]
      rfl
  · apply Val.lessdef_same
    rw [Val.add_assoc, Val.add_commut (.Vint (I32.repr ofs)) y,
      ← Val.add_assoc]

private theorem eval_add_indexed_right (le : Letenv) (ofs : Int)
    (a a₂ : Expr) (x y : Val) (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le
      (.Eop (.Olea (.Aindexed ofs)) (.Econs a₂ .Enil)) y) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Olea (.Aindexed2 ofs))
          (.Econs a (.Econs a₂ .Enil))) v ∧
      Val.lessdef (Val.add x y) v := by
  obtain ⟨v₂, ha₂, hy⟩ := eval_lea_indexed_inv ge sp e m le ofs a₂ y hb
  subst y
  let result := Val.add (Val.add x v₂) (.Vint (I32.repr ofs))
  refine ⟨result, ?_, ?_⟩
  · apply EvalExpr.eval_Eop le (.Olea (.Aindexed2 ofs))
      (.Econs a (.Econs a₂ .Enil)) [x, v₂] result
    · exact .eval_Econs le a _ x [v₂] ha
        (.eval_Econs le a₂ .Enil v₂ [] ha₂ (.eval_Enil le))
    · rw [eval_operation_Olea]
      rfl
  · apply Val.lessdef_same
    exact (Val.add_assoc x v₂ (.Vint (I32.repr ofs))).symm

omit [ExternalCalls] in
private theorem add_indexed2_zero_lessdef (x y : Val) :
    Val.lessdef (Val.add x y)
      (Val.add (Val.add x y) (.Vint (I32.repr 0))) := by
  rw [show I32.repr 0 = I32.zero by decide]
  cases x <;> cases y <;>
    simp only [Val.add, Archi.ptr64, if_true, I32.add_zero]
  all_goals exact .lessdef_refl _

private theorem eval_add_default (le : Letenv) (a b : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Olea (.Aindexed2 0)) (.Econs a (.Econs b .Enil))) v ∧
      Val.lessdef (Val.add x y) v := by
  let result := Val.add (Val.add x y) (.Vint (I32.repr 0))
  refine ⟨result, ?_, add_indexed2_zero_lessdef x y⟩
  apply EvalExpr.eval_Eop le (.Olea (.Aindexed2 0))
    (.Econs a (.Econs b .Enil)) [x, y] result
  · exact .eval_Econs le a _ x [y] ha
      (.eval_Econs le b .Enil y [] hb (.eval_Enil le))
  · rw [eval_operation_Olea]
    rfl

/-- `SelectOpproof.eval_add`. -/
theorem eval_add :
    binary_constructor_sound ge sp e m SelectOp.add Val.add := by
  intro le a x b y ha hb
  simp only [SelectOp.add]
  split
  · exact eval_add_left_const ge sp e m _ _ _ _ _ ha hb
  · exact eval_add_right_const ge sp e m _ _ _ _ _ ha hb
  · exact eval_add_indexed_indexed ge sp e m _ _ _ _ _ _ _ ha hb
  · exact eval_add_indexed_scaled ge sp e m _ _ _ _ _ _ _ _ ha hb
  · exact eval_add_scaled_indexed ge sp e m _ _ _ _ _ _ _ _ ha hb
  · exact eval_add_global_right_false ge sp e m _ _ _ _ _ ha hb
  · exact eval_add_global_left_false ge sp e m _ _ _ _ _ _ ha hb
  · exact eval_add_global_right_false ge sp e m _ _ _ _ _ ha hb
  · exact eval_add_global_left_false ge sp e m _ _ _ _ _ _ ha hb
  · exact eval_add_scaled_left ge sp e m _ _ _ _ _ _ _ ha hb
  · exact eval_add_scaled_right ge sp e m _ _ _ _ _ _ _ ha hb
  · exact eval_add_indexed_left ge sp e m _ _ _ _ _ _ ha hb
  · exact eval_add_indexed_right ge sp e m _ _ _ _ _ _ ha hb
  · exact eval_add_default ge sp e m le a b x y ha hb

private theorem eval_sub_const_right (le : Letenv) (a : Expr) (x : Val)
    (n : Int32) (y : Val) (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.addimm (I32.neg n) a) v ∧
      Val.lessdef (Val.sub x y) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n) y hb
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hy : y = .Vint n := hop.symm
  subst y
  simpa only [Val.sub_add_opp] using
    (eval_addimm ge sp e m (I32.neg n) le a x ha)

private theorem eval_sub_indexed_indexed (le : Letenv)
    (n₁ n₂ : Int) (a₁ a₂ : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le
      (.Eop (.Olea (.Aindexed n₁)) (.Econs a₁ .Enil)) x)
    (hb : EvalExpr ge sp e m le
      (.Eop (.Olea (.Aindexed n₂)) (.Econs a₂ .Enil)) y) :
    ∃ v,
      EvalExpr ge sp e m le
        (SelectOp.addimm (I32.repr (n₁ - n₂))
          (.Eop .Osub (.Econs a₁ (.Econs a₂ .Enil)))) v ∧
      Val.lessdef (Val.sub x y) v := by
  obtain ⟨v₁, ha₁, hx⟩ := eval_lea_indexed_inv ge sp e m le n₁ a₁ x ha
  obtain ⟨v₂, ha₂, hy⟩ := eval_lea_indexed_inv ge sp e m le n₂ a₂ y hb
  subst x
  subst y
  let core : Expr := .Eop .Osub (.Econs a₁ (.Econs a₂ .Enil))
  have hcore : EvalExpr ge sp e m le core (Val.sub v₁ v₂) :=
    eval_op2 ge sp e m le .Osub a₁ a₂ v₁ v₂ _ ha₁ ha₂ rfl
  obtain ⟨v, hev, hless⟩ :=
    eval_addimm ge sp e m (I32.repr (n₁ - n₂)) le core
      (Val.sub v₁ v₂) hcore
  refine ⟨v, hev, ?_⟩
  have hrepr : I32.repr (n₁ - n₂) =
      I32.sub (I32.repr n₁) (I32.repr n₂) := by
    change BitVec.ofInt 32 (n₁ - n₂) =
      BitVec.ofInt 32 n₁ - BitVec.ofInt 32 n₂
    rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
      BitVec.sub_eq_add_neg]
  rw [Val.sub_add_l, Val.sub_add_r, Val.add_assoc]
  have hinner :
      Val.add (.Vint (I32.neg (I32.repr n₂))) (.Vint (I32.repr n₁)) =
        .Vint (I32.repr (n₁ - n₂)) := by
    apply congrArg Val.Vint
    rw [I32.add_commut, ← I32.sub_add_opp, ← hrepr]
  rw [hinner]
  exact hless

private theorem eval_sub_indexed_left (le : Letenv) (n : Int)
    (a₁ b : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le
      (.Eop (.Olea (.Aindexed n)) (.Econs a₁ .Enil)) x)
    (hb : EvalExpr ge sp e m le b y) :
    ∃ v,
      EvalExpr ge sp e m le
        (SelectOp.addimm (I32.repr n)
          (.Eop .Osub (.Econs a₁ (.Econs b .Enil)))) v ∧
      Val.lessdef (Val.sub x y) v := by
  obtain ⟨v₁, ha₁, hx⟩ := eval_lea_indexed_inv ge sp e m le n a₁ x ha
  subst x
  let core : Expr := .Eop .Osub (.Econs a₁ (.Econs b .Enil))
  have hcore : EvalExpr ge sp e m le core (Val.sub v₁ y) :=
    eval_op2 ge sp e m le .Osub a₁ b v₁ y _ ha₁ hb rfl
  obtain ⟨v, hev, hless⟩ :=
    eval_addimm ge sp e m (I32.repr n) le core (Val.sub v₁ y) hcore
  refine ⟨v, hev, ?_⟩
  rw [Val.sub_add_l]
  exact hless

private theorem eval_sub_indexed_right (le : Letenv) (n : Int)
    (a a₂ : Expr) (x y : Val) (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le
      (.Eop (.Olea (.Aindexed n)) (.Econs a₂ .Enil)) y) :
    ∃ v,
      EvalExpr ge sp e m le
        (SelectOp.addimm (I32.repr (-n))
          (.Eop .Osub (.Econs a (.Econs a₂ .Enil)))) v ∧
      Val.lessdef (Val.sub x y) v := by
  obtain ⟨v₂, ha₂, hy⟩ := eval_lea_indexed_inv ge sp e m le n a₂ y hb
  subst y
  let core : Expr := .Eop .Osub (.Econs a (.Econs a₂ .Enil))
  have hcore : EvalExpr ge sp e m le core (Val.sub x v₂) :=
    eval_op2 ge sp e m le .Osub a a₂ x v₂ _ ha ha₂ rfl
  obtain ⟨v, hev, hless⟩ :=
    eval_addimm ge sp e m (I32.repr (-n)) le core (Val.sub x v₂) hcore
  refine ⟨v, hev, ?_⟩
  have hrepr : I32.repr (-n) = I32.neg (I32.repr n) := by
    exact BitVec.ofInt_neg
  rw [Val.sub_add_r, ← hrepr]
  exact hless

/-- `SelectOpproof.eval_sub`. -/
theorem eval_sub :
    binary_constructor_sound ge sp e m SelectOp.sub Val.sub := by
  intro le a x b y ha hb
  simp only [SelectOp.sub]
  split
  · exact eval_sub_const_right ge sp e m _ _ _ _ _ ha hb
  · exact eval_sub_indexed_indexed ge sp e m _ _ _ _ _ _ _ ha hb
  · exact eval_sub_indexed_left ge sp e m _ _ _ _ _ _ ha hb
  · exact eval_sub_indexed_right ge sp e m _ _ _ _ _ _ ha hb
  · exact ⟨Val.sub x y,
      eval_op2 ge sp e m le .Osub a b x y _ ha hb rfl,
      .lessdef_refl _⟩

private theorem eval_negint_const (le : Letenv) (n : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) x) :
    ∃ v, EvalExpr ge sp e m le (.Eop (.Ointconst (I32.neg n)) .Enil) v ∧
      Val.lessdef (Val.neg x) v := by
  have hop := @eval_op0_inv _ ge sp e m le (.Ointconst n) x ha
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = .Vint n := hop.symm
  subst x
  exact ⟨.Vint (I32.neg n),
    .eval_Eop le (.Ointconst (I32.neg n)) .Enil [] (.Vint (I32.neg n))
      (.eval_Enil le) rfl,
    .lessdef_refl _⟩

private theorem eval_negint_default (le : Letenv) (a : Expr) (x : Val)
    (ha : EvalExpr ge sp e m le a x) :
    ∃ v, EvalExpr ge sp e m le (.Eop .Oneg (.Econs a .Enil)) v ∧
      Val.lessdef (Val.neg x) v :=
  ⟨Val.neg x, eval_op1 ge sp e m le .Oneg a x _ ha rfl,
    .lessdef_refl _⟩

/-- `SelectOpproof.eval_negint`. -/
theorem eval_negint :
    unary_constructor_sound ge sp e m SelectOp.negint Val.neg := by
  intro le a x ha
  simp only [SelectOp.negint]
  split
  · exact eval_negint_const ge sp e m _ _ _ ha
  · exact eval_negint_default ge sp e m le a x ha

/-! ## Plain arithmetic and floating-point constructors -/

/-- `SelectOpproof.eval_divs_base`. -/
theorem eval_divs_base (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y)
    (hdiv : Val.divs x y = some z) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.divs_base a b) v ∧
      Val.lessdef z v := by
  exact ⟨z, eval_op2 ge sp e m le .Odiv a b x y z ha hb hdiv,
    .lessdef_refl _⟩

/-- `SelectOpproof.eval_divu_base`. -/
theorem eval_divu_base (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y)
    (hdiv : Val.divu x y = some z) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.divu_base a b) v ∧
      Val.lessdef z v := by
  exact ⟨z, eval_op2 ge sp e m le .Odivu a b x y z ha hb hdiv,
    .lessdef_refl _⟩

/-- `SelectOpproof.eval_mods_base`. -/
theorem eval_mods_base (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y)
    (hmod : Val.mods x y = some z) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.mods_base a b) v ∧
      Val.lessdef z v := by
  exact ⟨z, eval_op2 ge sp e m le .Omod a b x y z ha hb hmod,
    .lessdef_refl _⟩

/-- `SelectOpproof.eval_modu_base`. -/
theorem eval_modu_base (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y)
    (hmod : Val.modu x y = some z) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.modu_base a b) v ∧
      Val.lessdef z v := by
  exact ⟨z, eval_op2 ge sp e m le .Omodu a b x y z ha hb hmod,
    .lessdef_refl _⟩

/-- `SelectOpproof.eval_shrximm`. -/
theorem eval_shrximm (le : Letenv) (a : Expr) (n : Int32) (x z : Val)
    (ha : EvalExpr ge sp e m le a x)
    (hshift : Val.shrx x (.Vint n) = some z) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.shrximm a n) v ∧
      Val.lessdef z v := by
  simp only [SelectOp.shrximm]
  split <;> rename_i heq
  · have hn : n = I32.zero := by simpa [I32.eq] using heq
    subst n
    have hz := Val.shrx_shr_2 I32.zero x z hshift
    simp only [I32.eq_true, if_true] at hz
    subst z
    exact ⟨x, ha, .lessdef_refl _⟩
  · exact ⟨z, eval_op1 ge sp e m le (.Oshrximm n) a x z ha hshift,
      .lessdef_refl _⟩

omit [ExternalCalls] in
private theorem shl_zero_lessdef (x : Val) :
    Val.lessdef (Val.shl x (.Vint I32.zero)) x := by
  cases x <;> simp only [Val.shl]
  case Vint n =>
    simp only [show I32.ltu I32.zero I32.iwordsize = true by decide,
      if_true, I32.shl_zero]
    exact .lessdef_refl _
  all_goals exact .lessdef_undef _

omit [ExternalCalls] in
private theorem shl_twice_lessdef (x : Val) (first second : Int32)
    (hsecond : I32.ltu second I32.iwordsize = true)
    (hsum : I32.ltu (I32.add second first) I32.iwordsize = true) :
    Val.lessdef
      (Val.shl (Val.shl x (.Vint first)) (.Vint second))
      (Val.shl x (.Vint (I32.add second first))) := by
  cases x <;> simp only [Val.shl]
  case Vint value =>
    cases hfirst : I32.ltu first I32.iwordsize
    · simp only [hsum, Bool.false_eq_true, if_false, if_true]
      exact .lessdef_undef _
    · simp only [hsecond, hsum, if_true]
      apply Val.lessdef_same
      apply congrArg Val.Vint
      rw [I32.add_commut second first]
      exact I32.shl_shl value first second hfirst hsecond
        (by simpa only [I32.add_commut first second] using hsum)
  all_goals exact .lessdef_refl _

omit [ExternalCalls] in
private theorem eval_operation_shlimm_sound (n : Int32) (x : Val) :
    eval_operation ge sp (.Oshlimm n) [x] m =
      some (Val.shl x (.Vint n)) := rfl

private theorem eval_shlimm_const (le : Letenv) (n n₁ : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n₁) .Enil) x)
    (hn : I32.ltu n I32.iwordsize = true) :
    ∃ v, EvalExpr ge sp e m le (.Eop (.Ointconst (I32.shl n₁ n)) .Enil) v ∧
      Val.lessdef (Val.shl x (.Vint n)) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n₁) x ha
  rw [eval_operation_intconst] at hop
  have hx : x = .Vint n₁ := (Option.some.inj hop).symm
  subst x
  refine ⟨.Vint (I32.shl n₁ n),
    eval_op0 ge sp e m le (.Ointconst (I32.shl n₁ n)) _ rfl, ?_⟩
  simp only [Val.shl, hn, if_true]
  exact .lessdef_refl _

private theorem eval_shlimm_combined (le : Letenv) (n n₁ : Int32)
    (a : Expr) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Oshlimm n₁) (.Econs a .Enil)) x)
    (hn : I32.ltu n I32.iwordsize = true)
    (hsum : I32.ltu (I32.add n n₁) I32.iwordsize = true) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Oshlimm (I32.add n n₁)) (.Econs a .Enil)) v ∧
      Val.lessdef (Val.shl x (.Vint n)) v := by
  obtain ⟨arg, harg, hop⟩ :=
    eval_op1_inv ge sp e m le (.Oshlimm n₁) a x ha
  rw [eval_operation_shlimm_sound] at hop
  have hx : x = Val.shl arg (.Vint n₁) := (Option.some.inj hop).symm
  subst x
  refine ⟨Val.shl arg (.Vint (I32.add n n₁)), ?_, ?_⟩
  · exact eval_op1 ge sp e m le (.Oshlimm (I32.add n n₁)) a arg _
      harg (eval_operation_shlimm_sound ge sp m _ _)
  · exact shl_twice_lessdef arg n₁ n hn hsum

private theorem eval_shlimm_default (le : Letenv) (n : Int32)
    (a : Expr) (x : Val) (ha : EvalExpr ge sp e m le a x) :
    ∃ v, EvalExpr ge sp e m le (.Eop (.Oshlimm n) (.Econs a .Enil)) v ∧
      Val.lessdef (Val.shl x (.Vint n)) v :=
  ⟨Val.shl x (.Vint n),
    eval_op1 ge sp e m le (.Oshlimm n) a x _ ha
      (eval_operation_shlimm_sound ge sp m n x),
    .lessdef_refl _⟩

private theorem eval_shl_variable (le : Letenv) (n : Int32)
    (a : Expr) (x : Val) (ha : EvalExpr ge sp e m le a x) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop .Oshl
          (.Econs a (.Econs (.Eop (.Ointconst n) .Enil) .Enil))) v ∧
      Val.lessdef (Val.shl x (.Vint n)) v := by
  have hn : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) (.Vint n) :=
    eval_op0 ge sp e m le (.Ointconst n) _ rfl
  exact ⟨Val.shl x (.Vint n),
    eval_op2 ge sp e m le .Oshl a (.Eop (.Ointconst n) .Enil)
      x (.Vint n) _ ha hn rfl,
    .lessdef_refl _⟩

omit [ExternalCalls] in
private theorem shl_indexed_scaled (x : Val) (ofs : Int) (n : Int32)
    (hn : I32.ltu n I32.iwordsize = true) :
    Val.shl (Val.add x (.Vint (I32.repr ofs))) (.Vint n) =
      Val.add
        (Val.mul x (.Vint (I32.repr (I32.unsigned (I32.shl I32.one n)))))
        (.Vint (I32.repr (I32.unsigned (I32.shl (I32.repr ofs) n)))) := by
  cases x <;> simp only [Val.add, Val.mul, Val.shl, Archi.ptr64,
    if_true, hn, I32.repr_unsigned]
  case Vint value =>
    apply congrArg Val.Vint
    calc
      I32.shl (I32.add value (I32.repr ofs)) n =
          I32.mul (I32.add value (I32.repr ofs)) (I32.shl I32.one n) :=
        I32.shl_mul _ _
      _ = I32.add (I32.mul value (I32.shl I32.one n))
          (I32.mul (I32.repr ofs) (I32.shl I32.one n)) :=
        I32.mul_add_distr_l _ _ _
      _ = I32.add (I32.mul value (I32.shl I32.one n))
          (I32.shl (I32.repr ofs) n) := by
        exact congrArg (I32.add (I32.mul value (I32.shl I32.one n)))
          (I32.shl_mul (I32.repr ofs) n).symm

omit [ExternalCalls] in
private theorem shl_scaled_zero (x : Val) (n : Int32)
    (hn : I32.ltu n I32.iwordsize = true) :
    Val.shl x (.Vint n) =
      Val.add
        (Val.mul x (.Vint (I32.repr (I32.unsigned (I32.shl I32.one n)))))
        (.Vint (I32.repr 0)) := by
  cases x <;> simp only [Val.add, Val.mul, Val.shl, hn, if_true,
    I32.repr_unsigned]
  case Vint value =>
    apply congrArg Val.Vint
    rw [show I32.repr 0 = I32.zero by decide, I32.add_zero]
    exact I32.shl_mul value n

private theorem eval_shlimm_indexed_scaled (le : Letenv) (n : Int32)
    (ofs : Int) (a : Expr) (x : Val)
    (ha : EvalExpr ge sp e m le
      (.Eop (.Olea (.Aindexed ofs)) (.Econs a .Enil)) x)
    (hn : I32.ltu n I32.iwordsize = true) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop
          (.Olea (.Ascaled (I32.unsigned (I32.shl I32.one n))
            (I32.unsigned (I32.shl (I32.repr ofs) n))))
          (.Econs a .Enil)) v ∧
      Val.lessdef (Val.shl x (.Vint n)) v := by
  obtain ⟨arg, harg, hx⟩ := eval_lea_indexed_inv ge sp e m le ofs a x ha
  subst x
  let result := Val.add
    (Val.mul arg (.Vint (I32.repr (I32.unsigned (I32.shl I32.one n)))))
    (.Vint (I32.repr (I32.unsigned (I32.shl (I32.repr ofs) n))))
  refine ⟨result, ?_, Val.lessdef_same _ _ (shl_indexed_scaled arg ofs n hn)⟩
  apply eval_op1 ge sp e m le
    (.Olea (.Ascaled (I32.unsigned (I32.shl I32.one n))
      (I32.unsigned (I32.shl (I32.repr ofs) n)))) a arg result harg
  rfl

private theorem eval_shlimm_scaled (le : Letenv) (n : Int32)
    (a : Expr) (x : Val) (ha : EvalExpr ge sp e m le a x)
    (hn : I32.ltu n I32.iwordsize = true) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Olea (.Ascaled (I32.unsigned (I32.shl I32.one n)) 0))
          (.Econs a .Enil)) v ∧
      Val.lessdef (Val.shl x (.Vint n)) v := by
  let result := Val.add
    (Val.mul x (.Vint (I32.repr (I32.unsigned (I32.shl I32.one n)))))
    (.Vint (I32.repr 0))
  refine ⟨result, ?_, Val.lessdef_same _ _ (shl_scaled_zero x n hn)⟩
  apply eval_op1 ge sp e m le
    (.Olea (.Ascaled (I32.unsigned (I32.shl I32.one n)) 0)) a x result ha
  rfl

/-- `SelectOpproof.eval_shlimm`. -/
theorem eval_shlimm (n : Int32) :
    unary_constructor_sound ge sp e m (fun a => SelectOp.shlimm a n)
      (fun x => Val.shl x (.Vint n)) := by
  intro le a x ha
  simp only [SelectOp.shlimm]
  split <;> rename_i hzero
  · have hn : n = I32.zero := by simpa [I32.eq] using hzero
    subst n
    exact ⟨x, ha, shl_zero_lessdef x⟩
  · split <;> rename_i hout
    · exact eval_shl_variable ge sp e m le n a x ha
    · have hn : I32.ltu n I32.iwordsize = true := by
        cases hlt : I32.ltu n I32.iwordsize <;> simp [hlt] at hout ⊢
      split
      · exact eval_shlimm_const ge sp e m _ _ _ _ ha hn
      · split <;> rename_i hsum
        · exact eval_shlimm_combined ge sp e m _ _ _ _ _ ha hn hsum
        · exact eval_shlimm_default ge sp e m _ _ _ _ ha
      · split <;> rename_i hscale
        · exact eval_shlimm_indexed_scaled ge sp e m _ _ _ _ _ ha hn
        · exact eval_shlimm_default ge sp e m _ _ _ _ ha
      · split <;> rename_i hscale
        · exact eval_shlimm_scaled ge sp e m le n a x ha hn
        · exact eval_shlimm_default ge sp e m le n a x ha

omit [ExternalCalls] in
private theorem one_bits_decomp_local (n : Int32) :
    (I32.one_bits n).foldr
      (fun i acc => I32.add (I32.shl I32.one i) acc) I32.zero = n := by
  rw [I32.one_bits, List.foldr_map, List.foldr_filter]
  simp only [I32.wordsize, List.range, List.range.loop, List.foldr_cons,
    List.foldr_nil]
  simp only [I32.testbit, I32.add, I32.shl, I32.one, I32.zero, I32.repr]
  bv_decide

omit [ExternalCalls] in
private theorem mul_zero_lessdef (x : Val) :
    Val.lessdef (Val.mul x (.Vint I32.zero)) (.Vint I32.zero) := by
  cases x <;> simp only [Val.mul]
  case Vint n =>
    rw [I32.mul_zero]
    exact .lessdef_refl _
  all_goals exact .lessdef_undef _

omit [ExternalCalls] in
private theorem mul_one_lessdef (x : Val) :
    Val.lessdef (Val.mul x (.Vint I32.one)) x := by
  cases x <;> simp only [Val.mul]
  case Vint n =>
    rw [I32.mul_one]
    exact .lessdef_refl _
  all_goals exact .lessdef_undef _

private theorem eval_mulimm_base_default (le : Letenv) (n : Int32)
    (a : Expr) (x : Val) (ha : EvalExpr ge sp e m le a x) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Omulimm n) (.Econs a .Enil)) v ∧
      Val.lessdef (Val.mul x (.Vint n)) v := by
  exact ⟨Val.mul x (.Vint n),
    eval_op1 ge sp e m le (.Omulimm n) a x _ ha rfl,
    .lessdef_refl _⟩

private theorem eval_mulimm_base_single (le : Letenv) (n i : Int32)
    (a : Expr) (x : Val) (ha : EvalExpr ge sp e m le a x)
    (hbits : I32.one_bits n = [i]) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.shlimm a i) v ∧
      Val.lessdef (Val.mul x (.Vint n)) v := by
  have hi : I32.ltu i I32.iwordsize = true :=
    I32.one_bits_range n i (by simp [hbits])
  have hdecomp := one_bits_decomp_local n
  rw [hbits] at hdecomp
  simp only [List.foldr_cons, List.foldr_nil, I32.add_zero] at hdecomp
  have hpower :
      Val.shl Vone (.Vint i) = .Vint (I32.shl I32.one i) := by
    simp only [Vone, Val.shl, hi, if_true]
  have hsem : Val.mul x (.Vint n) = Val.shl x (.Vint i) := by
    rw [← hdecomp, ← hpower, Val.shl_mul]
  obtain ⟨v, hev, hless⟩ := eval_shlimm ge sp e m i le a x ha
  exact ⟨v, hev, hsem ▸ hless⟩

private theorem eval_mulimm_base_pair (le : Letenv) (n i j : Int32)
    (a : Expr) (x : Val) (ha : EvalExpr ge sp e m le a x)
    (hbits : I32.one_bits n = [i, j]) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Elet a
          (SelectOp.add
            (SelectOp.shlimm (.Eletvar 0) i)
            (SelectOp.shlimm (.Eletvar 0) j))) v ∧
      Val.lessdef (Val.mul x (.Vint n)) v := by
  have hi : I32.ltu i I32.iwordsize = true :=
    I32.one_bits_range n i (by simp [hbits])
  have hj : I32.ltu j I32.iwordsize = true :=
    I32.one_bits_range n j (by simp [hbits])
  have hdecomp := one_bits_decomp_local n
  rw [hbits] at hdecomp
  simp only [List.foldr_cons, List.foldr_nil, I32.add_zero] at hdecomp
  have hletvar : EvalExpr ge sp e m (x :: le) (.Eletvar 0) x :=
    .eval_Eletvar (x :: le) 0 x (by simp)
  obtain ⟨v₁, hev₁, hless₁⟩ :=
    eval_shlimm ge sp e m i (x :: le) (.Eletvar 0) x hletvar
  obtain ⟨v₂, hev₂, hless₂⟩ :=
    eval_shlimm ge sp e m j (x :: le) (.Eletvar 0) x hletvar
  obtain ⟨v₃, hev₃, hless₃⟩ :=
    eval_add ge sp e m (x :: le)
      (SelectOp.shlimm (.Eletvar 0) i) v₁
      (SelectOp.shlimm (.Eletvar 0) j) v₂ hev₁ hev₂
  have hpowers :
      (.Vint (I32.add (I32.shl I32.one i) (I32.shl I32.one j)) : Val) =
        Val.add (Val.shl Vone (.Vint i))
          (Val.shl Vone (.Vint j)) := by
    simp only [Vone, Val.shl, hi, hj, if_true, Val.add]
  have hsem :
      Val.mul x (.Vint n) =
        Val.add (Val.shl x (.Vint i)) (Val.shl x (.Vint j)) := by
    rw [← hdecomp, hpowers, Val.mul_add_distr_r,
      Val.shl_mul, Val.shl_mul]
  refine ⟨v₃, .eval_Elet le a _ x v₃ ha hev₃, ?_⟩
  rw [hsem]
  exact Val.lessdef_trans _ _ _
    (Val.add_lessdef _ _ _ _ hless₁ hless₂) hless₃

/-- `SelectOpproof.eval_mulimm_base`. -/
theorem eval_mulimm_base (n : Int32) :
    unary_constructor_sound ge sp e m (SelectOp.mulimm_base n)
      (fun x => Val.mul x (.Vint n)) := by
  intro le a x ha
  unfold SelectOp.mulimm_base
  generalize hbits : I32.one_bits n = bits
  cases bits with
  | nil => exact eval_mulimm_base_default ge sp e m le n a x ha
  | cons i rest =>
      cases rest with
      | nil => exact eval_mulimm_base_single ge sp e m le n i a x ha hbits
      | cons j rest =>
          cases rest with
          | nil => exact eval_mulimm_base_pair ge sp e m le n i j a x ha hbits
          | cons k rest => exact eval_mulimm_base_default ge sp e m le n a x ha

private theorem eval_mulimm_const (le : Letenv) (n n₂ : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n₂) .Enil) x) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Ointconst (I32.mul n n₂)) .Enil) v ∧
      Val.lessdef (Val.mul x (.Vint n)) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n₂) x ha
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = .Vint n₂ := hop.symm
  subst x
  refine ⟨.Vint (I32.mul n n₂),
    eval_op0 ge sp e m le (.Ointconst (I32.mul n n₂)) _ rfl, ?_⟩
  exact Val.lessdef_same _ _
    (congrArg Val.Vint (I32.mul_commut n₂ n))

private theorem eval_mulimm_indexed (le : Letenv) (n : Int32)
    (ofs : Int) (a : Expr) (x : Val)
    (ha : EvalExpr ge sp e m le
      (.Eop (.Olea (.Aindexed ofs)) (.Econs a .Enil)) x) :
    ∃ v,
      EvalExpr ge sp e m le
        (SelectOp.addimm (I32.mul n (I32.repr ofs))
          (SelectOp.mulimm_base n a)) v ∧
      Val.lessdef (Val.mul x (.Vint n)) v := by
  obtain ⟨arg, harg, hx⟩ := eval_lea_indexed_inv ge sp e m le ofs a x ha
  subst x
  obtain ⟨v₁, hev₁, hless₁⟩ :=
    eval_mulimm_base ge sp e m n le a arg harg
  obtain ⟨v₂, hev₂, hless₂⟩ :=
    eval_addimm ge sp e m (I32.mul n (I32.repr ofs)) le
      (SelectOp.mulimm_base n a) v₁ hev₁
  have hoff :
      Val.mul (.Vint (I32.repr ofs)) (.Vint n) =
        .Vint (I32.mul n (I32.repr ofs)) := by
    exact congrArg Val.Vint (I32.mul_commut (I32.repr ofs) n)
  refine ⟨v₂, hev₂, ?_⟩
  rw [Val.mul_add_distr_l, hoff]
  exact Val.lessdef_trans _ _ _
    (Val.add_lessdef _ _ _ _ hless₁ (.lessdef_refl _)) hless₂

/-- `SelectOpproof.eval_mulimm`. -/
theorem eval_mulimm (n : Int32) :
    unary_constructor_sound ge sp e m (SelectOp.mulimm n)
      (fun x => Val.mul x (.Vint n)) := by
  intro le a x ha
  simp only [SelectOp.mulimm]
  split <;> rename_i hzero
  · have hn : n = I32.zero := by simpa [I32.eq] using hzero
    subst n
    exact ⟨.Vint I32.zero,
      eval_op0 ge sp e m le (.Ointconst I32.zero) _ rfl,
      mul_zero_lessdef x⟩
  · split <;> rename_i hone
    · have hn : n = I32.one := by simpa [I32.eq] using hone
      subst n
      exact ⟨x, ha, mul_one_lessdef x⟩
    · split
      · exact eval_mulimm_const ge sp e m _ _ _ _ ha
      · exact eval_mulimm_indexed ge sp e m _ _ _ _ _ ha
      · exact eval_mulimm_base ge sp e m n le a x ha

private theorem eval_mul_left_const (le : Letenv) (n : Int32)
    (x : Val) (b : Expr) (y : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) x)
    (hb : EvalExpr ge sp e m le b y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.mulimm n b) v ∧
      Val.lessdef (Val.mul x y) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n) x ha
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = .Vint n := hop.symm
  subst x
  obtain ⟨v, hev, hless⟩ := eval_mulimm ge sp e m n le b y hb
  refine ⟨v, hev, ?_⟩
  rw [Val.mul_commut (.Vint n) y]
  exact hless

private theorem eval_mul_right_const (le : Letenv) (a : Expr) (x : Val)
    (n : Int32) (y : Val) (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.mulimm n a) v ∧
      Val.lessdef (Val.mul x y) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n) y hb
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hy : y = .Vint n := hop.symm
  subst y
  exact eval_mulimm ge sp e m n le a x ha

/-- `SelectOpproof.eval_mul`. -/
theorem eval_mul :
    binary_constructor_sound ge sp e m SelectOp.mul Val.mul := by
  intro le a x b y ha hb
  simp only [SelectOp.mul]
  split
  · exact eval_mul_left_const ge sp e m _ _ _ _ _ ha hb
  · exact eval_mul_right_const ge sp e m _ _ _ _ _ ha hb
  · exact ⟨Val.mul x y,
      eval_op2 ge sp e m le .Omul a b x y _ ha hb rfl,
      .lessdef_refl _⟩

omit [ExternalCalls] in
private theorem shru_zero_lessdef (x : Val) :
    Val.lessdef (Val.shru x (.Vint I32.zero)) x := by
  cases x <;> simp only [Val.shru]
  case Vint n =>
    simp only [show I32.ltu I32.zero I32.iwordsize = true by decide,
      if_true, I32.shru_zero]
    exact .lessdef_refl _
  all_goals exact .lessdef_undef _

omit [ExternalCalls] in
private theorem shru_twice_lessdef (x : Val) (first second : Int32)
    (hsecond : I32.ltu second I32.iwordsize = true)
    (hsum : I32.ltu (I32.add second first) I32.iwordsize = true) :
    Val.lessdef
      (Val.shru (Val.shru x (.Vint first)) (.Vint second))
      (Val.shru x (.Vint (I32.add second first))) := by
  cases x <;> simp only [Val.shru]
  case Vint n =>
    cases hfirst : I32.ltu first I32.iwordsize
    · simp only [hsum, Bool.false_eq_true, if_false, if_true]
      exact .lessdef_undef _
    · simp only [hsecond, hsum, if_true]
      apply Val.lessdef_same
      apply congrArg Val.Vint
      rw [I32.add_commut second first]
      exact I32.shru_shru n first second hfirst hsecond
        (by simpa only [I32.add_commut first second] using hsum)
  all_goals exact .lessdef_refl _

omit [ExternalCalls] in
private theorem eval_operation_shruimm (n : Int32) (x : Val) :
    eval_operation ge sp (.Oshruimm n) [x] m =
      some (Val.shru x (.Vint n)) := rfl

private theorem eval_shruimm_const (le : Letenv) (n n₁ : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n₁) .Enil) x)
    (hn : I32.ltu n I32.iwordsize = true) :
    ∃ v, EvalExpr ge sp e m le (.Eop (.Ointconst (I32.shru n₁ n)) .Enil) v ∧
      Val.lessdef (Val.shru x (.Vint n)) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n₁) x ha
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = .Vint n₁ := hop.symm
  subst x
  refine ⟨.Vint (I32.shru n₁ n), ?_, ?_⟩
  · exact .eval_Eop le (.Ointconst (I32.shru n₁ n)) .Enil [] _
      (.eval_Enil le) rfl
  · simp only [Val.shru, hn, if_true]
    exact .lessdef_refl _

private theorem eval_shruimm_combined (le : Letenv) (n n₁ : Int32)
    (a : Expr) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Oshruimm n₁) (.Econs a .Enil)) x)
    (hn : I32.ltu n I32.iwordsize = true)
    (hsum : I32.ltu (I32.add n n₁) I32.iwordsize = true) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Oshruimm (I32.add n n₁)) (.Econs a .Enil)) v ∧
      Val.lessdef (Val.shru x (.Vint n)) v := by
  obtain ⟨arg, harg, hop⟩ :=
    eval_op1_inv ge sp e m le (.Oshruimm n₁) a x ha
  rw [eval_operation_shruimm] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = Val.shru arg (.Vint n₁) := hop.symm
  subst x
  refine ⟨Val.shru arg (.Vint (I32.add n n₁)), ?_, ?_⟩
  · exact eval_op1 ge sp e m le (.Oshruimm (I32.add n n₁)) a arg _
      harg (eval_operation_shruimm ge sp m _ _)
  · exact shru_twice_lessdef arg n₁ n hn hsum

private theorem eval_shruimm_default (le : Letenv) (n : Int32)
    (a : Expr) (x : Val) (ha : EvalExpr ge sp e m le a x) :
    ∃ v, EvalExpr ge sp e m le (.Eop (.Oshruimm n) (.Econs a .Enil)) v ∧
      Val.lessdef (Val.shru x (.Vint n)) v :=
  ⟨Val.shru x (.Vint n),
    eval_op1 ge sp e m le (.Oshruimm n) a x _ ha
      (eval_operation_shruimm ge sp m n x),
    .lessdef_refl _⟩

private theorem eval_shru_variable (le : Letenv) (n : Int32)
    (a : Expr) (x : Val) (ha : EvalExpr ge sp e m le a x) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop .Oshru
          (.Econs a (.Econs (.Eop (.Ointconst n) .Enil) .Enil))) v ∧
      Val.lessdef (Val.shru x (.Vint n)) v := by
  have hn : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) (.Vint n) :=
    eval_op0 ge sp e m le (.Ointconst n) _ rfl
  exact ⟨Val.shru x (.Vint n),
    eval_op2 ge sp e m le .Oshru a (.Eop (.Ointconst n) .Enil)
      x (.Vint n) _ ha hn rfl,
    .lessdef_refl _⟩

/-- `SelectOpproof.eval_shruimm`. -/
theorem eval_shruimm (n : Int32) :
    unary_constructor_sound ge sp e m (fun a => SelectOp.shruimm a n)
      (fun x => Val.shru x (.Vint n)) := by
  intro le a x ha
  simp only [SelectOp.shruimm]
  split <;> rename_i hzero
  · have hn : n = I32.zero := by simpa [I32.eq] using hzero
    subst n
    exact ⟨x, ha, shru_zero_lessdef x⟩
  · split <;> rename_i hout
    · exact eval_shru_variable ge sp e m le n a x ha
    · have hn : I32.ltu n I32.iwordsize = true := by
        cases hlt : I32.ltu n I32.iwordsize <;> simp [hlt] at hout ⊢
      split
      · exact eval_shruimm_const ge sp e m _ _ _ _ ha hn
      · split <;> rename_i hsum
        · exact eval_shruimm_combined ge sp e m _ _ _ _ _ ha hn hsum
        · exact eval_shruimm_default ge sp e m _ _ _ _ ha
      · exact eval_shruimm_default ge sp e m le n a x ha

omit [ExternalCalls] in
private theorem shr_zero_lessdef (x : Val) :
    Val.lessdef (Val.shr x (.Vint I32.zero)) x := by
  cases x <;> simp only [Val.shr]
  case Vint n =>
    simp only [show I32.ltu I32.zero I32.iwordsize = true by decide,
      if_true, I32.shr_zero]
    exact .lessdef_refl _
  all_goals exact .lessdef_undef _

omit [ExternalCalls] in
private theorem shr_twice_lessdef (x : Val) (first second : Int32)
    (hsecond : I32.ltu second I32.iwordsize = true)
    (hsum : I32.ltu (I32.add second first) I32.iwordsize = true) :
    Val.lessdef
      (Val.shr (Val.shr x (.Vint first)) (.Vint second))
      (Val.shr x (.Vint (I32.add second first))) := by
  cases x <;> simp only [Val.shr]
  case Vint n =>
    cases hfirst : I32.ltu first I32.iwordsize
    · simp only [hsum, Bool.false_eq_true, if_false, if_true]
      exact .lessdef_undef _
    · simp only [hsecond, hsum, if_true]
      apply Val.lessdef_same
      apply congrArg Val.Vint
      rw [I32.add_commut second first]
      exact I32.shr_shr n first second hfirst hsecond
        (by simpa only [I32.add_commut first second] using hsum)
  all_goals exact .lessdef_refl _

omit [ExternalCalls] in
private theorem eval_operation_shrimm (n : Int32) (x : Val) :
    eval_operation ge sp (.Oshrimm n) [x] m =
      some (Val.shr x (.Vint n)) := rfl

private theorem eval_shrimm_const (le : Letenv) (n n₁ : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n₁) .Enil) x)
    (hn : I32.ltu n I32.iwordsize = true) :
    ∃ v, EvalExpr ge sp e m le (.Eop (.Ointconst (I32.shr n₁ n)) .Enil) v ∧
      Val.lessdef (Val.shr x (.Vint n)) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n₁) x ha
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = .Vint n₁ := hop.symm
  subst x
  refine ⟨.Vint (I32.shr n₁ n), ?_, ?_⟩
  · exact .eval_Eop le (.Ointconst (I32.shr n₁ n)) .Enil [] _
      (.eval_Enil le) rfl
  · simp only [Val.shr, hn, if_true]
    exact .lessdef_refl _

private theorem eval_shrimm_combined (le : Letenv) (n n₁ : Int32)
    (a : Expr) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Oshrimm n₁) (.Econs a .Enil)) x)
    (hn : I32.ltu n I32.iwordsize = true)
    (hsum : I32.ltu (I32.add n n₁) I32.iwordsize = true) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Oshrimm (I32.add n n₁)) (.Econs a .Enil)) v ∧
      Val.lessdef (Val.shr x (.Vint n)) v := by
  obtain ⟨arg, harg, hop⟩ :=
    eval_op1_inv ge sp e m le (.Oshrimm n₁) a x ha
  rw [eval_operation_shrimm] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = Val.shr arg (.Vint n₁) := hop.symm
  subst x
  refine ⟨Val.shr arg (.Vint (I32.add n n₁)), ?_, ?_⟩
  · exact eval_op1 ge sp e m le (.Oshrimm (I32.add n n₁)) a arg _
      harg (eval_operation_shrimm ge sp m _ _)
  · exact shr_twice_lessdef arg n₁ n hn hsum

private theorem eval_shrimm_default (le : Letenv) (n : Int32)
    (a : Expr) (x : Val) (ha : EvalExpr ge sp e m le a x) :
    ∃ v, EvalExpr ge sp e m le (.Eop (.Oshrimm n) (.Econs a .Enil)) v ∧
      Val.lessdef (Val.shr x (.Vint n)) v :=
  ⟨Val.shr x (.Vint n),
    eval_op1 ge sp e m le (.Oshrimm n) a x _ ha
      (eval_operation_shrimm ge sp m n x),
    .lessdef_refl _⟩

private theorem eval_shr_variable (le : Letenv) (n : Int32)
    (a : Expr) (x : Val) (ha : EvalExpr ge sp e m le a x) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop .Oshr
          (.Econs a (.Econs (.Eop (.Ointconst n) .Enil) .Enil))) v ∧
      Val.lessdef (Val.shr x (.Vint n)) v := by
  have hn : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) (.Vint n) :=
    eval_op0 ge sp e m le (.Ointconst n) _ rfl
  exact ⟨Val.shr x (.Vint n),
    eval_op2 ge sp e m le .Oshr a (.Eop (.Ointconst n) .Enil)
      x (.Vint n) _ ha hn rfl,
    .lessdef_refl _⟩

/-- `SelectOpproof.eval_shrimm`. -/
theorem eval_shrimm (n : Int32) :
    unary_constructor_sound ge sp e m (fun a => SelectOp.shrimm a n)
      (fun x => Val.shr x (.Vint n)) := by
  intro le a x ha
  simp only [SelectOp.shrimm]
  split <;> rename_i hzero
  · have hn : n = I32.zero := by simpa [I32.eq] using hzero
    subst n
    exact ⟨x, ha, shr_zero_lessdef x⟩
  · split <;> rename_i hout
    · exact eval_shr_variable ge sp e m le n a x ha
    · have hn : I32.ltu n I32.iwordsize = true := by
        cases hlt : I32.ltu n I32.iwordsize <;> simp [hlt] at hout ⊢
      split
      · exact eval_shrimm_const ge sp e m _ _ _ _ ha hn
      · split <;> rename_i hsum
        · exact eval_shrimm_combined ge sp e m _ _ _ _ _ ha hn hsum
        · exact eval_shrimm_default ge sp e m _ _ _ _ ha
      · exact eval_shrimm_default ge sp e m le n a x ha

/-! ## Exclusive-or smart constructors -/

omit [ExternalCalls] in
private theorem xor_zero_lessdef (x : Val) :
    Val.lessdef (Val.xor x (.Vint I32.zero)) x := by
  cases x <;> simp only [Val.xor]
  case Vint n =>
    rw [I32.xor_zero]
    exact .lessdef_refl _
  all_goals exact .lessdef_undef _

private theorem eval_xorimm_const (le : Letenv) (n n₂ : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n₂) .Enil) x) :
    ∃ v, EvalExpr ge sp e m le (.Eop (.Ointconst (I32.xor n n₂)) .Enil) v ∧
      Val.lessdef (Val.xor x (.Vint n)) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n₂) x ha
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = .Vint n₂ := hop.symm
  subst x
  refine ⟨.Vint (I32.xor n n₂), ?_, ?_⟩
  · exact .eval_Eop le (.Ointconst (I32.xor n n₂)) .Enil [] _
      (.eval_Enil le) rfl
  · apply Val.lessdef_same
    exact congrArg Val.Vint (I32.xor_commut n₂ n)

private theorem eval_xorimm_nested (le : Letenv) (n n₂ : Int32)
    (a : Expr) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Oxorimm n₂) (.Econs a .Enil)) x) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Oxorimm (I32.xor n n₂)) (.Econs a .Enil)) v ∧
      Val.lessdef (Val.xor x (.Vint n)) v := by
  obtain ⟨arg, harg, hop⟩ :=
    eval_op1_inv ge sp e m le (.Oxorimm n₂) a x ha
  rw [eval_operation_xorimm] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = Val.xor arg (.Vint n₂) := hop.symm
  subst x
  refine ⟨Val.xor arg (.Vint (I32.xor n n₂)), ?_, ?_⟩
  · exact eval_op1 ge sp e m le (.Oxorimm (I32.xor n n₂)) a arg _ harg
      (eval_operation_xorimm ge sp m _ _)
  · rw [Val.xor_assoc, Val.xor_commut (.Vint n₂) (.Vint n)]
    exact .lessdef_refl _

private theorem eval_xorimm_not (le : Letenv) (n : Int32)
    (a : Expr) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop .Onot (.Econs a .Enil)) x) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Oxorimm (I32.not n)) (.Econs a .Enil)) v ∧
      Val.lessdef (Val.xor x (.Vint n)) v := by
  obtain ⟨arg, harg, hop⟩ := eval_op1_inv ge sp e m le .Onot a x ha
  have honot : eval_operation ge sp .Onot [arg] m = some (Val.notint arg) := rfl
  rw [honot] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = Val.notint arg := hop.symm
  subst x
  refine ⟨Val.xor arg (.Vint (I32.not n)), ?_, ?_⟩
  · exact eval_op1 ge sp e m le (.Oxorimm (I32.not n)) a arg _ harg
      (eval_operation_xorimm ge sp m _ _)
  · rw [Val.not_xor, Val.xor_assoc,
      Val.xor_commut (.Vint I32.mone) (.Vint n)]
    exact .lessdef_refl _

/-- `SelectOpproof.eval_xorimm`. -/
theorem eval_xorimm (n : Int32) :
    unary_constructor_sound ge sp e m (SelectOp.xorimm n)
      (fun x => Val.xor x (.Vint n)) := by
  intro le a x ha
  simp only [SelectOp.xorimm]
  split <;> rename_i hzero
  · have hn : n = I32.zero := by simpa [I32.eq] using hzero
    subst n
    exact ⟨x, ha, xor_zero_lessdef x⟩
  · split
    · exact eval_xorimm_const ge sp e m _ _ _ _ ha
    · exact eval_xorimm_nested ge sp e m _ _ _ _ _ ha
    · exact eval_xorimm_not ge sp e m _ _ _ _ ha
    · exact ⟨Val.xor x (.Vint n),
        eval_op1 ge sp e m le (.Oxorimm n) a x _ ha
          (eval_operation_xorimm ge sp m n x),
        .lessdef_refl _⟩

private theorem eval_xor_left_const (le : Letenv) (n : Int32)
    (x : Val) (b : Expr) (y : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) x)
    (hb : EvalExpr ge sp e m le b y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.xorimm n b) v ∧
      Val.lessdef (Val.xor x y) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n) x ha
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = .Vint n := hop.symm
  subst x
  obtain ⟨v, hev, hless⟩ := eval_xorimm ge sp e m n le b y hb
  refine ⟨v, hev, ?_⟩
  rw [Val.xor_commut (.Vint n) y]
  exact hless

private theorem eval_xor_right_const (le : Letenv) (a : Expr) (x : Val)
    (n : Int32) (y : Val) (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.xorimm n a) v ∧
      Val.lessdef (Val.xor x y) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n) y hb
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hy : y = .Vint n := hop.symm
  subst y
  exact eval_xorimm ge sp e m n le a x ha

/-- `SelectOpproof.eval_xor`. -/
theorem eval_xor :
    binary_constructor_sound ge sp e m SelectOp.xor Val.xor := by
  intro le a x b y ha hb
  simp only [SelectOp.xor]
  split
  · exact eval_xor_left_const ge sp e m _ _ _ _ _ ha hb
  · exact eval_xor_right_const ge sp e m _ _ _ _ _ ha hb
  · exact ⟨Val.xor x y,
      eval_op2 ge sp e m le .Oxor a b x y _ ha hb rfl,
      .lessdef_refl _⟩

/-! ## Inclusive-or immediate constructor -/

omit [ExternalCalls] in
private theorem or_zero_lessdef (x : Val) :
    Val.lessdef (Val.or x (.Vint I32.zero)) x := by
  cases x <;> simp only [Val.or]
  case Vint n =>
    rw [I32.or_zero]
    exact .lessdef_refl _
  all_goals exact .lessdef_undef _

omit [ExternalCalls] in
private theorem or_mone_lessdef (x : Val) :
    Val.lessdef (Val.or x (.Vint I32.mone)) (.Vint I32.mone) := by
  cases x <;> simp only [Val.or]
  case Vint n =>
    rw [I32.or_mone]
    exact .lessdef_refl _
  all_goals exact .lessdef_undef _

omit [ExternalCalls] in
private theorem eval_operation_orimm (n : Int32) (x : Val) :
    eval_operation ge sp (.Oorimm n) [x] m =
      some (Val.or x (.Vint n)) := rfl

private theorem eval_orimm_const (le : Letenv) (n n₂ : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n₂) .Enil) x) :
    ∃ v, EvalExpr ge sp e m le (.Eop (.Ointconst (I32.or n n₂)) .Enil) v ∧
      Val.lessdef (Val.or x (.Vint n)) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n₂) x ha
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = .Vint n₂ := hop.symm
  subst x
  refine ⟨.Vint (I32.or n n₂), ?_, ?_⟩
  · exact .eval_Eop le (.Ointconst (I32.or n n₂)) .Enil [] _
      (.eval_Enil le) rfl
  · apply Val.lessdef_same
    exact congrArg Val.Vint (I32.or_commut n₂ n)

private theorem eval_orimm_nested (le : Letenv) (n n₂ : Int32)
    (a : Expr) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Oorimm n₂) (.Econs a .Enil)) x) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Oorimm (I32.or n n₂)) (.Econs a .Enil)) v ∧
      Val.lessdef (Val.or x (.Vint n)) v := by
  obtain ⟨arg, harg, hop⟩ :=
    eval_op1_inv ge sp e m le (.Oorimm n₂) a x ha
  rw [eval_operation_orimm] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = Val.or arg (.Vint n₂) := hop.symm
  subst x
  refine ⟨Val.or arg (.Vint (I32.or n n₂)), ?_, ?_⟩
  · exact eval_op1 ge sp e m le (.Oorimm (I32.or n n₂)) a arg _ harg
      (eval_operation_orimm ge sp m _ _)
  · rw [Val.or_assoc, Val.or_commut (.Vint n₂) (.Vint n)]
    exact .lessdef_refl _

/-- `SelectOpproof.eval_orimm`. -/
theorem eval_orimm (n : Int32) :
    unary_constructor_sound ge sp e m (SelectOp.orimm n)
      (fun x => Val.or x (.Vint n)) := by
  intro le a x ha
  simp only [SelectOp.orimm]
  split <;> rename_i hzero
  · have hn : n = I32.zero := by simpa [I32.eq] using hzero
    subst n
    exact ⟨x, ha, or_zero_lessdef x⟩
  · split <;> rename_i hmone
    · have hn : n = I32.mone := by simpa [I32.eq] using hmone
      subst n
      exact ⟨.Vint I32.mone,
        eval_op0 ge sp e m le (.Ointconst I32.mone) _ rfl,
        or_mone_lessdef x⟩
    · split
      · exact eval_orimm_const ge sp e m _ _ _ _ ha
      · exact eval_orimm_nested ge sp e m _ _ _ _ _ ha
      · exact ⟨Val.or x (.Vint n),
          eval_op1 ge sp e m le (.Oorimm n) a x _ ha
            (eval_operation_orimm ge sp m n x),
          .lessdef_refl _⟩

/-- `SelectOpproof.eval_same_expr`. -/
theorem eval_same_expr (a₁ a₂ : Expr) (le : Letenv) (v₁ v₂ : Val)
    (hsame : SelectOp.same_expr_pure a₁ a₂ = true)
    (ha₁ : EvalExpr ge sp e m le a₁ v₁)
    (ha₂ : EvalExpr ge sp e m le a₂ v₂) :
    a₁ = a₂ ∧ v₁ = v₂ := by
  cases a₁ <;> cases a₂ <;>
    simp only [SelectOp.same_expr_pure, Bool.false_eq_true] at hsame
  rename_i id₁ id₂
  have hid : id₁ = id₂ := of_decide_eq_true hsame
  subst id₂
  refine ⟨rfl, ?_⟩
  cases ha₁ with
  | eval_Evar _ _ _ hget₁ =>
      cases ha₂ with
      | eval_Evar _ _ _ hget₂ =>
          rw [hget₁] at hget₂
          exact Option.some.inj hget₂

omit [ExternalCalls] in
/-- `SelectOpproof.int_add_sub_eq`. -/
theorem int_add_sub_eq (x y z : Int32) (h : I32.add x y = z) :
    I32.sub z x = y := by
  subst z
  rw [I32.sub_add_l, I32.sub_idem, I32.add_zero_l]

omit [ExternalCalls] in
private theorem or_shift_ror_lessdef (x : Val) (left right : Int32)
    (hsum : I32.add left right = I32.iwordsize) :
    Val.lessdef
      (Val.or (Val.shl x (.Vint left)) (Val.shru x (.Vint right)))
      (Val.ror x (.Vint right)) := by
  cases x <;> simp only [Val.shl, Val.shru, Val.or, Val.ror]
  case Vint n =>
    cases hleft : I32.ltu left I32.iwordsize
    · simp only [Bool.false_eq_true, if_false]
      exact .lessdef_undef _
    · cases hright : I32.ltu right I32.iwordsize
      · simp only [Bool.false_eq_true, if_false]
        exact .lessdef_undef _
      · simp only [if_true]
        apply Val.lessdef_same
        exact congrArg Val.Vint (I32.or_ror n left right hleft hright hsum).symm
  all_goals exact .lessdef_refl _

omit [ExternalCalls] in
private theorem eval_operation_shlimm (n : Int32) (x : Val) :
    eval_operation ge sp (.Oshlimm n) [x] m =
      some (Val.shl x (.Vint n)) := rfl

omit [ExternalCalls] in
private theorem eval_operation_rorimm (n : Int32) (x : Val) :
    eval_operation ge sp (.Ororimm n) [x] m =
      some (Val.ror x (.Vint n)) := rfl

omit [ExternalCalls] in
private theorem eval_operation_shldimm (n : Int32) (x y : Val) :
    eval_operation ge sp (.Oshldimm n) [x, y] m =
      some (Val.or (Val.shl x (.Vint n))
        (Val.shru y (.Vint (I32.sub I32.iwordsize n)))) := rfl

private theorem eval_or_shift_ror (le : Letenv) (n₁ n₂ : Int32)
    (a₁ a₂ : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le
      (.Eop (.Oshlimm n₁) (.Econs a₁ .Enil)) x)
    (hb : EvalExpr ge sp e m le
      (.Eop (.Oshruimm n₂) (.Econs a₂ .Enil)) y)
    (hsum : I32.eq (I32.add n₁ n₂) I32.iwordsize = true)
    (hsame : SelectOp.same_expr_pure a₁ a₂ = true) :
    ∃ v, EvalExpr ge sp e m le (.Eop (.Ororimm n₂) (.Econs a₁ .Enil)) v ∧
      Val.lessdef (Val.or x y) v := by
  obtain ⟨v₁, ha₁, hop₁⟩ :=
    eval_op1_inv ge sp e m le (.Oshlimm n₁) a₁ x ha
  obtain ⟨v₂, ha₂, hop₂⟩ :=
    eval_op1_inv ge sp e m le (.Oshruimm n₂) a₂ y hb
  rw [eval_operation_shlimm] at hop₁
  rw [eval_operation_shruimm] at hop₂
  simp only [Option.some.injEq] at hop₁ hop₂
  have hx : x = Val.shl v₁ (.Vint n₁) := hop₁.symm
  have hy : y = Val.shru v₂ (.Vint n₂) := hop₂.symm
  obtain ⟨heq, hv⟩ := eval_same_expr ge sp e m a₁ a₂ le v₁ v₂
    hsame ha₁ ha₂
  subst a₂
  subst v₂
  subst x
  subst y
  have hsum' : I32.add n₁ n₂ = I32.iwordsize := by
    simpa [I32.eq] using hsum
  refine ⟨Val.ror v₁ (.Vint n₂), ?_, ?_⟩
  · exact eval_op1 ge sp e m le (.Ororimm n₂) a₁ v₁ _ ha₁
      (eval_operation_rorimm ge sp m n₂ v₁)
  · exact or_shift_ror_lessdef v₁ n₁ n₂ hsum'

private theorem eval_or_shift_shld (le : Letenv) (n₁ n₂ : Int32)
    (a₁ a₂ : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le
      (.Eop (.Oshlimm n₁) (.Econs a₁ .Enil)) x)
    (hb : EvalExpr ge sp e m le
      (.Eop (.Oshruimm n₂) (.Econs a₂ .Enil)) y)
    (hsum : I32.eq (I32.add n₁ n₂) I32.iwordsize = true) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Oshldimm n₁) (.Econs a₁ (.Econs a₂ .Enil))) v ∧
      Val.lessdef (Val.or x y) v := by
  obtain ⟨v₁, ha₁, hop₁⟩ :=
    eval_op1_inv ge sp e m le (.Oshlimm n₁) a₁ x ha
  obtain ⟨v₂, ha₂, hop₂⟩ :=
    eval_op1_inv ge sp e m le (.Oshruimm n₂) a₂ y hb
  rw [eval_operation_shlimm] at hop₁
  rw [eval_operation_shruimm] at hop₂
  simp only [Option.some.injEq] at hop₁ hop₂
  have hx : x = Val.shl v₁ (.Vint n₁) := hop₁.symm
  have hy : y = Val.shru v₂ (.Vint n₂) := hop₂.symm
  subst x
  subst y
  have hsum' : I32.add n₁ n₂ = I32.iwordsize := by
    simpa [I32.eq] using hsum
  let result := Val.or (Val.shl v₁ (.Vint n₁))
    (Val.shru v₂ (.Vint (I32.sub I32.iwordsize n₁)))
  refine ⟨result, ?_, ?_⟩
  · exact eval_op2 ge sp e m le (.Oshldimm n₁) a₁ a₂ v₁ v₂
      result ha₁ ha₂ (eval_operation_shldimm ge sp m n₁ v₁ v₂)
  · apply Val.lessdef_same
    simp only [result]
    rw [int_add_sub_eq n₁ n₂ I32.iwordsize hsum']

private theorem eval_or_shift_ror_rev (le : Letenv) (n₁ n₂ : Int32)
    (a₁ a₂ : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le
      (.Eop (.Oshruimm n₂) (.Econs a₂ .Enil)) x)
    (hb : EvalExpr ge sp e m le
      (.Eop (.Oshlimm n₁) (.Econs a₁ .Enil)) y)
    (hsum : I32.eq (I32.add n₁ n₂) I32.iwordsize = true)
    (hsame : SelectOp.same_expr_pure a₁ a₂ = true) :
    ∃ v, EvalExpr ge sp e m le (.Eop (.Ororimm n₂) (.Econs a₁ .Enil)) v ∧
      Val.lessdef (Val.or x y) v := by
  obtain ⟨v₂, ha₂, hop₂⟩ :=
    eval_op1_inv ge sp e m le (.Oshruimm n₂) a₂ x ha
  obtain ⟨v₁, ha₁, hop₁⟩ :=
    eval_op1_inv ge sp e m le (.Oshlimm n₁) a₁ y hb
  rw [eval_operation_shruimm] at hop₂
  rw [eval_operation_shlimm] at hop₁
  simp only [Option.some.injEq] at hop₁ hop₂
  have hx : x = Val.shru v₂ (.Vint n₂) := hop₂.symm
  have hy : y = Val.shl v₁ (.Vint n₁) := hop₁.symm
  obtain ⟨heq, hv⟩ := eval_same_expr ge sp e m a₁ a₂ le v₁ v₂
    hsame ha₁ ha₂
  subst a₂
  subst v₂
  subst x
  subst y
  have hsum' : I32.add n₁ n₂ = I32.iwordsize := by
    simpa [I32.eq] using hsum
  refine ⟨Val.ror v₁ (.Vint n₂), ?_, ?_⟩
  · exact eval_op1 ge sp e m le (.Ororimm n₂) a₁ v₁ _ ha₁
      (eval_operation_rorimm ge sp m n₂ v₁)
  · rw [Val.or_commut]
    exact or_shift_ror_lessdef v₁ n₁ n₂ hsum'

private theorem eval_or_shift_shld_rev (le : Letenv) (n₁ n₂ : Int32)
    (a₁ a₂ : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le
      (.Eop (.Oshruimm n₂) (.Econs a₂ .Enil)) x)
    (hb : EvalExpr ge sp e m le
      (.Eop (.Oshlimm n₁) (.Econs a₁ .Enil)) y)
    (hsum : I32.eq (I32.add n₁ n₂) I32.iwordsize = true) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Oshldimm n₁) (.Econs a₁ (.Econs a₂ .Enil))) v ∧
      Val.lessdef (Val.or x y) v := by
  obtain ⟨v₂, ha₂, hop₂⟩ :=
    eval_op1_inv ge sp e m le (.Oshruimm n₂) a₂ x ha
  obtain ⟨v₁, ha₁, hop₁⟩ :=
    eval_op1_inv ge sp e m le (.Oshlimm n₁) a₁ y hb
  rw [eval_operation_shruimm] at hop₂
  rw [eval_operation_shlimm] at hop₁
  simp only [Option.some.injEq] at hop₁ hop₂
  have hx : x = Val.shru v₂ (.Vint n₂) := hop₂.symm
  have hy : y = Val.shl v₁ (.Vint n₁) := hop₁.symm
  subst x
  subst y
  have hsum' : I32.add n₁ n₂ = I32.iwordsize := by
    simpa [I32.eq] using hsum
  let result := Val.or (Val.shl v₁ (.Vint n₁))
    (Val.shru v₂ (.Vint (I32.sub I32.iwordsize n₁)))
  refine ⟨result, ?_, ?_⟩
  · exact eval_op2 ge sp e m le (.Oshldimm n₁) a₁ a₂ v₁ v₂
      result ha₁ ha₂ (eval_operation_shldimm ge sp m n₁ v₁ v₂)
  · apply Val.lessdef_same
    simp only [result]
    rw [int_add_sub_eq n₁ n₂ I32.iwordsize hsum', Val.or_commut]

private theorem eval_or_left_const (le : Letenv) (n : Int32)
    (x : Val) (b : Expr) (y : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) x)
    (hb : EvalExpr ge sp e m le b y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.orimm n b) v ∧
      Val.lessdef (Val.or x y) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n) x ha
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = .Vint n := hop.symm
  subst x
  obtain ⟨v, hev, hless⟩ := eval_orimm ge sp e m n le b y hb
  refine ⟨v, hev, ?_⟩
  rw [Val.or_commut (.Vint n) y]
  exact hless

private theorem eval_or_right_const (le : Letenv) (a : Expr) (x : Val)
    (n : Int32) (y : Val) (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.orimm n a) v ∧
      Val.lessdef (Val.or x y) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n) y hb
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hy : y = .Vint n := hop.symm
  subst y
  exact eval_orimm ge sp e m n le a x ha

private theorem eval_or_default (le : Letenv) (a b : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y) :
    ∃ v, EvalExpr ge sp e m le (.Eop .Oor (.Econs a (.Econs b .Enil))) v ∧
      Val.lessdef (Val.or x y) v :=
  ⟨Val.or x y, eval_op2 ge sp e m le .Oor a b x y _ ha hb rfl,
    .lessdef_refl _⟩

/-- `SelectOpproof.eval_or`. -/
theorem eval_or :
    binary_constructor_sound ge sp e m SelectOp.or Val.or := by
  intro le a x b y ha hb
  simp only [SelectOp.or]
  split
  · exact eval_or_left_const ge sp e m _ _ _ _ _ ha hb
  · exact eval_or_right_const ge sp e m _ _ _ _ _ ha hb
  · split <;> rename_i hsum
    · split <;> rename_i hsame
      · exact eval_or_shift_ror ge sp e m _ _ _ _ _ _ _ ha hb hsum hsame
      · exact eval_or_shift_shld ge sp e m _ _ _ _ _ _ _ ha hb hsum
    · exact eval_or_default ge sp e m _ _ _ _ _ ha hb
  · split <;> rename_i hsum
    · split <;> rename_i hsame
      · exact eval_or_shift_ror_rev ge sp e m _ _ _ _ _ _ _ ha hb hsum hsame
      · exact eval_or_shift_shld_rev ge sp e m _ _ _ _ _ _ _ ha hb hsum
    · exact eval_or_default ge sp e m _ _ _ _ _ ha hb
  · exact eval_or_default ge sp e m le a b x y ha hb

/-! ## Bitwise-and smart constructors -/

omit [ExternalCalls] in
private theorem and_zero_lessdef (x : Val) :
    Val.lessdef (Val.and x (.Vint I32.zero)) (.Vint I32.zero) := by
  cases x <;> simp only [Val.and]
  case Vint n =>
    rw [I32.and_zero]
    exact .lessdef_refl _
  all_goals exact .lessdef_undef _

omit [ExternalCalls] in
private theorem and_mone_lessdef (x : Val) :
    Val.lessdef (Val.and x (.Vint I32.mone)) x := by
  cases x <;> simp only [Val.and]
  case Vint n =>
    rw [I32.and_mone]
    exact .lessdef_refl _
  all_goals exact .lessdef_undef _

omit [ExternalCalls] in
private theorem eval_operation_andimm (n : Int32) (x : Val) :
    eval_operation ge sp (.Oandimm n) [x] m =
      some (Val.and x (.Vint n)) := rfl

private theorem eval_andimm_const (le : Letenv) (n n₂ : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n₂) .Enil) x) :
    ∃ v, EvalExpr ge sp e m le (.Eop (.Ointconst (I32.and n n₂)) .Enil) v ∧
      Val.lessdef (Val.and x (.Vint n)) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n₂) x ha
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = .Vint n₂ := hop.symm
  subst x
  refine ⟨.Vint (I32.and n n₂), ?_, ?_⟩
  · exact .eval_Eop le (.Ointconst (I32.and n n₂)) .Enil [] _
      (.eval_Enil le) rfl
  · apply Val.lessdef_same
    exact congrArg Val.Vint (I32.and_commut n₂ n)

private theorem eval_andimm_nested (le : Letenv) (n n₂ : Int32)
    (a : Expr) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Oandimm n₂) (.Econs a .Enil)) x) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Oandimm (I32.and n n₂)) (.Econs a .Enil)) v ∧
      Val.lessdef (Val.and x (.Vint n)) v := by
  obtain ⟨arg, harg, hop⟩ :=
    eval_op1_inv ge sp e m le (.Oandimm n₂) a x ha
  rw [eval_operation_andimm] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = Val.and arg (.Vint n₂) := hop.symm
  subst x
  refine ⟨Val.and arg (.Vint (I32.and n n₂)), ?_, ?_⟩
  · exact eval_op1 ge sp e m le (.Oandimm (I32.and n n₂)) a arg _ harg
      (eval_operation_andimm ge sp m _ _)
  · rw [Val.and_assoc, Val.and_commut (.Vint n₂) (.Vint n)]
    exact .lessdef_refl _

private theorem eval_andimm_cast8 (le : Letenv) (n : Int32)
    (a : Expr) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop .Ocast8unsigned (.Econs a .Enil)) x) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Oandimm (I32.and n (I32.repr 255))) (.Econs a .Enil)) v ∧
      Val.lessdef (Val.and x (.Vint n)) v := by
  obtain ⟨arg, harg, hop⟩ :=
    eval_op1_inv ge sp e m le .Ocast8unsigned a x ha
  have hcast : eval_operation ge sp .Ocast8unsigned [arg] m =
      some (Val.zero_ext 8 arg) := rfl
  rw [hcast] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = Val.zero_ext 8 arg := hop.symm
  subst x
  refine ⟨Val.and arg (.Vint (I32.and n (I32.repr 255))), ?_, ?_⟩
  · exact eval_op1 ge sp e m le (.Oandimm (I32.and n (I32.repr 255)))
      a arg _ harg (eval_operation_andimm ge sp m _ _)
  · rw [Val.zero_ext_and]
    have hmask : I32.repr (((2 ^ 8 - 1 : Nat) : Int)) = I32.repr 255 := by
      exact congrArg I32.repr (by decide)
    rw [hmask, Val.and_assoc,
      Val.and_commut (.Vint (I32.repr 255)) (.Vint n)]
    exact .lessdef_refl _

private theorem eval_andimm_cast16 (le : Letenv) (n : Int32)
    (a : Expr) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop .Ocast16unsigned (.Econs a .Enil)) x) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Oandimm (I32.and n (I32.repr 65535))) (.Econs a .Enil)) v ∧
      Val.lessdef (Val.and x (.Vint n)) v := by
  obtain ⟨arg, harg, hop⟩ :=
    eval_op1_inv ge sp e m le .Ocast16unsigned a x ha
  have hcast : eval_operation ge sp .Ocast16unsigned [arg] m =
      some (Val.zero_ext 16 arg) := rfl
  rw [hcast] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = Val.zero_ext 16 arg := hop.symm
  subst x
  refine ⟨Val.and arg (.Vint (I32.and n (I32.repr 65535))), ?_, ?_⟩
  · exact eval_op1 ge sp e m le (.Oandimm (I32.and n (I32.repr 65535)))
      a arg _ harg (eval_operation_andimm ge sp m _ _)
  · rw [Val.zero_ext_and]
    have hmask : I32.repr (((2 ^ 16 - 1 : Nat) : Int)) = I32.repr 65535 := by
      exact congrArg I32.repr (by decide)
    rw [hmask, Val.and_assoc,
      Val.and_commut (.Vint (I32.repr 65535)) (.Vint n)]
    exact .lessdef_refl _

/-- `SelectOpproof.eval_andimm`. -/
theorem eval_andimm (n : Int32) :
    unary_constructor_sound ge sp e m (SelectOp.andimm n)
      (fun x => Val.and x (.Vint n)) := by
  intro le a x ha
  simp only [SelectOp.andimm]
  split <;> rename_i hzero
  · have hn : n = I32.zero := by simpa [I32.eq] using hzero
    subst n
    exact ⟨.Vint I32.zero,
      eval_op0 ge sp e m le (.Ointconst I32.zero) _ rfl,
      and_zero_lessdef x⟩
  · split <;> rename_i hmone
    · have hn : n = I32.mone := by simpa [I32.eq] using hmone
      subst n
      exact ⟨x, ha, and_mone_lessdef x⟩
    · split
      · exact eval_andimm_const ge sp e m _ _ _ _ ha
      · exact eval_andimm_nested ge sp e m _ _ _ _ _ ha
      · exact eval_andimm_cast8 ge sp e m _ _ _ _ ha
      · exact eval_andimm_cast16 ge sp e m _ _ _ _ ha
      · exact ⟨Val.and x (.Vint n),
          eval_op1 ge sp e m le (.Oandimm n) a x _ ha
            (eval_operation_andimm ge sp m n x),
          .lessdef_refl _⟩

private theorem eval_and_left_const (le : Letenv) (n : Int32)
    (x : Val) (b : Expr) (y : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) x)
    (hb : EvalExpr ge sp e m le b y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.andimm n b) v ∧
      Val.lessdef (Val.and x y) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n) x ha
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = .Vint n := hop.symm
  subst x
  obtain ⟨v, hev, hless⟩ := eval_andimm ge sp e m n le b y hb
  refine ⟨v, hev, ?_⟩
  rw [Val.and_commut (.Vint n) y]
  exact hless

private theorem eval_and_right_const (le : Letenv) (a : Expr) (x : Val)
    (n : Int32) (y : Val) (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.andimm n a) v ∧
      Val.lessdef (Val.and x y) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n) y hb
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hy : y = .Vint n := hop.symm
  subst y
  exact eval_andimm ge sp e m n le a x ha

/-- `SelectOpproof.eval_and`. -/
theorem eval_and :
    binary_constructor_sound ge sp e m SelectOp.and Val.and := by
  intro le a x b y ha hb
  simp only [SelectOp.and]
  split
  · exact eval_and_left_const ge sp e m _ _ _ _ _ ha hb
  · exact eval_and_right_const ge sp e m _ _ _ _ _ ha hb
  · exact ⟨Val.and x y,
      eval_op2 ge sp e m le .Oand a b x y _ ha hb rfl,
      .lessdef_refl _⟩

/-! ## General shifts -/

private theorem eval_shl_right_const (le : Letenv) (a : Expr) (x : Val)
    (n : Int32) (y : Val) (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.shlimm a n) v ∧
      Val.lessdef (Val.shl x y) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n) y hb
  rw [eval_operation_intconst] at hop
  have hy : y = .Vint n := (Option.some.inj hop).symm
  subst y
  exact eval_shlimm ge sp e m n le a x ha

/-- `SelectOpproof.eval_shl`. -/
theorem eval_shl :
    binary_constructor_sound ge sp e m SelectOp.shl Val.shl := by
  intro le a x b y ha hb
  simp only [SelectOp.shl]
  split
  · exact eval_shl_right_const ge sp e m _ _ _ _ _ ha hb
  · exact ⟨Val.shl x y,
      eval_op2 ge sp e m le .Oshl a b x y _ ha hb rfl,
      .lessdef_refl _⟩

private theorem eval_shr_right_const (le : Letenv) (a : Expr) (x : Val)
    (n : Int32) (y : Val) (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.shrimm a n) v ∧
      Val.lessdef (Val.shr x y) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n) y hb
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hy : y = .Vint n := hop.symm
  subst y
  exact eval_shrimm ge sp e m n le a x ha

/-- `SelectOpproof.eval_shr`. -/
theorem eval_shr :
    binary_constructor_sound ge sp e m SelectOp.shr Val.shr := by
  intro le a x b y ha hb
  simp only [SelectOp.shr]
  split
  · exact eval_shr_right_const ge sp e m _ _ _ _ _ ha hb
  · exact ⟨Val.shr x y,
      eval_op2 ge sp e m le .Oshr a b x y _ ha hb rfl,
      .lessdef_refl _⟩

private theorem eval_shru_right_const (le : Letenv) (a : Expr) (x : Val)
    (n : Int32) (y : Val) (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.shruimm a n) v ∧
      Val.lessdef (Val.shru x y) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n) y hb
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hy : y = .Vint n := hop.symm
  subst y
  exact eval_shruimm ge sp e m n le a x ha

/-- `SelectOpproof.eval_shru`. -/
theorem eval_shru :
    binary_constructor_sound ge sp e m SelectOp.shru Val.shru := by
  intro le a x b y ha hb
  simp only [SelectOp.shru]
  split
  · exact eval_shru_right_const ge sp e m _ _ _ _ _ ha hb
  · exact ⟨Val.shru x y,
      eval_op2 ge sp e m le .Oshru a b x y _ ha hb rfl,
      .lessdef_refl _⟩

/-- `SelectOpproof.eval_mulhs`. -/
theorem eval_mulhs :
    binary_constructor_sound ge sp e m SelectOp.mulhs Val.mulhs := by
  simpa only [binary_constructor_sound, SelectOp.mulhs] using
    binary_plain_sound ge sp e m .Omulhs Val.mulhs (fun _ _ => rfl)

/-- `SelectOpproof.eval_mulhu`. -/
theorem eval_mulhu :
    binary_constructor_sound ge sp e m SelectOp.mulhu Val.mulhu := by
  simpa only [binary_constructor_sound, SelectOp.mulhu] using
    binary_plain_sound ge sp e m .Omulhu Val.mulhu (fun _ _ => rfl)

/-- `SelectOpproof.eval_negf`. -/
theorem eval_negf :
    unary_constructor_sound ge sp e m SelectOp.negf Val.negf := by
  simpa only [unary_constructor_sound, SelectOp.negf] using
    unary_plain_sound ge sp e m .Onegf Val.negf (fun _ => rfl)

/-- `SelectOpproof.eval_absf`. -/
theorem eval_absf :
    unary_constructor_sound ge sp e m SelectOp.absf Val.absf := by
  simpa only [unary_constructor_sound, SelectOp.absf] using
    unary_plain_sound ge sp e m .Oabsf Val.absf (fun _ => rfl)

/-- `SelectOpproof.eval_addf`. -/
theorem eval_addf :
    binary_constructor_sound ge sp e m SelectOp.addf Val.addf := by
  simpa only [binary_constructor_sound, SelectOp.addf] using
    binary_plain_sound ge sp e m .Oaddf Val.addf (fun _ _ => rfl)

/-- `SelectOpproof.eval_subf`. -/
theorem eval_subf :
    binary_constructor_sound ge sp e m SelectOp.subf Val.subf := by
  simpa only [binary_constructor_sound, SelectOp.subf] using
    binary_plain_sound ge sp e m .Osubf Val.subf (fun _ _ => rfl)

/-- `SelectOpproof.eval_mulf`. -/
theorem eval_mulf :
    binary_constructor_sound ge sp e m SelectOp.mulf Val.mulf := by
  simpa only [binary_constructor_sound, SelectOp.mulf] using
    binary_plain_sound ge sp e m .Omulf Val.mulf (fun _ _ => rfl)

/-- `SelectOpproof.eval_negfs`. -/
theorem eval_negfs :
    unary_constructor_sound ge sp e m SelectOp.negfs Val.negfs := by
  simpa only [unary_constructor_sound, SelectOp.negfs] using
    unary_plain_sound ge sp e m .Onegfs Val.negfs (fun _ => rfl)

/-- `SelectOpproof.eval_absfs`. -/
theorem eval_absfs :
    unary_constructor_sound ge sp e m SelectOp.absfs Val.absfs := by
  simpa only [unary_constructor_sound, SelectOp.absfs] using
    unary_plain_sound ge sp e m .Oabsfs Val.absfs (fun _ => rfl)

/-- `SelectOpproof.eval_addfs`. -/
theorem eval_addfs :
    binary_constructor_sound ge sp e m SelectOp.addfs Val.addfs := by
  simpa only [binary_constructor_sound, SelectOp.addfs] using
    binary_plain_sound ge sp e m .Oaddfs Val.addfs (fun _ _ => rfl)

/-- `SelectOpproof.eval_subfs`. -/
theorem eval_subfs :
    binary_constructor_sound ge sp e m SelectOp.subfs Val.subfs := by
  simpa only [binary_constructor_sound, SelectOp.subfs] using
    binary_plain_sound ge sp e m .Osubfs Val.subfs (fun _ _ => rfl)

/-- `SelectOpproof.eval_mulfs`. -/
theorem eval_mulfs :
    binary_constructor_sound ge sp e m SelectOp.mulfs Val.mulfs := by
  simpa only [binary_constructor_sound, SelectOp.mulfs] using
    binary_plain_sound ge sp e m .Omulfs Val.mulfs (fun _ _ => rfl)

/-! ## Integer comparisons -/

omit [ExternalCalls] in
private theorem sem_eq_zero_optbool
    (sem : Comparison → Val → Val → Val) (ob : Option Bool)
    (hundef : ∀ c v, sem c .Vundef v = .Vundef)
    (heq : ∀ x y, sem .Ceq (.Vint x) (.Vint y) =
      Val.of_bool (I32.eq x y)) :
    Val.lessdef (sem .Ceq (Val.of_optbool ob) (.Vint I32.zero))
      (Val.of_optbool (ob.map Bool.not)) := by
  cases ob with
  | none =>
      simp only [Val.of_optbool, Option.map_none]
      rw [hundef]
      exact .lessdef_refl _
  | some b =>
      apply Val.lessdef_same
      cases b <;>
        simp [Val.of_optbool, Vfalse, Vtrue, heq, Val.of_bool, I32.eq,
          I32.one_not_zero]

omit [ExternalCalls] in
private theorem sem_eq_one_optbool
    (sem : Comparison → Val → Val → Val) (ob : Option Bool)
    (hundef : ∀ c v, sem c .Vundef v = .Vundef)
    (heq : ∀ x y, sem .Ceq (.Vint x) (.Vint y) =
      Val.of_bool (I32.eq x y)) :
    Val.lessdef (sem .Ceq (Val.of_optbool ob) (.Vint I32.one))
      (Val.of_optbool ob) := by
  cases ob with
  | none =>
      simp only [Val.of_optbool]
      rw [hundef]
      exact .lessdef_refl _
  | some b =>
      apply Val.lessdef_same
      have hzero_one : I32.zero ≠ I32.one := Ne.symm I32.one_not_zero
      cases b <;>
        simp [Val.of_optbool, Vfalse, Vtrue, heq, Val.of_bool, I32.eq,
          hzero_one]

omit [ExternalCalls] in
private theorem sem_ne_zero_optbool
    (sem : Comparison → Val → Val → Val) (ob : Option Bool)
    (hundef : ∀ c v, sem c .Vundef v = .Vundef)
    (hne : ∀ x y, sem .Cne (.Vint x) (.Vint y) =
      Val.of_bool (!(I32.eq x y))) :
    Val.lessdef (sem .Cne (Val.of_optbool ob) (.Vint I32.zero))
      (Val.of_optbool ob) := by
  cases ob with
  | none =>
      simp only [Val.of_optbool]
      rw [hundef]
      exact .lessdef_refl _
  | some b =>
      apply Val.lessdef_same
      cases b <;>
        simp [Val.of_optbool, Vfalse, Vtrue, hne, Val.of_bool, I32.eq,
          I32.one_not_zero]

omit [ExternalCalls] in
private theorem sem_ne_one_optbool
    (sem : Comparison → Val → Val → Val) (ob : Option Bool)
    (hundef : ∀ c v, sem c .Vundef v = .Vundef)
    (hne : ∀ x y, sem .Cne (.Vint x) (.Vint y) =
      Val.of_bool (!(I32.eq x y))) :
    Val.lessdef (sem .Cne (Val.of_optbool ob) (.Vint I32.one))
      (Val.of_optbool (ob.map Bool.not)) := by
  cases ob with
  | none =>
      simp only [Val.of_optbool, Option.map_none]
      rw [hundef]
      exact .lessdef_refl _
  | some b =>
      apply Val.lessdef_same
      cases b <;>
        simp [Val.of_optbool, Vfalse, Vtrue, hne, Val.of_bool, I32.eq]

omit [ExternalCalls] in
private theorem sem_eq_other_optbool
    (sem : Comparison → Val → Val → Val) (ob : Option Bool)
    (n : Int32) (hn0 : n ≠ I32.zero) (hn1 : n ≠ I32.one)
    (hundef : ∀ c v, sem c .Vundef v = .Vundef)
    (heq : ∀ x y, sem .Ceq (.Vint x) (.Vint y) =
      Val.of_bool (I32.eq x y)) :
    Val.lessdef (sem .Ceq (Val.of_optbool ob) (.Vint n))
      (.Vint I32.zero) := by
  cases ob with
  | none =>
      simp only [Val.of_optbool]
      rw [hundef]
      exact .lessdef_undef _
  | some b =>
      apply Val.lessdef_same
      cases b
      · simp only [Val.of_optbool, Vfalse]
        rw [heq, I32.eq_false I32.zero n (Ne.symm hn0)]
        rfl
      · simp only [Val.of_optbool, Vtrue]
        rw [heq, I32.eq_false I32.one n (Ne.symm hn1)]
        rfl

omit [ExternalCalls] in
private theorem sem_ne_other_optbool
    (sem : Comparison → Val → Val → Val) (ob : Option Bool)
    (n : Int32) (hn0 : n ≠ I32.zero) (hn1 : n ≠ I32.one)
    (hundef : ∀ c v, sem c .Vundef v = .Vundef)
    (hne : ∀ x y, sem .Cne (.Vint x) (.Vint y) =
      Val.of_bool (!(I32.eq x y))) :
    Val.lessdef (sem .Cne (Val.of_optbool ob) (.Vint n))
      (.Vint I32.one) := by
  cases ob with
  | none =>
      simp only [Val.of_optbool]
      rw [hundef]
      exact .lessdef_undef _
  | some b =>
      apply Val.lessdef_same
      cases b
      · simp only [Val.of_optbool, Vfalse]
        rw [hne, I32.eq_false I32.zero n (Ne.symm hn0)]
        rfl
      · simp only [Val.of_optbool, Vtrue]
        rw [hne, I32.eq_false I32.one n (Ne.symm hn1)]
        rfl

omit [ExternalCalls] in
private theorem sem_eq_and_zero
    (sem : Comparison → Val → Val → Val) (x : Val) (mask : Int32)
    (hundef : ∀ c v, sem c .Vundef v = .Vundef)
    (heq : ∀ a b, sem .Ceq (.Vint a) (.Vint b) =
      Val.of_bool (I32.eq a b)) :
    sem .Ceq (Val.and x (.Vint mask)) (.Vint I32.zero) =
      Val.of_optbool (Val.maskzero_bool x mask) := by
  cases x <;> try simp [Val.and, Val.maskzero_bool, hundef, Val.of_optbool]
  case Vint n =>
    cases h : I32.eq (I32.and n mask) I32.zero <;>
      simp [heq, Val.of_bool, h]

omit [ExternalCalls] in
private theorem sem_ne_and_zero
    (sem : Comparison → Val → Val → Val) (x : Val) (mask : Int32)
    (hundef : ∀ c v, sem c .Vundef v = .Vundef)
    (hne : ∀ a b, sem .Cne (.Vint a) (.Vint b) =
      Val.of_bool (!(I32.eq a b))) :
    sem .Cne (Val.and x (.Vint mask)) (.Vint I32.zero) =
      Val.of_optbool ((Val.maskzero_bool x mask).map Bool.not) := by
  cases x <;> try simp [Val.and, Val.maskzero_bool, hundef, Val.of_optbool]
  case Vint n =>
    cases h : I32.eq (I32.and n mask) I32.zero <;>
      simp [hne, Val.of_bool, h]

private theorem eval_cmp_expr (le : Letenv) (cond : Condition)
    (args : ExprList) (values : List Val)
    (hargs : EvalExprList ge sp e m le args values) :
    EvalExpr ge sp e m le (.Eop (.Ocmp cond) args)
      (Val.of_optbool (eval_condition cond values m)) := by
  exact .eval_Eop le (.Ocmp cond) args values _ hargs rfl

private theorem eval_cmp_negated_expr (le : Letenv) (cond : Condition)
    (args : ExprList) (values : List Val)
    (hargs : EvalExprList ge sp e m le args values) :
    EvalExpr ge sp e m le (.Eop (.Ocmp (negate_condition cond)) args)
      (Val.of_optbool ((eval_condition cond values m).map Bool.not)) := by
  apply EvalExpr.eval_Eop le (.Ocmp (negate_condition cond)) args values
  · exact hargs
  · change some (Val.of_optbool
        (eval_condition (negate_condition cond) values m)) =
      some (Val.of_optbool ((eval_condition cond values m).map Bool.not))
    rw [eval_negate_condition]

private theorem eval_compimm_default
    (default : Comparison → Int32 → Condition)
    (sem : Comparison → Val → Val → Val)
    (le : Letenv) (c : Comparison) (a : Expr) (n : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le a x)
    (hdefault : ∀ c v n, sem c v (.Vint n) =
      Val.of_optbool (eval_condition (default c n) [v] m)) :
    ∃ v, EvalExpr ge sp e m le
        (.Eop (.Ocmp (default c n)) (.Econs a .Enil)) v ∧
      Val.lessdef (sem c x (.Vint n)) v := by
  let result := Val.of_optbool (eval_condition (default c n) [x] m)
  refine ⟨result, ?_, Val.lessdef_same _ _ (hdefault c x n)⟩
  exact eval_cmp_expr ge sp e m le (default c n) (.Econs a .Enil) [x]
    (.eval_Econs le a .Enil x [] ha (.eval_Enil le))

private theorem eval_compimm_const
    (default : Comparison → Int32 → Condition)
    (intsem : Comparison → Int32 → Int32 → Bool)
    (sem : Comparison → Val → Val → Val)
    (le : Letenv) (c : Comparison) (n₁ n₂ : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n₁) .Enil) x)
    (hsem : ∀ c a b, sem c (.Vint a) (.Vint b) =
      Val.of_bool (intsem c a b)) :
    ∃ v, EvalExpr ge sp e m le
        (SelectOp.compimm default intsem c
          (.Eop (.Ointconst n₁) .Enil) n₂) v ∧
      Val.lessdef (sem c x (.Vint n₂)) v := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n₁) x ha
  rw [eval_operation_intconst] at hop
  have hx : x = .Vint n₁ := (Option.some.inj hop).symm
  subst x
  let result := if intsem c n₁ n₂ then I32.one else I32.zero
  refine ⟨.Vint result, ?_, ?_⟩
  · exact eval_op0 ge sp e m le (.Ointconst result) (.Vint result) rfl
  · apply Val.lessdef_same
    rw [hsem]
    cases h : intsem c n₁ n₂ <;>
      simp [result, h, Val.of_bool, Vtrue, Vfalse]

private theorem eval_compimm_cmp_eq
    (default : Comparison → Int32 → Condition)
    (intsem : Comparison → Int32 → Int32 → Bool)
    (sem : Comparison → Val → Val → Val)
    (le : Letenv) (cond : Condition) (args : ExprList) (n : Int32)
    (x : Val) (ha : EvalExpr ge sp e m le (.Eop (.Ocmp cond) args) x)
    (hundef : ∀ c v, sem c .Vundef v = .Vundef)
    (heq : ∀ a b, sem .Ceq (.Vint a) (.Vint b) =
      Val.of_bool (I32.eq a b)) :
    ∃ v, EvalExpr ge sp e m le
        (SelectOp.compimm default intsem .Ceq
          (.Eop (.Ocmp cond) args) n) v ∧
      Val.lessdef (sem .Ceq x (.Vint n)) v := by
  obtain ⟨values, hargs, hop⟩ :=
    eval_op_inv ge sp e m le (.Ocmp cond) args x ha
  change some (Val.of_optbool (eval_condition cond values m)) = some x at hop
  have hx : x = Val.of_optbool (eval_condition cond values m) :=
    (Option.some.inj hop).symm
  subst x
  by_cases hn0 : n = I32.zero
  · subst n
    simp only [SelectOp.compimm]
    simp only [if_true]
    exact ⟨_, eval_cmp_negated_expr ge sp e m le cond args values hargs,
      sem_eq_zero_optbool sem _ hundef heq⟩
  · by_cases hn1 : n = I32.one
    · subst n
      simp only [SelectOp.compimm]
      rw [if_neg I32.one_not_zero]
      simp only [if_true]
      exact ⟨_, eval_cmp_expr ge sp e m le cond args values hargs,
        sem_eq_one_optbool sem _ hundef heq⟩
    · simp only [SelectOp.compimm]
      rw [if_neg hn0, if_neg hn1]
      exact ⟨.Vint I32.zero,
        eval_op0 ge sp e m le (.Ointconst I32.zero) _ rfl,
        sem_eq_other_optbool sem _ n hn0 hn1 hundef heq⟩

private theorem eval_compimm_cmp_ne
    (default : Comparison → Int32 → Condition)
    (intsem : Comparison → Int32 → Int32 → Bool)
    (sem : Comparison → Val → Val → Val)
    (le : Letenv) (cond : Condition) (args : ExprList) (n : Int32)
    (x : Val) (ha : EvalExpr ge sp e m le (.Eop (.Ocmp cond) args) x)
    (hundef : ∀ c v, sem c .Vundef v = .Vundef)
    (hne : ∀ a b, sem .Cne (.Vint a) (.Vint b) =
      Val.of_bool (!(I32.eq a b))) :
    ∃ v, EvalExpr ge sp e m le
        (SelectOp.compimm default intsem .Cne
          (.Eop (.Ocmp cond) args) n) v ∧
      Val.lessdef (sem .Cne x (.Vint n)) v := by
  obtain ⟨values, hargs, hop⟩ :=
    eval_op_inv ge sp e m le (.Ocmp cond) args x ha
  change some (Val.of_optbool (eval_condition cond values m)) = some x at hop
  have hx : x = Val.of_optbool (eval_condition cond values m) :=
    (Option.some.inj hop).symm
  subst x
  by_cases hn0 : n = I32.zero
  · subst n
    simp only [SelectOp.compimm]
    simp only [if_true]
    exact ⟨_, eval_cmp_expr ge sp e m le cond args values hargs,
      sem_ne_zero_optbool sem _ hundef hne⟩
  · by_cases hn1 : n = I32.one
    · subst n
      simp only [SelectOp.compimm]
      rw [if_neg I32.one_not_zero]
      simp only [if_true]
      exact ⟨_, eval_cmp_negated_expr ge sp e m le cond args values hargs,
        sem_ne_one_optbool sem _ hundef hne⟩
    · simp only [SelectOp.compimm]
      rw [if_neg hn0, if_neg hn1]
      exact ⟨.Vint I32.one,
        eval_op0 ge sp e m le (.Ointconst I32.one) _ rfl,
        sem_ne_other_optbool sem _ n hn0 hn1 hundef hne⟩

private theorem eval_compimm_and_eq
    (default : Comparison → Int32 → Condition)
    (intsem : Comparison → Int32 → Int32 → Bool)
    (sem : Comparison → Val → Val → Val)
    (le : Letenv) (mask : Int32) (a : Expr) (n : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le
      (.Eop (.Oandimm mask) (.Econs a .Enil)) x)
    (hundef : ∀ c v, sem c .Vundef v = .Vundef)
    (heq : ∀ p q, sem .Ceq (.Vint p) (.Vint q) =
      Val.of_bool (I32.eq p q))
    (hdefault : ∀ c v n, sem c v (.Vint n) =
      Val.of_optbool (eval_condition (default c n) [v] m)) :
    ∃ v, EvalExpr ge sp e m le
        (SelectOp.compimm default intsem .Ceq
          (.Eop (.Oandimm mask) (.Econs a .Enil)) n) v ∧
      Val.lessdef (sem .Ceq x (.Vint n)) v := by
  obtain ⟨arg, harg, hop⟩ :=
    eval_op1_inv ge sp e m le (.Oandimm mask) a x ha
  rw [eval_operation_andimm] at hop
  have hx : x = Val.and arg (.Vint mask) := (Option.some.inj hop).symm
  subst x
  by_cases hn0 : n = I32.zero
  · subst n
    simp only [SelectOp.compimm]
    simp only [if_true]
    let result := Val.of_optbool (Val.maskzero_bool arg mask)
    refine ⟨result, ?_, Val.lessdef_same _ _
      (sem_eq_and_zero sem arg mask hundef heq)⟩
    exact eval_cmp_expr ge sp e m le (.Cmaskzero mask) (.Econs a .Enil)
      [arg] (.eval_Econs le a .Enil arg [] harg (.eval_Enil le))
  · simp only [SelectOp.compimm]
    rw [if_neg hn0]
    exact eval_compimm_default ge sp e m default sem le .Ceq
      (.Eop (.Oandimm mask) (.Econs a .Enil)) n
      (Val.and arg (.Vint mask)) ha hdefault

private theorem eval_compimm_and_ne
    (default : Comparison → Int32 → Condition)
    (intsem : Comparison → Int32 → Int32 → Bool)
    (sem : Comparison → Val → Val → Val)
    (le : Letenv) (mask : Int32) (a : Expr) (n : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le
      (.Eop (.Oandimm mask) (.Econs a .Enil)) x)
    (hundef : ∀ c v, sem c .Vundef v = .Vundef)
    (hne : ∀ p q, sem .Cne (.Vint p) (.Vint q) =
      Val.of_bool (!(I32.eq p q)))
    (hdefault : ∀ c v n, sem c v (.Vint n) =
      Val.of_optbool (eval_condition (default c n) [v] m)) :
    ∃ v, EvalExpr ge sp e m le
        (SelectOp.compimm default intsem .Cne
          (.Eop (.Oandimm mask) (.Econs a .Enil)) n) v ∧
      Val.lessdef (sem .Cne x (.Vint n)) v := by
  obtain ⟨arg, harg, hop⟩ :=
    eval_op1_inv ge sp e m le (.Oandimm mask) a x ha
  rw [eval_operation_andimm] at hop
  have hx : x = Val.and arg (.Vint mask) := (Option.some.inj hop).symm
  subst x
  by_cases hn0 : n = I32.zero
  · subst n
    simp only [SelectOp.compimm]
    simp only [if_true]
    let result := Val.of_optbool ((Val.maskzero_bool arg mask).map Bool.not)
    refine ⟨result, ?_, Val.lessdef_same _ _
      (sem_ne_and_zero sem arg mask hundef hne)⟩
    exact eval_cmp_expr ge sp e m le (.Cmasknotzero mask) (.Econs a .Enil)
      [arg] (.eval_Econs le a .Enil arg [] harg (.eval_Enil le))
  · simp only [SelectOp.compimm]
    rw [if_neg hn0]
    exact eval_compimm_default ge sp e m default sem le .Cne
      (.Eop (.Oandimm mask) (.Econs a .Enil)) n
      (Val.and arg (.Vint mask)) ha hdefault

/-- `SelectOpproof.eval_compimm`. -/
theorem eval_compimm
    (default : Comparison → Int32 → Condition)
    (intsem : Comparison → Int32 → Int32 → Bool)
    (sem : Comparison → Val → Val → Val)
    (hsem_int : ∀ c a b, sem c (.Vint a) (.Vint b) =
      Val.of_bool (intsem c a b))
    (hsem_undef : ∀ c v, sem c .Vundef v = .Vundef)
    (hsem_eq : ∀ a b, sem .Ceq (.Vint a) (.Vint b) =
      Val.of_bool (I32.eq a b))
    (hsem_ne : ∀ a b, sem .Cne (.Vint a) (.Vint b) =
      Val.of_bool (!(I32.eq a b)))
    (hsem_default : ∀ c v n, sem c v (.Vint n) =
      Val.of_optbool (eval_condition (default c n) [v] m))
    (le : Letenv) (c : Comparison) (a : Expr) (n : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le a x) :
    ∃ v, EvalExpr ge sp e m le
        (SelectOp.compimm default intsem c a n) v ∧
      Val.lessdef (sem c x (.Vint n)) v := by
  simp only [SelectOp.compimm]
  split
  · exact eval_compimm_const ge sp e m default intsem sem le _ _ _ x
      ha hsem_int
  · exact eval_compimm_cmp_eq ge sp e m default intsem sem le _ _ n x
      ha hsem_undef hsem_eq
  · exact eval_compimm_cmp_ne ge sp e m default intsem sem le _ _ n x
      ha hsem_undef hsem_ne
  · exact eval_compimm_and_eq ge sp e m default intsem sem le _ _ n x
      ha hsem_undef hsem_eq hsem_default
  · exact eval_compimm_and_ne ge sp e m default intsem sem le _ _ n x
      ha hsem_undef hsem_ne hsem_default
  · exact eval_compimm_default ge sp e m default sem le c a n x ha
      hsem_default

/-- `SelectOpproof.eval_compimm_swap`. -/
theorem eval_compimm_swap
    (default : Comparison → Int32 → Condition)
    (intsem : Comparison → Int32 → Int32 → Bool)
    (sem : Comparison → Val → Val → Val)
    (hsem_int : ∀ c a b, sem c (.Vint a) (.Vint b) =
      Val.of_bool (intsem c a b))
    (hsem_undef : ∀ c v, sem c .Vundef v = .Vundef)
    (hsem_eq : ∀ a b, sem .Ceq (.Vint a) (.Vint b) =
      Val.of_bool (I32.eq a b))
    (hsem_ne : ∀ a b, sem .Cne (.Vint a) (.Vint b) =
      Val.of_bool (!(I32.eq a b)))
    (hsem_default : ∀ c v n, sem c v (.Vint n) =
      Val.of_optbool (eval_condition (default c n) [v] m))
    (hsem_swap : ∀ c x y, sem (swapComparison c) x y = sem c y x)
    (le : Letenv) (c : Comparison) (a : Expr) (n : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le a x) :
    ∃ v, EvalExpr ge sp e m le
        (SelectOp.compimm default intsem (swapComparison c) a n) v ∧
      Val.lessdef (sem c (.Vint n) x) v := by
  obtain ⟨v, hv, hless⟩ := eval_compimm ge sp e m default intsem sem
    hsem_int hsem_undef hsem_eq hsem_ne hsem_default le
    (swapComparison c) a n x ha
  refine ⟨v, hv, ?_⟩
  rw [hsem_swap] at hless
  exact hless

private theorem eval_intconst_value (le : Letenv) (n : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) x) :
    x = .Vint n := by
  have hop := eval_op0_inv ge sp e m le (.Ointconst n) x ha
  rw [eval_operation_intconst] at hop
  exact (Option.some.inj hop).symm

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

private theorem eval_compimm_signed (le : Letenv) (c : Comparison)
    (a : Expr) (n : Int32) (x : Val) (ha : EvalExpr ge sp e m le a x) :
    ∃ v, EvalExpr ge sp e m le
        (SelectOp.compimm .Ccompimm I32.cmp c a n) v ∧
      Val.lessdef (Val.cmp c x (.Vint n)) v := by
  exact eval_compimm ge sp e m .Ccompimm I32.cmp Val.cmp
    val_cmp_int (fun _ _ => rfl)
    (fun p q => val_cmp_int .Ceq p q)
    (fun p q => val_cmp_int .Cne p q)
    (fun _ _ _ => rfl) le c a n x ha

private theorem eval_compimm_signed_swap (le : Letenv) (c : Comparison)
    (a : Expr) (n : Int32) (x : Val) (ha : EvalExpr ge sp e m le a x) :
    ∃ v, EvalExpr ge sp e m le
        (SelectOp.compimm .Ccompimm I32.cmp (swapComparison c) a n) v ∧
      Val.lessdef (Val.cmp c (.Vint n) x) v := by
  apply eval_compimm_swap ge sp e m .Ccompimm I32.cmp Val.cmp
    val_cmp_int (fun _ _ => rfl)
    (fun p q => val_cmp_int .Ceq p q)
    (fun p q => val_cmp_int .Cne p q)
    (fun _ _ _ => rfl)
  · intro cmp x y
    simp only [Val.cmp, Val.swap_cmp_bool]
  · exact ha

private theorem eval_compimm_unsigned (le : Letenv) (c : Comparison)
    (a : Expr) (n : Int32) (x : Val) (ha : EvalExpr ge sp e m le a x) :
    ∃ v, EvalExpr ge sp e m le
        (SelectOp.compimm .Ccompuimm I32.cmpu c a n) v ∧
      Val.lessdef (Val.cmpu (Mem.valid_pointer m) c x (.Vint n)) v := by
  exact eval_compimm ge sp e m .Ccompuimm I32.cmpu
    (Val.cmpu (Mem.valid_pointer m))
    (val_cmpu_int (Mem.valid_pointer m)) (fun _ _ => rfl)
    (fun p q => val_cmpu_int (Mem.valid_pointer m) .Ceq p q)
    (fun p q => val_cmpu_int (Mem.valid_pointer m) .Cne p q)
    (fun _ _ _ => rfl) le c a n x ha

private theorem eval_compimm_unsigned_swap (le : Letenv) (c : Comparison)
    (a : Expr) (n : Int32) (x : Val) (ha : EvalExpr ge sp e m le a x) :
    ∃ v, EvalExpr ge sp e m le
        (SelectOp.compimm .Ccompuimm I32.cmpu (swapComparison c) a n) v ∧
      Val.lessdef (Val.cmpu (Mem.valid_pointer m) c (.Vint n) x) v := by
  apply eval_compimm_swap ge sp e m .Ccompuimm I32.cmpu
    (Val.cmpu (Mem.valid_pointer m))
    (val_cmpu_int (Mem.valid_pointer m)) (fun _ _ => rfl)
    (fun p q => val_cmpu_int (Mem.valid_pointer m) .Ceq p q)
    (fun p q => val_cmpu_int (Mem.valid_pointer m) .Cne p q)
    (fun _ _ _ => rfl)
  · intro cmp x y
    simp only [Val.cmpu, Val.swap_cmpu_bool]
  · exact ha

/-- `SelectOpproof.eval_comp`. -/
theorem eval_comp (c : Comparison) :
    binary_constructor_sound ge sp e m (SelectOp.comp c) (Val.cmp c) := by
  intro le a x b y ha hb
  simp only [SelectOp.comp]
  split
  · rename_i n
    have hx := eval_intconst_value ge sp e m le n x ha
    subst x
    exact eval_compimm_signed_swap ge sp e m le c b n y hb
  · rename_i _ n _
    have hy := eval_intconst_value ge sp e m le n y hb
    subst y
    exact eval_compimm_signed ge sp e m le c a n x ha
  · exact ⟨Val.cmp c x y,
      eval_op2 ge sp e m le (.Ocmp (.Ccomp c)) a b x y _ ha hb rfl,
      .lessdef_refl _⟩

/-- `SelectOpproof.eval_compu`. -/
theorem eval_compu (c : Comparison) :
    binary_constructor_sound ge sp e m (SelectOp.compu c)
      (Val.cmpu (Mem.valid_pointer m) c) := by
  intro le a x b y ha hb
  simp only [SelectOp.compu]
  split
  · rename_i n
    have hx := eval_intconst_value ge sp e m le n x ha
    subst x
    exact eval_compimm_unsigned_swap ge sp e m le c b n y hb
  · rename_i _ n _
    have hy := eval_intconst_value ge sp e m le n y hb
    subst y
    exact eval_compimm_unsigned ge sp e m le c a n x ha
  · exact ⟨Val.cmpu (Mem.valid_pointer m) c x y,
      eval_op2 ge sp e m le (.Ocmp (.Ccompu c)) a b x y _ ha hb rfl,
      .lessdef_refl _⟩

/-- `SelectOpproof.eval_compf`. -/
theorem eval_compf (c : Comparison) :
    binary_constructor_sound ge sp e m (SelectOp.compf c) (Val.cmpf c) := by
  simpa only [binary_constructor_sound, SelectOp.compf, Val.cmpf,
    eval_condition] using
    binary_plain_sound ge sp e m (.Ocmp (.Ccompf c)) (Val.cmpf c)
      (fun _ _ => rfl)

/-- `SelectOpproof.eval_compfs`. -/
theorem eval_compfs (c : Comparison) :
    binary_constructor_sound ge sp e m (SelectOp.compfs c) (Val.cmpfs c) := by
  simpa only [binary_constructor_sound, SelectOp.compfs, Val.cmpfs,
    eval_condition] using
    binary_plain_sound ge sp e m (.Ocmp (.Ccompfs c)) (Val.cmpfs c)
      (fun _ _ => rfl)

/-! ## Integer casts -/

/-- `SelectOpproof.eval_cast8signed`. -/
theorem eval_cast8signed :
    unary_constructor_sound ge sp e m SelectOp.cast8signed
      (Val.sign_ext 8) := by
  intro le a x ha
  simp only [SelectOp.cast8signed]
  split
  · exact eval_intconst_map ge sp e m _ _ _ (I32.sign_ext 8)
      (Val.sign_ext 8) ha rfl
  · exact eval_unary_default ge sp e m le .Ocast8signed a x
      (Val.sign_ext 8) ha rfl

private theorem eval_cast8unsigned_andimm (le : Letenv) (n : Int32)
    (a : Expr) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Oandimm n) (.Econs a .Enil)) x) :
    ∃ v,
      EvalExpr ge sp e m le
        (SelectOp.andimm (I32.and (I32.repr 255) n) a) v ∧
      Val.lessdef (Val.zero_ext 8 x) v := by
  obtain ⟨arg, harg, hop⟩ :=
    eval_op1_inv ge sp e m le (.Oandimm n) a x ha
  rw [eval_operation_andimm] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = Val.and arg (.Vint n) := hop.symm
  subst x
  obtain ⟨v, hev, hless⟩ :=
    eval_andimm ge sp e m (I32.and (I32.repr 255) n) le a arg harg
  refine ⟨v, hev, ?_⟩
  rw [Val.zero_ext_and]
  have hmask : I32.repr (((2 ^ 8 - 1 : Nat) : Int)) = I32.repr 255 :=
    congrArg I32.repr (by decide)
  rw [hmask, Val.and_assoc,
    Val.and_commut (.Vint n) (.Vint (I32.repr 255))]
  exact hless

/-- `SelectOpproof.eval_cast8unsigned`. -/
theorem eval_cast8unsigned :
    unary_constructor_sound ge sp e m SelectOp.cast8unsigned
      (Val.zero_ext 8) := by
  intro le a x ha
  simp only [SelectOp.cast8unsigned]
  split
  · exact eval_intconst_map ge sp e m _ _ _ (I32.zero_ext 8)
      (Val.zero_ext 8) ha rfl
  · exact eval_cast8unsigned_andimm ge sp e m _ _ _ _ ha
  · exact eval_unary_default ge sp e m le .Ocast8unsigned a x
      (Val.zero_ext 8) ha rfl

/-- `SelectOpproof.eval_cast16signed`. -/
theorem eval_cast16signed :
    unary_constructor_sound ge sp e m SelectOp.cast16signed
      (Val.sign_ext 16) := by
  intro le a x ha
  simp only [SelectOp.cast16signed]
  split
  · exact eval_intconst_map ge sp e m _ _ _ (I32.sign_ext 16)
      (Val.sign_ext 16) ha rfl
  · exact eval_unary_default ge sp e m le .Ocast16signed a x
      (Val.sign_ext 16) ha rfl

private theorem eval_cast16unsigned_andimm (le : Letenv) (n : Int32)
    (a : Expr) (x : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Oandimm n) (.Econs a .Enil)) x) :
    ∃ v,
      EvalExpr ge sp e m le
        (SelectOp.andimm (I32.and (I32.repr 65535) n) a) v ∧
      Val.lessdef (Val.zero_ext 16 x) v := by
  obtain ⟨arg, harg, hop⟩ :=
    eval_op1_inv ge sp e m le (.Oandimm n) a x ha
  rw [eval_operation_andimm] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = Val.and arg (.Vint n) := hop.symm
  subst x
  obtain ⟨v, hev, hless⟩ :=
    eval_andimm ge sp e m (I32.and (I32.repr 65535) n) le a arg harg
  refine ⟨v, hev, ?_⟩
  rw [Val.zero_ext_and]
  have hmask : I32.repr (((2 ^ 16 - 1 : Nat) : Int)) = I32.repr 65535 :=
    congrArg I32.repr (by decide)
  rw [hmask, Val.and_assoc,
    Val.and_commut (.Vint n) (.Vint (I32.repr 65535))]
  exact hless

/-- `SelectOpproof.eval_cast16unsigned`. -/
theorem eval_cast16unsigned :
    unary_constructor_sound ge sp e m SelectOp.cast16unsigned
      (Val.zero_ext 16) := by
  intro le a x ha
  simp only [SelectOp.cast16unsigned]
  split
  · exact eval_intconst_map ge sp e m _ _ _ (I32.zero_ext 16)
      (Val.zero_ext 16) ha rfl
  · exact eval_cast16unsigned_andimm ge sp e m _ _ _ _ ha
  · exact eval_unary_default ge sp e m le .Ocast16unsigned a x
      (Val.zero_ext 16) ha rfl

/-! ## Conditional selection -/

/-- `SelectOpproof.eval_select`. -/
theorem eval_select (le : Letenv) (ty : Typ) (cond : Condition)
    (args : ExprList) (values : List Val) (ifso : Expr) (v₁ : Val)
    (ifnot : Expr) (v₂ : Val)
    (_hsupported : SelectOp.select_supported ty = true)
    (hargs : EvalExprList ge sp e m le args values)
    (hifso : EvalExpr ge sp e m le ifso v₁)
    (hifnot : EvalExpr ge sp e m le ifnot v₂) :
    ∃ v, EvalExpr ge sp e m le
        (SelectOp.select ty cond args ifso ifnot) v ∧
      Val.lessdef
        (Val.select (eval_condition cond values m) v₁ v₂ ty) v := by
  simp only [SelectOp.select]
  split
  · let result :=
      Val.select (eval_condition (negate_condition cond) values m) v₂ v₁ ty
    refine ⟨result, ?_, ?_⟩
    · apply EvalExpr.eval_Eop le (.Osel (negate_condition cond) ty)
        (.Econs ifnot (.Econs ifso args)) (v₂ :: v₁ :: values) result
      · exact .eval_Econs le ifnot _ v₂ (v₁ :: values) hifnot
          (.eval_Econs le ifso args v₁ values hifso hargs)
      · exact eval_operation_select ge sp m (negate_condition cond) ty
          v₂ v₁ values
    · apply Val.lessdef_same
      simp only [result, eval_negate_condition]
      cases hcond : eval_condition cond values m with
      | none => rfl
      | some choice => cases choice <;> rfl
  · let result := Val.select (eval_condition cond values m) v₁ v₂ ty
    refine ⟨result, ?_, .lessdef_refl _⟩
    apply EvalExpr.eval_Eop le (.Osel cond ty)
      (.Econs ifso (.Econs ifnot args)) (v₁ :: v₂ :: values) result
    · exact .eval_Econs le ifso _ v₁ (v₂ :: values) hifso
        (.eval_Econs le ifnot args v₂ values hifnot hargs)
    · exact eval_operation_select ge sp m cond ty v₁ v₂ values

/-- `SelectOpproof.eval_singleoffloat`. -/
theorem eval_singleoffloat :
    unary_constructor_sound ge sp e m SelectOp.singleoffloat
      Val.singleoffloat := by
  simpa only [unary_constructor_sound, SelectOp.singleoffloat] using
    unary_plain_sound ge sp e m .Osingleoffloat Val.singleoffloat
      (fun _ => rfl)

/-- `SelectOpproof.eval_floatofsingle`. -/
theorem eval_floatofsingle :
    unary_constructor_sound ge sp e m SelectOp.floatofsingle
      Val.floatofsingle := by
  simpa only [unary_constructor_sound, SelectOp.floatofsingle] using
    unary_plain_sound ge sp e m .Ofloatofsingle Val.floatofsingle
      (fun _ => rfl)

/-- `SelectOpproof.eval_intoffloat`. -/
theorem eval_intoffloat (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (hconv : Val.intoffloat x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.intoffloat a) v ∧
      Val.lessdef y v := by
  exact ⟨y, eval_op1 ge sp e m le .Ointoffloat a x y ha hconv,
    .lessdef_refl _⟩

/-- `SelectOpproof.eval_intofsingle`. -/
theorem eval_intofsingle (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (hconv : Val.intofsingle x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.intofsingle a) v ∧
      Val.lessdef y v := by
  exact ⟨y, eval_op1 ge sp e m le .Ointofsingle a x y ha hconv,
    .lessdef_refl _⟩

private theorem eval_floatofint_const (le : Letenv) (n : Int32) (x y : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) x)
    (hconv : Val.floatofint x = some y) :
    ∃ v,
      EvalExpr ge sp e m le (.Eop (.Ofloatconst (Float.of_int n)) .Enil) v ∧
      Val.lessdef y v := by
  have hop := @eval_op0_inv _ ge sp e m le (.Ointconst n) x ha
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = .Vint n := hop.symm
  subst x
  simp only [Val.floatofint, Option.some.injEq] at hconv
  subst y
  exact ⟨.Vfloat (Float.of_int n),
    .eval_Eop le (.Ofloatconst (Float.of_int n)) .Enil [] _
      (.eval_Enil le) rfl,
    .lessdef_refl _⟩

/-- `SelectOpproof.eval_floatofint`. -/
theorem eval_floatofint (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (hconv : Val.floatofint x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.floatofint a) v ∧
      Val.lessdef y v := by
  simp only [SelectOp.floatofint]
  split
  · exact eval_floatofint_const ge sp e m _ _ _ _ ha hconv
  · exact ⟨y, eval_op1 ge sp e m le .Ofloatofint a x y ha hconv,
      .lessdef_refl _⟩

omit [ExternalCalls] in
private theorem float_of_long_repr_unsigned32 (n : Int32) :
    Float.of_long (I64.repr (I32.unsigned n)) = Float.of_intu n := by
  simp only [Float.of_long, Float.of_intu]
  congr 1
  apply I64.signed_repr
  · have hn := (I32.unsigned_range n).1
    simp only [I64.min_signed]
    omega
  · have hn := (I32.unsigned_range_2 n).2
    simp only [I32.max_unsigned] at hn
    simp only [I64.max_signed]
    omega

omit [ExternalCalls] in
private theorem float_to_intu_to_long (f : Float) (n : Int32)
    (h : Float.to_intu f = some n) :
    Float.to_long f = some (I64.repr (I32.unsigned n)) := by
  simp only [Float.to_intu, Float.to_long] at h ⊢
  cases hz : Flocq.BinaryFloat.ZofB f with
  | none => simp [Flocq.BinaryFloat.ZofB_range, hz] at h
  | some z =>
      simp [Flocq.BinaryFloat.ZofB_range, hz] at h ⊢
      simp only [I32.max_unsigned, I64.min_signed, I64.max_signed] at h ⊢
      rcases h with ⟨⟨hz0, hzmax⟩, hn⟩
      constructor
      · omega
      · have hu : I32.unsigned n = z := by
          rw [← hn]
          exact I32.unsigned_repr z hz0
            (by simpa only [I32.max_unsigned] using hzmax)
        rw [hu]

omit [ExternalCalls] in
private theorem loword_repr_unsigned32 (n : Int32) :
    I64.loword (I64.repr (I32.unsigned n)) = n := by
  simp [I64.loword, I64.repr, I32.unsigned]

/-- `SelectOpproof.eval_intuoffloat`. -/
theorem eval_intuoffloat (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (hconv : Val.intuoffloat x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.intuoffloat a) v ∧
      Val.lessdef y v := by
  simp only [SelectOp.intuoffloat, Archi.splitlong, Archi.ptr64,
    Bool.not_true]
  cases x with
  | Vfloat f =>
      cases hto : Float.to_intu f with
      | none => simp [Val.intuoffloat, hto] at hconv
      | some n =>
          simp only [Val.intuoffloat, hto, Option.map_some,
            Option.some.injEq] at hconv
          subst y
          let longExpr : Expr := .Eop .Olongoffloat (.Econs a .Enil)
          let longValue : Val := .Vlong (I64.repr (I32.unsigned n))
          have hlong : EvalExpr ge sp e m le longExpr longValue := by
            apply eval_op1 ge sp e m le .Olongoffloat a (.Vfloat f)
              longValue ha
            change Val.longoffloat (.Vfloat f) = some longValue
            simpa only [Val.longoffloat, longValue, Option.map_some] using
              congrArg (Option.map Val.Vlong) (float_to_intu_to_long f n hto)
          refine ⟨.Vint n, ?_, .lessdef_refl _⟩
          apply eval_op1 ge sp e m le .Olowlong longExpr longValue (.Vint n)
            hlong
          change some (Val.Vint (I64.loword (I64.repr (I32.unsigned n)))) =
            some (Val.Vint n)
          rw [loword_repr_unsigned32]
  | Vundef => simp [Val.intuoffloat] at hconv
  | Vint n => simp [Val.intuoffloat] at hconv
  | Vlong n => simp [Val.intuoffloat] at hconv
  | Vsingle f => simp [Val.intuoffloat] at hconv
  | Vptr b ofs => simp [Val.intuoffloat] at hconv

private theorem eval_floatofintu_const (le : Letenv) (n : Int32) (x y : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) x)
    (hconv : Val.floatofintu x = some y) :
    ∃ v,
      EvalExpr ge sp e m le (.Eop (.Ofloatconst (Float.of_intu n)) .Enil) v ∧
      Val.lessdef y v := by
  have hop := @eval_op0_inv _ ge sp e m le (.Ointconst n) x ha
  rw [eval_operation_intconst] at hop
  have hx : x = .Vint n := (Option.some.inj hop).symm
  subst x
  simp only [Val.floatofintu, Option.some.injEq] at hconv
  subst y
  exact ⟨.Vfloat (Float.of_intu n),
    .eval_Eop le (.Ofloatconst (Float.of_intu n)) .Enil [] _
      (.eval_Enil le) rfl,
    .lessdef_refl _⟩

/-- `SelectOpproof.eval_floatofintu`. -/
theorem eval_floatofintu (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (hconv : Val.floatofintu x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.floatofintu a) v ∧
      Val.lessdef y v := by
  simp only [SelectOp.floatofintu, Archi.splitlong, Archi.ptr64,
    Bool.not_true]
  split
  · exact eval_floatofintu_const ge sp e m _ _ _ _ ha hconv
  · cases x with
    | Vint n =>
        simp only [Val.floatofintu, Option.some.injEq] at hconv
        subst y
        let widened : Val := .Vlong (I64.repr (I32.unsigned n))
        have hwidened : EvalExpr ge sp e m le
            (.Eop .Ocast32unsigned (.Econs a .Enil)) widened := by
          exact eval_op1 ge sp e m le .Ocast32unsigned a (.Vint n)
            widened ha rfl
        refine ⟨.Vfloat (Float.of_intu n), ?_, .lessdef_refl _⟩
        apply eval_op1 ge sp e m le .Ofloatoflong
          (.Eop .Ocast32unsigned (.Econs a .Enil)) widened
          (.Vfloat (Float.of_intu n)) hwidened
        change some (Val.Vfloat (Float.of_long (I64.repr (I32.unsigned n)))) =
          some (Val.Vfloat (Float.of_intu n))
        rw [float_of_long_repr_unsigned32]
    | Vundef => simp [Val.floatofintu] at hconv
    | Vlong n => simp [Val.floatofintu] at hconv
    | Vfloat f => simp [Val.floatofintu] at hconv
    | Vsingle f => simp [Val.floatofintu] at hconv
    | Vptr b ofs => simp [Val.floatofintu] at hconv

private theorem eval_singleofint_const (le : Letenv) (n : Int32) (x y : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) x)
    (hconv : Val.singleofint x = some y) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Osingleconst (Float32'.of_int n)) .Enil) v ∧
      Val.lessdef y v := by
  have hop := @eval_op0_inv _ ge sp e m le (.Ointconst n) x ha
  rw [eval_operation_intconst] at hop
  simp only [Option.some.injEq] at hop
  have hx : x = .Vint n := hop.symm
  subst x
  simp only [Val.singleofint, Option.some.injEq] at hconv
  subst y
  exact ⟨.Vsingle (Float32'.of_int n),
    .eval_Eop le (.Osingleconst (Float32'.of_int n)) .Enil [] _
      (.eval_Enil le) rfl,
    .lessdef_refl _⟩

/-- `SelectOpproof.eval_singleofint`. -/
theorem eval_singleofint (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (hconv : Val.singleofint x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.singleofint a) v ∧
      Val.lessdef y v := by
  simp only [SelectOp.singleofint]
  split
  · exact eval_singleofint_const ge sp e m _ _ _ _ ha hconv
  · exact ⟨y, eval_op1 ge sp e m le .Osingleofint a x y ha hconv,
      .lessdef_refl _⟩

/-- `SelectOpproof.eval_intuofsingle`. -/
theorem eval_intuofsingle (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (hconv : Val.intuofsingle x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.intuofsingle a) v ∧
      Val.lessdef y v := by
  cases x with
  | Vsingle f =>
      cases hto : Float32'.to_intu f with
      | none => simp [Val.intuofsingle, hto] at hconv
      | some n =>
          simp only [Val.intuofsingle, hto, Option.map_some,
            Option.some.injEq] at hconv
          subst y
          have hfloat : EvalExpr ge sp e m le
              (SelectOp.floatofsingle a)
              (.Vfloat (Float32'.to_double f)) := by
            exact eval_op1 ge sp e m le .Ofloatofsingle a (.Vsingle f)
              (.Vfloat (Float32'.to_double f)) ha rfl
          have hdouble : Val.intuoffloat
              (.Vfloat (Float32'.to_double f)) = some (.Vint n) := by
            change (Float.to_intu (Float32'.to_double f)).map Val.Vint =
              some (.Vint n)
            rw [Float32'.to_intu_double f n hto]
            rfl
          simpa only [SelectOp.intuofsingle] using
            (eval_intuoffloat ge sp e m le (SelectOp.floatofsingle a)
              (.Vfloat (Float32'.to_double f)) (.Vint n) hfloat hdouble)
  | Vundef => simp [Val.intuofsingle] at hconv
  | Vint n => simp [Val.intuofsingle] at hconv
  | Vlong n => simp [Val.intuofsingle] at hconv
  | Vfloat f => simp [Val.intuofsingle] at hconv
  | Vptr b ofs => simp [Val.intuofsingle] at hconv

private theorem eval_singleofintu_const (le : Letenv) (n : Int32)
    (x y : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Ointconst n) .Enil) x)
    (hconv : Val.singleofintu x = some y) :
    ∃ v,
      EvalExpr ge sp e m le
        (.Eop (.Osingleconst (Float32'.of_intu n)) .Enil) v ∧
      Val.lessdef y v := by
  have hop := @eval_op0_inv _ ge sp e m le (.Ointconst n) x ha
  rw [eval_operation_intconst] at hop
  have hx : x = .Vint n := (Option.some.inj hop).symm
  subst x
  simp only [Val.singleofintu, Option.some.injEq] at hconv
  subst y
  exact ⟨.Vsingle (Float32'.of_intu n),
    .eval_Eop le (.Osingleconst (Float32'.of_intu n)) .Enil [] _
      (.eval_Enil le) rfl,
    .lessdef_refl _⟩

/-- `SelectOpproof.eval_singleofintu`. -/
theorem eval_singleofintu (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (hconv : Val.singleofintu x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.singleofintu a) v ∧
      Val.lessdef y v := by
  simp only [SelectOp.singleofintu]
  split
  · exact eval_singleofintu_const ge sp e m _ _ _ _ ha hconv
  · cases x with
    | Vint n =>
        simp only [Val.singleofintu, Option.some.injEq] at hconv
        subst y
        obtain ⟨v, hfloat, hless⟩ :=
          eval_floatofintu ge sp e m le a (.Vint n)
            (.Vfloat (Float.of_intu n)) ha rfl
        cases hless with
        | lessdef_refl _ =>
            refine ⟨.Vsingle (Float32'.of_intu n), ?_, .lessdef_refl _⟩
            apply eval_op1 ge sp e m le .Osingleoffloat
              (SelectOp.floatofintu a) (.Vfloat (Float.of_intu n))
              (.Vsingle (Float32'.of_intu n)) hfloat
            change some (Val.Vsingle (Float.to_single (Float.of_intu n))) =
              some (Val.Vsingle (Float32'.of_intu n))
            have hf := (Float32'.of_intu_double n).symm
            change Float.to_single (Float.of_intu n) =
              Float32'.of_intu n at hf
            exact congrArg (fun f => some (Val.Vsingle f)) hf
    | Vundef => simp [Val.singleofintu] at hconv
    | Vlong n => simp [Val.singleofintu] at hconv
    | Vfloat f => simp [Val.singleofintu] at hconv
    | Vsingle f => simp [Val.singleofintu] at hconv
    | Vptr b ofs => simp [Val.singleofintu] at hconv

/-! ## Address recognition -/

private theorem eval_addressing_fallback (le : Letenv) (a : Expr)
    (v : Val) (b : Block) (ofs : Ptrofs)
    (ha : EvalExpr ge sp e m le a v) (hv : v = .Vptr b ofs) :
    ∃ values, EvalExprList ge sp e m le (.Econs a .Enil) values ∧
      eval_addressing ge sp (.Aindexed 0) values = some v := by
  subst v
  refine ⟨[.Vptr b ofs],
    .eval_Econs le a .Enil (.Vptr b ofs) [] ha (.eval_Enil le), ?_⟩
  simp [eval_addressing, eval_addressing64, Archi.ptr64, Val.addl,
    POfs.of_int64_eq]
  rw [show I64.repr 0 = POfs.zero by decide, POfs.add_zero]

private theorem eval_addressing_oleal (le : Letenv) (addr : Addressing)
    (args : ExprList) (v : Val)
    (ha : EvalExpr ge sp e m le (.Eop (.Oleal addr) args) v) :
    ∃ values, EvalExprList ge sp e m le args values ∧
      eval_addressing ge sp addr values = some v := by
  obtain ⟨values, hargs, hop⟩ :=
    eval_op_inv ge sp e m le (.Oleal addr) args v ha
  have heval : eval_operation ge sp (.Oleal addr) values m =
      eval_addressing64 ge sp addr values := rfl
  rw [heval] at hop
  exact ⟨values, hargs, by simpa [eval_addressing, Archi.ptr64] using hop⟩

/-- `SelectOpproof.eval_addressing`. -/
theorem eval_addressing (le : Letenv) (chunk : MemoryChunk)
    (a : Expr) (v : Val) (b : Block) (ofs : Ptrofs)
    (ha : EvalExpr ge sp e m le a v) (hv : v = .Vptr b ofs) :
    match SelectOp.addressing chunk a with
    | (mode, args) => ∃ values,
        EvalExprList ge sp e m le args values ∧
        eval_addressing ge sp mode values = some v := by
  simp only [SelectOp.addressing, Archi.ptr64, Bool.not_true,
    Bool.false_and, Bool.true_and]
  split
  · exact eval_addressing_fallback ge sp e m le _ v b ofs ha hv
  · split
    · exact eval_addressing_oleal ge sp e m _ _ _ _ ha
    · exact eval_addressing_fallback ge sp e m le _ v b ofs ha hv
  · exact eval_addressing_fallback ge sp e m le a v b ofs ha hv

/-! ## Arguments of builtins -/

private theorem eval_exprlist_one_inv (a : Expr) (values : List Val)
    (h : EvalExprList ge sp e m [] (.Econs a .Enil) values) :
    ∃ v, values = [v] ∧ EvalExpr ge sp e m [] a v := by
  cases h with
  | eval_Econs _ _ _ v tailValues ha htail =>
      cases htail
      exact ⟨v, rfl, ha⟩

/-- `SelectOpproof.eval_builtin_arg_addr`. -/
theorem eval_builtin_arg_addr (addr : Addressing) (args : ExprList)
    (values : List Val) (v : Val)
    (hargs : EvalExprList ge sp e m [] args values)
    (haddr : LCC.eval_addressing ge sp addr values = some v) :
    CminorSel.EvalBuiltinArg ge sp e m
      (SelectOp.builtin_arg_addr addr args) v := by
  simp only [SelectOp.builtin_arg_addr, Archi.ptr64, if_true]
  split
  · rename_i n a
    obtain ⟨x, rfl, ha⟩ := eval_exprlist_one_inv ge sp e m a values hargs
    have hv : Val.addl x (.Vlong (I64.repr n)) = v := by
      simpa [LCC.eval_addressing, Archi.ptr64, eval_addressing64] using haddr
    subst v
    simpa only [Archi.ptr64, if_true] using
      (CminorSel.EvalBuiltinArg.eval_BA_addptr
        (.BA a) (.BA_long (I64.repr n)) x (.Vlong (I64.repr n))
        (CminorSel.EvalBuiltinArg.eval_BA a x ha)
        (CminorSel.EvalBuiltinArg.eval_BA_long (I64.repr n)))
  · rename_i id ofs
    cases hargs
    rw [LCC.eval_addressing_Aglobal] at haddr
    cases haddr
    exact .eval_BA_addrglobal id ofs
  · rename_i ofs
    cases hargs
    rw [LCC.eval_addressing_Ainstack] at haddr
    cases haddr
    exact .eval_BA_addrstack ofs
  · exact CminorSel.EvalBuiltinArg.eval_BA _ _
      (.eval_Eop [] (Olea_ptr addr) args values v hargs
        (by simpa only [eval_Olea_ptr] using haddr))

private theorem eval_exprlist_two_inv (le : Letenv) (a₁ a₂ : Expr)
    (values : List Val)
    (h : EvalExprList ge sp e m le (.Econs a₁ (.Econs a₂ .Enil)) values) :
    ∃ v₁ v₂, values = [v₁, v₂] ∧
      EvalExpr ge sp e m le a₁ v₁ ∧ EvalExpr ge sp e m le a₂ v₂ := by
  cases h with
  | eval_Econs _ _ _ v₁ tailValues h₁ htail =>
      cases htail with
      | eval_Econs _ _ _ v₂ tailValues h₂ hnil =>
          cases hnil
          exact ⟨v₁, v₂, rfl, h₁, h₂⟩

omit [ExternalCalls] in
private theorem eval_operation_makelong (v₁ v₂ : Val) :
    eval_operation ge sp .Omakelong [v₁, v₂] m =
      some (Val.longofwords v₁ v₂) := rfl

/-- `SelectOpproof.eval_builtin_arg`. -/
theorem eval_builtin_arg (a : Expr) (v : Val)
    (ha : EvalExpr ge sp e m [] a v) :
    CminorSel.EvalBuiltinArg ge sp e m (SelectOp.builtin_arg a) v := by
  simp only [SelectOp.builtin_arg, Archi.ptr64, if_true]
  split
  · rename_i n
    have hop := eval_op0_inv ge sp e m [] (.Ointconst n) v ha
    rw [eval_operation_intconst] at hop
    cases hop
    exact .eval_BA_int n
  · rename_i n
    have hop := eval_op0_inv ge sp e m [] (.Olongconst n) v ha
    change some (.Vlong n) = some v at hop
    cases hop
    exact .eval_BA_long n
  · rename_i addr args
    exact .eval_BA (.Eop (.Olea addr) args) v ha
  · rename_i addr args
    obtain ⟨values, hargs, hop⟩ :=
      eval_op_inv ge sp e m [] (.Oleal addr) args v ha
    change eval_addressing64 ge sp addr values = some v at hop
    exact eval_builtin_arg_addr ge sp e m addr args values v hargs
      (by simpa [LCC.eval_addressing, Archi.ptr64] using hop)
  · rename_i hi lo
    obtain ⟨values, hargs, hop⟩ :=
      eval_op_inv ge sp e m [] .Omakelong _ v ha
    obtain ⟨vhi, vlo, rfl, hhi, hlo⟩ :=
      eval_exprlist_two_inv ge sp e m [] _ _ values hargs
    have hhiop := eval_op0_inv ge sp e m [] (.Ointconst hi) vhi hhi
    have hloop := eval_op0_inv ge sp e m [] (.Ointconst lo) vlo hlo
    rw [eval_operation_intconst] at hhiop hloop
    cases hhiop
    cases hloop
    change some (.Vlong (I64.ofwords hi lo)) = some v at hop
    cases hop
    exact .eval_BA_long (I64.ofwords hi lo)
  · rename_i _ argHi argLo _
    obtain ⟨values, hargs, hop⟩ :=
      eval_op_inv ge sp e m [] .Omakelong _ v ha
    obtain ⟨vhi, vlo, rfl, hhi, hlo⟩ :=
      eval_exprlist_two_inv ge sp e m [] argHi argLo values hargs
    have hv : Val.longofwords vhi vlo = v := by
      rw [eval_operation_makelong] at hop
      exact Option.some.inj hop
    subst v
    exact .eval_BA_splitlong argHi argLo vhi vlo hhi hlo
  · rename_i chunk id ofs
    cases ha with
    | eval_Eload _ _ _ _ values vaddr _ hargs haddr hload =>
        cases hargs
        rw [LCC.eval_addressing_Aglobal] at haddr
        cases haddr
        exact .eval_BA_loadglobal chunk id ofs v hload
  · rename_i chunk ofs
    cases ha with
    | eval_Eload _ _ _ _ values vaddr _ hargs haddr hload =>
        cases hargs
        rw [LCC.eval_addressing_Ainstack] at haddr
        cases haddr
        exact .eval_BA_loadstack chunk ofs v hload
  · exact .eval_BA a v ha

/-! ## Platform-specific known builtins -/

omit [ExternalCalls] in
private theorem platform_builtin_sem_fmin (v₁ v₂ : Val) :
    platform_builtin_sem .BI_fmin [v₁, v₂] = some (minf v₁ v₂) := by
  cases v₁ <;> cases v₂ <;> rfl

omit [ExternalCalls] in
private theorem platform_builtin_sem_fmax (v₁ v₂ : Val) :
    platform_builtin_sem .BI_fmax [v₁, v₂] = some (maxf v₁ v₂) := by
  cases v₁ <;> cases v₂ <;> rfl

/-- `SelectOpproof.eval_platform_builtin`. -/
theorem eval_platform_builtin (bf : platform_builtin) (args : ExprList)
    (a : Expr) (values : List Val) (v : Val) (le : Letenv)
    (hselect : SelectOp.platform_builtin bf args = some a)
    (hargs : EvalExprList ge sp e m le args values)
    (hsem : platform_builtin_sem bf values = some v) :
    ∃ v', EvalExpr ge sp e m le a v' ∧ Val.lessdef v v' := by
  cases bf with
  | BI_fmin =>
      cases args with
      | Enil => simp [SelectOp.platform_builtin] at hselect
      | Econs a₁ tail =>
          cases tail with
          | Enil => simp [SelectOp.platform_builtin] at hselect
          | Econs a₂ tail =>
              cases tail with
              | Econs a₃ tail => simp [SelectOp.platform_builtin] at hselect
              | Enil =>
                  simp only [SelectOp.platform_builtin,
                    Option.some.injEq] at hselect
                  subst a
                  obtain ⟨v₁, v₂, rfl, ha₁, ha₂⟩ :=
                    eval_exprlist_two_inv ge sp e m le a₁ a₂ values hargs
                  rw [platform_builtin_sem_fmin] at hsem
                  have hv : minf v₁ v₂ = v := Option.some.inj hsem
                  subst v
                  exact ⟨minf v₁ v₂,
                    eval_op2 ge sp e m le .Ominf a₁ a₂ v₁ v₂ _ ha₁ ha₂ rfl,
                    .lessdef_refl _⟩
  | BI_fmax =>
      cases args with
      | Enil => simp [SelectOp.platform_builtin] at hselect
      | Econs a₁ tail =>
          cases tail with
          | Enil => simp [SelectOp.platform_builtin] at hselect
          | Econs a₂ tail =>
              cases tail with
              | Econs a₃ tail => simp [SelectOp.platform_builtin] at hselect
              | Enil =>
                  simp only [SelectOp.platform_builtin,
                    Option.some.injEq] at hselect
                  subst a
                  obtain ⟨v₁, v₂, rfl, ha₁, ha₂⟩ :=
                    eval_exprlist_two_inv ge sp e m le a₁ a₂ values hargs
                  rw [platform_builtin_sem_fmax] at hsem
                  have hv : maxf v₁ v₂ = v := Option.some.inj hsem
                  subst v
                  exact ⟨maxf v₁ v₂,
                    eval_op2 ge sp e m le .Omaxf a₁ a₂ v₁ v₂ _ ha₁ ha₂ rfl,
                    .lessdef_refl _⟩

end SmartConstructors

end SelectOpproof
end LCC
