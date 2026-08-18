/-
  LCC — Lean C Compiler
  Port of CompCert `backend/NeedDomain.v`.

  Abstract domain for neededness analysis.
-/
import LCC.Backend.ValueDomain
import LCC.Lib.IntvSets

namespace LCC
namespace NeedDomain

open ValueDomain

/-! ## Neededness for values -/

/-- `NeedDomain.nval`. -/
inductive nval : Type where
  | Nothing
  | I (mask : Int32)
  | L (mask : Int64)
  | All
  deriving Repr, DecidableEq

/-- `NeedDomain.eq_nval`. -/
def eq_nval (x y : nval) : Decidable (x = y) := inferInstance

/-- Agreement of the selected bits of two 32-bit integers. -/
def iagree (p q mask : Int32) : Prop :=
  ∀ i, i < I32.wordsize → I32.testbit mask i = true →
    I32.testbit p i = I32.testbit q i

/-- Agreement of the selected bits of two 64-bit integers. -/
def lagree (p q mask : Int64) : Prop :=
  ∀ i, i < I64.wordsize → I64.testbit mask i = true →
    I64.testbit p i = I64.testbit q i

/-- `NeedDomain.vagree`. -/
def vagree (v w : Val) : nval → Prop
  | .Nothing => True
  | .I mask =>
      match v, w with
      | .Vint p, .Vint q => iagree p q mask
      | .Vint _, _ => False
      | _, _ => True
  | .L mask =>
      match v, w with
      | .Vlong p, .Vlong q => lagree p q mask
      | .Vlong _, _ => False
      | _, _ => True
  | .All => Val.lessdef v w

/-- `NeedDomain.vagree_same`. -/
theorem vagree_same (v : Val) (x : nval) : vagree v v x := by
  cases x with
  | Nothing => trivial
  | I => cases v <;> simp [vagree, iagree]
  | L => cases v <;> simp [vagree, lagree]
  | All => exact .lessdef_refl v

/-- `NeedDomain.vagree_lessdef`. -/
theorem vagree_lessdef {v w : Val} (x : nval) (h : Val.lessdef v w) :
    vagree v w x := by
  cases h with
  | lessdef_refl => exact vagree_same _ _
  | lessdef_undef =>
      cases x <;> simp [vagree]
      exact .lessdef_undef _

/-- `NeedDomain.lessdef_vagree`. -/
theorem lessdef_vagree {v w : Val} (h : vagree v w .All) :
    Val.lessdef v w := h

/-- Pointwise value agreement, defaulting a missing need list to `All`. -/
inductive vagree_list : List Val → List Val → List nval → Prop where
  | nil (needs : List nval) : vagree_list [] [] needs
  | default {v₁ v₂ : Val} {vl₁ vl₂ : List Val}
      (hhead : vagree v₁ v₂ .All) (htail : vagree_list vl₁ vl₂ []) :
      vagree_list (v₁ :: vl₁) (v₂ :: vl₂) []
  | cons {v₁ v₂ : Val} {vl₁ vl₂ : List Val} {nv : nval}
      {needs : List nval} (hhead : vagree v₁ v₂ nv)
      (htail : vagree_list vl₁ vl₂ needs) :
      vagree_list (v₁ :: vl₁) (v₂ :: vl₂) (nv :: needs)

/-- `NeedDomain.lessdef_vagree_list`. -/
theorem lessdef_vagree_list {vl₁ vl₂ : List Val}
    (h : vagree_list vl₁ vl₂ []) : Val.lessdef_list vl₁ vl₂ := by
  cases h with
  | nil => exact .lessdef_list_nil
  | default hhead htail =>
      exact .lessdef_list_cons (lessdef_vagree hhead) (lessdef_vagree_list htail)

/-- `NeedDomain.vagree_lessdef_list`. -/
theorem vagree_lessdef_list {vl₁ vl₂ : List Val}
    (h : Val.lessdef_list vl₁ vl₂) (needs : List nval) :
    vagree_list vl₁ vl₂ needs := by
  induction h generalizing needs with
  | lessdef_list_nil => exact .nil needs
  | lessdef_list_cons hhead _ ih =>
      cases needs with
      | nil => exact .default (vagree_lessdef .All hhead) (ih [])
      | cons nv needs => exact .cons (vagree_lessdef nv hhead) (ih needs)

/-! ### Ordering and least upper bounds -/

/-- Reverse neededness ordering: the left need is at least as demanding. -/
inductive nge : nval → nval → Prop where
  | nothing (x : nval) : nge .All x
  | all (x : nval) : nge x .Nothing
  | int {m₁ m₂ : Int32}
      (hbits : ∀ i, i < I32.wordsize → I32.testbit m₂ i = true →
        I32.testbit m₁ i = true) : nge (.I m₁) (.I m₂)
  | long {m₁ m₂ : Int64}
      (hbits : ∀ i, i < I64.wordsize → I64.testbit m₂ i = true →
        I64.testbit m₁ i = true) : nge (.L m₁) (.L m₂)

/-- `NeedDomain.nge_refl`. -/
theorem nge_refl (x : nval) : nge x x := by
  cases x with
  | Nothing => exact .all _
  | All => exact .nothing _
  | I m => exact .int (fun _ _ h => h)
  | L m => exact .long (fun _ _ h => h)

/-- `NeedDomain.nge_trans`. -/
theorem nge_trans {x y z : nval} (hxy : nge x y) (hyz : nge y z) : nge x z := by
  cases hxy with
  | nothing => exact .nothing _
  | all _ =>
      cases hyz with
      | all => exact .all _
  | int hxy =>
      cases hyz with
      | all => exact .all _
      | int hyz => exact .int (fun i hi h => hxy i hi (hyz i hi h))
  | long hxy =>
      cases hyz with
      | all => exact .all _
      | long hyz => exact .long (fun i hi h => hxy i hi (hyz i hi h))

/-- More demanding agreement implies less demanding agreement. -/
theorem nge_agree {v w : Val} {x y : nval} (hxy : nge x y)
    (h : vagree v w x) : vagree v w y := by
  cases hxy with
  | nothing => exact vagree_lessdef _ h
  | all => trivial
  | int hbits =>
      cases v <;> cases w <;> simp only [vagree] at h ⊢
      all_goals try trivial
      all_goals try contradiction
      intro i hi hm
      exact h i hi (hbits i hi hm)
  | long hbits =>
      cases v <;> cases w <;> simp only [vagree] at h ⊢
      all_goals try trivial
      all_goals try contradiction
      intro i hi hm
      exact h i hi (hbits i hi hm)

/-- `NeedDomain.nlub`. -/
def nlub : nval → nval → nval
  | .Nothing, y => y
  | x, .Nothing => x
  | .I m₁, .I m₂ => .I (I32.or m₁ m₂)
  | .L m₁, .L m₂ => .L (I64.or m₁ m₂)
  | _, _ => .All

/-- `NeedDomain.nge_lub_l`. -/
theorem nge_lub_l (x y : nval) : nge (nlub x y) x := by
  cases x with
  | Nothing => exact .all _
  | All =>
      cases y <;> exact .nothing _
  | I m₁ =>
      cases y with
      | Nothing => exact nge_refl _
      | I m₂ =>
          apply nge.int
          intro i hi h
          rw [I32.bits_or]
          simp [h]
      | L _ | All => exact .nothing _
  | L m₁ =>
      cases y with
      | Nothing => exact nge_refl _
      | L m₂ =>
          apply nge.long
          intro i hi h
          unfold I64.testbit I64.or
          rw [BitVec.getLsbD_or]
          simp only [Bool.or_eq_true]
          exact Or.inl h
      | I _ | All => exact .nothing _

/-- `NeedDomain.nge_lub_r`. -/
theorem nge_lub_r (x y : nval) : nge (nlub x y) y := by
  cases y with
  | Nothing => exact .all _
  | All =>
      cases x <;> exact .nothing _
  | I m₂ =>
      cases x with
      | Nothing => exact nge_refl _
      | I m₁ =>
          apply nge.int
          intro i hi h
          rw [I32.bits_or]
          simp [h]
      | L _ | All => exact .nothing _
  | L m₂ =>
      cases x with
      | Nothing => exact nge_refl _
      | L m₁ =>
          apply nge.long
          intro i hi h
          unfold I64.testbit I64.or
          rw [BitVec.getLsbD_or]
          simp only [Bool.or_eq_true]
          exact Or.inr h
      | I _ | All => exact .nothing _

/-! ### Agreement between 32-bit integers -/

/-- `NeedDomain.iagree_refl`. -/
theorem iagree_refl (p mask : Int32) : iagree p p mask :=
  fun _ _ _ => rfl

/-- `NeedDomain.eq_same_bits`. -/
theorem eq_same_bits (i : Nat) {x y : Int32} (h : x = y) :
    I32.testbit x i = I32.testbit y i := congrArg (fun z => I32.testbit z i) h

/-- `NeedDomain.iagree_and_eq`. -/
theorem iagree_and_eq (x y mask : Int32) :
    iagree x y mask ↔ I32.and x mask = I32.and y mask := by
  constructor
  · intro h
    apply I32.same_bits_eq
    intro i hi
    rw [I32.bits_and, I32.bits_and]
    cases hm : I32.testbit mask i
    · simp
    · simp only [Bool.and_true]
      exact h i hi hm
  · intro h i hi hm
    have hb := congrArg (fun z => I32.testbit z i) h
    rw [I32.bits_and, I32.bits_and, hm, Bool.and_true, Bool.and_true] at hb
    exact hb

/-- `NeedDomain.iagree_mone`. -/
theorem iagree_mone {p q : Int32} (h : iagree p q I32.mone) : p = q := by
  apply I32.same_bits_eq
  intro i hi
  exact h i hi (I32.bits_mone i hi)

/-- `NeedDomain.iagree_zero`. -/
theorem iagree_zero (p q : Int32) : iagree p q I32.zero := by
  intro i hi hm
  rw [I32.bits_zero] at hm
  contradiction

/-- `NeedDomain.iagree_and`. -/
theorem iagree_and {x y n m : Int32}
    (h : iagree x y (I32.and m n)) :
    iagree (I32.and x n) (I32.and y n) m := by
  intro i hi hm
  rw [I32.bits_and, I32.bits_and]
  cases hn : I32.testbit n i
  · simp
  · simp only [Bool.and_true]
    apply h i hi
    rw [I32.bits_and, hm, hn]
    rfl

/-- `NeedDomain.iagree_not`. -/
theorem iagree_not {x y m : Int32} (h : iagree x y m) :
    iagree (I32.not x) (I32.not y) m := by
  intro i hi hm
  rw [I32.bits_not _ _ hi, I32.bits_not _ _ hi, h i hi hm]

/-- `NeedDomain.iagree_not'`. -/
theorem iagree_not' {x y m : Int32}
    (h : iagree (I32.not x) (I32.not y) m) : iagree x y m := by
  rw [← I32.not_involutive x, ← I32.not_involutive y]
  exact iagree_not h

/-- `NeedDomain.iagree_or`. -/
theorem iagree_or {x y n m : Int32}
    (h : iagree x y (I32.and m (I32.not n))) :
    iagree (I32.or x n) (I32.or y n) m := by
  intro i hi hm
  rw [I32.bits_or, I32.bits_or]
  cases hn : I32.testbit n i with
  | false =>
      simp only [Bool.or_false]
      apply h i hi
      rw [I32.bits_and, I32.bits_not _ _ hi, hm, hn]
      rfl
  | true => simp

/-- `NeedDomain.iagree_bitwise_binop`. -/
theorem iagree_bitwise_binop (sem : Bool → Bool → Bool)
    (f : Int32 → Int32 → Int32)
    (hsem : ∀ x y i, i < I32.wordsize →
      I32.testbit (f x y) i = sem (I32.testbit x i) (I32.testbit y i))
    {x₁ x₂ y₁ y₂ m : Int32} (h₁ : iagree x₁ y₁ m)
    (h₂ : iagree x₂ y₂ m) : iagree (f x₁ x₂) (f y₁ y₂) m := by
  intro i hi hm
  rw [hsem _ _ _ hi, hsem _ _ _ hi, h₁ i hi hm, h₂ i hi hm]

/-- `NeedDomain.iagree_shl`. -/
theorem iagree_shl {x y m n : Int32}
    (h : iagree x y (I32.shru m n)) :
    iagree (I32.shl x n) (I32.shl y n) m := by
  intro i hi hm
  rw [I32.bits_shl _ _ _ hi, I32.bits_shl _ _ _ hi]
  by_cases hlo : i < n.toNat
  · simp [hlo]
  · rw [if_neg hlo, if_neg hlo]
    apply h (i - n.toNat) (by omega)
    rw [I32.bits_shru _ _ _ (by omega)]
    have heq : i - n.toNat + n.toNat = i := by omega
    rw [heq, if_pos hi]
    exact hm

/-- `NeedDomain.iagree_shru`. -/
theorem iagree_shru {x y m n : Int32}
    (h : iagree x y (I32.shl m n)) :
    iagree (I32.shru x n) (I32.shru y n) m := by
  intro i hi hm
  rw [I32.bits_shru _ _ _ hi, I32.bits_shru _ _ _ hi]
  by_cases hsum : i + n.toNat < I32.wordsize
  · rw [if_pos hsum, if_pos hsum]
    apply h (i + n.toNat) hsum
    rw [I32.bits_shl _ _ _ hsum, if_neg (by omega)]
    have heq : i + n.toNat - n.toNat = i := by omega
    rw [heq]
    exact hm
  · simp [hsum]

/-- `NeedDomain.iagree_shr_1`. -/
theorem iagree_shr_1 {x y m n : Int32}
    (hmask : I32.shru (I32.shl m n) n = m)
    (h : iagree x y (I32.shl m n)) :
    iagree (I32.shr x n) (I32.shr y n) m := by
  intro i hi hm
  have hm' : I32.testbit (I32.shru (I32.shl m n) n) i = true := by
    rw [hmask]
    exact hm
  rw [I32.bits_shru _ _ _ hi] at hm'
  by_cases hsum : i + n.toNat < I32.wordsize
  · rw [if_pos hsum] at hm'
    rw [I32.bits_shr _ _ _ hi, I32.bits_shr _ _ _ hi, if_pos hsum]
    exact h _ hsum hm'
  · rw [if_neg hsum] at hm'
    contradiction

/-- `NeedDomain.iagree_shr`. -/
theorem iagree_shr {x y m n : Int32}
    (h : iagree x y
      (I32.or (I32.shl m n) (I32.repr I32.min_signed))) :
    iagree (I32.shr x n) (I32.shr y n) m := by
  intro i hi hm
  rw [I32.bits_shr _ _ _ hi, I32.bits_shr _ _ _ hi]
  let j := if i + n.toNat < I32.wordsize then i + n.toNat else I32.wordsize - 1
  have hj : j < I32.wordsize := by
    dsimp [j]
    split <;> omega
  apply h j hj
  rw [I32.bits_or]
  simp only [Bool.or_eq_true]
  by_cases hsum : i + n.toNat < I32.wordsize
  · left
    have hnot : ¬j < n.toNat := by
      have : j = i + n.toNat := by simp [j, hsum]
      omega
    rw [I32.bits_shl _ _ _ hj, if_neg hnot]
    have heq : j - n.toNat = i := by simp [j, hsum]
    rw [heq]
    exact hm
  · right
    have hjtop : j = I32.wordsize - 1 := by simp [j, hsum]
    rw [hjtop]
    decide

/-- `NeedDomain.iagree_rol`. -/
theorem iagree_rol {p q m amount : Int32}
    (h : iagree p q (I32.ror m amount)) :
    iagree (I32.rol p amount) (I32.rol q amount) m := by
  intro i hi hm
  rw [I32.bits_rol _ _ _ hi, I32.bits_rol _ _ _ hi]
  let j := (i + I32.wordsize - amount.toNat % I32.wordsize) % I32.wordsize
  have hj : j < I32.wordsize := Nat.mod_lt _ (by decide)
  apply h j hj
  rw [I32.bits_ror _ _ _ hj]
  have heq : (j + amount.toNat) % I32.wordsize = i := by
    dsimp [j]
    change (((i + 32 - amount.toNat % 32) % 32 + amount.toNat) % 32) = i
    change i < 32 at hi
    omega
  rw [heq]
  exact hm

/-- `NeedDomain.iagree_ror`. -/
theorem iagree_ror {p q m amount : Int32}
    (h : iagree p q (I32.rol m amount)) :
    iagree (I32.ror p amount) (I32.ror q amount) m := by
  intro i hi hm
  rw [I32.bits_ror _ _ _ hi, I32.bits_ror _ _ _ hi]
  let j := (i + amount.toNat) % I32.wordsize
  have hj : j < I32.wordsize := Nat.mod_lt _ (by decide)
  apply h j hj
  rw [I32.bits_rol _ _ _ hj]
  have heq :
      (j + I32.wordsize - amount.toNat % I32.wordsize) % I32.wordsize = i := by
    dsimp [j]
    change (((i + amount.toNat) % 32 + 32 - amount.toNat % 32) % 32) = i
    change i < 32 at hi
    omega
  rw [heq]
  exact hm

/-! ## Agreement between 64-bit integers -/

/-- `NeedDomain.lagree_refl`. -/
theorem lagree_refl (p m : Int64) : lagree p p m := by
  intro _ _ _
  rfl

/-- `NeedDomain.eq_same_bits64`. -/
theorem eq_same_bits64 (i : Nat) {x y : Int64} (h : x = y) :
    I64.testbit x i = I64.testbit y i := congrArg (fun z => I64.testbit z i) h

private theorem bits_zero64 (i : Nat) : I64.testbit I64.zero i = false := by
  exact BitVec.getLsbD_zero

private theorem bits_or64 (x y : Int64) (i : Nat) :
    I64.testbit (I64.or x y) i =
      (I64.testbit x i || I64.testbit y i) := by
  exact BitVec.getLsbD_or

private theorem bits_xor64 (x y : Int64) (i : Nat) :
    I64.testbit (I64.xor x y) i =
      xor (I64.testbit x i) (I64.testbit y i) := by
  exact BitVec.getLsbD_xor

private theorem bits_not64 (x : Int64) (i : Nat) (hi : i < I64.wordsize) :
    I64.testbit (I64.not x) i = !I64.testbit x i := by
  unfold I64.testbit
  rw [I64.not_def, BitVec.getLsbD_not]
  change i < 64 at hi
  rw [show decide (i < 64) = true from decide_eq_true hi]
  rfl

/-- `NeedDomain.lagree_and_eq`. -/
theorem lagree_and_eq {x y mask : Int64} :
    lagree x y mask ↔ I64.and x mask = I64.and y mask := by
  constructor
  · intro h
    apply I64.same_bits_eq
    intro i hi
    rw [I64.bits_and, I64.bits_and]
    cases hm : I64.testbit mask i with
    | false => simp
    | true =>
        simp only [Bool.and_true]
        exact h i hi hm
  · intro h i hi hm
    have hb := eq_same_bits64 i h
    rw [I64.bits_and, I64.bits_and, hm, Bool.and_true, Bool.and_true] at hb
    exact hb

/-- `NeedDomain.lagree_mone`. -/
theorem lagree_mone {p q : Int64} (h : lagree p q I64.mone) : p = q := by
  apply I64.same_bits_eq
  intro i hi
  exact h i hi (I64.bits_mone i hi)

/-- `NeedDomain.lagree_zero`. -/
theorem lagree_zero (p q : Int64) : lagree p q I64.zero := by
  intro i _ hm
  rw [bits_zero64] at hm
  contradiction

/-- `NeedDomain.lagree_and`. -/
theorem lagree_and {x y n m : Int64}
    (h : lagree x y (I64.and m n)) :
    lagree (I64.and x n) (I64.and y n) m := by
  intro i hi hm
  rw [I64.bits_and, I64.bits_and]
  cases hn : I64.testbit n i with
  | false => simp
  | true =>
      simp only [Bool.and_true]
      apply h i hi
      rw [I64.bits_and, hm, hn]
      rfl

/-- `NeedDomain.lagree_not`. -/
theorem lagree_not {x y m : Int64} (h : lagree x y m) :
    lagree (I64.not x) (I64.not y) m := by
  intro i hi hm
  rw [bits_not64 _ _ hi, bits_not64 _ _ hi, h i hi hm]

/-- `NeedDomain.lagree_not'`. -/
theorem lagree_not' {x y m : Int64}
    (h : lagree (I64.not x) (I64.not y) m) : lagree x y m := by
  rw [← I64.not_involutive x, ← I64.not_involutive y]
  exact lagree_not h

/-- `NeedDomain.lagree_or`. -/
theorem lagree_or {x y n m : Int64}
    (h : lagree x y (I64.and m (I64.not n))) :
    lagree (I64.or x n) (I64.or y n) m := by
  intro i hi hm
  rw [bits_or64, bits_or64]
  cases hn : I64.testbit n i with
  | false =>
      simp only [Bool.or_false]
      apply h i hi
      rw [I64.bits_and, bits_not64 _ _ hi, hm, hn]
      rfl
  | true => simp

/-- `NeedDomain.lagree_bitwise_binop`. -/
theorem lagree_bitwise_binop (sem : Bool → Bool → Bool)
    (f : Int64 → Int64 → Int64)
    (hsem : ∀ x y i, i < I64.wordsize →
      I64.testbit (f x y) i = sem (I64.testbit x i) (I64.testbit y i))
    {x₁ x₂ y₁ y₂ m : Int64} (h₁ : lagree x₁ y₁ m)
    (h₂ : lagree x₂ y₂ m) : lagree (f x₁ x₂) (f y₁ y₂) m := by
  intro i hi hm
  rw [hsem _ _ _ hi, hsem _ _ _ hi, h₁ i hi hm, h₂ i hi hm]

private theorem mixed_count_toNat (n : Int32) :
    (I64.repr (I32.unsigned n)).toNat = n.toNat := by
  simp only [I64.repr, I32.unsigned, BitVec.toNat_ofInt]
  rw [Int.emod_eq_of_lt (by omega)
    (by norm_cast; exact Nat.lt_of_lt_of_le n.isLt (by omega)), Int.toNat_natCast]

private theorem bits_shl64 (x y : Int64) (i : Nat) (hi : i < I64.wordsize) :
    I64.testbit (I64.shl x y) i =
      if i < y.toNat then false else I64.testbit x (i - y.toNat) := by
  unfold I64.testbit I64.shl
  rw [BitVec.getLsbD_shiftLeft']
  simp only [I64.wordsize] at hi
  by_cases hiy : i < y.toNat <;> simp [hi, hiy]

private theorem bits_shr64 (x y : Int64) (i : Nat) (hi : i < I64.wordsize) :
    I64.testbit (I64.shr x y) i =
      if i + y.toNat < I64.wordsize then I64.testbit x (i + y.toNat)
      else I64.testbit x (I64.wordsize - 1) := by
  unfold I64.testbit I64.shr
  rw [BitVec.getLsbD_sshiftRight']
  simp only [I64.wordsize] at hi ⊢
  have hnot : ¬64 ≤ i := by omega
  rw [show decide (64 ≤ i) = false from decide_eq_false hnot]
  simp only [Bool.not_false, Bool.true_and, BitVec.msb_eq_getLsbD_last]
  simp only [Nat.add_comm]

private theorem bits_shl64' (x : Int64) (y : Int32) (i : Nat)
    (hi : i < I64.wordsize) :
    I64.testbit (I64.shl' x y) i =
      if i < y.toNat then false else I64.testbit x (i - y.toNat) := by
  unfold I64.shl'
  rw [bits_shl64 _ _ _ hi, mixed_count_toNat]

private theorem bits_shru64' (x : Int64) (y : Int32) (i : Nat)
    (hi : i < I64.wordsize) :
    I64.testbit (I64.shru' x y) i =
      if i + y.toNat < I64.wordsize then I64.testbit x (i + y.toNat)
      else false := by
  unfold I64.shru'
  rw [I64.bits_shru _ _ _ hi, mixed_count_toNat]

private theorem bits_shr64' (x : Int64) (y : Int32) (i : Nat)
    (hi : i < I64.wordsize) :
    I64.testbit (I64.shr' x y) i =
      if i + y.toNat < I64.wordsize then I64.testbit x (i + y.toNat)
      else I64.testbit x (I64.wordsize - 1) := by
  unfold I64.shr'
  rw [bits_shr64 _ _ _ hi, mixed_count_toNat]

/-- `NeedDomain.lagree_shl`. -/
theorem lagree_shl {x y m : Int64} {n : Int32}
    (h : lagree x y (I64.shru' m n)) :
    lagree (I64.shl' x n) (I64.shl' y n) m := by
  intro i hi hm
  rw [bits_shl64' _ _ _ hi, bits_shl64' _ _ _ hi]
  by_cases hlo : i < n.toNat
  · simp [hlo]
  · rw [if_neg hlo, if_neg hlo]
    apply h (i - n.toNat) (by omega)
    rw [bits_shru64' _ _ _ (by omega)]
    have heq : i - n.toNat + n.toNat = i := by omega
    rw [heq, if_pos hi]
    exact hm

/-- `NeedDomain.lagree_shru`. -/
theorem lagree_shru {x y m : Int64} {n : Int32}
    (h : lagree x y (I64.shl' m n)) :
    lagree (I64.shru' x n) (I64.shru' y n) m := by
  intro i hi hm
  rw [bits_shru64' _ _ _ hi, bits_shru64' _ _ _ hi]
  by_cases hsum : i + n.toNat < I64.wordsize
  · rw [if_pos hsum, if_pos hsum]
    apply h (i + n.toNat) hsum
    rw [bits_shl64' _ _ _ hsum, if_neg (by omega)]
    have heq : i + n.toNat - n.toNat = i := by omega
    rw [heq]
    exact hm
  · simp [hsum]

/-- `NeedDomain.lagree_shr_1`. -/
theorem lagree_shr_1 {x y m : Int64} {n : Int32}
    (hmask : I64.shru' (I64.shl' m n) n = m)
    (h : lagree x y (I64.shl' m n)) :
    lagree (I64.shr' x n) (I64.shr' y n) m := by
  intro i hi hm
  have hm' : I64.testbit (I64.shru' (I64.shl' m n) n) i = true := by
    rw [hmask]
    exact hm
  rw [bits_shru64' _ _ _ hi] at hm'
  by_cases hsum : i + n.toNat < I64.wordsize
  · rw [if_pos hsum] at hm'
    rw [bits_shr64' _ _ _ hi, bits_shr64' _ _ _ hi]
    simp only [if_pos hsum]
    exact h _ hsum hm'
  · rw [if_neg hsum] at hm'
    contradiction

/-- `NeedDomain.lagree_shr`. -/
theorem lagree_shr {x y m : Int64} {n : Int32}
    (h : lagree x y
      (I64.or (I64.shl' m n) (I64.repr I64.min_signed))) :
    lagree (I64.shr' x n) (I64.shr' y n) m := by
  intro i hi hm
  rw [bits_shr64' _ _ _ hi, bits_shr64' _ _ _ hi]
  by_cases hsum : i + n.toNat < I64.wordsize
  · simp only [if_pos hsum]
    apply h (i + n.toNat) hsum
    rw [bits_or64]
    simp only [Bool.or_eq_true]
    left
    rw [bits_shl64' _ _ _ hsum, if_neg (by omega)]
    have heq : i + n.toNat - n.toNat = i := by omega
    rw [heq]
    exact hm
  · simp only [if_neg hsum]
    have htop : I64.wordsize - 1 < I64.wordsize := by decide
    apply h (I64.wordsize - 1) htop
    rw [bits_or64]
    simp only [Bool.or_eq_true]
    right
    decide

private theorem bits_ror64 (x y : Int64) (i : Nat) (hi : i < I64.wordsize) :
    I64.testbit (I64.ror x y) i =
      I64.testbit x ((i + y.toNat) % I64.wordsize) := by
  unfold I64.testbit I64.ror
  rw [BitVec.getLsbD_rotateRight]
  change i < 64 at hi
  change (bif decide (i < 64 - y.toNat % 64)
    then x.getLsbD (y.toNat % 64 + i)
    else decide (i < 64) && x.getLsbD (i - (64 - y.toNat % 64))) =
      x.getLsbD ((i + y.toNat) % 64)
  by_cases hc : i < 64 - y.toNat % 64
  · simp only [hc, decide_true, cond_true]
    have hr : y.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    have hsum : i + y.toNat % 64 < 64 := by omega
    have hmod : (i + y.toNat) % 64 = i + y.toNat % 64 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hsum]
    rw [hmod]
    exact congrArg x.getLsbD (by omega)
  · simp only [hc, decide_false, cond_false, hi]
    have hr : y.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    have hle : 64 ≤ i + y.toNat % 64 := by omega
    have hlt : i + y.toNat % 64 - 64 < 64 := by omega
    have hmod : (i + y.toNat) % 64 = i + y.toNat % 64 - 64 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hi,
        Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    exact congrArg x.getLsbD (by omega)

private theorem bits_rol64' (x : Int64) (y : Int32) (i : Nat)
    (hi : i < I64.wordsize) :
    I64.testbit (I64.rol' x y) i =
      I64.testbit x ((i + I64.wordsize - y.toNat % I64.wordsize) % I64.wordsize) := by
  unfold I64.rol'
  rw [I64.bits_rol _ _ _ hi, mixed_count_toNat]

private theorem bits_ror64' (x : Int64) (y : Int32) (i : Nat)
    (hi : i < I64.wordsize) :
    I64.testbit (I64.ror' x y) i =
      I64.testbit x ((i + y.toNat) % I64.wordsize) := by
  unfold I64.ror'
  rw [bits_ror64 _ _ _ hi, mixed_count_toNat]

/-- `NeedDomain.lagree_rol'`. -/
theorem lagree_rol' {p q m : Int64} {amount : Int32}
    (h : lagree p q (I64.ror m (I64.repr (I32.unsigned amount)))) :
    lagree (I64.rol' p amount) (I64.rol' q amount) m := by
  intro i hi hm
  rw [bits_rol64' _ _ _ hi, bits_rol64' _ _ _ hi]
  let j := (i + I64.wordsize - amount.toNat % I64.wordsize) % I64.wordsize
  have hj : j < I64.wordsize := Nat.mod_lt _ (by decide)
  apply h j hj
  rw [bits_ror64 _ _ _ hj, mixed_count_toNat]
  have heq : (j + amount.toNat) % I64.wordsize = i := by
    dsimp [j]
    change (((i + 64 - amount.toNat % 64) % 64 + amount.toNat) % 64) = i
    change i < 64 at hi
    omega
  rw [heq]
  exact hm

/-- `NeedDomain.lagree_rol`. -/
theorem lagree_rol {p q m amount : Int64}
    (h : lagree p q (I64.ror m amount)) :
    lagree (I64.rol p amount) (I64.rol q amount) m := by
  intro i hi hm
  rw [I64.bits_rol _ _ _ hi, I64.bits_rol _ _ _ hi]
  let j := (i + I64.wordsize - amount.toNat % I64.wordsize) % I64.wordsize
  have hj : j < I64.wordsize := Nat.mod_lt _ (by decide)
  apply h j hj
  rw [bits_ror64 _ _ _ hj]
  have heq : (j + amount.toNat) % I64.wordsize = i := by
    dsimp [j]
    change (((i + 64 - amount.toNat % 64) % 64 + amount.toNat) % 64) = i
    change i < 64 at hi
    omega
  rw [heq]
  exact hm

/-- `NeedDomain.lagree_ror`. -/
theorem lagree_ror {p q m : Int64} {amount : Int32}
    (h : lagree p q (I64.rol' m amount)) :
    lagree (I64.ror' p amount) (I64.ror' q amount) m := by
  intro i hi hm
  rw [bits_ror64' _ _ _ hi, bits_ror64' _ _ _ hi]
  let j := (i + amount.toNat) % I64.wordsize
  have hj : j < I64.wordsize := Nat.mod_lt _ (by decide)
  apply h j hj
  rw [bits_rol64' _ _ _ hj]
  have heq :
      (j + I64.wordsize - amount.toNat % I64.wordsize) % I64.wordsize = i := by
    dsimp [j]
    change (((i + amount.toNat) % 64 + 64 - amount.toNat % 64) % 64) = i
    change i < 64 at hi
    omega
  rw [heq]
  exact hm

/-! ## Agreement and modular arithmetic -/

private theorem testbit_repr_int32 (x : Int) (i : Nat)
    (hi : i < I32.wordsize) :
    I32.testbit (I32.repr x) i = Zbits.Ztestbit x i := by
  have hi' : i < 32 := hi
  unfold I32.testbit I32.repr
  rw [BitVec.getLsbD_eq_getElem (h := hi'), BitVec.getElem_eq_testBit_toNat,
    BitVec.toNat_ofInt]
  have epow : ((((2 : Nat) ^ 32 : Nat) : Int)) = (2 : Int) ^ 32 := by decide
  rw [epow]
  have hnonneg : 0 ≤ x % ((2 : Int) ^ 32) :=
    Int.emod_nonneg _ (by decide)
  have hcast : ((((x % ((2 : Int) ^ 32)).toNat : Nat) : Int)) =
      x % ((2 : Int) ^ 32) := Int.toNat_of_nonneg hnonneg
  rw [← Zbits.Ztestbit_natCast, hcast]
  exact (Zbits.same_bits_eqmod 32 x (x % (2 : Int) ^ 32) i
    (Zbits.eqmod_mod _ _) hi').symm

private theorem ztestbit_unsigned32 (x : Int32) (i : Nat)
    (hi : i < I32.wordsize) :
    Zbits.Ztestbit (I32.unsigned x) i = I32.testbit x i := by
  rw [I32.unsigned, Zbits.Ztestbit_natCast]
  symm
  change x.getLsbD i = x.toNat.testBit i
  calc
    x.getLsbD i = x[i] := BitVec.getLsbD_eq_getElem hi
    _ = x.toNat.testBit i := BitVec.getElem_eq_testBit_toNat x i hi

private theorem usize_le_wordsize (m : Int32) :
    ValueDomain.usize m ≤ I32.wordsize := by
  change ValueDomain.usize m ≤ 32
  unfold ValueDomain.usize
  split
  · simp
  · rename_i h
    have hlog : m.toNat.log2 < 32 := (Nat.log2_lt h).2 m.isLt
    omega

/-- `NeedDomain.eqmod_iagree`. -/
theorem eqmod_iagree {m : Int32} {x y : Int}
    (h : Zbits.eqmod ((2 : Int) ^ ValueDomain.usize m) x y) :
    iagree (I32.repr x) (I32.repr y) m := by
  intro i hi hm
  by_cases his : i < ValueDomain.usize m
  · rw [testbit_repr_int32 _ _ hi, testbit_repr_int32 _ _ hi]
    exact Zbits.same_bits_eqmod _ _ _ _ h his
  · have hz := ValueDomain.is_uns_usize m i hi (Nat.le_of_not_gt his)
    rw [hz] at hm
    contradiction

/-- `NeedDomain.complete_mask`. -/
def complete_mask (m : Int32) : Int32 :=
  I32.zero_ext (ValueDomain.usize m) I32.mone

/-- `NeedDomain.iagree_eqmod`. -/
theorem iagree_eqmod {x y m : Int32}
    (h : iagree x y (complete_mask m)) :
    Zbits.eqmod ((2 : Int) ^ ValueDomain.usize m)
      (I32.unsigned x) (I32.unsigned y) := by
  apply Zbits.eqmod_same_bits
  intro i hi
  have hiw : i < I32.wordsize :=
    Nat.lt_of_lt_of_le hi (usize_le_wordsize m)
  rw [ztestbit_unsigned32 _ _ hiw, ztestbit_unsigned32 _ _ hiw]
  apply h i hiw
  unfold complete_mask
  rw [I32.bits_zero_ext, if_pos hi, I32.bits_mone _ hiw]

private theorem pow_sub_one_mod_pow (n w : Nat) (hn : n ≤ w) :
    (2 ^ w - 1) % 2 ^ n = 2 ^ n - 1 := by
  by_cases hn0 : n = 0
  · subst n
    simp only [Nat.pow_zero, Nat.mod_one, Nat.sub_self]
  · have hsum : n + (w - n) = w := Nat.add_sub_of_le hn
    have hp : 2 ^ w = 2 ^ n * 2 ^ (w - n) := by
      rw [← Nat.pow_add, hsum]
    rw [hp]
    have hb : 1 ≤ 2 ^ (w - n) := Nat.one_le_two_pow
    have ha : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hprod : 2 ^ n * (2 ^ (w - n) - 1) + 2 ^ n =
        2 ^ n * 2 ^ (w - n) := by
      calc
        _ = 2 ^ n * (2 ^ (w - n) - 1) + 2 ^ n * 1 := by rw [Nat.mul_one]
        _ = 2 ^ n * (2 ^ (w - n) - 1 + 1) := (Nat.mul_add _ _ _).symm
        _ = _ := by rw [Nat.sub_add_cancel hb]
    have hdecomp : 2 ^ n * 2 ^ (w - n) - 1 =
        2 ^ n * (2 ^ (w - n) - 1) + (2 ^ n - 1) := by
      rw [← hprod]
      exact Nat.add_sub_assoc ha _
    rw [hdecomp, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem usize_pow_sub_one (n : Nat) :
    (if 2 ^ n - 1 = 0 then 0 else (2 ^ n - 1).log2 + 1) = n := by
  by_cases hn : n = 0
  · subst n
    simp
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hnonzero : 2 ^ n - 1 ≠ 0 := by
      have hp : 2 ^ 1 ≤ 2 ^ n :=
        Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
      omega
    have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel hnpos
    have hp : 2 ^ n = 2 ^ (n - 1) * 2 := by
      calc
        2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (fun k => 2 ^ k) hsucc.symm
        _ = 2 ^ (n - 1) * 2 := by rw [Nat.pow_succ]
    have hlower : 2 ^ (n - 1) ≤ 2 ^ n - 1 := by
      rw [hp]
      have := Nat.two_pow_pos (n - 1)
      omega
    have hupper : 2 ^ n - 1 < 2 ^ ((n - 1) + 1) := by
      rw [hsucc]
      exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    have hlog : (2 ^ n - 1).log2 = n - 1 :=
      (Nat.log2_eq_iff hnonzero).2 ⟨hlower, hupper⟩
    rw [if_neg hnonzero, hlog, hsucc]

private theorem complete_mask_toNat (m : Int32) :
    (complete_mask m).toNat = 2 ^ ValueDomain.usize m - 1 := by
  unfold complete_mask I32.zero_ext
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, I32.mone_allOnes,
    BitVec.toNat_allOnes,
    pow_sub_one_mod_pow (ValueDomain.usize m) 32 (usize_le_wordsize m)]
  rw [Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
    (Nat.pow_le_pow_right (n := 2) (by decide) (usize_le_wordsize m))

private theorem usize_complete_mask (m : Int32) :
    ValueDomain.usize (complete_mask m) = ValueDomain.usize m := by
  unfold ValueDomain.usize
  rw [complete_mask_toNat]
  exact usize_pow_sub_one _

/-- `NeedDomain.complete_mask_idem`. -/
theorem complete_mask_idem (m : Int32) :
    complete_mask (complete_mask m) = complete_mask m := by
  change I32.zero_ext (ValueDomain.usize (complete_mask m)) I32.mone =
    I32.zero_ext (ValueDomain.usize m) I32.mone
  rw [usize_complete_mask]

private def usize64 (m : Int64) : Nat :=
  if m.toNat = 0 then 0 else m.toNat.log2 + 1

private theorem usize64_le_wordsize (m : Int64) : usize64 m ≤ I64.wordsize := by
  change usize64 m ≤ 64
  unfold usize64
  split
  · simp
  · rename_i h
    have hlog : m.toNat.log2 < 64 := (Nat.log2_lt h).2 m.isLt
    omega

private theorem testbit_repr_int64 (x : Int) (i : Nat)
    (hi : i < I64.wordsize) :
    I64.testbit (I64.repr x) i = Zbits.Ztestbit x i := by
  have hi' : i < 64 := hi
  unfold I64.testbit I64.repr
  rw [BitVec.getLsbD_eq_getElem (h := hi'), BitVec.getElem_eq_testBit_toNat,
    BitVec.toNat_ofInt]
  have epow : ((((2 : Nat) ^ 64 : Nat) : Int)) = (2 : Int) ^ 64 := by decide
  rw [epow]
  have hnonneg : 0 ≤ x % ((2 : Int) ^ 64) :=
    Int.emod_nonneg _ (by decide)
  have hcast : ((((x % ((2 : Int) ^ 64)).toNat : Nat) : Int)) =
      x % ((2 : Int) ^ 64) := Int.toNat_of_nonneg hnonneg
  rw [← Zbits.Ztestbit_natCast, hcast]
  exact (Zbits.same_bits_eqmod 64 x (x % (2 : Int) ^ 64) i
    (Zbits.eqmod_mod _ _) hi').symm

private theorem ztestbit_unsigned64 (x : Int64) (i : Nat)
    (hi : i < I64.wordsize) :
    Zbits.Ztestbit (I64.unsigned x) i = I64.testbit x i := by
  rw [I64.unsigned, Zbits.Ztestbit_natCast]
  symm
  change x.getLsbD i = x.toNat.testBit i
  calc
    x.getLsbD i = x[i] := BitVec.getLsbD_eq_getElem hi
    _ = x.toNat.testBit i := BitVec.getElem_eq_testBit_toNat x i hi

/-- `NeedDomain.eqmod_lagree`. -/
theorem eqmod_lagree {m : Int64} {x y : Int}
    (h : Zbits.eqmod ((2 : Int) ^ usize64 m) x y) :
    lagree (I64.repr x) (I64.repr y) m := by
  intro i hi hm
  by_cases his : i < usize64 m
  · rw [testbit_repr_int64 _ _ hi, testbit_repr_int64 _ _ hi]
    exact Zbits.same_bits_eqmod _ _ _ _ h his
  · unfold usize64 at his
    by_cases hz : m.toNat = 0
    · have hget : I64.testbit m i = m.toNat.testBit i := by
        change m.getLsbD i = m.toNat.testBit i
        calc
          m.getLsbD i = m[i] := BitVec.getLsbD_eq_getElem hi
          _ = m.toNat.testBit i := BitVec.getElem_eq_testBit_toNat m i hi
      rw [hget, hz, Nat.zero_testBit] at hm
      contradiction
    · rw [if_neg hz] at his
      have hbound : m.toNat < 2 ^ i := by
        exact Nat.lt_of_lt_of_le Nat.lt_log2_self
          (Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt his))
      have hzbit : m.toNat.testBit i = false := Nat.testBit_lt_two_pow hbound
      change m.getLsbD i = true at hm
      have hget : m.getLsbD i = m.toNat.testBit i := by
        calc
          m.getLsbD i = m[i] := BitVec.getLsbD_eq_getElem hi
          _ = m.toNat.testBit i := BitVec.getElem_eq_testBit_toNat m i hi
      rw [hget, hzbit] at hm
      contradiction

/-- `NeedDomain.complete_mask64`. -/
def complete_mask64 (m : Int64) : Int64 := I64.zero_ext (usize64 m) I64.mone

/-- `NeedDomain.lagree_eqmod`. -/
theorem lagree_eqmod {x y m : Int64}
    (h : lagree x y (complete_mask64 m)) :
    Zbits.eqmod ((2 : Int) ^ usize64 m) (I64.unsigned x) (I64.unsigned y) := by
  apply Zbits.eqmod_same_bits
  intro i hi
  have hiw : i < I64.wordsize := Nat.lt_of_lt_of_le hi (usize64_le_wordsize m)
  have hi64 : i < 64 := hiw
  rw [ztestbit_unsigned64 _ _ hiw, ztestbit_unsigned64 _ _ hiw]
  apply h i hiw
  unfold complete_mask64 I64.zero_ext I64.testbit
  simp only [BitVec.getLsbD_setWidth]
  rw [show decide (i < usize64 m) = true from decide_eq_true hi,
    show decide (i < 64) = true from decide_eq_true hi64,
    I64.mone_allOnes, BitVec.getLsbD_allOnes]
  rw [show decide (i < 64) = true from decide_eq_true hi64]
  rfl

private theorem complete_mask64_toNat (m : Int64) :
    (complete_mask64 m).toNat = 2 ^ usize64 m - 1 := by
  unfold complete_mask64 I64.zero_ext
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, I64.mone_allOnes,
    BitVec.toNat_allOnes,
    pow_sub_one_mod_pow (usize64 m) 64 (usize64_le_wordsize m)]
  rw [Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
    (Nat.pow_le_pow_right (n := 2) (by decide) (usize64_le_wordsize m))

private theorem usize64_complete_mask (m : Int64) :
    usize64 (complete_mask64 m) = usize64 m := by
  unfold usize64
  rw [complete_mask64_toNat]
  exact usize_pow_sub_one _

/-- `NeedDomain.complete_mask64_idem`. -/
theorem complete_mask64_idem (m : Int64) :
    complete_mask64 (complete_mask64 m) = complete_mask64 m := by
  change I64.zero_ext (usize64 (complete_mask64 m)) I64.mone =
    I64.zero_ext (usize64 m) I64.mone
  rw [usize64_complete_mask]

/-! ## Abstract operations over value needs -/

/-- `NeedDomain.andimm`. -/
def andimm : nval → Int32 → nval
  | .Nothing, _ => .Nothing
  | .I m, n => .I (I32.and m n)
  | _, n => .I n

/-- `NeedDomain.andimm_sound`. -/
theorem andimm_sound {v w : Val} {x : nval} {n : Int32}
    (h : vagree v w (andimm x n)) :
    vagree (Val.and v (.Vint n)) (Val.and w (.Vint n)) x := by
  cases x with
  | Nothing => trivial
  | L _ =>
      cases v <;> cases w <;> simp [vagree, Val.and]
  | I m =>
      cases v with
      | Vint p =>
          cases w <;> simp only [andimm, vagree, Val.and] at h ⊢
          all_goals try contradiction
          exact iagree_and h
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [vagree, Val.and]
  | All =>
      cases v with
      | Vint p =>
          cases w <;> simp only [andimm, vagree, Val.and] at h ⊢
          all_goals try contradiction
          exact Val.lessdef_same _ _ (congrArg Val.Vint ((iagree_and_eq _ _ _).1 h))
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> exact .lessdef_undef _

/-- `NeedDomain.orimm`. -/
def orimm : nval → Int32 → nval
  | .Nothing, _ => .Nothing
  | .I m, n => .I (I32.and m (I32.not n))
  | _, n => .I (I32.not n)

/-- `NeedDomain.orimm_sound`. -/
theorem orimm_sound {v w : Val} {x : nval} {n : Int32}
    (h : vagree v w (orimm x n)) :
    vagree (Val.or v (.Vint n)) (Val.or w (.Vint n)) x := by
  cases x with
  | Nothing => trivial
  | L _ =>
      cases v <;> cases w <;> simp [vagree, Val.or]
  | I m =>
      cases v with
      | Vint p =>
          cases w <;> simp only [orimm, vagree, Val.or] at h ⊢
          all_goals try contradiction
          exact iagree_or h
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [vagree, Val.or]
  | All =>
      cases v with
      | Vint p =>
          cases w <;> simp only [orimm, vagree, Val.or] at h ⊢
          all_goals try contradiction
          apply Val.lessdef_same
          apply congrArg Val.Vint
          apply iagree_mone
          apply iagree_or
          have hc : I32.and I32.mone (I32.not n) = I32.not n := by
            rw [I32.and_commut, I32.and_mone]
          rw [hc]
          exact h
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> exact .lessdef_undef _

/-- `NeedDomain.andlimm`. -/
def andlimm : nval → Int64 → nval
  | .Nothing, _ => .Nothing
  | .L m, n => .L (I64.and m n)
  | _, n => .L n

/-- `NeedDomain.andlimm_sound`. -/
theorem andlimm_sound {v w : Val} {x : nval} {n : Int64}
    (h : vagree v w (andlimm x n)) :
    vagree (Val.andl v (.Vlong n)) (Val.andl w (.Vlong n)) x := by
  cases x with
  | Nothing => trivial
  | I _ =>
      cases v <;> cases w <;> simp [vagree, Val.andl]
  | L m =>
      cases v with
      | Vlong p =>
          cases w <;> simp only [andlimm, vagree, Val.andl] at h ⊢
          all_goals try contradiction
          exact lagree_and h
      | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [vagree, Val.andl]
  | All =>
      cases v with
      | Vlong p =>
          cases w <;> simp only [andlimm, vagree, Val.andl] at h ⊢
          all_goals try contradiction
          exact Val.lessdef_same _ _ (congrArg Val.Vlong (lagree_and_eq.mp h))
      | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> exact .lessdef_undef _

/-- `NeedDomain.orlimm`. -/
def orlimm : nval → Int64 → nval
  | .Nothing, _ => .Nothing
  | .L m, n => .L (I64.and m (I64.not n))
  | _, n => .L (I64.not n)

/-- `NeedDomain.orlimm_sound`. -/
theorem orlimm_sound {v w : Val} {x : nval} {n : Int64}
    (h : vagree v w (orlimm x n)) :
    vagree (Val.orl v (.Vlong n)) (Val.orl w (.Vlong n)) x := by
  cases x with
  | Nothing => trivial
  | I _ =>
      cases v <;> cases w <;> simp [vagree, Val.orl]
  | L m =>
      cases v with
      | Vlong p =>
          cases w <;> simp only [orlimm, vagree, Val.orl] at h ⊢
          all_goals try contradiction
          exact lagree_or h
      | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [vagree, Val.orl]
  | All =>
      cases v with
      | Vlong p =>
          cases w <;> simp only [orlimm, vagree, Val.orl] at h ⊢
          all_goals try contradiction
          apply Val.lessdef_same
          apply congrArg Val.Vlong
          apply lagree_mone
          apply lagree_or
          have hc : I64.and I64.mone (I64.not n) = I64.not n := by
            apply I64.same_bits_eq
            intro i hi
            rw [I64.bits_and, I64.bits_mone _ hi, Bool.true_and]
          rw [hc]
          exact h
      | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> exact .lessdef_undef _

/-- `NeedDomain.bitwise`. -/
def bitwise (x : nval) : nval := x

/-- `NeedDomain.bitwise_idem`. -/
theorem bitwise_idem (x : nval) : bitwise (bitwise x) = bitwise x := rfl

private def apply_int_binop (f : Int32 → Int32 → Int32) : Val → Val → Val
  | .Vint i₁, .Vint i₂ => .Vint (f i₁ i₂)
  | _, _ => .Vundef

/-- `NeedDomain.vagree_bitwise_binop`. -/
theorem vagree_bitwise_binop (f : Int32 → Int32 → Int32)
    (hf : ∀ {p₁ p₂ q₁ q₂ m}, iagree p₁ q₁ m → iagree p₂ q₂ m →
      iagree (f p₁ p₂) (f q₁ q₂) m)
    {v₁ w₁ v₂ w₂ : Val} {x : nval}
    (h₁ : vagree v₁ w₁ (bitwise x))
    (h₂ : vagree v₂ w₂ (bitwise x)) :
    vagree (apply_int_binop f v₁ v₂) (apply_int_binop f w₁ w₂) x := by
  unfold bitwise at h₁ h₂
  cases x with
  | Nothing => trivial
  | L _ =>
      cases v₁ <;> cases v₂ <;> simp [apply_int_binop, vagree]
  | I m =>
      cases v₁ with
      | Vint p₁ =>
          cases w₁ with
          | Vint q₁ =>
              cases v₂ with
              | Vint p₂ =>
                  cases w₂ <;> simp only [vagree, apply_int_binop] at h₁ h₂ ⊢
                  all_goals try contradiction
                  exact hf h₁ h₂
              | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
                  simp [apply_int_binop, vagree]
          | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [vagree] at h₁
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          simp [apply_int_binop, vagree]
  | All =>
      cases h₁ with
      | lessdef_undef =>
          change Val.lessdef .Vundef _
          exact .lessdef_undef _
      | lessdef_refl =>
          cases h₂ with
          | lessdef_undef =>
              rw [show apply_int_binop f v₁ .Vundef = .Vundef by
                cases v₁ <;> rfl]
              change Val.lessdef .Vundef _
              exact .lessdef_undef _
          | lessdef_refl =>
              change Val.lessdef _ _
              exact .lessdef_refl _

/-- `NeedDomain.and_sound`. -/
theorem and_sound {v₁ w₁ v₂ w₂ : Val} {x : nval}
    (h₁ : vagree v₁ w₁ (bitwise x)) (h₂ : vagree v₂ w₂ (bitwise x)) :
    vagree (Val.and v₁ v₂) (Val.and w₁ w₂) x := by
  change vagree (apply_int_binop I32.and v₁ v₂)
    (apply_int_binop I32.and w₁ w₂) x
  exact vagree_bitwise_binop I32.and
    (fun h₁ h₂ => iagree_bitwise_binop (· && ·) I32.and
      (fun _ _ _ _ => I32.bits_and _ _ _) h₁ h₂) h₁ h₂

/-- `NeedDomain.or_sound`. -/
theorem or_sound {v₁ w₁ v₂ w₂ : Val} {x : nval}
    (h₁ : vagree v₁ w₁ (bitwise x)) (h₂ : vagree v₂ w₂ (bitwise x)) :
    vagree (Val.or v₁ v₂) (Val.or w₁ w₂) x := by
  change vagree (apply_int_binop I32.or v₁ v₂)
    (apply_int_binop I32.or w₁ w₂) x
  exact vagree_bitwise_binop I32.or
    (fun h₁ h₂ => iagree_bitwise_binop (· || ·) I32.or
      (fun _ _ _ _ => I32.bits_or _ _ _) h₁ h₂) h₁ h₂

/-- `NeedDomain.xor_sound`. -/
theorem xor_sound {v₁ w₁ v₂ w₂ : Val} {x : nval}
    (h₁ : vagree v₁ w₁ (bitwise x)) (h₂ : vagree v₂ w₂ (bitwise x)) :
    vagree (Val.xor v₁ v₂) (Val.xor w₁ w₂) x := by
  change vagree (apply_int_binop I32.xor v₁ v₂)
    (apply_int_binop I32.xor w₁ w₂) x
  exact vagree_bitwise_binop I32.xor
    (fun h₁ h₂ => iagree_bitwise_binop xor I32.xor
      (fun _ _ _ _ => I32.bits_xor _ _ _) h₁ h₂) h₁ h₂

/-- `NeedDomain.notint_sound`. -/
theorem notint_sound {v w : Val} {x : nval}
    (h : vagree v w (bitwise x)) : vagree (Val.notint v) (Val.notint w) x := by
  unfold bitwise at h
  cases x with
  | Nothing => trivial
  | L _ => cases v <;> cases w <;> simp [vagree, Val.notint]
  | I m =>
      cases v <;> cases w <;> simp only [vagree, Val.notint] at h ⊢
      all_goals try trivial
      all_goals try contradiction
      exact iagree_not h
  | All =>
      cases h with
      | lessdef_refl => exact .lessdef_refl _
      | lessdef_undef => exact .lessdef_undef _

/-- `NeedDomain.vagree_bitwise64_binop`. -/
private def apply_long_binop (f : Int64 → Int64 → Int64) : Val → Val → Val
  | .Vlong i₁, .Vlong i₂ => .Vlong (f i₁ i₂)
  | _, _ => .Vundef

theorem vagree_bitwise64_binop (f : Int64 → Int64 → Int64)
    (hf : ∀ {p₁ p₂ q₁ q₂ m}, lagree p₁ q₁ m → lagree p₂ q₂ m →
      lagree (f p₁ p₂) (f q₁ q₂) m)
    {v₁ w₁ v₂ w₂ : Val} {x : nval}
    (h₁ : vagree v₁ w₁ (bitwise x))
    (h₂ : vagree v₂ w₂ (bitwise x)) :
    vagree (apply_long_binop f v₁ v₂) (apply_long_binop f w₁ w₂) x := by
  unfold bitwise at h₁ h₂
  cases x with
  | Nothing => trivial
  | I _ =>
      cases v₁ <;> cases v₂ <;> simp [apply_long_binop, vagree]
  | L m =>
      cases v₁ with
      | Vlong p₁ =>
          cases w₁ with
          | Vlong q₁ =>
              cases v₂ with
              | Vlong p₂ =>
                  cases w₂ <;> simp only [vagree, apply_long_binop] at h₁ h₂ ⊢
                  all_goals try contradiction
                  exact hf h₁ h₂
              | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
                  simp [apply_long_binop, vagree]
          | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [vagree] at h₁
      | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          simp [apply_long_binop, vagree]
  | All =>
      cases h₁ with
      | lessdef_undef =>
          change Val.lessdef .Vundef _
          exact .lessdef_undef _
      | lessdef_refl =>
          cases h₂ with
          | lessdef_undef =>
              rw [show apply_long_binop f v₁ .Vundef = .Vundef by
                cases v₁ <;> rfl]
              change Val.lessdef .Vundef _
              exact .lessdef_undef _
          | lessdef_refl =>
              change Val.lessdef _ _
              exact .lessdef_refl _

/-- `NeedDomain.andl_sound`. -/
theorem andl_sound {v₁ w₁ v₂ w₂ : Val} {x : nval}
    (h₁ : vagree v₁ w₁ (bitwise x)) (h₂ : vagree v₂ w₂ (bitwise x)) :
    vagree (Val.andl v₁ v₂) (Val.andl w₁ w₂) x := by
  change vagree (apply_long_binop I64.and v₁ v₂)
    (apply_long_binop I64.and w₁ w₂) x
  exact vagree_bitwise64_binop I64.and
    (fun h₁ h₂ => lagree_bitwise_binop (· && ·) I64.and
      (fun _ _ _ _ => I64.bits_and _ _ _) h₁ h₂) h₁ h₂

/-- `NeedDomain.orl_sound`. -/
theorem orl_sound {v₁ w₁ v₂ w₂ : Val} {x : nval}
    (h₁ : vagree v₁ w₁ (bitwise x)) (h₂ : vagree v₂ w₂ (bitwise x)) :
    vagree (Val.orl v₁ v₂) (Val.orl w₁ w₂) x := by
  change vagree (apply_long_binop I64.or v₁ v₂)
    (apply_long_binop I64.or w₁ w₂) x
  exact vagree_bitwise64_binop I64.or
    (fun h₁ h₂ => lagree_bitwise_binop (· || ·) I64.or
      (fun _ _ _ _ => bits_or64 _ _ _) h₁ h₂) h₁ h₂

/-- `NeedDomain.xorl_sound`. -/
theorem xorl_sound {v₁ w₁ v₂ w₂ : Val} {x : nval}
    (h₁ : vagree v₁ w₁ (bitwise x)) (h₂ : vagree v₂ w₂ (bitwise x)) :
    vagree (Val.xorl v₁ v₂) (Val.xorl w₁ w₂) x := by
  change vagree (apply_long_binop I64.xor v₁ v₂)
    (apply_long_binop I64.xor w₁ w₂) x
  exact vagree_bitwise64_binop I64.xor
    (fun h₁ h₂ => lagree_bitwise_binop xor I64.xor
      (fun _ _ _ _ => bits_xor64 _ _ _) h₁ h₂) h₁ h₂

/-- `NeedDomain.notl_sound`. -/
theorem notl_sound {v w : Val} {x : nval}
    (h : vagree v w (bitwise x)) : vagree (Val.notl v) (Val.notl w) x := by
  unfold bitwise at h
  cases x with
  | Nothing => trivial
  | I _ => cases v <;> cases w <;> simp [vagree, Val.notl]
  | L m =>
      cases v <;> cases w <;> simp only [vagree, Val.notl] at h ⊢
      all_goals try trivial
      all_goals try contradiction
      exact lagree_not h
  | All =>
      cases h with
      | lessdef_refl => exact .lessdef_refl _
      | lessdef_undef => exact .lessdef_undef _

/-! ### Shifts and rotations -/

/-- `NeedDomain.shlimm`. -/
def shlimm : nval → Int32 → nval
  | .Nothing, _ => .Nothing
  | .I m, n => .I (I32.shru m n)
  | _, n => .I (I32.shru I32.mone n)

/-- `NeedDomain.shlimm_sound`. -/
theorem shlimm_sound {v w : Val} {x : nval} {n : Int32}
    (h : vagree v w (shlimm x n)) :
    vagree (Val.shl v (.Vint n)) (Val.shl w (.Vint n)) x := by
  cases hn : I32.ltu n I32.iwordsize with
  | false =>
      cases x <;> cases v <;> cases w <;> simp [Val.shl, hn, vagree]
      all_goals exact .lessdef_refl _
  | true =>
      cases x with
      | Nothing => trivial
      | L _ => cases v <;> cases w <;> simp [Val.shl, hn, vagree]
      | I m =>
          cases v with
          | Vint p =>
              cases w <;> simp only [shlimm, vagree, Val.shl, hn, if_true] at h ⊢
              all_goals try contradiction
              exact iagree_shl h
          | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              cases w <;> simp [Val.shl, hn, vagree]
      | All =>
          cases v with
          | Vint p =>
              cases w <;> simp only [shlimm, vagree, Val.shl, hn, if_true] at h ⊢
              all_goals try contradiction
              exact Val.lessdef_same _ _
                (congrArg Val.Vint (iagree_mone (iagree_shl h)))
          | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              cases w <;> exact .lessdef_undef _

/-- `NeedDomain.shruimm`. -/
def shruimm : nval → Int32 → nval
  | .Nothing, _ => .Nothing
  | .I m, n => .I (I32.shl m n)
  | _, n => .I (I32.shl I32.mone n)

/-- `NeedDomain.shruimm_sound`. -/
theorem shruimm_sound {v w : Val} {x : nval} {n : Int32}
    (h : vagree v w (shruimm x n)) :
    vagree (Val.shru v (.Vint n)) (Val.shru w (.Vint n)) x := by
  cases hn : I32.ltu n I32.iwordsize with
  | false =>
      cases x <;> cases v <;> cases w <;> simp [Val.shru, hn, vagree]
      all_goals exact .lessdef_refl _
  | true =>
      cases x with
      | Nothing => trivial
      | L _ => cases v <;> cases w <;> simp [Val.shru, hn, vagree]
      | I m =>
          cases v with
          | Vint p =>
              cases w <;> simp only [shruimm, vagree, Val.shru, hn, if_true] at h ⊢
              all_goals try contradiction
              exact iagree_shru h
          | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              cases w <;> simp [Val.shru, hn, vagree]
      | All =>
          cases v with
          | Vint p =>
              cases w <;> simp only [shruimm, vagree, Val.shru, hn, if_true] at h ⊢
              all_goals try contradiction
              exact Val.lessdef_same _ _
                (congrArg Val.Vint (iagree_mone (iagree_shru h)))
          | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              cases w <;> exact .lessdef_undef _

/-- `NeedDomain.shrimm`. -/
def shrimm : nval → Int32 → nval
  | .Nothing, _ => .Nothing
  | .I m, n =>
      let m' := I32.shl m n
      if I32.shru m' n = m then .I m'
      else .I (I32.or m' (I32.repr I32.min_signed))
  | _, n => .I (I32.or (I32.shl I32.mone n) (I32.repr I32.min_signed))

/-- `NeedDomain.shrimm_sound`. -/
theorem shrimm_sound {v w : Val} {x : nval} {n : Int32}
    (h : vagree v w (shrimm x n)) :
    vagree (Val.shr v (.Vint n)) (Val.shr w (.Vint n)) x := by
  cases hn : I32.ltu n I32.iwordsize with
  | false =>
      cases x <;> cases v <;> cases w <;> simp [Val.shr, hn, vagree]
      all_goals exact .lessdef_refl _
  | true =>
      cases x with
      | Nothing => trivial
      | L _ => cases v <;> cases w <;> simp [Val.shr, hn, vagree]
      | I m =>
          by_cases heq : I32.shru (I32.shl m n) n = m
          ·
              cases v with
              | Vint p =>
                  cases w <;> simp only [shrimm, if_pos heq, vagree,
                    Val.shr, hn, if_true] at h ⊢
                  all_goals try contradiction
                  exact iagree_shr_1 heq h
              | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
                  cases w <;> simp [Val.shr, hn, vagree]
          ·
              cases v with
              | Vint p =>
                  cases w <;> simp only [shrimm, if_neg heq, vagree,
                    Val.shr, hn, if_true] at h ⊢
                  all_goals try contradiction
                  exact iagree_shr h
              | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
                  cases w <;> simp [Val.shr, hn, vagree]
      | All =>
          cases v with
          | Vint p =>
              cases w <;> simp only [shrimm, vagree, Val.shr, hn, if_true] at h ⊢
              all_goals try contradiction
              exact Val.lessdef_same _ _
                (congrArg Val.Vint (iagree_mone (iagree_shr h)))
          | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              cases w <;> exact .lessdef_undef _

/-- `NeedDomain.rol`. -/
def rol : nval → Int32 → nval
  | .Nothing, _ => .Nothing
  | .I m, amount => .I (I32.ror m amount)
  | _, _ => .All

/-- `NeedDomain.rol_sound`. -/
theorem rol_sound {v w : Val} {x : nval} {amount : Int32}
    (h : vagree v w (rol x amount)) :
    vagree (Val.rol v (.Vint amount)) (Val.rol w (.Vint amount)) x := by
  cases x with
  | Nothing => trivial
  | L _ =>
      cases v <;> cases w <;> simp [Val.rol, vagree]
  | I m =>
      cases v with
      | Vint p =>
          cases w <;> simp only [rol, vagree, Val.rol] at h ⊢
          all_goals try contradiction
          exact iagree_rol h
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [Val.rol, vagree]
  | All =>
      cases h with
      | lessdef_refl => exact .lessdef_refl _
      | lessdef_undef => exact .lessdef_undef _

/-- `NeedDomain.ror`. -/
def ror : nval → Int32 → nval
  | .Nothing, _ => .Nothing
  | .I m, amount => .I (I32.rol m amount)
  | _, _ => .All

/-- `NeedDomain.ror_sound`. -/
theorem ror_sound {v w : Val} {x : nval} {amount : Int32}
    (h : vagree v w (ror x amount)) :
    vagree (Val.ror v (.Vint amount)) (Val.ror w (.Vint amount)) x := by
  cases x with
  | Nothing => trivial
  | L _ =>
      cases v <;> cases w <;> simp [Val.ror, vagree]
  | I m =>
      cases v with
      | Vint p =>
          cases w <;> simp only [ror, vagree, Val.ror] at h ⊢
          all_goals try contradiction
          exact iagree_ror h
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [Val.ror, vagree]
  | All =>
      cases h with
      | lessdef_refl => exact .lessdef_refl _
      | lessdef_undef => exact .lessdef_undef _

/-- `NeedDomain.rolm`. -/
def rolm (x : nval) (amount mask : Int32) : nval :=
  rol (andimm x mask) amount

/-- `NeedDomain.rolm_sound`. -/
theorem rolm_sound {v w : Val} {x : nval} {amount mask : Int32}
    (h : vagree v w (rolm x amount mask)) :
    vagree (Val.rolm v amount mask) (Val.rolm w amount mask) x := by
  have hr := rol_sound h
  have ha := andimm_sound (x := x) (n := mask) hr
  have hv : Val.rolm v amount mask =
      Val.and (Val.rol v (.Vint amount)) (.Vint mask) := by
    cases v <;> rfl
  have hw : Val.rolm w amount mask =
      Val.and (Val.rol w (.Vint amount)) (.Vint mask) := by
    cases w <;> rfl
  rw [hv, hw]
  exact ha

/-- `NeedDomain.shllimm`. -/
def shllimm : nval → Int32 → nval
  | .Nothing, _ => .Nothing
  | .L m, n => .L (I64.shru' m n)
  | _, n => .L (I64.shru' I64.mone n)

/-- `NeedDomain.shllimm_sound`. -/
theorem shllimm_sound {v w : Val} {x : nval} {n : Int32}
    (h : vagree v w (shllimm x n)) :
    vagree (Val.shll v (.Vint n)) (Val.shll w (.Vint n)) x := by
  cases hn : I32.ltu n I64.iwordsize' with
  | false =>
      cases x <;> cases v <;> cases w <;> simp [Val.shll, hn, vagree]
      all_goals exact .lessdef_refl _
  | true =>
      cases x with
      | Nothing => trivial
      | I _ => cases v <;> cases w <;> simp [Val.shll, hn, vagree]
      | L m =>
          cases v with
          | Vlong p =>
              cases w <;> simp only [shllimm, vagree, Val.shll, hn, if_true] at h ⊢
              all_goals try contradiction
              exact lagree_shl h
          | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              cases w <;> simp [Val.shll, hn, vagree]
      | All =>
          cases v with
          | Vlong p =>
              cases w <;> simp only [shllimm, vagree, Val.shll, hn, if_true] at h ⊢
              all_goals try contradiction
              exact Val.lessdef_same _ _
                (congrArg Val.Vlong (lagree_mone (lagree_shl h)))
          | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              cases w <;> exact .lessdef_undef _

/-- `NeedDomain.shrluimm`. -/
def shrluimm : nval → Int32 → nval
  | .Nothing, _ => .Nothing
  | .L m, n => .L (I64.shl' m n)
  | _, n => .L (I64.shl' I64.mone n)

/-- `NeedDomain.shrluimm_sound`. -/
theorem shrluimm_sound {v w : Val} {x : nval} {n : Int32}
    (h : vagree v w (shrluimm x n)) :
    vagree (Val.shrlu v (.Vint n)) (Val.shrlu w (.Vint n)) x := by
  cases hn : I32.ltu n I64.iwordsize' with
  | false =>
      cases x <;> cases v <;> cases w <;> simp [Val.shrlu, hn, vagree]
      all_goals exact .lessdef_refl _
  | true =>
      cases x with
      | Nothing => trivial
      | I _ => cases v <;> cases w <;> simp [Val.shrlu, hn, vagree]
      | L m =>
          cases v with
          | Vlong p =>
              cases w <;> simp only [shrluimm, vagree, Val.shrlu, hn, if_true] at h ⊢
              all_goals try contradiction
              exact lagree_shru h
          | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              cases w <;> simp [Val.shrlu, hn, vagree]
      | All =>
          cases v with
          | Vlong p =>
              cases w <;> simp only [shrluimm, vagree, Val.shrlu, hn, if_true] at h ⊢
              all_goals try contradiction
              exact Val.lessdef_same _ _
                (congrArg Val.Vlong (lagree_mone (lagree_shru h)))
          | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              cases w <;> exact .lessdef_undef _

/-- `NeedDomain.shrlimm`. -/
def shrlimm : nval → Int32 → nval
  | .Nothing, _ => .Nothing
  | .L m, n =>
      let m' := I64.shl' m n
      if I64.shru' m' n = m then .L m'
      else .L (I64.or m' (I64.repr I64.min_signed))
  | _, n => .L (I64.or (I64.shl' I64.mone n) (I64.repr I64.min_signed))

/-- `NeedDomain.shrlimm_sound`. -/
theorem shrlimm_sound {v w : Val} {x : nval} {n : Int32}
    (h : vagree v w (shrlimm x n)) :
    vagree (Val.shrl v (.Vint n)) (Val.shrl w (.Vint n)) x := by
  cases hn : I32.ltu n I64.iwordsize' with
  | false =>
      cases x <;> cases v <;> cases w <;> simp [Val.shrl, hn, vagree]
      all_goals exact .lessdef_refl _
  | true =>
      cases x with
      | Nothing => trivial
      | I _ => cases v <;> cases w <;> simp [Val.shrl, hn, vagree]
      | L m =>
          by_cases heq : I64.shru' (I64.shl' m n) n = m
          · cases v with
            | Vlong p =>
                cases w <;> simp only [shrlimm, if_pos heq, vagree,
                  Val.shrl, hn, if_true] at h ⊢
                all_goals try contradiction
                exact lagree_shr_1 heq h
            | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
                cases w <;> simp [Val.shrl, hn, vagree]
          · cases v with
            | Vlong p =>
                cases w <;> simp only [shrlimm, if_neg heq, vagree,
                  Val.shrl, hn, if_true] at h ⊢
                all_goals try contradiction
                exact lagree_shr h
            | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
                cases w <;> simp [Val.shrl, hn, vagree]
      | All =>
          cases v with
          | Vlong p =>
              cases w <;> simp only [shrlimm, vagree, Val.shrl, hn, if_true] at h ⊢
              all_goals try contradiction
              exact Val.lessdef_same _ _
                (congrArg Val.Vlong (lagree_mone (lagree_shr h)))
          | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              cases w <;> exact .lessdef_undef _

/-- `NeedDomain.roll`. -/
def roll : nval → Int32 → nval
  | .Nothing, _ => .Nothing
  | .L m, amount => .L (I64.ror m (I64.repr (I32.unsigned amount)))
  | _, _ => .All

/-- `NeedDomain.roll_sound`. -/
theorem roll_sound {v w : Val} {x : nval} {amount : Int32}
    (h : vagree v w (roll x amount)) :
    vagree (Val.roll v (.Vint amount)) (Val.roll w (.Vint amount)) x := by
  cases x with
  | Nothing => trivial
  | I _ => cases v <;> cases w <;> simp [Val.roll, vagree]
  | L m =>
      cases v with
      | Vlong p =>
          cases w <;> simp only [roll, vagree, Val.roll] at h ⊢
          all_goals try contradiction
          exact lagree_rol' h
      | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [Val.roll, vagree]
  | All =>
      cases h with
      | lessdef_refl => exact .lessdef_refl _
      | lessdef_undef => exact .lessdef_undef _

/-- `NeedDomain.rorl`. -/
def rorl : nval → Int32 → nval
  | .Nothing, _ => .Nothing
  | .L m, amount => .L (I64.rol' m amount)
  | _, _ => .All

/-- `NeedDomain.rorl_sound`. -/
theorem rorl_sound {v w : Val} {x : nval} {amount : Int32}
    (h : vagree v w (rorl x amount)) :
    vagree (Val.rorl v (.Vint amount)) (Val.rorl w (.Vint amount)) x := by
  cases x with
  | Nothing => trivial
  | I _ => cases v <;> cases w <;> simp [Val.rorl, vagree]
  | L m =>
      cases v with
      | Vlong p =>
          cases w <;> simp only [rorl, vagree, Val.rorl] at h ⊢
          all_goals try contradiction
          exact lagree_ror h
      | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [Val.rorl, vagree]
  | All =>
      cases h with
      | lessdef_refl => exact .lessdef_refl _
      | lessdef_undef => exact .lessdef_undef _

/-- `NeedDomain.rolml`. -/
def rolml (x : nval) (amount : Int32) (mask : Int64) : nval :=
  roll (andlimm x mask) amount

/-- `NeedDomain.rolml_sound`. -/
theorem rolml_sound {v w : Val} {x : nval} {amount : Int32} {mask : Int64}
    (h : vagree v w (rolml x amount mask)) :
    vagree (Val.rolml v amount mask) (Val.rolml w amount mask) x := by
  have hr := roll_sound h
  have ha := andlimm_sound (x := x) (n := mask) hr
  have hv : Val.rolml v amount mask =
      Val.andl (Val.roll v (.Vint amount)) (.Vlong mask) := by
    cases v <;> rfl
  have hw : Val.rolml w amount mask =
      Val.andl (Val.roll w (.Vint amount)) (.Vlong mask) := by
    cases w <;> rfl
  rw [hv, hw]
  exact ha

/-! ### Modular arithmetic -/

/-- `NeedDomain.modarith`. -/
def modarith : nval → nval
  | .Nothing => .Nothing
  | .I m => .I (complete_mask m)
  | .L m => .L (complete_mask64 m)
  | .All => .All

private theorem binary_lessdef {f : Val → Val → Val}
    (hl : ∀ v, f .Vundef v = .Vundef)
    (hr : ∀ v, f v .Vundef = .Vundef)
    {v₁ w₁ v₂ w₂ : Val} (h₁ : Val.lessdef v₁ w₁)
    (h₂ : Val.lessdef v₂ w₂) : Val.lessdef (f v₁ v₂) (f w₁ w₂) := by
  cases h₁ with
  | lessdef_undef =>
      rw [hl]
      exact .lessdef_undef _
  | lessdef_refl =>
      cases h₂ with
      | lessdef_undef =>
          rw [hr]
          exact .lessdef_undef _
      | lessdef_refl => exact .lessdef_refl _

private theorem unary_lessdef {f : Val → Val} (hu : f .Vundef = .Vundef)
    {v w : Val} (h : Val.lessdef v w) : Val.lessdef (f v) (f w) := by
  cases h with
  | lessdef_undef => rw [hu]; exact .lessdef_undef _
  | lessdef_refl => exact .lessdef_refl _

private theorem sub_repr32 (x y : Int32) :
    I32.sub x y = I32.repr (I32.unsigned x - I32.unsigned y) := by
  unfold I32.sub
  rw [BitVec.sub_eq_add_neg]
  simp [I32.repr, I32.unsigned, Int.sub_eq_add_neg,
    BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofNat_toNat]

private theorem mul_repr32 (x y : Int32) :
    I32.mul x y = I32.repr (I32.unsigned x * I32.unsigned y) := by
  simp [I32.mul, I32.repr, I32.unsigned, BitVec.ofInt_mul, BitVec.ofNat_toNat]

private theorem neg_repr32 (x : Int32) :
    I32.neg x = I32.repr (-I32.unsigned x) := by
  simp [I32.neg, I32.repr, I32.unsigned, BitVec.ofInt_neg, BitVec.ofNat_toNat]

private theorem add_repr64 (x y : Int64) :
    I64.add x y = I64.repr (I64.unsigned x + I64.unsigned y) := by
  simp [I64.add, I64.repr, I64.unsigned, BitVec.ofInt_add, BitVec.ofNat_toNat]

private theorem sub_repr64 (x y : Int64) :
    I64.sub x y = I64.repr (I64.unsigned x - I64.unsigned y) := by
  unfold I64.sub
  rw [BitVec.sub_eq_add_neg]
  simp [I64.repr, I64.unsigned, Int.sub_eq_add_neg,
    BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofNat_toNat]

private theorem mul_repr64 (x y : Int64) :
    I64.mul x y = I64.repr (I64.unsigned x * I64.unsigned y) := by
  simp [I64.mul, I64.repr, I64.unsigned, BitVec.ofInt_mul, BitVec.ofNat_toNat]

private theorem neg_repr64 (x : Int64) :
    I64.neg x = I64.repr (-I64.unsigned x) := by
  simp [I64.neg, I64.repr, I64.unsigned, BitVec.ofInt_neg, BitVec.ofNat_toNat]

/-- `NeedDomain.add_sound`. -/
theorem add_sound {v₁ w₁ v₂ w₂ : Val} {x : nval}
    (h₁ : vagree v₁ w₁ (modarith x))
    (h₂ : vagree v₂ w₂ (modarith x)) :
    vagree (Val.add v₁ v₂) (Val.add w₁ w₂) x := by
  cases x with
  | Nothing => trivial
  | L _ =>
      cases hp : Archi.ptr64 <;> cases v₁ <;> cases v₂ <;>
        simp [Val.add, hp, vagree]
  | I m =>
      cases v₁ with
      | Vint p₁ =>
          cases w₁ with
          | Vint q₁ =>
              cases v₂ with
              | Vint p₂ =>
                  cases w₂ <;> simp only [modarith, vagree, Val.add] at h₁ h₂ ⊢
                  all_goals try contradiction
                  rw [I32.add_unsigned, I32.add_unsigned]
                  exact eqmod_iagree (Zbits.eqmod_add (iagree_eqmod h₁) (iagree_eqmod h₂))
              | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
                  cases w₂ <;> simp [modarith, Val.add, vagree] at h₂ ⊢ <;>
                    cases Archi.ptr64 <;> simp
          | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [modarith, vagree] at h₁
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases v₂ <;> simp [modarith, Val.add, vagree] at h₁ ⊢ <;>
            cases Archi.ptr64 <;> simp
  | All =>
      exact binary_lessdef (f := Val.add) (by intro v; cases v <;> rfl)
        (by intro v; cases v <;> rfl) h₁ h₂

/-- `NeedDomain.sub_sound`. -/
theorem sub_sound {v₁ w₁ v₂ w₂ : Val} {x : nval}
    (h₁ : vagree v₁ w₁ (modarith x))
    (h₂ : vagree v₂ w₂ (modarith x)) (hptr : Archi.ptr64 = true) :
    vagree (Val.sub v₁ v₂) (Val.sub w₁ w₂) x := by
  cases x with
  | Nothing => trivial
  | L _ => cases v₁ <;> cases v₂ <;> simp [Val.sub, hptr, vagree]
  | I m =>
      cases v₁ with
      | Vint p₁ =>
          cases w₁ with
          | Vint q₁ =>
              cases v₂ with
              | Vint p₂ =>
                  cases w₂ <;> simp only [modarith, vagree, Val.sub] at h₁ h₂ ⊢
                  all_goals try contradiction
                  rw [sub_repr32, sub_repr32]
                  exact eqmod_iagree (Zbits.eqmod_sub (iagree_eqmod h₁) (iagree_eqmod h₂))
              | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
                  cases w₂ <;> simp [modarith, Val.sub, vagree] at h₂ ⊢
          | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [modarith, vagree] at h₁
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases v₂ <;> simp [modarith, Val.sub, hptr, vagree] at h₁ ⊢
  | All =>
      exact binary_lessdef (f := Val.sub) (by intro v; cases v <;> rfl)
        (by intro v; cases v <;> simp [Val.sub]) h₁ h₂

/-- `NeedDomain.modarith_idem`. -/
theorem modarith_idem (x : nval) : modarith (modarith x) = modarith x := by
  cases x <;> simp [modarith, complete_mask_idem, complete_mask64_idem]

/-- `NeedDomain.mul_sound`. -/
theorem mul_sound {v₁ w₁ v₂ w₂ : Val} {x : nval}
    (h₁ : vagree v₁ w₁ (modarith x))
    (h₂ : vagree v₂ w₂ (modarith x)) :
    vagree (Val.mul v₁ v₂) (Val.mul w₁ w₂) x := by
  cases x with
  | Nothing => trivial
  | L _ => cases v₁ <;> cases v₂ <;> simp [Val.mul, vagree]
  | I m =>
      cases v₁ with
      | Vint p₁ =>
          cases w₁ with
          | Vint q₁ =>
              cases v₂ with
              | Vint p₂ =>
                  cases w₂ <;> simp only [modarith, vagree, Val.mul] at h₁ h₂ ⊢
                  all_goals try contradiction
                  rw [mul_repr32, mul_repr32]
                  exact eqmod_iagree (Zbits.eqmod_mult (iagree_eqmod h₁) (iagree_eqmod h₂))
              | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
                  cases w₂ <;> simp [modarith, Val.mul, vagree] at h₂ ⊢
          | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [modarith, vagree] at h₁
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases v₂ <;> simp [modarith, Val.mul, vagree] at h₁ ⊢
  | All =>
      exact binary_lessdef (f := Val.mul) (by intro v; cases v <;> rfl)
        (by intro v; cases v <;> rfl) h₁ h₂

/-- `NeedDomain.neg_sound`. -/
theorem neg_sound {v w : Val} {x : nval} (h : vagree v w (modarith x)) :
    vagree (Val.negint v) (Val.negint w) x := by
  cases x with
  | Nothing => trivial
  | L _ => cases v <;> cases w <;> simp [Val.negint, vagree]
  | I m =>
      cases v with
      | Vint p =>
          cases w <;> simp only [modarith, vagree, Val.negint] at h ⊢
          all_goals try contradiction
          rw [neg_repr32, neg_repr32]
          exact eqmod_iagree (Zbits.eqmod_neg (iagree_eqmod h))
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [Val.negint, vagree]
  | All => exact unary_lessdef (f := Val.negint) rfl h

/-- `NeedDomain.addl_sound`. -/
theorem addl_sound {v₁ w₁ v₂ w₂ : Val} {x : nval}
    (h₁ : vagree v₁ w₁ (modarith x))
    (h₂ : vagree v₂ w₂ (modarith x)) :
    vagree (Val.addl v₁ v₂) (Val.addl w₁ w₂) x := by
  cases x with
  | Nothing => trivial
  | I _ =>
      cases hp : Archi.ptr64 <;> cases v₁ <;> cases v₂ <;>
        simp [Val.addl, hp, vagree]
  | L m =>
      cases v₁ with
      | Vlong p₁ =>
          cases w₁ with
          | Vlong q₁ =>
              cases v₂ with
              | Vlong p₂ =>
                  cases w₂ <;> simp only [modarith, vagree, Val.addl] at h₁ h₂ ⊢
                  all_goals try contradiction
                  rw [add_repr64, add_repr64]
                  exact eqmod_lagree (Zbits.eqmod_add (lagree_eqmod h₁) (lagree_eqmod h₂))
              | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
                  cases w₂ <;> simp [modarith, Val.addl, vagree] at h₂ ⊢ <;>
                    cases Archi.ptr64 <;> simp
          | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [modarith, vagree] at h₁
      | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases v₂ <;> simp [modarith, Val.addl, vagree] at h₁ ⊢ <;>
            cases Archi.ptr64 <;> simp
  | All =>
      exact binary_lessdef (f := Val.addl) (by intro v; cases v <;> rfl)
        (by intro v; cases v <;> rfl) h₁ h₂

/-- `NeedDomain.subl_sound`. -/
theorem subl_sound {v₁ w₁ v₂ w₂ : Val} {x : nval}
    (_h₁ : vagree v₁ w₁ (modarith x))
    (_h₂ : vagree v₂ w₂ (modarith x)) (hptr : Archi.ptr64 = false) :
    vagree (Val.subl v₁ v₂) (Val.subl w₁ w₂) x := by
  simp [Archi.ptr64] at hptr

/-- `NeedDomain.mull_sound`. -/
theorem mull_sound {v₁ w₁ v₂ w₂ : Val} {x : nval}
    (h₁ : vagree v₁ w₁ (modarith x))
    (h₂ : vagree v₂ w₂ (modarith x)) :
    vagree (Val.mull v₁ v₂) (Val.mull w₁ w₂) x := by
  cases x with
  | Nothing => trivial
  | I _ => cases v₁ <;> cases v₂ <;> simp [Val.mull, vagree]
  | L m =>
      cases v₁ with
      | Vlong p₁ =>
          cases w₁ with
          | Vlong q₁ =>
              cases v₂ with
              | Vlong p₂ =>
                  cases w₂ <;> simp only [modarith, vagree, Val.mull] at h₁ h₂ ⊢
                  all_goals try contradiction
                  rw [mul_repr64, mul_repr64]
                  exact eqmod_lagree (Zbits.eqmod_mult (lagree_eqmod h₁) (lagree_eqmod h₂))
              | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
                  cases w₂ <;> simp [modarith, Val.mull, vagree] at h₂ ⊢
          | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [modarith, vagree] at h₁
      | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases v₂ <;> simp [modarith, Val.mull, vagree] at h₁ ⊢
  | All =>
      exact binary_lessdef (f := Val.mull) (by intro v; cases v <;> rfl)
        (by intro v; cases v <;> rfl) h₁ h₂

/-- `NeedDomain.negl_sound`. -/
theorem negl_sound {v w : Val} {x : nval} (h : vagree v w (modarith x)) :
    vagree (Val.negl v) (Val.negl w) x := by
  cases x with
  | Nothing => trivial
  | I _ => cases v <;> cases w <;> simp [Val.negl, vagree]
  | L m =>
      cases v with
      | Vlong p =>
          cases w <;> simp only [modarith, vagree, Val.negl] at h ⊢
          all_goals try contradiction
          rw [neg_repr64, neg_repr64]
          exact eqmod_lagree (Zbits.eqmod_neg (lagree_eqmod h))
      | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [Val.negl, vagree]
  | All => exact unary_lessdef (f := Val.negl) rfl h

/-! ### Conversions -/

/-- `NeedDomain.zero_ext`. -/
def zero_ext (n : Nat) : nval → nval
  | .Nothing => .Nothing
  | .I m => .I (I32.zero_ext n m)
  | _ => .I (I32.zero_ext n I32.mone)

private theorem iagree_zero_ext {p q m : Int32} {n : Nat}
    (h : iagree p q (I32.zero_ext n m)) :
    iagree (I32.zero_ext n p) (I32.zero_ext n q) m := by
  intro i hi hm
  rw [I32.bits_zero_ext, I32.bits_zero_ext]
  by_cases hin : i < n
  · rw [if_pos hin, if_pos hin]
    apply h i hi
    rw [I32.bits_zero_ext, if_pos hin]
    exact hm
  · rw [if_neg hin, if_neg hin]

/-- `NeedDomain.zero_ext_sound`. -/
theorem zero_ext_sound {v w : Val} {x : nval} (n : Nat)
    (h : vagree v w (zero_ext n x)) :
    vagree (Val.zero_ext n v) (Val.zero_ext n w) x := by
  cases x with
  | Nothing => trivial
  | I m =>
      cases v with
      | Vint p =>
          cases w <;> simp only [zero_ext, vagree, Val.zero_ext] at h ⊢
          exact iagree_zero_ext h
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [Val.zero_ext, vagree]
  | L _ => cases v <;> cases w <;> simp [Val.zero_ext, vagree]
  | All =>
      cases v with
      | Vint p =>
          cases w with
          | Vint q =>
              simp only [zero_ext, vagree, Val.zero_ext] at h ⊢
              apply Val.lessdef_same
              congr 1
              apply I32.same_bits_eq
              intro i hi
              exact iagree_zero_ext (m := I32.mone) h i hi (I32.bits_mone i hi)
          | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [zero_ext, vagree] at h
      | Vundef =>
          cases w <;> exact .lessdef_undef _
      | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> exact .lessdef_undef _

/-- `NeedDomain.sign_ext`. -/
def sign_ext (n : Nat) : nval → nval
  | .Nothing => .Nothing
  | .I m =>
      .I (I32.or (I32.zero_ext n m) (I32.shl I32.one (I32.repr (n - 1))))
  | _ => .I (I32.zero_ext n I32.mone)

private theorem sign_mask_bit {m : Int32} {n i : Nat} (hn : 0 < n)
    (hi : i < I32.wordsize) (hm : I32.testbit m i = true) :
    I32.testbit
      (I32.or (I32.zero_ext n m) (I32.shl I32.one (I32.repr (n - 1))))
      (if i < n then i else n - 1) = true := by
  by_cases hin : i < n
  · rw [if_pos hin, I32.bits_or, I32.bits_zero_ext, if_pos hin]
    simp [hm]
  · have hj : n - 1 < I32.wordsize := by omega
    have hn32 : n ≤ 32 := by
      change i < 32 at hi
      omega
    rw [if_neg hin, I32.bits_or]
    simp only [Bool.or_eq_true]
    right
    rw [I32.bits_shl _ _ _ hj]
    have hu : (I32.repr ((n : Int) - 1)).toNat = n - 1 := by
      have hu' := I32.unsigned_repr ((n : Int) - 1) (by omega)
        (by change (n : Int) - 1 ≤ 4294967295; omega)
      simpa [I32.unsigned] using congrArg Int.toNat hu'
    rw [hu, if_neg (by omega : ¬n - 1 < n - 1)]
    rw [Nat.sub_self]
    decide

private theorem iagree_sign_ext {p q m : Int32} {n : Nat} (hn : 0 < n)
    (h : iagree p q
      (I32.or (I32.zero_ext n m) (I32.shl I32.one (I32.repr (n - 1))))) :
    iagree (I32.sign_ext n p) (I32.sign_ext n q) m := by
  intro i hi hm
  rw [I32.bits_sign_ext n p i hi hn, I32.bits_sign_ext n q i hi hn]
  apply h
  · split <;> omega
  · exact sign_mask_bit hn hi hm

private theorem sign_ext_eq_of_agree {p q : Int32} {n : Nat} (hn : 0 < n)
    (h : iagree p q (I32.zero_ext n I32.mone)) :
    I32.sign_ext n p = I32.sign_ext n q := by
  apply I32.same_bits_eq
  intro i hi
  rw [I32.bits_sign_ext n p i hi hn, I32.bits_sign_ext n q i hi hn]
  let j := if i < n then i else n - 1
  have hjw : j < I32.wordsize := by simp only [j]; split <;> omega
  have hjn : j < n := by simp only [j]; split <;> omega
  apply h j hjw
  rw [I32.bits_zero_ext, if_pos hjn, I32.bits_mone j hjw]

/-- `NeedDomain.sign_ext_sound`. -/
theorem sign_ext_sound {v w : Val} {x : nval} (n : Nat)
    (h : vagree v w (sign_ext n x)) (hn : 0 < n) :
    vagree (Val.sign_ext n v) (Val.sign_ext n w) x := by
  cases x with
  | Nothing => trivial
  | I m =>
      cases v with
      | Vint p =>
          cases w <;> simp only [sign_ext, vagree, Val.sign_ext] at h ⊢
          exact iagree_sign_ext hn h
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [Val.sign_ext, vagree]
  | L _ => cases v <;> cases w <;> simp [Val.sign_ext, vagree]
  | All =>
      cases v with
      | Vint p =>
          cases w with
          | Vint q =>
              simp only [sign_ext, vagree, Val.sign_ext] at h ⊢
              apply Val.lessdef_same
              exact congrArg Val.Vint (sign_ext_eq_of_agree hn h)
          | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [sign_ext, vagree] at h
      | Vundef => cases w <;> exact .lessdef_undef _
      | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> exact .lessdef_undef _

/-- `NeedDomain.loword`. -/
def loword : nval → nval
  | .Nothing => .Nothing
  | .I m => .L (I64.ofwords I32.zero m)
  | _ => .L (I64.ofwords I32.zero I32.mone)

private theorem lagree_loword {p q : Int64} {m : Int32}
    (h : lagree p q (I64.ofwords I32.zero m)) :
    iagree (I64.loword p) (I64.loword q) m := by
  intro i hi hm
  change i < 32 at hi
  change m.getLsbD i = true at hm
  have hpq := h i (by change i < 64; omega) (by
    change (I64.ofwords I32.zero m).getLsbD i = true
    simp [I64.ofwords, hi, hm] <;> omega)
  simpa [I32.testbit, I64.testbit, I64.loword, hi] using hpq

/-- `NeedDomain.loword_sound`. -/
theorem loword_sound {v w : Val} {x : nval}
    (h : vagree v w (loword x)) :
    vagree (Val.loword v) (Val.loword w) x := by
  cases x with
  | Nothing => trivial
  | I m =>
      cases v with
      | Vlong p =>
          cases w <;> simp only [loword, vagree, Val.loword] at h ⊢
          exact lagree_loword h
      | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [Val.loword, vagree]
  | L _ => cases v <;> cases w <;> simp [Val.loword, vagree]
  | All =>
      cases v with
      | Vlong p =>
          cases w with
          | Vlong q =>
              simp only [loword, vagree, Val.loword] at h ⊢
              apply Val.lessdef_same
              congr 1
              apply I32.same_bits_eq
              intro i hi
              exact lagree_loword h i hi (I32.bits_mone i hi)
          | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [loword, vagree] at h
      | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> exact .lessdef_undef _

/-- `NeedDomain.hiword`. -/
def hiword : nval → nval
  | .Nothing => .Nothing
  | .I m => .L (I64.ofwords m I32.zero)
  | _ => .L (I64.ofwords I32.mone I32.zero)

private theorem lagree_hiword {p q : Int64} {m : Int32}
    (h : lagree p q (I64.ofwords m I32.zero)) :
    iagree (I64.hiword p) (I64.hiword q) m := by
  intro i hi hm
  change i < 32 at hi
  change m.getLsbD i = true at hm
  have hpq := h (32 + i) (by change 32 + i < 64; omega) (by
    change (I64.ofwords m I32.zero).getLsbD (32 + i) = true
    simp [I64.ofwords, hi, hm] <;> omega)
  simpa [I32.testbit, I64.testbit, I64.hiword, hi, Nat.add_comm] using hpq

/-- `NeedDomain.hiword_sound`. -/
theorem hiword_sound {v w : Val} {x : nval}
    (h : vagree v w (hiword x)) :
    vagree (Val.hiword v) (Val.hiword w) x := by
  cases x with
  | Nothing => trivial
  | I m =>
      cases v with
      | Vlong p =>
          cases w <;> simp only [hiword, vagree, Val.hiword] at h ⊢
          exact lagree_hiword h
      | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [Val.hiword, vagree]
  | L _ => cases v <;> cases w <;> simp [Val.hiword, vagree]
  | All =>
      cases v with
      | Vlong p =>
          cases w with
          | Vlong q =>
              simp only [hiword, vagree, Val.hiword] at h ⊢
              apply Val.lessdef_same
              congr 1
              apply I32.same_bits_eq
              intro i hi
              exact lagree_hiword h i hi (I32.bits_mone i hi)
          | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [hiword, vagree] at h
      | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> exact .lessdef_undef _

/-- Need of the low word consumed by `Val.longofwords`. -/
def makelong_lo : nval → nval
  | .Nothing => .Nothing
  | .L m => .I (I64.loword m)
  | _ => .All

/-- Need of the high word consumed by `Val.longofwords`. -/
def makelong_hi : nval → nval
  | .Nothing => .Nothing
  | .L m => .I (I64.hiword m)
  | _ => .All

private theorem iagree_ofwords {p₁ q₁ p₂ q₂ : Int32} {m : Int64}
    (hhi : iagree p₁ q₁ (I64.hiword m))
    (hlo : iagree p₂ q₂ (I64.loword m)) :
    lagree (I64.ofwords p₁ p₂) (I64.ofwords q₁ q₂) m := by
  intro i hi hm
  change i < 64 at hi
  by_cases hil : i < 32
  · have hmask : I32.testbit (I64.loword m) i = true := by
      simpa [I32.testbit, I64.testbit, I64.loword, hil] using hm
    have hpq := hlo i hil hmask
    change (I64.ofwords p₁ p₂).getLsbD i = (I64.ofwords q₁ q₂).getLsbD i
    simpa [I64.ofwords, hil, hi, I32.testbit] using hpq
  · have hj : i - 32 < 32 := by omega
    have hmask : I32.testbit (I64.hiword m) (i - 32) = true := by
      simpa [I32.testbit, I64.testbit, I64.hiword, hil, hj,
        show 32 + (i - 32) = i by omega] using And.intro hj hm
    have hpq := hhi (i - 32) hj hmask
    change (I64.ofwords p₁ p₂).getLsbD i = (I64.ofwords q₁ q₂).getLsbD i
    have hp₂ : p₂.getLsbD i = false := BitVec.getLsbD_of_ge p₂ i (by omega)
    have hq₂ : q₂.getLsbD i = false := BitVec.getLsbD_of_ge q₂ i (by omega)
    simpa [I64.ofwords, hil, hi, hj, hp₂, hq₂,
      show i - 32 + 32 = i by omega, I32.testbit] using hpq

/-- `NeedDomain.makelong_sound`. -/
theorem makelong_sound {v₁ w₁ v₂ w₂ : Val} {x : nval}
    (h₁ : vagree v₁ w₁ (makelong_hi x))
    (h₂ : vagree v₂ w₂ (makelong_lo x)) :
    vagree (Val.longofwords v₁ v₂) (Val.longofwords w₁ w₂) x := by
  cases x with
  | Nothing => trivial
  | I _ => cases v₁ <;> cases v₂ <;> simp [Val.longofwords, vagree]
  | L m =>
      cases v₁ with
      | Vint p₁ =>
          cases w₁ with
          | Vint q₁ =>
              cases v₂ with
              | Vint p₂ =>
                  cases w₂ <;>
                    simp only [makelong_hi, makelong_lo, vagree,
                      Val.longofwords] at h₁ h₂ ⊢
                  all_goals try contradiction
                  exact iagree_ofwords h₁ h₂
              | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
                  cases w₂ <;> simp [makelong_lo, vagree, Val.longofwords] at h₂ ⊢
          | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [makelong_hi, vagree] at h₁
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases v₂ <;> simp [makelong_hi, vagree, Val.longofwords] at h₁ ⊢
  | All =>
      exact Val.longofwords_lessdef v₁ v₂ w₁ w₂ (lessdef_vagree h₁)
        (lessdef_vagree h₂)

/-- `NeedDomain.longofintu`. -/
def longofintu : nval → nval
  | .Nothing => .Nothing
  | .L m => .I (I64.loword m)
  | _ => .All

private theorem repr_unsigned_eq_ofwords (p : Int32) :
    I64.repr (I32.unsigned p) = I64.ofwords I32.zero p := by
  symm
  rw [I64.ofwords_add]
  congr 1
  rw [show I32.unsigned I32.zero = 0 by decide]
  simp

private theorem iagree_longofintu {p q : Int32} {m : Int64}
    (h : iagree p q (I64.loword m)) :
    lagree (I64.repr (I32.unsigned p)) (I64.repr (I32.unsigned q)) m := by
  rw [repr_unsigned_eq_ofwords, repr_unsigned_eq_ofwords]
  exact iagree_ofwords (iagree_refl I32.zero (I64.hiword m)) h

/-- `NeedDomain.longofintu_sound`. -/
theorem longofintu_sound {v w : Val} {x : nval}
    (h : vagree v w (longofintu x)) :
    vagree (Val.longofintu v) (Val.longofintu w) x := by
  cases x with
  | Nothing => trivial
  | I _ =>
      exact vagree_lessdef _ (unary_lessdef (f := Val.longofintu) rfl
        (lessdef_vagree h))
  | L m =>
      cases v with
      | Vint p =>
          cases w <;> simp only [longofintu, vagree, Val.longofintu] at h ⊢
          exact iagree_longofintu h
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [Val.longofintu, vagree]
  | All => exact unary_lessdef (f := Val.longofintu) rfl (lessdef_vagree h)

/-- `NeedDomain.longofint`. -/
def longofint : nval → nval
  | .Nothing => .Nothing
  | .L m =>
      .I (I32.or (I64.loword m) (I32.shl I32.one (I32.repr 31)))
  | _ => .All

private theorem repr_signed_eq_signExtend (p : Int32) :
    I64.repr (I32.signed p) = p.signExtend 64 := by
  apply BitVec.toInt_inj.mp
  rw [BitVec.toInt_signExtend_of_le (by omega)]
  have hr := I32.signed_range p
  change -2147483648 ≤ p.toInt ∧ p.toInt ≤ 2147483647 at hr
  apply BitVec.toInt_ofInt_eq_self (by decide)
  · change -9223372036854775808 ≤ p.toInt
    omega
  · change p.toInt < 9223372036854775808
    omega

private theorem iagree_longofint {p q : Int32} {m : Int64}
    (h : iagree p q
      (I32.or (I64.loword m) (I32.shl I32.one (I32.repr 31)))) :
    lagree (I64.repr (I32.signed p)) (I64.repr (I32.signed q)) m := by
  intro i hi hm
  change i < 64 at hi
  rw [repr_signed_eq_signExtend, repr_signed_eq_signExtend]
  change (p.signExtend 64).getLsbD i = (q.signExtend 64).getLsbD i
  rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend]
  simp only [hi]
  by_cases hil : i < 32
  · rw [if_pos hil, if_pos hil]
    apply h i hil
    rw [I32.bits_or]
    simp only [Bool.or_eq_true]
    left
    simpa [I32.testbit, I64.testbit, I64.loword, hil] using hm
  · rw [if_neg hil, if_neg hil]
    have hs := h 31 (by decide) (by
      rw [I32.bits_or]
      simp only [Bool.or_eq_true]
      right
      decide)
    simpa [I32.testbit, BitVec.msb_eq_getLsbD_last] using hs

/-- `NeedDomain.longofint_sound`. -/
theorem longofint_sound {v w : Val} {x : nval}
    (h : vagree v w (longofint x)) :
    vagree (Val.longofint v) (Val.longofint w) x := by
  cases x with
  | Nothing => trivial
  | I _ => cases v <;> cases w <;> simp [Val.longofint, vagree]
  | L m =>
      cases v with
      | Vint p =>
          cases w <;> simp only [longofint, vagree, Val.longofint] at h ⊢
          exact iagree_longofint h
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [Val.longofint, vagree]
  | All => exact unary_lessdef (f := Val.longofint) rfl (lessdef_vagree h)

/-! ### Needs of stored values -/

/-- `NeedDomain.store_argument`. -/
def store_argument : MemoryChunk → nval
  | .Mbool | .Mint8signed | .Mint8unsigned => .I (I32.repr 255)
  | .Mint16signed | .Mint16unsigned => .I (I32.repr 65535)
  | _ => .All

private theorem unsigned_mod8_of_iagree {p q : Int32}
    (h : iagree p q (I32.repr 255)) :
    I32.unsigned p % 2 ^ 8 = I32.unsigned q % 2 ^ 8 := by
  have ha : iagree p q (I32.zero_ext 8 I32.mone) := by
    rw [show I32.zero_ext 8 I32.mone = I32.repr 255 by decide]
    exact h
  have he := iagree_mone (iagree_zero_ext ha)
  have hu := congrArg I32.unsigned he
  rw [I32.zero_ext_mod, I32.zero_ext_mod] at hu
  exact hu

private theorem unsigned_mod16_of_iagree {p q : Int32}
    (h : iagree p q (I32.repr 65535)) :
    I32.unsigned p % 2 ^ 16 = I32.unsigned q % 2 ^ 16 := by
  have ha : iagree p q (I32.zero_ext 16 I32.mone) := by
    rw [show I32.zero_ext 16 I32.mone = I32.repr 65535 by decide]
    exact h
  have he := iagree_mone (iagree_zero_ext ha)
  have hu := congrArg I32.unsigned he
  rw [I32.zero_ext_mod, I32.zero_ext_mod] at hu
  exact hu

private theorem memval_lessdef_list_refl (l : List Memval) :
    ListForall2 memval_lessdef l l := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (memval_lessdef_refl a) ih

private theorem undef_encode_lessdef (chunk : MemoryChunk) (w : Val) :
    ListForall2 memval_lessdef
      (List.replicate (size_chunk_nat chunk) .Undef) (encode_val chunk w) := by
  simpa [memval_lessdef] using
    (repeat_Undef_inject_encode_val inject_id chunk w)

private theorem encode_val_lessdef {chunk : MemoryChunk} {v w : Val}
    (h : Val.lessdef v w) :
    ListForall2 memval_lessdef (encode_val chunk v) (encode_val chunk w) := by
  simpa [memval_lessdef] using
    encode_val_inject inject_id v w chunk ((val_inject_id v w).mpr h)

/-- `NeedDomain.store_argument_sound`. -/
theorem store_argument_sound (chunk : MemoryChunk) {v w : Val}
    (h : vagree v w (store_argument chunk)) :
    ListForall2 memval_lessdef (encode_val chunk v) (encode_val chunk w) := by
  cases chunk with
  | Mbool | Mint8signed | Mint8unsigned =>
      cases v with
      | Vint p =>
          cases w with
          | Vint q =>
              simp only [store_argument, vagree] at h
              simp only [encode_val]
              rw [encode_int_8_mod _ _ (unsigned_mod8_of_iagree h)]
              exact memval_lessdef_list_refl _
          | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [store_argument, vagree] at h
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          simpa [encode_val] using undef_encode_lessdef _ w
  | Mint16signed | Mint16unsigned =>
      cases v with
      | Vint p =>
          cases w with
          | Vint q =>
              simp only [store_argument, vagree] at h
              simp only [encode_val]
              rw [encode_int_16_mod _ _ (unsigned_mod16_of_iagree h)]
              exact memval_lessdef_list_refl _
          | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [store_argument, vagree] at h
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          simpa [encode_val] using undef_encode_lessdef _ w
  | Mint32 | Mint64 | Mfloat32 | Mfloat64 | Many32 | Many64 =>
      exact encode_val_lessdef (lessdef_vagree h)

/-- `NeedDomain.store_argument_load_result`. -/
theorem store_argument_load_result (chunk : MemoryChunk) {v w : Val}
    (h : vagree v w (store_argument chunk)) :
    Val.lessdef (Val.load_result chunk v) (Val.load_result chunk w) := by
  cases chunk with
  | Mbool =>
      rw [show Val.load_result .Mbool v = Val.norm_bool (Val.zero_ext 8 v) by
        cases v <;> rfl]
      rw [show Val.load_result .Mbool w = Val.norm_bool (Val.zero_ext 8 w) by
        cases w <;> rfl]
      apply Val.norm_bool_lessdef
      apply zero_ext_sound 8 (x := .All)
      rw [show zero_ext 8 .All = store_argument .Mbool by decide]
      exact h
  | Mint8signed =>
      rw [show Val.load_result .Mint8signed v = Val.sign_ext 8 v by cases v <;> rfl]
      rw [show Val.load_result .Mint8signed w = Val.sign_ext 8 w by cases w <;> rfl]
      apply sign_ext_sound 8 (x := .All)
      · rw [show sign_ext 8 .All = store_argument .Mint8signed by decide]
        exact h
      · decide
  | Mint8unsigned =>
      rw [show Val.load_result .Mint8unsigned v = Val.zero_ext 8 v by cases v <;> rfl]
      rw [show Val.load_result .Mint8unsigned w = Val.zero_ext 8 w by cases w <;> rfl]
      apply zero_ext_sound 8 (x := .All)
      rw [show zero_ext 8 .All = store_argument .Mint8unsigned by decide]
      exact h
  | Mint16signed =>
      rw [show Val.load_result .Mint16signed v = Val.sign_ext 16 v by cases v <;> rfl]
      rw [show Val.load_result .Mint16signed w = Val.sign_ext 16 w by cases w <;> rfl]
      apply sign_ext_sound 16 (x := .All)
      · rw [show sign_ext 16 .All = store_argument .Mint16signed by decide]
        exact h
      · decide
  | Mint16unsigned =>
      rw [show Val.load_result .Mint16unsigned v = Val.zero_ext 16 v by cases v <;> rfl]
      rw [show Val.load_result .Mint16unsigned w = Val.zero_ext 16 w by cases w <;> rfl]
      apply zero_ext_sound 16 (x := .All)
      rw [show zero_ext 16 .All = store_argument .Mint16unsigned by decide]
      exact h
  | Mint32 | Mint64 | Mfloat32 | Mfloat64 | Many32 | Many64 =>
      exact Val.load_result_lessdef _ v w (lessdef_vagree h)

/-! ### Comparisons and selections -/

/-- `NeedDomain.maskzero`. -/
def maskzero (n : Int32) : nval := .I n

/-- `NeedDomain.maskzero_sound`. -/
theorem maskzero_sound {v w : Val} {n : Int32} {b : Bool}
    (h : vagree v w (maskzero n))
    (he : Val.maskzero_bool v n = some b) :
    Val.maskzero_bool w n = some b := by
  cases v with
  | Vint p =>
      cases w with
      | Vint q =>
          simp only [maskzero, vagree] at h
          change some (I32.eq (I32.and p n) I32.zero) = some b at he
          change some (I32.eq (I32.and q n) I32.zero) = some b
          rw [iagree_and_eq p q n] at h
          rw [← h]
          exact he
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          simp [maskzero, vagree] at h
  | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
      simp [Val.maskzero_bool] at he

/-- `NeedDomain.normalize_sound`. -/
theorem normalize_sound {v w : Val} {x : nval} (ty : Typ)
    (h : vagree v w x) :
    vagree (Val.normalize v ty) (Val.normalize w ty) x := by
  cases x with
  | Nothing => trivial
  | I _ =>
      cases hp : Archi.ptr64 <;> cases v <;> cases w <;> cases ty <;>
        simp [Val.normalize, hp, vagree] at h ⊢ <;> assumption
  | L _ =>
      cases hp : Archi.ptr64 <;> cases v <;> cases w <;> cases ty <;>
        simp [Val.normalize, hp, vagree] at h ⊢ <;> assumption
  | All => exact Val.normalize_lessdef v w ty h

/-- `NeedDomain.select_sound`. -/
theorem select_sound (ob : Option Bool) {v₁ v₂ w₁ w₂ : Val} (ty : Typ)
    {x : nval} (h₁ : vagree v₁ w₁ x) (h₂ : vagree v₂ w₂ x) :
    vagree (Val.select ob v₁ v₂ ty) (Val.select ob w₁ w₂ ty) x := by
  cases ob with
  | none => simpa [Val.select] using vagree_same Val.Vundef x
  | some b =>
      cases b
      · simpa [Val.select] using normalize_sound ty h₂
      · simpa [Val.select] using normalize_sound ty h₁

/-! ### Default argument abstraction -/

/-- `NeedDomain.default`. -/
def default : nval → nval
  | .Nothing => .Nothing
  | _ => .All

section Default

variable (ge : RTL.genv) (sp : Block) (m₁ m₂ : Mem)
variable (perm : ∀ b ofs k p, Mem.perm m₁ b ofs k p → Mem.perm m₂ b ofs k p)
include perm

private theorem valid_pointer_inj :
    ∀ b₁ ofs b₂ delta, inject_id b₁ = some (b₂, delta) →
      Mem.valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      Mem.valid_pointer m₂ b₂
        (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true := by
  intro b₁ ofs b₂ delta hinj hp
  simp only [inject_id, Option.some.injEq, Prod.mk.injEq] at hinj
  obtain ⟨rfl, rfl⟩ := hinj
  rw [show POfs.repr 0 = POfs.zero by decide, POfs.add_zero]
  rw [Mem.valid_pointer_nonempty_perm] at hp ⊢
  exact perm _ _ _ _ hp

private theorem weak_valid_pointer_inj :
    ∀ b₁ ofs b₂ delta, inject_id b₁ = some (b₂, delta) →
      Mem.weak_valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      Mem.weak_valid_pointer m₂ b₂
        (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true := by
  intro b₁ ofs b₂ delta hinj hp
  simp only [inject_id, Option.some.injEq, Prod.mk.injEq] at hinj
  obtain ⟨rfl, rfl⟩ := hinj
  rw [show POfs.repr 0 = POfs.zero by decide, POfs.add_zero]
  rw [Mem.weak_valid_pointer_spec] at hp ⊢
  rcases hp with hp | hp
  · left
    rw [Mem.valid_pointer_nonempty_perm] at hp ⊢
    exact perm _ _ _ _ hp
  · right
    rw [Mem.valid_pointer_nonempty_perm] at hp ⊢
    exact perm _ _ _ _ hp

omit perm

private theorem weak_valid_pointer_no_overflow :
    ∀ b₁ ofs b₂ delta, inject_id b₁ = some (b₂, delta) →
      Mem.weak_valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      0 ≤ POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ∧
        POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ≤
          POfs.max_unsigned := by
  intro b₁ ofs b₂ delta hinj _hp
  simp only [inject_id, Option.some.injEq, Prod.mk.injEq] at hinj
  obtain ⟨rfl, rfl⟩ := hinj
  rw [show POfs.repr 0 = POfs.zero by decide,
    show POfs.unsigned POfs.zero = 0 by decide]
  simpa [POfs.unsigned, POfs.max_unsigned] using I64.unsigned_range_2 ofs

private theorem valid_different_pointers_inj :
    ∀ b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂,
      b₁ ≠ b₂ → Mem.valid_pointer m₁ b₁ (POfs.unsigned ofs₁) = true →
      Mem.valid_pointer m₁ b₂ (POfs.unsigned ofs₂) = true →
      inject_id b₁ = some (b₁', delta₁) →
      inject_id b₂ = some (b₂', delta₂) →
      b₁' ≠ b₂' ∨ POfs.unsigned (POfs.add ofs₁ (POfs.repr delta₁)) ≠
        POfs.unsigned (POfs.add ofs₂ (POfs.repr delta₂)) := by
  intro b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂ hne _hp₁ _hp₂ hi₁ hi₂
  simp only [inject_id, Option.some.injEq, Prod.mk.injEq] at hi₁ hi₂
  obtain ⟨rfl, rfl⟩ := hi₁
  obtain ⟨rfl, rfl⟩ := hi₂
  exact Or.inl hne

include perm

/-- `NeedDomain.default_needs_of_condition_sound`. -/
theorem default_needs_of_condition_sound {cond : Condition}
    {args₁ args₂ : List Val} {b : Bool}
    (heval : eval_condition cond args₁ m₁ = some b)
    (hargs : vagree_list args₁ args₂ []) :
    eval_condition cond args₂ m₂ = some b := by
  apply eval_condition_inj
    (valid_pointer_inj m₁ m₂ perm)
    (weak_valid_pointer_inj m₁ m₂ perm)
    (weak_valid_pointer_no_overflow m₁)
    (valid_different_pointers_inj m₁)
  · exact (val_inject_list_lessdef args₁ args₂).mp (lessdef_vagree_list hargs)
  · exact heval

omit perm

private theorem lessdef_vagree_list_all {xs ys : List Val} {ns : List nval}
    (h : vagree_list xs ys ns) (hall : ∀ n ∈ ns, n = .All) :
    Val.lessdef_list xs ys := by
  induction h with
  | nil => exact .lessdef_list_nil
  | default hhead _ ih =>
      exact .lessdef_list_cons (lessdef_vagree hhead)
        (ih fun n hn => nomatch hn)
  | @cons v₁ v₂ vl₁ vl₂ nv needs hhead _ ih =>
      have hnv : nv = .All := hall nv (by simp)
      subst nv
      exact .lessdef_list_cons (lessdef_vagree hhead)
        (ih fun n hn => hall n (by simp [hn]))

include perm

/-- `NeedDomain.default_needs_of_operation_sound`. -/
theorem default_needs_of_operation_sound {op : Operation}
    {args₁ args₂ : List Val} {v₁ : Val} {nv : nval}
    (heval : eval_operation ge (.Vptr sp POfs.zero) op args₁ m₁ = some v₁)
    (hargs : vagree_list args₁ args₂ [] ∨
      vagree_list args₁ args₂ [default nv] ∨
      vagree_list args₁ args₂ [default nv, default nv] ∨
      vagree_list args₁ args₂ [default nv, default nv, default nv])
    (hnv : nv ≠ .Nothing) :
    ∃ v₂, eval_operation ge (.Vptr sp POfs.zero) op args₂ m₂ = some v₂ ∧
      vagree v₁ v₂ nv := by
  have hd : default nv = .All := by cases nv <;> simp_all [default]
  have hless : Val.lessdef_list args₁ args₂ := by
    rcases hargs with hargs | hargs | hargs | hargs
    · exact lessdef_vagree_list hargs
    · rw [hd] at hargs
      exact lessdef_vagree_list_all hargs (by simp)
    · rw [hd] at hargs
      exact lessdef_vagree_list_all hargs (by simp)
    · rw [hd] at hargs
      exact lessdef_vagree_list_all hargs (by simp)
  obtain ⟨v₂, heval₂, hinj⟩ := eval_operation_inj ge ge
    (valid_pointer_inj m₁ m₂ perm)
    (weak_valid_pointer_inj m₁ m₂ perm)
    (weak_valid_pointer_no_overflow m₁)
    (valid_different_pointers_inj m₁)
    (fun _id _ofs _hin =>
      (val_inject_id _ _).mpr (.lessdef_refl _))
    ((val_inject_id _ _).mpr (.lessdef_refl _))
    ((val_inject_list_lessdef args₁ args₂).mp hless) heval
  exact ⟨v₂, heval₂, vagree_lessdef nv ((val_inject_id v₁ v₂).mp hinj)⟩

end Default

/-! ### Redundant operations -/

private theorem needed_bit_and_not_zero {m n : Int32}
    (hz : I32.and m (I32.not n) = I32.zero) {i : Nat}
    (hi : i < I32.wordsize) (hm : I32.testbit m i = true) :
    I32.testbit n i = true := by
  have hb := congrArg (fun x => I32.testbit x i) hz
  rw [I32.bits_and, I32.bits_not _ _ hi, I32.bits_zero] at hb
  cases hn : I32.testbit n i <;> simp [hm, hn] at hb ⊢

private theorem needed_bit_and_zero {m n : Int32}
    (hz : I32.and m n = I32.zero) {i : Nat}
    (hm : I32.testbit m i = true) : I32.testbit n i = false := by
  have hb := congrArg (fun x => I32.testbit x i) hz
  rw [I32.bits_and, I32.bits_zero] at hb
  cases hn : I32.testbit n i <;> simp [hm, hn] at hb ⊢

/-- `NeedDomain.andimm_redundant`. -/
def andimm_redundant : nval → Int32 → Bool
  | .Nothing, _ => true
  | .I m, n => I32.eq (I32.and m (I32.not n)) I32.zero
  | _, _ => false

/-- `NeedDomain.andimm_redundant_sound`. -/
theorem andimm_redundant_sound {v w : Val} {x : nval} {n : Int32}
    (hr : andimm_redundant x n = true)
    (h : vagree v w (andimm x n)) :
    vagree (Val.and v (.Vint n)) w x := by
  cases x with
  | Nothing => trivial
  | I m =>
      have hz := I32.same_if_eq _ _ hr
      cases v with
      | Vint p =>
          cases w with
          | Vint q =>
              simp only [andimm, vagree, Val.and] at h ⊢
              intro i hi hm
              have hn := needed_bit_and_not_zero hz hi hm
              rw [I32.bits_and, hn, Bool.and_true]
              apply h i hi
              rw [I32.bits_and, hm, hn]
              rfl
          | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [andimm, vagree] at h
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [Val.and, vagree]
  | L _ | All => simp [andimm_redundant] at hr

/-- `NeedDomain.orimm_redundant`. -/
def orimm_redundant : nval → Int32 → Bool
  | .Nothing, _ => true
  | .I m, n => I32.eq (I32.and m n) I32.zero
  | _, _ => false

/-- `NeedDomain.orimm_redundant_sound`. -/
theorem orimm_redundant_sound {v w : Val} {x : nval} {n : Int32}
    (hr : orimm_redundant x n = true)
    (h : vagree v w (orimm x n)) :
    vagree (Val.or v (.Vint n)) w x := by
  cases x with
  | Nothing => trivial
  | I m =>
      have hz := I32.same_if_eq _ _ hr
      cases v with
      | Vint p =>
          cases w with
          | Vint q =>
              simp only [orimm, vagree, Val.or] at h ⊢
              intro i hi hm
              have hn := needed_bit_and_zero hz hm
              rw [I32.bits_or, hn, Bool.or_false]
              apply h i hi
              rw [I32.bits_and, I32.bits_not _ _ hi, hm, hn]
              rfl
          | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [orimm, vagree] at h
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [Val.or, vagree]
  | L _ | All => simp [orimm_redundant] at hr

private theorem ror_zero32 (m : Int32) : I32.ror m I32.zero = m := by
  apply I32.same_bits_eq
  intro i hi
  rw [I32.bits_ror _ _ _ hi]
  have hz : I32.zero.toNat = 0 := by decide
  rw [hz]
  simpa using congrArg (fun j => I32.testbit m j) (Nat.mod_eq_of_lt hi)

/-- `NeedDomain.rolm_redundant`. -/
def rolm_redundant (x : nval) (amount mask : Int32) : Bool :=
  I32.eq amount I32.zero && andimm_redundant x mask

/-- `NeedDomain.rolm_redundant_sound`. -/
theorem rolm_redundant_sound {v w : Val} {x : nval} {amount mask : Int32}
    (hr : rolm_redundant x amount mask = true)
    (h : vagree v w (rolm x amount mask)) :
    vagree (Val.rolm v amount mask) w x := by
  simp only [rolm_redundant, Bool.and_eq_true] at hr
  have ha : amount = I32.zero := I32.same_if_eq _ _ hr.1
  subst amount
  rw [Val.rolm_zero]
  apply andimm_redundant_sound hr.2
  have heq : rolm x I32.zero mask = andimm x mask := by
    cases x <;> simp [rolm, rol, andimm, ror_zero32]
  rwa [← heq]

/-- `NeedDomain.zero_ext_redundant`. -/
def zero_ext_redundant (n : Nat) : nval → Bool
  | .Nothing => true
  | .I m => I32.eq (I32.zero_ext n m) m
  | _ => false

/-- `NeedDomain.zero_ext_redundant_sound`. -/
theorem zero_ext_redundant_sound {v w : Val} {x : nval} {n : Nat}
    (hr : zero_ext_redundant n x = true)
    (h : vagree v w (zero_ext n x)) :
    vagree (Val.zero_ext n v) w x := by
  cases x with
  | Nothing => trivial
  | I m =>
      have heq := I32.same_if_eq _ _ hr
      cases v with
      | Vint p =>
          cases w with
          | Vint q =>
              simp only [zero_ext, vagree, Val.zero_ext] at h ⊢
              intro i hi hm
              have hb := congrArg (fun z => I32.testbit z i) heq
              rw [I32.bits_zero_ext, hm] at hb
              have hin : i < n := by
                by_cases hni : i < n
                · exact hni
                · rw [if_neg hni] at hb
                  contradiction
              rw [I32.bits_zero_ext, if_pos hin]
              apply h i hi
              rw [I32.bits_zero_ext, if_pos hin]
              exact hm
          | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [zero_ext, vagree] at h
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [Val.zero_ext, vagree]
  | L _ | All => simp [zero_ext_redundant] at hr

/-- `NeedDomain.sign_ext_redundant`. -/
def sign_ext_redundant (n : Nat) : nval → Bool
  | .Nothing => true
  | .I m => I32.eq (I32.zero_ext n m) m
  | _ => false

/-- `NeedDomain.sign_ext_redundant_sound`. -/
theorem sign_ext_redundant_sound {v w : Val} {x : nval} {n : Nat}
    (hr : sign_ext_redundant n x = true)
    (h : vagree v w (sign_ext n x)) (hn : 0 < n) :
    vagree (Val.sign_ext n v) w x := by
  cases x with
  | Nothing => trivial
  | I m =>
      have heq := I32.same_if_eq _ _ hr
      cases v with
      | Vint p =>
          cases w with
          | Vint q =>
              simp only [sign_ext, vagree, Val.sign_ext] at h ⊢
              intro i hi hm
              have hb := congrArg (fun z => I32.testbit z i) heq
              rw [I32.bits_zero_ext, hm] at hb
              have hin : i < n := by
                by_cases hni : i < n
                · exact hni
                · rw [if_neg hni] at hb
                  contradiction
              rw [I32.bits_sign_ext n p i hi hn, if_pos hin]
              apply h i hi
              rw [I32.bits_or, I32.bits_zero_ext, if_pos hin, hm]
              simp
          | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [sign_ext, vagree] at h
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [Val.sign_ext, vagree]
  | L _ | All => simp [sign_ext_redundant] at hr

private theorem needed_bit_and_not_zero64 {m n : Int64}
    (hz : I64.and m (I64.not n) = I64.zero) {i : Nat}
    (hi : i < I64.wordsize) (hm : I64.testbit m i = true) :
    I64.testbit n i = true := by
  have hb := congrArg (fun x => I64.testbit x i) hz
  rw [I64.bits_and, bits_not64 _ _ hi] at hb
  cases hn : I64.testbit n i with
  | false =>
      rw [hm, hn] at hb
      have hzbit : I64.testbit I64.zero i = false := by
        simp [I64.testbit, I64.zero_def]
      rw [hzbit] at hb
      contradiction
  | true => rfl

private theorem needed_bit_and_zero64 {m n : Int64}
    (hz : I64.and m n = I64.zero) {i : Nat}
    (hm : I64.testbit m i = true) : I64.testbit n i = false := by
  have hb := congrArg (fun x => I64.testbit x i) hz
  rw [I64.bits_and] at hb
  cases hn : I64.testbit n i with
  | false => rfl
  | true =>
      rw [hm, hn] at hb
      have hzbit : I64.testbit I64.zero i = false := by
        simp [I64.testbit, I64.zero_def]
      rw [hzbit] at hb
      contradiction

/-- `NeedDomain.andlimm_redundant`. -/
def andlimm_redundant : nval → Int64 → Bool
  | .Nothing, _ => true
  | .L m, n => I64.eq (I64.and m (I64.not n)) I64.zero
  | _, _ => false

/-- `NeedDomain.andlimm_redundant_sound`. -/
theorem andlimm_redundant_sound {v w : Val} {x : nval} {n : Int64}
    (hr : andlimm_redundant x n = true)
    (h : vagree v w (andlimm x n)) :
    vagree (Val.andl v (.Vlong n)) w x := by
  cases x with
  | Nothing => trivial
  | L m =>
      have hz := I64.same_if_eq _ _ hr
      cases v with
      | Vlong p =>
          cases w with
          | Vlong q =>
              simp only [andlimm, vagree, Val.andl] at h ⊢
              intro i hi hm
              have hn := needed_bit_and_not_zero64 hz hi hm
              rw [I64.bits_and, hn, Bool.and_true]
              apply h i hi
              rw [I64.bits_and, hm, hn]
              rfl
          | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [andlimm, vagree] at h
      | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [Val.andl, vagree]
  | I _ | All => simp [andlimm_redundant] at hr

/-- `NeedDomain.orlimm_redundant`. -/
def orlimm_redundant : nval → Int64 → Bool
  | .Nothing, _ => true
  | .L m, n => I64.eq (I64.and m n) I64.zero
  | _, _ => false

/-- `NeedDomain.orlimm_redundant_sound`. -/
theorem orlimm_redundant_sound {v w : Val} {x : nval} {n : Int64}
    (hr : orlimm_redundant x n = true)
    (h : vagree v w (orlimm x n)) :
    vagree (Val.orl v (.Vlong n)) w x := by
  cases x with
  | Nothing => trivial
  | L m =>
      have hz := I64.same_if_eq _ _ hr
      cases v with
      | Vlong p =>
          cases w with
          | Vlong q =>
              simp only [orlimm, vagree, Val.orl] at h ⊢
              intro i hi hm
              have hn := needed_bit_and_zero64 hz hm
              rw [bits_or64, hn, Bool.or_false]
              apply h i hi
              rw [I64.bits_and, bits_not64 _ _ hi, hm, hn]
              rfl
          | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [orlimm, vagree] at h
      | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases w <;> simp [Val.orl, vagree]
  | I _ | All => simp [orlimm_redundant] at hr

private theorem ror_zero64 (m : Int64) : I64.ror m I64.zero = m := by
  apply I64.same_bits_eq
  intro i hi
  rw [bits_ror64 _ _ _ hi]
  have hz : I64.zero.toNat = 0 := by decide
  rw [hz]
  simpa using congrArg (fun j => I64.testbit m j) (Nat.mod_eq_of_lt hi)

/-- `NeedDomain.rolml_redundant`. -/
def rolml_redundant (x : nval) (amount : Int32) (mask : Int64) : Bool :=
  I32.eq amount I32.zero && andlimm_redundant x mask

/-- `NeedDomain.rolml_redundant_sound`. -/
theorem rolml_redundant_sound {v w : Val} {x : nval} {amount : Int32}
    {mask : Int64} (hr : rolml_redundant x amount mask = true)
    (h : vagree v w (rolml x amount mask)) :
    vagree (Val.rolml v amount mask) w x := by
  simp only [rolml_redundant, Bool.and_eq_true] at hr
  have ha : amount = I32.zero := I32.same_if_eq _ _ hr.1
  subst amount
  rw [Val.rolml_zero]
  apply andlimm_redundant_sound hr.2
  have hcount : I64.repr (I32.unsigned I32.zero) = I64.zero := by decide
  have heq : rolml x I32.zero mask = andlimm x mask := by
    cases x <;> simp [rolml, roll, andlimm, hcount, ror_zero64]
  rwa [← heq]

/-! ### Neededness for register environments -/

namespace NVal

abbrev t := nval

def eq (x y : t) : Prop := x = y
def beq (x y : t) : Bool := x == y
def ge : t → t → Prop := nge
def bot : t := .Nothing
def lub : t → t → t := nlub

theorem eq_refl (x : t) : eq x x := rfl
theorem eq_sym {x y : t} (h : eq x y) : eq y x := h.symm
theorem eq_trans {x y z : t} (hxy : eq x y) (hyz : eq y z) : eq x z :=
  hxy.trans hyz
theorem beq_correct {x y : t} (h : beq x y = true) : eq x y := by
  simpa [beq, eq] using h
theorem ge_refl {x y : t} (h : eq x y) : ge x y := by
  subst y
  exact nge_refl x
theorem ge_trans {x y z : t} (hxy : ge x y) (hyz : ge y z) : ge x z :=
  nge_trans hxy hyz
theorem ge_bot (x : t) : ge x bot := .all x
theorem ge_lub_left (x y : t) : ge (lub x y) x := nge_lub_l x y
theorem ge_lub_right (x y : t) : ge (lub x y) y := nge_lub_r x y

instance instSemiLattice : SemiLattice t where
  eq := eq
  eq_refl := eq_refl
  eq_sym _ _ := eq_sym
  eq_trans _ _ _ := eq_trans
  beq := beq
  beq_correct _ _ := beq_correct
  ge := ge
  ge_refl _ _ := ge_refl
  ge_trans _ _ _ := ge_trans
  bot := bot
  ge_bot := ge_bot
  lub := lub
  ge_lub_left := ge_lub_left
  ge_lub_right := ge_lub_right

end NVal

/-- `NeedDomain.NE.t`. -/
abbrev nenv := PTree.t nval

namespace NE

abbrev t := nenv
def get (r : Pos) (ne : t) : nval := LPMap1.get r ne
def set (r : Pos) (v : nval) (ne : t) : t := LPMap1.set r v ne
def eq (x y : t) : Prop := SemiLattice.eq x y
def beq (x y : t) : Bool := SemiLattice.beq x y
def ge (x y : t) : Prop := SemiLattice.ge x y
def bot : t := SemiLattice.bot
def lub (x y : t) : t := SemiLattice.lub x y

theorem get_bot (r : Pos) : get r bot = .Nothing := LPMap1.get_bot r
theorem gsspec (r : Pos) (v : nval) (ne : t) (r' : Pos) :
    get r' (set r v ne) = if r' = r then v else get r' ne :=
  LPMap1.gsspec r v ne r'
theorem ge_bot (ne : t) : ge ne bot := SemiLattice.ge_bot ne
theorem ge_lub_left (x y : t) : ge (lub x y) x := SemiLattice.ge_lub_left x y
theorem ge_lub_right (x y : t) : ge (lub x y) y := SemiLattice.ge_lub_right x y

end NE

/-- `NeedDomain.nreg`. -/
def nreg (ne : nenv) (r : reg) : nval := NE.get r ne

/-- `NeedDomain.eagree`. -/
def eagree (e₁ e₂ : RTL.regset) (ne : nenv) : Prop :=
  ∀ r, vagree (Regmap.get r e₁) (Regmap.get r e₂) (NE.get r ne)

/-- `NeedDomain.nreg_agree`. -/
theorem nreg_agree {e₁ e₂ : RTL.regset} {ne : nenv} {r : reg}
    (h : eagree e₁ e₂ ne) :
    vagree (Regmap.get r e₁) (Regmap.get r e₂) (nreg ne r) := h r

/-- `NeedDomain.eagree_ge`. -/
theorem eagree_ge {e₁ e₂ : RTL.regset} {ne ne' : nenv}
    (h : eagree e₁ e₂ ne) (hge : NE.ge ne ne') : eagree e₁ e₂ ne' := by
  intro r
  exact nge_agree (hge r) (h r)

/-- `NeedDomain.eagree_bot`. -/
theorem eagree_bot (e₁ e₂ : RTL.regset) : eagree e₁ e₂ NE.bot := by
  intro r
  rw [NE.get_bot]
  trivial

/-- `NeedDomain.eagree_same`. -/
theorem eagree_same (e : RTL.regset) (ne : nenv) : eagree e e ne := by
  intro r
  exact vagree_same _ _

/-- `NeedDomain.eagree_update_1`. -/
theorem eagree_update_1 {e₁ e₂ : RTL.regset} {ne : nenv}
    {v₁ v₂ : Val} {nv : nval} {r : reg}
    (he : eagree e₁ e₂ ne) (hv : vagree v₁ v₂ nv) :
    eagree (Regmap.set r v₁ e₁) (Regmap.set r v₂ e₂) (NE.set r nv ne) := by
  intro r'
  rw [NE.gsspec, Regmap.gsspec, Regmap.gsspec]
  by_cases hr : r' = r
  · simp [hr, hv]
  · simp [hr, he r']

/-- `NeedDomain.eagree_update`. -/
theorem eagree_update {e₁ e₂ : RTL.regset} {ne : nenv}
    {v₁ v₂ : Val} {r : reg}
    (hv : vagree v₁ v₂ (nreg ne r))
    (he : eagree e₁ e₂ (NE.set r .Nothing ne)) :
    eagree (Regmap.set r v₁ e₁) (Regmap.set r v₂ e₂) ne := by
  intro r'
  by_cases hr : r' = r
  · subst r'
    simpa [nreg, Regmap.gsspec] using hv
  · have he' := he r'
    rw [NE.gsspec, if_neg hr] at he'
    simpa [Regmap.gsspec, hr] using he'

/-- `NeedDomain.eagree_update_dead`. -/
theorem eagree_update_dead {e₁ e₂ : RTL.regset} {ne : nenv}
    {v₁ : Val} {r : reg} (hdead : nreg ne r = .Nothing)
    (he : eagree e₁ e₂ ne) : eagree (Regmap.set r v₁ e₁) e₂ ne := by
  intro r'
  by_cases hr : r' = r
  · subst r'
    rw [Regmap.gsspec, if_pos rfl, ← nreg, hdead]
    trivial
  · rw [Regmap.gsspec, if_neg hr]
    exact he r'

/-! ### Neededness for memory locations -/

/-- `NeedDomain.nmem`. -/
inductive nmem : Type where
  | NMemDead
  | NMem (stk : ISet.T) (gl : PTree.t ISet.T)

section Locations

variable (ge : RTL.genv) (sp : Block)

/-- `NeedDomain.nlive`. -/
inductive nlive : nmem → Block → Int → Prop where
  | intro {stk : ISet.T} {gl : PTree.t ISet.T} {b : Block} {ofs : Int}
      (stk_live : b = sp → ¬ ISet.In ofs stk)
      (global_live : ∀ id iv, Genv.find_symbol ge id = some b →
        PTree.get id gl = some iv → ¬ ISet.In ofs iv) :
      nlive (.NMem stk gl) b ofs

/-- `NeedDomain.nmem_all`. -/
def nmem_all : nmem := .NMem ISet.empty (PTree.empty ISet.T)

/-- `NeedDomain.nlive_all`. -/
theorem nlive_all (b : Block) (ofs : Int) : nlive ge sp nmem_all b ofs := by
  constructor
  · intro _
    exact ISet.In_empty ofs
  · intro id iv _ hget
    simp [PTree.empty] at hget

/-- `NeedDomain.nmem_add`. -/
def nmem_add (nm : nmem) (p : aptr) (sz : Int) : nmem :=
  match nm with
  | .NMemDead => nmem_all
  | .NMem stk gl =>
      match p with
      | .Gl id ofs =>
          match PTree.get id gl with
          | some iv => .NMem stk (PTree.set id
              (ISet.remove (POfs.unsigned ofs) (POfs.unsigned ofs + sz) iv) gl)
          | none => .NMem stk gl
      | .Glo id => .NMem stk (PTree.remove id gl)
      | .Stk ofs => .NMem
          (ISet.remove (POfs.unsigned ofs) (POfs.unsigned ofs + sz) stk) gl
      | .Stack => .NMem ISet.empty gl
      | _ => nmem_all

/-- `NeedDomain.nlive_add`. -/
theorem nlive_add {bc : block_classification} {b : Block} {ofs : Ptrofs}
    {p : aptr} {nm : nmem} {sz i : Int}
    (hge : genv_match bc ge) (hsp : bc sp = .BCstack)
    (hmatch : pmatch bc b ofs p)
    (hrange : POfs.unsigned ofs ≤ i ∧ i < POfs.unsigned ofs + sz) :
    nlive ge sp (nmem_add nm p sz) b i := by
  cases nm with
  | NMemDead => exact nlive_all ge sp b i
  | NMem stk gl =>
      cases hmatch with
      | pmatch_gl id hb =>
          have hs : Genv.find_symbol ge id = some b := (hge.1 id b).2 hb
          cases hg : PTree.get id gl with
          | none =>
              unfold nmem_add
              simp only
              rw [hg]
              apply nlive.intro
              · intro hbs
                subst b
                simp_all
              · intro id' iv hs' hget
                have hid : id' = id := ge.genv_vars_inj hs' hs
                subst id'
                rw [hg] at hget
                contradiction
          | some iv =>
              unfold nmem_add
              simp only
              rw [hg]
              apply nlive.intro
              · intro hbs
                subst b
                simp_all
              · intro id' iv' hs' hget hin
                have hid : id' = id := ge.genv_vars_inj hs' hs
                subst id'
                rw [PTree.gss] at hget
                injection hget with hiv
                subst iv'
                rw [ISet.In_remove] at hin
                exact hin.1 hrange
      | pmatch_glo id hb =>
          have hs : Genv.find_symbol ge id = some b := (hge.1 id b).2 hb
          apply nlive.intro
          · intro hbs
            subst b
            simp_all
          · intro id' iv hs' hget
            have hid : id' = id := ge.genv_vars_inj hs' hs
            subst id'
            rw [PTree.grs] at hget
            contradiction
      | pmatch_glob _ _ => exact nlive_all ge sp b i
      | pmatch_stk hb =>
          apply nlive.intro
          · intro _ hin
            rw [ISet.In_remove] at hin
            exact hin.1 hrange
          · intro id iv hs hget
            have hglob : bc b = .BCglob id := (hge.1 id b).1 hs
            simp_all
      | pmatch_stack hb =>
          apply nlive.intro
          · intro _
            exact ISet.In_empty i
          · intro id iv hs hget
            have hglob : bc b = .BCglob id := (hge.1 id b).1 hs
            simp_all
      | pmatch_nonstack _ _ => exact nlive_all ge sp b i
      | pmatch_top _ => exact nlive_all ge sp b i

/-- `NeedDomain.incl_nmem_add`. -/
theorem incl_nmem_add {nm : nmem} {b : Block} {i : Int} (p : aptr) (sz : Int)
    (h : nlive ge sp nm b i) : nlive ge sp (nmem_add nm p sz) b i := by
  cases h with
  | @intro stk gl _ _ hstk hgl =>
      cases p with
      | Pbot | Glob | Nonstack | Ptop => exact nlive_all ge sp b i
      | Gl id ofs =>
          cases hg : PTree.get id gl with
          | none =>
              unfold nmem_add
              simp only [hg]
              exact nlive.intro hstk hgl
          | some iv =>
              unfold nmem_add
              simp only [hg]
              apply nlive.intro hstk
              intro id' iv' hs hget hin
              rw [PTree.gsspec] at hget
              by_cases hid : id' = id
              · rw [if_pos hid] at hget
                injection hget with hiv
                subst id' iv'
                rw [ISet.In_remove] at hin
                exact hgl id iv hs hg hin.2
              · rw [if_neg hid] at hget
                exact hgl id' iv' hs hget hin
      | Glo id =>
          unfold nmem_add
          simp only
          apply nlive.intro hstk
          intro id' iv hs hget hin
          rw [PTree.grspec] at hget
          by_cases hid : id' = id
          · rw [if_pos hid] at hget
            contradiction
          · rw [if_neg hid] at hget
            exact hgl id' iv hs hget hin
      | Stk ofs =>
          unfold nmem_add
          simp only
          apply nlive.intro
          · intro hbs hin
            rw [ISet.In_remove] at hin
            exact hstk hbs hin.2
          · exact hgl
      | Stack =>
          unfold nmem_add
          simp only
          apply nlive.intro
          · intro _
            exact ISet.In_empty i
          · exact hgl

/-- `NeedDomain.nmem_remove`. -/
def nmem_remove (nm : nmem) (p : aptr) (sz : Int) : nmem :=
  match nm with
  | .NMemDead => .NMemDead
  | .NMem stk gl =>
      match p with
      | .Gl id ofs =>
          let iv' := match PTree.get id gl with
            | some iv => ISet.add (POfs.unsigned ofs) (POfs.unsigned ofs + sz) iv
            | none => ISet.interval (POfs.unsigned ofs) (POfs.unsigned ofs + sz)
          .NMem stk (PTree.set id iv' gl)
      | .Stk ofs => .NMem
          (ISet.add (POfs.unsigned ofs) (POfs.unsigned ofs + sz) stk) gl
      | _ => .NMem stk gl

/-- `NeedDomain.nlive_remove`. -/
theorem nlive_remove {bc : block_classification} {b : Block} {ofs : Ptrofs}
    {p : aptr} {nm : nmem} {sz : Int} {b' : Block} {i : Int}
    (hge : genv_match bc ge) (hsp : bc sp = .BCstack)
    (hmatch : pmatch bc b ofs p) (hlive : nlive ge sp nm b' i)
    (hout : b' ≠ b ∨ i < POfs.unsigned ofs ∨ POfs.unsigned ofs + sz ≤ i) :
    nlive ge sp (nmem_remove nm p sz) b' i := by
  cases hlive with
  | @intro stk gl _ _ hstk hgl =>
      cases hmatch with
      | pmatch_gl id hb =>
          have hs : Genv.find_symbol ge id = some b := (hge.1 id b).2 hb
          cases hg : PTree.get id gl with
          | none =>
              unfold nmem_remove
              simp only [hg]
              apply nlive.intro hstk
              intro id' iv hs' hget hin
              rw [PTree.gsspec] at hget
              by_cases hid : id' = id
              · rw [if_pos hid] at hget
                injection hget with hiv
                subst id' iv
                rw [ISet.In_interval] at hin
                have hbb' : b = b' := by simpa [hs] using hs'
                have hb' : b' = b := hbb'.symm
                rcases hout with hne | hlo | hhi
                · exact hne hb'
                · omega
                · omega
              · rw [if_neg hid] at hget
                exact hgl id' iv hs' hget hin
          | some old =>
              unfold nmem_remove
              simp only [hg]
              apply nlive.intro hstk
              intro id' iv hs' hget hin
              rw [PTree.gsspec] at hget
              by_cases hid : id' = id
              · rw [if_pos hid] at hget
                injection hget with hiv
                subst id' iv
                rw [ISet.In_add] at hin
                rcases hin with hin | hin
                · have hbb' : b = b' := by simpa [hs] using hs'
                  have hb' : b' = b := hbb'.symm
                  rcases hout with hne | hlo | hhi
                  · exact hne hb'
                  · omega
                  · omega
                · exact hgl id old hs' hg hin
              · rw [if_neg hid] at hget
                exact hgl id' iv hs' hget hin
      | pmatch_stk hb =>
          unfold nmem_remove
          simp only
          apply nlive.intro
          · intro hbsp hin
            rw [ISet.In_add] at hin
            rcases hin with hin | hin
            · have hbb' : b' = b := by
                exact bc.bc_stack b' b (hbsp ▸ hsp) hb
              rcases hout with hne | hlo | hhi
              · exact hne hbb'
              · omega
              · omega
            · exact hstk hbsp hin
          · exact hgl
      | pmatch_glo _ _ =>
          unfold nmem_remove
          simp only
          exact nlive.intro hstk hgl
      | pmatch_glob _ _ =>
          unfold nmem_remove
          simp only
          exact nlive.intro hstk hgl
      | pmatch_stack _ =>
          unfold nmem_remove
          simp only
          exact nlive.intro hstk hgl
      | pmatch_nonstack _ _ =>
          unfold nmem_remove
          simp only
          exact nlive.intro hstk hgl
      | pmatch_top _ =>
          unfold nmem_remove
          simp only
          exact nlive.intro hstk hgl

/-- `NeedDomain.nmem_contains`. -/
def nmem_contains (nm : nmem) (p : aptr) (sz : Int) : Bool :=
  match nm with
  | .NMemDead => false
  | .NMem stk gl =>
      match p with
      | .Gl id ofs =>
          match PTree.get id gl with
          | some iv => !(ISet.contains (POfs.unsigned ofs)
              (POfs.unsigned ofs + sz) iv)
          | none => true
      | .Stk ofs => !(ISet.contains (POfs.unsigned ofs)
          (POfs.unsigned ofs + sz) stk)
      | _ => true

/-- `NeedDomain.nlive_contains`. -/
theorem nlive_contains {bc : block_classification} {b : Block} {ofs : Ptrofs}
    {p : aptr} {nm : nmem} {sz i : Int}
    (hge : genv_match bc ge) (hsp : bc sp = .BCstack)
    (hmatch : pmatch bc b ofs p) (hc : nmem_contains nm p sz = false)
    (hrange : POfs.unsigned ofs ≤ i ∧ i < POfs.unsigned ofs + sz) :
    ¬ nlive ge sp nm b i := by
  intro hlive
  cases hlive with
  | @intro stk gl _ _ hstk hgl =>
      cases hmatch with
      | pmatch_gl id hb =>
          have hs : Genv.find_symbol ge id = some b := (hge.1 id b).2 hb
          unfold nmem_contains at hc
          simp only at hc
          cases hg : PTree.get id gl with
          | none => simp [hg] at hc
          | some iv =>
              rw [hg] at hc
              have hci : ISet.contains (POfs.unsigned ofs)
                  (POfs.unsigned ofs + sz) iv = true := by
                cases hh : ISet.contains (POfs.unsigned ofs)
                    (POfs.unsigned ofs + sz) iv <;> simp [hh] at hc ⊢
              exact hgl id iv hs hg ((ISet.contains_spec _ _ _).mp hci i hrange)
      | pmatch_stk hb =>
          unfold nmem_contains at hc
          simp only at hc
          have hci : ISet.contains (POfs.unsigned ofs)
              (POfs.unsigned ofs + sz) stk = true := by
            cases hh : ISet.contains (POfs.unsigned ofs)
                (POfs.unsigned ofs + sz) stk <;> simp [hh] at hc ⊢
          have hbs : b = sp := bc.bc_stack b sp hb hsp
          exact hstk hbs ((ISet.contains_spec _ _ _).mp hci i hrange)
      | pmatch_glo _ _ => simp [nmem_contains] at hc
      | pmatch_glob _ _ => simp [nmem_contains] at hc
      | pmatch_stack _ => simp [nmem_contains] at hc
      | pmatch_nonstack _ _ => simp [nmem_contains] at hc
      | pmatch_top _ => simp [nmem_contains] at hc

/-- `NeedDomain.nmem_dead_stack`. -/
def nmem_dead_stack (sz : Int) : nmem :=
  .NMem (ISet.interval 0 sz) (PTree.empty ISet.T)

/-- `NeedDomain.nlive_dead_stack`. -/
theorem nlive_dead_stack (sz : Int) {b : Block} {i : Int}
    (h : b ≠ sp ∨ ¬ (0 ≤ i ∧ i < sz)) :
    nlive ge sp (nmem_dead_stack sz) b i := by
  apply nlive.intro
  · intro hbs hin
    rw [ISet.In_interval] at hin
    rcases h with hne | hout
    · exact hne hbs
    · exact hout hin
  · intro id iv hs hget
    simp [PTree.empty] at hget

private def nmem_gl_lub : Option ISet.T → Option ISet.T → Option ISet.T
  | some iv₁, some iv₂ => some (ISet.inter iv₁ iv₂)
  | _, _ => none

/-- `NeedDomain.nmem_lub`. -/
def nmem_lub : nmem → nmem → nmem
  | .NMemDead, nm => nm
  | nm, .NMemDead => nm
  | .NMem stk₁ gl₁, .NMem stk₂ gl₂ =>
      .NMem (ISet.inter stk₁ stk₂) (PTree.combine nmem_gl_lub gl₁ gl₂)

/-- `NeedDomain.nlive_lub_l`. -/
theorem nlive_lub_l {nm₁ nm₂ : nmem} {b : Block} {i : Int}
    (h : nlive ge sp nm₁ b i) : nlive ge sp (nmem_lub nm₁ nm₂) b i := by
  cases h with
  | @intro stk₁ gl₁ _ _ hstk hgl =>
      cases nm₂ with
      | NMemDead => exact nlive.intro hstk hgl
      | NMem stk₂ gl₂ =>
          apply nlive.intro
          · intro hbs hin
            rw [ISet.In_inter] at hin
            exact hstk hbs hin.1
          · intro id iv hs hget hin
            rw [PTree.gcombine nmem_gl_lub rfl] at hget
            cases hg₁ : PTree.get id gl₁ with
            | none =>
                cases hg₂ : PTree.get id gl₂ <;>
                  simp [hg₁, hg₂, nmem_gl_lub] at hget
            | some iv₁ =>
                cases hg₂ : PTree.get id gl₂ with
                | none => simp [hg₁, hg₂, nmem_gl_lub] at hget
                | some iv₂ =>
                    rw [hg₁, hg₂] at hget
                    simp only [nmem_gl_lub, Option.some.injEq] at hget
                    subst iv
                    rw [ISet.In_inter] at hin
                    exact hgl id iv₁ hs hg₁ hin.1

/-- `NeedDomain.nlive_lub_r`. -/
theorem nlive_lub_r {nm₁ nm₂ : nmem} {b : Block} {i : Int}
    (h : nlive ge sp nm₂ b i) : nlive ge sp (nmem_lub nm₁ nm₂) b i := by
  cases h with
  | @intro stk₂ gl₂ _ _ hstk hgl =>
      cases nm₁ with
      | NMemDead => exact nlive.intro hstk hgl
      | NMem stk₁ gl₁ =>
          apply nlive.intro
          · intro hbs hin
            rw [ISet.In_inter] at hin
            exact hstk hbs hin.2
          · intro id iv hs hget hin
            rw [PTree.gcombine nmem_gl_lub rfl] at hget
            cases hg₁ : PTree.get id gl₁ with
            | none =>
                cases hg₂ : PTree.get id gl₂ <;>
                  simp [hg₁, hg₂, nmem_gl_lub] at hget
            | some iv₁ =>
                cases hg₂ : PTree.get id gl₂ with
                | none => simp [hg₁, hg₂, nmem_gl_lub] at hget
                | some iv₂ =>
                    rw [hg₁, hg₂] at hget
                    simp only [nmem_gl_lub, Option.some.injEq] at hget
                    subst iv
                    rw [ISet.In_inter] at hin
                    exact hgl id iv₂ hs hg₂ hin.2

/-- `NeedDomain.nmem_beq`. -/
def nmem_beq : nmem → nmem → Bool
  | .NMemDead, .NMemDead => true
  | .NMem stk₁ gl₁, .NMem stk₂ gl₂ =>
      ISet.beq stk₁ stk₂ && PTree.beq ISet.beq gl₁ gl₂
  | _, _ => false

/-- `NeedDomain.nmem_beq_sound`. -/
theorem nmem_beq_sound {nm₁ nm₂ : nmem} {b : Block} {ofs : Int}
    (hbeq : nmem_beq nm₁ nm₂ = true) :
    nlive ge sp nm₁ b ofs ↔ nlive ge sp nm₂ b ofs := by
  cases nm₁ with
  | NMemDead =>
      cases nm₂ with
      | NMemDead => constructor <;> intro h <;> cases h
      | NMem _ _ => simp [nmem_beq] at hbeq
  | NMem stk₁ gl₁ =>
      cases nm₂ with
      | NMemDead => simp [nmem_beq] at hbeq
      | NMem stk₂ gl₂ =>
          simp only [nmem_beq, Bool.and_eq_true] at hbeq
          obtain ⟨hstkEq, hglEq⟩ := hbeq
          have hstk := (ISet.beq_spec stk₁ stk₂).mp hstkEq
          have hgl := (PTree.beq_correct ISet.beq gl₁ gl₂).mp hglEq
          constructor
          · intro hl
            cases hl with
            | intro hs hg =>
                apply nlive.intro
                · intro hbs hin
                  exact hs hbs ((hstk ofs).mpr hin)
                · intro id iv₂ hsym hget₂ hin₂
                  have hid := hgl id
                  cases hget₁ : PTree.get id gl₁ with
                  | none => rw [hget₁, hget₂] at hid; contradiction
                  | some iv₁ =>
                      rw [hget₁, hget₂] at hid
                      have hiv := (ISet.beq_spec iv₁ iv₂).mp hid
                      exact hg id iv₁ hsym hget₁ ((hiv ofs).mpr hin₂)
          · intro hl
            cases hl with
            | intro hs hg =>
                apply nlive.intro
                · intro hbs hin
                  exact hs hbs ((hstk ofs).mp hin)
                · intro id iv₁ hsym hget₁ hin₁
                  have hid := hgl id
                  cases hget₂ : PTree.get id gl₂ with
                  | none => rw [hget₁, hget₂] at hid; contradiction
                  | some iv₂ =>
                      rw [hget₁, hget₂] at hid
                      have hiv := (ISet.beq_spec iv₁ iv₂).mp hid
                      exact hg id iv₂ hsym hget₂ ((hiv ofs).mp hin₁)

end Locations

/-! ### Product lattice for backward dataflow -/

namespace NA

abbrev t := nenv × nmem

def eq (x y : t) : Prop :=
  NE.eq x.1 y.1 ∧
    ∀ (ge : RTL.genv) (sp b : Block) (ofs : Int),
      nlive ge sp x.2 b ofs ↔ nlive ge sp y.2 b ofs

def beq (x y : t) : Bool := NE.beq x.1 y.1 && nmem_beq x.2 y.2

def ge (x y : t) : Prop :=
  NE.ge x.1 y.1 ∧
    ∀ (genv : RTL.genv) (sp b : Block) (ofs : Int),
      nlive genv sp y.2 b ofs → nlive genv sp x.2 b ofs

def bot : t := (NE.bot, .NMemDead)

def lub (x y : t) : t := (NE.lub x.1 y.1, nmem_lub x.2 y.2)

theorem eq_refl (x : t) : eq x x := by
  constructor
  · exact SemiLattice.eq_refl _
  · intros
    rfl

theorem eq_sym {x y : t} (h : eq x y) : eq y x := by
  constructor
  · exact SemiLattice.eq_sym _ _ h.1
  · intro genv sp b ofs
    exact (h.2 genv sp b ofs).symm

theorem eq_trans {x y z : t} (hxy : eq x y) (hyz : eq y z) : eq x z := by
  constructor
  · exact SemiLattice.eq_trans _ _ _ hxy.1 hyz.1
  · intro genv sp b ofs
    exact (hxy.2 genv sp b ofs).trans (hyz.2 genv sp b ofs)

theorem beq_correct {x y : t} (h : beq x y = true) : eq x y := by
  simp only [beq, Bool.and_eq_true] at h
  constructor
  · exact SemiLattice.beq_correct _ _ h.1
  · intro genv sp b ofs
    exact nmem_beq_sound genv sp h.2

theorem ge_refl {x y : t} (h : eq x y) : ge x y := by
  constructor
  · exact SemiLattice.ge_refl _ _ h.1
  · intro genv sp b ofs hl
    exact (h.2 genv sp b ofs).mpr hl

theorem ge_trans {x y z : t} (hxy : ge x y) (hyz : ge y z) : ge x z := by
  constructor
  · exact SemiLattice.ge_trans _ _ _ hxy.1 hyz.1
  · intro genv sp b ofs hl
    exact hxy.2 genv sp b ofs (hyz.2 genv sp b ofs hl)

theorem ge_bot (x : t) : ge x bot := by
  constructor
  · exact SemiLattice.ge_bot _
  · intro genv sp b ofs hl
    cases hl

theorem ge_lub_left (x y : t) : ge (lub x y) x := by
  constructor
  · exact SemiLattice.ge_lub_left _ _
  · intro genv sp b ofs hl
    exact nlive_lub_l genv sp hl

theorem ge_lub_right (x y : t) : ge (lub x y) y := by
  constructor
  · exact SemiLattice.ge_lub_right _ _
  · intro genv sp b ofs hl
    exact nlive_lub_r genv sp hl

instance instSemiLattice : SemiLattice t where
  eq := eq
  eq_refl := eq_refl
  eq_sym _ _ := eq_sym
  eq_trans _ _ _ := eq_trans
  beq := beq
  beq_correct _ _ := beq_correct
  ge := ge
  ge_refl _ _ := ge_refl
  ge_trans _ _ _ := ge_trans
  bot := bot
  ge_bot := ge_bot
  lub := lub
  ge_lub_left := ge_lub_left
  ge_lub_right := ge_lub_right

end NA

end NeedDomain
end LCC
