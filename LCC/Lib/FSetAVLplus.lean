/-
  LCC — Lean C Compiler
  Port of CompCert `lib/FSetAVLplus.v`.

  CompCert extends Coq's AVL finite-set functor with interval operations.
  Lean's `Std.TreeSet` supplies the same balanced-search-tree foundation;
  this module gives it a CompCert-shaped, generic API and proves the public
  interval specifications.  The interval functions below use the standard
  tree traversal operations.  Their semantics are therefore independent of
  the monotonicity hypotheses needed by CompCert's pruning implementation.
-/
import LCC.Lib.Ordered
import Std.Data.TreeSet.Lemmas

namespace LCC
namespace FSetAVLplus

universe u v

/-! ## Comparator laws supplied by `OrderedType` -/

variable {A : Type u} [O : OrderedType A]

private theorem compare_self (x : A) : O.compare x x = .eq := by
  cases h : O.compare x x with
  | lt => exact (O.lt_not_eq (O.compare_lt h) rfl).elim
  | eq => rfl
  | gt => exact (O.lt_not_eq (O.compare_gt h) rfl).elim

private theorem compare_swap {x y : A} :
    O.compare x y = (O.compare y x).swap := by
  cases hxy : O.compare x y with
  | lt =>
      have hlt : O.lt x y := O.compare_lt hxy
      cases hyx : O.compare y x with
      | lt =>
          exact (O.lt_not_eq (O.lt_trans hlt (O.compare_lt hyx)) rfl).elim
      | eq =>
          exact (O.lt_not_eq hlt (O.compare_eq hyx).symm).elim
      | gt => simp
  | eq =>
      have heq : x = y := O.compare_eq hxy
      subst y
      simp [compare_self]
  | gt =>
      have hlt : O.lt y x := O.compare_gt hxy
      cases hyx : O.compare y x with
      | lt => simp
      | eq =>
          exact (O.lt_not_eq hlt (O.compare_eq hyx)).elim
      | gt =>
          exact (O.lt_not_eq (O.lt_trans hlt (O.compare_gt hyx)) rfl).elim

private theorem rel_of_isLE {x y : A} (h : (O.compare x y).isLE) :
    x = y ∨ O.lt x y := by
  cases hc : O.compare x y with
  | lt => exact Or.inr (O.compare_lt hc)
  | eq => exact Or.inl (O.compare_eq hc)
  | gt => simp [hc] at h

private theorem isLE_of_rel {x y : A} (h : x = y ∨ O.lt x y) :
    (O.compare x y).isLE := by
  rcases h with rfl | hlt
  · simp [compare_self]
  · cases hc : O.compare x y with
    | lt => simp
    | eq => simp
    | gt =>
        exact (O.lt_not_eq (O.lt_trans hlt (O.compare_gt hc)) rfl).elim

/-- The comparison packaged by LCC's `OrderedType` satisfies the comparator
    laws required by `Std.TreeSet`. -/
instance instTransCmpOrderedType : Std.TransCmp O.compare where
  eq_swap := compare_swap
  isLE_trans {a b c} hab hbc := by
    apply isLE_of_rel
    rcases rel_of_isLE hab with rfl | hab
    · exact rel_of_isLE hbc
    · rcases rel_of_isLE hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr (O.lt_trans hab hbc)

/-- Comparator equality is Leibniz equality for LCC ordered types. -/
instance instLawfulEqCmpOrderedType : Std.LawfulEqCmp O.compare where
  compare_self := fun {a} => compare_self a
  eq_of_compare := O.compare_eq

/-! ## Generic finite sets -/

/-- Element type alias, mirroring `FSetInterface.WS.elt`. -/
abbrev elt (A : Type u) := A

/-- A finite set backed by Lean's size-balanced `Std.TreeSet`. -/
abbrev t (A : Type u) [OrderedType A] :=
  Std.TreeSet A (OrderedType.compare : A → A → Ordering)

/-- Propositional membership (`FSetInterface.WS.In`). -/
def In (x : A) (s : t A) : Prop := x ∈ s

/-- Extensional equality (`FSetInterface.WS.Equal`). -/
def Equal (s₁ s₂ : t A) : Prop := ∀ x, In x s₁ ↔ In x s₂

/-- Set inclusion (`FSetInterface.WS.Subset`). -/
def Subset (s₁ s₂ : t A) : Prop := ∀ {x : A}, In x s₁ → In x s₂

/-- The empty-set predicate (`FSetInterface.WS.Empty`). -/
def Empty (s : t A) : Prop := ∀ {x : A}, ¬ In x s

/-- Empty finite set. -/
def empty : t A := ∅

/-- Boolean emptiness test. -/
def is_empty (s : t A) : Bool := s.isEmpty

/-- Boolean membership test. -/
def mem (x : A) (s : t A) : Bool := s.contains x

/-- Add one element. -/
def add (x : A) (s : t A) : t A := s.insert x

/-- Remove one element. -/
def remove (x : A) (s : t A) : t A := s.erase x

/-- Singleton set. -/
def singleton (x : A) : t A := (empty : t A).insert x

/-- Set union. -/
def union (s₁ s₂ : t A) : t A := s₁.union s₂

/-- Set intersection. -/
def inter (s₁ s₂ : t A) : t A := s₁.inter s₂

/-- Set difference. -/
def diff (s₁ s₂ : t A) : t A := s₁.diff s₂

/-- Boolean extensional equality. -/
def equal (s₁ s₂ : t A) : Bool := s₁ == s₂

/-- Boolean inclusion. -/
def subset (s₁ s₂ : t A) : Bool :=
  s₁.toList.all fun x => s₂.contains x

/-- Sorted enumeration of a finite set. -/
def elements (s : t A) : List A := s.toList

/-- Number of elements. -/
def cardinal (s : t A) : Nat := s.size

/-- Predicate filtering. -/
def filter (p : A → Bool) (s : t A) : t A := s.filter p

/-- Boolean universal quantification. -/
def for_all (p : A → Bool) (s : t A) : Bool :=
  s.toList.all p

/-- Boolean existential quantification. -/
def exists_ (p : A → Bool) (s : t A) : Bool :=
  s.toList.any p

/-- Predicate partition. -/
def partition (p : A → Bool) (s : t A) : t A × t A :=
  (filter p s, filter (fun x => !p x) s)

/-- Select the least element, if any.  This is a valid implementation of
    the unspecified `FSetInterface.WS.choose`. -/
def choose (s : t A) : Option A := s.min?

/-- Least element of an ordered finite set. -/
def min_elt (s : t A) : Option A := s.min?

/-- Greatest element of an ordered finite set. -/
def max_elt (s : t A) : Option A := s.max?

/-- Left fold over the sorted enumeration. -/
def fold (f : A → α → α) (s : t A) (init : α) : α :=
  s.toList.foldl (fun acc x => f x acc) init

/-! ## Core finite-set specifications -/

@[simp] theorem mem_iff {x : A} {s : t A} : mem x s = true ↔ In x s := by
  rfl

@[simp] theorem in_empty (x : A) : ¬ In x (empty : t A) := by
  exact Std.TreeSet.not_mem_emptyc

@[simp] theorem in_add {x y : A} {s : t A} :
    In y (add x s) ↔ x = y ∨ In y s := by
  simp [In, add]

@[simp] theorem in_remove {x y : A} {s : t A} :
    In y (remove x s) ↔ x ≠ y ∧ In y s := by
  simp [In, remove]

@[simp] theorem in_singleton {x y : A} :
    In y (singleton x : t A) ↔ x = y := by
  change In y (add x empty) ↔ x = y
  rw [in_add]
  simp

@[simp] theorem in_union {x : A} {s₁ s₂ : t A} :
    In x (union s₁ s₂) ↔ In x s₁ ∨ In x s₂ := by
  simp [In, union]

@[simp] theorem in_inter {x : A} {s₁ s₂ : t A} :
    In x (inter s₁ s₂) ↔ In x s₁ ∧ In x s₂ := by
  simp [In, inter]

@[simp] theorem in_diff {x : A} {s₁ s₂ : t A} :
    In x (diff s₁ s₂) ↔ In x s₁ ∧ ¬ In x s₂ := by
  simp [In, diff]

@[simp] theorem in_elements {x : A} {s : t A} : x ∈ elements s ↔ In x s := by
  simp [elements, In]

@[simp] theorem in_filter {p : A → Bool} {x : A} {s : t A} :
    In x (filter p s) ↔ In x s ∧ p x = true := by
  constructor
  · intro h
    have hf := (Std.TreeSet.mem_filter (t := s) (f := p) (k := x)).mp h
    rcases hf with ⟨hx, hp⟩
    refine ⟨hx, ?_⟩
    simpa [Std.TreeSet.get_eq hx] using hp
  · rintro ⟨hx, hp⟩
    apply (Std.TreeSet.mem_filter (t := s) (f := p) (k := x)).mpr
    exact ⟨hx, by simpa [Std.TreeSet.get_eq hx] using hp⟩

/-! ### `FSetInterface.WS`-shaped laws -/

/-- Propositional universal quantification over a set. -/
def For_all (P : A → Prop) (s : t A) : Prop :=
  ∀ x, In x s → P x

/-- Propositional existential quantification over a set. -/
def Exists (P : A → Prop) (s : t A) : Prop :=
  ∃ x, In x s ∧ P x

/-- Compatibility with element equality, retained to match Coq's weak-set
    specifications.  It is automatic when equality is Leibniz equality. -/
def compat_bool (p : A → Bool) : Prop :=
  ∀ x y, x = y → p x = p y

/-- `FSetInterface.In_1`. -/
theorem In_1 {x y : A} {s : t A} (hxy : x = y) (hx : In x s) : In y s := by
  simpa [hxy] using hx

/-- `FSetInterface.eq_refl`. -/
theorem eq_refl (s : t A) : Equal s s := fun _ => Iff.rfl

/-- `FSetInterface.eq_sym`. -/
theorem eq_sym {s₁ s₂ : t A} (h : Equal s₁ s₂) : Equal s₂ s₁ :=
  fun x => (h x).symm

/-- `FSetInterface.eq_trans`. -/
theorem eq_trans {s₁ s₂ s₃ : t A}
    (h₁₂ : Equal s₁ s₂) (h₂₃ : Equal s₂ s₃) : Equal s₁ s₃ :=
  fun x => (h₁₂ x).trans (h₂₃ x)

/-- `FSetInterface.mem_1`. -/
theorem mem_1 {x : A} {s : t A} (h : In x s) : mem x s = true :=
  mem_iff.mpr h

/-- `FSetInterface.mem_2`. -/
theorem mem_2 {x : A} {s : t A} (h : mem x s = true) : In x s :=
  mem_iff.mp h

/-- `FSetInterface.equal_1`. -/
theorem equal_1 {s₁ s₂ : t A} (h : Equal s₁ s₂) : equal s₁ s₂ = true := by
  apply Std.TreeSet.Equiv.beq
  exact (Std.TreeSet.equiv_iff_forall_mem_iff).mpr h

/-- `FSetInterface.equal_2`. -/
theorem equal_2 {s₁ s₂ : t A} (h : equal s₁ s₂ = true) : Equal s₁ s₂ := by
  apply Std.TreeSet.equiv_iff_forall_mem_iff.mp
  exact Std.TreeSet.equiv_of_beq h

/-- Decidable extensional equality (`FSetInterface.eq_dec`). -/
def eq_dec (s₁ s₂ : t A) : Decidable (Equal s₁ s₂) :=
  if h : equal s₁ s₂ = true then .isTrue (equal_2 h)
  else .isFalse fun heq => h (equal_1 heq)

/-- `FSetInterface.subset_1`. -/
theorem subset_1 {s₁ s₂ : t A} (h : Subset s₁ s₂) :
    subset s₁ s₂ = true := by
  simp only [subset, List.all_eq_true]
  intro x hx
  exact mem_1 (h (in_elements.mp hx))

/-- `FSetInterface.subset_2`. -/
theorem subset_2 {s₁ s₂ : t A} (h : subset s₁ s₂ = true) :
    Subset s₁ s₂ := by
  simp only [subset, List.all_eq_true] at h
  intro x hx
  exact mem_2 (h x (in_elements.mpr hx))

/-- `FSetInterface.empty_1`. -/
theorem empty_1 : Empty (empty : t A) := fun {_} => in_empty _

/-- `FSetInterface.is_empty_1`. -/
theorem is_empty_1 {s : t A} (h : Empty s) : is_empty s = true := by
  apply Std.TreeSet.isEmpty_iff_forall_not_mem.mpr
  exact fun x => h

/-- `FSetInterface.is_empty_2`. -/
theorem is_empty_2 {s : t A} (h : is_empty s = true) : Empty s := by
  have hall := Std.TreeSet.isEmpty_iff_forall_not_mem.mp h
  exact fun {x} => hall x

/-- `FSetInterface.add_1`. -/
theorem add_1 {x y : A} {s : t A} (hxy : x = y) : In y (add x s) :=
  in_add.mpr (Or.inl hxy)

/-- `FSetInterface.add_2`. -/
theorem add_2 {x y : A} {s : t A} (hy : In y s) : In y (add x s) :=
  in_add.mpr (Or.inr hy)

/-- `FSetInterface.add_3`. -/
theorem add_3 {x y : A} {s : t A} (hne : x ≠ y)
    (hy : In y (add x s)) : In y s := by
  rcases in_add.mp hy with hxy | hy
  · exact (hne hxy).elim
  · exact hy

/-- `FSetInterface.remove_1`. -/
theorem remove_1 {x y : A} {s : t A} (hxy : x = y) :
    ¬ In y (remove x s) := by
  intro h
  exact (in_remove.mp h).1 hxy

/-- `FSetInterface.remove_2`. -/
theorem remove_2 {x y : A} {s : t A} (hne : x ≠ y) (hy : In y s) :
    In y (remove x s) := in_remove.mpr ⟨hne, hy⟩

/-- `FSetInterface.remove_3`. -/
theorem remove_3 {x y : A} {s : t A} (hy : In y (remove x s)) : In y s :=
  (in_remove.mp hy).2

/-- `FSetInterface.singleton_1`. -/
theorem singleton_1 {x y : A} (hy : In y (singleton x : t A)) : x = y :=
  in_singleton.mp hy

/-- `FSetInterface.singleton_2`. -/
theorem singleton_2 {x y : A} (hxy : x = y) : In y (singleton x : t A) :=
  in_singleton.mpr hxy

/-- `FSetInterface.union_1`. -/
theorem union_1 {x : A} {s₁ s₂ : t A} (h : In x (union s₁ s₂)) :
    In x s₁ ∨ In x s₂ := in_union.mp h

/-- `FSetInterface.union_2`. -/
theorem union_2 {x : A} {s₁ s₂ : t A} (h : In x s₁) :
    In x (union s₁ s₂) := in_union.mpr (Or.inl h)

/-- `FSetInterface.union_3`. -/
theorem union_3 {x : A} {s₁ s₂ : t A} (h : In x s₂) :
    In x (union s₁ s₂) := in_union.mpr (Or.inr h)

/-- `FSetInterface.inter_1`. -/
theorem inter_1 {x : A} {s₁ s₂ : t A} (h : In x (inter s₁ s₂)) :
    In x s₁ := (in_inter.mp h).1

/-- `FSetInterface.inter_2`. -/
theorem inter_2 {x : A} {s₁ s₂ : t A} (h : In x (inter s₁ s₂)) :
    In x s₂ := (in_inter.mp h).2

/-- `FSetInterface.inter_3`. -/
theorem inter_3 {x : A} {s₁ s₂ : t A} (h₁ : In x s₁) (h₂ : In x s₂) :
    In x (inter s₁ s₂) := in_inter.mpr ⟨h₁, h₂⟩

/-- `FSetInterface.diff_1`. -/
theorem diff_1 {x : A} {s₁ s₂ : t A} (h : In x (diff s₁ s₂)) :
    In x s₁ := (in_diff.mp h).1

/-- `FSetInterface.diff_2`. -/
theorem diff_2 {x : A} {s₁ s₂ : t A} (h : In x (diff s₁ s₂)) :
    ¬ In x s₂ := (in_diff.mp h).2

/-- `FSetInterface.diff_3`. -/
theorem diff_3 {x : A} {s₁ s₂ : t A} (h₁ : In x s₁) (h₂ : ¬ In x s₂) :
    In x (diff s₁ s₂) := in_diff.mpr ⟨h₁, h₂⟩

/-- `FSetInterface.fold_1`. -/
theorem fold_1 (f : A → α → α) (s : t A) (init : α) :
    fold f s init = (elements s).foldl (fun acc x => f x acc) init := rfl

/-- `FSetInterface.cardinal_1`. -/
theorem cardinal_1 (s : t A) : cardinal s = (elements s).length := by
  exact (Std.TreeSet.length_toList (t := s)).symm

/-- `FSetInterface.filter_1`. -/
theorem filter_1 {p : A → Bool} (_hcompat : compat_bool p)
    {x : A} {s : t A} (h : In x (filter p s)) : In x s :=
  (in_filter.mp h).1

/-- `FSetInterface.filter_2`. -/
theorem filter_2 {p : A → Bool} (_hcompat : compat_bool p)
    {x : A} {s : t A} (h : In x (filter p s)) : p x = true :=
  (in_filter.mp h).2

/-- `FSetInterface.filter_3`. -/
theorem filter_3 {p : A → Bool} (_hcompat : compat_bool p)
    {x : A} {s : t A} (hx : In x s) (hp : p x = true) : In x (filter p s) :=
  in_filter.mpr ⟨hx, hp⟩

/-- `FSetInterface.for_all_1`. -/
theorem for_all_1 {p : A → Bool} (_hcompat : compat_bool p) {s : t A}
    (h : For_all (fun x => p x = true) s) : for_all p s = true := by
  simp only [for_all, List.all_eq_true]
  intro x hx
  exact h x (in_elements.mp hx)

/-- `FSetInterface.for_all_2`. -/
theorem for_all_2 {p : A → Bool} (_hcompat : compat_bool p) {s : t A}
    (h : for_all p s = true) : For_all (fun x => p x = true) s := by
  simp only [for_all, List.all_eq_true] at h
  intro x hx
  exact h x (in_elements.mpr hx)

/-- `FSetInterface.exists_1`. -/
theorem exists_1 {p : A → Bool} (_hcompat : compat_bool p) {s : t A}
    (h : Exists (fun x => p x = true) s) : exists_ p s = true := by
  obtain ⟨x, hx, hp⟩ := h
  simp only [exists_, List.any_eq_true]
  exact ⟨x, in_elements.mpr hx, hp⟩

/-- `FSetInterface.exists_2`. -/
theorem exists_2 {p : A → Bool} (_hcompat : compat_bool p) {s : t A}
    (h : exists_ p s = true) : Exists (fun x => p x = true) s := by
  simp only [exists_, List.any_eq_true] at h
  obtain ⟨x, hx, hp⟩ := h
  exact ⟨x, in_elements.mp hx, hp⟩

/-- `FSetInterface.partition_1`. -/
theorem partition_1 {p : A → Bool} (_hcompat : compat_bool p) (s : t A) :
    Equal (partition p s).1 (filter p s) := eq_refl _

/-- `FSetInterface.partition_2`. -/
theorem partition_2 {p : A → Bool} (_hcompat : compat_bool p) (s : t A) :
    Equal (partition p s).2 (filter (fun x => !p x) s) := eq_refl _

/-- `FSetInterface.elements_1`. -/
theorem elements_1 {x : A} {s : t A} (h : In x s) : x ∈ elements s :=
  in_elements.mpr h

/-- `FSetInterface.elements_2`. -/
theorem elements_2 {x : A} {s : t A} (h : x ∈ elements s) : In x s :=
  in_elements.mp h

/-- `FSetInterface.elements_3w`, specialized from `NoDupA Eq` to `List.Nodup`. -/
theorem elements_3w (s : t A) : (elements s).Nodup := by
  have h := Std.TreeSet.distinct_toList (t := s)
  exact h.imp fun hxy heq =>
    hxy (Std.LawfulEqCmp.compare_eq_iff_eq.mpr heq)

/-- Ordered-set strengthening of `elements_3w` (`FSetInterface.elements_3`). -/
theorem elements_3 (s : t A) : (elements s).Pairwise O.lt := by
  have h := Std.TreeSet.ordered_toList (t := s)
  exact h.imp fun hlt => O.compare_lt hlt

/-- `FSetInterface.choose_1`. -/
theorem choose_1 {s : t A} {x : A} (h : choose s = some x) : In x s := by
  exact (Std.TreeSet.min?_eq_some_iff_mem_and_forall.mp h).1

/-- `FSetInterface.choose_2`. -/
theorem choose_2 {s : t A} (h : choose s = none) : Empty s := by
  have he : s.isEmpty = true := Std.TreeSet.min?_eq_none_iff.mp h
  have hall := Std.TreeSet.isEmpty_iff_forall_not_mem.mp he
  exact fun {x} => hall x

/-- Ordered-set strengthening `FSetInterface.choose_3`. -/
theorem choose_3 {s₁ s₂ : t A} {x y : A}
    (h₁ : choose s₁ = some x) (h₂ : choose s₂ = some y)
    (heq : Equal s₁ s₂) : x = y := by
  have hequiv : Std.TreeSet.Equiv s₁ s₂ :=
    (Std.TreeSet.equiv_iff_forall_mem_iff).mpr heq
  have hm := Std.TreeSet.Equiv.min?_eq hequiv
  rw [show s₁.min? = some x from h₁,
    show s₂.min? = some y from h₂] at hm
  exact Option.some.inj hm

/-- `FSetInterface.min_elt_1`. -/
theorem min_elt_1 {s : t A} {x : A} (h : min_elt s = some x) : In x s :=
  (Std.TreeSet.min?_eq_some_iff_mem_and_forall.mp h).1

/-- `FSetInterface.min_elt_2`. -/
theorem min_elt_2 {s : t A} {x y : A} (hmin : min_elt s = some x)
    (hy : In y s) : ¬ O.lt y x := by
  have hle := (Std.TreeSet.min?_eq_some_iff_mem_and_forall.mp hmin).2 y hy
  intro hyx
  rcases rel_of_isLE hle with heq | hxy
  · exact O.lt_not_eq hyx heq.symm
  · exact O.lt_not_eq (O.lt_trans hyx hxy) rfl

/-- `FSetInterface.min_elt_3`. -/
theorem min_elt_3 {s : t A} (h : min_elt s = none) : Empty s :=
  choose_2 h

/-- `FSetInterface.max_elt_1`. -/
theorem max_elt_1 {s : t A} {x : A} (h : max_elt s = some x) : In x s :=
  (Std.TreeSet.max?_eq_some_iff_mem_and_forall.mp h).1

/-- `FSetInterface.max_elt_2`. -/
theorem max_elt_2 {s : t A} {x y : A} (hmax : max_elt s = some x)
    (hy : In y s) : ¬ O.lt x y := by
  have hle := (Std.TreeSet.max?_eq_some_iff_mem_and_forall.mp hmax).2 y hy
  intro hxy
  rcases rel_of_isLE hle with heq | hyx
  · exact O.lt_not_eq hxy heq.symm
  · exact O.lt_not_eq (O.lt_trans hxy hyx) rfl

/-- `FSetInterface.max_elt_3`. -/
theorem max_elt_3 {s : t A} (h : max_elt s = none) : Empty s := by
  have he : s.isEmpty = true := Std.TreeSet.max?_eq_none_iff.mp h
  have hall := Std.TreeSet.isEmpty_iff_forall_not_mem.mp he
  exact fun {x} => hall x

/-! ## Interval operations (`FSetAVLplus.v`) -/

/-- Whether some set element lies in the given interval. -/
def mem_between (aboveLowBound belowHighBound : A → Bool) (s : t A) : Bool :=
  s.toList.any fun x => aboveLowBound x && belowHighBound x

/-- Set elements lying in the given interval. -/
def elements_between (aboveLowBound belowHighBound : A → Bool)
    (s : t A) : t A :=
  filter (fun x => aboveLowBound x && belowHighBound x) s

/-- Whether all set elements in the interval satisfy `pred`. -/
def for_all_between (pred aboveLowBound belowHighBound : A → Bool)
    (s : t A) : Bool :=
  s.toList.all fun x => !(aboveLowBound x && belowHighBound x) || pred x

/-- Partition into the elements inside and outside the interval. -/
def partition_between (aboveLowBound belowHighBound : A → Bool)
    (s : t A) : t A × t A :=
  (filter (fun x => aboveLowBound x && belowHighBound x) s,
   filter (fun x => !aboveLowBound x || !belowHighBound x) s)

/-- `FSetAVLplus.mem_between_1`. -/
theorem mem_between_1 (aboveLowBound belowHighBound : A → Bool) (s : t A)
    (h : mem_between aboveLowBound belowHighBound s = true) :
    ∃ x, In x s ∧ aboveLowBound x = true ∧ belowHighBound x = true := by
  simp only [mem_between, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨x, hx, habove, hbelow⟩ := h
  exact ⟨x, in_elements.mp hx, habove, hbelow⟩

/-- `FSetAVLplus.mem_between_2`.  The monotonicity assumptions of the AVL
    pruning algorithm are unnecessary for this traversal-based definition. -/
theorem mem_between_2 (aboveLowBound belowHighBound : A → Bool)
    (_aboveMonotone : ∀ x₁ x₂, x₁ = x₂ ∨ O.lt x₁ x₂ →
      aboveLowBound x₁ = true → aboveLowBound x₂ = true)
    (_belowMonotone : ∀ x₁ x₂, x₁ = x₂ ∨ O.lt x₂ x₁ →
      belowHighBound x₁ = true → belowHighBound x₂ = true)
    (x : A) (s : t A) (hx : In x s)
    (habove : aboveLowBound x = true) (hbelow : belowHighBound x = true) :
    mem_between aboveLowBound belowHighBound s = true := by
  simp only [mem_between, List.any_eq_true, Bool.and_eq_true]
  exact ⟨x, in_elements.mpr hx, habove, hbelow⟩

/-- `FSetAVLplus.elements_between_iff`. -/
theorem elements_between_iff (aboveLowBound belowHighBound : A → Bool)
    (_aboveMonotone : ∀ x₁ x₂, x₁ = x₂ ∨ O.lt x₁ x₂ →
      aboveLowBound x₁ = true → aboveLowBound x₂ = true)
    (_belowMonotone : ∀ x₁ x₂, x₁ = x₂ ∨ O.lt x₂ x₁ →
      belowHighBound x₁ = true → belowHighBound x₂ = true)
    (x : A) (s : t A) :
    In x (elements_between aboveLowBound belowHighBound s) ↔
      In x s ∧ aboveLowBound x = true ∧ belowHighBound x = true := by
  simp [elements_between, in_filter, Bool.and_eq_true]

/-- `FSetAVLplus.for_all_between_iff`. -/
theorem for_all_between_iff (pred aboveLowBound belowHighBound : A → Bool)
    (_predCompat : ∀ x₁ x₂, x₁ = x₂ → pred x₁ = pred x₂)
    (_aboveMonotone : ∀ x₁ x₂, x₁ = x₂ ∨ O.lt x₁ x₂ →
      aboveLowBound x₁ = true → aboveLowBound x₂ = true)
    (_belowMonotone : ∀ x₁ x₂, x₁ = x₂ ∨ O.lt x₂ x₁ →
      belowHighBound x₁ = true → belowHighBound x₂ = true)
    (s : t A) :
    for_all_between pred aboveLowBound belowHighBound s = true ↔
      ∀ x, In x s → aboveLowBound x = true → belowHighBound x = true →
        pred x = true := by
  simp only [for_all_between, List.all_eq_true]
  constructor
  · intro h x hx habove hbelow
    have hp := h x (in_elements.mpr hx)
    simp [habove, hbelow] at hp
    exact hp
  · intro h x hx
    by_cases habove : aboveLowBound x = true
    · by_cases hbelow : belowHighBound x = true
      · simp [habove, hbelow, h x (in_elements.mp hx) habove hbelow]
      · have : belowHighBound x = false := by
          cases h : belowHighBound x <;> simp_all
        simp [habove, this]
    · have : aboveLowBound x = false := by
        cases h : aboveLowBound x <;> simp_all
      simp [this]

/-- `FSetAVLplus.partition_between_iff_1`. -/
theorem partition_between_iff_1
    (aboveLowBound belowHighBound : A → Bool)
    (_aboveMonotone : ∀ x₁ x₂, x₁ = x₂ ∨ O.lt x₁ x₂ →
      aboveLowBound x₁ = true → aboveLowBound x₂ = true)
    (_belowMonotone : ∀ x₁ x₂, x₁ = x₂ ∨ O.lt x₂ x₁ →
      belowHighBound x₁ = true → belowHighBound x₂ = true)
    (x : A) (s : t A) :
    In x (partition_between aboveLowBound belowHighBound s).1 ↔
      In x s ∧ aboveLowBound x = true ∧ belowHighBound x = true := by
  simp [partition_between, in_filter, Bool.and_eq_true]

/-- `FSetAVLplus.partition_between_iff_2`. -/
theorem partition_between_iff_2
    (aboveLowBound belowHighBound : A → Bool)
    (_aboveMonotone : ∀ x₁ x₂, x₁ = x₂ ∨ O.lt x₁ x₂ →
      aboveLowBound x₁ = true → aboveLowBound x₂ = true)
    (_belowMonotone : ∀ x₁ x₂, x₁ = x₂ ∨ O.lt x₂ x₁ →
      belowHighBound x₁ = true → belowHighBound x₂ = true)
    (x : A) (s : t A) :
    In x (partition_between aboveLowBound belowHighBound s).2 ↔
      In x s ∧
        (aboveLowBound x = false ∨ belowHighBound x = false) := by
  simp [partition_between, in_filter, Bool.or_eq_true]

end FSetAVLplus
end LCC
