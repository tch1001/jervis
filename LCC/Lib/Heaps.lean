/-
  LCC — Lean C Compiler
  Port of the client-visible part of CompCert `lib/Heaps.v`.

  CompCert implements `SplayHeapSet` with Okasaki's splay partitioning.
  This bounded port keeps the same abstract set API and its proved
  specifications, while using the simpler (unbalanced) binary-search-tree
  insertion below.  In particular, duplicate insertions are idempotent and
  `findMin`/`findMax` really select the least/greatest element.  The choice of
  balancing is unobservable to clients such as `Kildall.NodeSetForward` and
  `Kildall.NodeSetBackward`; the splay rotations can therefore be introduced
  later without changing their proofs or interfaces.
-/
import LCC.Lib.Ordered

namespace LCC

namespace SplayHeapSet

/-! ## Raw ordered heaps -/

namespace Raw

/-- The raw binary tree underlying an ordered heap set. -/
inductive heap (α : Type u) where
  | empty
  | node (left : heap α) (value : α) (right : heap α)

variable {α : Type u} [O : OrderedType α]

/-- Membership in a raw heap.  This is CompCert `SplayHeapSet.R.In`. -/
def mem (x : α) : heap α → Prop
  | .empty => False
  | .node l y r => mem x l ∨ x = y ∨ mem x r

/-- Every element of `h` is strictly below `x`. -/
def ltHeap (h : heap α) (x : α) : Prop :=
  ∀ y, mem y h → O.lt y x

/-- Every element of `h` is strictly above `x`. -/
def gtHeap (h : heap α) (x : α) : Prop :=
  ∀ y, mem y h → O.lt x y

/-- Binary-search-tree invariant. -/
def bst : heap α → Prop
  | .empty => True
  | .node l x r => bst l ∧ bst r ∧ ltHeap l x ∧ gtHeap r x

/-- Ordered insertion with duplicate elimination.  It has the same abstract
    behavior as CompCert's splaying `R.insert`. -/
def insert (x : α) : heap α → heap α
  | .empty => .node .empty x .empty
  | .node l y r =>
      match O.compare x y with
      | .lt => .node (insert x l) y r
      | .eq => .node l y r
      | .gt => .node l y (insert x r)

/-- Find the leftmost element. -/
def findMin : heap α → Option α
  | .empty => none
  | .node .empty x _ => some x
  | .node l _ _ => findMin l

/-- Remove the leftmost element. -/
def deleteMin : heap α → heap α
  | .empty => .empty
  | .node .empty _ r => r
  | .node l x r => .node (deleteMin l) x r

/-- Find the rightmost element. -/
def findMax : heap α → Option α
  | .empty => none
  | .node _ x .empty => some x
  | .node _ _ r => findMax r

/-- Remove the rightmost element. -/
def deleteMax : heap α → heap α
  | .empty => .empty
  | .node l _ .empty => l
  | .node l x r => .node l x (deleteMax r)

/-! ### Membership and invariant lemmas -/

/-- Raw membership characterization of insertion. -/
theorem mem_insert (x : α) (h : heap α) (y : α) :
    mem y (insert x h) ↔ y = x ∨ mem y h := by
  induction h with
  | empty => simp [insert, mem]
  | node l z r ihl ihr =>
    cases hc : O.compare x z with
    | lt =>
      simp only [insert, hc, mem, ihl]
      constructor
      · intro h
        rcases h with hy | hy | hy
        · rcases hy with hy | hy
          · exact Or.inl hy
          · exact Or.inr (Or.inl hy)
        · exact Or.inr (Or.inr (Or.inl hy))
        · exact Or.inr (Or.inr (Or.inr hy))
      · intro h
        rcases h with hy | hy | hy | hy
        · exact Or.inl (Or.inl hy)
        · exact Or.inl (Or.inr hy)
        · exact Or.inr (Or.inl hy)
        · exact Or.inr (Or.inr hy)
    | eq =>
      have hxz : x = z := O.compare_eq hc
      subst z
      simp only [insert, hc, mem]
      constructor
      · exact fun h => Or.inr h
      · intro h
        rcases h with hy | hy
        · exact Or.inr (Or.inl hy)
        · exact hy
    | gt =>
      simp only [insert, hc, mem, ihr]
      constructor
      · intro h
        rcases h with hy | hy | hy
        · exact Or.inr (Or.inl hy)
        · exact Or.inr (Or.inr (Or.inl hy))
        · rcases hy with hy | hy
          · exact Or.inl hy
          · exact Or.inr (Or.inr (Or.inr hy))
      · intro h
        rcases h with hy | hy | hy | hy
        · exact Or.inr (Or.inr (Or.inl hy))
        · exact Or.inl hy
        · exact Or.inr (Or.inl hy)
        · exact Or.inr (Or.inr (Or.inr hy))

omit O in
/-- Deleting the minimum never introduces an element. -/
theorem mem_deleteMin_subset (h : heap α) (y : α) :
    mem y (deleteMin h) → mem y h := by
  induction h with
  | empty => simp [deleteMin, mem]
  | node l x r ihl _ =>
    cases l with
    | empty =>
      simp only [deleteMin, mem]
      exact fun hr => Or.inr (Or.inr hr)
    | node ll lx lr =>
      simp only [deleteMin, mem]
      intro h
      rcases h with hl | hx | hr
      · exact Or.inl (ihl hl)
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hr)

omit O in
/-- Deleting the maximum never introduces an element. -/
theorem mem_deleteMax_subset (h : heap α) (y : α) :
    mem y (deleteMax h) → mem y h := by
  induction h with
  | empty => simp [deleteMax, mem]
  | node l x r _ ihr =>
    cases r with
    | empty =>
      simp only [deleteMax, mem]
      exact fun hl => Or.inl hl
    | node rl rx rr =>
      simp only [deleteMax, mem]
      intro h
      rcases h with hl | hx | hr
      · exact Or.inl hl
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (ihr hr))

omit O in
/-- `findMin` returns `none` exactly on the empty raw heap. -/
theorem findMin_none_iff (h : heap α) : findMin h = none ↔ h = .empty := by
  induction h with
  | empty => simp [findMin]
  | node l x r ihl _ =>
    cases l with
    | empty => simp [findMin]
    | node ll lx lr =>
      simp only [findMin]
      constructor
      · intro hf
        have he : heap.node ll lx lr = (.empty : heap α) := ihl.mp hf
        cases he
      · intro he
        cases he

omit O in
/-- `findMax` returns `none` exactly on the empty raw heap. -/
theorem findMax_none_iff (h : heap α) : findMax h = none ↔ h = .empty := by
  induction h with
  | empty => simp [findMax]
  | node l x r _ ihr =>
    cases r with
    | empty => simp [findMax]
    | node rl rx rr =>
      simp only [findMax]
      constructor
      · intro hf
        have he : heap.node rl rx rr = (.empty : heap α) := ihr.mp hf
        cases he
      · intro he
        cases he

omit O in
/-- A returned minimum belongs to the raw heap. -/
theorem findMin_mem {h : heap α} {x : α} (hf : findMin h = some x) : mem x h := by
  induction h with
  | empty => simp [findMin] at hf
  | node l y r ihl _ =>
    cases l with
    | empty =>
      simp only [findMin, Option.some.injEq] at hf
      exact Or.inr (Or.inl hf.symm)
    | node ll ly lr =>
      exact Or.inl (ihl hf)

omit O in
/-- A returned maximum belongs to the raw heap. -/
theorem findMax_mem {h : heap α} {x : α} (hf : findMax h = some x) : mem x h := by
  induction h with
  | empty => simp [findMax] at hf
  | node l y r _ ihr =>
    cases r with
    | empty =>
      simp only [findMax, Option.some.injEq] at hf
      exact Or.inr (Or.inl hf.symm)
    | node rl ry rr =>
      exact Or.inr (Or.inr (ihr hf))

omit O in
/-- Membership after deleting the minimum, CompCert `R.In_deleteMin`. -/
theorem mem_deleteMin {h : heap α} {x : α} (hf : findMin h = some x) (y : α) :
    mem y h ↔ y = x ∨ mem y (deleteMin h) := by
  induction h generalizing x with
  | empty => simp [findMin] at hf
  | node l z r ihl _ =>
    cases l with
    | empty =>
      simp only [findMin, Option.some.injEq] at hf
      subst x
      simp [mem, deleteMin]
    | node ll lz lr =>
      simp only [findMin] at hf
      simp only [deleteMin, mem]
      have ih := ihl hf
      constructor
      · intro h
        rcases h with hl | hz | hr
        · rcases ih.mp hl with hy | hy
          · exact Or.inl hy
          · exact Or.inr (Or.inl hy)
        · exact Or.inr (Or.inr (Or.inl hz))
        · exact Or.inr (Or.inr (Or.inr hr))
      · intro h
        rcases h with hy | hl | hz | hr
        · exact Or.inl (ih.mpr (Or.inl hy))
        · exact Or.inl (ih.mpr (Or.inr hl))
        · exact Or.inr (Or.inl hz)
        · exact Or.inr (Or.inr hr)

omit O in
/-- Membership after deleting the maximum, CompCert `R.In_deleteMax`. -/
theorem mem_deleteMax {h : heap α} {x : α} (hf : findMax h = some x) (y : α) :
    mem y h ↔ y = x ∨ mem y (deleteMax h) := by
  induction h generalizing x with
  | empty => simp [findMax] at hf
  | node l z r _ ihr =>
    cases r with
    | empty =>
      simp only [findMax, Option.some.injEq] at hf
      subst x
      simpa [mem, deleteMax] using
        (or_comm : mem y l ∨ y = z ↔ y = z ∨ mem y l)
    | node rl rz rr =>
      simp only [findMax] at hf
      simp only [deleteMax, mem]
      have ih := ihr hf
      constructor
      · intro h
        rcases h with hl | hz | hr
        · exact Or.inr (Or.inl hl)
        · exact Or.inr (Or.inr (Or.inl hz))
        · rcases ih.mp hr with hy | hy
          · exact Or.inl hy
          · exact Or.inr (Or.inr (Or.inr hy))
      · intro h
        rcases h with hy | hl | hz | hr
        · exact Or.inr (Or.inr (ih.mpr (Or.inl hy)))
        · exact Or.inl hl
        · exact Or.inr (Or.inl hz)
        · exact Or.inr (Or.inr (ih.mpr (Or.inr hr)))

/-- Insertion preserves the binary-search-tree invariant. -/
theorem insert_bst (x : α) (h : heap α) (hb : bst h) : bst (insert x h) := by
  induction h with
  | empty => simp [insert, bst, ltHeap, gtHeap, mem]
  | node l y r ihl ihr =>
    rcases hb with ⟨hbl, hbr, hlt, hgt⟩
    cases hc : O.compare x y with
    | lt =>
      have hxy : O.lt x y := O.compare_lt hc
      simp only [insert, hc, bst]
      refine ⟨ihl hbl, hbr, ?_, hgt⟩
      intro z hz
      rcases (mem_insert x l z).mp hz with rfl | hz
      · exact hxy
      · exact hlt z hz
    | eq =>
      simpa only [insert, hc, bst] using ⟨hbl, hbr, hlt, hgt⟩
    | gt =>
      have hyx : O.lt y x := O.compare_gt hc
      simp only [insert, hc, bst]
      refine ⟨hbl, ihr hbr, hlt, ?_⟩
      intro z hz
      rcases (mem_insert x r z).mp hz with rfl | hz
      · exact hyx
      · exact hgt z hz

/-- Deleting the minimum preserves the search-tree invariant. -/
theorem deleteMin_bst (h : heap α) (hb : bst h) : bst (deleteMin h) := by
  induction h with
  | empty => trivial
  | node l x r ihl _ =>
    rcases hb with ⟨hbl, hbr, hlt, hgt⟩
    cases l with
    | empty => exact hbr
    | node ll lx lr =>
      simp only [deleteMin, bst]
      refine ⟨ihl hbl, hbr, ?_, hgt⟩
      intro y hy
      exact hlt y (mem_deleteMin_subset _ _ hy)

/-- Deleting the maximum preserves the search-tree invariant. -/
theorem deleteMax_bst (h : heap α) (hb : bst h) : bst (deleteMax h) := by
  induction h with
  | empty => trivial
  | node l x r _ ihr =>
    rcases hb with ⟨hbl, hbr, hlt, hgt⟩
    cases r with
    | empty => exact hbl
    | node rl rx rr =>
      simp only [deleteMax, bst]
      refine ⟨hbl, ihr hbr, hlt, ?_⟩
      intro y hy
      exact hgt y (mem_deleteMax_subset _ _ hy)

/-- The leftmost element is least in a search tree. -/
theorem findMin_min {h : heap α} {x : α} (hf : findMin h = some x)
    (hb : bst h) (y : α) (hy : mem y h) : x = y ∨ O.lt x y := by
  induction h generalizing x y with
  | empty => simp [findMin] at hf
  | node l z r ihl _ =>
    rcases hb with ⟨hbl, hbr, hlt, hgt⟩
    cases l with
    | empty =>
      simp only [findMin, Option.some.injEq] at hf
      subst x
      rcases hy with hl | hy | hr
      · contradiction
      · exact Or.inl hy.symm
      · exact Or.inr (hgt y hr)
    | node ll lz lr =>
      have hxmin : mem x (.node ll lz lr) := findMin_mem hf
      have hxz : O.lt x z := hlt x hxmin
      rcases hy with hl | hy | hr
      · exact ihl hf hbl y hl
      · subst y
        exact Or.inr hxz
      · exact Or.inr (O.lt_trans hxz (hgt y hr))

/-- The rightmost element is greatest in a search tree. -/
theorem findMax_max {h : heap α} {x : α} (hf : findMax h = some x)
    (hb : bst h) (y : α) (hy : mem y h) : y = x ∨ O.lt y x := by
  induction h generalizing x y with
  | empty => simp [findMax] at hf
  | node l z r _ ihr =>
    rcases hb with ⟨hbl, hbr, hlt, hgt⟩
    cases r with
    | empty =>
      simp only [findMax, Option.some.injEq] at hf
      subst x
      rcases hy with hl | hy | hr
      · exact Or.inr (hlt y hl)
      · exact Or.inl hy
      · contradiction
    | node rl rz rr =>
      have hxmax : mem x (.node rl rz rr) := findMax_mem hf
      have hzx : O.lt z x := hgt x hxmax
      rcases hy with hl | hy | hr
      · exact Or.inr (O.lt_trans (hlt y hl) hzx)
      · subst y
        exact Or.inr hzx
      · exact ihr hf hbr y hr

end Raw

/-! ## Proof-carrying public heap sets -/

variable {α : Type u} [O : OrderedType α]

/-- CompCert `SplayHeapSet.t`: a raw heap satisfying the search-tree
    invariant. -/
def t (α : Type u) [OrderedType α] := { h : Raw.heap α // Raw.bst h }

/-- CompCert `SplayHeapSet.empty`. -/
def empty : t α := ⟨Raw.heap.empty, trivial⟩

/-- CompCert `SplayHeapSet.insert`. -/
def insert (x : α) (h : t α) : t α :=
  ⟨Raw.insert x h.1, Raw.insert_bst x h.1 h.2⟩

/-- CompCert `SplayHeapSet.findMin`. -/
def findMin (h : t α) : Option α := Raw.findMin h.1

/-- CompCert `SplayHeapSet.deleteMin`. -/
def deleteMin (h : t α) : t α :=
  ⟨Raw.deleteMin h.1, Raw.deleteMin_bst h.1 h.2⟩

/-- CompCert `SplayHeapSet.findMax`. -/
def findMax (h : t α) : Option α := Raw.findMax h.1

/-- CompCert `SplayHeapSet.deleteMax`. -/
def deleteMax (h : t α) : t α :=
  ⟨Raw.deleteMax h.1, Raw.deleteMax_bst h.1 h.2⟩

/-- CompCert `SplayHeapSet.In`. -/
def In (x : α) (h : t α) : Prop := Raw.mem x h.1

/-- CompCert `SplayHeapSet.In_empty`. -/
theorem In_empty (x : α) : ¬ In x (empty : t α) := by
  simp [In, empty, Raw.mem]

/-- CompCert `SplayHeapSet.In_insert`. -/
theorem In_insert (x : α) (h : t α) (y : α) :
    In y (insert x h) ↔ y = x ∨ In y h := by
  exact Raw.mem_insert x h.1 y

/-- CompCert `SplayHeapSet.findMin_empty`. -/
theorem findMin_empty (h : t α) (y : α) (hf : findMin h = none) : ¬ In y h := by
  have he : h.1 = .empty := (Raw.findMin_none_iff h.1).mp hf
  simp [In, he, Raw.mem]

/-- CompCert `SplayHeapSet.findMin_min`. -/
theorem findMin_min (h : t α) (x y : α) (hf : findMin h = some x)
    (hy : In y h) : x = y ∨ O.lt x y :=
  Raw.findMin_min hf h.2 y hy

/-- CompCert `SplayHeapSet.In_deleteMin`. -/
theorem In_deleteMin (h : t α) (x y : α) (hf : findMin h = some x) :
    In y h ↔ y = x ∨ In y (deleteMin h) :=
  Raw.mem_deleteMin hf y

/-- CompCert `SplayHeapSet.findMax_empty`. -/
theorem findMax_empty (h : t α) (y : α) (hf : findMax h = none) : ¬ In y h := by
  have he : h.1 = .empty := (Raw.findMax_none_iff h.1).mp hf
  simp [In, he, Raw.mem]

/-- CompCert `SplayHeapSet.findMax_max`. -/
theorem findMax_max (h : t α) (x y : α) (hf : findMax h = some x)
    (hy : In y h) : y = x ∨ O.lt y x :=
  Raw.findMax_max hf h.2 y hy

/-- CompCert `SplayHeapSet.In_deleteMax`. -/
theorem In_deleteMax (h : t α) (x y : α) (hf : findMax h = some x) :
    In y h ↔ y = x ∨ In y (deleteMax h) :=
  Raw.mem_deleteMax hf y

end SplayHeapSet

/-! ## Instantiation over CompCert positive numbers (`PHeap`) -/

namespace PHeap

abbrev t := SplayHeapSet.t Pos

def empty : t := SplayHeapSet.empty
def insert (x : Pos) (h : t) : t := SplayHeapSet.insert x h
def findMin (h : t) : Option Pos := SplayHeapSet.findMin h
def deleteMin (h : t) : t := SplayHeapSet.deleteMin h
def findMax (h : t) : Option Pos := SplayHeapSet.findMax h
def deleteMax (h : t) : t := SplayHeapSet.deleteMax h
def In (x : Pos) (h : t) : Prop := SplayHeapSet.In x h

theorem In_empty (x : Pos) : ¬ In x empty := SplayHeapSet.In_empty x

theorem In_insert (x : Pos) (h : t) (y : Pos) :
    In y (insert x h) ↔ y = x ∨ In y h :=
  SplayHeapSet.In_insert x h y

theorem findMin_empty (h : t) (y : Pos) (hf : findMin h = none) : ¬ In y h :=
  SplayHeapSet.findMin_empty h y hf

theorem findMin_min (h : t) (x y : Pos) (hf : findMin h = some x)
    (hy : In y h) : x = y ∨ Pos.lt x y :=
  SplayHeapSet.findMin_min h x y hf hy

theorem In_deleteMin (h : t) (x y : Pos) (hf : findMin h = some x) :
    In y h ↔ y = x ∨ In y (deleteMin h) :=
  SplayHeapSet.In_deleteMin h x y hf

theorem findMax_empty (h : t) (y : Pos) (hf : findMax h = none) : ¬ In y h :=
  SplayHeapSet.findMax_empty h y hf

theorem findMax_max (h : t) (x y : Pos) (hf : findMax h = some x)
    (hy : In y h) : y = x ∨ Pos.lt y x :=
  SplayHeapSet.findMax_max h x y hf hy

theorem In_deleteMax (h : t) (x y : Pos) (hf : findMax h = some x) :
    In y h ↔ y = x ∨ In y (deleteMax h) :=
  SplayHeapSet.In_deleteMax h x y hf

end PHeap

end LCC
