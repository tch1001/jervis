/-
  LCC — Lean C Compiler
  Port of CompCert `lib/Maps.v`: the `PTree` module —
  finite maps over positive keys, in the canonical binary-trie
  representation CompCert adopted in 2021 (Appel & Leroy, "Efficient
  Extensional Binary Tries"). Nonempty trees `tree'` make the
  representation canonical, which later gives extensionality
  (`extensionality: (∀ i, get i m = get i n) → m = n`) — crucial for
  proofs about optimization passes.

  Ported so far: representation, `empty`/`get`/`set`/`remove`, the
  "good variables" theorems (`gempty`, `gss`, `gso`, `gsspec`, `gNode`,
  `grs`, `gro`, `grspec`), the `Empty`/`Node` view (`not_trivially_empty`,
  `tree_ind`, `tree_cases`), extensionality (`tree'_not_empty`,
  `extensionality_empty`, `extensionality`, `gsident`, `set2`), boolean
  equality (`beq`, `beq_correct`), `prev`/`map`/`map1`/`map_filter1`/
  `filter1` with their `g*` lemmas, `combine` (`gcombine`,
  `combine_commut`), `elements` (`elements_correct`, `elements_complete`,
  `elements_keys_norepet`, `elements_extensional`, `elements_remove`),
  `fold`/`fold1` (`fold_spec`, `fold1_spec`), and the `PMap` module of
  total maps (`gi`, `gss`, `gso`, `gsspec`, `gsident`, `gmap`, `set2`).
  The canonical-elements relation and the indexed-map layer (`IndexedType`,
  `IMap`, `ZIndexed`, and `ZMap`) are ported as well.
-/
import LCC.Lib.Positive
import LCC.Lib.Coqlib

namespace LCC

namespace PTree

/-- Nonempty binary tries. Constructor `NodeXYZ`: bit `X` = has left
    subtree, `Y` = has value at this node, `Z` = has right subtree.
    Mirrors `PTree.tree'`. -/
inductive tree' (A : Type u) : Type u where
  | Node001 : tree' A → tree' A
  | Node010 : A → tree' A
  | Node011 : A → tree' A → tree' A
  | Node100 : tree' A → tree' A
  | Node101 : tree' A → tree' A → tree' A
  | Node110 : tree' A → A → tree' A
  | Node111 : tree' A → A → tree' A → tree' A
  deriving Repr, DecidableEq

/-- Possibly-empty tries. Mirrors `PTree.tree`. -/
inductive tree (A : Type u) : Type u where
  | Empty : tree A
  | Nodes : tree' A → tree A
  deriving Repr, DecidableEq

open tree' tree

/-- `PTree.t` — the type of tries. -/
abbrev t := tree

/-- `PTree.elt` — the type of keys. -/
abbrev elt := Pos

/-- `PTree.elt_eq` (Coq's `peq`): decidable equality on keys. -/
abbrev elt_eq : DecidableEq elt := inferInstance

/-- Smart constructor: build a trie from a possibly-empty left subtree,
    optional value, and possibly-empty right subtree. Mirrors `PTree.Node`. -/
def Node : tree A → Option A → tree A → tree A
  | .Empty,   none,   .Empty   => Empty
  | .Empty,   none,   .Nodes r => Nodes (Node001 r)
  | .Empty,   some x, .Empty   => Nodes (Node010 x)
  | .Empty,   some x, .Nodes r => Nodes (Node011 x r)
  | .Nodes l, none,   .Empty   => Nodes (Node100 l)
  | .Nodes l, none,   .Nodes r => Nodes (Node101 l r)
  | .Nodes l, some x, .Empty   => Nodes (Node110 l x)
  | .Nodes l, some x, .Nodes r => Nodes (Node111 l x r)

def empty (A : Type u) : t A := Empty

/-- Lookup in a nonempty trie. Mirrors `PTree.get'`. -/
def get' : Pos → tree' A → Option A
  | .xH,   Node001 _      => none
  | .xH,   Node010 x      => some x
  | .xH,   Node011 x _    => some x
  | .xH,   Node100 _      => none
  | .xH,   Node101 _ _    => none
  | .xH,   Node110 _ x    => some x
  | .xH,   Node111 _ x _  => some x
  | .xO _, Node001 _      => none
  | .xO _, Node010 _      => none
  | .xO _, Node011 _ _    => none
  | .xO q, Node100 m'     => get' q m'
  | .xO q, Node101 m' _   => get' q m'
  | .xO q, Node110 m' _   => get' q m'
  | .xO q, Node111 m' _ _ => get' q m'
  | .xI q, Node001 m'     => get' q m'
  | .xI _, Node010 _      => none
  | .xI q, Node011 _ m'   => get' q m'
  | .xI _, Node100 _      => none
  | .xI q, Node101 _ m'   => get' q m'
  | .xI _, Node110 _ _    => none
  | .xI q, Node111 _ _ m' => get' q m'

/-- Lookup. Mirrors `PTree.get`. -/
def get (p : Pos) : tree A → Option A
  | .Empty => none
  | .Nodes m' => get' p m'

/-- Singleton trie mapping `p` to `x`. Mirrors `PTree.set0`. -/
def set0 (x : A) : Pos → tree' A
  | .xH => Node010 x
  | .xO q => Node100 (set0 x q)
  | .xI q => Node001 (set0 x q)

/-- Insertion into a nonempty trie. Mirrors `PTree.set'`. -/
def set' (x : A) : Pos → tree' A → tree' A
  | .xH,   Node001 r      => Node011 x r
  | .xH,   Node010 _      => Node010 x
  | .xH,   Node011 _ r    => Node011 x r
  | .xH,   Node100 l      => Node110 l x
  | .xH,   Node101 l r    => Node111 l x r
  | .xH,   Node110 l _    => Node110 l x
  | .xH,   Node111 l _ r  => Node111 l x r
  | .xO q, Node001 r      => Node101 (set0 x q) r
  | .xO q, Node010 y      => Node110 (set0 x q) y
  | .xO q, Node011 y r    => Node111 (set0 x q) y r
  | .xO q, Node100 l      => Node100 (set' x q l)
  | .xO q, Node101 l r    => Node101 (set' x q l) r
  | .xO q, Node110 l y    => Node110 (set' x q l) y
  | .xO q, Node111 l y r  => Node111 (set' x q l) y r
  | .xI q, Node001 r      => Node001 (set' x q r)
  | .xI q, Node010 y      => Node011 y (set0 x q)
  | .xI q, Node011 y r    => Node011 y (set' x q r)
  | .xI q, Node100 l      => Node101 l (set0 x q)
  | .xI q, Node101 l r    => Node101 l (set' x q r)
  | .xI q, Node110 l y    => Node111 l y (set0 x q)
  | .xI q, Node111 l y r  => Node111 l y (set' x q r)

/-- Insertion. Mirrors `PTree.set`. -/
def set (p : Pos) (x : A) : tree A → tree A
  | .Empty => Nodes (set0 x p)
  | .Nodes m' => Nodes (set' x p m')

/-- Removal in a nonempty trie (result may be empty). Mirrors `PTree.rem'`.
    CompCert partially evaluates this into `remove'` for speed
    (`Eval cbv [rem' Node]`); we keep the readable version — revisit if
    profiling ever shows it matters. -/
def rem' : Pos → tree' A → tree A
  | .xH,   Node001 r      => Nodes (Node001 r)
  | .xH,   Node010 _      => Empty
  | .xH,   Node011 _ r    => Nodes (Node001 r)
  | .xH,   Node100 l      => Nodes (Node100 l)
  | .xH,   Node101 l r    => Nodes (Node101 l r)
  | .xH,   Node110 l _    => Nodes (Node100 l)
  | .xH,   Node111 l _ r  => Nodes (Node101 l r)
  | .xO _, Node001 r      => Nodes (Node001 r)
  | .xO _, Node010 y      => Nodes (Node010 y)
  | .xO _, Node011 y r    => Nodes (Node011 y r)
  | .xO q, Node100 l      => Node (rem' q l) none Empty
  | .xO q, Node101 l r    => Node (rem' q l) none (Nodes r)
  | .xO q, Node110 l y    => Node (rem' q l) (some y) Empty
  | .xO q, Node111 l y r  => Node (rem' q l) (some y) (Nodes r)
  | .xI q, Node001 r      => Node Empty none (rem' q r)
  | .xI _, Node010 y      => Nodes (Node010 y)
  | .xI q, Node011 y r    => Node Empty (some y) (rem' q r)
  | .xI _, Node100 l      => Nodes (Node100 l)
  | .xI q, Node101 l r    => Node (Nodes l) none (rem' q r)
  | .xI _, Node110 l y    => Nodes (Node110 l y)
  | .xI q, Node111 l y r  => Node (Nodes l) (some y) (rem' q r)

/-- Removal. Mirrors `PTree.remove`. -/
def remove (p : Pos) : tree A → tree A
  | .Empty => Empty
  | .Nodes m' => rem' p m'

/-! ## Good variable properties (`Maps.v` §"Good variable properties") -/

@[simp] theorem gempty (A : Type u) (i : Pos) : get i (empty A) = none := rfl

@[simp] theorem gEmpty (A : Type u) (i : Pos) :
    get i (tree.Empty : tree A) = none := rfl

/-- Unfolding lemma for `get` on nonempty tries (definitional). -/
@[simp] theorem gNodes (i : Pos) (m : tree' A) :
    get i (.Nodes m) = get' i m := rfl

theorem gss0 (p : Pos) (x : A) : get' p (set0 x p) = some x := by
  induction p <;> simp [set0, get', *]

theorem gso0 (p q : Pos) (x : A) (h : p ≠ q) : get' p (set0 x q) = none := by
  induction p generalizing q with
  | xH => cases q <;> simp_all [set0, get']
  | xO p ih => cases q with
    | xH => rfl
    | xO q => exact ih q (by simp_all)
    | xI q => rfl
  | xI p ih => cases q with
    | xH => rfl
    | xO q => rfl
    | xI q => exact ih q (by simp_all)

theorem gss (i : Pos) (x : A) (m : tree A) : get i (set i x m) = some x := by
  cases m with
  | Empty => exact gss0 i x
  | Nodes m =>
    show get' i (set' x i m) = some x
    induction i generalizing m <;> cases m <;> simp [set', get', gss0, *]

theorem gso (i j : Pos) (x : A) (m : tree A) (h : i ≠ j) :
    get i (set j x m) = get i m := by
  cases m with
  | Empty => exact gso0 i j x h
  | Nodes m =>
    show get' i (set' x j m) = get' i m
    induction i generalizing j m with
    | xH => cases j <;> cases m <;> simp_all [set', get']
    | xO i ih => cases j <;> cases m <;>
        simp_all [set', get', fun q => gso0 i q x]
    | xI i ih => cases j <;> cases m <;>
        simp_all [set', get', fun q => gso0 i q x]

theorem gsspec (i j : Pos) (x : A) (m : t A) :
    get i (set j x m) = if i = j then some x else get i m := by
  by_cases e : i = j
  · subst e; simp [gss]
  · simp [e, gso i j x m e]

theorem gNode (i : Pos) (l : tree A) (o : Option A) (r : tree A) :
    get i (Node l o r) =
      match i with | .xH => o | .xO j => get j l | .xI j => get j r := by
  cases l <;> cases o <;> cases r <;> cases i <;> simp [Node, get, get']

/-- `PTree.grs`: looking up a just-removed key yields `none`. -/
theorem grs (i : Pos) (m : t A) : get i (remove i m) = none := by
  cases m with
  | Empty => rfl
  | Nodes m =>
    show get i (rem' i m) = none
    induction i generalizing m <;> cases m <;> simp_all [rem', get', gNode]

/-- `PTree.gro`: removing key `j` does not affect lookups at `i ≠ j`. -/
theorem gro (i j : Pos) (m : t A) (h : i ≠ j) : get i (remove j m) = get i m := by
  cases m with
  | Empty => rfl
  | Nodes m =>
    show get i (rem' j m) = get' i m
    induction i generalizing j m with
    | xH => cases j <;> cases m <;> simp_all [rem', get', gNode]
    | xO i ih => cases j <;> cases m <;> simp_all [rem', get', gNode]
    | xI i ih => cases j <;> cases m <;> simp_all [rem', get', gNode]

/-- `PTree.grspec`. -/
theorem grspec (i j : Pos) (m : t A) :
    get i (remove j m) = if i = j then none else get i m := by
  by_cases e : i = j
  · subst e; simp [grs]
  · simp [e, gro i j m e]

/-! ## The `Empty`/`Node` view
    (`Maps.v` §"Custom case analysis principles and induction principles") -/

/-- `PTree.not_trivially_empty`: the components `(l, o, r)` do not describe
    the trivially empty node. -/
def not_trivially_empty : tree A → Option A → tree A → Prop
  | .Empty, none, .Empty => False
  | _, _, _ => True

/-- A `Node` built from non-trivially-empty components is a nonempty trie.
    Implicit in `Maps.v`'s uses of the view. -/
theorem Node_not_empty {l : tree A} {o : Option A} {r : tree A}
    (h : not_trivially_empty l o r) : Node l o r ≠ .Empty := by
  cases l <;> cases o <;> cases r <;> simp_all [not_trivially_empty, Node]

/-- Induction over tries via the `Empty`/`Node` view. `Prop`-valued version
    of `PTree.tree_ind` (with `tree_ind'` inlined). -/
theorem tree_ind {A : Type u} {motive : tree A → Prop}
    (empty : motive .Empty)
    (node : ∀ l o r, motive l → motive r →
      not_trivially_empty l o r → motive (Node l o r))
    (m : tree A) : motive m := by
  cases m with
  | Empty => exact empty
  | Nodes m' =>
    induction m' with
    | Node001 r ih => exact node .Empty none (.Nodes r) empty ih True.intro
    | Node010 x => exact node .Empty (some x) .Empty empty empty True.intro
    | Node011 x r ih => exact node .Empty (some x) (.Nodes r) empty ih True.intro
    | Node100 l ih => exact node (.Nodes l) none .Empty ih empty True.intro
    | Node101 l r ihl ihr =>
        exact node (.Nodes l) none (.Nodes r) ihl ihr True.intro
    | Node110 l x ih => exact node (.Nodes l) (some x) .Empty ih empty True.intro
    | Node111 l x r ihl ihr =>
        exact node (.Nodes l) (some x) (.Nodes r) ihl ihr True.intro

/-- Case-analysis form of the view: every trie is `Empty` or a `Node` with
    non-trivially-empty components. Packages `Maps.v`'s
    `tree_case`/`unroll_tree_case` pair as a disjunction. -/
theorem tree_cases (m : tree A) :
    m = .Empty ∨ ∃ l o r, not_trivially_empty l o r ∧ m = Node l o r := by
  induction m using tree_ind with
  | empty => exact Or.inl rfl
  | node l o r _ _ hne => exact Or.inr ⟨l, o, r, hne, rfl⟩

/-! ## Extensionality (`Maps.v` §"Extensionality property") -/

/-- `PTree.tree'_not_empty`: a nonempty trie has at least one binding. -/
theorem tree'_not_empty (m : tree' A) : ∃ i, get' i m ≠ none := by
  induction m with
  | Node001 r ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨.xI p, by simpa [get'] using hp⟩
  | Node010 x => exact ⟨.xH, by simp [get']⟩
  | Node011 x r _ => exact ⟨.xH, by simp [get']⟩
  | Node100 l ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨.xO p, by simpa [get'] using hp⟩
  | Node101 l r ihl _ =>
    obtain ⟨p, hp⟩ := ihl
    exact ⟨.xO p, by simpa [get'] using hp⟩
  | Node110 l x _ => exact ⟨.xH, by simp [get']⟩
  | Node111 l x r _ _ => exact ⟨.xH, by simp [get']⟩

/-- `PTree.extensionality_empty`. -/
theorem extensionality_empty (m : tree A) (h : ∀ i, get i m = none) :
    m = .Empty := by
  cases m with
  | Empty => rfl
  | Nodes m' =>
    obtain ⟨i, hi⟩ := tree'_not_empty m'
    exact absurd (h i) hi

/-- `PTree.extensionality`: tries with the same lookups are equal — the
    payoff of the canonical representation. -/
theorem extensionality (m1 m2 : tree A) (h : ∀ i, get i m1 = get i m2) :
    m1 = m2 := by
  induction m1 using tree_ind generalizing m2 with
  | empty => exact (extensionality_empty m2 fun i => (h i).symm).symm
  | node l o r ihl ihr _ =>
    rcases tree_cases m2 with rfl | ⟨l2, o2, r2, _, rfl⟩
    · exact extensionality_empty _ h
    · have hl : l = l2 := ihl l2 fun i => by simpa [gNode] using h (.xO i)
      have ho : o = o2 := by simpa [gNode] using h .xH
      have hr : r = r2 := ihr r2 fun i => by simpa [gNode] using h (.xI i)
      rw [hl, ho, hr]

/-- `PTree.gsident`: writing back a value already present is a no-op. -/
theorem gsident (i : Pos) (m : t A) (v : A) (h : get i m = some v) :
    set i v m = m := by
  apply extensionality
  intro j
  rw [gsspec]
  by_cases e : j = i
  · subst e; simp [h]
  · simp [e]

/-- `PTree.set2`: the second write to a key wins. -/
theorem set2 (i : Pos) (m : t A) (v1 v2 : A) :
    set i v2 (set i v1 m) = set i v2 m := by
  apply extensionality
  intro j
  simp only [gsspec]
  by_cases e : j = i <;> simp [e]

/-! ## Boolean equality (`Maps.v` §"Boolean equality") -/

/-- Structural boolean equality on nonempty tries. Mirrors `PTree.beq'`. -/
def beq' (beqA : A → A → Bool) : tree' A → tree' A → Bool
  | Node001 r1, Node001 r2 => beq' beqA r1 r2
  | Node010 x1, Node010 x2 => beqA x1 x2
  | Node011 x1 r1, Node011 x2 r2 => beqA x1 x2 && beq' beqA r1 r2
  | Node100 l1, Node100 l2 => beq' beqA l1 l2
  | Node101 l1 r1, Node101 l2 r2 => beq' beqA l1 l2 && beq' beqA r1 r2
  | Node110 l1 x1, Node110 l2 x2 => beqA x1 x2 && beq' beqA l1 l2
  | Node111 l1 x1 r1, Node111 l2 x2 r2 =>
      beqA x1 x2 && beq' beqA l1 l2 && beq' beqA r1 r2
  | _, _ => false

/-- `PTree.beq`: boolean equality on tries, values compared with `beqA`. -/
def beq (beqA : A → A → Bool) : t A → t A → Bool
  | .Empty, .Empty => true
  | .Nodes m1, .Nodes m2 => beq' beqA m1 m2
  | _, _ => false

/-- Pointwise comparison of optional values (local `beq_optA` in
    `Maps.v`'s boolean-equality section). -/
def beq_optA (beqA : A → A → Bool) : Option A → Option A → Bool
  | none, none => true
  | some a1, some a2 => beqA a1 a2
  | _, _ => false

/-- `beq` through the `Node` view — the `beq_NN` step inside the proof of
    `beq_correct_bool` in `Maps.v`. -/
theorem beq_NN (beqA : A → A → Bool) {l1 l2 : tree A} {o1 o2 : Option A}
    {r1 r2 : tree A}
    (h1 : not_trivially_empty l1 o1 r1) (h2 : not_trivially_empty l2 o2 r2) :
    beq beqA (Node l1 o1 r1) (Node l2 o2 r2) =
      (beq beqA l1 l2 && beq_optA beqA o1 o2 && beq beqA r1 r2) := by
  cases l1 <;> cases o1 <;> cases r1 <;> cases l2 <;> cases o2 <;> cases r2 <;>
    simp_all [not_trivially_empty, Node, beq, beq', beq_optA,
      Bool.and_comm, Bool.and_assoc]

/-- `PTree.beq_correct_bool`. -/
theorem beq_correct_bool (beqA : A → A → Bool) (m1 m2 : t A) :
    beq beqA m1 m2 = true ↔
      ∀ x, beq_optA beqA (get x m1) (get x m2) = true := by
  induction m1 using tree_ind generalizing m2 with
  | empty =>
    constructor
    · intro hb x
      cases m2 with
      | Empty => rfl
      | Nodes m2' => simp [beq] at hb
    · intro h
      have hm : m2 = .Empty := extensionality_empty m2 fun x => by
        have hx := h x
        cases hg : get x m2 with
        | none => rfl
        | some y => rw [hg] at hx; simp [beq_optA] at hx
      subst hm
      rfl
  | node l o r ihl ihr hne =>
    rcases tree_cases m2 with rfl | ⟨l2, o2, r2, hne2, rfl⟩
    · constructor
      · intro hb
        refine absurd hb ?_
        cases hN : Node l o r with
        | Empty => exact absurd hN (Node_not_empty hne)
        | Nodes m' => simp [beq]
      · intro h
        refine absurd (extensionality_empty (Node l o r) fun x => ?_)
          (Node_not_empty hne)
        have hx := h x
        cases hg : get x (Node l o r) with
        | none => rfl
        | some y => rw [hg] at hx; simp [beq_optA] at hx
    · rw [beq_NN beqA hne hne2]
      constructor
      · intro hb x
        simp only [Bool.and_eq_true] at hb
        obtain ⟨⟨hbl, hbo⟩, hbr⟩ := hb
        cases x with
        | xH => simpa [gNode] using hbo
        | xO j => simpa [gNode] using ((ihl l2).mp hbl) j
        | xI j => simpa [gNode] using ((ihr r2).mp hbr) j
      · intro h
        simp only [Bool.and_eq_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact (ihl l2).mpr fun j => by simpa [gNode] using h (.xO j)
        · simpa [gNode] using h .xH
        · exact (ihr r2).mpr fun j => by simpa [gNode] using h (.xI j)

/-- `PTree.beq_correct`. -/
theorem beq_correct (beqA : A → A → Bool) (m1 m2 : t A) :
    beq beqA m1 m2 = true ↔
      ∀ x,
        match get x m1, get x m2 with
        | none, none => True
        | some y1, some y2 => beqA y1 y2 = true
        | _, _ => False := by
  rw [beq_correct_bool beqA m1 m2]
  constructor
  · intro h x
    have hx := h x
    cases h1 : get x m1 <;> cases h2 : get x m2 <;>
      rw [h1, h2] at hx <;> simp_all [beq_optA]
  · intro h x
    have hx := h x
    cases h1 : get x m1 <;> cases h2 : get x m2 <;>
      rw [h1, h2] at hx <;> simp_all [beq_optA]

/-! ## Collective operations (`Maps.v` §"Collective operations") -/

/-- `PTree.prev_append`. -/
def prev_append : Pos → Pos → Pos
  | .xH, j => j
  | .xI i, j => prev_append i (.xI j)
  | .xO i, j => prev_append i (.xO j)

/-- `PTree.prev` — reverse the bits of a positive index. -/
def prev (i : Pos) : Pos := prev_append i .xH

/-- `PTree.prev_append_prev`. -/
theorem prev_append_prev (i j : Pos) :
    prev (prev_append i j) = prev_append j i := by
  induction i generalizing j with
  | xH => rfl
  | xO i ih => simpa [prev_append] using ih (.xO j)
  | xI i ih => simpa [prev_append] using ih (.xI j)

/-- `PTree.prev_involutive`. -/
theorem prev_involutive (i : Pos) : prev (prev i) = i :=
  prev_append_prev i .xH

/-- `PTree.prev_append_inj`. -/
theorem prev_append_inj (i j j' : Pos) (h : prev_append i j = prev_append i j') :
    j = j' := by
  induction i generalizing j j' with
  | xH => exact h
  | xO i ih => exact Pos.xO.inj (ih _ _ h)
  | xI i ih => exact Pos.xI.inj (ih _ _ h)

/-- Map with key over a nonempty trie; `i` is the reversed path from the
    root to the current node. Mirrors `PTree.map'`. -/
def map' (f : Pos → A → B) : tree' A → Pos → tree' B
  | Node001 r, i => Node001 (map' f r (.xI i))
  | Node010 x, i => Node010 (f (prev i) x)
  | Node011 x r, i => Node011 (f (prev i) x) (map' f r (.xI i))
  | Node100 l, i => Node100 (map' f l (.xO i))
  | Node101 l r, i => Node101 (map' f l (.xO i)) (map' f r (.xI i))
  | Node110 l x, i => Node110 (map' f l (.xO i)) (f (prev i) x)
  | Node111 l x r, i =>
      Node111 (map' f l (.xO i)) (f (prev i) x) (map' f r (.xI i))

/-- `PTree.map` — apply `f` to every binding, given its key. -/
def map (f : Pos → A → B) : t A → t B
  | .Empty => .Empty
  | .Nodes m => .Nodes (map' f m .xH)

/-- `PTree.gmap'`. -/
theorem gmap' (f : Pos → A → B) (i j : Pos) (m : tree' A) :
    get' i (map' f m j) =
      Option.map (f (prev (prev_append i j))) (get' i m) := by
  induction i generalizing j m <;> cases m <;> simp [map', get', prev_append, *]

/-- `PTree.gmap`. -/
theorem gmap (f : Pos → A → B) (i : Pos) (m : t A) :
    get i (map f m) = Option.map (f i) (get i m) := by
  cases m with
  | Empty => rfl
  | Nodes m' =>
    calc get' i (map' f m' .xH)
        = Option.map (f (prev (prev i))) (get' i m') := gmap' f i .xH m'
      _ = Option.map (f i) (get' i m') := by rw [prev_involutive]

/-- `PTree.map1'`. -/
def map1' (f : A → B) : tree' A → tree' B
  | Node001 r => Node001 (map1' f r)
  | Node010 x => Node010 (f x)
  | Node011 x r => Node011 (f x) (map1' f r)
  | Node100 l => Node100 (map1' f l)
  | Node101 l r => Node101 (map1' f l) (map1' f r)
  | Node110 l x => Node110 (map1' f l) (f x)
  | Node111 l x r => Node111 (map1' f l) (f x) (map1' f r)

/-- `PTree.map1` — apply `f` to every value. -/
def map1 (f : A → B) : t A → t B
  | .Empty => .Empty
  | .Nodes m => .Nodes (map1' f m)

/-- `PTree.gmap1`. -/
theorem gmap1 (f : A → B) (i : Pos) (m : t A) :
    get i (map1 f m) = Option.map f (get i m) := by
  cases m with
  | Empty => rfl
  | Nodes m' =>
    show get' i (map1' f m') = Option.map f (get' i m')
    induction m' generalizing i <;> cases i <;> simp [map1', get', *]

/-- Combined map-and-filter over a nonempty trie (the result may be empty).
    `Maps.v` obtains `map_filter1` by partial evaluation of `tree_rec`;
    we write the recursion explicitly, via the `Node` smart constructor. -/
def map_filter1' (f : A → Option B) : tree' A → tree B
  | Node001 r => Node .Empty none (map_filter1' f r)
  | Node010 x => Node .Empty (f x) .Empty
  | Node011 x r => Node .Empty (f x) (map_filter1' f r)
  | Node100 l => Node (map_filter1' f l) none .Empty
  | Node101 l r => Node (map_filter1' f l) none (map_filter1' f r)
  | Node110 l x => Node (map_filter1' f l) (f x) .Empty
  | Node111 l x r => Node (map_filter1' f l) (f x) (map_filter1' f r)

/-- `PTree.map_filter1`. -/
def map_filter1 (f : A → Option B) : tree A → tree B
  | .Empty => .Empty
  | .Nodes m => map_filter1' f m

theorem gmap_filter1' (f : A → Option B) (m : tree' A) (i : Pos) :
    get i (map_filter1' f m) = (get' i m).bind f := by
  induction m generalizing i <;> cases i <;>
    simp [map_filter1', get', gNode, *]

/-- `PTree.gmap_filter1` (stated with `Option.bind` rather than a `match`). -/
theorem gmap_filter1 (f : A → Option B) (m : tree A) (i : Pos) :
    get i (map_filter1 f m) = (get i m).bind f := by
  cases m with
  | Empty => rfl
  | Nodes m' => exact gmap_filter1' f m' i

/-- `PTree.filter1`. -/
def filter1 (pred : A → Bool) (m : t A) : t A :=
  map_filter1 (fun a => if pred a then some a else none) m

/-- `PTree.gfilter1` (stated with `Option.bind` rather than a `match`). -/
theorem gfilter1 (pred : A → Bool) (i : Pos) (m : t A) :
    get i (filter1 pred m) =
      (get i m).bind (fun x => if pred x then some x else none) :=
  gmap_filter1 _ m i

/-- Combine with an empty right map (local `combine_l` in `Maps.v`'s
    `COMBINE` section). -/
def combine_l (f : Option A → Option B → Option C) : tree A → tree C :=
  map_filter1 fun a => f (some a) none

/-- Combine with an empty left map (local `combine_r` in `Maps.v`). -/
def combine_r (f : Option A → Option B → Option C) : tree B → tree C :=
  map_filter1 fun b => f none (some b)

/-- `PTree.gcombine_l`. -/
theorem gcombine_l (f : Option A → Option B → Option C)
    (hf : f none none = none) (m : tree A) (i : Pos) :
    get i (combine_l f m) = f (get i m) none := by
  unfold combine_l
  rw [gmap_filter1]
  cases get i m <;> simp [hf]

/-- `PTree.gcombine_r`. -/
theorem gcombine_r (f : Option A → Option B → Option C)
    (hf : f none none = none) (m : tree B) (i : Pos) :
    get i (combine_r f m) = f none (get i m) := by
  unfold combine_r
  rw [gmap_filter1]
  cases get i m <;> simp [hf]

/-- Merge two nonempty tries pointwise. `Maps.v` obtains `combine` by
    partial evaluation of `tree_rec2`; this is the same function with the
    49 constructor cases written out. -/
def combine' (f : Option A → Option B → Option C) :
    tree' A → tree' B → tree C
  | Node001 r1, Node001 r2 => Node .Empty none (combine' f r1 r2)
  | Node001 r1, Node010 x2 =>
      Node .Empty (f none (some x2)) (combine_l f (.Nodes r1))
  | Node001 r1, Node011 x2 r2 =>
      Node .Empty (f none (some x2)) (combine' f r1 r2)
  | Node001 r1, Node100 l2 =>
      Node (combine_r f (.Nodes l2)) none (combine_l f (.Nodes r1))
  | Node001 r1, Node101 l2 r2 =>
      Node (combine_r f (.Nodes l2)) none (combine' f r1 r2)
  | Node001 r1, Node110 l2 x2 =>
      Node (combine_r f (.Nodes l2)) (f none (some x2)) (combine_l f (.Nodes r1))
  | Node001 r1, Node111 l2 x2 r2 =>
      Node (combine_r f (.Nodes l2)) (f none (some x2)) (combine' f r1 r2)
  | Node010 x1, Node001 r2 =>
      Node .Empty (f (some x1) none) (combine_r f (.Nodes r2))
  | Node010 x1, Node010 x2 => Node .Empty (f (some x1) (some x2)) .Empty
  | Node010 x1, Node011 x2 r2 =>
      Node .Empty (f (some x1) (some x2)) (combine_r f (.Nodes r2))
  | Node010 x1, Node100 l2 =>
      Node (combine_r f (.Nodes l2)) (f (some x1) none) .Empty
  | Node010 x1, Node101 l2 r2 =>
      Node (combine_r f (.Nodes l2)) (f (some x1) none) (combine_r f (.Nodes r2))
  | Node010 x1, Node110 l2 x2 =>
      Node (combine_r f (.Nodes l2)) (f (some x1) (some x2)) .Empty
  | Node010 x1, Node111 l2 x2 r2 =>
      Node (combine_r f (.Nodes l2)) (f (some x1) (some x2))
        (combine_r f (.Nodes r2))
  | Node011 x1 r1, Node001 r2 =>
      Node .Empty (f (some x1) none) (combine' f r1 r2)
  | Node011 x1 r1, Node010 x2 =>
      Node .Empty (f (some x1) (some x2)) (combine_l f (.Nodes r1))
  | Node011 x1 r1, Node011 x2 r2 =>
      Node .Empty (f (some x1) (some x2)) (combine' f r1 r2)
  | Node011 x1 r1, Node100 l2 =>
      Node (combine_r f (.Nodes l2)) (f (some x1) none) (combine_l f (.Nodes r1))
  | Node011 x1 r1, Node101 l2 r2 =>
      Node (combine_r f (.Nodes l2)) (f (some x1) none) (combine' f r1 r2)
  | Node011 x1 r1, Node110 l2 x2 =>
      Node (combine_r f (.Nodes l2)) (f (some x1) (some x2))
        (combine_l f (.Nodes r1))
  | Node011 x1 r1, Node111 l2 x2 r2 =>
      Node (combine_r f (.Nodes l2)) (f (some x1) (some x2)) (combine' f r1 r2)
  | Node100 l1, Node001 r2 =>
      Node (combine_l f (.Nodes l1)) none (combine_r f (.Nodes r2))
  | Node100 l1, Node010 x2 =>
      Node (combine_l f (.Nodes l1)) (f none (some x2)) .Empty
  | Node100 l1, Node011 x2 r2 =>
      Node (combine_l f (.Nodes l1)) (f none (some x2)) (combine_r f (.Nodes r2))
  | Node100 l1, Node100 l2 => Node (combine' f l1 l2) none .Empty
  | Node100 l1, Node101 l2 r2 =>
      Node (combine' f l1 l2) none (combine_r f (.Nodes r2))
  | Node100 l1, Node110 l2 x2 =>
      Node (combine' f l1 l2) (f none (some x2)) .Empty
  | Node100 l1, Node111 l2 x2 r2 =>
      Node (combine' f l1 l2) (f none (some x2)) (combine_r f (.Nodes r2))
  | Node101 l1 r1, Node001 r2 =>
      Node (combine_l f (.Nodes l1)) none (combine' f r1 r2)
  | Node101 l1 r1, Node010 x2 =>
      Node (combine_l f (.Nodes l1)) (f none (some x2)) (combine_l f (.Nodes r1))
  | Node101 l1 r1, Node011 x2 r2 =>
      Node (combine_l f (.Nodes l1)) (f none (some x2)) (combine' f r1 r2)
  | Node101 l1 r1, Node100 l2 =>
      Node (combine' f l1 l2) none (combine_l f (.Nodes r1))
  | Node101 l1 r1, Node101 l2 r2 =>
      Node (combine' f l1 l2) none (combine' f r1 r2)
  | Node101 l1 r1, Node110 l2 x2 =>
      Node (combine' f l1 l2) (f none (some x2)) (combine_l f (.Nodes r1))
  | Node101 l1 r1, Node111 l2 x2 r2 =>
      Node (combine' f l1 l2) (f none (some x2)) (combine' f r1 r2)
  | Node110 l1 x1, Node001 r2 =>
      Node (combine_l f (.Nodes l1)) (f (some x1) none) (combine_r f (.Nodes r2))
  | Node110 l1 x1, Node010 x2 =>
      Node (combine_l f (.Nodes l1)) (f (some x1) (some x2)) .Empty
  | Node110 l1 x1, Node011 x2 r2 =>
      Node (combine_l f (.Nodes l1)) (f (some x1) (some x2))
        (combine_r f (.Nodes r2))
  | Node110 l1 x1, Node100 l2 =>
      Node (combine' f l1 l2) (f (some x1) none) .Empty
  | Node110 l1 x1, Node101 l2 r2 =>
      Node (combine' f l1 l2) (f (some x1) none) (combine_r f (.Nodes r2))
  | Node110 l1 x1, Node110 l2 x2 =>
      Node (combine' f l1 l2) (f (some x1) (some x2)) .Empty
  | Node110 l1 x1, Node111 l2 x2 r2 =>
      Node (combine' f l1 l2) (f (some x1) (some x2)) (combine_r f (.Nodes r2))
  | Node111 l1 x1 r1, Node001 r2 =>
      Node (combine_l f (.Nodes l1)) (f (some x1) none) (combine' f r1 r2)
  | Node111 l1 x1 r1, Node010 x2 =>
      Node (combine_l f (.Nodes l1)) (f (some x1) (some x2))
        (combine_l f (.Nodes r1))
  | Node111 l1 x1 r1, Node011 x2 r2 =>
      Node (combine_l f (.Nodes l1)) (f (some x1) (some x2)) (combine' f r1 r2)
  | Node111 l1 x1 r1, Node100 l2 =>
      Node (combine' f l1 l2) (f (some x1) none) (combine_l f (.Nodes r1))
  | Node111 l1 x1 r1, Node101 l2 r2 =>
      Node (combine' f l1 l2) (f (some x1) none) (combine' f r1 r2)
  | Node111 l1 x1 r1, Node110 l2 x2 =>
      Node (combine' f l1 l2) (f (some x1) (some x2)) (combine_l f (.Nodes r1))
  | Node111 l1 x1 r1, Node111 l2 x2 r2 =>
      Node (combine' f l1 l2) (f (some x1) (some x2)) (combine' f r1 r2)

theorem gcombine' (f : Option A → Option B → Option C)
    (hf : f none none = none) (m1 : tree' A) (m2 : tree' B) (i : Pos) :
    get i (combine' f m1 m2) = f (get' i m1) (get' i m2) := by
  induction m1 generalizing m2 i <;> cases m2 <;> cases i <;>
    simp_all [combine', get', gNode, gcombine_l f hf, gcombine_r f hf]

/-- `PTree.combine` — merge two tries pointwise with `f`. -/
def combine (f : Option A → Option B → Option C) : t A → t B → t C
  | .Empty, .Empty => .Empty
  | .Empty, .Nodes m2 => combine_r f (.Nodes m2)
  | .Nodes m1, .Empty => combine_l f (.Nodes m1)
  | .Nodes m1, .Nodes m2 => combine' f m1 m2

/-- `PTree.gcombine`. -/
theorem gcombine (f : Option A → Option B → Option C)
    (hf : f none none = none) (m1 : t A) (m2 : t B) (i : Pos) :
    get i (combine f m1 m2) = f (get i m1) (get i m2) := by
  cases m1 <;> cases m2 <;>
    simp [combine, hf, gcombine_l f hf, gcombine_r f hf, gcombine' f hf]

/-- `PTree.combine_commut`. -/
theorem combine_commut (f g : Option A → Option A → Option B)
    (hf : f none none = none) (hg : g none none = none)
    (h : ∀ i j, f i j = g j i) (m1 m2 : t A) :
    combine f m1 m2 = combine g m2 m1 := by
  apply extensionality
  intro i
  rw [gcombine f hf, gcombine g hg, h]

/-! ## List of all bindings (`Maps.v` §"List of all bindings") -/

/-- Accumulate the bindings of a nonempty trie onto `k`, in increasing key
    order; `i` is the reversed path from the root. Mirrors `PTree.xelements'`. -/
def xelements' : tree' A → Pos → List (Pos × A) → List (Pos × A)
  | Node001 r, i, k => xelements' r (.xI i) k
  | Node010 x, i, k => (prev i, x) :: k
  | Node011 x r, i, k => (prev i, x) :: xelements' r (.xI i) k
  | Node100 l, i, k => xelements' l (.xO i) k
  | Node101 l r, i, k => xelements' l (.xO i) (xelements' r (.xI i) k)
  | Node110 l x, i, k => xelements' l (.xO i) ((prev i, x) :: k)
  | Node111 l x r, i, k =>
      xelements' l (.xO i) ((prev i, x) :: xelements' r (.xI i) k)

/-- `PTree.xelements`. -/
def xelements : t A → Pos → List (Pos × A)
  | .Empty, _ => []
  | .Nodes m', i => xelements' m' i []

/-- `PTree.elements` — the key/value pairs of the trie, in increasing key
    order. (In `Maps.v`, `elements` is defined by its own `match`; it is
    definitionally `xelements m xH`, which we take as the definition.) -/
def elements (m : t A) : List (Pos × A) := xelements m .xH

/-- `PTree.xelements'_append`. -/
theorem xelements'_append (m : tree' A) (i : Pos) (k1 k2 : List (Pos × A)) :
    xelements' m i (k1 ++ k2) = xelements' m i k1 ++ k2 := by
  induction m generalizing i k1 with
  | Node001 r ih => exact ih (.xI i) k1
  | Node010 x => rfl
  | Node011 x r ih => simp [xelements', ih]
  | Node100 l ih => exact ih (.xO i) k1
  | Node101 l r ihl ihr =>
    simp only [xelements']
    rw [ihr, ihl]
  | Node110 l x ih =>
    simp only [xelements']
    rw [← List.cons_append, ih]
  | Node111 l x r ihl ihr =>
    simp only [xelements']
    rw [ihr, ← List.cons_append, ihl]

/-- Pull the accumulator out of `xelements'` (the `k1 := []` instance of
    `xelements'_append`, used implicitly throughout `Maps.v`'s proofs). -/
theorem xelements'_concat (m : tree' A) (i : Pos) (k : List (Pos × A)) :
    xelements' m i k = xelements' m i [] ++ k := by
  simpa using xelements'_append m i [] k

/-- `PTree.xelements_Node`. -/
theorem xelements_Node (l : tree A) (o : Option A) (r : tree A) (i : Pos) :
    xelements (Node l o r) i =
      xelements l (.xO i) ++
      ((match o with | none => [] | some v => [(prev i, v)]) ++
       xelements r (.xI i)) := by
  cases l <;> cases o <;> cases r <;>
    simp only [Node, xelements, xelements'] <;>
    (try rw [xelements'_concat]) <;> simp

/-- `PTree.xelements_correct`. -/
theorem xelements_correct (m : tree A) (i j : Pos) (v : A)
    (h : get i m = some v) :
    (prev (prev_append i j), v) ∈ xelements m j := by
  induction m using tree_ind generalizing i j with
  | empty => simp [get] at h
  | node l o r ihl ihr _ =>
    rw [gNode] at h
    rw [xelements_Node]
    cases i with
    | xH =>
      have ho : o = some v := h
      subst ho
      simp [prev_append]
    | xO ii =>
      simp only [prev_append, List.mem_append]
      exact Or.inl (ihl ii (.xO j) h)
    | xI ii =>
      simp only [prev_append, List.mem_append]
      exact Or.inr (Or.inr (ihr ii (.xI j) h))

/-- `PTree.elements_correct`. -/
theorem elements_correct (m : t A) (i : Pos) (v : A)
    (h : get i m = some v) : (i, v) ∈ elements m := by
  have hm := xelements_correct m i .xH v h
  rwa [prev_append_prev] at hm

/-- `PTree.in_xelements`. -/
theorem in_xelements (m : tree A) (i k : Pos) (v : A)
    (h : (k, v) ∈ xelements m i) :
    ∃ j, k = prev (prev_append j i) ∧ get j m = some v := by
  induction m using tree_ind generalizing i with
  | empty => simp [xelements] at h
  | node l o r ihl ihr _ =>
    rw [xelements_Node] at h
    simp only [List.mem_append] at h
    rcases h with hl | hmid | hr
    · obtain ⟨j, hj, hg⟩ := ihl (.xO i) hl
      exact ⟨.xO j, by simpa [prev_append] using hj, by rw [gNode]; exact hg⟩
    · cases o with
      | none => simp at hmid
      | some x =>
        simp only [List.mem_singleton, Prod.mk.injEq] at hmid
        obtain ⟨hk, hv⟩ := hmid
        exact ⟨.xH, by simpa [prev_append] using hk,
               by rw [gNode]; rw [hv]⟩
    · obtain ⟨j, hj, hg⟩ := ihr (.xI i) hr
      exact ⟨.xI j, by simpa [prev_append] using hj, by rw [gNode]; exact hg⟩

/-- `PTree.elements_complete`. -/
theorem elements_complete (m : t A) (i : Pos) (v : A)
    (h : (i, v) ∈ elements m) : get i m = some v := by
  obtain ⟨j, hj, hg⟩ := in_xelements m .xH i v h
  rw [prev_append_prev] at hj
  simp only [prev_append] at hj
  subst hj
  exact hg

/-- `PTree.xkeys` — the keys of the bindings listed by `xelements`. -/
def xkeys (m : t A) (i : Pos) : List Pos := (xelements m i).map Prod.fst

/-- `PTree.xkeys_Node`. -/
theorem xkeys_Node (m1 : t A) (o : Option A) (m2 : t A) (i : Pos) :
    xkeys (Node m1 o m2) i =
      xkeys m1 (.xO i) ++
      ((match o with | none => [] | some _ => [prev i]) ++
       xkeys m2 (.xI i)) := by
  unfold xkeys
  rw [xelements_Node]
  cases o <;> simp

/-- `PTree.in_xkeys`. -/
theorem in_xkeys (m : t A) (i k : Pos) (h : k ∈ xkeys m i) :
    ∃ j, k = prev (prev_append j i) := by
  simp only [xkeys, List.mem_map] at h
  obtain ⟨⟨k', v⟩, hm, rfl⟩ := h
  obtain ⟨j, hj, _⟩ := in_xelements m i k' v hm
  exact ⟨j, hj⟩

/-- `PTree.xelements_keys_norepet`. -/
theorem xelements_keys_norepet (m : t A) (i : Pos) :
    ListNorepet (xkeys m i) := by
  induction m using tree_ind generalizing i with
  | empty => exact .nil
  | node l o r ihl ihr _ =>
    have notin1 : prev i ∉ xkeys l (.xO i) := by
      intro hin
      obtain ⟨j, hj⟩ := in_xkeys l (.xO i) (prev i) hin
      rw [prev_append_prev] at hj
      simp only [prev, prev_append] at hj
      exact Pos.noConfusion (prev_append_inj i _ _ hj)
    have notin2 : prev i ∉ xkeys r (.xI i) := by
      intro hin
      obtain ⟨j, hj⟩ := in_xkeys r (.xI i) (prev i) hin
      rw [prev_append_prev] at hj
      simp only [prev, prev_append] at hj
      exact Pos.noConfusion (prev_append_inj i _ _ hj)
    have disj : ∀ x, x ∈ xkeys l (.xO i) → x ∈ xkeys r (.xI i) → False := by
      intro x hx1 hx2
      obtain ⟨j1, hj1⟩ := in_xkeys l (.xO i) x hx1
      obtain ⟨j2, hj2⟩ := in_xkeys r (.xI i) x hx2
      rw [prev_append_prev] at hj1 hj2
      simp only [prev_append] at hj1 hj2
      exact Pos.noConfusion (prev_append_inj i _ _ (hj1.symm.trans hj2))
    rw [xkeys_Node]
    refine ListNorepet.append (ihl (.xO i)) ?_ ?_
    · cases o with
      | none => simpa using ihr (.xI i)
      | some x =>
        simpa using ListNorepet.cons notin2 (ihr (.xI i))
    · intro x y hx hy he
      subst he
      rcases List.mem_append.mp hy with hmid | hr
      · cases o with
        | none => simp at hmid
        | some _ =>
          simp only [List.mem_singleton] at hmid
          subst hmid
          exact notin1 hx
      · exact disj x hx hr

/-- `PTree.elements_keys_norepet`. -/
theorem elements_keys_norepet (m : t A) :
    ListNorepet ((elements m).map Prod.fst) :=
  xelements_keys_norepet m .xH

/-- `PTree.xelements_empty`. -/
theorem xelements_empty (m : t A) (i : Pos) (h : ∀ i, get i m = none) :
    xelements m i = [] := by
  rw [extensionality_empty m h]
  rfl

/-- `PTree.elements_canonical_order'`. -/
theorem elements_canonical_order' (R : A → B → Prop) (m : t A) (n : t B)
    (h : ∀ i, OptionRel R (get i m) (get i n)) :
    ListForall2 (fun p q => p.1 = q.1 ∧ R p.2 q.2)
      (elements m) (elements n) := by
  suffices H : ∀ (n : t B) (j : Pos),
      (∀ i, OptionRel R (get i m) (get i n)) →
      ListForall2 (fun p q => p.1 = q.1 ∧ R p.2 q.2)
        (xelements m j) (xelements n j) from H n .xH h
  clear h
  induction m using tree_ind with
  | empty =>
    intro n j hrel
    have hn : n = .Empty := extensionality_empty n fun i => by
      have h2 := hrel i
      cases hg : get i n with
      | none => rfl
      | some y => rw [hg, gEmpty] at h2; cases h2
    subst hn
    exact .nil
  | node l o r ihl ihr _ =>
    intro n j hrel
    rcases tree_cases n with rfl | ⟨l2, o2, r2, _, rfl⟩
    · have hm : Node l o r = (.Empty : t A) := extensionality_empty _ fun i => by
        have h2 := hrel i
        cases hg : get i (Node l o r) with
        | none => rfl
        | some y => rw [hg, gEmpty] at h2; cases h2
      rw [hm]
      exact .nil
    · rw [xelements_Node, xelements_Node]
      refine ListForall2.app ?_ (ListForall2.app ?_ ?_)
      · exact ihl l2 (.xO j) fun i => by
          have h2 := hrel (.xO i); rwa [gNode, gNode] at h2
      · have h2 := hrel .xH
        rw [gNode, gNode] at h2
        cases h2 with
        | none => exact .nil
        | some hr => exact .cons ⟨rfl, hr⟩ .nil
      · exact ihr r2 (.xI j) fun i => by
          have h2 := hrel (.xI i); rwa [gNode, gNode] at h2

/-- `PTree.elements_canonical_order`. -/
theorem elements_canonical_order (R : A → B → Prop) (m : t A) (n : t B)
    (h1 : ∀ i x, get i m = some x → ∃ y, get i n = some y ∧ R x y)
    (h2 : ∀ i y, get i n = some y → ∃ x, get i m = some x ∧ R x y) :
    ListForall2 (fun p q => p.1 = q.1 ∧ R p.2 q.2)
      (elements m) (elements n) := by
  apply elements_canonical_order'
  intro i
  cases gm : get i m with
  | some x =>
    obtain ⟨y, hy, hr⟩ := h1 i x gm
    rw [hy]
    exact .some hr
  | none =>
    cases gn : get i n with
    | none => exact .none
    | some y =>
      obtain ⟨x, hx, _⟩ := h2 i y gn
      rw [gm] at hx
      simp at hx

/-- `PTree.elements_extensional`. -/
theorem elements_extensional (m n : t A) (h : ∀ i, get i m = get i n) :
    elements m = elements n := by
  rw [extensionality m n h]

/-- `remove` through the `Node` view (the local `REMOVE` step inside the
    proof of `xelements_remove` in `Maps.v`). -/
theorem remove_Node (l : tree A) (o : Option A) (r : tree A) (i : Pos) :
    remove i (Node l o r) =
      match i with
      | .xH => Node l none r
      | .xO ii => Node (remove ii l) o r
      | .xI ii => Node l o (remove ii r) := by
  cases l <;> cases o <;> cases r <;> cases i <;> rfl

/-- `PTree.xelements_remove`. -/
theorem xelements_remove (v : A) (m : t A) (i j : Pos)
    (h : get i m = some v) :
    ∃ l1 l2,
      xelements m j = l1 ++ (prev (prev_append i j), v) :: l2 ∧
      xelements (remove i m) j = l1 ++ l2 := by
  induction m using tree_ind generalizing i j with
  | empty => simp [get] at h
  | node l o r ihl ihr hne =>
    rw [gNode] at h
    simp only [remove_Node]
    cases i with
    | xH =>
      have ho : o = some v := h
      subst ho
      refine ⟨xelements l (.xO j), xelements r (.xI j), ?_, ?_⟩
      · rw [xelements_Node]
        simp [prev_append]
      · rw [xelements_Node]
        simp
    | xO ii =>
      obtain ⟨l1, l2, e1, e2⟩ := ihl ii (.xO j) h
      clear h hne ihl ihr
      refine ⟨l1,
        l2 ++ ((match o with | none => [] | some x => [(prev j, x)]) ++
               xelements r (.xI j)), ?_, ?_⟩
      · rw [xelements_Node, e1]
        simp [prev_append]
      · rw [xelements_Node, e2]
        simp
    | xI ii =>
      obtain ⟨l1, l2, e1, e2⟩ := ihr ii (.xI j) h
      clear h hne ihl ihr
      refine ⟨xelements l (.xO j) ++
        ((match o with | none => [] | some x => [(prev j, x)]) ++ l1),
        l2, ?_, ?_⟩
      · rw [xelements_Node, e1]
        simp [prev_append]
      · rw [xelements_Node, e2]
        simp

/-- `PTree.elements_remove`. -/
theorem elements_remove (i : Pos) (v : A) (m : t A)
    (h : get i m = some v) :
    ∃ l1 l2, elements m = l1 ++ (i, v) :: l2 ∧
      elements (remove i m) = l1 ++ l2 := by
  have := xelements_remove v m i .xH h
  rwa [prev_append_prev] at this

/-! ## Folding over a tree (`Maps.v` §"Folding over a tree") -/

/-- Fold with keys over a nonempty trie; `i` is the reversed path from the
    root. Mirrors `PTree.fold'`. -/
def fold' (f : B → Pos → A → B) : Pos → tree' A → B → B
  | i, Node001 r, v => fold' f (.xI i) r v
  | i, Node010 x, v => f v (prev i) x
  | i, Node011 x r, v => fold' f (.xI i) r (f v (prev i) x)
  | i, Node100 l, v => fold' f (.xO i) l v
  | i, Node101 l r, v => fold' f (.xI i) r (fold' f (.xO i) l v)
  | i, Node110 l x, v => f (fold' f (.xO i) l v) (prev i) x
  | i, Node111 l x r, v => fold' f (.xI i) r (f (fold' f (.xO i) l v) (prev i) x)

/-- `PTree.fold` — fold `f` over all bindings, in increasing key order. -/
def fold (f : B → Pos → A → B) (m : t A) (v : B) : B :=
  match m with
  | .Empty => v
  | .Nodes m' => fold' f .xH m' v

/-- `PTree.fold'_xelements'`. -/
theorem fold'_xelements' (f : B → Pos → A → B) (m : tree' A) (i : Pos)
    (v : B) (l : List (Pos × A)) :
    List.foldl (fun a p => f a p.1 p.2) (fold' f i m v) l =
    List.foldl (fun a p => f a p.1 p.2) v (xelements' m i l) := by
  induction m generalizing i v l with
  | Node001 r ih => exact ih (.xI i) v l
  | Node010 x => simp [fold', xelements']
  | Node011 x r ih => simp [fold', xelements', ih]
  | Node100 l' ih => exact ih (.xO i) v l
  | Node101 l' r ihl ihr => simp only [fold', xelements', ihl, ihr]
  | Node110 l' x ih =>
    simp only [fold', xelements']
    rw [← ih (.xO i) v ((prev i, x) :: l)]
    simp
  | Node111 l' x r ihl ihr =>
    simp only [fold', xelements', ihr]
    rw [← ihl (.xO i) v ((prev i, x) :: xelements' r (.xI i) l)]
    simp

/-- `PTree.fold_spec`. -/
theorem fold_spec (f : B → Pos → A → B) (v : B) (m : t A) :
    fold f m v = List.foldl (fun a p => f a p.1 p.2) v (elements m) := by
  cases m with
  | Empty => rfl
  | Nodes m' =>
    simpa [fold, elements, xelements] using fold'_xelements' f m' .xH v []

/-- Fold over the values only, in increasing key order. Mirrors
    `PTree.fold1'`. -/
def fold1' (f : B → A → B) : tree' A → B → B
  | Node001 r, v => fold1' f r v
  | Node010 x, v => f v x
  | Node011 x r, v => fold1' f r (f v x)
  | Node100 l, v => fold1' f l v
  | Node101 l r, v => fold1' f r (fold1' f l v)
  | Node110 l x, v => f (fold1' f l v) x
  | Node111 l x r, v => fold1' f r (f (fold1' f l v) x)

/-- `PTree.fold1` — like `fold`, but the folded function ignores the keys. -/
def fold1 (f : B → A → B) (m : t A) (v : B) : B :=
  match m with
  | .Empty => v
  | .Nodes m' => fold1' f m' v

/-- `PTree.fold1'_xelements'`. -/
theorem fold1'_xelements' (f : B → A → B) (m : tree' A) (i : Pos)
    (v : B) (l : List (Pos × A)) :
    List.foldl (fun a p => f a p.2) (fold1' f m v) l =
    List.foldl (fun a p => f a p.2) v (xelements' m i l) := by
  induction m generalizing i v l with
  | Node001 r ih => exact ih (.xI i) v l
  | Node010 x => simp [fold1', xelements']
  | Node011 x r ih =>
    simp only [fold1', xelements', List.foldl_cons]
    exact ih (.xI i) (f v x) l
  | Node100 l' ih => exact ih (.xO i) v l
  | Node101 l' r ihl ihr =>
    simp only [fold1', xelements']
    rw [ihr (.xI i) (fold1' f l' v) l, ihl (.xO i) v (xelements' r (.xI i) l)]
  | Node110 l' x ih =>
    simp only [fold1', xelements']
    rw [← ih (.xO i) v ((prev i, x) :: l)]
    simp
  | Node111 l' x r ihl ihr =>
    simp only [fold1', xelements', ihr (.xI i)]
    rw [← ihl (.xO i) v ((prev i, x) :: xelements' r (.xI i) l)]
    simp

/-- `PTree.fold1_spec`. -/
theorem fold1_spec (f : B → A → B) (v : B) (m : t A) :
    fold1 f m v = List.foldl (fun a p => f a p.2) v (elements m) := by
  cases m with
  | Empty => rfl
  | Nodes m' =>
    simpa [fold1, elements, xelements] using fold1'_xelements' f m' .xH v []

end PTree

/-! ## The `PMap` module (`Maps.v` §"An implementation of maps over type
    positive"): total maps over positive keys, represented as a default
    value plus a `PTree` of exceptions. -/

namespace PMap

/-- `PMap.elt` — the type of keys. -/
abbrev elt := Pos

/-- `PMap.elt_eq`: decidable equality on keys. -/
abbrev elt_eq : DecidableEq elt := inferInstance

/-- `PMap.t` — total maps: default value paired with a trie of overrides. -/
abbrev t (A : Type u) : Type u := A × PTree.t A

/-- `PMap.init` — the constant map. -/
def init (x : A) : t A := (x, PTree.empty A)

/-- `PMap.get`. -/
def get (i : Pos) (m : t A) : A :=
  match PTree.get i m.2 with
  | some x => x
  | none => m.1

/-- `PMap.set`. -/
def set (i : Pos) (x : A) (m : t A) : t A := (m.1, PTree.set i x m.2)

/-- `PMap.gi`. -/
@[simp] theorem gi (i : Pos) (x : A) : get i (init x) = x := rfl

/-- `PMap.gss`. -/
theorem gss (i : Pos) (x : A) (m : t A) : get i (set i x m) = x := by
  simp [get, set, PTree.gss]

/-- `PMap.gso`. -/
theorem gso (i j : Pos) (x : A) (m : t A) (h : i ≠ j) :
    get i (set j x m) = get i m := by
  simp [get, set, PTree.gso i j x m.2 h]

/-- `PMap.gsspec`. -/
theorem gsspec (i j : Pos) (x : A) (m : t A) :
    get i (set j x m) = if i = j then x else get i m := by
  by_cases e : i = j
  · subst e; simp [gss]
  · simp [e, gso i j x m e]

/-- `PMap.gsident`. -/
theorem gsident (i j : Pos) (m : t A) :
    get j (set i (get i m) m) = get j m := by
  by_cases e : j = i
  · subst e; exact gss ..
  · exact gso j i (get i m) m e

/-- `PMap.map`. -/
def map (f : A → B) (m : t A) : t B := (f m.1, PTree.map1 f m.2)

/-- `PMap.gmap`. -/
theorem gmap (f : A → B) (i : Pos) (m : t A) :
    get i (map f m) = f (get i m) := by
  unfold get map
  rw [PTree.gmap1]
  cases PTree.get i m.2 <;> rfl

/-- `PMap.set2`: the second write to a key wins. -/
theorem set2 (i : Pos) (x y : A) (m : t A) :
    set i y (set i x m) = set i y m := by
  simp [set, PTree.set2]

end PMap

/-! ## Maps over types with an injective positive index

This is the Lean counterpart of CompCert's `INDEXED_TYPE` and `IMap`
functor.  Keeping the index injection as data makes the construction usable
for later key types without reproducing the map proofs. -/

/-- A key type equipped with an injective encoding into positive numbers. -/
structure IndexedType where
  Key : Type u
  index : Key → Pos
  index_injective : Function.Injective index
  keyDecidableEq : DecidableEq Key

namespace IMap

variable (X : IndexedType.{u})

abbrev elt := X.Key
abbrev t (_X : IndexedType.{u}) (A : Type v) := PMap.t A

instance : DecidableEq X.Key := X.keyDecidableEq

def init (x : A) : t X A := PMap.init x
def get (i : X.Key) (m : t X A) : A := PMap.get (X.index i) m
def set (i : X.Key) (x : A) (m : t X A) : t X A :=
  PMap.set (X.index i) x m
def map (f : A → B) (m : t X A) : t X B := PMap.map f m

@[simp] theorem gi (x : A) (i : X.Key) : get X i (init X x) = x := PMap.gi ..

theorem gss (i : X.Key) (x : A) (m : t X A) :
    get X i (set X i x m) = x := PMap.gss ..

theorem gso (i j : X.Key) (x : A) (m : t X A) (h : i ≠ j) :
    get X i (set X j x m) = get X i m := by
  apply PMap.gso
  exact fun e => h (X.index_injective e)

theorem gsspec (i j : X.Key) (x : A) (m : t X A) :
    get X i (set X j x m) = if i = j then x else get X i m := by
  by_cases h : i = j
  · subst j; simp [gss]
  · simp [h, gso X i j x m h]

theorem gmap (f : A → B) (i : X.Key) (m : t X A) :
    get X i (map X f m) = f (get X i m) := PMap.gmap ..

theorem set2 (i : X.Key) (x y : A) (m : t X A) :
    set X i y (set X i x m) = set X i y m := PMap.set2 ..

end IMap

namespace ZIndexed

/-- CompCert's injective encoding of signed integers as positives. -/
def index : Int → Pos
  | .ofNat n => match n with
    | 0 => .xH
    | n + 1 => .xO (Pos.ofNat (n + 1))
  | .negSucc n => .xI (Pos.ofNat (n + 1))

private theorem ofNat_toNat_succ (n : Nat) :
    (Pos.ofNat (n + 1)).toNat = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Pos.ofNat, Pos.toNat_succ, ih]

theorem index_injective : Function.Injective index := by
  intro x y h
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      cases m with
      | zero => cases n <;> simp_all [index]
      | succ m =>
        cases n with
        | zero => simp [index] at h
        | succ n =>
          simp only [index, Pos.xO.injEq] at h
          have hn := congrArg Pos.toNat h
          simp only [ofNat_toNat_succ] at hn
          have : m = n := by omega
          subst n
          rfl
    | negSucc n => cases m <;> simp [index] at h
  | negSucc m =>
    cases y with
    | ofNat n => cases n <;> simp [index] at h
    | negSucc n =>
      simp only [index, Pos.xI.injEq] at h
      have hn := congrArg Pos.toNat h
      simp only [ofNat_toNat_succ] at hn
      have : m = n := by omega
      subst n
      rfl

def type : IndexedType where
  Key := Int
  index := index
  index_injective := index_injective
  keyDecidableEq := inferInstance

end ZIndexed

/-! `ZMap`, CompCert's total maps indexed by mathematical integers. -/
namespace ZMap

abbrev t (A : Type u) := IMap.t ZIndexed.type A
def init (x : A) : t A := IMap.init ZIndexed.type x
def get (i : Int) (m : t A) : A := IMap.get ZIndexed.type i m
def set (i : Int) (x : A) (m : t A) : t A := IMap.set ZIndexed.type i x m
def map (f : A → B) (m : t A) : t B := IMap.map ZIndexed.type f m

@[simp] theorem gi (x : A) (i : Int) : get i (init x) = x := IMap.gi ..
theorem gss (i : Int) (x : A) (m : t A) : get i (set i x m) = x := IMap.gss ..
theorem gso (i j : Int) (x : A) (m : t A) (h : i ≠ j) :
    get i (set j x m) = get i m := IMap.gso _ _ _ _ _ h
theorem gsspec (i j : Int) (x : A) (m : t A) :
    get i (set j x m) = if i = j then x else get i m := IMap.gsspec ..
theorem gmap (f : A → B) (i : Int) (m : t A) :
    get i (map f m) = f (get i m) := IMap.gmap ..
theorem set2 (i : Int) (x y : A) (m : t A) :
    set i y (set i x m) = set i y m := IMap.set2 ..

end ZMap

end LCC
