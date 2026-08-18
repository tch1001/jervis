/-
  LCC — Lean C Compiler
  Port of CompCert `lib/Lattice.v` — constructions of semi-lattices, the
  order-theoretic backbone of the dataflow-analysis framework (Kildall).

  Coq rendering vs. Lean rendering:
  - The module types `SEMILATTICE` / `SEMILATTICE_WITH_TOP` become the
    typeclasses `SemiLattice` / `SemiLatticeWithTop` (carrier, `eq`, `beq`,
    `ge`, `bot`, `lub`, and the axioms as fields).
  - The functors become instances (`LBoolean`, `LFlat`, `LProd`, `LOption`,
    `LPMap1`, `LPMap`); auxiliary operations (`get`, `set`, `gsspec`, …)
    live in namespaces named after the Coq module.

  Not ported:
  - The sharing-based `combine` inside `LPMap1` (`xcombine` with the
    `Same/Same1/Same2/Changed` result type, `Node_combine_l/r/2`): it is a
    performance optimization that reuses subtrees of its arguments; our
    `PTree.combine` is characterized by `PTree.gcombine` *up to equality*
    (Lattice.v only gets `opt_eq`), so `lub` uses it directly and the
    `gcombine`/`ge_lub_*` proofs shrink accordingly.
    -- TODO: port the sharing `combine` if solver performance warrants.

  Note: `LProd` is not in Lattice.v (CompCert has no product functor); it is
  the standard componentwise product, added here because backend clients
  pair lattices (task requirement).
-/
import LCC.Lib.Maps
import LCC.Lib.FSetAVLplus

namespace LCC

/-! ## Signatures of semi-lattices (`Lattice.SEMILATTICE`,
    `Lattice.SEMILATTICE_WITH_TOP`) -/

/-- `Lattice.SEMILATTICE`: a type equipped with an equivalence relation
    `eq`, a sound boolean equivalence test `beq`, a preorder `ge`, a
    smallest element `bot`, and an upper-bound operation `lub`.
    As in CompCert, `lub` is *not* required to be the least upper bound. -/
class SemiLattice (α : Type u) where
  eq : α → α → Prop
  eq_refl : ∀ x, eq x x
  eq_sym : ∀ x y, eq x y → eq y x
  eq_trans : ∀ x y z, eq x y → eq y z → eq x z
  beq : α → α → Bool
  beq_correct : ∀ x y, beq x y = true → eq x y
  ge : α → α → Prop
  ge_refl : ∀ x y, eq x y → ge x y
  ge_trans : ∀ x y z, ge x y → ge y z → ge x z
  bot : α
  ge_bot : ∀ x, ge x bot
  lub : α → α → α
  ge_lub_left : ∀ x y, ge (lub x y) x
  ge_lub_right : ∀ x y, ge (lub x y) y

/-- `Lattice.SEMILATTICE_WITH_TOP`: a semi-lattice with a greatest
    element `top`. -/
class SemiLatticeWithTop (α : Type u) extends SemiLattice α where
  top : α
  ge_top : ∀ x, ge top x

/-! ## Semi-lattice over finite sets (`Lattice.LFSet`) -/

namespace LFSet

variable {A : Type u} [OrderedType A]

/-- Carrier of `Lattice.LFSet`. -/
abbrev t (A : Type u) [OrderedType A] := FSetAVLplus.t A

/-- `LFSet.eq`: extensional set equality. -/
def eq (x y : t A) : Prop := FSetAVLplus.Equal x y

/-- `LFSet.eq_refl`. -/
theorem eq_refl (x : t A) : eq x x := FSetAVLplus.eq_refl x

/-- `LFSet.eq_sym`. -/
theorem eq_sym (x y : t A) (h : eq x y) : eq y x := FSetAVLplus.eq_sym h

/-- `LFSet.eq_trans`. -/
theorem eq_trans (x y z : t A) (hxy : eq x y) (hyz : eq y z) : eq x z :=
  FSetAVLplus.eq_trans hxy hyz

/-- `LFSet.beq`. -/
def beq (x y : t A) : Bool := FSetAVLplus.equal x y

/-- `LFSet.beq_correct`. -/
theorem beq_correct (x y : t A) (h : beq x y = true) : eq x y :=
  FSetAVLplus.equal_2 h

/-- `LFSet.ge`: reverse inclusion. -/
def ge (x y : t A) : Prop := FSetAVLplus.Subset y x

/-- `LFSet.ge_refl`. -/
theorem ge_refl (x y : t A) (h : eq x y) : ge x y := by
  intro a ha
  exact (h a).mpr ha

/-- `LFSet.ge_trans`. -/
theorem ge_trans (x y z : t A) (hxy : ge x y) (hyz : ge y z) : ge x z := by
  intro a ha
  exact hxy (hyz ha)

/-- `LFSet.bot`. -/
def bot : t A := FSetAVLplus.empty

/-- `LFSet.ge_bot`. -/
theorem ge_bot (x : t A) : ge x (bot : t A) := by
  intro a ha
  exact (FSetAVLplus.empty_1 ha).elim

/-- `LFSet.lub`: set union. -/
def lub (x y : t A) : t A := FSetAVLplus.union x y

/-- `LFSet.ge_lub_left`. -/
theorem ge_lub_left (x y : t A) : ge (lub x y) x := by
  intro a ha
  exact FSetAVLplus.union_2 ha

/-- `LFSet.ge_lub_right`. -/
theorem ge_lub_right (x y : t A) : ge (lub x y) y := by
  intro a ha
  exact FSetAVLplus.union_3 ha

/-- `Lattice.LFSet`: finite sets ordered by inclusion, with union as lub. -/
instance instSemiLattice : SemiLattice (t A) where
  eq := eq
  eq_refl := eq_refl
  eq_sym := eq_sym
  eq_trans := eq_trans
  beq := beq
  beq_correct := beq_correct
  ge := ge
  ge_refl := ge_refl
  ge_trans := ge_trans
  bot := bot
  ge_bot := ge_bot
  lub := lub
  ge_lub_left := ge_lub_left
  ge_lub_right := ge_lub_right

end LFSet

/-! ## Boolean semi-lattice (`Lattice.LBoolean`) -/

/-- `Lattice.LBoolean`: the two-point semi-lattice `false < true`. -/
instance LBoolean : SemiLatticeWithTop Bool where
  eq x y := x = y
  eq_refl _ := rfl
  eq_sym _ _ h := h.symm
  eq_trans _ _ _ h1 h2 := h1.trans h2
  beq x y := x == y
  beq_correct _ _ h := by simpa using h
  ge x y := x = y ∨ x = true
  ge_refl _ _ h := Or.inl h
  ge_trans x y z h1 h2 := by
    rcases h1 with rfl | rfl
    · exact h2
    · exact Or.inr rfl
  bot := false
  ge_bot x := by
    cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  lub x y := x || y
  ge_lub_left x y := by cases x <;> cases y <;> simp
  ge_lub_right x y := by cases x <;> cases y <;> simp
  top := true
  ge_top _ := Or.inr rfl

/-! ## Flat semi-lattice (`Lattice.LFlat`) -/

/-- Carrier of `Lattice.LFlat` (Coq `LFlat.t'`): a type with decidable
    equality complemented with a bottom and a top element, in the flat
    ordering `Bot < Inj x < Top`. -/
inductive LFlat (α : Type u) : Type u where
  | Bot : LFlat α
  | Inj : α → LFlat α
  | Top : LFlat α
  deriving Repr, DecidableEq

namespace LFlat

variable {α : Type u} [DecidableEq α]

/-- `LFlat.beq`. -/
def beq : LFlat α → LFlat α → Bool
  | .Bot, .Bot => true
  | .Inj u, .Inj v => decide (u = v)
  | .Top, .Top => true
  | _, _ => false

/-- `LFlat.beq_correct` (with `eq := Eq`, as in Lattice.v). -/
theorem beq_correct : ∀ x y : LFlat α, beq x y = true → x = y := by
  intro x y h
  cases x <;> cases y <;> first
    | rfl
    | exact Bool.noConfusion h
    | exact congrArg LFlat.Inj (of_decide_eq_true h)

/-- `LFlat.ge` (written out over all nine constructor pairs so the
    equations reduce without conditions). -/
def ge : LFlat α → LFlat α → Prop
  | .Bot, .Bot => True
  | .Bot, .Inj _ => False
  | .Bot, .Top => False
  | .Inj _, .Bot => True
  | .Inj a, .Inj b => a = b
  | .Inj _, .Top => False
  | .Top, .Bot => True
  | .Top, .Inj _ => True
  | .Top, .Top => True

omit [DecidableEq α] in
/-- `LFlat.ge_refl`. -/
theorem ge_refl : ∀ x y : LFlat α, x = y → ge x y := by
  intro x y h
  subst h
  cases x <;> trivial

omit [DecidableEq α] in
/-- `LFlat.ge_trans`. -/
theorem ge_trans : ∀ x y z : LFlat α, ge x y → ge y z → ge x z := by
  intro x y z h1 h2
  cases x <;> cases y <;> cases z <;> first
    | trivial
    | exact h1.elim
    | exact h2.elim
    | exact h1.trans h2

/-- `LFlat.lub`. -/
def lub : LFlat α → LFlat α → LFlat α
  | .Bot, .Bot => .Bot
  | .Bot, .Inj b => .Inj b
  | .Bot, .Top => .Top
  | .Inj a, .Bot => .Inj a
  | .Inj a, .Inj b => if a = b then .Inj a else .Top
  | .Inj _, .Top => .Top
  | .Top, .Bot => .Top
  | .Top, .Inj _ => .Top
  | .Top, .Top => .Top

/-- `LFlat.ge_lub_left`. -/
theorem ge_lub_left : ∀ x y : LFlat α, ge (lub x y) x := by
  intro x y
  cases x <;> cases y <;> try trivial
  rename_i a b
  show ge (if a = b then LFlat.Inj a else LFlat.Top) (LFlat.Inj a)
  by_cases h : a = b
  · rw [if_pos h]; exact rfl
  · rw [if_neg h]; trivial

/-- `LFlat.ge_lub_right`. -/
theorem ge_lub_right : ∀ x y : LFlat α, ge (lub x y) y := by
  intro x y
  cases x <;> cases y <;> try trivial
  rename_i a b
  show ge (if a = b then LFlat.Inj a else LFlat.Top) (LFlat.Inj b)
  by_cases h : a = b
  · rw [if_pos h]; exact h
  · rw [if_neg h]; trivial

/-- `Lattice.LFlat`: flat semi-lattice with top over a type with decidable
    equality (Coq functor argument `X: EQUALITY_TYPE`). -/
instance instSemiLatticeWithTop : SemiLatticeWithTop (LFlat α) where
  eq x y := x = y
  eq_refl _ := rfl
  eq_sym _ _ h := h.symm
  eq_trans _ _ _ h1 h2 := h1.trans h2
  beq := beq
  beq_correct := beq_correct
  ge := ge
  ge_refl := ge_refl
  ge_trans := ge_trans
  bot := .Bot
  ge_bot x := by cases x <;> trivial
  lub := lub
  ge_lub_left := ge_lub_left
  ge_lub_right := ge_lub_right
  top := .Top
  ge_top x := by cases x <;> trivial

end LFlat

/-! ## Product semi-lattice (`LProd` — not in Lattice.v, see header) -/

/-- `LProd`: componentwise product of two semi-lattices. -/
instance LProd [A : SemiLattice α] [B : SemiLattice β] :
    SemiLattice (α × β) where
  eq x y := A.eq x.1 y.1 ∧ B.eq x.2 y.2
  eq_refl _ := ⟨A.eq_refl _, B.eq_refl _⟩
  eq_sym x y h := ⟨A.eq_sym _ _ h.1, B.eq_sym _ _ h.2⟩
  eq_trans x y z h1 h2 :=
    ⟨A.eq_trans _ _ _ h1.1 h2.1, B.eq_trans _ _ _ h1.2 h2.2⟩
  beq x y := A.beq x.1 y.1 && B.beq x.2 y.2
  beq_correct x y h := by
    simp only [Bool.and_eq_true] at h
    exact ⟨A.beq_correct _ _ h.1, B.beq_correct _ _ h.2⟩
  ge x y := A.ge x.1 y.1 ∧ B.ge x.2 y.2
  ge_refl x y h := ⟨A.ge_refl _ _ h.1, B.ge_refl _ _ h.2⟩
  ge_trans x y z h1 h2 :=
    ⟨A.ge_trans _ _ _ h1.1 h2.1, B.ge_trans _ _ _ h1.2 h2.2⟩
  bot := (A.bot, B.bot)
  ge_bot _ := ⟨A.ge_bot _, B.ge_bot _⟩
  lub x y := (A.lub x.1 y.1, B.lub x.2 y.2)
  ge_lub_left _ _ := ⟨A.ge_lub_left _ _, B.ge_lub_left _ _⟩
  ge_lub_right _ _ := ⟨A.ge_lub_right _ _, B.ge_lub_right _ _⟩

/-- `LProd` with tops: the product of two semi-lattices with top. -/
instance LProdTop [A : SemiLatticeWithTop α] [B : SemiLatticeWithTop β] :
    SemiLatticeWithTop (α × β) where
  toSemiLattice := LProd
  top := (A.top, B.top)
  ge_top _ := ⟨A.ge_top _, B.ge_top _⟩

/-! ## Option semi-lattice (`Lattice.LOption`) -/

/-- `Lattice.LOption`: adds a top element (`none`) to a semi-lattice
    (elements injected via `some`). -/
instance LOption [L : SemiLattice α] : SemiLatticeWithTop (Option α) where
  eq x y :=
    match x, y with
    | none, none => True
    | none, some _ => False
    | some _, none => False
    | some x1, some y1 => L.eq x1 y1
  eq_refl x := by
    cases x
    · trivial
    · exact L.eq_refl _
  eq_sym x y h := by
    cases x <;> cases y
    · trivial
    · exact h.elim
    · exact h.elim
    · exact L.eq_sym _ _ h
  eq_trans x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> first
      | trivial
      | exact h1.elim
      | exact h2.elim
      | exact L.eq_trans _ _ _ h1 h2
  beq x y :=
    match x, y with
    | none, none => true
    | none, some _ => false
    | some _, none => false
    | some x1, some y1 => L.beq x1 y1
  beq_correct x y h := by
    cases x <;> cases y <;> first
      | trivial
      | exact Bool.noConfusion h
      | exact L.beq_correct _ _ h
  ge x y :=
    match x, y with
    | none, none => True
    | none, some _ => True
    | some _, none => False
    | some x1, some y1 => L.ge x1 y1
  ge_refl x y h := by
    cases x <;> cases y <;> first
      | trivial
      | exact h.elim
      | exact L.ge_refl _ _ h
  ge_trans x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> first
      | trivial
      | exact h1.elim
      | exact h2.elim
      | exact L.ge_trans _ _ _ h1 h2
  bot := some L.bot
  ge_bot x := by
    cases x
    · trivial
    · exact L.ge_bot _
  lub x y :=
    match x, y with
    | none, none => none
    | none, some _ => none
    | some _, none => none
    | some x1, some y1 => some (L.lub x1 y1)
  ge_lub_left x y := by
    cases x <;> cases y <;> first
      | trivial
      | exact L.ge_lub_left _ _
  ge_lub_right x y := by
    cases x <;> cases y <;> first
      | trivial
      | exact L.ge_lub_right _ _
  top := none
  ge_top x := by cases x <;> trivial

/-! ## Semi-lattice over maps, bottoms not smashed (`Lattice.LPMap1`) -/

namespace LPMap1

variable {α : Type u} [L : SemiLattice α]

/-- `LPMap1.get`: lookup, defaulting absent keys to `L.bot`. -/
def get (p : Pos) (x : PTree.t α) : α :=
  match PTree.get p x with
  | none => SemiLattice.bot
  | some v => v

/-- `LPMap1.set`: update; a `bot` value is stored as an absent binding. -/
def set (p : Pos) (v : α) (x : PTree.t α) : PTree.t α :=
  if SemiLattice.beq v (SemiLattice.bot : α) then PTree.remove p x
  else PTree.set p v x

/-- `LPMap1.get_bot`. -/
theorem get_bot (p : Pos) : get p (PTree.empty α) = (SemiLattice.bot : α) :=
  rfl

/-- `LPMap1.gsspec`. -/
theorem gsspec (p : Pos) (v : α) (x : PTree.t α) (q : Pos) :
    SemiLattice.eq (get q (set p v x)) (if q = p then v else get q x) := by
  unfold set
  by_cases hq : q = p
  · subst hq
    rw [if_pos rfl]
    by_cases hb : SemiLattice.beq v (SemiLattice.bot : α) = true
    · rw [if_pos hb]
      unfold get
      rw [PTree.grs]
      exact SemiLattice.eq_sym _ _ (SemiLattice.beq_correct _ _ hb)
    · rw [if_neg hb]
      unfold get
      rw [PTree.gss]
      exact SemiLattice.eq_refl v
  · rw [if_neg hq]
    by_cases hb : SemiLattice.beq v (SemiLattice.bot : α) = true
    · rw [if_pos hb]
      unfold get
      rw [PTree.gro q p x hq]
      exact SemiLattice.eq_refl _
    · rw [if_neg hb]
      unfold get
      rw [PTree.gso q p v x hq]
      exact SemiLattice.eq_refl _

/-- The combining function of `LPMap1.lub`. -/
def lub_fun : Option α → Option α → Option α
  | some u, some v => some (SemiLattice.lub u v)
  | some u, none => some u
  | none, some v => some v
  | none, none => none

/-- `LPMap1.lub`, via `PTree.combine` (see the header note on the
    unported sharing-based `combine` of Lattice.v). -/
def lub (x y : PTree.t α) : PTree.t α :=
  PTree.combine lub_fun x y

/-- `LPMap1.ge_lub_left` (stated pointwise through `get`). -/
theorem ge_lub_left (x y : PTree.t α) (p : Pos) :
    SemiLattice.ge (get p (lub x y)) (get p x) := by
  unfold lub get
  rw [PTree.gcombine lub_fun rfl]
  cases PTree.get p x <;> cases PTree.get p y
  · exact SemiLattice.ge_bot _
  · exact SemiLattice.ge_bot _
  · exact SemiLattice.ge_refl _ _ (SemiLattice.eq_refl _)
  · exact SemiLattice.ge_lub_left _ _

/-- `LPMap1.ge_lub_right` (stated pointwise through `get`). -/
theorem ge_lub_right (x y : PTree.t α) (p : Pos) :
    SemiLattice.ge (get p (lub x y)) (get p y) := by
  unfold lub get
  rw [PTree.gcombine lub_fun rfl]
  cases PTree.get p x <;> cases PTree.get p y
  · exact SemiLattice.ge_bot _
  · exact SemiLattice.ge_refl _ _ (SemiLattice.eq_refl _)
  · exact SemiLattice.ge_bot _
  · exact SemiLattice.ge_lub_right _ _

/-- `Lattice.LPMap1`: semi-lattice of finite maps from positives to a
    semi-lattice `L`, defaulting to `L.bot`; bottoms are not smashed. -/
instance instSemiLattice : SemiLattice (PTree.t α) where
  eq x y := ∀ p, SemiLattice.eq (get p x) (get p y)
  eq_refl x p := SemiLattice.eq_refl _
  eq_sym x y h p := SemiLattice.eq_sym _ _ (h p)
  eq_trans x y z h1 h2 p := SemiLattice.eq_trans _ _ _ (h1 p) (h2 p)
  beq x y := PTree.beq SemiLattice.beq x y
  beq_correct x y h p := by
    have hp := (PTree.beq_correct SemiLattice.beq x y).mp h p
    unfold get
    revert hp
    cases PTree.get p x <;> cases PTree.get p y <;> intro hp
    · exact SemiLattice.eq_refl _
    · exact hp.elim
    · exact hp.elim
    · exact SemiLattice.beq_correct _ _ hp
  ge x y := ∀ p, SemiLattice.ge (get p x) (get p y)
  ge_refl x y h p := SemiLattice.ge_refl _ _ (h p)
  ge_trans x y z h1 h2 p := SemiLattice.ge_trans _ _ _ (h1 p) (h2 p)
  bot := PTree.empty α
  ge_bot x p := SemiLattice.ge_bot _
  lub := lub
  ge_lub_left := ge_lub_left
  ge_lub_right := ge_lub_right

end LPMap1

/-! ## Semi-lattice over maps with top, bottoms smashed
    (`Lattice.LPMap`) -/

/-- Carrier of `Lattice.LPMap` (Coq `LPMap.t'`): either everything is
    `bot`, or the map is `top` except at finitely many keys. -/
inductive LPMap (α : Type u) : Type u where
  | Bot : LPMap α
  | Top_except : PTree.t α → LPMap α

namespace LPMap

variable {α : Type u} [L : SemiLatticeWithTop α]

/-- `LPMap.get`. -/
def get (p : Pos) : LPMap α → α
  | .Bot => SemiLattice.bot
  | .Top_except m =>
    match PTree.get p m with
    | none => SemiLatticeWithTop.top
    | some v => v

/-- `LPMap.set`: `bot` values smash the whole map to `Bot`; `top` values
    are stored as absent bindings. -/
def set (p : Pos) (v : α) : LPMap α → LPMap α
  | .Bot => .Bot
  | .Top_except m =>
    if SemiLattice.beq v (SemiLattice.bot : α) then .Bot
    else
      .Top_except
        (if SemiLattice.beq v (SemiLatticeWithTop.top : α) then
           PTree.remove p m
         else PTree.set p v m)

/-- `LPMap.get_bot`. -/
theorem get_bot (p : Pos) : get p (.Bot : LPMap α) = (SemiLattice.bot : α) :=
  rfl

/-- `LPMap.get_top`. -/
theorem get_top (p : Pos) :
    get p (.Top_except (PTree.empty α)) = (SemiLatticeWithTop.top : α) :=
  rfl

/-- `LPMap.gsspec`. -/
theorem gsspec (p : Pos) (v : α) (x : LPMap α) (q : Pos)
    (hx : x ≠ .Bot) (hv : ¬ SemiLattice.eq v (SemiLattice.bot : α)) :
    SemiLattice.eq (get q (set p v x)) (if q = p then v else get q x) := by
  cases x with
  | Bot => exact absurd rfl hx
  | Top_except m =>
    simp only [set]
    have hb : ¬ SemiLattice.beq v (SemiLattice.bot : α) = true := fun h =>
      hv (SemiLattice.beq_correct _ _ h)
    rw [if_neg hb]
    by_cases ht : SemiLattice.beq v (SemiLatticeWithTop.top : α) = true
    · rw [if_pos ht]
      by_cases hq : q = p
      · subst hq
        rw [if_pos rfl]
        simp only [get]
        rw [PTree.grs]
        exact SemiLattice.eq_sym _ _ (SemiLattice.beq_correct _ _ ht)
      · rw [if_neg hq]
        simp only [get]
        rw [PTree.gro q p m hq]
        exact SemiLattice.eq_refl _
    · rw [if_neg ht]
      by_cases hq : q = p
      · subst hq
        rw [if_pos rfl]
        simp only [get]
        rw [PTree.gss]
        exact SemiLattice.eq_refl _
      · rw [if_neg hq]
        simp only [get]
        rw [PTree.gso q p v m hq]
        exact SemiLattice.eq_refl _

/-- `LPMap.opt_lub`: the lub, with `top` results smashed to `none`. -/
def opt_lub (x y : α) : Option α :=
  if SemiLattice.beq (SemiLattice.lub x y) (SemiLatticeWithTop.top : α) then
    none
  else some (SemiLattice.lub x y)

/-- The combining function of `LPMap.lub` (default is `top`, so a `none`
    on either side lubs to `top`, i.e. `none`). -/
def lub_fun : Option α → Option α → Option α
  | some u, some v => opt_lub u v
  | some _, none => none
  | none, some _ => none
  | none, none => none

/-- `LPMap.lub`. -/
def lub : LPMap α → LPMap α → LPMap α
  | .Bot, y => y
  | .Top_except m, .Bot => .Top_except m
  | .Top_except m, .Top_except n => .Top_except (PTree.combine lub_fun m n)

/-- `LPMap.ge_lub_left` (stated pointwise through `get`). -/
theorem ge_lub_left (x y : LPMap α) (p : Pos) :
    SemiLattice.ge (get p (lub x y)) (get p x) := by
  cases x with
  | Bot => exact SemiLattice.ge_bot _
  | Top_except m =>
    cases y with
    | Bot => exact SemiLattice.ge_refl _ _ (SemiLattice.eq_refl _)
    | Top_except n =>
      show SemiLattice.ge (get p (.Top_except (PTree.combine lub_fun m n)))
        (get p (.Top_except m))
      simp only [get]
      rw [PTree.gcombine lub_fun rfl]
      cases PTree.get p m <;> cases PTree.get p n
      · exact SemiLatticeWithTop.ge_top _
      · exact SemiLatticeWithTop.ge_top _
      · exact SemiLatticeWithTop.ge_top _
      · rename_i u v
        show SemiLattice.ge
          (match opt_lub u v with
           | none => SemiLatticeWithTop.top
           | some w => w) u
        unfold opt_lub
        by_cases hb :
            SemiLattice.beq (SemiLattice.lub u v)
              (SemiLatticeWithTop.top : α) = true
        · rw [if_pos hb]; exact SemiLatticeWithTop.ge_top _
        · rw [if_neg hb]; exact SemiLattice.ge_lub_left _ _

/-- `LPMap.ge_lub_right` (stated pointwise through `get`). -/
theorem ge_lub_right (x y : LPMap α) (p : Pos) :
    SemiLattice.ge (get p (lub x y)) (get p y) := by
  cases x with
  | Bot => exact SemiLattice.ge_refl _ _ (SemiLattice.eq_refl _)
  | Top_except m =>
    cases y with
    | Bot => exact SemiLattice.ge_bot _
    | Top_except n =>
      show SemiLattice.ge (get p (.Top_except (PTree.combine lub_fun m n)))
        (get p (.Top_except n))
      simp only [get]
      rw [PTree.gcombine lub_fun rfl]
      cases PTree.get p m <;> cases PTree.get p n
      · exact SemiLatticeWithTop.ge_top _
      · exact SemiLatticeWithTop.ge_top _
      · exact SemiLatticeWithTop.ge_top _
      · rename_i u v
        show SemiLattice.ge
          (match opt_lub u v with
           | none => SemiLatticeWithTop.top
           | some w => w) v
        unfold opt_lub
        by_cases hb :
            SemiLattice.beq (SemiLattice.lub u v)
              (SemiLatticeWithTop.top : α) = true
        · rw [if_pos hb]; exact SemiLatticeWithTop.ge_top _
        · rw [if_neg hb]; exact SemiLattice.ge_lub_right _ _

/-- `Lattice.LPMap`: semi-lattice with top of finite maps from positives
    to a semi-lattice-with-top `L`, defaulting to `L.top`; bottoms are
    smashed. -/
instance instSemiLatticeWithTop : SemiLatticeWithTop (LPMap α) where
  eq x y := ∀ p, SemiLattice.eq (get p x) (get p y)
  eq_refl x p := SemiLattice.eq_refl _
  eq_sym x y h p := SemiLattice.eq_sym _ _ (h p)
  eq_trans x y z h1 h2 p := SemiLattice.eq_trans _ _ _ (h1 p) (h2 p)
  beq x y :=
    match x, y with
    | .Bot, .Bot => true
    | .Bot, .Top_except _ => false
    | .Top_except _, .Bot => false
    | .Top_except m, .Top_except n => PTree.beq SemiLattice.beq m n
  beq_correct x y h p := by
    cases x <;> cases y
    · exact SemiLattice.eq_refl _
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · rename_i m n
      have hp := (PTree.beq_correct (SemiLattice.beq (α := α)) m n).mp h p
      simp only [get]
      revert hp
      cases PTree.get p m <;> cases PTree.get p n <;> intro hp
      · exact SemiLattice.eq_refl _
      · exact hp.elim
      · exact hp.elim
      · exact SemiLattice.beq_correct _ _ hp
  ge x y := ∀ p, SemiLattice.ge (get p x) (get p y)
  ge_refl x y h p := SemiLattice.ge_refl _ _ (h p)
  ge_trans x y z h1 h2 p := SemiLattice.ge_trans _ _ _ (h1 p) (h2 p)
  bot := .Bot
  ge_bot x p := SemiLattice.ge_bot _
  lub := lub
  ge_lub_left := ge_lub_left
  ge_lub_right := ge_lub_right
  top := .Top_except (PTree.empty α)
  ge_top x p := SemiLatticeWithTop.ge_top _

end LPMap

end LCC
