/-
  LCC — Lean C Compiler
  Port of CompCert `lib/UnionFind.v` — a persistent union-find (Tarjan)
  data structure.

  Coq's file defines a functor `UF (M: MAP) : UNIONFIND` over an abstract
  module `M` of finite maps. The only instantiation in all of CompCert is
  `Module U := UnionFind.UF(PTree)` (backend/Tunneling.v), so we port the
  functor pre-instantiated at `M := PTree`, `elt := Pos` (`M.elt_eq`
  becomes `Pos`'s `DecidableEq`); the module type `UNIONFIND`'s axioms
  become the theorems below, in the source order of the functor body.

  Representation (from the Coq comments): a partition of `Pos` into
  equivalence classes is a map `m`; `PTree.get a m = some a'` means `a`
  is in the same class as `a'`; `= none` means `a` is the canonical
  representative of its class. The parent links must form no cycle: the
  well-foundedness witness `mwf` is a *field* of the structure, exactly
  as in Coq's `Record unionfind := mk { m: M.t elt; mwf: well_founded
  (order m) }`.

  `repr` and `pathlen` recurse along the parent chain, which is not
  structural: Coq defines them as `Fix uf.(mwf) _ F_repr` /
  `F_pathlen`, and `find_x` as `Program Fixpoint ... {wf (order
  uf.(m))}`. We mirror this with `WellFounded.fix uf.mwf`; Coq's
  `Fix_eq`-based unrolling lemmas (`repr_unroll`, `pathlen_unroll`)
  become `WellFounded.fix_eq`. Coq's `getlink` (a sumor-typed lookup
  that hands the recursive call the link equation) is subsumed by Lean's
  dependent `match h : PTree.get a uf.m` patterns.

  Coq's Sections IDENTIFY and COMPRESS parameterize by hypotheses
  (`a_canon`, `not_same_class`, resp. `a_diff_b`, `a_repr_b`); these
  become explicit arguments of `identify`/`compress` and their lemmas.

  Lean-only helpers (no Coq counterpart): `identify_m`, `compress_m`
  (definitional `.m` projections, stated for `rw`), and
  `pathlen_identify` (the inner well-founded induction of Coq's
  `pathlen_merge` proof, factored out as a lemma).
-/
import LCC.Lib.Coqlib
import LCC.Lib.Maps

namespace LCC

namespace UF

/-- `UnionFind.UF.order`: the ordering over `Pos` induced by the map
    `m`: `order m a a'` iff `a'` links to `a`, i.e.
    `PTree.get a' m = some a`. This ordering must be well founded. -/
def order (m : PTree.t Pos) (a a' : Pos) : Prop :=
  PTree.get a' m = some a

/-- `UnionFind.UF.unionfind` (record `mk { m; mwf }`) a.k.a.
    `UF.t`: a forest of parent links together with the proof that they
    are acyclic (well-founded). -/
structure t where
  m : PTree.t Pos
  mwf : WellFounded (order m)

/-! ### The canonical representative of an element (`Section REPR`) -/

/-- `UF.repr` (via `UF.F_repr` and `Fix uf.(mwf)`): the canonical
    representative of `a`, by well-founded recursion on the parent
    chain. -/
def repr (uf : t) (a : Pos) : Pos :=
  WellFounded.fix uf.mwf
    (fun a rec =>
      match h : PTree.get a uf.m with
      | some a' => rec a' h
      | none => a)
    a

/-- `UF.repr_unroll`. -/
theorem repr_unroll (uf : t) (a : Pos) :
    repr uf a =
      match _h : PTree.get a uf.m with
      | some a' => repr uf a'
      | none => a := by
  unfold repr
  rw [WellFounded.fix_eq]

/-- `UF.repr_none`. -/
theorem repr_none (uf : t) (a : Pos) (h : PTree.get a uf.m = none) :
    repr uf a = a := by
  rw [repr_unroll]
  split
  · rename_i a' hg
    rw [h] at hg
    exact nomatch hg
  · rfl

/-- `UF.repr_some`. -/
theorem repr_some (uf : t) (a a' : Pos) (h : PTree.get a uf.m = some a') :
    repr uf a = repr uf a' := by
  rw [repr_unroll]
  split
  · rename_i b hg
    rw [h] at hg
    injection hg with hg
    rw [hg]
  · rename_i hg
    rw [h] at hg
    exact nomatch hg

/-- `UF.repr_res_none`: the representative has no parent link. -/
theorem repr_res_none (uf : t) (a : Pos) :
    PTree.get (repr uf a) uf.m = none := by
  refine WellFounded.induction uf.mwf
    (C := fun a => PTree.get (repr uf a) uf.m = none) a fun x ih => ?_
  rw [repr_unroll]
  split
  · rename_i a' hg
    exact ih a' hg
  · rename_i hg
    exact hg

/-- `UF.repr_canonical`. -/
theorem repr_canonical (uf : t) (a : Pos) :
    repr uf (repr uf a) = repr uf a :=
  repr_none uf (repr uf a) (repr_res_none uf a)

/-- `UF.repr_some_diff`: a linked element differs from the
    representative of its parent. -/
theorem repr_some_diff (uf : t) (a a' : Pos)
    (h : PTree.get a uf.m = some a') : a ≠ repr uf a' := by
  intro hc
  have h1 : repr uf a = a := (repr_some uf a a' h).trans hc.symm
  have h2 : PTree.get a uf.m = none := h1 ▸ repr_res_none uf a
  rw [h2] at h
  exact nomatch h

/-! ### Equivalence classes -/

/-- `UF.sameclass`. -/
def sameclass (uf : t) (a b : Pos) : Prop := repr uf a = repr uf b

/-- `UF.sameclass_refl`. -/
theorem sameclass_refl (uf : t) (a : Pos) : sameclass uf a a := rfl

/-- `UF.sameclass_sym`. -/
theorem sameclass_sym (uf : t) (a b : Pos) (h : sameclass uf a b) :
    sameclass uf b a := Eq.symm h

/-- `UF.sameclass_trans`. -/
theorem sameclass_trans (uf : t) (a b c : Pos)
    (h1 : sameclass uf a b) (h2 : sameclass uf b c) : sameclass uf a c :=
  Eq.trans h1 h2

/-- `UF.sameclass_repr`. -/
theorem sameclass_repr (uf : t) (a : Pos) : sameclass uf a (repr uf a) :=
  (repr_canonical uf a).symm

/-! ### The empty union-find (each element in its own class) -/

/-- `UF.wf_empty`. -/
theorem wf_empty : WellFounded (order (PTree.empty Pos)) := by
  refine ⟨fun a => Acc.intro a fun b hb => ?_⟩
  simp [order] at hb

/-- `UF.empty`. -/
def empty : t := ⟨PTree.empty Pos, wf_empty⟩

/-- `UF.repr_empty`. -/
theorem repr_empty (a : Pos) : repr empty a = a :=
  repr_none empty a (PTree.gempty Pos a)

/-- `UF.sameclass_empty`. -/
theorem sameclass_empty (a b : Pos) (h : sameclass empty a b) : a = b := by
  have h' : repr empty a = repr empty b := h
  rwa [repr_empty, repr_empty] at h'

/-! ### Merging two equivalence classes (`Section IDENTIFY`)

    Coq's section variables `uf a b` with hypotheses
    `a_canon : M.get a uf.(m) = None` and
    `not_same_class : repr uf b <> a` become explicit arguments. -/

/-- `UF.identify_order`. -/
theorem identify_order (uf : t) (a b : Pos)
    (a_canon : PTree.get a uf.m = none) (x y : Pos) :
    order (PTree.set a b uf.m) y x ↔ order uf.m y x ∨ (x = a ∧ y = b) := by
  constructor
  · intro h
    have h' : PTree.get x (PTree.set a b uf.m) = some y := h
    rw [PTree.gsspec] at h'
    by_cases hx : x = a
    · rw [if_pos hx] at h'
      injection h' with h'
      exact .inr ⟨hx, h'.symm⟩
    · rw [if_neg hx] at h'
      exact .inl h'
  · intro h
    show PTree.get x (PTree.set a b uf.m) = some y
    rw [PTree.gsspec]
    rcases h with h | ⟨hx, hy⟩
    · have h' : PTree.get x uf.m = some y := h
      have hxa : x ≠ a := by
        intro hc
        rw [hc, a_canon] at h'
        exact nomatch h'
      rw [if_neg hxa]
      exact h'
    · subst hx
      subst hy
      rw [if_pos rfl]

/-- `UF.identify_Acc_b`. -/
theorem identify_Acc_b (uf : t) (a b : Pos)
    (a_canon : PTree.get a uf.m = none) :
    ∀ x, Acc (order uf.m) x → repr uf x ≠ a →
      Acc (order (PTree.set a b uf.m)) x := by
  intro x hacc
  induction hacc with
  | intro x _ ih =>
    intro hx
    constructor
    intro y hy
    rcases (identify_order uf a b a_canon x y).mp hy with h | ⟨hxa, _⟩
    · refine ih y h ?_
      rw [← repr_some uf x y h]
      exact hx
    · exfalso
      apply hx
      rw [hxa]
      exact repr_none uf a a_canon

/-- `UF.identify_Acc`. -/
theorem identify_Acc (uf : t) (a b : Pos)
    (a_canon : PTree.get a uf.m = none) (not_same_class : repr uf b ≠ a) :
    ∀ x, Acc (order uf.m) x → Acc (order (PTree.set a b uf.m)) x := by
  intro x hacc
  induction hacc with
  | intro x _ ih =>
    constructor
    intro y hy
    rcases (identify_order uf a b a_canon x y).mp hy with h | ⟨_, hyb⟩
    · exact ih y h
    · rw [hyb]
      exact identify_Acc_b uf a b a_canon b (uf.mwf.apply b) not_same_class

/-- `UF.identify_wf`. -/
theorem identify_wf (uf : t) (a b : Pos)
    (a_canon : PTree.get a uf.m = none) (not_same_class : repr uf b ≠ a) :
    WellFounded (order (PTree.set a b uf.m)) :=
  ⟨fun x => identify_Acc uf a b a_canon not_same_class x (uf.mwf.apply x)⟩

/-- `UF.identify`: link canonical `a` to `b` (from a different class). -/
def identify (uf : t) (a b : Pos)
    (a_canon : PTree.get a uf.m = none) (not_same_class : repr uf b ≠ a) :
    t :=
  ⟨PTree.set a b uf.m, identify_wf uf a b a_canon not_same_class⟩

/-- Definitional `.m` projection of `identify` (Lean-only, for `rw`). -/
@[simp] theorem identify_m (uf : t) (a b : Pos)
    (a_canon : PTree.get a uf.m = none) (not_same_class : repr uf b ≠ a) :
    (identify uf a b a_canon not_same_class).m = PTree.set a b uf.m := rfl

/-- `UF.repr_identify_1`. -/
theorem repr_identify_1 (uf : t) (a b : Pos)
    (a_canon : PTree.get a uf.m = none) (nsc : repr uf b ≠ a) :
    ∀ x, repr uf x ≠ a → repr (identify uf a b a_canon nsc) x = repr uf x := by
  intro x0
  refine WellFounded.induction uf.mwf
    (C := fun x => repr uf x ≠ a →
      repr (identify uf a b a_canon nsc) x = repr uf x) x0 fun x ih => ?_
  intro hx
  cases hg : PTree.get x uf.m with
  | some a' =>
    have hxa : x ≠ a := by
      intro hc
      rw [hc, a_canon] at hg
      exact nomatch hg
    have hrx : repr uf x = repr uf a' := repr_some uf x a' hg
    rw [repr_some (identify uf a b a_canon nsc) x a'
        (by rw [identify_m, PTree.gsspec, if_neg hxa]; exact hg),
      ih a' hg (hrx ▸ hx)]
    exact hrx.symm
  | none =>
    have hxa : x ≠ a := by
      intro hc
      apply hx
      rw [hc]
      exact repr_none uf a a_canon
    rw [repr_none (identify uf a b a_canon nsc) x
        (by rw [identify_m, PTree.gsspec, if_neg hxa]; exact hg),
      repr_none uf x hg]

/-- `UF.repr_identify_2`. -/
theorem repr_identify_2 (uf : t) (a b : Pos)
    (a_canon : PTree.get a uf.m = none) (nsc : repr uf b ≠ a) :
    ∀ x, repr uf x = a → repr (identify uf a b a_canon nsc) x = repr uf b := by
  intro x0
  refine WellFounded.induction uf.mwf
    (C := fun x => repr uf x = a →
      repr (identify uf a b a_canon nsc) x = repr uf b) x0 fun x ih => ?_
  intro hx
  cases hg : PTree.get x uf.m with
  | some a' =>
    have hxa : x ≠ a := by
      intro hc
      rw [hc, a_canon] at hg
      exact nomatch hg
    have hrx : repr uf x = repr uf a' := repr_some uf x a' hg
    rw [repr_some (identify uf a b a_canon nsc) x a'
        (by rw [identify_m, PTree.gsspec, if_neg hxa]; exact hg)]
    exact ih a' hg (hrx ▸ hx)
  | none =>
    have hxa : x = a := (repr_none uf x hg).symm.trans hx
    rw [repr_some (identify uf a b a_canon nsc) x b
        (by rw [identify_m, hxa]; exact PTree.gss a b uf.m)]
    exact repr_identify_1 uf a b a_canon nsc b nsc

/-! ### Union -/

/-- `UF.union_not_same_class`. -/
theorem union_not_same_class (uf : t) (a b : Pos)
    (h : repr uf a ≠ repr uf b) : repr uf (repr uf b) ≠ repr uf a := by
  rw [repr_canonical]
  exact fun hc => h hc.symm

/-- `UF.union`: merge the classes of `a` and `b`, linking `repr a` to
    `repr b`. -/
def union (uf : t) (a b : Pos) : t :=
  if h : repr uf a = repr uf b then uf
  else identify uf (repr uf a) (repr uf b) (repr_res_none uf a)
    (union_not_same_class uf a b h)

/-- `UF.repr_union_1`. -/
theorem repr_union_1 (uf : t) (a b x : Pos) (h : repr uf x ≠ repr uf a) :
    repr (union uf a b) x = repr uf x := by
  unfold union
  by_cases hab : repr uf a = repr uf b
  · rw [dif_pos hab]
  · rw [dif_neg hab]
    exact repr_identify_1 uf (repr uf a) (repr uf b)
      (repr_res_none uf a) (union_not_same_class uf a b hab) x h

/-- `UF.repr_union_2`. -/
theorem repr_union_2 (uf : t) (a b x : Pos) (h : repr uf x = repr uf a) :
    repr (union uf a b) x = repr uf b := by
  unfold union
  by_cases hab : repr uf a = repr uf b
  · rw [dif_pos hab, h, hab]
  · rw [dif_neg hab]
    exact (repr_identify_2 uf (repr uf a) (repr uf b)
      (repr_res_none uf a) (union_not_same_class uf a b hab) x h).trans
      (repr_canonical uf b)

/-- `UF.repr_union_3`. -/
theorem repr_union_3 (uf : t) (a b : Pos) :
    repr (union uf a b) b = repr uf b := by
  by_cases hab : repr uf a = repr uf b
  · unfold union
    rw [dif_pos hab]
  · exact repr_union_1 uf a b b fun hc => hab hc.symm

/-- `UF.sameclass_union_1`. -/
theorem sameclass_union_1 (uf : t) (a b : Pos) :
    sameclass (union uf a b) a b := by
  show repr (union uf a b) a = repr (union uf a b) b
  rw [repr_union_2 uf a b a rfl, repr_union_3]

/-- `UF.sameclass_union_2`. -/
theorem sameclass_union_2 (uf : t) (a b x y : Pos)
    (h : sameclass uf x y) : sameclass (union uf a b) x y := by
  have h' : repr uf x = repr uf y := h
  show repr (union uf a b) x = repr (union uf a b) y
  by_cases hx : repr uf x = repr uf a
  · rw [repr_union_2 uf a b x hx, repr_union_2 uf a b y (h'.symm.trans hx)]
  · rw [repr_union_1 uf a b x hx,
      repr_union_1 uf a b y fun hc => hx (h'.trans hc)]
    exact h'

/-- `UF.sameclass_union_3`. -/
theorem sameclass_union_3 (uf : t) (a b x y : Pos)
    (h : sameclass (union uf a b) x y) :
    sameclass uf x y ∨
      (sameclass uf x a ∧ sameclass uf y b) ∨
      (sameclass uf x b ∧ sameclass uf y a) := by
  have h' : repr (union uf a b) x = repr (union uf a b) y := h
  by_cases hx : repr uf x = repr uf a <;> by_cases hy : repr uf y = repr uf a
  · exact .inl (show repr uf x = repr uf y from hx.trans hy.symm)
  · rw [repr_union_2 uf a b x hx, repr_union_1 uf a b y hy] at h'
    exact .inr (.inl ⟨hx, h'.symm⟩)
  · rw [repr_union_1 uf a b x hx, repr_union_2 uf a b y hy] at h'
    exact .inr (.inr ⟨h', hy⟩)
  · rw [repr_union_1 uf a b x hx, repr_union_1 uf a b y hy] at h'
    exact .inl h'

/-! ### Merge -/

/-- `UF.merge`: like `union`, but links `repr a` directly to `b` (not
    to `repr b`), lengthening `b`'s path by one — see `pathlen_merge`.
    Same classes as `union` (`repr_merge`, `sameclass_merge`). -/
def merge (uf : t) (a b : Pos) : t :=
  if h : repr uf a = repr uf b then uf
  else identify uf (repr uf a) b (repr_res_none uf a) fun hc => h hc.symm

/-- `UF.repr_merge`. -/
theorem repr_merge (uf : t) (a b x : Pos) :
    repr (merge uf a b) x = repr (union uf a b) x := by
  unfold merge union
  by_cases hab : repr uf a = repr uf b
  · rw [dif_pos hab, dif_pos hab]
  · simp only [dif_neg hab]
    by_cases hx : repr uf x = repr uf a
    · rw [repr_identify_2 uf (repr uf a) b (repr_res_none uf a)
          (fun hc => hab hc.symm) x hx,
        repr_identify_2 uf (repr uf a) (repr uf b) (repr_res_none uf a)
          (union_not_same_class uf a b hab) x hx]
      exact (repr_canonical uf b).symm
    · rw [repr_identify_1 uf (repr uf a) b (repr_res_none uf a)
          (fun hc => hab hc.symm) x hx,
        repr_identify_1 uf (repr uf a) (repr uf b) (repr_res_none uf a)
          (union_not_same_class uf a b hab) x hx]

/-- `UF.sameclass_merge`. -/
theorem sameclass_merge (uf : t) (a b x y : Pos) :
    sameclass (merge uf a b) x y ↔ sameclass (union uf a b) x y := by
  constructor <;> intro h
  · show repr (union uf a b) x = repr (union uf a b) y
    rw [← repr_merge uf a b x, ← repr_merge uf a b y]
    exact h
  · show repr (merge uf a b) x = repr (merge uf a b) y
    rw [repr_merge, repr_merge]
    exact h

/-! ### Path order and merge -/

/-- `UF.path_ord`. -/
def path_ord (uf : t) : Pos → Pos → Prop := order uf.m

/-- `UF.path_ord_wellfounded`. -/
theorem path_ord_wellfounded (uf : t) : WellFounded (path_ord uf) := uf.mwf

/-- `UF.path_ord_canonical`. -/
theorem path_ord_canonical (uf : t) (x y : Pos) (h : repr uf x = x) :
    ¬path_ord uf y x := by
  intro hp
  have hn : PTree.get x uf.m = none := h ▸ repr_res_none uf x
  have hp' : PTree.get x uf.m = some y := hp
  rw [hn] at hp'
  exact nomatch hp'

/-- `UF.path_ord_merge_1`. -/
theorem path_ord_merge_1 (uf : t) (a b x y : Pos)
    (h : path_ord uf x y) : path_ord (merge uf a b) x y := by
  unfold merge
  by_cases hab : repr uf a = repr uf b
  · rw [dif_pos hab]
    exact h
  · rw [dif_neg hab]
    show PTree.get y (PTree.set (repr uf a) b uf.m) = some x
    have h' : PTree.get y uf.m = some x := h
    have hya : y ≠ repr uf a := by
      intro hc
      rw [hc, repr_res_none uf a] at h'
      exact nomatch h'
    rw [PTree.gsspec, if_neg hya]
    exact h'

/-- `UF.path_ord_merge_2`. -/
theorem path_ord_merge_2 (uf : t) (a b : Pos)
    (h : repr uf a ≠ repr uf b) : path_ord (merge uf a b) b (repr uf a) := by
  unfold merge
  rw [dif_neg h]
  show PTree.get (repr uf a) (PTree.set (repr uf a) b uf.m) = some b
  exact PTree.gss (repr uf a) b uf.m

/-! ### Path length (`Section PATHLEN`) -/

/-- `UF.pathlen` (via `UF.F_pathlen` and `Fix uf.(mwf)`): number of
    links from `a` to its representative. -/
def pathlen (uf : t) (a : Pos) : Nat :=
  WellFounded.fix uf.mwf
    (fun a rec =>
      match h : PTree.get a uf.m with
      | some a' => rec a' h + 1
      | none => 0)
    a

/-- `UF.pathlen_unroll`. -/
theorem pathlen_unroll (uf : t) (a : Pos) :
    pathlen uf a =
      match _h : PTree.get a uf.m with
      | some a' => pathlen uf a' + 1
      | none => 0 := by
  unfold pathlen
  rw [WellFounded.fix_eq]

/-- `UF.pathlen_none`. -/
theorem pathlen_none (uf : t) (a : Pos) (h : PTree.get a uf.m = none) :
    pathlen uf a = 0 := by
  rw [pathlen_unroll]
  split
  · rename_i a' hg
    rw [h] at hg
    exact nomatch hg
  · rfl

/-- `UF.pathlen_some`. -/
theorem pathlen_some (uf : t) (a a' : Pos)
    (h : PTree.get a uf.m = some a') : pathlen uf a = pathlen uf a' + 1 := by
  rw [pathlen_unroll]
  split
  · rename_i b hg
    rw [h] at hg
    injection hg with hg
    rw [hg]
  · rename_i hg
    rw [h] at hg
    exact nomatch hg

/-- `UF.pathlen_zero`. -/
theorem pathlen_zero (uf : t) (a : Pos) :
    repr uf a = a ↔ pathlen uf a = 0 := by
  constructor
  · intro h
    exact pathlen_none uf a (h ▸ repr_res_none uf a)
  · intro h
    cases hg : PTree.get a uf.m with
    | some a' =>
      rw [pathlen_some uf a a' hg] at h
      omega
    | none => exact repr_none uf a hg

/-- The inner well-founded induction of Coq's `pathlen_merge` proof,
    factored out (Lean-only): path lengths after `identify uf (repr uf
    a) b`. -/
theorem pathlen_identify (uf : t) (a b : Pos)
    (h1 : PTree.get (repr uf a) uf.m = none) (h2 : repr uf b ≠ repr uf a)
    (x : Pos) :
    pathlen (identify uf (repr uf a) b h1 h2) x =
      if repr uf x = repr uf a then pathlen uf x + pathlen uf b + 1
      else pathlen uf x := by
  refine WellFounded.induction (identify uf (repr uf a) b h1 h2).mwf
    (C := fun x => pathlen (identify uf (repr uf a) b h1 h2) x =
      if repr uf x = repr uf a then pathlen uf x + pathlen uf b + 1
      else pathlen uf x) x fun x0 ih => ?_
  cases hg : PTree.get x0 (PTree.set (repr uf a) b uf.m) with
  | some x' =>
    have hg' : PTree.get x0 (identify uf (repr uf a) b h1 h2).m = some x' :=
      hg
    rw [pathlen_some (identify uf (repr uf a) b h1 h2) x0 x' hg']
    have IH := ih x' hg'
    rw [PTree.gsspec] at hg
    by_cases hx0 : x0 = repr uf a
    · rw [if_pos hx0] at hg
      injection hg with hg
      subst hg
      rw [if_neg h2] at IH
      rw [IH, if_pos (show repr uf x0 = repr uf a by
        rw [hx0]; exact repr_canonical uf a)]
      have hx0len : pathlen uf x0 = 0 := by
        rw [hx0]
        exact pathlen_none uf (repr uf a) h1
      omega
    · rw [if_neg hx0] at hg
      rw [repr_some uf x0 x' hg, pathlen_some uf x0 x' hg, IH]
      by_cases hc : repr uf x' = repr uf a
      · rw [if_pos hc, if_pos hc]
        omega
      · rw [if_neg hc, if_neg hc]
  | none =>
    have hg' : PTree.get x0 (identify uf (repr uf a) b h1 h2).m = none := hg
    rw [pathlen_none (identify uf (repr uf a) b h1 h2) x0 hg']
    rw [PTree.gsspec] at hg
    by_cases hx0 : x0 = repr uf a
    · rw [if_pos hx0] at hg
      exact nomatch hg
    · rw [if_neg hx0] at hg
      rw [if_neg (show ¬repr uf x0 = repr uf a by
          rw [repr_none uf x0 hg]; exact hx0),
        pathlen_none uf x0 hg]

/-- `UF.pathlen_merge`. -/
theorem pathlen_merge (uf : t) (a b x : Pos) :
    pathlen (merge uf a b) x =
      if repr uf a = repr uf b then pathlen uf x
      else if repr uf x = repr uf a then pathlen uf x + pathlen uf b + 1
      else pathlen uf x := by
  unfold merge
  by_cases hab : repr uf a = repr uf b
  · rw [dif_pos hab, if_pos hab]
  · rw [dif_neg hab, if_neg hab]
    exact pathlen_identify uf a b (repr_res_none uf a)
      (fun hc => hab hc.symm) x

/-- `UF.pathlen_gt_merge`. -/
theorem pathlen_gt_merge (uf : t) (a b x y : Pos)
    (h : repr uf x = repr uf y) (hgt : pathlen uf x > pathlen uf y) :
    pathlen (merge uf a b) x > pathlen (merge uf a b) y := by
  rw [pathlen_merge, pathlen_merge]
  by_cases hab : repr uf a = repr uf b
  · rw [if_pos hab, if_pos hab]
    exact hgt
  · rw [if_neg hab, if_neg hab, h]
    by_cases hy : repr uf y = repr uf a
    · rw [if_pos hy, if_pos hy]
      omega
    · rw [if_neg hy, if_neg hy]
      exact hgt

/-! ### Path compression (`Section COMPRESS`)

    Coq's section hypotheses `a_diff_b : a <> b` and
    `a_repr_b : repr uf a = b` become explicit arguments. -/

/-- `UF.compress_order`. -/
theorem compress_order (uf : t) (a b x y : Pos)
    (h : order (PTree.set a b uf.m) y x) :
    order uf.m y x ∨ (x = a ∧ y = b) := by
  have h' : PTree.get x (PTree.set a b uf.m) = some y := h
  rw [PTree.gsspec] at h'
  by_cases hx : x = a
  · rw [if_pos hx] at h'
    injection h' with h'
    exact .inr ⟨hx, h'.symm⟩
  · rw [if_neg hx] at h'
    exact .inl h'

/-- `UF.compress_Acc`. -/
theorem compress_Acc (uf : t) (a b : Pos) (hab : a ≠ b)
    (hrb : repr uf a = b) :
    ∀ x, Acc (order uf.m) x → Acc (order (PTree.set a b uf.m)) x := by
  intro x hacc
  induction hacc with
  | intro x _ ih =>
    constructor
    intro y hy
    rcases compress_order uf a b x y hy with h | ⟨_, hyb⟩
    · exact ih y h
    · rw [hyb]
      constructor
      intro z hz
      rcases compress_order uf a b b z hz with h | ⟨hba, _⟩
      · have h' : PTree.get b uf.m = some z := h
        rw [← hrb, repr_res_none uf a] at h'
        exact nomatch h'
      · exact absurd hba.symm hab

/-- `UF.compress_wf`. -/
theorem compress_wf (uf : t) (a b : Pos) (hab : a ≠ b)
    (hrb : repr uf a = b) : WellFounded (order (PTree.set a b uf.m)) :=
  ⟨fun x => compress_Acc uf a b hab hrb x (uf.mwf.apply x)⟩

/-- `UF.compress`: path compression — redirect `a` (whose
    representative is `b`) straight to `b`. -/
def compress (uf : t) (a b : Pos) (hab : a ≠ b) (hrb : repr uf a = b) : t :=
  ⟨PTree.set a b uf.m, compress_wf uf a b hab hrb⟩

/-- Definitional `.m` projection of `compress` (Lean-only, for `rw`). -/
@[simp] theorem compress_m (uf : t) (a b : Pos) (hab : a ≠ b)
    (hrb : repr uf a = b) :
    (compress uf a b hab hrb).m = PTree.set a b uf.m := rfl

/-- `UF.repr_compress`. -/
theorem repr_compress (uf : t) (a b : Pos) (hab : a ≠ b)
    (hrb : repr uf a = b) :
    ∀ x, repr (compress uf a b hab hrb) x = repr uf x := by
  intro x0
  refine WellFounded.induction (compress uf a b hab hrb).mwf
    (C := fun x => repr (compress uf a b hab hrb) x = repr uf x) x0
    fun x ih => ?_
  cases hg : PTree.get x (PTree.set a b uf.m) with
  | some y =>
    have hg' : PTree.get x (compress uf a b hab hrb).m = some y := hg
    rw [repr_some (compress uf a b hab hrb) x y hg', ih y hg']
    rw [PTree.gsspec] at hg
    by_cases hx : x = a
    · rw [if_pos hx] at hg
      injection hg with hg
      rw [← hg, ← hrb, repr_canonical uf a, hx]
    · rw [if_neg hx] at hg
      exact (repr_some uf x y hg).symm
  | none =>
    have hg' : PTree.get x (compress uf a b hab hrb).m = none := hg
    rw [repr_none (compress uf a b hab hrb) x hg']
    rw [PTree.gsspec] at hg
    by_cases hx : x = a
    · rw [if_pos hx] at hg
      exact nomatch hg
    · rw [if_neg hx] at hg
      exact (repr_none uf x hg).symm

/-! ### Find with path compression (`Section FIND`) -/

/-- `UF.find_x` (Coq: `Program Fixpoint find_x ... {wf (order uf.(m))
    a}`): find with path compression, carrying its specification in a
    subtype, exactly as Coq's sig type. -/
def find_x (uf : t) (a : Pos) :
    { r : Pos × t // r.1 = repr uf a ∧ ∀ x, repr r.2 x = repr uf x } :=
  WellFounded.fix
    (C := fun a =>
      { r : Pos × t // r.1 = repr uf a ∧ ∀ x, repr r.2 x = repr uf x })
    uf.mwf
    (fun a rec =>
      match h : PTree.get a uf.m with
      | some a' =>
          let r := rec a' h
          have hb : r.val.1 = repr uf a' := r.property.1
          have hunch : ∀ x, repr r.val.2 x = repr uf x := r.property.2
          have hab : a ≠ r.val.1 := fun hc =>
            repr_some_diff uf a a' h (hc.trans hb)
          have hrb : repr r.val.2 a = r.val.1 :=
            (hunch a).trans ((repr_some uf a a' h).trans hb.symm)
          ⟨(r.val.1, compress r.val.2 a r.val.1 hab hrb),
            hb.trans (repr_some uf a a' h).symm,
            fun x =>
              (repr_compress r.val.2 a r.val.1 hab hrb x).trans (hunch x)⟩
      | none => ⟨(a, uf), (repr_none uf a h).symm, fun _ => rfl⟩)
    a

/-- `UF.find`. -/
def find (uf : t) (a : Pos) : Pos × t := (find_x uf a).val

/-- `UF.find_repr`. -/
theorem find_repr (uf : t) (a : Pos) : (find uf a).1 = repr uf a :=
  (find_x uf a).property.1

/-- `UF.find_unchanged`. -/
theorem find_unchanged (uf : t) (a x : Pos) :
    repr (find uf a).2 x = repr uf x :=
  (find_x uf a).property.2 x

/-- `UF.sameclass_find_1`. -/
theorem sameclass_find_1 (uf : t) (a x y : Pos) :
    sameclass (find uf a).2 x y ↔ sameclass uf x y := by
  constructor <;> intro h
  · show repr uf x = repr uf y
    rw [← find_unchanged uf a x, ← find_unchanged uf a y]
    exact h
  · show repr (find uf a).2 x = repr (find uf a).2 y
    rw [find_unchanged, find_unchanged]
    exact h

/-- `UF.sameclass_find_2`. -/
theorem sameclass_find_2 (uf : t) (a : Pos) :
    sameclass uf a (find uf a).1 := by
  show repr uf a = repr uf (find uf a).1
  rw [find_repr]
  exact sameclass_repr uf a

/-- `UF.sameclass_find_3`. -/
theorem sameclass_find_3 (uf : t) (a : Pos) :
    sameclass (find uf a).2 a (find uf a).1 :=
  (sameclass_find_1 uf a a (find uf a).1).mpr (sameclass_find_2 uf a)

end UF

end LCC
