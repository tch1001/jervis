# lib/UnionFind.v port (wave 4/5, agent 5 restart)

File: `LCC/Lib/UnionFind.lean` (new this session; mirrors
`/home/degen2/lcc/lib/UnionFind.v`, zero sorry/axioms, no warnings).

## Functor → instantiation

Coq defines a functor `UF (M: MAP) : UNIONFIND` over an abstract map
module. The only instantiation in all of CompCert is
`Module U := UnionFind.UF(PTree)` in backend/Tunneling.v, so the port is
pre-instantiated at `M := PTree`, `elt := Pos` (namespace `LCC.UF`). The
`UNIONFIND` module type's axioms are the theorems, in functor-body order.

## The termination argument (the interesting part)

`Record unionfind := mk { m; mwf : well_founded (order m) }` carries its
own well-foundedness witness; ported verbatim as `structure t where m :
PTree.t Pos; mwf : WellFounded (order m)` with
`order m a a' := PTree.get a' m = some a`.

- `repr`/`pathlen`: Coq's `Fix uf.(mwf) _ F_repr` becomes
  `WellFounded.fix uf.mwf` with a dependent `match h : PTree.get a uf.m`
  handing the recursive call the link equation (this subsumes Coq's
  sumor-typed `getlink`). The `Fix_eq` unrolling lemmas (`repr_unroll`,
  `pathlen_unroll`) are `WellFounded.fix_eq`, stated with a dependent
  match on the RHS too so the rewrite closes definitionally (same trick
  as `Lib/Iteration.lean`).
- `find_x`: Coq's `Program Fixpoint ... {wf (order uf.(m)) a}` with a
  sig-typed result becomes `WellFounded.fix` at motive
  `C a := { r : Pos × t // r.1 = repr uf a ∧ ∀ x, repr r.2 x = repr uf x }`
  (motive must be given explicitly), with the six `Next Obligation`s
  inlined as `have`s.
- Rebuilding `mwf` after `PTree.set`: `identify_Acc_b`/`identify_Acc` and
  `compress_Acc` do Coq's `induction 1` as `induction hacc` on
  `Acc (order uf.m) x`; `well_founded_ind` becomes
  `WellFounded.induction (C := ...)`.

## Coverage (everything in UnionFind.v)

- REPR: `repr`, `repr_unroll`, `repr_none`, `repr_some`, `repr_res_none`,
  `repr_canonical`, `repr_some_diff`.
- `sameclass` + `refl`/`sym`/`trans`/`repr`.
- `wf_empty`, `empty`, `repr_empty`, `sameclass_empty`.
- IDENTIFY (section hypotheses `a_canon`, `not_same_class` → explicit
  args): `identify_order`, `identify_Acc_b`, `identify_Acc`,
  `identify_wf`, `identify`, `repr_identify_1`, `repr_identify_2`.
- Union: `union_not_same_class`, `union`, `repr_union_1/2/3`,
  `sameclass_union_1/2/3`.
- Merge: `merge`, `repr_merge`, `sameclass_merge`.
- Path order: `path_ord`, `path_ord_wellfounded`, `path_ord_canonical`,
  `path_ord_merge_1/2`.
- PATHLEN: `pathlen`, `pathlen_unroll`, `pathlen_none`, `pathlen_some`,
  `pathlen_zero`, `pathlen_merge`, `pathlen_gt_merge`.
- COMPRESS (hypotheses `a_diff_b`, `a_repr_b` → explicit args):
  `compress_order`, `compress_Acc`, `compress_wf`, `compress`,
  `repr_compress`.
- FIND: `find_x`, `find`, `find_repr`, `find_unchanged`,
  `sameclass_find_1/2/3`.

Lean-only helpers (documented in-file): `identify_m`, `compress_m`
(definitional `.m` projections for `rw`), `pathlen_identify` (the inner
well-founded induction of Coq's `pathlen_merge` proof, factored out).
