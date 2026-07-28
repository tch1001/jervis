# Common/Memory.lean — progress

Port of `common/Memory.v` **part 1** (everything up to, but not including,
`(** * Generic injections *)`, Memory.v line 2218). Written by the wave-4
agent, repaired and extended to the full pre-injection theory by the wave-5
resume agent. Builds green, zero `sorry`/axioms, imported from `LCC.lean`.

## What is ported and proved

Hosted here pending a proper home:

- `ZIndexed` / `ZMap` (from lib/Maps.v) — total maps over `Int` keys via
  `PMap` — `TODO(maps)`: move to `LCC/Lib/Maps.lean`.
- `Intv.In` / `Intv.disjoint` / `Intv.disjoint_range` (minimal lib/Intv.v
  fragment) — `TODO(intv)`.
- `Permission`, `perm_order` (+ trans, decidability), `PermKind` from
  common/Memtype.v (the `MEM` interface module type itself is not ported).
- `Zdivide_dec` — `TODO(coqlib)`: move to Coqlib.lean.

The memory model proper (`namespace Mem`, all names as in Coq):

- `Mem` structure (`mkmem` invariants `access_max`, `nextblock_noaccess`,
  `contents_default`), `mkmem_ext`.
- Validity/permissions: `valid_block` (+dec), `perm` (+dec, implies,
  cur/max), `range_perm` (+dec), `valid_access` (+dec, implies, compat,
  ...), `valid_pointer`, `weak_valid_pointer` + their spec lemmas.
- Operations: `empty`, `alloc`, `unchecked_free`, `free`, `free_list`,
  `getN`/`setN`, `load`, `loadv`, `loadbytes`, `store`, `storev`,
  `storebytes`, `drop_perm`.
- `load` theory: `valid_access_load`, `load_valid_access`, `load_result`,
  `load_type`, `load_xtype`, `load_cast`, `load_bool_int8_unsigned`,
  `load_int8_signed_unsigned`, `load_int16_signed_unsigned`, `loadv_load`,
  `load_rep`, `load_int64_split`/`loadv_int64_split` (vacuous on ptr64).
- `loadbytes` theory: `range_perm_loadbytes`, `loadbytes_range_perm`,
  `loadbytes_load`, `load_loadbytes`, `loadbytes_length`,
  `loadbytes_empty`, `getN_length`/`getN_concat`, `loadbytes_concat`,
  `loadbytes_split`.
- `store` theory (section STORE): `valid_access_store`,
  `store_valid_access_1/2/3`, `store_access`, `store_mem_contents`,
  `perm_store_1/2`, `nextblock_store`, `store_valid_block_1/2`,
  `load_store_similar`, `load_store_similar_2`, `load_store_same`,
  `load_store_other`, `loadbytes_store_same`, `loadbytes_store_other`,
  `storev_store`, `setN_in`, `getN_in`, `load_store_overlap`,
  `compat_pointer_chunks` (+`_true`), `load_pointer_store`,
  `load_store_pointer_overlap`, `load_store_pointer_mismatch`,
  `store_similar_chunks`, `store_bool_unsigned_8`,
  `store_signed_unsigned_8/16`, `store_int8_zero_ext`/`sign_ext`,
  `store_int16_zero_ext`/`sign_ext`,
  `store_int64_split`/`storev_int64_split` (vacuous on ptr64).
- `storebytes` theory (section STOREBYTES): `range_perm_storebytes`,
  `storebytes_store`, `store_storebytes`, `storebytes_range_perm`,
  `storebytes_access`, `storebytes_mem_contents`, `perm_storebytes_1/2`,
  `storebytes_valid_access_1/2`, `nextblock_storebytes`,
  `storebytes_valid_block_1/2`, `loadbytes_storebytes_same`,
  `loadbytes_storebytes_disjoint`, `loadbytes_storebytes_other`,
  `load_storebytes_other`, `setN_concat`, `storebytes_concat`,
  `storebytes_split`.
- `alloc` theory (section ALLOC): `alloc_result`, `nextblock_alloc`,
  helper `alloc_access`/`alloc_contents` (Coq inlines `injection ALLOC`),
  `valid_block_alloc`, `fresh_block_alloc`, `valid_new_block`,
  `valid_block_alloc_inv`, `perm_alloc_1/2/3/4`, `perm_alloc_inv`,
  `valid_access_alloc_other/same/inv`, `load_alloc_unchanged/other/same/
  same'`, `loadbytes_alloc_unchanged`, `loadbytes_alloc_same`.
- `free` theory (section FREE): `range_perm_free`, `free_range_perm`,
  `free_result`, helper `free_access`/`free_contents`, `nextblock_free`,
  `valid_block_free_1/2`, `perm_free_1/2/3`, `perm_free_inv`,
  `valid_access_free_1/2`, `valid_access_free_inv_1/2`, `load_free`,
  `load_free_2`, `loadbytes_free`, `loadbytes_free_2`.
- `drop_perm` theory (section DROP): `range_perm_drop_1/2`, helper
  `drop_access`/`drop_contents`, `nextblock_drop`,
  `drop_perm_valid_block_1/2`, `perm_drop_1/2/3/4`,
  `valid_access_drop_1/2`, `load_drop`, `loadbytes_drop`.

**Cut point in Memory.v: line 2218 `(** * Generic injections *)`.**
Everything before it is ported (nothing dropped, no TODO-dropped
theorems). Coq `sig`-typed lemmas (`range_perm_storebytes`,
`range_perm_free`, `range_perm_drop_2`, `valid_access_store`) are stated
with `∃` — the witness is computed by the operation itself.

## TODO — wave-5 continuation (Memory.v part 2, lines 2218–end)

1. `mem_inj` record + lemmas (`perm_inj`, `range_perm_inj`,
   `valid_access_inj`, `getN_inj`, `load_inj`, `loadbytes_inj`,
   `store_mapped_inj`, `store_unmapped_inj`, `store_outside_inj`,
   `storebytes_*_inj`, `alloc_left/right_inj`, `free_left/right_inj`,
   `drop_*_inj`). Needs `memval_inject` (already in Memdata) and
   `meminj` (in Values).
2. `Mem.extends` (`extends'` record) + full section.
3. `Mem.inject` (`inject'` record) + full section (incl. `mi_no_overlap`,
   `alloc_parallel_inject`, `free_inject`, ...).
4. `Mem.unchanged_on` / `strong_unchanged_on` section (needed by
   Globalenvs/Events/Separation).
5. `magree` is NOT in Memory.v (it lives in backend/Deadcodeproof.v) —
   no action here.
6. `free_list` theory (`free_list_...` lemmas appear inside the inject
   sections and in Events users).
7. Move `ZMap` to Lib/Maps.lean, `Intv` to Lib/Intv.lean (full port),
   `Zdivide_dec` to Lib/Coqlib.lean — pure refactors, imports willing.

## Gotchas for the next agent on this file

- `decode_encode_val_general` (Memdata) is hypothesis-free since the
  Flocq bit round-trips landed; older drafts passed `hf64 hf32` args.
- `ShapeDecoding`'s value index: `cases DEC` fails dependent elimination
  when the decoded value is a constructor term (e.g. `Vptr ...`) because
  the `f` constructor's index is the stuck match `Val.load_result`.
  Trick used in `load_pointer_store`:
  `generalize hres : (Vptr v_b v_o : Val) = vres at DEC` — note this
  also abstracts the goal (generalize-at reverts/reintros), so the `f`
  branch starts with `rw [← hres]` to restore the goal.
- `subst h` with `h : a = b` where both sides are variables picks a side
  you don't control; when one side is a section variable used by other
  facts (e.g. `b` in ALLOC), avoid `subst` and use `h ▸ x` instead
  (see `valid_access_alloc_inv`).
- `if_pos`/`if_neg` rewriting: the condition proof must be stated with a
  `have h : range_perm ...` (the *folded* Prop). Passing an ascribed
  lambda directly makes the inferred `c` the unfolded `∀`-form and the
  `rw` pattern no longer matches the goal's `range_perm`.
- `Option.noConfusion h` fails to elaborate against `none = some v`
  hypotheses here (universe metavariables); `exact nomatch h` works.
- Field-extraction from `alloc ... = (m2, b)` / `free`/`drop_perm`
  equations: prove `m2 = (op ...).1` by `rw [H]`, then
  `exact congrArg Mem.field h` — but bind it with `have` and `exact`
  (elaborating `congrArg` directly against the expected type unifies the
  RHS too early and fails).
- Structure-literal projections (`{...}.mem_access`) block syntactic
  `rw`; `simp only [...]` reduces them, and `exact`/`rfl` see through
  them by defeq.
