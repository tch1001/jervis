# Builtins (common/Builtins0.v, x86/Builtins1.v, common/Builtins.v)

Files touched (new):
- `LCC/Common/Builtins0.lean` — port of `/home/degen2/lcc/common/Builtins0.v`
- `LCC/X86/Builtins1.lean` — port of `/home/degen2/lcc/x86/Builtins1.v`
  (new `LCC/X86/` directory)
- `LCC/Common/Builtins.lean` — port of `/home/degen2/lcc/common/Builtins.v`;
  imports Builtins0 + X86.Builtins1, mirroring Coq's
  `Require Export Builtins0 Builtins1`
- `LCC.lean` — added one line: `import LCC.Common.Builtins`

Build: `lake build LCC.Common.Builtins` and full `lake build LCC` both green.
Zero `sorry`, zero axioms, no dropped definitions.

## What's ported/proved

Builtins0.v (all definitions and all lemmas/obligations):
- `val_opt_has_rettype`, `val_opt_inject`.
- `builtin_sem` as a Lean `structure` with Coq's constructor name
  `mkbuiltin`; Coq's `bs_sem :>` coercion → a `CoeFun` instance so
  `sem vargs` reads as in CompCert (used by `builtin_function_sem_inject`).
- Constructors `mkbuiltin_v1t/v2t/v3t/v1p/v2p` — the Program obligations
  (`bs_well_typed`/`bs_inject`) are inline `by` proofs over
  `Val.inject_list` case splits.
- Numeric layer: `valty`, `valxty` (`Empty_set` → `Empty`, subset types →
  `Subtype`), `inj_num`, `proj_num`, and all eight lemmas
  (`inj_num_wt`, `inj_num_inject`, `inj_num_opt_wt`, `inj_num_opt_inject`,
  `proj_num_wt`, `proj_num_inject`, `proj_num_opt_wt`,
  `proj_num_opt_inject`).
- `mkbuiltin_n1t/n2t/n3t/n1p/n2p`.
- `lookup_builtin` + `lookup_builtin_sig` (the section variable `sig_of`
  is an explicit parameter; `string_dec && signature_eq` →
  `decide (name = n ∧ sg = sig_of b)`).
- `standard_builtin` (25 ctors, `deriving DecidableEq` for
  `eq_standard_builtin`), `standard_builtin_table` (all 33 entries),
  `standard_builtin_sig`, `standard_builtin_sem` — every `Next Obligation`
  of Coq's Program block discharged:
  - `BI_select` WT/INJ (via `Val.has_inj_type`/`Val.normalize_type` and
    `Val.normalize_inject`),
  - `BI_addl`/`BI_subl`/`BI_mull` WT/INJ (via `Val.addl_inject`,
    `Val.subl_inject`, case splits for `mull'`),
  - `BI_i16_bswap`'s subset-type obligation (see gotchas),
  - `BI_unreachable`, and the `Val.divls/modls/divlu/modlu` and
    `Val.shll/shrlu/shrl` WT/INJ pairs (factored into the private helpers
    `has_rettype_xlong_opt_if`, `val_opt_inject_if`,
    `has_rettype_xlong_if`, `inject_xlong_if`).

x86/Builtins1.v (complete): `platform_builtin` (`BI_fmin`/`BI_fmax`,
`deriving DecidableEq` for `eq_platform_builtin`),
`platform_builtin_table`, `platform_builtin_sig`, `platform_builtin_sem`
(Lean `Ordering` `.lt/.eq/.gt` for Coq `Lt/Eq/Gt`).

common/Builtins.v (complete): `builtin_function` (`deriving DecidableEq`
for `eq_builtin_function`), `builtin_function_sig`,
`builtin_function_sem`, `builtin_function_sem_inject`,
`builtin_function_sem_lessdef` (via `val_inject_list_lessdef` /
`val_inject_lessdef` from Values.lean), `lookup_builtin_function`,
`lookup_builtin_function_sig`.

## TODOs

None.

## Gotchas

- `Program Definition`'s implicit subset coercion: Coq's
  `mkbuiltin_n1t Tint Xint16unsigned (fun n => Int.repr ...)` silently
  wraps the bare `int` into `{n : int | n = Int.zero_ext 16 n}` and spawns
  the famous `eqm_samerepr` obligation. In Lean the `⟨value, proof⟩` is
  explicit; the proof is factored as
  `I32.zero_ext_16_repr_of_lt` (`repr x = zero_ext 16 (repr x)` for
  `0 ≤ x < 65536`, proved via `I32.zero_ext_mod` + `I32.unsigned_repr` +
  `Int.emod_eq_of_lt`) plus `decode_int_rev_encode_int_range` (the
  `int_of_bytes_range` half, `rev_if_be_length` + `encode_int_length`).
- Structure-parameter constructors: `builtin_sem.mkbuiltin` takes `tret`
  implicitly, so direct uses need `(tret := ...)`.
- `Typ`/`Xtype` constructors live behind `open Typ Xtype` in AST.lean —
  that `open` is file-local, so each new module needs its own
  `open Typ Xtype` after `namespace LCC`.
- `sig_res` is a structure field: Coq's `sig_res (f b)` is
  `(f b).sig_res` here.
- `Option.noConfusion h` hits a universe-elaboration quirk on
  `none = some b` hypotheses; `cases h` (or `simp ... at h` then `cases h`)
  closes those branches instead.
- In `builtin_function_sem_inject`, `cases hr : (sem b).bs_sem vargs'`
  abstracts the goal's CoeFun application too, so the `some` branch's
  remaining obligation is literally `some vres' = some vres'` — closed by
  `rfl`, not by `hr`.
- `lookup_builtin_sig` unification: pass `standard_builtin_sig` (resp.
  `platform_builtin_sig`) explicitly — otherwise Lean picks
  `builtin_function_sig` from the expected type and the hypothesis no
  longer matches.
