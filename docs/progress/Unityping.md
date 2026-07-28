# common/Unityping.v port (wave 4/5, agent 5 restart)

File: `LCC/Common/Unityping.lean` (mirrors `/home/degen2/lcc/common/Unityping.v`,
zero sorry/axioms, no lint warnings). Found nearly complete from the
interrupted wave-4 agent (which died "fixing length_solve_rec's two failing
cases" — `length_solve_rec` itself turned out to be fine); this session
fixed the three remaining red proofs and the lints:

- `solve_rec_false` (nil case): dropped a spurious `.symm` on the injected
  boolean equation.
- `move_complete` (some/some case): the `if ty1 = ty1` under an unreduced
  `match` resisted `rw [if_pos rfl]`; replaced with `by simp`.
- `solve_complete`: added the terminal `rfl` to discharge the
  `Res.bind (ok e') ...` reduction after `rw [hsc]`.
- Lints: trimmed unused simp args in `length_solve_rec`, renamed the
  `solve_constraints` match hypothesis to `_hsr` (used only in
  `decreasing_by`), `omit [DecidableEq T]` on `satisf_initial`.

## Coverage (all 36 items of Unityping.v, in order)

Solver: `Constraint`, `Typenv` (te_typ/te_equ), `initial`, `set`,
`set_list`, `move`, `solve_rec`; measure: `move_shape`, `length_move`,
`length_solve_rec`, `weight_typenv`; iteration: `solve_constraints`
(Coq `Function ... {measure weight_typenv}` → `termination_by
weight_typenv e` with `decreasing_by` via `length_solve_rec`),
`Typassign`, `makeassign`, `solve`, `satisf`, `satisf_initial`.

Soundness: `set_incr`, `set_sound`, `set_list_incr`, `set_list_sound`,
`move_incr`, `move_sound`, `solve_rec_incr`, `solve_rec_sound`,
`move_false`, `solve_rec_false`, `solve_constraints_incr`,
`solve_constraints_sound`, `solve_sound`.

Completeness: `set_complete`, `set_list_complete`, `move_complete`,
`solve_rec_complete`, `solve_constraints_complete`, `solve_complete`.

## Representation choices

- Coq's `Module Type TYPE_ALGEBRA` + functor `UniSolver(T)` become a
  section over `{T : Type} [DecidableEq T] [Inhabited T]` in namespace
  `LCC.UniSolver`; `T.default` is `Inhabited.default`.
- Coq's `functional induction (solve_constraints e)` becomes
  `fun_induction solve_constraints e`.
- `monadInv`-style reasoning uses `Res.bind_inversion` from
  `Common/Errors.lean`.
