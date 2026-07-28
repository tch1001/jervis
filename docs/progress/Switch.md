# common/Switch.v port (wave 4/5, agent 5 restart)

File: `LCC/Common/Switch.lean` (mirrors `/home/degen2/lcc/common/Switch.v`,
zero sorry/axioms). Found already complete and green from the interrupted
wave-4 agent; this session only verified item-by-item coverage against the
.v, fixed one unused-variable lint (`h1` → `_h1` in
`validate_jumptable_correct`), and enabled the `LCC.lean` import.

## Coverage (everything in Switch.v, in order)

- `table`, `switch_target`, `switch_argument` (inductive over `Val`),
  `comptree`, `comptree_match`.
- Helpers: `split_lt`, `split_eq`, `split_between`, `refine_low_bound`,
  `refine_high_bound`, `validate_jumptable`, `validate`, `validate_switch`.
- `wf_comptree` + `validate_wf`.
- Correctness chain: `split_eq_prop`, `split_lt_prop`, `split_between_prop`,
  `validate_jumptable_correct_rec`, `validate_jumptable_correct`,
  `validate_correct_rec`, `table_tree_agree`, and the main theorem
  `validate_switch_correct`.

## Representation choices

- Coq's `Section` variable `modulus` (with `modulus > 0` etc. hypotheses)
  is threaded as explicit arguments (`modulus_pos : modulus > 0`, ...) on
  the theorems that need it.
- Coq's `ZMap.t nat` jumptable map is a local `ZNMap` (`Int → Nat` function
  with `init`/`get`/`set`, `gi`/`gsspec`) — Switch.v only needs this tiny
  fragment, and `Common/Memory.lean` owns the real `ZMap`.
- `list_length_z` / `list_nth_z` (from Coqlib.v) are defined locally over
  `Int`.
- `Z` → `Int` throughout, per project convention.
