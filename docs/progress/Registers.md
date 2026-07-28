# backend/Registers.v port (wave: backend, single session)

File: `LCC/Backend/Registers.lean` (mirrors `/home/degen2/lcc/backend/Registers.v`).
Status: GREEN — `lake build LCC.Backend.Registers` and full `lake build LCC`
both pass; zero `sorry`, zero axioms, zero warnings.

## Coverage (everything in Registers.v, in order)

- `Definition reg := positive` → `abbrev reg := Pos`.
- `Module Reg`: `Reg.eq` (`:= peq`, as `DecidableEq reg := inferInstance`)
  and `Reg.typenv` (`:= PMap.t Typ`).
- `Module Regmap := PMap` → `namespace Regmap` re-exporting `t`, `elt`,
  `init`, `get`, `set`, `map` as `abbrev`s and the good-variable theorems
  `gi`, `gss`, `gso`, `gsspec`, `gsident`, `gmap`, `set2` as one-line
  theorems delegating to `PMap.*` (stated over `reg` keys and `Regmap`
  operations, so downstream reads exactly like CompCert).
- Scope `rtl` notations → `scoped` notations inside `namespace LCC`
  (active in every downstream `namespace LCC` block, no `open` needed):
  `rs # r` = `Regmap.get r rs`, `rs ## rl` = `rl.map (Regmap.get · rs)`,
  `rs # r <- v` = `Regmap.set r v rs`. Coq's `at level 1` (tightest)
  mapped to Lean precedence 70/71; verified nested uses like
  `(rs # r <- v) # r` parse and rewrite with `gsspec`.
- `regmap_optget`, `regmap_optset`, `regmap_setres` (over
  `BuiltinRes reg` from `LCC.Common.AST`).
- `regs_lessdef` and all three lemmas, fully proved:
  `regs_lessdef_regs` (induction on the register list),
  `set_reg_lessdef` (`rw [Regmap.gsspec, Regmap.gsspec]` + `by_cases`),
  `set_res_lessdef` (cases on `BuiltinRes`; non-`BR` cases are
  definitionally the identity so `exact hrs` closes them).

## Dropped / TODO

- `Module Regset := FSetAVL.Make(OrderedPositive)` — NOT ported. LCC has
  no `FSetAVL` equivalent; porting AVL finite sets is a project of its
  own. TODO(fset): port when a client (Liveness, RTLtyping, …) needs it.
  A cheap alternative if only the interface is needed: represent sets as
  `PTree.t Unit` or sorted `List Pos` and reprove the handful of lemmas
  the client uses.

## Gotchas for the next agent

- **Doc comments cannot precede `namespace`** in Lean 4 — the parser
  rejects it with a confusing "unexpected token 'namespace'" listing only
  doc-commentable commands. Use `--` or `/-! -/` above `namespace`.
- `theorem foo := bar` (inferred type) is rejected; give an explicit
  type ascription or use `abbrev`.
- `Pos` lives in `LCC.Lib.Positive` (via `LCC.Lib.Maps`), not core Lean.
- The `#` notations live in `namespace LCC` as `scoped`; any file that
  itself declares `namespace LCC` sees them automatically. Files outside
  the namespace need `open scoped LCC`.
- `Regmap.gsspec` statement is `get i (set j x m) = if i = j then x else
  get i m` — note the *value* `x` (not `some x`) since `PMap` is a total
  map; `rw [Regmap.gsspec]; by_cases …; simp [*]` is the working pattern.
