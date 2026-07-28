# lib/BoolEqual.v + lib/Decidableplus.v port

Files: `LCC/Lib/BoolEqual.lean`, `LCC/Lib/Decidableplus.lean` (both new this
session; mirror `/home/degen2/lcc/lib/BoolEqual.v` and
`/home/degen2/lcc/lib/Decidableplus.v`; zero sorry/axioms/warnings; both
import only `LCC.Lib.Coqlib`).

## BoolEqual.v → LCC/Lib/BoolEqual.lean

Ported (namespace `LCC.BE`, Coq `Module BE`; `proj_sumbool` ↦ Lean's
`decide`, `{x=y}+{x<>y}` hypotheses ↦ `∀ x y, Decidable (x = y)`):

- `proj_sumbool_is_true`, `false_not_true`, `proj_sumbool_true` — proved.
- `dec_eq_from_bool_eq` → `BE.decEqFromBoolEq` — the lemma Coq's
  `decidable_equality_from beq` tactic applies; this is the key export for
  clients (`x86/Op.v`'s `beq_operation` + `decidable_equality_from`
  pattern: hand-written `beq`, two correctness proofs, wrap with
  `decEqFromBoolEq`).
- `LawfulBEq` liftings (not literally in the .v file; they are the
  `list_eq_dec` branch of Coq's `bool_eq_base` tactic plus the analogous
  option/prod liftings): instances `lawfulBEqList`, `lawfulBEqOption`,
  `lawfulBEqProd`, and `decEqOfLawfulBEq` (`decEqFromBoolEq` specialised
  to `BEq.beq`; a def, not a global instance — a blanket instance would
  make TC try `LawfulBEq` synthesis on every `DecidableEq` goal).

Not ported (with reasons):

- `BE.bool_eq` (a `Type`-valued marker equal to `bool`) and all Ltac
  machinery (`bool_eq_base/case`, `bool_eq`, `bool_eq_refl*`,
  `bool_eq_sound*`, `boolean_equality`, `decidable_equality_from`): these
  *generate* a Boolean equality from the shape of a Coq inductive.  Lean
  has no term-generator equivalent; the replacement workflow (documented
  in the file header) is hand-written `beq` + `decEqFromBoolEq`, or simply
  `deriving DecidableEq`.

## Decidableplus.v → LCC/Lib/Decidableplus.lean

Coq's `DecidableClass.Decidable` maps onto Lean core `Decidable`
(`decide` = `Decidable_witness`, `of_decide_eq_true` = `Decidable_sound`).

Subsumed by Lean core instances (documented in the file header, NOT
ported — porting would clash with core instances): `Decidable_not/and/
or/implies/equiv`, `Decidable_eq_bool/nat/positive/Z` (Z ↦ Int; positive ↦
`LCC.Pos` derived `DecidableEq`), `Decidable_le/lt/ge/gt_Z`,
`Decidable_divides` (`Int.decidableDvd`), `Decidable_forall_in_list` /
`Decidable_exists_in_list` (core `List.decidableBAll` / `List.decidableBEx`).

Ported:

- `decide_goal` tactic → `macro "decide_goal"` expanding to
  `exact of_decide_eq_true rfl` (the exact Lean reading of Coq's
  `eapply Decidable_sound; reflexivity`).
- `Decidable_eq` → `decidableEq` (thin wrapper; usually superseded by
  `DecidableEq` instances).
- `class Finite` (`Finite_elements` → `Finite.elements`,
  `Finite_elements_spec` → `Finite.elements_spec`).
- `Decidable_forall`/`Decidable_exists` → `Finite.decForall` /
  `Finite.decExists`, proved via `List.decidableBAll` / `List.any`.
  Deliberately **defs, not global instances** (unlike the Coq originals):
  a blanket `Decidable (∀ x, p x)` instance would be attempted on every
  quantified goal in TC search.  Clients (e.g. the `x86/Machregs.v` port,
  which defines `Finite mreg` and uses `decide_goal`) call them
  explicitly.
- Instances `finiteBool` (`Finite_bool`), `finitePair` (`Finite_pair`;
  `list_prod` ↦ `flatMap`+`map`), `finiteOption` (`Finite_option`).

No TODOs: everything in the two .v files is either ported and proved or
documented as subsumed/not-applicable.

## Gotchas encountered

- **Toolchain split-brain when probing.** `~/.elan/bin/lean` outside the
  project directory uses elan's *default* toolchain, not the project's
  4.32.1 — probe results differed from build results.  Always probe with
  `lake env lean` from the project root.
- **Lean 4.32.1 `LawfulBEq` extends `ReflBEq`**: the reflexivity
  projection is `ReflBEq.rfl` (there is no `LawfulBEq.rfl`), and
  `LawfulBEq.mk` takes a `[ReflBEq α]` instance argument.  Structure
  instance syntax `where rfl := …; eq_of_beq := …` still works.
- Doc comments (`/-- -/`) may not precede `namespace` in Lean — use
  `/-! -/` there.
- `∃`-elimination cannot build a `Type`-valued result, so
  `Finite.decExists` cannot destruct `List.decidableBEx`'s `isTrue`
  witness; implemented via `List.any` + `List.any_eq_true/false` instead
  (tactic-mode proofs inside `isTrue`/`isFalse`, where elimination into
  `Prop` is fine).
- `rw` does not close `(true && true) = true` by its trailing `rfl` — an
  explicit final `rfl` is needed.
- Core `BEq` equations for `List`/`Prod`/`Option` hold by `rfl`, which
  enables `replace h : (a == c && b == d) = true := h`-style exposure of
  the `&&` before `Bool.and_eq_true`.
