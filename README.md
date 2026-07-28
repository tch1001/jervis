# LCC — Lean C Compiler

A port of [CompCert](https://compcert.org) — the formally verified C compiler
— from Coq/Rocq to **Lean 4**. The reference CompCert checkout lives one
directory up (`~/lcc`, AbsInt/CompCert master @ `a354849`); this project ports
it file by file, in dependency order, keeping CompCert's names and structure so
the two developments can be compared side by side.

**End goal:** restate and prove CompCert's top-level correctness theorem in Lean —

```
transf_c_program p = OK tp →
backward_simulation (Csem.semantics p) (Asm.semantics tp)
```

(`driver/Compiler.v:446`) — i.e. every observable behavior of the compiled
program is an acceptable behavior of the C source.

## Status

~5,400 lines of Lean, ~400 theorems, **zero `sorry`, zero custom axioms**
(headline theorems depend only on `propext`/`Quot.sound`).

| Lean module | CompCert source | Contents |
|---|---|---|
| `LCC.Lib.Positive` | Coq stdlib `BinPos` | `Pos` binary positives (map keys, identifiers) |
| `LCC.Lib.Coqlib` | `lib/Coqlib.v` | `list_forall2`, `list_norepet`, `list_disjoint`, `align`/`floor`, `Plt`/`Ple` |
| `LCC.Lib.Maps` | `lib/Maps.v` | `PTree` canonical tries: get/set/remove/beq/map/filter/combine/elements/fold + all good-variable theorems + **extensionality**; `PMap` total maps. Remaining: `IMap`/`ZMap` |
| `LCC.Lib.Integers` | `lib/Integers.v` | `I32`+`I64` over `BitVec`: full algebra, testbit theory, `zero_ext`/`sign_ext`, shifts/rotates, `is_power2`, 64↔32 word bridges |
| `LCC.Common.Errors` | `common/Errors.v` | Error monad `Res` (+`LawfulMonad`), `bind_inversion`, `mmap` |
| `LCC.Flocq.Binary` | `flocq/IEEE754/Binary.v` | Payload-carrying `BinaryFloat` kernel, `Bopp`/`Babs`/`Bcompare` + lemmas, `Beq_dec` |
| `LCC.Flocq.Bits` | `flocq/IEEE754/Bits.v` | Bit-level encode/decode binary32/64 (round-trip theorems TODO) |
| `LCC.Lib.Floats` | `lib/Floats.v` | `Float`/`Float32'`: neg/abs/compare/cmp + the `cmp_*` lemma family; arithmetic TODO (stage 2 of `docs/flocq-strategy.md`) |
| `LCC.Common.AST` | `common/AST.v` | Complete: types/signatures/chunks/init data/programs/`prog_defmap` lemmas/partial-transform machinery/external functions/builtins |

Design notes live in `docs/`. Next up (dependency order): `common/Values.v` →
`Memdata.v` → `Memory.v` → `Globalenvs.v` → `Events.v` → `Smallstep.v`.

## Building

```sh
lake build          # toolchain pinned in lean-toolchain (elan fetches it)
```

No dependencies outside Lean core (no Mathlib, by policy — revisit only if a
subsystem genuinely needs it).

## Porting roadmap (dependency order)

1. **`lib/`** — Coqlib, Maps (PTree/PMap), Integers, Floats, Iteration, Lattice, Ordered, UnionFind
2. **`common/`** — AST, Values, Memdata, Memory, Globalenvs, Events, Smallstep, Behaviors, Determinism, Linking
3. **One pass end-to-end** — e.g. Cminorgen or RTLgen with its forward-simulation proof, to validate the whole approach before scaling out
4. **Frontend** (Csem → Clight → C#minor → Cminor) and **backend** (RTL → … → Asm) passes
5. **Driver** — pass composition, `transf_c_program_correct`
6. Extraction analogue: LCC is *written in* Lean, so the compiler executes directly (`lake exe`) — no extraction step needed, but the unverified glue (parser, assembler output) still needs building

Open design questions tracked in `docs/`:
- **Floating point**: port Flocq's 31k lines vs. build on an existing Lean IEEE-754 library (see `docs/flocq-strategy.md`)
- **Parser**: CompCert uses the verified Menhir LR(1) validator (`MenhirLib/`); Lean has no equivalent — trust a parser initially, port the validator later
- **License**: CompCert is dual-licensed (INRIA non-commercial / AbsInt commercial); most of `lib/` and `common/` carry LGPL/dual headers — resolve before any public release

## Conventions

- One Lean module per CompCert `.v` file, same name where possible; every
  def/theorem carries a doc comment naming its Coq counterpart.
- CompCert's tactic proofs are re-proved with Lean tactics (`omega`, `simp`,
  `grind`, `decide`, `fun_induction`) — proof *scripts* are not translated
  mechanically, only statements are.
- `sorry` is forbidden; unported theorems are dropped with a `-- TODO` marker
  rather than stated unproven.
