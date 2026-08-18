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

Over 200,000 lines of Lean and 4,800 theorem/lemma/remark declarations, with
**zero `sorry` and zero custom axioms**.  All currently checked-in frontend
and backend stages are wired through EOF ports into `LCC.lean`, including the
top-level correctness theorem chain in `LCC.Driver.Compiler`:
`transf_c_program_correct` and `separate_transf_c_program_correct`.
The tree is at a commit-ready checkpoint.

| Lean module | CompCert source | Contents |
|---|---|---|
| `LCC.Lib.Positive` | Coq stdlib `BinPos` | `Pos` binary positives (map keys, identifiers) |
| `LCC.Lib.Coqlib` | `lib/Coqlib.v` | `list_forall2`, `list_norepet`, `list_disjoint`, `align`/`floor`, `Plt`/`Ple` |
| `LCC.Lib.Maps`, `Intv`, `IntvSets`, `Heaps`, `FSetAVLplus` | corresponding `lib/*.v` | `PTree`/`PMap`/`IMap`/`ZMap`, proof-carrying interval sets, ordered heaps, and generic finite ordered sets |
| `LCC.Lib.Iteration`, `Wfsimpl`, `Postorder`, `Parmov` | corresponding `lib/*.v` | Well-founded/bounded iteration, graph postorder numbering, and a terminating verified parallel-move scheduler |
| `LCC.Lib.Integers` | `lib/Integers.v` | `I32`+`I64` over `BitVec`: algebra, testbit theory, extensions, shifts/rotates, power-of-two laws, and 64↔32 word bridges |
| `LCC.Common.Errors` | `common/Errors.v` | Error monad `Res` (+`LawfulMonad`), `bind_inversion`, `mmap` |
| `LCC.Flocq.Binary` | `flocq/IEEE754/Binary.v` | Payload-carrying `BinaryFloat` kernel, `Bopp`/`Babs`/`Bcompare` + lemmas, `Beq_dec` |
| `LCC.Flocq.Bits`, `LCC.Lib.Floats` | `flocq/IEEE754/Bits.v`, `lib/Floats.v` | Bit-level binary32/64 encoding, round trips, NaN normalization, word reconstruction, comparisons, and the current floating-point kernel |
| `LCC.Common.AST`, `Values`, `Memdata` | corresponding `common/*.v` | Program syntax, runtime values and operations, memory values, chunks, encoding, decoding, and injection relations |
| `LCC.Common.Memory` | `common/Memory.v` | Executable CompCert block memory plus load/store/alloc/free/drop theory, extensions, injections, composition, neutral injections, and unchanged regions |
| `LCC.Common.Globalenvs`, `Events` | corresponding `common/*.v` | Global environments and initialization; external-call/event semantics including volatile operations, malloc, annotations, builtins, finite and infinite traces |
| `LCC.Common.Smallstep`, `Behaviors` | corresponding `common/*.v` | Transition closures, divergence/reactivity, simulations, program behaviors, existence, and preservation |
| `LCC.Common.Linking` | `common/Linking.v` | Linkers, program matching, transformation link instances, language/pass composition, and link-list composition |
| `LCC.Common.Separation`, `Determinism`, `Subtyping` | corresponding `common/*.v` | Separation assertions and frame rules, deterministic-world behavior uniqueness, and executable subtyping solver |
| `LCC.Backend.Registers`, `Lattice`, `Kildall`, `Liveness` | corresponding `backend/lib/*.v` | Register maps/sets, finite-set semilattice, forward/backward worklist solvers, and executable RTL liveness analysis |
| `LCC.Backend.Cminor`, `CminorSel`, `Cminortyping` | corresponding `backend/*.v` | Complete Cminor/CminorSel syntax and semantics, lifting/binding infrastructure, big-step soundness, executable typing, and subject reduction |
| `LCC.X86.Op`, `SelectOp`, `SplitLong`, `SelectLong`, `SelectDiv` | corresponding `x86/backend/*.v` | x86-64 operation semantics plus the architecture-specific smart-constructor and division-selection stack |
| `LCC.X86.Machregs`, `Conventions1`; `LCC.Backend.Locations`, `Conventions` | corresponding `x86/backend/*.v` | Machine registers, locations/locmaps, ELF64 calling convention, argument layout, and tail-call feasibility |
| `LCC.Backend.RTL`, `RTLgen` | corresponding `backend/*.v` | Complete RTL language/semantics/analyses and executable proof-carrying CminorSel-to-RTL CFG generation |
| `LCC.Backend.Renumber`, `Tailcall`, `Inlining`, `Unusedglob` | corresponding `backend/*.v` | Executable CFG renumbering, tail-call optimization, bounded inlining, and unused-global elimination |
| `LCC.Backend.*proof` | corresponding backend correctness files | Forward simulations for RTL generation, renumbering, tail calls, inlining, constant propagation, CSE, dead-code and unused-global elimination, allocation, tunneling, linearization, label cleanup, debugging, and stacking |
| `LCC.X86.*proof`, `Asm`, `Asmgen` | corresponding x86/backend files | Smart-constructor correctness, complete x86 assembly semantics and generation, plus the Mach-to-Asm simulation through `transf_program_correct` |
| `LCC.Cfrontend.Ctypes`, `Cop`, `Csyntax`, `Csem`, `Cstrategy`, `Cexec`, `Ctyping` | corresponding `cfrontend/*.v` | C type/layout and operator theory, nondeterministic/strategy/executable semantics, big-step soundness, and source typing/preservation |
| `LCC.Cfrontend.Initializers*`, `Clight*`, `Csharpminor`, `Cshmgen`, `Cminorgen*` | corresponding frontend files | Initializer translation, Clight/Csharpminor languages, executable lowering passes, and completed Cminor-generation correctness |
| `LCC.Driver.Compiler` | `driver/Compiler.v` | Full executable whole-compiler pipeline, relational pass composition, `transf_c_program_match`, and complete top-level theorems `transf_c_program_correct` and `separate_transf_c_program_correct` |

Design notes live in `docs/`. Current checkpoint is final frontend/driver
integration at this stage; next work is parser/external-tooling integration and
release packaging.

## Building

```sh
lake build          # toolchain pinned in lean-toolchain (elan fetches it)
```

No dependencies outside Lean core (no Mathlib, by policy — revisit only if a
subsystem genuinely needs it).

## Porting roadmap (dependency order)

1. **`lib/`** — Coqlib, Maps (PTree/PMap), Integers, Floats, Iteration, Lattice, Ordered, UnionFind
2. **`common/`** — AST, Values, Memdata, Memory, Globalenvs, Events, Smallstep, Behaviors, Determinism, Linking
3. **One pass end-to-end** — completed for Cminorgen, RTLgen, and the backend optimization passes
4. **Frontend** (Csem → Clight → C#minor → Cminor) and **backend** (RTL → … → Asm) passes — all currently integrated stages are complete in-tree
5. **Driver** — executable pass composition and full `transf_c_program_correct` chain complete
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
