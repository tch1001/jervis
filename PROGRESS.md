# LCC Porting Progress & Handover

**Purpose:** living handover document. Any agent (or fresh Claude session) must be
able to resume the port from this file alone. Updated and committed after every
wave. If you are a fresh session: read this file, README.md, and
`~/.claude/projects/-home-degen2/memory/lcc-lean-c-compiler.md`, then continue
the protocol below.

## The mission (user mandate, 2026-07-28)

Port ALL of CompCert (Coq checkout at `~/lcc`, x86_64 target) to Lean 4 in this
repo, fully automated: run waves of 3–5 parallel subagents on disjoint files,
verify + integrate + **git commit after every wave**, update this file, launch
the next wave. Continue until the whole compiler + proofs are ported (final
target: `transf_c_program_correct` in Lean) or the user interrupts. Speed is
the priority; the 15-agent-per-wave guideline may be exceeded when tasks are
genuinely disjoint.

## Protocol per wave

1. When wave agents finish: `~/.elan/bin/lake build` (full), fix small
   integration issues directly (bigger breakage → dedicated fix-agent).
2. Audit: `grep -rn "sorry\|^axiom" LCC/` must stay empty (axioms allowed ONLY
   if quarantined per docs/flocq-strategy.md and user-visible).
3. Update the status table below + README table; `git add -A && git commit`
   (message: wave summary; keep the Co-Authored-By/Claude-Session trailer
   convention from `git log`).
4. Launch next wave from the queue below (adjust from agent reports — agents
   discover corrections, e.g. missing deps; fold their reported TODOs into the
   queue). Every agent prompt must include the boilerplate below.
5. Schedule a fallback wakeup (~30 min) in case notifications are lost.

## Agent prompt boilerplate (include in every spawn)

- Project: /home/degen2/lcc/lean-c-compiler, Lean 4.32.1, lake, core Lean only
  (no Mathlib). Coq source of truth: /home/degen2/lcc.
- Style: namespace LCC, CompCert names kept, every def/theorem doc-commented
  with its .v counterpart, Coq Z→Lean Int. Read 2–3 existing modules first.
- NO `sorry`, NO axioms: fully prove or drop with `-- TODO(<topic>)` comment.
- Build own module: `~/.elan/bin/lake build LCC.<Module>`; on lake lock
  contention (parallel agents) sleep a few seconds and retry. Iterate to green.
- Edit ONLY your assigned file(s) + your import line in LCC.lean (re-read
  LCC.lean immediately before editing; preserve other agents' lines).
- **On completion, write `docs/progress/<Module>.md`**: what's ported/proved,
  what's TODO with reasons, gotchas for the next agent on this file. (Distinct
  file per agent — never edit a shared progress file.)
- Do not git commit (the orchestrator commits).

## Status (2026-07-29, wave 4/5 COMPLETE — wave 5 IN FLIGHT)

~17,900 lines, zero sorry/axioms, root build green (commit `ac31d76`).
Done (see README table): everything from wave 3, PLUS
Common/Memory (full pre-injection theory, import enabled), Lib/Integers ext
(add_carry/sub_overflow/negative/shr_carry/shrx/mods_divs/pow2/translate_cmpu;
Values' I32.mulhs/mulhu gap-fill absorbed), Common/Switch, Common/Unityping,
Lib/UnionFind (well-founded find/compress).

**WAVE 5 IN FLIGHT** (agents launched 2026-07-29; 3/5 landed):
1. Common/Linking.lean — common/Linking.v (936 l), deps all green. UNBLOCKS
   Globalenvs. First agent died on API output-token limit (~03:15, nothing
   written); RELAUNCHED with incremental-write instructions.
2. LCC/Lib/BoolEqual.lean + LCC/Lib/Decidableplus.lean — DONE, green,
   committed `af7063d` (docs/progress/BoolEqualDecidableplus.md).
3. Backend/Registers.lean — DONE, green, committed `2c6561c`
   (docs/progress/Registers.md; Regset dropped, TODO(fset)).
4. Backend/Kildall.lean — backend/Kildall.v (1645 l), dataflow framework;
   deps (Coqlib/Iteration/Maps/Lattice) all ported. **STILL RUNNING.**
5. Lib/Builtins0/1 + Common/Builtins — DONE, green, committed `cb12edd`
   (docs/progress/Builtins.md; zero TODOs).

Wave 6 (launch when Linking lands): **Globalenvs.v** (needs Linking, Memory,
Values, AST + Archi stub — keep using the stub in AST.lean for now; a proper
LCC/Archi.lean from x86_64/Archi.v is queued for a quiet integration moment).
Wave 7: **Events.v** (needs Globalenvs, Builtins, Intv fragment in
Memory.lean). Wave 8: **Smallstep.v** (port star/plus/forward/backward
simulation diagrams EXACTLY). Wave 9: **Behaviors.v** + **Determinism.v**.

Wave 10+: IR definitions: backend/Cminor.v, CminorSel.v, RTL.v,
x86/Op.v (+ proper LCC/Archi.lean replacing the stub in AST.lean),
x86/Machregs.v.

Wave 11–12 (proof-of-concept pass, serial attention likely): RTLgen —
backend/RTLgen.v + RTLgenspec.v + RTLgenproof.v, with cfrontend/Cminorgen
alternative. Requires Smallstep + Globalenvs + Memory done.

Then (reassess wave sizing after the PoC): remaining backend passes
(Tailcall, Inlining, Renumber, Constprop, CSE, Deadcode, Unusedglob,
Allocation★, Tunneling, Linearize, CleanupLabels, Debugvar, Stacking★,
Asmgen★ — ★ = known-hard), each = syntax file + proof file. Frontend:
Ctypes, Cop, Csyntax, Csem, Cstrategy★, Clight, SimplExpr, SimplLocals,
Cshmgen, Csharpminor, Cminorgen. x86 Asm.v + Asmgenproof. driver/Compiler.v
composition = the end-goal theorem. Ongoing debt: discharge Flocq axioms
(if any get introduced), MenhirLib/parser, extraction-analogue driver.

## Gotchas (accumulated)

- `Empty` and `Float32` clash with core Lean names → `.Empty` dot-patterns,
  `Float32'`.
- This CompCert revision (a354849): `xtype` not `rettype`; size_chunk/align_chunk
  are in Memdata.v not AST.v; MemoryChunk includes Mbool.
- Archi stub (`Archi.ptr64 := true`, `Ptrofs := BitVec 64`) lives in AST.lean
  with TODO(archi) — replace with real LCC/Archi.lean when porting x86 Op.
- Proof-pattern that crushes trie/case-explosion goals:
  `induction i generalizing m <;> cases m <;> simp_all [defs]`; also
  `fun_induction`, bit-level `BitVec.eq_of_getLsbD_eq` + `omega`.
- Coq's `Z.div` is floor-div; Lean `Int./` is Euclidean — equal for positive
  divisors (Coqlib.lean documents this).
- lake builds by parallel agents contend on a lock — sleep/retry loops work.

## Usage-outage recovery

Everything needed to resume is in: this file, README.md, docs/progress/*.md,
in-file `-- TODO` comments, and git history (commit after every wave — check
`git log` and `git status` for a possibly-uncommitted in-flight wave).
