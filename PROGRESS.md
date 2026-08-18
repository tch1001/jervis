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

## Status (2026-08-19 — final frontend/driver integration checkpoint)

The tree now contains more than 200,000 Lean lines and 4,800 named
theorem/lemma/remark declarations.  The forbidden-declaration scan remains
empty on the current checkpoint set.  The frontend proof modules
(`SimplExprproof`, `SimplLocalsproof`, `Cshmgenproof`) are at EOF and imported
via `LCC.lean`, and `LCC.Driver.Compiler` now includes:
`transf_c_program_match`, `transf_c_program_correct`, and
`separate_transf_c_program_correct`.
This checkpoint is package-and-commit ready.

Completed and imported:

- the common semantic foundation (memory, global environments, events,
  linking, small-step simulations, behaviors, determinism, separation);
- all executable backend IRs and passes from Cminor/CminorSel through x86 Asm;
- the backend correctness chain through RTLgen, optimization, allocation,
  linearization/stacking, and Mach-to-Asm generation;
- the x86 smart-constructor stack and its proof modules;
- frontend C types/operators/syntax, Csem/Cstrategy/Cexec, Clight/Csharpminor,
  initializers, SimplExpr/SimplLocals/Cshmgen/Cminorgen, Ctyping, and the
  completed Cminorgen proof;
- `Driver.Compiler` executable whole-program pipeline plus generic optional
  pass/link/simulation infrastructure.

Current frontier:

1. No active proof-module frontier remains.
2. Pre-experiment hardening: final aggregate/hygiene checks and commit packaging.

Exact next integration sequence:

1. rerun full aggregate checks on this committed checkpoint;
2. run the final hygiene sweep (`git diff --check`, `sorry/axiom/unsafe` scan);
3. add and commit this checkpoint; then push to the configured remote branch for experimentation.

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
