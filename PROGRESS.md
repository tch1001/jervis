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

## Status (2026-07-28, after wave 2 — wave 3 IN FLIGHT)

Done & green (zero sorry/custom axioms), see README table for detail:
- Lib/Positive, Lib/Coqlib, Lib/Maps (PTree complete + PMap; IMap/ZMap TODO),
  Lib/Integers (I32+I64; TODOs listed in-file), Common/Errors,
  Flocq/Binary + Flocq/Bits (kernel; round-trip proofs TODO), Lib/Floats
  (neg/abs/cmp; arithmetic in flight), Common/AST (complete).

**Wave 3 in flight** (4 agents, launched ~09:30):
1. Common/Values.lean — Val, ops, lessdef, inject
2. Common/Memdata.lean — chunks, byte encoding, encode_val/decode_val
   (phase 2 polls for Values)
3. Lib/Lattice.lean + Lib/Ordered.lean + Lib/Iteration.lean
4. Flocq arithmetic (Round.lean: Bplus/Bmult/Bdiv/binary_round pipeline,
   computable, no axioms) + Floats.v ops + Flocq/Tests.lean #guard suite
If resuming with these unfinished: check files exist/build, read their
`-- TODO` comments and any docs/progress/*.md, and re-run or respawn.

## Work queue (dependency-ordered; pull next wave from the top)

Wave 4 (after Values/Memdata land): **Memory.v** — the memory model. Big and
proof-hard; split across 2 agents (defs+basic properties / load-store lemmas)
or 2 waves. Also: Common/Switch.v (needs Integers+Maps), Common/Unityping.v,
lib/UnionFind.v, lib/Wfsimpl.v if needed by Iteration; Flocq round-trip proofs
(Bits.v TODOs); IEEE754_extra (BofZ/ZofB) if wave-3 FP agent TODO'd them.

Wave 5–6: **Globalenvs.v** (needs Memory), **Events.v** (needs Memory, Values,
Globalenvs), **Smallstep.v** (needs Events; the simulation framework —
port star/plus/forward_simulation/backward_simulation diagrams EXACTLY),
**Behaviors.v**, **Determinism.v**, **common/Linking.v** (match_program
machinery; AST.lean's transform lemmas reference it).

Wave 7+: IR definitions: backend/Cminor.v, CminorSel.v, RTL.v, Registers.v,
x86/Op.v (+ x86_64/Archi.v → proper LCC/Archi.lean, replacing the stub in
AST.lean), x86/Machregs.v. Then backend/Kildall.v (dataflow, needs Lattice +
Iteration).

Wave 8–9 (proof-of-concept pass, serial attention likely): RTLgen —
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
