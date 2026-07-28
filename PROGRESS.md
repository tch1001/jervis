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

## Status (2026-07-28, after wave 3 — wave 4 IN FLIGHT)

~11,900 lines, ~690 theorems, zero sorry/axioms, root build green.
Done (see README table): Lib/Positive, Lib/Coqlib, Lib/Maps (PTree+PMap),
Lib/Integers (I32+I64), Lib/Lattice (LBoolean/LFlat/LProd/LOption/LPMap1/LPMap;
LFSet TODO), Lib/Ordered, Lib/Iteration (WfIter+PrimIter), Common/Errors,
Common/AST, Common/Values (2745 lines: Val ops, lessdef, inject, POfs;
float-op + integer-op TODO blocks listed in-file), Common/Memdata (complete
incl. decode_encode_val_general — carries 2 hypotheses pending Flocq bit
round-trips — and memval_inject section), Flocq/Binary+Bits+Round (computable
IEEE-754 arithmetic all modes; Tests.lean = 75 passing #guards; correctness
proofs = stage 3 TODO), Lib/Floats (add/sub/mul/div/fma/sqrt, conversions,
x86 NaN policy).

**WAVE 4 INTERRUPTED — monthly spend limit hit 2026-07-28 ~10:35.**
State secured; RESUME NOTES (next session: restart these as fresh agents with
the boilerplate; the checkpoint commit `ca19e08` holds all partial work):

1. Common/Memory.lean — EXISTS, RED, import parked (commented out) in
   LCC.lean. Agent died at "add import + build" step, so the file is
   written but never survived a build iteration. Known issue: its
   load_store_similar/load_store_same (~lines 1171-1220) call
   decode_encode_val_general with hf64/hf32 args that NO LONGER EXIST
   (signature became hypothesis-free) — drop those args. Then iterate to
   green, re-enable the import. Original task: wave-4 agent-1 spec (defs +
   ZMap + ops + load/store theory; stop before extends/inject).
2. Lib/Integers.lean ext — agent died mid-write leaving broken edits;
   working tree was RESTORED to the wave-3 green version (partial work
   preserved only in commit ca19e08: `git show ca19e08:LCC/Lib/Integers.lean`).
   Restart from the wave-4 agent-2 spec (absorb Values gap-fills +
   add_carry/sub_overflow/negative/shr_carry/shrx/mods_divs/pow2/translate_cmpu).
3. Common/Values.lean — phase 1 (float ops) LANDED GREEN (16 conversions,
   addf-family, floatofwords, Float.from_words gap-fill in Floats.lean).
   Phase 2 (delete gap-fill section, integer-blocked lemmas) never ran —
   folds into the restarted agent-2/3 pair (same polling scheme).
4. Flocq Bits round-trips — COMPLETE and green (both round-trips, decoder
   restructured to FF2B+proof, Float.of_to_bits/to_of_bits, Memdata
   hypotheses discharged). Nothing to resume. docs/progress/FlocqBits.md.
5. Switch/Unityping/UnionFind — Switch.lean + Unityping.lean EXIST (agent
   died "fixing length_solve_rec's two failing cases" in Unityping);
   UnionFind.lean was never created. Neither is imported by LCC.lean, so
   root build is unaffected. Check each: build, fix or finish per the
   wave-4 agent-5 spec.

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
