# LCC agent continuity requirements

This port is long-running and must remain recoverable if an agent, session, or
usage window stops unexpectedly.

- Make small, coherent checkpoint commits regularly; do not allow many
  completed modules or hours of work to accumulate only in the working tree.
- Before each checkpoint, build every newly added or changed module explicitly.
  Also run the root build when integration state permits.
- Never claim the tree is green merely because `lake build` succeeds when new
  modules have not yet been imported by `LCC.lean`.
- After each meaningful milestone, update `PROGRESS.md` and the relevant
  `docs/progress/*.md` file with completed work, current failures, omitted
  theorems/TODOs, and the exact next step.
- Keep `README.md` status figures and claims synchronized with verified current
  state.
- Before ending or when approaching a usage/time limit, leave a final recovery
  checkpoint: save all useful edits, record failing commands and diagnostics in
  `PROGRESS.md`, and commit the coherent state. Do not discard another agent's
  concurrent changes.
- Continue enforcing the project rule of no `sorry`, custom axioms, or unsafe
  proof escapes unless the user explicitly changes that policy.
