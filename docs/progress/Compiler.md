# Driver/Compiler port

Current checkpoint (2026-08-19): `LCC/Driver/Compiler.lean` is green under
`lake env lean -DwarningAsError=true` and `lake build LCC.Driver.Compiler`.

Implemented from `driver/Compiler.v`:

- constructive `CompilerPrinters` interface for the five extraction-only
  printer parameters;
- `apply_total`, `apply_partial`, `print`, `time`, `total_if`, and
  `partial_if`;
- the complete executable pass pipelines `transf_rtl_program`,
  `transf_cminor_program`, `transf_clight_program`, and `transf_c_program`;
- extraction anchors `transl_init` and `cexec_do_step`;
- print identity, optional-pass matching, `TransfIfLink`, forward-simulation
  identity, and optional-pass simulation lemmas;
- the fully typed/proof-carrying `backend_passes` suffix and the stable
  `lowering_passes` chain from Clight through Cshmgen/Cminorgen and every
  backend pass to Asm;
- executable-to-relational correctness for the complete RTL and Cminor
  pipelines (`transf_rtl_program_match`, `transf_cminor_program_match`);
- frontend-to-backend full pass composition (`CompCert's_passes`, `match_prog`,
  `transf_c_program_match`);
- top-level driver theorem chain (`transf_c_program_correct` and
  `separate_transf_c_program_correct`) through `Semantics` relation composition.

The remaining source tail is complete in this checkpoint.  The file now has
no placeholders, no custom axioms, no `unsafe`, and no elaboration-limit
workarounds.

Exact next step: rerun aggregate verification on the repository checkpoint,
complete final doc/metadata checks, and push the checkpoint to the remote for
the GPT-5.3 latency experiment.
