# Common/Memory.lean — progress

`LCC/Common/Memory.lean` now ports the executable CompCert block-memory model
and its end-to-end public proof API.  It builds without `sorry`, custom axioms,
or `unsafe`, is imported by `LCC.lean`, and supports Globalenvs, Events,
Smallstep, Behaviors, and Separation.

## Implemented surface

- The `Mem` state and invariants; validity, current/max permissions, range
  permissions, accesses, and (weak) valid pointers.
- Executable `empty`, `alloc`, `free`, `free_list`, `load`, `loadv`,
  `loadbytes`, `store`, `storev`, `storebytes`, and `drop_perm` operations.
- Load/store interaction, overlap and chunk compatibility, byte-list
  splitting/concatenation, allocation freshness, and free/drop permission laws.
- `unchanged_on`, including load/store/storebytes/allocation/free/drop
  preservation and transitivity.
- Generic `mem_inj`, full `Mem.inject`, `Mem.extends`, no-overlap,
  representability, address transport, and value/pointer transport.
- Mapped, unmapped, outside, parallel, and identity-specialized preservation
  for stores, byte stores, allocation, free, and permission drops.
- Injection composition, extension/injection composition, flat and neutral
  injections, and neutral preservation for allocation and stores.

Some internal Coq helpers use Lean-specific private names ending in
`_mem_inj`; their public CompCert-facing wrappers retain the expected names and
statements.  `ZMap` and interval support have been extracted to
`LCC/Lib/Maps.lean` and `LCC/Lib/Intv.lean`.

## Maintenance notes

- `decode_encode_val_general` in Memdata no longer needs floating-point
  round-trip hypotheses.
- For dependent `ShapeDecoding` elimination, generalize a constructor-valued
  index before cases when Lean cannot synthesize the motive.
- State operation equations are easiest to project by first deriving equality
  with the operation result and then applying `congrArg` to the desired field.
- Keep `range_perm` folded when rewriting operation branches with `if_pos` or
  `if_neg`; an unfolded lambda may not match syntactically.
- Prefer `nomatch h` for impossible `none = some _` equations when
  `Option.noConfusion` leaves universe metavariables.
