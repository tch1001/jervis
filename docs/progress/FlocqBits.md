# Flocq Bits round-trip proofs (wave 4, agent 4)

Files touched: `LCC/Flocq/Bits.lean` (rewritten proofs + decoder restructure),
`LCC/Lib/Floats.lean` (additive: 4 theorems), `LCC/Common/Memdata.lean`
(hypothesis removal on `decode_encode_val_general` only).

## What's proved (all mirror /home/degen2/lcc/flocq/IEEE754/Bits.v, zero sorry/axioms)

`Pos` layer (LCC/Flocq/Bits.lean):
- `Pos.toNat_ofNat2`, `Pos.ofNat2_toNat` — `ofNat2`/`toNat` inverses.
- `Pos.digits2_spec` — `2^d ≤ 2p ∧ p < 2^d` for `d = digits2 p` (subtraction-free
  form of Flocq `Zdigits_correct`); corollaries `digits2_le_iff`
  (= `Zdigits_le_Zpower`/`Zpower_gt_Zdigits`) and `digits2_eq`
  (= `Zdigits_unique` for `[2^k, 2^(k+1))`).

Generic `(mw, ew)` layer:
- `split_join_bits`, `join_bits_range`, `join_split_bits` (the latter stated
  with `split_bits` inlined so it rewrites directly).
- `binary_float_of_bits_aux_correct` — decoder output is always
  `valid_binary`. Takes Flocq's section hypotheses explicitly:
  `0 < mw`, `0 < ew`, `mw + 1 < 2^(ew-1)` (= `Hmw`/`Hew`/`Hmax : prec < emax`).
  Flocq proves this via reals (`bounded_canonical_lt_emax`, `mag`); LCC's
  `bounded` is decidable arithmetic, so the proof is `digits2` bounds + `omega`.
- `binary_float_of_bits` RESTRUCTURED: now
  `FF2B _ (binary_float_of_bits_aux_correct …)` exactly like Coq — the
  runtime `valid_binary` re-check and unreachable `+0.0` fallback are gone.
  **Signature change**: it now takes the three hypotheses
  (`binary_float_of_bits mw ew hmw hew hmax x`); b32/b64 discharge them with
  `by decide`. Still computable (proof arg erased); `LCC.Flocq.Tests` (75
  `#guard`s) still passes.
- `bits_of_binary_float_range` (`0 ≤ bits < 2^(mw+ew+1)`; `Hmw` kept as `_hmw`
  for interface fidelity, unused).
- Round trips: `binary_float_of_bits_of_binary_float` and
  `bits_of_binary_float_of_bits` — both directions, full generality.
  (`split_bits_of_binary_float`/`split_bits_inj` were not needed and are not
  ported; the encode-side proof inlines the `split_join_bits` applications.)

BitVec specializations:
- `b32_of_bits_of_b32`, `bits_of_b32_of_bits`, `b64_of_bits_of_b64`,
  `bits_of_b64_of_bits` — the `BitVec.ofInt`/`toNat` bridge uses
  `bits_of_binary_float_range` + `BitVec.toNat_ofInt`/`isLt`.

LCC/Lib/Floats.lean (statements exactly as lib/Floats.v):
- `Float.of_to_bits`, `Float.to_of_bits`, `Float32'.of_to_bits`,
  `Float32'.to_of_bits`.

LCC/Common/Memdata.lean:
- `decode_encode_val_general` no longer takes the `hf64`/`hf32` hypotheses —
  discharged by `Float.of_to_bits`/`Float32'.of_to_bits` in the simp set.
  `decode_encode_val_similar` and the rest of Memdata rebuild green
  (`lake build LCC.Common.Memdata` and `LCC.Flocq.Tests` both pass).

## ⚠ Integration note for the orchestrator

The in-flight wave-4 **Memory.lean agent** wrote `load_store_similar` /
`load_store_similar_2` / `load_store_same` carrying the now-removed
`hf64`/`hf32` hypotheses and calling
`decode_encode_val_general hf64 hf32 v chunk chunk'` (LCC/Common/Memory.lean
~line 1171–1220, marked with `TODO(flocq)` comments anticipating exactly this
change). That file was being actively edited by its own agent, so I did NOT
touch it. Fix is mechanical: drop the two hypotheses from the three theorems
(and their `TODO(flocq)` doc comments), call
`decode_encode_val_general v chunk chunk'`, and adjust the two internal call
sites; downstream users get strictly weaker signatures.

## Gotchas for future agents

- `Pos.ofNat2` is well-founded recursion → no defeq unfolding; use
  `unfold ofNat2` + `dif_neg`/`if_pos` (see `ofNat2_toNat`).
- `omega` here does the heavy lifting: it treats `a * b` (both variables) and
  `(2:Int)^k` as atoms, knows `2^(k+1) = 2*2^k` normalization, bridges
  `Nat`/`Int` casts and `Int.toNat` — but does NOT know `0 < 2^k` or pow
  monotonicity; supply those (`two_pow_pos`, `Nat.pow_le_pow_right`,
  `natCast_two_pow`, `two_pow_pred`, `two_pow_split` helpers in Bits.lean).
- Products must appear with syntactically identical atoms across hypotheses
  and goal for omega; relate different products with
  `Int.mul_le_mul_of_nonneg_right` / `Int.add_mul` / `Int.mul_comm` `have`s.
- Rewriting under `FF2B`'s proof argument: `rw` fails (dependent motive), but
  `simp only [haux, bits_of_FF2B_*]` works (proof-irrelevant congruence);
  the per-constructor `bits_of_FF2B_*` rfl-lemmas exist for exactly this.
- Not in core Lean 4.32: `set`, `rcases`, `by_contra`, `push_cast`, `ring`,
  `positivity`, `Int.emod_add_ediv`, `Int.ediv_ediv_eq_ediv_mul`. Available and
  load-bearing: `Int.ediv_emod_unique`, `Int.add_mul_ediv_left`,
  `Int.add_mul_emod_self_left`, `Int.add_emod_right`, `Int.emod_eq_of_lt`,
  `Int.ediv_eq_zero_of_lt`, `Int.le_ediv_iff_mul_le`, `Int.ediv_lt_iff_lt_mul`,
  `generalize … at`.

## TODO (none blocking)

- Coq's `split_bits_of_binary_float` + `split_bits_inj` not ported (unused by
  CompCert's Floats.v surface; add if a later file wants them).
- Stage-2 Flocq work (op correctness `B*_correct`, `Bconv`, `BofZ` lemma
  cluster) unaffected — see docs/flocq-strategy.md §3.
