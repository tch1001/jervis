# Flocq strategy: IEEE-754 formalization for LCC

*Research date: 2026-07-28. Covers: what CompCert actually needs from Flocq, the state of
IEEE-754 formalization in the Lean 4 ecosystem, and a recommended porting strategy.*

CompCert vendors **Flocq 4.2.2** (`/home/degen2/lcc/flocq`, ~31.4k lines of Coq, LGPL-2.1+).
Only three library files (plus the per-arch `Archi.v` files) import Flocq directly:

| File | Lines | Role |
|---|---|---|
| `/home/degen2/lcc/lib/Floats.v` | 1,464 | `Float`/`Float32` modules — the FP API the *rest of the compiler* uses |
| `/home/degen2/lcc/lib/IEEE754_extra.v` | 1,492 | CompCert-authored extras on top of Flocq (`BofZ`, `ZofB`, `Bconv`, `Bparse`, …) |
| `<arch>/Archi.v` (x86_64 etc.) | ~10 rel. lines | NaN-payload policy constants (`default_nan_64`, `choose_nan`, `fma_order`, …) |

This is the single most important structural fact: **the Flocq dependency is fully
encapsulated behind `Floats.v`**. Every other CompCert file sees only `Float.add`,
`Float.cmp`, `Float.to_bits`, etc., plus the ~200 derived lemmas Floats.v proves about them.
The porting strategy can therefore treat "an FP kernel satisfying the Flocq interface" as a
swappable component.

---

## 1. What CompCert needs from Flocq (the required surface)

### 1.1 Types (from `IEEE754.Binary` / `IEEE754.BinarySingleNaN`)

- `binary_float prec emax` — inductive with `B754_zero (sign)`, `B754_infinity (sign)`,
  **`B754_nan (sign) (payload : positive)`** (payload carried, with a `nan_pl` well-formedness
  bound), `B754_finite (sign) (mantissa) (exp)` + validity proof.
  `float := binary64 = binary_float 53 1024`, `float32 := binary32 = binary_float 24 128`.
- `mode` — rounding modes `mode_NE | mode_ZR | mode_DN | mode_UP | mode_NA`
  (CompCert uses `mode_NE` almost everywhere, `mode_ZR` for float→int truncation via `ZofB`,
  and round-to-**odd** — `Zrnd_odd` — inside `IEEE754_extra` for the int64→float32
  double-rounding argument).

NaN payloads are **not optional** for CompCert: `to_bits`/`of_bits` must be a bit-exact
round-trip on all values including NaNs; `of_single`/`to_single` do payload
expansion/truncation (`Pos.shiftl_nat p 29`); every arithmetic op is parameterized by an
arch-specific NaN-propagation function (`binop_nan`, `fma_nan`, quiet-bit setting via
`quiet_nan_64_payload`). This models real hardware differences (x86 vs ARM vs RISC-V NaN
behavior) and is observable in C programs through unions/memcpy.

### 1.2 Operations used by `Floats.v` (all **computable** on the mantissa/exponent integers)

| Category | Flocq names |
|---|---|
| Arithmetic | `Bplus`, `Bminus`, `Bmult`, `Bdiv`, `Bsqrt`, `Bfma`, `Bopp`, `Babs` (each takes a NaN-handler + `mode`) |
| Comparison | `Bcompare` (→ `option comparison`, `None` iff unordered), `Beq_dec` |
| Format conversion | `Bconv` (binary32 ↔ binary64, NaN handler + mode) |
| Bit encoding | `bits_of_b32/b64`, `b32/b64_of_bits`, `bits_of_binary_float`, `binary_float_of_bits(_aux)`, `join_bits`/`split_bits` |
| Classification | `is_finite`, `is_nan`, `Bsign` |
| Semantics map | `B2R : binary_float → ℝ` |

### 1.3 Theorems used by `Floats.v` (per operation)

- Correctness: `Bplus_correct`, `Bminus_correct`, `Bmult_correct`, `Bdiv_correct`,
  `Bsqrt_correct`, `Bfma_correct`, `Bconv_correct`, `Bcompare_correct` — each of the shape
  "if no overflow, `B2R (Bop x y) = round radix2 fexp (round_mode m) (B2R x ⊙ B2R y)` and
  finiteness/sign facts; on overflow, `binary_overflow` behavior".
- Bit-level: `binary_float_of_bits_of_binary_float`, `bits_of_binary_float_of_bits`
  (round-trips), `bits_of_binary_float_range`.
- Misc: `Bcompare_swap`, `Bsign_FF2B`, `is_finite_FF2B`, `B2R_inj`, `B2R_Bsign_inj`.

### 1.4 `IEEE754_extra.v` (CompCert's own layer — must be ported regardless)

Imports `Core Digits Operations Round Bracket Sterbenz BinarySingleNaN Binary Round_odd`.
Defines and proves:

- `BofZ : Z → binary_float` (exact int→float via `binary_normalize`) with ~20 lemmas:
  `BofZ_exact`, `BofZ_plus/minus/mult`, `BofZ_mult_2p`, **`BofZ_round_odd`** (the
  round-to-odd double-rounding theorem behind `Float32.of_longu`), `integer_representable`.
- `ZofB`, `ZofB_range : binary_float → option Z` (truncation toward zero) + inversion lemmas
  (`ZofB_correct`, `ZofB_range_inversion`, `ZofB_range_widen`, `ZofB_range_Bconv`, …).
- `Bconv` + `Bconv_correct`, `Bcompare_Bconv_widen`, `Bconv_BofZ`.
- `Bexact_inverse` (power-of-2 reciprocals — justifies `x / c → x * (1/c)` optimization),
  `Bdiv_mult_inverse`.
- `Bmult2_Bplus` (justifies the `x + x` / `2 * x` strengthening and the
  `from_words`-based int→double conversion tricks in `Floats.v`, e.g. the
  `0x4330_0000`/`0x4530_0000` constructions).
- `Bparse` (correctly-rounded decimal/hex literal → float, used by the C front-end for FP
  literals) — needs `Bracket`/`Round` (sticky-bit rounding from the Calc layer).
- `round_odd_flt` / `round_odd_fix` (from `Prop.Round_odd`).

### 1.5 Flocq internals transitively required

`Core` (Zaux, Raux, Defs, Digits, Float_prop, Round_pred, Generic_fmt, Round_NE, FIX, FLX,
FLT, Ulp) ≈ 14.4k lines; `Calc` (Bracket, Operations, Div, Sqrt, Plus, Round) ≈ 2.6k;
`IEEE754` (BinarySingleNaN 3.8k, Binary 1.5k, Bits 0.7k) ≈ 6k; `Prop.Sterbenz` +ed
`Prop.Round_odd` ≈ 1.4k. **Total needed subset ≈ 24k lines of Coq** (the remaining `Prop`
files — Double_rounding, Relative, Plus_error, Mult_error, Div_sqrt_error — are *not*
needed by CompCert).

The whole theory rests on ℝ (`B2R`, `round : ℝ → ℝ`); Mathlib's `Real` and analysis
library covers everything Coq's `Reals` provides here (powers, `Rabs`, ln/log for `mag`, …).

---

## 2. Lean 4 ecosystem survey (as of mid-2026)

### 2.1 Mathlib — **unusable**

- `Mathlib.Data.FP.Basic` (Mario Carneiro, mathlib3-era, marked *experimental*): an
  `FP.Float` inductive (`inf | nan | finite`), only round-to-nearest-even, no NaN payloads,
  no bit-level encoding, and the key functions (`ofPosRatDn`, `nextUpPos`, …) are `unsafe`
  with `lcProof` placeholders — the file's own TODO says "Prove these and drop 'unsafe'".
  Zero correctness theorems about arithmetic. Nobody builds on it; the second Flean project
  (below) explicitly bills itself as "a replacement of Mathlib.Data.FP".
- `Float`/`Float32` in core Lean are opaque `extern` types bound to C doubles — no kernel
  reasoning possible without axioms.
- Community consensus (Zulip "Floating-point library" (Nov 2023) and "IEEE floats" (Feb 2022)
  threads): no official Mathlib FP theory exists; porting Flocq was described by Mario
  Carneiro as "definitely a long term project".

### 2.2 FloatSpec — a literal Flocq port, incomplete

- **Repo:** <https://github.com/Beneficial-AI-Foundation/FloatSpec> (Apache-2.0, Lean
  4.27.0-rc1 + Mathlib; ~70.7k lines; last commit 2026-06-11 "Falcon bridge: IEEE-754
  decoder, Flocq compat restoration, and proof fills").
- **Structure mirrors Flocq file-for-file**: `Core/{Zaux,Raux,Defs,Digits,Generic_fmt,
  Round_NE,FIX,FLX,FLT,FTZ,Ulp,Float_prop,Round_pred}`, `Calc/{Bracket,Operations,Div,
  Plus,Round,Sqrt}`, `Prop/{Sterbenz,Round_odd,Relative,…}`, `IEEE754/{Binary,
  BinarySingleNaN,Bits,PrimFloat,Decoder}`, plus a Pff legacy layer.
- **What's actually proven:** `IEEE754/Bits.lean` — **0 sorries**, full
  `split_bits`/`join_bits`, `bits_of_binary_float_of_bits` and
  `binary_float_of_bits_of_binary_float` round-trips, NaN-payload bit encodings.
  `BinarySingleNaN.lean` — mode-parameterized `B754_plus/mult/div/sqrt` with `_correct`
  theorems, only 2 sorries. `FullFloat` carries NaN sign+payload (`F754_nan s payload`).
- **What's missing / weak:** **406 sorries total**, concentrated in `Prop/`
  (Double_rounding 101, Relative 42, **Round_odd 40** — which CompCert needs, Div_sqrt_error
  22, Plus_error 18) and `Pff/` (121); `Core/Digits` 16, `Core/Ulp` 10, `Generic_fmt` 9,
  `IEEE754/Binary` 9. The payload-level ops in `Binary.lean` (`binary_add/sub/mul/div`)
  are **noncomputable** (defined as "round the real sum" rather than Flocq's computable
  mantissa algorithms), and one April-2026 commit had to *weaken* `binary_add_correct` to
  truncation rounding to match the implementation. No `Bconv`, no `Bfma`, no
  `BofZ`/`ZofB` analogue. Uses an idiosyncratic Hoare-triple (`do`-monad) spec style
  throughout.
- **Assessment:** the right *architecture* (it is exactly a Flocq port, payloads included)
  but roughly 60–70% done in the layers CompCert needs, with the top `Binary` layer's
  operational definitions not yet faithful to Flocq. Development is LLM-assisted and active
  but the sorry count has been substantial for months.

### 2.3 flean (MinusGix) — most complete FP proofs in Lean, wrong NaN model

- **Repo:** <https://github.com/MinusGix/flean> (MIT + Apache-2.0 dual; Lean
  v4.27.0-rc1 + Mathlib; **~96.9k lines / 112+ files**; very active — last commit
  **2026-07-21**).
- **What's proven (essentially sorry-free):** only 6 `sorry`s in the whole tree, all in a
  tactic-testcase file (`BoundCalc/TestCases.lean`) or comments. Coverage:
  - Generic `FloatFormat` (incl. `StdFloatFormat` with `Binary32`, `Binary64` instances);
    generic over any linear ordered field (ℝ, ℚ).
  - **All five IEEE 754 rounding modes** with rounding-correctness (`RMode` classes).
  - `fpAdd/fpSub/fpMul/fpDiv/fpSqrt/fpFMA` with `_correct` theorems of the form
    "result = round(exact real result)"; Sterbenz; error-free transformations (2Sum,
    TwoProduct, Veltkamp, double-double); `roundToIntegral`, `scaleB/logB`, min/max,
    verified exp/log; comparison/ordering theory.
  - **Bit-level encode/decode**: `toBits`/`ofBits` with `toBits_ofBits` and
    `ofBits_toBits` round-trip theorems; storage-format conversions (incl. narrowing
    binary64→binary32-style `MixedPrecision`/`Narrowing` machinery); certified Binary32
    literal bridge (July 2026).
- **The blocker:** its `Fp` type is `Zero | NaN | Inf | Finite …` with a **single
  collapsed NaN** — "NaN payloads collapse to a single `Fp.NaN` at the abstract level"
  (their own docs), and `toBits` therefore lands in a *quotient* (`FpQuotient`) that
  identifies all NaN bit patterns. CompCert semantics distinguishes NaN payloads
  observably (§1.1), so flean's `Fp` cannot directly be CompCert's `float`. Also: ops are
  spec-level (round of an exact field value) rather than Flocq's integer-computable
  algorithms — fine for proofs, but LCC needs computability for `Decidable` equality,
  constant folding in the compiler itself, and `native_decide`-free evaluation.
- **Assessment:** by far the deepest *proved* rounding/arithmetic theory in Lean. Ideal as
  the **proof backend** for the real-arithmetic content; not directly usable as the
  CompCert float *type*.

### 2.4 Others (not viable as foundation, worth knowing)

- **Flean (Joseph McKinsey)** — <https://github.com/josephmckinsey/Flean> (Apache-2.0, 9
  stars, last push 2026-04-07; write-up: "Flean: floating point numbers in Lean, mostly
  done!", <https://josephmckinsey.com/flean2.html>). Rounding functions ℚ→float for a
  `[C : FloatCfg]`, valid-rounding predicates, no bit encodings/NaN payloads/op
  correctness at CompCert's level. A good small library, subset of what flean covers.
- **lean-float (Richard Copley)** — <https://github.com/bustercopley/lean-float>: 79 KB
  experiment, last push 2025-04-07, no license. Dead end.
- **FLoPS** (arXiv 2602.15965, 2026): Lean 4 formalization of IEEE **P3109**
  (low-precision ML formats), built because "Lean 4 was chosen due to Mathlib" — confirms
  no prior binary64 standard library existed; not binary32/64.
- **TorchLean / leanx** (arXiv 2602.22631): executable IEEE-754 Float32 model for NN
  verification; rounding *models*, not a verified FP theory.
- **interval (Geoffrey Irving)** — <https://github.com/girving/interval>: verified
  interval arithmetic over a custom 64-bit fixed/floating representation; deliberately
  avoids IEEE-754. Not applicable.
- **No official Flocq port exists** from the Flocq authors or the Rocq→Lean tooling side;
  no Mathlib effort is underway (checked Zulip archives through 2026).

### 2.5 Coverage matrix vs. the required surface (§1)

| Requirement | Mathlib | FloatSpec | flean (MinusGix) |
|---|---|---|---|
| binary32/64 types | – | ✓ (`Binary754 prec emax`) | ✓ (`Binary32/64` formats) |
| **NaN sign+payload in type** | ✗ | **✓** (`F754_nan s pl`) | **✗ (collapsed NaN)** |
| 5 rounding modes | NE only | ✓ (BinarySingleNaN layer) | ✓ (proved) |
| Round-to-odd (`BofZ_round_odd`) | ✗ | partial (Round_odd: 40 sorries) | sticky/odd machinery present (`StickyExtract`), not Flocq-shaped |
| Computable `Bplus/Bmult/…` | ✗ | ✗ at payload level (noncomputable) / ✓-ish in SingleNaN | ✗ (spec-level round) |
| Op correctness (`B*_correct`) | ✗ | plus/mult ✓ (SingleNaN), div/sqrt partial | ✓ add/sub/mul/div/sqrt/FMA |
| `Bcompare` + correctness | ✗ | partial (PrimFloat layer) | ✓ (order theory) |
| `Bconv` 32↔64 + correctness | ✗ | ✗ | ~ (mixed-precision/narrowing, needs adaptation) |
| Bit encode/decode + round-trip | ✗ | **✓ (0 sorries)** | ✓ but quotients NaNs |
| `BofZ`/`ZofB` int↔float | ✗ | ✗ | derivable (round of ℚ; `roundToIntegral`, `ExactInt`) |
| `Bparse` (literals) | ✗ | ✗ | Binary32 literal bridge only |
| `Bexact_inverse`, `Bmult2_Bplus` | ✗ | ✗ | ✗ (would be new proofs on top) |
| Sorry-free in needed scope | ✗ | ✗ (~150+ in needed scope) | ✓ |
| License | Apache-2.0 | Apache-2.0 (⚠ derived from LGPL Flocq) | MIT/Apache-2.0 |
| Activity | maintained, not developed | active (June 2026) | very active (July 2026) |

**Conclusion of the survey:** nothing can be taken off the shelf. FloatSpec has the right
shape and flean has the right proofs; neither has both, and neither covers
`IEEE754_extra` (which is CompCert-specific and must be ported by us in any scenario).

---

## 3. Strategy options

### (a) Hand-port the Flocq subset (~24k lines Coq) + IEEE754_extra + Floats.v

Faithful translation, keeping Flocq's computable definitions and theorem names.

- **Effort:** the honest comparison point is FloatSpec: a funded, LLM-assisted team has
  spent ~a year on exactly this and still has 406 sorries. Realistic estimate for the
  CompCert-needed subset done carefully: **6–12 person-months**, dominated by
  `Generic_fmt`/`Ulp`/`Round`/`Bracket` real-analysis lemmas and the `binary_normalize`
  and `Bplus_correct`-family proofs (Flocq's hardest).
- **Pros:** exact fit, end-to-end trust, no external dependency churn, names map 1:1 so
  the `Floats.v`/`IEEE754_extra.v` ports are mechanical afterwards.
- **Cons:** it is the single largest proof item in the whole LCC project and sits at the
  root of the dependency tree — doing it first blocks everything (`Values`, `Memdata`,
  every operational semantics file, constant folding) for months.
- **License note:** a translation of Flocq is a derivative work → that component must stay
  **LGPL-2.1+** (fine for LCC, since CompCert's own files are LGPL/INRIA-NC anyway; just
  keep the kernel in its own directory with its own license header).

### (b) Build on an existing library

Only flean is proof-complete enough to build on. The work is: define a payload-carrying
`Binary754` type, map its non-NaN fragment onto flean's `Fp Binary64`/`Fp Binary32`,
implement computable ops, and transport flean's `_correct` theorems across the mapping;
add `Bconv`, `BofZ/ZofB`, round-odd conversions, `Bparse`, `Bexact_inverse`,
`Bmult2_Bplus` on top.

- **Effort:** **3–5 person-months**, mostly wrapper/transport engineering plus the
  genuinely new `IEEE754_extra` content (which exists in no library and is ~1.5k lines of
  nontrivial Coq).
- **Pros:** skips re-proving the hard rounding theory (flean's strongest asset);
  sorry-free foundation today.
- **Cons:** flean is a one-person, fast-churning repo (must pin a commit and expect
  breakage); its generic-ordered-field abstraction is a mismatch to transport through;
  its spec-level (noncomputable-flavored) ops still leave us writing and verifying the
  computable mantissa algorithms if we want executable semantics. FloatSpec is *not*
  recommendable as a foundation until its sorry count in `Core`/`Prop.Round_odd` drops,
  but it is a useful crib (its `Bits.lean` is done and Apache-licensed).

### (c) Axiomatize the FP kernel behind an interface, swap proofs in later

Port `Floats.v` → `LCC/Lib/Floats.lean` *now*, against an explicit `FloatKernel`
interface: the `binary_float` inductive (defined concretely, with payloads — the *type*
and the *computable operations* are cheap to define; Flocq's op definitions are ~1k lines
of straightforward integer code in `Binary.v`/`Bits.v`/`Calc`), with the ~40–60
`*_correct` theorems of §1.3 stated exactly and proved by `axiom`/`sorry` in **one
quarantined file** (`FloatKernelAxioms.lean`).

- **Effort to unblock:** **2–4 weeks** for the kernel definitions + `Floats.lean` +
  `IEEE754_extra.lean` statements. The other ~200 Floats.v lemmas mostly *follow* from
  the kernel axioms, so they get real proofs immediately.
- **Honest trust assessment:** until the axioms are discharged, LCC's correctness theorem
  is conditional on ~40–60 unproven FP statements. These are *true* statements (verbatim
  Flocq theorems, machine-checked in Coq for 15 years), so the practical soundness risk
  is mis-*transcription*, not mathematical falsehood — mitigable by diff-reviewing each
  statement against Flocq and by `#eval`-testing the computable ops against hardware
  floats on random bit patterns (possible precisely because we keep the ops computable).
  Still: **any paper/claim about LCC must state the axiom set until it's empty.** The
  discipline that makes this safe: axioms only for verbatim Flocq theorem statements,
  never for LCC-invented lemmas; `#print axioms` in CI on the final theorem to keep the
  list visible and shrinking.

### Recommendation: staged (c) → (b)/(a) hybrid

1. **Now (weeks):** Option (c). Define the concrete, computable, payload-carrying
   `Binary754` kernel (translating Flocq's *definitions* — `Binary.v` + `Bits.v` + the
   small `Calc` algorithms — which is mechanical), state the required theorem surface as
   axioms in one file, and port `Floats.v`/`IEEE754_extra.v` on top. This unblocks the
   entire rest of the CompCert port, and because only `Floats`/`Archi` ever touch the
   kernel, nothing downstream changes when proofs land.
2. **In parallel / later (months):** discharge the axioms, hardest-last:
   bits round-trips first (cheap; crib FloatSpec's finished, Apache-licensed
   `IEEE754/Bits.lean`), then `Bcompare`/`Bopp`/`Babs`/`Bconv`, then the
   `binary_normalize`/`BofZ` cluster, then `Bplus/Bmult/Bdiv/Bsqrt_correct` — for these,
   evaluate at that point whether transporting flean's sorry-free correctness theorems
   (option b) is cheaper than hand-porting Flocq's proofs (option a); flean's July-2026
   trajectory (Binary32 end-to-end certification work) suggests it will keep improving.
   Watch FloatSpec: if its `Core`+`IEEE754` layers reach sorry-free, wholesale adoption
   becomes attractive since its names match Flocq's.
3. **Keep** `/home/degen2/lcc/flocq` as the reference oracle; every axiom file cites the
   exact Flocq lemma (file + name) it transcribes.

This is also how CompCert itself evolved historically (early CompCert axiomatized floats
until Flocq integration in 2013), which is decent precedent that the interface boundary
is stable.

---

## Sources

- FloatSpec: <https://github.com/Beneficial-AI-Foundation/FloatSpec>, <https://reservoir.lean-lang.org/@Beneficial-AI-Foundation/FloatSpec>
- flean: <https://github.com/MinusGix/flean>
- Flean (McKinsey): <https://github.com/josephmckinsey/Flean>, <https://josephmckinsey.com/flean2.html>
- Mathlib `Data.FP.Basic`: <https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/FP/Basic.html>
- Zulip: [Floating-point library (Nov 2023)](https://leanprover-community.github.io/archive/stream/270676-lean4/topic/Floating-point.20library.html), [IEEE floats (Feb 2022)](https://leanprover-community.github.io/archive/stream/270676-lean4/topic/IEEE.20floats.html)
- lean-float: <https://github.com/bustercopley/lean-float>
- FLoPS (P3109 in Lean): <https://arxiv.org/abs/2602.15965>; TorchLean: <https://arxiv.org/abs/2602.22631>
- interval (G. Irving): <https://github.com/girving/interval>
- Lean `Float` reference: <https://lean-lang.org/doc/reference/latest/Basic-Types/Floating-Point-Numbers/>
- Local sources: `/home/degen2/lcc/lib/Floats.v`, `/home/degen2/lcc/lib/IEEE754_extra.v`, `/home/degen2/lcc/flocq/` (v4.2.2), `/home/degen2/lcc/x86_64/Archi.v`
