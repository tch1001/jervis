/-
  LCC — Lean C Compiler
  Port of Flocq's computable IEEE-754 rounding and arithmetic pipeline
  (DEFINITIONS only; `*_correct` theorems come with the Stage-2 proof effort,
  see docs/flocq-strategy.md §3).

  Sources of truth, per definition (cited in each doc comment):
    Coq stdlib `Floats/SpecFloat.v`                  — the proof-free computable pipeline
      (`shr_record`, `shr_1`, `shr`, `shl_align`, `binary_round`, `binary_normalize`,
       `SFdiv_core_binary`, `SFsqrt_core_binary`, `new_location*`, and the `SF*` ops;
       SpecFloat hard-codes round-to-nearest-even).
    /home/degen2/lcc/flocq/IEEE754/BinarySingleNaN.v (Flocq 4.2.2) — the same pipeline
      *parameterized by a rounding mode* (`mode`, `choice_mode`, `overflow_to_inf`,
      `binary_overflow`, `binary_fit_aux`, `binary_round_aux`, and the mode-taking
      `Bplus`/`Bminus`/`Bmult`/`Bdiv`/`Bsqrt`/`Bfma`).  We port the mode-parameterized
      versions; stdlib's `SFadd` etc. are our `SFadd _ _ .mode_NE` etc.
    /home/degen2/lcc/flocq/Calc/Round.v              — `cond_incr`, `round_N`,
      `round_sign_DN`, `round_sign_UP` (the `choice_mode` building blocks).
    /home/degen2/lcc/flocq/Calc/Operations.v         — `Falign`, `Fplus`, `Fmult`
      (exact float arithmetic used by `Bfma`).
    /home/degen2/lcc/flocq/IEEE754/Binary.v          — the payload-carrying operations
      (`Bplus plus_nan m x y := BSN2B (plus_nan x y) (Bplus m (B2BSN x) (B2BSN y))`, …).
    /home/degen2/lcc/lib/IEEE754_extra.v (CompCert)  — `BofZ`, `ZofB`, `ZofB_range`, `Bconv`.

  Global conventions and deviations (see also LCC/Flocq/Binary.lean):
  - Coq `Z` is Lean `Int`, `positive` is `LCC.Pos`, `comparison` is `Ordering`.
  - Where Coq case-splits on the constructors `Z0`/`Zpos`/`Zneg` of `Z`, we test the
    sign and convert magnitudes with `Pos.ofNat2`/`Int.natAbs` (Lean's `Int` is not a
    binary representation).  Likewise `Z.shiftl m s` (for `s ≥ 0`) is written
    `m * 2 ^ s.toNat` (Coq `Z.shiftl_mul_pow2`), `Zpos (Pos.mul mx my)` is written as
    multiplication of the `Int` images, and `Z.sqrtrem` is `Nat.sqrt` + a subtraction.
  - Flocq builds well-formed results via `..._correct` proofs (`SF2B _ (proj1 …)`).
    We instead re-check the decidable `bounded` at runtime with an unreachable
    fallback, exactly like `binary_float_of_bits` in LCC/Flocq/Bits.lean.
    TODO(flocq-strategy §2): prove `binary_round_aux_correct` & co. and drop the checks.
-/

import LCC.Flocq.Binary
import LCC.Flocq.Bits

namespace LCC

/-! ## Additions to `Pos` needed by the rounding pipeline -/

namespace Pos

/-- Coq stdlib `Pos.div2` (`BinPosDef`): halve, sending `1` to `1`. -/
def div2 : Pos → Pos
  | .xH => .xH
  | .xO p => p
  | .xI p => p

/-- Coq stdlib `Pos.shiftl_nat`: left shift, `nat_rect _ p (fun _ => xO)`. -/
def shiftl_nat (p : Pos) : Nat → Pos
  | 0 => p
  | n + 1 => .xO (shiftl_nat p n)

/-- Coq stdlib `Pos.shiftr_nat`: right shift, `nat_rect _ p (fun _ => div2)`
    (right shift of `1` stays at `1`). -/
def shiftr_nat (p : Pos) : Nat → Pos
  | 0 => p
  | n + 1 => div2 (shiftr_nat p n)

/-- Coq stdlib `Pos.lor` (`BinPosDef`): bitwise or. -/
def lor : Pos → Pos → Pos
  | .xH, .xO q => .xI q
  | .xH, q => q
  | .xO p, .xH => .xI p
  | .xI p, .xH => .xI p
  | .xO p, .xO q => .xO (lor p q)
  | .xO p, .xI q => .xI (lor p q)
  | .xI p, .xO q => .xI (lor p q)
  | .xI p, .xI q => .xI (lor p q)

end Pos

namespace Flocq

/-! ## Misc `Z` helpers -/

/-- Coq `Zaux.cond_Zopp`: negate when the boolean (a sign) is set. -/
def cond_Zopp (b : Bool) (m : Int) : Int := if b then -m else m

/-- Coq `SpecFloat.Zdigits2` (= Flocq `Digits.Zdigits radix2`): number of binary
    digits of `|n|`, `0` for `0`.  Deviation: Coq matches the `Z` constructors and
    applies `digits2_pos` to the mantissa; we go through `Int.natAbs` and
    `Pos.ofNat2` (LCC/Flocq/Bits.lean) to reach the same `digits2_pos`. -/
def Zdigits2 (n : Int) : Int :=
  if n = 0 then 0 else ((Pos.ofNat2 n.natAbs).digits2.toNat : Int)

/-! ## The proof-free float shape used by the pipeline

    Coq stdlib `SpecFloat.spec_float`, which is also exactly Flocq's
    `BinarySingleNaN.binary_float` with the `bounded` proof erased.
    (Not the same as `FullFloat` from Binary.lean: NaNs carry no payload here —
    payloads re-enter through the NaN handlers of the `Binary.v`-level ops.) -/

/-- Coq stdlib `SpecFloat.spec_float`. -/
inductive SpecFloat : Type where
  | S754_zero (s : Bool)
  | S754_infinity (s : Bool)
  | S754_nan
  | S754_finite (s : Bool) (m : Pos) (e : Int)
  deriving DecidableEq, Repr

namespace SpecFloat

/-- Coq stdlib `SpecFloat.valid_binary` (on `spec_float`). -/
def valid_binary (prec emax : Nat) : SpecFloat → Bool
  | .S754_finite _ m e => bounded prec emax m e
  | _ => true

/-- Coq stdlib `SpecFloat.is_nan_SF` / Flocq `BinarySingleNaN.is_nan_SF`. -/
def is_nan : SpecFloat → Bool
  | .S754_nan => true
  | _ => false

/-- Coq stdlib `SpecFloat.sign_SF` / Flocq `BinarySingleNaN.sign_SF`
    (`S754_nan` has no sign; Coq returns `false` there too). -/
def sign : SpecFloat → Bool
  | .S754_zero s => s
  | .S754_infinity s => s
  | .S754_nan => false
  | .S754_finite s _ _ => s

end SpecFloat

/-! ## Shift-right with round/sticky bits — Coq stdlib `SpecFloat`, section `Rounding`
    (Flocq's Calc-layer `Bracket.location` / `Round.shr_record` machinery). -/

/-- Coq stdlib `SpecFloat.location` (= Flocq `Calc/Bracket.v` `location`): where the
    exact value sits relative to the two representable neighbors — exactly on the
    lower one (`loc_Exact`) or in the open interval, below/at/above its midpoint. -/
inductive Location : Type where
  | loc_Exact
  | loc_Inexact (o : Ordering)
  deriving DecidableEq, Repr

/-- Coq stdlib `SpecFloat.shr_record`: mantissa plus round (`shr_r`) and
    sticky (`shr_s`) bits accumulated while shifting right. -/
structure ShrRecord : Type where
  shr_m : Int
  shr_r : Bool
  shr_s : Bool
  deriving DecidableEq, Repr

/-- Coq stdlib `SpecFloat.shr_1`: shift right by one, pushing the dropped bit
    into `shr_r` and folding the old `shr_r` into the sticky bit.
    Deviation: Coq matches the binary structure of `Z`; truncated division
    `Int.tdiv`/`Int.tmod` computes the same (`Zpos (xO p) ↦ Zpos p`,
    `Zneg (xI p) ↦ Zneg p` with dropped-bit `1`, …). -/
def shr_1 (mrs : ShrRecord) : ShrRecord :=
  { shr_m := mrs.shr_m.tdiv 2,
    shr_r := mrs.shr_m.tmod 2 != 0,
    shr_s := mrs.shr_r || mrs.shr_s }

/-- Coq stdlib `SpecFloat.loc_of_shr_record`. -/
def loc_of_shr_record (mrs : ShrRecord) : Location :=
  match mrs.shr_r, mrs.shr_s with
  | false, false => .loc_Exact
  | false, true => .loc_Inexact .lt
  | true, false => .loc_Inexact .eq
  | true, true => .loc_Inexact .gt

/-- Coq stdlib `SpecFloat.shr_record_of_loc`. -/
def shr_record_of_loc (m : Int) : Location → ShrRecord
  | .loc_Exact => ⟨m, false, false⟩
  | .loc_Inexact .lt => ⟨m, false, true⟩
  | .loc_Inexact .eq => ⟨m, true, false⟩
  | .loc_Inexact .gt => ⟨m, true, true⟩

/-- Coq stdlib `SpecFloat.shr`: shift right `n` places (no-op for `n ≤ 0`),
    adjusting the exponent.  Coq iterates with `iter_pos`; `Nat.repeat` applies
    `shr_1` the same `n` times. -/
def shr (mrs : ShrRecord) (e n : Int) : ShrRecord × Int :=
  if 0 < n then (Nat.repeat shr_1 n.toNat mrs, e + n) else (mrs, e)

/-- Coq stdlib `SpecFloat.shr_fexp`: shift so that the exponent becomes
    `fexp (Zdigits2 m + e)`, i.e. align to the format's canonical exponent. -/
def shr_fexp (prec emax : Nat) (m e : Int) (l : Location) : ShrRecord × Int :=
  shr (shr_record_of_loc m l) e (fexp prec emax (Zdigits2 m + e) - e)

/-! ## Rounding modes — Flocq `BinarySingleNaN.mode` and `choice_mode`
    (the real-valued `round_mode : mode → R → Z` is Stage-2 material). -/

/-- Flocq `BinarySingleNaN.mode`: the five IEEE-754 rounding directions. -/
inductive Mode : Type where
  | mode_NE | mode_ZR | mode_DN | mode_UP | mode_NA
  deriving DecidableEq, Repr, BEq

/-- Coq `Calc/Round.v` `cond_incr`: conditionally increment. -/
def cond_incr (b : Bool) (m : Int) : Int := if b then m + 1 else m

/-- Coq `Calc/Round.v` `round_N`: round-to-nearest decision, `p` breaks ties. -/
def round_N (p : Bool) : Location → Bool
  | .loc_Exact => false
  | .loc_Inexact .lt => false
  | .loc_Inexact .eq => p
  | .loc_Inexact .gt => true

/-- Coq `Calc/Round.v` `round_sign_DN`: round-down decision on `|x|` given the sign. -/
def round_sign_DN (s : Bool) : Location → Bool
  | .loc_Exact => false
  | _ => s

/-- Coq `Calc/Round.v` `round_sign_UP`. -/
def round_sign_UP (s : Bool) : Location → Bool
  | .loc_Exact => false
  | _ => !s

/-- Flocq `BinarySingleNaN.choice_mode`: the rounded magnitude-mantissa
    (`Z.even mx` is `mx % 2 == 0`; `%` on `Int` is `emod`, which agrees with
    Coq `Z.even` for all signs). -/
def choice_mode (m : Mode) (sx : Bool) (mx : Int) (lx : Location) : Int :=
  match m with
  | .mode_NE => cond_incr (round_N (!(mx % 2 == 0)) lx) mx
  | .mode_ZR => mx
  | .mode_DN => cond_incr (round_sign_DN sx lx) mx
  | .mode_UP => cond_incr (round_sign_UP sx lx) mx
  | .mode_NA => cond_incr (round_N true lx) mx

/-- Flocq `BinarySingleNaN.overflow_to_inf`: does overflow produce an infinity
    (rather than the largest finite float) in mode `m` at sign `s`? -/
def overflow_to_inf (m : Mode) (s : Bool) : Bool :=
  match m with
  | .mode_NE => true
  | .mode_NA => true
  | .mode_ZR => false
  | .mode_UP => !s
  | .mode_DN => s

/-- Flocq `BinarySingleNaN.binary_overflow`.  Deviation: Coq writes the maximal
    mantissa as `Z.to_pos (2^prec - 1)`; `Pos.ofNat2` computes the same positive. -/
def binary_overflow (prec emax : Nat) (m : Mode) (s : Bool) : SpecFloat :=
  if overflow_to_inf m s then .S754_infinity s
  else .S754_finite s (Pos.ofNat2 (2 ^ prec - 1)) ((emax : Int) - (prec : Int))

/-- Flocq `BinarySingleNaN.binary_fit_aux`: accept a canonical mantissa/exponent
    pair or overflow. -/
def binary_fit_aux (prec emax : Nat) (m : Mode) (sx : Bool) (mx : Pos) (ex : Int) :
    SpecFloat :=
  if ex ≤ (emax : Int) - (prec : Int) then .S754_finite sx mx ex
  else binary_overflow prec emax m sx

/-- Flocq `BinarySingleNaN.binary_round_aux` (stdlib `SpecFloat.binary_round_aux`
    is the `mode_NE` case): align to `fexp`, apply the mode's rounding choice,
    re-align (the increment may carry into one more digit), classify.
    The `Zneg` branch is the same unreachable `S754_nan` as in Coq. -/
def binary_round_aux (prec emax : Nat) (m : Mode) (sx : Bool) (mx ex : Int)
    (lx : Location) : SpecFloat :=
  let (mrs', e') := shr_fexp prec emax mx ex lx
  let (mrs'', e'') :=
    shr_fexp prec emax (choice_mode m sx mrs'.shr_m (loc_of_shr_record mrs')) e'
      .loc_Exact
  if mrs''.shr_m = 0 then .S754_zero sx
  else if 0 < mrs''.shr_m then
    binary_fit_aux prec emax m sx (Pos.ofNat2 mrs''.shr_m.toNat) e''
  else .S754_nan  -- Coq's `Zneg` branch; unreachable (mantissas stay nonnegative)

/-- Coq stdlib `SpecFloat.shl_align`: shift the mantissa left so the exponent
    drops to `ex'` (no-op when `ex ≤ ex'`).
    Coq: `match ex' - ex with Zneg d => (Pos.iter xO mx d, ex') | _ => (mx, ex)`. -/
def shl_align (mx : Pos) (ex ex' : Int) : Pos × Int :=
  if ex' < ex then (Pos.shiftl_nat mx (ex - ex').toNat, ex') else (mx, ex)

/-- Flocq `BinarySingleNaN.shl_align_fexp` (stdlib inlines this in
    `binary_round`): align the mantissa to the format's canonical exponent. -/
def shl_align_fexp (prec emax : Nat) (mx : Pos) (ex : Int) : Pos × Int :=
  shl_align mx ex (fexp prec emax ((mx.digits2.toNat : Int) + ex))

/-- Flocq `BinarySingleNaN.binary_round` (stdlib `SpecFloat.binary_round` at
    `mode_NE`): round an exact `±mx·2^ex`. -/
def binary_round (prec emax : Nat) (m : Mode) (sx : Bool) (mx : Pos) (ex : Int) :
    SpecFloat :=
  let (mz, ez) := shl_align_fexp prec emax mx ex
  binary_round_aux prec emax m sx (mz.toNat : Int) ez .loc_Exact

/-- Flocq `BinarySingleNaN.binary_normalize` (SF-valued, as in stdlib
    `SpecFloat.binary_normalize`; Flocq's `Binary.v` version wraps it into a
    `binary_float` — see `BinaryFloat.binary_normalize` below): round an exact
    `m·2^e`, with `szero` the sign to give a zero result. -/
def binary_normalize (prec emax : Nat) (m : Mode) (mz e : Int) (szero : Bool) :
    SpecFloat :=
  if mz = 0 then .S754_zero szero
  else if 0 < mz then binary_round prec emax m false (Pos.ofNat2 mz.toNat) e
  else binary_round prec emax m true (Pos.ofNat2 (-mz).toNat) e

/-! ## Mode-parameterized arithmetic on `SpecFloat`
    Bodies are Flocq `BinarySingleNaN.Bplus`/`Bminus`/`Bmult`/`Bdiv`/`Bsqrt`/`Bfma`
    verbatim (constructors renamed `B754_* ↦ S754_*`, proofs erased); Coq stdlib's
    `SFadd`/`SFsub`/`SFmul`/`SFdiv`/`SFsqrt` are the `mode_NE` instances. -/

/-- Flocq `BinarySingleNaN.Fplus_naive`: exact sum of two finite floats after
    aligning both to the common exponent `ez`. -/
def Fplus_naive (sx : Bool) (mx : Pos) (ex : Int) (sy : Bool) (my : Pos) (ey ez : Int) :
    Int :=
  cond_Zopp sx (((shl_align mx ex ez).1.toNat : Int)) +
  cond_Zopp sy (((shl_align my ey ez).1.toNat : Int))

/-- Flocq `BinarySingleNaN.Bplus` on `SpecFloat` (stdlib `SFadd` at `mode_NE`). -/
def SFadd (prec emax : Nat) (m : Mode) (x y : SpecFloat) : SpecFloat :=
  match x, y with
  | .S754_nan, _ | _, .S754_nan => .S754_nan
  | .S754_infinity sx, .S754_infinity sy => if sx == sy then x else .S754_nan
  | .S754_infinity _, _ => x
  | _, .S754_infinity _ => y
  | .S754_zero sx, .S754_zero sy =>
    if sx == sy then x else .S754_zero (m == .mode_DN)
  | .S754_zero _, _ => y
  | _, .S754_zero _ => x
  | .S754_finite sx mx ex, .S754_finite sy my ey =>
    let ez := min ex ey
    binary_normalize prec emax m (Fplus_naive sx mx ex sy my ey ez) ez
      (m == .mode_DN)

/-- Flocq `BinarySingleNaN.Bminus` on `SpecFloat` (stdlib `SFsub` at `mode_NE`). -/
def SFsub (prec emax : Nat) (m : Mode) (x y : SpecFloat) : SpecFloat :=
  match x, y with
  | .S754_nan, _ | _, .S754_nan => .S754_nan
  | .S754_infinity sx, .S754_infinity sy => if sx == !sy then x else .S754_nan
  | .S754_infinity _, _ => x
  | _, .S754_infinity sy => .S754_infinity (!sy)
  | .S754_zero sx, .S754_zero sy =>
    if sx == !sy then x else .S754_zero (m == .mode_DN)
  | .S754_zero _, .S754_finite sy my ey => .S754_finite (!sy) my ey
  | _, .S754_zero _ => x
  | .S754_finite sx mx ex, .S754_finite sy my ey =>
    let ez := min ex ey
    binary_normalize prec emax m (Fplus_naive sx mx ex (!sy) my ey ez) ez
      (m == .mode_DN)

/-- Flocq `BinarySingleNaN.Bmult` on `SpecFloat` (stdlib `SFmul` at `mode_NE`).
    Deviation: Coq's finite case passes `Zpos (mx * my)`; we multiply the `Int`
    images (same integer). -/
def SFmul (prec emax : Nat) (m : Mode) (x y : SpecFloat) : SpecFloat :=
  match x, y with
  | .S754_nan, _ | _, .S754_nan => .S754_nan
  | .S754_infinity sx, .S754_infinity sy => .S754_infinity (Bool.xor sx sy)
  | .S754_infinity sx, .S754_finite sy _ _ => .S754_infinity (Bool.xor sx sy)
  | .S754_finite sx _ _, .S754_infinity sy => .S754_infinity (Bool.xor sx sy)
  | .S754_infinity _, .S754_zero _ => .S754_nan
  | .S754_zero _, .S754_infinity _ => .S754_nan
  | .S754_finite sx _ _, .S754_zero sy => .S754_zero (Bool.xor sx sy)
  | .S754_zero sx, .S754_finite sy _ _ => .S754_zero (Bool.xor sx sy)
  | .S754_zero sx, .S754_zero sy => .S754_zero (Bool.xor sx sy)
  | .S754_finite sx mx ex, .S754_finite sy my ey =>
    binary_round_aux prec emax m (Bool.xor sx sy)
      ((mx.toNat : Int) * (my.toNat : Int)) (ex + ey) .loc_Exact

/-- Coq stdlib `SpecFloat.new_location_even` (= Flocq `Calc/Bracket.v`
    `new_location_even` with inner location `loc_Exact`). -/
def new_location_even (nb_steps k : Int) : Location :=
  if k == 0 then .loc_Exact else .loc_Inexact (Zcompare (2 * k) nb_steps)

/-- Coq stdlib `SpecFloat.new_location_odd`. -/
def new_location_odd (nb_steps k : Int) : Location :=
  if k == 0 then .loc_Exact
  else
    .loc_Inexact
      (match Zcompare (2 * k + 1) nb_steps with
       | .lt => .lt
       | .eq => .lt
       | .gt => .gt)

/-- Coq stdlib `SpecFloat.new_location`: position of a value known to be `k`
    steps (plus the fraction described by the location) into an interval cut
    into `nb_steps` pieces. -/
def new_location (nb_steps k : Int) : Location :=
  if nb_steps % 2 == 0 then new_location_even nb_steps k
  else new_location_odd nb_steps k

/-- Coq stdlib `SpecFloat.SFdiv_core_binary` (= Flocq `BinarySingleNaN.Fdiv_core_binary`):
    scale the dividend so the quotient has at least `prec` digits, divide with
    remainder, and turn the remainder into a location.
    Deviations: `Z.shiftl m1 s` is `m1 * 2 ^ s.toNat`; `Z.div_eucl` is `/`+`%`
    (`ediv`/`emod`, which agree with Coq's floored `Z.div_eucl` since `m2 > 0`). -/
def SFdiv_core_binary (prec emax : Nat) (m1 e1 m2 e2 : Int) : Int × Int × Location :=
  let d1 := Zdigits2 m1
  let d2 := Zdigits2 m2
  let e' := min (fexp prec emax (d1 + e1 - (d2 + e2))) (e1 - e2)
  let s := e1 - e2 - e'
  let m' := if 0 < s then m1 * 2 ^ s.toNat else if s == 0 then m1 else 0
  let q := m' / m2
  let r := m' % m2
  (q, e', new_location m2 r)

/-- Flocq `BinarySingleNaN.Bdiv` on `SpecFloat` (stdlib `SFdiv` at `mode_NE`). -/
def SFdiv (prec emax : Nat) (m : Mode) (x y : SpecFloat) : SpecFloat :=
  match x, y with
  | .S754_nan, _ | _, .S754_nan => .S754_nan
  | .S754_infinity _, .S754_infinity _ => .S754_nan
  | .S754_infinity sx, .S754_finite sy _ _ => .S754_infinity (Bool.xor sx sy)
  | .S754_finite sx _ _, .S754_infinity sy => .S754_zero (Bool.xor sx sy)
  | .S754_infinity sx, .S754_zero sy => .S754_infinity (Bool.xor sx sy)
  | .S754_zero sx, .S754_infinity sy => .S754_zero (Bool.xor sx sy)
  | .S754_finite sx _ _, .S754_zero sy => .S754_infinity (Bool.xor sx sy)
  | .S754_zero sx, .S754_finite sy _ _ => .S754_zero (Bool.xor sx sy)
  | .S754_zero _, .S754_zero _ => .S754_nan
  | .S754_finite sx mx ex, .S754_finite sy my ey =>
    let (mz, ez, lz) := SFdiv_core_binary prec emax (mx.toNat : Int) ex (my.toNat : Int) ey
    binary_round_aux prec emax m (Bool.xor sx sy) mz ez lz

/-- Coq stdlib `SpecFloat.SFsqrt_core_binary` (= Flocq
    `BinarySingleNaN.Fsqrt_core_binary`): scale to an even exponent giving at
    least `prec` result digits, take the integer square root, and derive the
    location from the remainder (`r ≤ q` decides below/above the midpoint,
    since `(q + 1/2)² = q² + q + 1/4`).
    Deviations: `Z.shiftl` as above; `Z.sqrtrem m'` is `(Nat.sqrt, m' - q²)`
    (`m' ≥ 0` here); `Z.div2` is `/ 2` (floored, `ediv`). -/
def SFsqrt_core_binary (prec emax : Nat) (m e : Int) : Int × Int × Location :=
  let d := Zdigits2 m
  let e' := min (fexp prec emax ((d + e + 1) / 2)) (e / 2)
  let s := e - 2 * e'
  let m' := if 0 < s then m * 2 ^ s.toNat else if s == 0 then m else 0
  let q : Int := (m'.toNat.sqrt : Int)
  let r := m' - q * q
  let l : Location :=
    if r == 0 then .loc_Exact else .loc_Inexact (if r ≤ q then .lt else .gt)
  (q, e', l)

/-- Flocq `BinarySingleNaN.Bsqrt` on `SpecFloat` (stdlib `SFsqrt` at `mode_NE`). -/
def SFsqrt (prec emax : Nat) (m : Mode) (x : SpecFloat) : SpecFloat :=
  match x with
  | .S754_nan => .S754_nan
  | .S754_infinity false => x
  | .S754_infinity true => .S754_nan
  | .S754_finite true _ _ => .S754_nan
  | .S754_zero _ => x
  | .S754_finite false mx ex =>
    let (mz, ez, lz) := SFsqrt_core_binary prec emax (mx.toNat : Int) ex
    binary_round_aux prec emax m false mz ez lz

/-! ### Fused multiply-add — Flocq `BinarySingleNaN.Bfma` on `SpecFloat`.
    Uses the exact float arithmetic of `Calc/Operations.v`; a Flocq
    `Float radix2` (an unbounded mantissa/exponent pair) is a Lean `Int × Int`. -/

/-- Coq `Calc/Operations.v` `Fmult` (radix 2). -/
def Fmult (f1 f2 : Int × Int) : Int × Int := (f1.1 * f2.1, f1.2 + f2.2)

/-- Coq `Calc/Operations.v` `Falign` (radix 2): bring two exact floats to the
    common (smaller) exponent.  `Zpower beta (e2-e1)` is `2 ^ …` here. -/
def Falign (f1 f2 : Int × Int) : Int × Int × Int :=
  let (m1, e1) := f1
  let (m2, e2) := f2
  if e1 ≤ e2 then (m1, m2 * 2 ^ (e2 - e1).toNat, e1)
  else (m1 * 2 ^ (e1 - e2).toNat, m2, e2)

/-- Coq `Calc/Operations.v` `Fplus` (radix 2): exact sum. -/
def Fplus (f1 f2 : Int × Int) : Int × Int :=
  let (m1, m2, e) := Falign f1 f2
  (m1 + m2, e)

/-- Flocq `BinarySingleNaN.Bfma_szero`: sign of an exactly-zero `fma` result. -/
def SFfma_szero (m : Mode) (x y z : SpecFloat) : Bool :=
  let s_xy := Bool.xor x.sign y.sign  -- sign of the product x*y
  if s_xy == z.sign then s_xy else m == .mode_DN

/-- Flocq `BinarySingleNaN.Bfma` on `SpecFloat`: exact product and sum, then a
    single rounding via `binary_normalize`. -/
def SFfma (prec emax : Nat) (m : Mode) (x y z : SpecFloat) : SpecFloat :=
  match x, y with
  | .S754_nan, _ | _, .S754_nan
  | .S754_infinity _, .S754_zero _
  | .S754_zero _, .S754_infinity _ =>
    -- multiplication produces NaN
    .S754_nan
  | .S754_infinity sx, .S754_infinity sy
  | .S754_infinity sx, .S754_finite sy _ _
  | .S754_finite sx _ _, .S754_infinity sy =>
    let s := Bool.xor sx sy
    -- multiplication produces an infinity with sign s
    match z with
    | .S754_nan => .S754_nan
    | .S754_infinity sz => if s == sz then z else .S754_nan
    | _ => .S754_infinity s
  | .S754_finite _ _ _, .S754_zero _
  | .S754_zero _, .S754_finite _ _ _
  | .S754_zero _, .S754_zero _ =>
    -- multiplication produces zero
    match z with
    | .S754_nan => .S754_nan
    | .S754_zero _ => .S754_zero (SFfma_szero m x y z)
    | _ => z
  | .S754_finite sx mx ex, .S754_finite sy my ey =>
    -- multiplication produces a finite, nonzero value
    match z with
    | .S754_nan => .S754_nan
    | .S754_infinity _ => z
    | .S754_zero _ =>
      let X := (cond_Zopp sx (mx.toNat : Int), ex)
      let Y := (cond_Zopp sy (my.toNat : Int), ey)
      let (mr, er) := Fmult X Y
      binary_normalize prec emax m mr er (SFfma_szero m x y z)
    | .S754_finite sz mz ez =>
      let X := (cond_Zopp sx (mx.toNat : Int), ex)
      let Y := (cond_Zopp sy (my.toNat : Int), ey)
      let Z := (cond_Zopp sz (mz.toNat : Int), ez)
      let (mr, er) := Fplus (Fmult X Y) Z
      binary_normalize prec emax m mr er (SFfma_szero m x y z)

/-! ### Cheap structural lemmas: NaN operands give NaN results (special cases of
    the Coq `is_nan_*`/`*_correct` family; everything here is by computation). -/

theorem SFadd_nan_l (prec emax m y) : SFadd prec emax m .S754_nan y = .S754_nan := by
  cases y <;> rfl
theorem SFadd_nan_r (prec emax m x) : SFadd prec emax m x .S754_nan = .S754_nan := by
  cases x <;> rfl
theorem SFsub_nan_l (prec emax m y) : SFsub prec emax m .S754_nan y = .S754_nan := by
  cases y <;> rfl
theorem SFsub_nan_r (prec emax m x) : SFsub prec emax m x .S754_nan = .S754_nan := by
  cases x <;> rfl
theorem SFmul_nan_l (prec emax m y) : SFmul prec emax m .S754_nan y = .S754_nan := by
  cases y <;> rfl
theorem SFmul_nan_r (prec emax m x) : SFmul prec emax m x .S754_nan = .S754_nan := by
  cases x <;> rfl
theorem SFdiv_nan_l (prec emax m y) : SFdiv prec emax m .S754_nan y = .S754_nan := by
  cases y <;> rfl
theorem SFdiv_nan_r (prec emax m x) : SFdiv prec emax m x .S754_nan = .S754_nan := by
  cases x <;> rfl
theorem SFsqrt_nan (prec emax m) : SFsqrt prec emax m .S754_nan = .S754_nan := rfl

/-! ## Back to payload-carrying floats — Flocq `IEEE754/Binary.v`

    Flocq keeps NaN payloads out of the arithmetic core: `Binary.Bplus plus_nan m x y`
    is `BSN2B (plus_nan x y) (BinarySingleNaN.Bplus m (B2BSN x) (B2BSN y))` — run the
    payload-free computation, then materialize any NaN via the architecture's
    NaN-handler.  We do exactly that with `SpecFloat` in the role of the
    (proof-erased) `BinarySingleNaN.binary_float`. -/

namespace BinaryFloat

variable {prec emax : Nat}

/-- Flocq `Binary.B2BSN` (composed with `BinarySingleNaN.B2SF`): forget proofs
    and NaN payloads. -/
def B2SF : BinaryFloat prec emax → SpecFloat
  | .B754_zero s => .S754_zero s
  | .B754_infinity s => .S754_infinity s
  | .B754_nan _ _ _ => .S754_nan
  | .B754_finite s m e _ => .S754_finite s m e

/-- Flocq `Binary.BSN2B` (composed with `BinarySingleNaN.SF2B`): re-attach
    proofs, materializing `S754_nan` through the given NaN handler result.
    Deviation: Flocq transports a `valid_binary` proof; we re-check the
    decidable `bounded` at runtime.  The `else` branch is unreachable (Coq's
    `SF2B'` maps it to NaN, so we do too) — TODO(flocq-strategy §2): prove
    `binary_round_aux_correct` etc. and switch to the proof-carrying `SF2B`. -/
def SF2B (nan : { x : BinaryFloat prec emax // x.is_nan = true }) :
    SpecFloat → BinaryFloat prec emax
  | .S754_zero s => .B754_zero s
  | .S754_infinity s => .B754_infinity s
  | .S754_nan => build_nan nan
  | .S754_finite s m e =>
    if h : bounded prec emax m e = true then .B754_finite s m e h
    else build_nan nan

/-- `B2SF` and `SF2B` round-trip on non-NaN values (special case of Coq
    `BinarySingleNaN.SF2B_B2SF` through the `B2BSN`/`BSN2B` embedding). -/
theorem SF2B_B2SF (nan) (x : BinaryFloat prec emax) (h : x.is_nan = false) :
    SF2B nan x.B2SF = x := by
  cases x with
  | B754_nan _ _ _ => simp [is_nan] at h
  | B754_zero s => rfl
  | B754_infinity s => rfl
  | B754_finite s m e hb => simp only [B2SF, SF2B, hb, dite_true]

/-- Flocq `Binary.Bplus`. -/
def Bplus (plus_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) : BinaryFloat prec emax :=
  SF2B (plus_nan x y) (SFadd prec emax m x.B2SF y.B2SF)

/-- Flocq `Binary.Bminus`. -/
def Bminus (minus_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) : BinaryFloat prec emax :=
  SF2B (minus_nan x y) (SFsub prec emax m x.B2SF y.B2SF)

/-- Flocq `Binary.Bmult`. -/
def Bmult (mult_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) : BinaryFloat prec emax :=
  SF2B (mult_nan x y) (SFmul prec emax m x.B2SF y.B2SF)

/-- Flocq `Binary.Bdiv`. -/
def Bdiv (div_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) : BinaryFloat prec emax :=
  SF2B (div_nan x y) (SFdiv prec emax m x.B2SF y.B2SF)

/-- Flocq `Binary.Bsqrt`. -/
def Bsqrt (sqrt_nan : BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x : BinaryFloat prec emax) : BinaryFloat prec emax :=
  SF2B (sqrt_nan x) (SFsqrt prec emax m x.B2SF)

/-- Flocq `Binary.Bfma`. -/
def Bfma (fma_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      BinaryFloat prec emax → { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y z : BinaryFloat prec emax) : BinaryFloat prec emax :=
  SF2B (fma_nan x y z) (SFfma prec emax m x.B2SF y.B2SF z.B2SF)

/-- Flocq `Binary.binary_normalize`: round an exact `m·2^e` into a
    `binary_float`.  The result is never NaN (Coq `is_nan_binary_normalize`),
    which is how Coq's proof-carrying `BSN2B'` avoids needing a NaN handler.
    Deviation: both the `S754_nan` case and a failed `bounded` re-check fall
    back to `+0.0`; both branches are unreachable (Stage-2 TODO as for `SF2B`). -/
def binary_normalize (m : Mode) (mz e : Int) (szero : Bool) :
    BinaryFloat prec emax :=
  match Flocq.binary_normalize prec emax m mz e szero with
  | .S754_zero s => .B754_zero s
  | .S754_infinity s => .B754_infinity s
  | .S754_nan => .B754_zero false  -- unreachable: Coq `is_nan_binary_normalize`
  | .S754_finite s mm ee =>
    if h : bounded prec emax mm ee = true then .B754_finite s mm ee h
    else .B754_zero false  -- unreachable pending `binary_round_correct` (Stage 2)

/-! ### The CompCert extra layer — /home/degen2/lcc/lib/IEEE754_extra.v -/

/-- CompCert IEEE754_extra `BofZ`: exact integer to float, round-to-nearest-even. -/
def BofZ (n : Int) : BinaryFloat prec emax :=
  binary_normalize .mode_NE n 0 false

/-- CompCert IEEE754_extra `ZofB`: float to integer, truncation toward zero
    (`none` on NaN/infinities).  Deviation: Coq case-splits on the constructors
    of the exponent `Z`; we test the sign (`Z.pow_pos radix2 e` is `2 ^ …`, and
    the division of the *magnitude* happens before `cond_Zopp`, so `/` = `ediv`
    on nonnegatives computes Coq's `Z.div`). -/
def ZofB : BinaryFloat prec emax → Option Int
  | .B754_finite s m e _ =>
    if e = 0 then some (cond_Zopp s (m.toNat : Int))
    else if 0 < e then some (cond_Zopp s (m.toNat : Int) * 2 ^ e.toNat)
    else some (cond_Zopp s ((m.toNat : Int) / 2 ^ (-e).toNat))
  | .B754_zero _ => some 0
  | _ => none

/-- CompCert IEEE754_extra `ZofB_range`: `ZofB` restricted to `[zmin, zmax]`. -/
def ZofB_range (f : BinaryFloat prec emax) (zmin zmax : Int) : Option Int :=
  match ZofB f with
  | none => none
  | some z => if zmin ≤ z && z ≤ zmax then some z else none

/-- CompCert IEEE754_extra `Bconv`: format conversion (e.g. binary32 ↔ binary64),
    parameterized by NaN handler and rounding mode. -/
def Bconv {prec1 emax1 prec2 emax2 : Nat}
    (conv_nan : BinaryFloat prec1 emax1 →
      { x : BinaryFloat prec2 emax2 // x.is_nan = true })
    (m : Mode) (f : BinaryFloat prec1 emax1) : BinaryFloat prec2 emax2 :=
  match f with
  | .B754_nan _ _ _ => build_nan (conv_nan f)
  | .B754_infinity s => .B754_infinity s
  | .B754_zero s => .B754_zero s
  | .B754_finite s mf e _ => binary_normalize m (cond_Zopp s (mf.toNat : Int)) e s

/-! ### Cheap lemmas on the payload-level ops -/

/-- `is_nan (SF2B nan .S754_nan) = true` — with the NaN-propagation lemmas above
    this gives "op of NaN is NaN" for every operation. -/
theorem is_nan_SF2B_nan (nan : { x : BinaryFloat prec emax // x.is_nan = true }) :
    (SF2B nan .S754_nan).is_nan = true :=
  is_nan_build_nan nan

/-- Flocq `Binary.Bplus` of a NaN left operand is NaN (special case of Coq
    `Bplus_correct`'s NaN clauses). -/
theorem is_nan_Bplus_l (plus_nan m) (x y : BinaryFloat prec emax)
    (h : x.is_nan = true) : (Bplus plus_nan m x y).is_nan = true := by
  cases x with
  | B754_nan s pl hp =>
    unfold Bplus
    rw [show (BinaryFloat.B754_nan s pl hp : BinaryFloat prec emax).B2SF = .S754_nan
        from rfl,
      SFadd_nan_l]
    exact is_nan_SF2B_nan _
  | B754_zero _ => simp [is_nan] at h
  | B754_infinity _ => simp [is_nan] at h
  | B754_finite _ _ _ _ => simp [is_nan] at h

/-- Flocq `Binary.Bplus` of a NaN right operand is NaN. -/
theorem is_nan_Bplus_r (plus_nan m) (x y : BinaryFloat prec emax)
    (h : y.is_nan = true) : (Bplus plus_nan m x y).is_nan = true := by
  cases y with
  | B754_nan s pl hp =>
    unfold Bplus
    rw [show (BinaryFloat.B754_nan s pl hp : BinaryFloat prec emax).B2SF = .S754_nan
        from rfl,
      SFadd_nan_r]
    exact is_nan_SF2B_nan _
  | B754_zero _ => simp [is_nan] at h
  | B754_infinity _ => simp [is_nan] at h
  | B754_finite _ _ _ _ => simp [is_nan] at h

/-- `Bsqrt` of NaN is NaN. -/
theorem is_nan_Bsqrt_nan (sqrt_nan m) (x : BinaryFloat prec emax)
    (h : x.is_nan = true) : (Bsqrt sqrt_nan m x).is_nan = true := by
  cases x with
  | B754_nan s pl hp => exact is_nan_SF2B_nan _
  | B754_zero _ => simp [is_nan] at h
  | B754_infinity _ => simp [is_nan] at h
  | B754_finite _ _ _ _ => simp [is_nan] at h

end BinaryFloat

end Flocq

end LCC
