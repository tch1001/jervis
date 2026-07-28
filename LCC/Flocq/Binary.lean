/-
  LCC — Lean C Compiler
  Port of Flocq's IEEE-754 payload-carrying binary floats: DEFINITIONS layer.

  Source of truth:
    /home/degen2/lcc/flocq/IEEE754/Binary.v          (Flocq 4.2.2, `binary_float`, `nan_pl`,
                                                      `Bopp`, `Babs`, `Bcompare`, `build_nan`, …)
    Coq stdlib `Floats/SpecFloat.v`                  (`digits2_pos`, `canonical_mantissa`,
                                                      `bounded`, `SFcompare` — re-exported by
                                                      Flocq's `IEEE754/BinarySingleNaN.v`)

  Scope (Stage 1 of docs/flocq-strategy.md): the computable kernel type and the cheap,
  real-number-free operations and lemmas. Arithmetic (`Bplus`, `Bmult`, …), `B2R` and the
  `*_correct` theorems come in a later stage (see the strategy doc, §3(c)).

  Conventions:
  - Coq `Z` is Lean `Int`; Coq `positive` is `LCC.Pos`; Coq `comparison` (`Eq|Lt|Gt`) is
    Lean `Ordering` (`.eq|.lt|.gt`), `CompOpp` is `Ordering.swap`.
  - `prec`/`emax` are `Nat` here (Coq uses `Z` with hypotheses `0 < prec`, `prec < emax`);
    all actual instantiations (24/128, 53/1024) are positive, and exponent arithmetic is
    still done in `Int` where Coq does it in `Z`.
-/

import LCC.Lib.Positive

namespace LCC

/-! ## Additions to `Pos` needed by the FP kernel (kept out of `Positive.lean` on purpose) -/

namespace Pos

/-- Number of binary digits of a positive number.
    Coq: `SpecFloat.digits2_pos` (a.k.a. Flocq `Digits.digits2_pos`);
    `digits2 p` represents `Zdigits radix2 (Zpos p)`. -/
def digits2 : Pos → Pos
  | .xH => .xH
  | .xO p => (digits2 p).succ
  | .xI p => (digits2 p).succ

/-- Coq `Pos.compare_cont`: comparison of positives with an accumulator used
    when the low bits differ but the high bits may tie. -/
def compareCont (r : Ordering) : Pos → Pos → Ordering
  | .xI p, .xI q => compareCont r p q
  | .xI p, .xO q => compareCont .gt p q
  | .xI _, .xH => .gt
  | .xO p, .xI q => compareCont .lt p q
  | .xO p, .xO q => compareCont r p q
  | .xO _, .xH => .gt
  | .xH, .xI _ => .lt
  | .xH, .xO _ => .lt
  | .xH, .xH => r

/-- Coq `Pos.compare`. -/
def compare (p q : Pos) : Ordering := compareCont .eq p q

/-- Coq `Pos.compare_cont_refl`. -/
theorem compareCont_refl (p : Pos) : ∀ r : Ordering, compareCont r p p = r := by
  induction p with
  | xH => intro r; rfl
  | xO p ih => intro r; simp only [compareCont]; exact ih r
  | xI p ih => intro r; simp only [compareCont]; exact ih r

/-- Coq `Pos.compare_cont_antisym`:
    `compareCont r p q` is the swap of `compareCont r.swap q p`. -/
theorem compareCont_antisym (p : Pos) :
    ∀ (q : Pos) (r : Ordering),
      compareCont r p q = (compareCont r.swap q p).swap := by
  induction p with
  | xH => intro q r; cases q <;> cases r <;> rfl
  | xO p ih =>
    intro q r
    cases q with
    | xH => cases r <;> rfl
    | xO q => simp only [compareCont]; exact ih q r
    | xI q => simp only [compareCont]; exact ih q .lt
  | xI p ih =>
    intro q r
    cases q with
    | xH => cases r <;> rfl
    | xO q => simp only [compareCont]; exact ih q .gt
    | xI q => simp only [compareCont]; exact ih q r

theorem compare_refl (p : Pos) : compare p p = .eq := compareCont_refl p .eq

end Pos

namespace Flocq

/-! ## Format parameters — Coq stdlib `SpecFloat` section `FloatOps` -/

/-- Coq `SpecFloat.emin`: smallest usable exponent, `3 - emax - prec`. -/
def emin (prec emax : Nat) : Int := 3 - (emax : Int) - (prec : Int)

/-- Coq `SpecFloat.fexp` (the FLT exponent function): `max (e - prec) emin`. -/
def fexp (prec emax : Nat) (e : Int) : Int := max (e - (prec : Int)) (emin prec emax)

/-- Coq `Z.compare` on `Int` (semantically; Coq's is structural on the binary
    representation). Used by `Bcompare` for exponents. -/
def Zcompare (x y : Int) : Ordering :=
  if x < y then .lt else if x = y then .eq else .gt

theorem Zcompare_refl (x : Int) : Zcompare x x = .eq := by
  unfold Zcompare
  rw [if_neg (Int.lt_irrefl x), if_pos rfl]

/-- `Zcompare y x` is the swap of `Zcompare x y` (Coq `Z.compare_antisym`). -/
theorem Zcompare_antisym (x y : Int) : Zcompare y x = (Zcompare x y).swap := by
  unfold Zcompare
  by_cases h1 : x < y
  · rw [if_pos h1, if_neg (by omega), if_neg (by omega)]; rfl
  · by_cases h2 : x = y
    · subst h2
      rw [if_neg h1, if_pos rfl]; rfl
    · rw [if_neg h1, if_neg h2, if_pos (by omega)]; rfl

/-! ## Well-formedness of NaN payloads and finite mantissas
    Coq: `Binary.nan_pl`, `SpecFloat.canonical_mantissa`, `SpecFloat.bounded`. -/

/-- Coq `Binary.nan_pl`: a NaN payload must fit in `prec - 1` bits
    (`Zlt_bool (Zpos (digits2_pos pl)) prec`; the comparison is on positive
    numbers, so doing it in `Nat` is equivalent). -/
def nan_pl (prec : Nat) (pl : Pos) : Bool :=
  decide (pl.digits2.toNat < prec)

/-- Coq `SpecFloat.canonical_mantissa`:
    `Zeq_bool (fexp (Zpos (digits2_pos m) + e)) e`. -/
def canonical_mantissa (prec emax : Nat) (m : Pos) (e : Int) : Bool :=
  decide (fexp prec emax ((m.digits2.toNat : Int) + e) = e)

/-- Coq `SpecFloat.bounded`: canonical mantissa and exponent below overflow. -/
def bounded (prec emax : Nat) (m : Pos) (e : Int) : Bool :=
  canonical_mantissa prec emax m e && decide (e ≤ (emax : Int) - (prec : Int))

/-! ## The payload-carrying binary float type — Coq `Binary.binary_float` -/

/-- Coq `Binary.binary_float`: IEEE-754 data with sign, NaN payloads and a
    canonicity proof on finite numbers — exactly one inhabitant per FP datum. -/
inductive BinaryFloat (prec emax : Nat) : Type where
  | B754_zero (sign : Bool)
  | B754_infinity (sign : Bool)
  | B754_nan (sign : Bool) (payload : Pos) (h : nan_pl prec payload = true)
  | B754_finite (sign : Bool) (mantissa : Pos) (exponent : Int)
      (h : bounded prec emax mantissa exponent = true)

/-- Coq `Bits.binary32 := binary_float 24 128`. -/
abbrev Binary32 := BinaryFloat 24 128

/-- Coq `Bits.binary64 := binary_float 53 1024`. -/
abbrev Binary64 := BinaryFloat 53 1024

/-! ## Full floats (no well-formedness proofs) — Coq `Binary.full_float` (`F754_*`) -/

/-- Coq `full_float`: the proof-free companion of `binary_float`, used as the
    result type of bit-level decoding (`binary_float_of_bits_aux`). -/
inductive FullFloat : Type where
  | F754_zero (sign : Bool)
  | F754_infinity (sign : Bool)
  | F754_nan (sign : Bool) (payload : Pos)
  | F754_finite (sign : Bool) (mantissa : Pos) (exponent : Int)
  deriving DecidableEq, Repr

/-- Coq `Binary.valid_binary` (on `full_float`). -/
def valid_binary (prec emax : Nat) : FullFloat → Bool
  | .F754_finite _ m e => bounded prec emax m e
  | .F754_nan _ pl => nan_pl prec pl
  | _ => true

/-- Coq `Binary.FF2B`: promote a valid `full_float` to a `binary_float`. -/
def FF2B {prec emax : Nat} :
    (x : FullFloat) → valid_binary prec emax x = true → BinaryFloat prec emax
  | .F754_zero s, _ => .B754_zero s
  | .F754_infinity s, _ => .B754_infinity s
  | .F754_nan s pl, h => .B754_nan s pl h
  | .F754_finite s m e, h => .B754_finite s m e h

namespace BinaryFloat

variable {prec emax : Nat}

/-- Coq `Binary.B2FF`: forget the well-formedness proofs. -/
def B2FF : BinaryFloat prec emax → FullFloat
  | .B754_zero s => .F754_zero s
  | .B754_infinity s => .F754_infinity s
  | .B754_nan s pl _ => .F754_nan s pl
  | .B754_finite s m e _ => .F754_finite s m e

/-- Coq `Binary.Bsign`. -/
def Bsign : BinaryFloat prec emax → Bool
  | .B754_zero s => s
  | .B754_infinity s => s
  | .B754_nan s _ _ => s
  | .B754_finite s _ _ _ => s

/-- Coq `Binary.is_finite`. -/
def is_finite : BinaryFloat prec emax → Bool
  | .B754_finite _ _ _ _ => true
  | .B754_zero _ => true
  | _ => false

/-- Coq `Binary.is_finite_strict` (finite and nonzero). -/
def is_finite_strict : BinaryFloat prec emax → Bool
  | .B754_finite _ _ _ _ => true
  | _ => false

/-- Coq `Binary.is_nan`. -/
def is_nan : BinaryFloat prec emax → Bool
  | .B754_nan _ _ _ => true
  | _ => false

/-! ### Round-trips between `BinaryFloat` and `FullFloat`
    Coq: `B2FF_FF2B`, `FF2B_B2FF`, `valid_binary_B2FF`, `B2FF_inj`,
    `Bsign_FF2B`, `is_finite_FF2B`, `is_nan_FF2B`. -/

theorem B2FF_FF2B (x : FullFloat) (h : valid_binary prec emax x = true) :
    B2FF (FF2B x h) = x := by
  cases x <;> rfl

theorem FF2B_B2FF (x : BinaryFloat prec emax) (h : valid_binary prec emax x.B2FF = true) :
    FF2B x.B2FF h = x := by
  cases x <;> rfl

theorem valid_binary_B2FF (x : BinaryFloat prec emax) :
    valid_binary prec emax x.B2FF = true := by
  cases x with
  | B754_zero _ => rfl
  | B754_infinity _ => rfl
  | B754_nan _ _ hp => exact hp
  | B754_finite _ _ _ hb => exact hb

/-- Coq `Binary.B2FF_inj`. -/
theorem B2FF_inj (x y : BinaryFloat prec emax) (h : x.B2FF = y.B2FF) : x = y := by
  cases x <;> cases y <;> simp only [B2FF] at h <;> injection h <;> subst_vars <;> rfl

/-- `binary_float` has decidable equality (Coq `Binary.Beq_dec`), via `B2FF_inj`
    and proof irrelevance. -/
instance : DecidableEq (BinaryFloat prec emax) := fun x y =>
  if h : x.B2FF = y.B2FF then .isTrue (B2FF_inj x y h)
  else .isFalse fun hxy => h (by rw [hxy])

/-- Display via the proof-free `FullFloat` view (no Coq counterpart;
    needed so client inductives can `deriving Repr`). -/
instance : Repr (BinaryFloat prec emax) where
  reprPrec f n := reprPrec f.B2FF n

/-- Coq `Binary.Bsign_FF2B`. -/
theorem Bsign_FF2B (x : FullFloat) (h : valid_binary prec emax x = true) :
    Bsign (FF2B x h) = (match x with
      | .F754_zero s => s | .F754_infinity s => s
      | .F754_nan s _ => s | .F754_finite s _ _ => s) := by
  cases x <;> rfl

/-- Coq `Binary.is_finite_FF2B` (with `is_finite_FF` inlined). -/
theorem is_finite_FF2B (x : FullFloat) (h : valid_binary prec emax x = true) :
    is_finite (FF2B x h) = (match x with
      | .F754_finite _ _ _ => true | .F754_zero _ => true | _ => false) := by
  cases x <;> rfl

/-- Coq `Binary.is_nan_FF2B` (with `is_nan_FF` inlined). -/
theorem is_nan_FF2B (x : FullFloat) (h : valid_binary prec emax x = true) :
    is_nan (FF2B x h) = (match x with | .F754_nan _ _ => true | _ => false) := by
  cases x <;> rfl

/-! ### NaN plumbing — Coq `Binary.build_nan` and the nan-handler-parameterized ops.
    Flocq parameterizes `Bopp`/`Babs`/… by an `opp_nan`/`abs_nan` function computing
    the NaN result from the argument; CompCert instantiates these per-architecture
    (lib/Floats.v `neg_nan`, `abs_nan`, …). We keep the parameterization. -/

/-- Coq `Binary.build_nan`: coerce a proven-NaN float to a NaN constructor.
    (Flocq rebuilds `B754_nan (Bsign x) (get_nan_pl x)`; on NaN inputs this is
    the identity, cf. `build_nan_correct`.) -/
def build_nan (x : { x : BinaryFloat prec emax // x.is_nan = true }) :
    BinaryFloat prec emax :=
  match x with
  | ⟨.B754_nan s pl hp, _⟩ => .B754_nan s pl hp
  | ⟨.B754_zero _, h⟩ => Bool.noConfusion h
  | ⟨.B754_infinity _, h⟩ => Bool.noConfusion h
  | ⟨.B754_finite _ _ _ _, h⟩ => Bool.noConfusion h

/-- Coq `Binary.build_nan_correct`. -/
theorem build_nan_correct (x : { x : BinaryFloat prec emax // x.is_nan = true }) :
    build_nan x = x.val := by
  obtain ⟨v, hv⟩ := x
  cases v with
  | B754_nan s pl hp => rfl
  | B754_zero _ => exact Bool.noConfusion hv
  | B754_infinity _ => exact Bool.noConfusion hv
  | B754_finite _ _ _ _ => exact Bool.noConfusion hv

/-- Coq `Binary.is_nan_build_nan`. -/
theorem is_nan_build_nan (x : { x : BinaryFloat prec emax // x.is_nan = true }) :
    (build_nan x).is_nan = true := by
  rw [build_nan_correct]; exact x.property

/-- Coq `Binary.is_finite_build_nan`. -/
theorem is_finite_build_nan (x : { x : BinaryFloat prec emax // x.is_nan = true }) :
    (build_nan x).is_finite = false := by
  obtain ⟨v, hv⟩ := x
  cases v with
  | B754_nan s pl hp => rfl
  | B754_zero _ => exact Bool.noConfusion hv
  | B754_infinity _ => exact Bool.noConfusion hv
  | B754_finite _ _ _ _ => exact Bool.noConfusion hv

/-! ### Opposite and absolute value — Coq `Binary.Bopp`, `Binary.Babs` -/

/-- Coq `Binary.Bopp` (parameterized by the architecture's NaN handler). -/
def Bopp (opp_nan : BinaryFloat prec emax → { x : BinaryFloat prec emax // x.is_nan = true })
    (x : BinaryFloat prec emax) : BinaryFloat prec emax :=
  match x with
  | .B754_nan _ _ _ => build_nan (opp_nan x)
  | .B754_infinity sx => .B754_infinity (!sx)
  | .B754_finite sx mx ex hx => .B754_finite (!sx) mx ex hx
  | .B754_zero sx => .B754_zero (!sx)

/-- Coq `Binary.Babs` (parameterized by the architecture's NaN handler). -/
def Babs (abs_nan : BinaryFloat prec emax → { x : BinaryFloat prec emax // x.is_nan = true })
    (x : BinaryFloat prec emax) : BinaryFloat prec emax :=
  match x with
  | .B754_nan _ _ _ => build_nan (abs_nan x)
  | .B754_infinity _ => .B754_infinity false
  | .B754_finite _ mx ex hx => .B754_finite false mx ex hx
  | .B754_zero _ => .B754_zero false

/-- Coq `Binary.Bopp_involutive`. -/
theorem Bopp_involutive (opp_nan) (x : BinaryFloat prec emax) (h : x.is_nan = false) :
    Bopp opp_nan (Bopp opp_nan x) = x := by
  cases x with
  | B754_nan _ _ _ => simp [is_nan] at h
  | B754_zero s => simp [Bopp]
  | B754_infinity s => simp [Bopp]
  | B754_finite s m e hb => simp [Bopp]

/-- Coq `Binary.Bsign_Bopp`. -/
theorem Bsign_Bopp (opp_nan) (x : BinaryFloat prec emax) (h : x.is_nan = false) :
    (Bopp opp_nan x).Bsign = !x.Bsign := by
  cases x with
  | B754_nan _ _ _ => simp [is_nan] at h
  | B754_zero s => rfl
  | B754_infinity s => rfl
  | B754_finite s m e hb => rfl

/-- Coq `Binary.is_finite_Bopp`. -/
theorem is_finite_Bopp (opp_nan) (x : BinaryFloat prec emax) :
    (Bopp opp_nan x).is_finite = x.is_finite := by
  cases x with
  | B754_nan s pl hp => exact is_finite_build_nan (opp_nan (.B754_nan s pl hp))
  | B754_zero s => rfl
  | B754_infinity s => rfl
  | B754_finite s m e hb => rfl

/-- Coq (BinarySingleNaN) `is_nan_Bopp`, transported: `Bopp` preserves NaN-ness. -/
theorem is_nan_Bopp (opp_nan) (x : BinaryFloat prec emax) :
    (Bopp opp_nan x).is_nan = x.is_nan := by
  cases x with
  | B754_nan s pl hp => exact is_nan_build_nan (opp_nan (.B754_nan s pl hp))
  | B754_zero s => rfl
  | B754_infinity s => rfl
  | B754_finite s m e hb => rfl

/-- Coq `Binary.Bsign_Babs`. -/
theorem Bsign_Babs (abs_nan) (x : BinaryFloat prec emax) (h : x.is_nan = false) :
    (Babs abs_nan x).Bsign = false := by
  cases x with
  | B754_nan _ _ _ => simp [is_nan] at h
  | B754_zero s => rfl
  | B754_infinity s => rfl
  | B754_finite s m e hb => rfl

/-- Coq `Binary.is_finite_Babs`. -/
theorem is_finite_Babs (abs_nan) (x : BinaryFloat prec emax) :
    (Babs abs_nan x).is_finite = x.is_finite := by
  cases x with
  | B754_nan s pl hp => exact is_finite_build_nan (abs_nan (.B754_nan s pl hp))
  | B754_zero s => rfl
  | B754_infinity s => rfl
  | B754_finite s m e hb => rfl

/-- Coq `Binary.Babs_idempotent` (stated on non-NaN arguments; Flocq's version
    additionally fixes the handlers' behavior on non-NaNs). -/
theorem Babs_idempotent (abs_nan) (x : BinaryFloat prec emax) (h : x.is_nan = false) :
    Babs abs_nan (Babs abs_nan x) = Babs abs_nan x := by
  cases x with
  | B754_nan _ _ _ => simp [is_nan] at h
  | B754_zero s => rfl
  | B754_infinity s => rfl
  | B754_finite s m e hb => rfl

/-- Coq `Binary.Babs_Bopp` (on non-NaN arguments). -/
theorem Babs_Bopp (abs_nan opp_nan) (x : BinaryFloat prec emax) (h : x.is_nan = false) :
    Babs abs_nan (Bopp opp_nan x) = Babs abs_nan x := by
  cases x with
  | B754_nan _ _ _ => simp [is_nan] at h
  | B754_zero s => rfl
  | B754_infinity s => rfl
  | B754_finite s m e hb => rfl

/-! ### Comparison — Coq `Binary.Bcompare` (via stdlib `SpecFloat.SFcompare`)

    Returns `none` iff at least one argument is a NaN (IEEE "unordered").
    Mapping: Coq `Some Eq/Lt/Gt` ↦ `some .eq/.lt/.gt`, `None` ↦ `none`. -/

/-- Coq `Binary.Bcompare` = `SFcompare (B2SF f1) (B2SF f2)`, inlined. -/
def Bcompare (f1 f2 : BinaryFloat prec emax) : Option Ordering :=
  match f1, f2 with
  | .B754_nan _ _ _, _ => none
  | _, .B754_nan _ _ _ => none
  | .B754_infinity s1, .B754_infinity s2 =>
      some (match s1, s2 with
        | true, true => .eq
        | false, false => .eq
        | true, false => .lt
        | false, true => .gt)
  | .B754_infinity s, _ => some (if s then .lt else .gt)
  | _, .B754_infinity s => some (if s then .gt else .lt)
  | .B754_finite s _ _ _, .B754_zero _ => some (if s then .lt else .gt)
  | .B754_zero _, .B754_finite s _ _ _ => some (if s then .gt else .lt)
  | .B754_zero _, .B754_zero _ => some .eq
  | .B754_finite s1 m1 e1 _, .B754_finite s2 m2 e2 _ =>
      some (match s1, s2 with
        | true, false => .lt
        | false, true => .gt
        | false, false =>
          match Zcompare e1 e2 with
          | .lt => .lt
          | .gt => .gt
          | .eq => Pos.compareCont .eq m1 m2
        | true, true =>
          match Zcompare e1 e2 with
          | .lt => .gt
          | .gt => .lt
          | .eq => (Pos.compareCont .eq m1 m2).swap)

/-- `Bcompare` is reflexively `Eq` on non-NaN arguments
    (special case of Coq `Binary.Bcompare_correct`). -/
theorem Bcompare_refl (x : BinaryFloat prec emax) (h : x.is_nan = false) :
    Bcompare x x = some .eq := by
  cases x with
  | B754_nan _ _ _ => simp [is_nan] at h
  | B754_zero s => rfl
  | B754_infinity s => cases s <;> rfl
  | B754_finite s m e hb =>
    simp only [Bcompare]
    cases s <;> rw [Zcompare_refl e, Pos.compareCont_refl m .eq] <;> rfl

/-- Coq `Binary.Bcompare_swap`: swapping the arguments flips the ordering. -/
theorem Bcompare_swap (x y : BinaryFloat prec emax) :
    Bcompare y x = (Bcompare x y).map Ordering.swap := by
  cases x with
  | B754_nan s1 pl1 h1 => cases y <;> rfl
  | B754_zero s1 =>
    cases y with
    | B754_zero s2 => rfl
    | B754_infinity s2 => cases s2 <;> rfl
    | B754_nan s2 pl2 h2 => rfl
    | B754_finite s2 m2 e2 h2 => cases s2 <;> rfl
  | B754_infinity s1 =>
    cases y with
    | B754_zero s2 => cases s1 <;> rfl
    | B754_infinity s2 => cases s1 <;> cases s2 <;> rfl
    | B754_nan s2 pl2 h2 => rfl
    | B754_finite s2 m2 e2 h2 => cases s1 <;> rfl
  | B754_finite s1 m1 e1 h1 =>
    cases y with
    | B754_zero s2 => cases s1 <;> rfl
    | B754_infinity s2 => cases s2 <;> rfl
    | B754_nan s2 pl2 h2 => rfl
    | B754_finite s2 m2 e2 h2 =>
      simp only [Bcompare]
      cases s1 <;> cases s2 <;>
        first
          | rfl
          | (rw [Zcompare_antisym e1 e2, Pos.compareCont_antisym m2 m1 .eq]
             cases Zcompare e1 e2 <;> rfl)

end BinaryFloat

end Flocq

end LCC
