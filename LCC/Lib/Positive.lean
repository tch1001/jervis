/-
  LCC — Lean C Compiler
  Port of CompCert's `positive` binary numbers (Coq stdlib `BinPos`),
  as used pervasively for identifiers and map keys.

  Source of truth: CompCert uses Coq's `positive`:
    Inductive positive := xH | xO (p : positive) | xI (p : positive)
  i.e. strictly positive binary numbers, least significant bit outermost.
-/

namespace LCC

/-- Strictly positive binary integers. `xH` = 1, `xO p` = 2p, `xI p` = 2p+1. -/
inductive Pos : Type where
  | xH : Pos
  | xO : Pos → Pos
  | xI : Pos → Pos
  deriving DecidableEq, Repr, Inhabited

namespace Pos

/-- Interpretation into `Nat` (for specs and sanity checks; CompCert relates
    `positive` to `Z`/`nat` similarly). -/
def toNat : Pos → Nat
  | xH => 1
  | xO p => 2 * p.toNat
  | xI p => 2 * p.toNat + 1

/-- Successor, mirroring `Pos.succ` in Coq. -/
def succ : Pos → Pos
  | xH => xO xH
  | xO p => xI p
  | xI p => xO (succ p)

/-- `Pos.of_succ_nat`-style conversion: `ofNat n` represents `n`, sending 0 to 1
    (positives cannot represent 0; CompCert never needs it to). -/
def ofNat : Nat → Pos
  | 0 => xH
  | 1 => xH
  | n + 2 => succ (ofNat (n + 1))

theorem toNat_pos (p : Pos) : 0 < p.toNat := by
  induction p with
  | xH => decide
  | xO p ih => simp only [toNat]; omega
  | xI p ih => simp only [toNat]; omega

theorem toNat_succ (p : Pos) : p.succ.toNat = p.toNat + 1 := by
  induction p with
  | xH => rfl
  | xO p _ => rfl
  | xI p ih => simp only [succ, toNat, ih]; omega

/-- `toNat` is injective — distinct positives denote distinct naturals. -/
theorem toNat_injective : ∀ p q : Pos, p.toNat = q.toNat → p = q := by
  intro p
  induction p with
  | xH =>
    intro q h
    cases q with
    | xH => rfl
    | xO q => exfalso; have := toNat_pos q; simp only [toNat] at h; omega
    | xI q => exfalso; have := toNat_pos q; simp only [toNat] at h; omega
  | xO p ih =>
    intro q h
    cases q with
    | xH => exfalso; have := toNat_pos p; simp only [toNat] at h; omega
    | xO q => exact congrArg xO (ih q (by simp only [toNat] at h; omega))
    | xI q => exfalso; simp only [toNat] at h; omega
  | xI p ih =>
    intro q h
    cases q with
    | xH => exfalso; have := toNat_pos p; simp only [toNat] at h; omega
    | xO q => exfalso; simp only [toNat] at h; omega
    | xI q => exact congrArg xI (ih q (by simp only [toNat] at h; omega))

end Pos

end LCC
