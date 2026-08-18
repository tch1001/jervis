/-
  LCC — Lean C Compiler
  Port of CompCert `backend/SelectDiv.v`.
-/
import LCC.Driver.Compopts
import LCC.X86.SelectLong

namespace LCC
namespace SelectDiv

open CminorSel

/-! ## Constant recognition and magic-multiplier parameters -/

/-- `SelectDiv.is_intconst`.  As upstream, the argument list is ignored. -/
def is_intconst : Expr → Option Int32
  | .Eop (.Ointconst n) _ => some n
  | _ => none

/-- Coq's `two_p`, on the nonnegative exponents used by SelectDiv. -/
private def two_p (p : Int) : Int := (2 : Int) ^ p.toNat

/-- `SelectDiv.find_div_mul_params`. -/
def find_div_mul_params : Nat → Int → Int → Int → Option (Int × Int)
  | 0, _, _, _ => none
  | fuel + 1, nc, d, p =>
      let twp := two_p p
      if nc * (d - twp % d) < twp then
        some (p, (twp + d - twp % d) / d)
      else
        find_div_mul_params fuel nc d (p + 1)

/-- `SelectDiv.divs_mul_params`. -/
def divs_mul_params (d : Int) : Option (Int × Int) :=
  match find_div_mul_params I32.wordsize
      (I32.half_modulus - I32.half_modulus % d - 1) d 32 with
  | none => none
  | some (p0, m) =>
      let p := p0 - 32
      if 0 < d ∧
          two_p (32 + p) < m * d ∧
          m * d ≤ two_p (32 + p) + two_p (p + 1) ∧
          0 ≤ m ∧ m < I32.modulus ∧
          0 ≤ p ∧ p < 32 then
        some (p, m)
      else none

/-- `SelectDiv.divu_mul_params`. -/
def divu_mul_params (d : Int) : Option (Int × Int) :=
  match find_div_mul_params I32.wordsize
      (I32.modulus - I32.modulus % d - 1) d 32 with
  | none => none
  | some (p0, m) =>
      let p := p0 - 32
      if 0 < d ∧
          two_p (32 + p) ≤ m * d ∧
          m * d ≤ two_p (32 + p) + two_p p ∧
          0 ≤ m ∧ m < I32.modulus ∧
          0 ≤ p ∧ p < 32 then
        some (p, m)
      else none

/-- `SelectDiv.divls_mul_params`. -/
def divls_mul_params (d : Int) : Option (Int × Int) :=
  match find_div_mul_params I64.wordsize
      (I64.half_modulus - I64.half_modulus % d - 1) d 64 with
  | none => none
  | some (p0, m) =>
      let p := p0 - 64
      if 0 < d ∧
          two_p (64 + p) < m * d ∧
          m * d ≤ two_p (64 + p) + two_p (p + 1) ∧
          0 ≤ m ∧ m < I64.modulus ∧
          0 ≤ p ∧ p < 64 then
        some (p, m)
      else none

/-- `SelectDiv.divlu_mul_params`. -/
def divlu_mul_params (d : Int) : Option (Int × Int) :=
  match find_div_mul_params I64.wordsize
      (I64.modulus - I64.modulus % d - 1) d 64 with
  | none => none
  | some (p0, m) =>
      let p := p0 - 64
      if 0 < d ∧
          two_p (64 + p) ≤ m * d ∧
          m * d ≤ two_p (64 + p) + two_p p ∧
          0 ≤ m ∧ m < I64.modulus ∧
          0 ≤ p ∧ p < 64 then
        some (p, m)
      else none

/-! ## 32-bit unsigned division and modulus -/

/-- `SelectDiv.divu_mul`. -/
def divu_mul (p m : Int) : Expr :=
  SelectOp.shruimm
    (SelectOp.mulhu (.Eletvar 0) (.Eop (.Ointconst (I32.repr m)) .Enil))
    (I32.repr p)

/-- `SelectDiv.divuimm`. -/
def divuimm [CompilerOptions] (e₁ : Expr) (n₂ : Int32) : Expr :=
  match I32.is_power2 n₂ with
  | some l => SelectOp.shruimm e₁ l
  | none =>
      if optim_for_size () then
        SelectOp.divu_base e₁ (.Eop (.Ointconst n₂) .Enil)
      else
        match divu_mul_params (I32.unsigned n₂) with
        | none => SelectOp.divu_base e₁ (.Eop (.Ointconst n₂) .Enil)
        | some (p, m) => .Elet e₁ (divu_mul p m)

/-- `SelectDiv.divu`. -/
def divu [CompilerOptions] (e₁ e₂ : Expr) : Expr :=
  match is_intconst e₂, is_intconst e₁ with
  | some n₂, some n₁ =>
      if I32.eq n₂ I32.zero then SelectOp.divu_base e₁ e₂
      else .Eop (.Ointconst (I32.divu n₁ n₂)) .Enil
  | some n₂, _ => divuimm e₁ n₂
  | _, _ => SelectOp.divu_base e₁ e₂

/-- `SelectDiv.mod_from_div`. -/
def mod_from_div (equo : Expr) (n : Int32) : Expr :=
  .Eop .Osub (.Econs (.Eletvar 0) (.Econs (SelectOp.mulimm n equo) .Enil))

/-- `SelectDiv.moduimm`. -/
def moduimm [CompilerOptions] (e₁ : Expr) (n₂ : Int32) : Expr :=
  match I32.is_power2 n₂ with
  | some _ => SelectOp.andimm (I32.sub n₂ I32.one) e₁
  | none =>
      if optim_for_size () then
        SelectOp.modu_base e₁ (.Eop (.Ointconst n₂) .Enil)
      else
        match divu_mul_params (I32.unsigned n₂) with
        | none => SelectOp.modu_base e₁ (.Eop (.Ointconst n₂) .Enil)
        | some (p, m) => .Elet e₁ (mod_from_div (divu_mul p m) n₂)

/-- `SelectDiv.modu`. -/
def modu [CompilerOptions] (e₁ e₂ : Expr) : Expr :=
  match is_intconst e₂, is_intconst e₁ with
  | some n₂, some n₁ =>
      if I32.eq n₂ I32.zero then SelectOp.modu_base e₁ e₂
      else .Eop (.Ointconst (I32.modu n₁ n₂)) .Enil
  | some n₂, _ => moduimm e₁ n₂
  | _, _ => SelectOp.modu_base e₁ e₂

/-! ## 32-bit signed division and modulus -/

/-- `SelectDiv.divs_mul`. -/
def divs_mul (p m : Int) : Expr :=
  let e₂ :=
    SelectOp.mulhs (.Eletvar 0) (.Eop (.Ointconst (I32.repr m)) .Enil)
  let e₃ := if m < I32.half_modulus then e₂ else SelectOp.add e₂ (.Eletvar 0)
  SelectOp.add (SelectOp.shrimm e₃ (I32.repr p))
    (SelectOp.shruimm (.Eletvar 0) (I32.repr 31))

/-- `SelectDiv.divsimm`. -/
def divsimm [CompilerOptions] (e₁ : Expr) (n₂ : Int32) : Expr :=
  match I32.is_power2 n₂ with
  | some l =>
      if I32.ltu l (I32.repr 31) then SelectOp.shrximm e₁ l
      else SelectOp.divs_base e₁ (.Eop (.Ointconst n₂) .Enil)
  | none =>
      if optim_for_size () then
        SelectOp.divs_base e₁ (.Eop (.Ointconst n₂) .Enil)
      else
        match divs_mul_params (I32.signed n₂) with
        | none => SelectOp.divs_base e₁ (.Eop (.Ointconst n₂) .Enil)
        | some (p, m) => .Elet e₁ (divs_mul p m)

/-- `SelectDiv.divs`. -/
def divs [CompilerOptions] (e₁ e₂ : Expr) : Expr :=
  match is_intconst e₂, is_intconst e₁ with
  | some n₂, some n₁ =>
      if I32.eq n₂ I32.zero then SelectOp.divs_base e₁ e₂
      else .Eop (.Ointconst (I32.divs n₁ n₂)) .Enil
  | some n₂, _ => divsimm e₁ n₂
  | _, _ => SelectOp.divs_base e₁ e₂

/-- `SelectDiv.modsimm`. -/
def modsimm [CompilerOptions] (e₁ : Expr) (n₂ : Int32) : Expr :=
  match I32.is_power2 n₂ with
  | some l =>
      if I32.ltu l (I32.repr 31) then
        .Elet e₁ (mod_from_div (SelectOp.shrximm (.Eletvar 0) l) n₂)
      else SelectOp.mods_base e₁ (.Eop (.Ointconst n₂) .Enil)
  | none =>
      if optim_for_size () then
        SelectOp.mods_base e₁ (.Eop (.Ointconst n₂) .Enil)
      else
        match divs_mul_params (I32.signed n₂) with
        | none => SelectOp.mods_base e₁ (.Eop (.Ointconst n₂) .Enil)
        | some (p, m) => .Elet e₁ (mod_from_div (divs_mul p m) n₂)

/-- `SelectDiv.mods`. -/
def mods [CompilerOptions] (e₁ e₂ : Expr) : Expr :=
  match is_intconst e₂, is_intconst e₁ with
  | some n₂, some n₁ =>
      if I32.eq n₂ I32.zero then SelectOp.mods_base e₁ e₂
      else .Eop (.Ointconst (I32.mods n₁ n₂)) .Enil
  | some n₂, _ => modsimm e₁ n₂
  | _, _ => SelectOp.mods_base e₁ e₂

/-! ## 64-bit division and modulus -/

/-- `SelectDiv.modl_from_divl`. -/
def modl_from_divl [SplitLong.HelperFunctions] (equo : Expr) (n : Int64) : Expr :=
  SelectLong.subl (.Eletvar 0) (SelectLong.mullimm n equo)

/-- `SelectDiv.divlu_mull`. -/
def divlu_mull [SplitLong.HelperFunctions] (p m : Int) : Expr :=
  SelectLong.shrluimm (SelectLong.mullhu (.Eletvar 0) (I64.repr m)) (I32.repr p)

/-- `SelectDiv.divlu`. -/
def divlu [SplitLong.HelperFunctions] [CompilerOptions] (e₁ e₂ : Expr) : Expr :=
  match SelectLong.is_longconst e₂, SelectLong.is_longconst e₁ with
  | some n₂, some n₁ => SelectLong.longconst (I64.divu n₁ n₂)
  | some n₂, _ =>
      match I64.is_power2' n₂ with
      | some l => SelectLong.shrluimm e₁ l
      | none =>
          if optim_for_size () then SelectLong.divlu_base e₁ e₂
          else
            match divlu_mul_params (I64.unsigned n₂) with
            | none => SelectLong.divlu_base e₁ e₂
            | some (p, m) => .Elet e₁ (divlu_mull p m)
  | _, _ => SelectLong.divlu_base e₁ e₂

/-- `SelectDiv.modlu`. -/
def modlu [SplitLong.HelperFunctions] [CompilerOptions] (e₁ e₂ : Expr) : Expr :=
  match SelectLong.is_longconst e₂, SelectLong.is_longconst e₁ with
  | some n₂, some n₁ => SelectLong.longconst (I64.modu n₁ n₂)
  | some n₂, _ =>
      match I64.is_power2 n₂ with
      | some _ => SelectLong.andl e₁ (SelectLong.longconst (I64.sub n₂ I64.one))
      | none =>
          if optim_for_size () then SelectLong.modlu_base e₁ e₂
          else
            match divlu_mul_params (I64.unsigned n₂) with
            | none => SelectLong.modlu_base e₁ e₂
            | some (p, m) =>
                .Elet e₁ (modl_from_divl (divlu_mull p m) n₂)
  | _, _ => SelectLong.modlu_base e₁ e₂

/-- `SelectDiv.divls_mull`. -/
def divls_mull [SplitLong.HelperFunctions] (p m : Int) : Expr :=
  let e₂ := SelectLong.mullhs (.Eletvar 0) (I64.repr m)
  let e₃ := if m < I64.half_modulus then e₂ else SelectLong.addl e₂ (.Eletvar 0)
  SelectLong.addl (SelectLong.shrlimm e₃ (I32.repr p))
    (SelectLong.shrluimm (.Eletvar 0) (I32.repr 63))

/-- `SelectDiv.divls`. -/
def divls [SplitLong.HelperFunctions] [CompilerOptions] (e₁ e₂ : Expr) : Expr :=
  match SelectLong.is_longconst e₂, SelectLong.is_longconst e₁ with
  | some n₂, some n₁ => SelectLong.longconst (I64.divs n₁ n₂)
  | some n₂, _ =>
      match I64.is_power2' n₂ with
      | some l =>
          if I32.ltu l (I32.repr 63) then SelectLong.shrxlimm e₁ l
          else SelectLong.divls_base e₁ e₂
      | none =>
          if optim_for_size () then SelectLong.divls_base e₁ e₂
          else
            match divls_mul_params (I64.signed n₂) with
            | none => SelectLong.divls_base e₁ e₂
            | some (p, m) => .Elet e₁ (divls_mull p m)
  | _, _ => SelectLong.divls_base e₁ e₂

/-- `SelectDiv.modls`. -/
def modls [SplitLong.HelperFunctions] [CompilerOptions] (e₁ e₂ : Expr) : Expr :=
  match SelectLong.is_longconst e₂, SelectLong.is_longconst e₁ with
  | some n₂, some n₁ => SelectLong.longconst (I64.mods n₁ n₂)
  | some n₂, _ =>
      match I64.is_power2' n₂ with
      | some l =>
          if I32.ltu l (I32.repr 63) then
            .Elet e₁
              (modl_from_divl (SelectLong.shrxlimm (.Eletvar 0) l) n₂)
          else SelectLong.modls_base e₁ e₂
      | none =>
          if optim_for_size () then SelectLong.modls_base e₁ e₂
          else
            match divls_mul_params (I64.signed n₂) with
            | none => SelectLong.modls_base e₁ e₂
            | some (p, m) =>
                .Elet e₁ (modl_from_divl (divls_mull p m) n₂)
  | _, _ => SelectLong.modls_base e₁ e₂

/-! ## Floating-point division -/

/-- Exact executable form of Flocq's `Bexact_inverse`, used locally because
    the corresponding `Float.exact_inverse` APIs are not yet exported. -/
private def exact_inverse {prec emax : Nat}
    (f : Flocq.BinaryFloat prec emax) : Option (Flocq.BinaryFloat prec emax) :=
  match f with
  | .B754_finite s m e _ =>
      let inverseMantissa := Pos.iterXO (prec - 1) .xH
      if m = inverseMantissa then
        let e' := -e - ((prec : Int) - 1) * 2
        if h : Flocq.bounded prec emax m e' = true then
          some (.B754_finite s m e' h)
        else none
      else none
  | _ => none

/-- `SelectDiv.divfimm`. -/
def divfimm (e : Expr) (n : Float) : Expr :=
  match exact_inverse n with
  | some n' =>
      .Eop .Omulf (.Econs e (.Econs (.Eop (.Ofloatconst n') .Enil) .Enil))
  | none =>
      .Eop .Odivf (.Econs e (.Econs (.Eop (.Ofloatconst n) .Enil) .Enil))

/-- `SelectDiv.divf`. -/
def divf (e₁ e₂ : Expr) : Expr :=
  match e₂ with
  | .Eop (.Ofloatconst n₂) .Enil => divfimm e₁ n₂
  | _ => .Eop .Odivf (.Econs e₁ (.Econs e₂ .Enil))

/-- `SelectDiv.divfsimm`. -/
def divfsimm (e : Expr) (n : Float32') : Expr :=
  match exact_inverse n with
  | some n' =>
      .Eop .Omulfs (.Econs e (.Econs (.Eop (.Osingleconst n') .Enil) .Enil))
  | none =>
      .Eop .Odivfs (.Econs e (.Econs (.Eop (.Osingleconst n) .Enil) .Enil))

/-- `SelectDiv.divfs`. -/
def divfs (e₁ e₂ : Expr) : Expr :=
  match e₂ with
  | .Eop (.Osingleconst n₂) .Enil => divfsimm e₁ n₂
  | _ => .Eop .Odivfs (.Econs e₁ (.Econs e₂ .Enil))

end SelectDiv
end LCC
