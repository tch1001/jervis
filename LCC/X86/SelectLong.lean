/-
  LCC — Lean C Compiler
  Port of CompCert `x86/SelectLong.v`.
-/
import LCC.X86.SplitLong

namespace LCC
namespace SelectLong

open CminorSel

/-! ## Constants and conversions -/

/-- `SelectLong.longconst`. -/
def longconst (n : Int64) : Expr :=
  if Archi.splitlong then SplitLong.longconst n
  else .Eop (.Olongconst n) .Enil

/-- `SelectLong.is_longconst`. -/
def is_longconst (e : Expr) : Option Int64 :=
  if Archi.splitlong then SplitLong.is_longconst e
  else
    match e with
    | .Eop (.Olongconst n) .Enil => some n
    | _ => none

/-- `SelectLong.intoflong`. -/
def intoflong (e : Expr) : Expr :=
  if Archi.splitlong then SplitLong.intoflong e
  else
    match is_longconst e with
    | some n => .Eop (.Ointconst (I32.repr (I64.unsigned n))) .Enil
    | none => .Eop .Olowlong (.Econs e .Enil)

/-- `SelectLong.longofint`. -/
def longofint (e : Expr) : Expr :=
  if Archi.splitlong then SplitLong.longofint e
  else
    match SplitLong.is_intconst e with
    | some n => longconst (I64.repr (I32.signed n))
    | none => .Eop .Ocast32signed (.Econs e .Enil)

/-- `SelectLong.longofintu`. -/
def longofintu (e : Expr) : Expr :=
  if Archi.splitlong then SplitLong.longofintu e
  else
    match SplitLong.is_intconst e with
    | some n => longconst (I64.repr (I32.unsigned n))
    | none => .Eop .Ocast32unsigned (.Econs e .Enil)

/-! ## Logical operations -/

/-- `SelectLong.notl`. -/
def notl (e : Expr) : Expr :=
  if Archi.splitlong then SplitLong.notl e
  else
    match e with
    | .Eop (.Olongconst n) .Enil => longconst (I64.not n)
    | .Eop .Onotl (.Econs t .Enil) => t
    | _ => .Eop .Onotl (.Econs e .Enil)

/-- `SelectLong.andlimm`. -/
def andlimm (n : Int64) (e : Expr) : Expr :=
  if I64.eq n I64.zero then longconst I64.zero
  else if I64.eq n I64.mone then e
  else
    match e with
    | .Eop (.Olongconst n₂) .Enil => longconst (I64.and n n₂)
    | .Eop (.Oandlimm n₂) (.Econs t₂ .Enil) =>
        .Eop (.Oandlimm (I64.and n n₂)) (.Econs t₂ .Enil)
    | _ => .Eop (.Oandlimm n) (.Econs e .Enil)

/-- `SelectLong.andl`. -/
def andl (e₁ e₂ : Expr) : Expr :=
  if Archi.splitlong then SplitLong.andl e₁ e₂
  else
    match e₁, e₂ with
    | .Eop (.Olongconst n₁) .Enil, t₂ => andlimm n₁ t₂
    | t₁, .Eop (.Olongconst n₂) .Enil => andlimm n₂ t₁
    | _, _ => .Eop .Oandl (.Econs e₁ (.Econs e₂ .Enil))

/-- `SelectLong.orlimm`. -/
def orlimm (n : Int64) (e : Expr) : Expr :=
  if I64.eq n I64.zero then e
  else if I64.eq n I64.mone then longconst I64.mone
  else
    match e with
    | .Eop (.Olongconst n₂) .Enil => longconst (I64.or n n₂)
    | .Eop (.Oorlimm n₂) (.Econs t₂ .Enil) =>
        .Eop (.Oorlimm (I64.or n n₂)) (.Econs t₂ .Enil)
    | _ => .Eop (.Oorlimm n) (.Econs e .Enil)

/-- `SelectLong.orl`. -/
def orl (e₁ e₂ : Expr) : Expr :=
  if Archi.splitlong then SplitLong.orl e₁ e₂
  else
    match e₁, e₂ with
    | .Eop (.Olongconst n₁) .Enil, t₂ => orlimm n₁ t₂
    | t₁, .Eop (.Olongconst n₂) .Enil => orlimm n₂ t₁
    | .Eop (.Oshllimm n₁) (.Econs t₁ .Enil),
        .Eop (.Oshrluimm n₂) (.Econs t₂ .Enil) =>
        if I32.eq (I32.add n₁ n₂) I64.iwordsize' &&
            SelectOp.same_expr_pure t₁ t₂ then
          .Eop (.Ororlimm n₂) (.Econs t₁ .Enil)
        else .Eop .Oorl (.Econs e₁ (.Econs e₂ .Enil))
    | .Eop (.Oshrluimm n₂) (.Econs t₂ .Enil),
        .Eop (.Oshllimm n₁) (.Econs t₁ .Enil) =>
        if I32.eq (I32.add n₁ n₂) I64.iwordsize' &&
            SelectOp.same_expr_pure t₁ t₂ then
          .Eop (.Ororlimm n₂) (.Econs t₁ .Enil)
        else .Eop .Oorl (.Econs e₁ (.Econs e₂ .Enil))
    | _, _ => .Eop .Oorl (.Econs e₁ (.Econs e₂ .Enil))

/-- `SelectLong.xorlimm`. -/
def xorlimm (n : Int64) (e : Expr) : Expr :=
  if I64.eq n I64.zero then e
  else if I64.eq n I64.mone then notl e
  else
    match e with
    | .Eop (.Olongconst n₂) .Enil => longconst (I64.xor n n₂)
    | .Eop (.Oxorlimm n₂) (.Econs t₂ .Enil) =>
        .Eop (.Oxorlimm (I64.xor n n₂)) (.Econs t₂ .Enil)
    | .Eop .Onotl (.Econs t₂ .Enil) =>
        .Eop (.Oxorlimm (I64.not n)) (.Econs t₂ .Enil)
    | _ => .Eop (.Oxorlimm n) (.Econs e .Enil)

/-- `SelectLong.xorl`. -/
def xorl (e₁ e₂ : Expr) : Expr :=
  if Archi.splitlong then SplitLong.xorl e₁ e₂
  else
    match e₁, e₂ with
    | .Eop (.Olongconst n₁) .Enil, t₂ => xorlimm n₁ t₂
    | t₁, .Eop (.Olongconst n₂) .Enil => xorlimm n₂ t₁
    | _, _ => .Eop .Oxorl (.Econs e₁ (.Econs e₂ .Enil))

/-! ## Shifts -/

/-- `SelectLong.shllimm`. -/
def shllimm [SplitLong.HelperFunctions] (e : Expr) (n : Int32) : Expr :=
  if Archi.splitlong then SplitLong.shllimm e n
  else if I32.eq n I32.zero then e
  else if !I32.ltu n I64.iwordsize' then
    .Eop .Oshll (.Econs e (.Econs (.Eop (.Ointconst n) .Enil) .Enil))
  else
    match e with
    | .Eop (.Olongconst n₁) .Enil =>
        .Eop (.Olongconst (I64.shl' n₁ n)) .Enil
    | .Eop (.Oshllimm n₁) (.Econs t₁ .Enil) =>
        if I32.ltu (I32.add n n₁) I64.iwordsize' then
          .Eop (.Oshllimm (I32.add n n₁)) (.Econs t₁ .Enil)
        else .Eop (.Oshllimm n) (.Econs e .Enil)
    | .Eop (.Oleal (.Aindexed n₁)) (.Econs t₁ .Enil) =>
        if SelectOp.shift_is_scale n then
          .Eop (.Oleal (.Ascaled (I64.unsigned (I64.shl' I64.one n))
            (I64.unsigned (I64.shl' (I64.repr n₁) n)))) (.Econs t₁ .Enil)
        else .Eop (.Oshllimm n) (.Econs e .Enil)
    | _ =>
        if SelectOp.shift_is_scale n then
          .Eop (.Oleal (.Ascaled (I64.unsigned (I64.shl' I64.one n)) 0))
            (.Econs e .Enil)
        else .Eop (.Oshllimm n) (.Econs e .Enil)

/-- `SelectLong.shrluimm`. -/
def shrluimm [SplitLong.HelperFunctions] (e : Expr) (n : Int32) : Expr :=
  if Archi.splitlong then SplitLong.shrluimm e n
  else if I32.eq n I32.zero then e
  else if !I32.ltu n I64.iwordsize' then
    .Eop .Oshrlu (.Econs e (.Econs (.Eop (.Ointconst n) .Enil) .Enil))
  else
    match e with
    | .Eop (.Olongconst n₁) .Enil =>
        .Eop (.Olongconst (I64.shru' n₁ n)) .Enil
    | .Eop (.Oshrluimm n₁) (.Econs t₁ .Enil) =>
        if I32.ltu (I32.add n n₁) I64.iwordsize' then
          .Eop (.Oshrluimm (I32.add n n₁)) (.Econs t₁ .Enil)
        else .Eop (.Oshrluimm n) (.Econs e .Enil)
    | _ => .Eop (.Oshrluimm n) (.Econs e .Enil)

/-- `SelectLong.shrlimm`. -/
def shrlimm [SplitLong.HelperFunctions] (e : Expr) (n : Int32) : Expr :=
  if Archi.splitlong then SplitLong.shrlimm e n
  else if I32.eq n I32.zero then e
  else if !I32.ltu n I64.iwordsize' then
    .Eop .Oshrl (.Econs e (.Econs (.Eop (.Ointconst n) .Enil) .Enil))
  else
    match e with
    | .Eop (.Olongconst n₁) .Enil =>
        .Eop (.Olongconst (I64.shr' n₁ n)) .Enil
    | .Eop (.Oshrlimm n₁) (.Econs t₁ .Enil) =>
        if I32.ltu (I32.add n n₁) I64.iwordsize' then
          .Eop (.Oshrlimm (I32.add n n₁)) (.Econs t₁ .Enil)
        else .Eop (.Oshrlimm n) (.Econs e .Enil)
    | _ => .Eop (.Oshrlimm n) (.Econs e .Enil)

def shll [SplitLong.HelperFunctions] (e₁ e₂ : Expr) : Expr :=
  if Archi.splitlong then SplitLong.shll e₁ e₂
  else
    match SplitLong.is_intconst e₂ with
    | some n => shllimm e₁ n
    | none => .Eop .Oshll (.Econs e₁ (.Econs e₂ .Enil))

def shrl [SplitLong.HelperFunctions] (e₁ e₂ : Expr) : Expr :=
  if Archi.splitlong then SplitLong.shrl e₁ e₂
  else
    match SplitLong.is_intconst e₂ with
    | some n => shrlimm e₁ n
    | none => .Eop .Oshrl (.Econs e₁ (.Econs e₂ .Enil))

def shrlu [SplitLong.HelperFunctions] (e₁ e₂ : Expr) : Expr :=
  if Archi.splitlong then SplitLong.shrlu e₁ e₂
  else
    match SplitLong.is_intconst e₂ with
    | some n => shrluimm e₁ n
    | none => .Eop .Oshrlu (.Econs e₁ (.Econs e₂ .Enil))

/-! ## Addition and subtraction -/

/-- `SelectLong.addlimm`. -/
def addlimm (n : Int64) (e : Expr) : Expr :=
  if I64.eq n I64.zero then e
  else
    match e with
    | .Eop (.Olongconst m) .Enil => longconst (I64.add n m)
    | .Eop (.Oleal addr) args =>
        .Eop (.Oleal (offset_addressing_total addr (I64.signed n))) args
    | _ => .Eop (.Oleal (.Aindexed (I64.signed n))) (.Econs e .Enil)

/-- `SelectLong.addl`. -/
def addl (e₁ e₂ : Expr) : Expr :=
  if Archi.splitlong then SplitLong.addl e₁ e₂
  else
    match e₁, e₂ with
    | .Eop (.Olongconst n₁) .Enil, t₂ => addlimm n₁ t₂
    | t₁, .Eop (.Olongconst n₂) .Enil => addlimm n₂ t₁
    | .Eop (.Oleal (.Aindexed n₁)) (.Econs t₁ .Enil),
        .Eop (.Oleal (.Aindexed n₂)) (.Econs t₂ .Enil) =>
        .Eop (.Oleal (.Aindexed2 (n₁ + n₂))) (.Econs t₁ (.Econs t₂ .Enil))
    | .Eop (.Oleal (.Aindexed n₁)) (.Econs t₁ .Enil),
        .Eop (.Oleal (.Ascaled scale n₂)) (.Econs t₂ .Enil) =>
        .Eop (.Oleal (.Aindexed2scaled scale (n₁ + n₂)))
          (.Econs t₁ (.Econs t₂ .Enil))
    | .Eop (.Oleal (.Ascaled scale n₁)) (.Econs t₁ .Enil),
        .Eop (.Oleal (.Aindexed n₂)) (.Econs t₂ .Enil) =>
        .Eop (.Oleal (.Aindexed2scaled scale (n₁ + n₂)))
          (.Econs t₂ (.Econs t₁ .Enil))
    | .Eop (.Oleal (.Ascaled scale n)) (.Econs t₁ .Enil), t₂ =>
        .Eop (.Oleal (.Aindexed2scaled scale n)) (.Econs t₂ (.Econs t₁ .Enil))
    | t₁, .Eop (.Oleal (.Ascaled scale n)) (.Econs t₂ .Enil) =>
        .Eop (.Oleal (.Aindexed2scaled scale n)) (.Econs t₁ (.Econs t₂ .Enil))
    | .Eop (.Oleal (.Aindexed n)) (.Econs t₁ .Enil), t₂ =>
        .Eop (.Oleal (.Aindexed2 n)) (.Econs t₁ (.Econs t₂ .Enil))
    | t₁, .Eop (.Oleal (.Aindexed n)) (.Econs t₂ .Enil) =>
        .Eop (.Oleal (.Aindexed2 n)) (.Econs t₁ (.Econs t₂ .Enil))
    | _, _ => .Eop (.Oleal (.Aindexed2 0)) (.Econs e₁ (.Econs e₂ .Enil))

def negl (e : Expr) : Expr :=
  if Archi.splitlong then SplitLong.negl e
  else
    match is_longconst e with
    | some n => longconst (I64.neg n)
    | none => .Eop .Onegl (.Econs e .Enil)

/-- `SelectLong.subl`. -/
def subl (e₁ e₂ : Expr) : Expr :=
  if Archi.splitlong then SplitLong.subl e₁ e₂
  else
    match e₁, e₂ with
    | t₁, .Eop (.Olongconst n₂) .Enil => addlimm (I64.neg n₂) t₁
    | .Eop (.Oleal (.Aindexed n₁)) (.Econs t₁ .Enil),
        .Eop (.Oleal (.Aindexed n₂)) (.Econs t₂ .Enil) =>
        addlimm (I64.repr (n₁ - n₂))
          (.Eop .Osubl (.Econs t₁ (.Econs t₂ .Enil)))
    | .Eop (.Oleal (.Aindexed n₁)) (.Econs t₁ .Enil), t₂ =>
        addlimm (I64.repr n₁) (.Eop .Osubl (.Econs t₁ (.Econs t₂ .Enil)))
    | t₁, .Eop (.Oleal (.Aindexed n₂)) (.Econs t₂ .Enil) =>
        addlimm (I64.repr (-n₂)) (.Eop .Osubl (.Econs t₁ (.Econs t₂ .Enil)))
    | _, _ => .Eop .Osubl (.Econs e₁ (.Econs e₂ .Enil))

/-! ## Multiplication and division bases -/

/-- Local exact port of the currently missing `I64.one_bits'`: the increasing
    list of set-bit positions, represented as 32-bit shift amounts. -/
private def one_bits' (n : Int64) : List Int32 :=
  ((List.range I64.wordsize).filter fun bit => I64.testbit n bit).map
    fun (bit : Nat) => I32.repr (bit : Int)

/-- `SelectLong.mullimm_base`. -/
def mullimm_base [SplitLong.HelperFunctions] (n : Int64) (e : Expr) : Expr :=
  match one_bits' n with
  | [i] => shllimm e i
  | [i, j] =>
      .Elet e (addl (shllimm (.Eletvar 0) i) (shllimm (.Eletvar 0) j))
  | _ => .Eop (.Omullimm n) (.Econs e .Enil)

/-- `SelectLong.mullimm`. -/
def mullimm [SplitLong.HelperFunctions] (n : Int64) (e : Expr) : Expr :=
  if Archi.splitlong then SplitLong.mullimm n e
  else if I64.eq n I64.zero then longconst I64.zero
  else if I64.eq n I64.one then e
  else
    match e with
    | .Eop (.Olongconst n₂) .Enil => longconst (I64.mul n n₂)
    | .Eop (.Oleal (.Aindexed n₂)) (.Econs t₂ .Enil) =>
        addlimm (I64.mul n (I64.repr n₂)) (mullimm_base n t₂)
    | _ => mullimm_base n e

/-- `SelectLong.mull`. -/
def mull [SplitLong.HelperFunctions] (e₁ e₂ : Expr) : Expr :=
  if Archi.splitlong then SplitLong.mull e₁ e₂
  else
    match e₁, e₂ with
    | .Eop (.Olongconst n₁) .Enil, t₂ => mullimm n₁ t₂
    | t₁, .Eop (.Olongconst n₂) .Enil => mullimm n₂ t₁
    | _, _ => .Eop .Omull (.Econs e₁ (.Econs e₂ .Enil))

def mullhu [SplitLong.HelperFunctions] (e : Expr) (n : Int64) : Expr :=
  if Archi.splitlong then SplitLong.mullhu e n
  else .Eop .Omullhu (.Econs e (.Econs (longconst n) .Enil))

def mullhs [SplitLong.HelperFunctions] (e : Expr) (n : Int64) : Expr :=
  if Archi.splitlong then SplitLong.mullhs e n
  else .Eop .Omullhs (.Econs e (.Econs (longconst n) .Enil))

def shrxlimm [SplitLong.HelperFunctions] (e : Expr) (n : Int32) : Expr :=
  if Archi.splitlong then SplitLong.shrxlimm e n
  else if I32.eq n I32.zero then e
  else .Eop (.Oshrxlimm n) (.Econs e .Enil)

def divlu_base [SplitLong.HelperFunctions] (e₁ e₂ : Expr) : Expr :=
  if Archi.splitlong then SplitLong.divlu_base e₁ e₂
  else .Eop .Odivlu (.Econs e₁ (.Econs e₂ .Enil))

def modlu_base [SplitLong.HelperFunctions] (e₁ e₂ : Expr) : Expr :=
  if Archi.splitlong then SplitLong.modlu_base e₁ e₂
  else .Eop .Omodlu (.Econs e₁ (.Econs e₂ .Enil))

def divls_base [SplitLong.HelperFunctions] (e₁ e₂ : Expr) : Expr :=
  if Archi.splitlong then SplitLong.divls_base e₁ e₂
  else .Eop .Odivl (.Econs e₁ (.Econs e₂ .Enil))

def modls_base [SplitLong.HelperFunctions] (e₁ e₂ : Expr) : Expr :=
  if Archi.splitlong then SplitLong.modls_base e₁ e₂
  else .Eop .Omodl (.Econs e₁ (.Econs e₂ .Enil))

/-! ## Comparisons -/

def cmplu (c : Comparison) (e₁ e₂ : Expr) : Expr :=
  if Archi.splitlong then SplitLong.cmplu c e₁ e₂
  else
    match is_longconst e₁, is_longconst e₂ with
    | some n₁, some n₂ =>
        .Eop (.Ointconst (if I64.cmpu c n₁ n₂ then I32.one else I32.zero)) .Enil
    | some n₁, none =>
        .Eop (.Ocmp (.Ccompluimm (swapComparison c) n₁)) (.Econs e₂ .Enil)
    | none, some n₂ =>
        .Eop (.Ocmp (.Ccompluimm c n₂)) (.Econs e₁ .Enil)
    | none, none =>
        .Eop (.Ocmp (.Ccomplu c)) (.Econs e₁ (.Econs e₂ .Enil))

def cmpl (c : Comparison) (e₁ e₂ : Expr) : Expr :=
  if Archi.splitlong then SplitLong.cmpl c e₁ e₂
  else
    match is_longconst e₁, is_longconst e₂ with
    | some n₁, some n₂ =>
        .Eop (.Ointconst (if I64.cmp c n₁ n₂ then I32.one else I32.zero)) .Enil
    | some n₁, none =>
        .Eop (.Ocmp (.Ccomplimm (swapComparison c) n₁)) (.Econs e₂ .Enil)
    | none, some n₂ =>
        .Eop (.Ocmp (.Ccomplimm c n₂)) (.Econs e₁ .Enil)
    | none, none =>
        .Eop (.Ocmp (.Ccompl c)) (.Econs e₁ (.Econs e₂ .Enil))

/-! ## Signed long floating-point conversions -/

def longoffloat [SplitLong.HelperFunctions] (e : Expr) : Expr :=
  if Archi.splitlong then SplitLong.longoffloat e
  else .Eop .Olongoffloat (.Econs e .Enil)

def floatoflong [SplitLong.HelperFunctions] (e : Expr) : Expr :=
  if Archi.splitlong then SplitLong.floatoflong e
  else .Eop .Ofloatoflong (.Econs e .Enil)

def longofsingle [SplitLong.HelperFunctions] (e : Expr) : Expr :=
  if Archi.splitlong then SplitLong.longofsingle e
  else .Eop .Olongofsingle (.Econs e .Enil)

def singleoflong [SplitLong.HelperFunctions] (e : Expr) : Expr :=
  if Archi.splitlong then SplitLong.singleoflong e
  else .Eop .Osingleoflong (.Econs e .Enil)

end SelectLong
end LCC
