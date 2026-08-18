/-
  LCC — Lean C Compiler
  Port of CompCert `backend/SplitLong.v`.
-/
import LCC.X86.SelectOp

namespace LCC
namespace SplitLong

open CminorSel Xtype

/-! ## Runtime helper functions -/

/-- `SplitLong.helper_functions`. -/
class HelperFunctions : Type where
  i64_dtos : Ident
  i64_dtou : Ident
  i64_stod : Ident
  i64_utod : Ident
  i64_stof : Ident
  i64_utof : Ident
  i64_sdiv : Ident
  i64_udiv : Ident
  i64_smod : Ident
  i64_umod : Ident
  i64_shl : Ident
  i64_shr : Ident
  i64_sar : Ident
  i64_umulh : Ident
  i64_smulh : Ident

def sig_l_l : Signature := ⟨[Xlong], Xlong, cc_default⟩
def sig_l_f : Signature := ⟨[Xlong], Xfloat, cc_default⟩
def sig_l_s : Signature := ⟨[Xlong], Xsingle, cc_default⟩
def sig_f_l : Signature := ⟨[Xfloat], Xlong, cc_default⟩
def sig_ll_l : Signature := ⟨[Xlong, Xlong], Xlong, cc_default⟩
def sig_li_l : Signature := ⟨[Xlong, Xint], Xlong, cc_default⟩
def sig_ii_l : Signature := ⟨[Xint, Xint], Xlong, cc_default⟩

/-! ## Splitting and constructing long integers -/

/-- `SplitLong.makelong`. -/
def makelong (hi lo : Expr) : Expr :=
  .Eop .Omakelong (.Econs hi (.Econs lo .Enil))

/-- `SplitLong.splitlong`. -/
def splitlong (e : Expr) (f : Expr → Expr → Expr) : Expr :=
  match e with
  | .Eop .Omakelong (.Econs hi (.Econs lo .Enil)) => f hi lo
  | _ =>
      .Elet e
        (f (.Eop .Ohighlong (.Econs (.Eletvar 0) .Enil))
          (.Eop .Olowlong (.Econs (.Eletvar 0) .Enil)))

/-- `SplitLong.splitlong2`. -/
def splitlong2 (e₁ e₂ : Expr) (f : Expr → Expr → Expr → Expr → Expr) : Expr :=
  match e₁, e₂ with
  | .Eop .Omakelong (.Econs hi₁ (.Econs lo₁ .Enil)),
      .Eop .Omakelong (.Econs hi₂ (.Econs lo₂ .Enil)) =>
      f hi₁ lo₁ hi₂ lo₂
  | .Eop .Omakelong (.Econs hi₁ (.Econs lo₁ .Enil)), t₂ =>
      .Elet t₂
        (f (lift hi₁) (lift lo₁)
          (.Eop .Ohighlong (.Econs (.Eletvar 0) .Enil))
          (.Eop .Olowlong (.Econs (.Eletvar 0) .Enil)))
  | t₁, .Eop .Omakelong (.Econs hi₂ (.Econs lo₂ .Enil)) =>
      .Elet t₁
        (f (.Eop .Ohighlong (.Econs (.Eletvar 0) .Enil))
          (.Eop .Olowlong (.Econs (.Eletvar 0) .Enil))
          (lift hi₂) (lift lo₂))
  | _, _ =>
      .Elet e₁
        (.Elet (lift e₂)
          (f (.Eop .Ohighlong (.Econs (.Eletvar 1) .Enil))
            (.Eop .Olowlong (.Econs (.Eletvar 1) .Enil))
            (.Eop .Ohighlong (.Econs (.Eletvar 0) .Enil))
            (.Eop .Olowlong (.Econs (.Eletvar 0) .Enil))))

/-- `SplitLong.lowlong`. -/
def lowlong (e : Expr) : Expr :=
  match e with
  | .Eop .Omakelong (.Econs _ (.Econs lo .Enil)) => lo
  | _ => .Eop .Olowlong (.Econs e .Enil)

/-- `SplitLong.highlong`. -/
def highlong (e : Expr) : Expr :=
  match e with
  | .Eop .Omakelong (.Econs hi (.Econs _ .Enil)) => hi
  | _ => .Eop .Ohighlong (.Econs e .Enil)

/-- `SplitLong.longconst`. -/
def longconst (n : Int64) : Expr :=
  makelong (.Eop (.Ointconst (I64.hiword n)) .Enil)
    (.Eop (.Ointconst (I64.loword n)) .Enil)

/-- `SplitLong.is_longconst`. -/
def is_longconst : Expr → Option Int64
  | .Eop .Omakelong
      (.Econs (.Eop (.Ointconst hi) .Enil)
        (.Econs (.Eop (.Ointconst lo) .Enil) .Enil)) =>
      some (I64.ofwords hi lo)
  | _ => none

/-- `SplitLong.is_longconst_zero`. -/
def is_longconst_zero (e : Expr) : Bool :=
  match is_longconst e with
  | some n => I64.eq n I64.zero
  | none => false

/-- `SplitLong.intoflong`. -/
def intoflong (e : Expr) : Expr := lowlong e

/-- `SplitLong.longofint`. -/
def longofint (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => longconst (I64.repr (I32.signed n))
  | _ =>
      .Elet e
        (makelong (SelectOp.shrimm (.Eletvar 0) (I32.repr 31)) (.Eletvar 0))

/-- `SplitLong.longofintu`. -/
def longofintu (e : Expr) : Expr :=
  makelong (.Eop (.Ointconst I32.zero) .Enil) e

/-! ## Long integer operations -/

/-- `SplitLong.negl`. -/
def negl (e : Expr) : Expr :=
  match is_longconst e with
  | some n => longconst (I64.neg n)
  | none => .Ebuiltin (.EF_builtin "__builtin_negl" sig_l_l) (.Econs e .Enil)

/-- `SplitLong.notl`. -/
def notl (e : Expr) : Expr :=
  splitlong e fun hi lo => makelong (SelectOp.notint hi) (SelectOp.notint lo)

def longoffloat [hf : HelperFunctions] (arg : Expr) : Expr :=
  .Eexternal hf.i64_dtos sig_f_l (.Econs arg .Enil)

def longuoffloat [hf : HelperFunctions] (arg : Expr) : Expr :=
  .Eexternal hf.i64_dtou sig_f_l (.Econs arg .Enil)

def floatoflong [hf : HelperFunctions] (arg : Expr) : Expr :=
  .Eexternal hf.i64_stod sig_l_f (.Econs arg .Enil)

def floatoflongu [hf : HelperFunctions] (arg : Expr) : Expr :=
  .Eexternal hf.i64_utod sig_l_f (.Econs arg .Enil)

def longofsingle [HelperFunctions] (arg : Expr) : Expr :=
  longoffloat (SelectOp.floatofsingle arg)

def longuofsingle [HelperFunctions] (arg : Expr) : Expr :=
  longuoffloat (SelectOp.floatofsingle arg)

def singleoflong [hf : HelperFunctions] (arg : Expr) : Expr :=
  .Eexternal hf.i64_stof sig_l_s (.Econs arg .Enil)

def singleoflongu [hf : HelperFunctions] (arg : Expr) : Expr :=
  .Eexternal hf.i64_utof sig_l_s (.Econs arg .Enil)

def andl (e₁ e₂ : Expr) : Expr :=
  splitlong2 e₁ e₂ fun hi₁ lo₁ hi₂ lo₂ =>
    makelong (SelectOp.and hi₁ hi₂) (SelectOp.and lo₁ lo₂)

def orl (e₁ e₂ : Expr) : Expr :=
  splitlong2 e₁ e₂ fun hi₁ lo₁ hi₂ lo₂ =>
    makelong (SelectOp.or hi₁ hi₂) (SelectOp.or lo₁ lo₂)

def xorl (e₁ e₂ : Expr) : Expr :=
  splitlong2 e₁ e₂ fun hi₁ lo₁ hi₂ lo₂ =>
    makelong (SelectOp.xor hi₁ hi₂) (SelectOp.xor lo₁ lo₂)

/-- `SplitLong.shllimm`. -/
def shllimm [hf : HelperFunctions] (e : Expr) (n : Int32) : Expr :=
  if I32.eq n I32.zero then e
  else if I32.ltu n I32.iwordsize then
    splitlong e fun hi lo =>
      makelong
        (SelectOp.or (SelectOp.shlimm hi n)
          (SelectOp.shruimm lo (I32.sub I32.iwordsize n)))
        (SelectOp.shlimm lo n)
  else if I32.ltu n I64.iwordsize' then
    makelong (SelectOp.shlimm (lowlong e) (I32.sub n I32.iwordsize))
      (.Eop (.Ointconst I32.zero) .Enil)
  else
    .Eexternal hf.i64_shl sig_li_l
      (.Econs e (.Econs (.Eop (.Ointconst n) .Enil) .Enil))

/-- `SplitLong.shrluimm`. -/
def shrluimm [hf : HelperFunctions] (e : Expr) (n : Int32) : Expr :=
  if I32.eq n I32.zero then e
  else if I32.ltu n I32.iwordsize then
    splitlong e fun hi lo =>
      makelong (SelectOp.shruimm hi n)
        (SelectOp.or (SelectOp.shruimm lo n)
          (SelectOp.shlimm hi (I32.sub I32.iwordsize n)))
  else if I32.ltu n I64.iwordsize' then
    makelong (.Eop (.Ointconst I32.zero) .Enil)
      (SelectOp.shruimm (highlong e) (I32.sub n I32.iwordsize))
  else
    .Eexternal hf.i64_shr sig_li_l
      (.Econs e (.Econs (.Eop (.Ointconst n) .Enil) .Enil))

/-- `SplitLong.shrlimm`. -/
def shrlimm [hf : HelperFunctions] (e : Expr) (n : Int32) : Expr :=
  if I32.eq n I32.zero then e
  else if I32.ltu n I32.iwordsize then
    splitlong e fun hi lo =>
      makelong (SelectOp.shrimm hi n)
        (SelectOp.or (SelectOp.shruimm lo n)
          (SelectOp.shlimm hi (I32.sub I32.iwordsize n)))
  else if I32.ltu n I64.iwordsize' then
    .Elet (highlong e)
      (makelong (SelectOp.shrimm (.Eletvar 0) (I32.repr 31))
        (SelectOp.shrimm (.Eletvar 0) (I32.sub n I32.iwordsize)))
  else
    .Eexternal hf.i64_sar sig_li_l
      (.Econs e (.Econs (.Eop (.Ointconst n) .Enil) .Enil))

/-- `SplitLong.is_intconst`. -/
def is_intconst : Expr → Option Int32
  | .Eop (.Ointconst n) .Enil => some n
  | _ => none

def shll [hf : HelperFunctions] (e₁ e₂ : Expr) : Expr :=
  match is_intconst e₂ with
  | some n => shllimm e₁ n
  | none => .Eexternal hf.i64_shl sig_li_l (.Econs e₁ (.Econs e₂ .Enil))

def shrlu [hf : HelperFunctions] (e₁ e₂ : Expr) : Expr :=
  match is_intconst e₂ with
  | some n => shrluimm e₁ n
  | none => .Eexternal hf.i64_shr sig_li_l (.Econs e₁ (.Econs e₂ .Enil))

def shrl [hf : HelperFunctions] (e₁ e₂ : Expr) : Expr :=
  match is_intconst e₂ with
  | some n => shrlimm e₁ n
  | none => .Eexternal hf.i64_sar sig_li_l (.Econs e₁ (.Econs e₂ .Enil))

def addl (e₁ e₂ : Expr) : Expr :=
  let fallback :=
    .Ebuiltin (.EF_builtin "__builtin_addl" sig_ll_l) (.Econs e₁ (.Econs e₂ .Enil))
  match is_longconst e₁, is_longconst e₂ with
  | some n₁, some n₂ => longconst (I64.add n₁ n₂)
  | some n₁, _ => if I64.eq n₁ I64.zero then e₂ else fallback
  | _, some n₂ => if I64.eq n₂ I64.zero then e₁ else fallback
  | _, _ => fallback

def subl (e₁ e₂ : Expr) : Expr :=
  let fallback :=
    .Ebuiltin (.EF_builtin "__builtin_subl" sig_ll_l) (.Econs e₁ (.Econs e₂ .Enil))
  match is_longconst e₁, is_longconst e₂ with
  | some n₁, some n₂ => longconst (I64.sub n₁ n₂)
  | some n₁, _ => if I64.eq n₁ I64.zero then negl e₂ else fallback
  | _, some n₂ => if I64.eq n₂ I64.zero then e₁ else fallback
  | _, _ => fallback

/-- `SplitLong.mull_base`. -/
def mull_base (e₁ e₂ : Expr) : Expr :=
  splitlong2 e₁ e₂ fun hi₁ lo₁ hi₂ lo₂ =>
    .Elet
      (.Ebuiltin (.EF_builtin "__builtin_mull" sig_ii_l)
        (.Econs lo₁ (.Econs lo₂ .Enil)))
      (makelong
        (SelectOp.add
          (SelectOp.add (.Eop .Ohighlong (.Econs (.Eletvar 0) .Enil))
            (SelectOp.mul (lift lo₁) (lift hi₂)))
          (SelectOp.mul (lift hi₁) (lift lo₂)))
        (.Eop .Olowlong (.Econs (.Eletvar 0) .Enil)))

def mullimm [HelperFunctions] (n : Int64) (e : Expr) : Expr :=
  if I64.eq n I64.zero then longconst I64.zero
  else if I64.eq n I64.one then e
  else
    match I64.is_power2' n with
    | some shift => shllimm e shift
    | none => mull_base e (longconst n)

def mull [HelperFunctions] (e₁ e₂ : Expr) : Expr :=
  match is_longconst e₁, is_longconst e₂ with
  | some n₁, some n₂ => longconst (I64.mul n₁ n₂)
  | some n₁, _ => mullimm n₁ e₂
  | _, some n₂ => mullimm n₂ e₁
  | _, _ => mull_base e₁ e₂

def mullhu [hf : HelperFunctions] (e : Expr) (n : Int64) : Expr :=
  .Eexternal hf.i64_umulh sig_ll_l (.Econs e (.Econs (longconst n) .Enil))

def mullhs [hf : HelperFunctions] (e : Expr) (n : Int64) : Expr :=
  .Eexternal hf.i64_smulh sig_ll_l (.Econs e (.Econs (longconst n) .Enil))

def shrxlimm [HelperFunctions] (e : Expr) (n : Int32) : Expr :=
  if I32.eq n I32.zero then e
  else
    .Elet e
      (shrlimm
        (addl (.Eletvar 0)
          (shrluimm (shrlimm (.Eletvar 0) (I32.repr 63))
            (I32.sub (I32.repr 64) n))) n)

def divlu_base [hf : HelperFunctions] (e₁ e₂ : Expr) : Expr :=
  .Eexternal hf.i64_udiv sig_ll_l (.Econs e₁ (.Econs e₂ .Enil))

def modlu_base [hf : HelperFunctions] (e₁ e₂ : Expr) : Expr :=
  .Eexternal hf.i64_umod sig_ll_l (.Econs e₁ (.Econs e₂ .Enil))

def divls_base [hf : HelperFunctions] (e₁ e₂ : Expr) : Expr :=
  .Eexternal hf.i64_sdiv sig_ll_l (.Econs e₁ (.Econs e₂ .Enil))

def modls_base [hf : HelperFunctions] (e₁ e₂ : Expr) : Expr :=
  .Eexternal hf.i64_smod sig_ll_l (.Econs e₁ (.Econs e₂ .Enil))

/-! ## Long comparisons and conditional selection -/

def cmpl_eq_zero (e : Expr) : Expr :=
  splitlong e fun hi lo =>
    SelectOp.comp .Ceq (SelectOp.or hi lo)
      (.Eop (.Ointconst I32.zero) .Enil)

def cmpl_ne_zero (e : Expr) : Expr :=
  splitlong e fun hi lo =>
    SelectOp.comp .Cne (SelectOp.or hi lo)
      (.Eop (.Ointconst I32.zero) .Enil)

def cmplu_gen (highCmp lowCmp : Comparison) (e₁ e₂ : Expr) : Expr :=
  splitlong2 e₁ e₂ fun hi₁ lo₁ hi₂ lo₂ =>
    .Econdition (.CEcond (.Ccomp .Ceq) (.Econs hi₁ (.Econs hi₂ .Enil)))
      (.Eop (.Ocmp (.Ccompu lowCmp)) (.Econs lo₁ (.Econs lo₂ .Enil)))
      (.Eop (.Ocmp (.Ccompu highCmp)) (.Econs hi₁ (.Econs hi₂ .Enil)))

def cmplu (c : Comparison) (e₁ e₂ : Expr) : Expr :=
  match c with
  | .Ceq => cmpl_eq_zero (xorl e₁ e₂)
  | .Cne => cmpl_ne_zero (xorl e₁ e₂)
  | .Clt => cmplu_gen .Clt .Clt e₁ e₂
  | .Cle => cmplu_gen .Clt .Cle e₁ e₂
  | .Cgt => cmplu_gen .Cgt .Cgt e₁ e₂
  | .Cge => cmplu_gen .Cgt .Cge e₁ e₂

def cmpl_gen (highCmp lowCmp : Comparison) (e₁ e₂ : Expr) : Expr :=
  splitlong2 e₁ e₂ fun hi₁ lo₁ hi₂ lo₂ =>
    .Econdition (.CEcond (.Ccomp .Ceq) (.Econs hi₁ (.Econs hi₂ .Enil)))
      (.Eop (.Ocmp (.Ccompu lowCmp)) (.Econs lo₁ (.Econs lo₂ .Enil)))
      (.Eop (.Ocmp (.Ccomp highCmp)) (.Econs hi₁ (.Econs hi₂ .Enil)))

def cmpl (c : Comparison) (e₁ e₂ : Expr) : Expr :=
  match c with
  | .Ceq => cmpl_eq_zero (xorl e₁ e₂)
  | .Cne => cmpl_ne_zero (xorl e₁ e₂)
  | .Clt =>
      if is_longconst_zero e₂ then
        SelectOp.comp .Clt (highlong e₁) (.Eop (.Ointconst I32.zero) .Enil)
      else cmpl_gen .Clt .Clt e₁ e₂
  | .Cle => cmpl_gen .Clt .Cle e₁ e₂
  | .Cgt => cmpl_gen .Cgt .Cgt e₁ e₂
  | .Cge =>
      if is_longconst_zero e₂ then
        SelectOp.comp .Cge (highlong e₁) (.Eop (.Ointconst I32.zero) .Enil)
      else cmpl_gen .Cgt .Cge e₁ e₂

/-- `SplitLong.select_long`. -/
def select_long (cond : Condition) (args : ExprList)
    (ifso ifnot : Expr) : Expr :=
  if SelectOp.select_supported .Tlong then
    SelectOp.select .Tlong cond args ifso ifnot
  else
    bind_exprs (.Econs ifso (.Econs ifnot args)) fun lifted =>
      match lifted with
      | .Econs ifso (.Econs ifnot args) =>
          makelong
            (SelectOp.select .Tint cond args
              (.Eop .Ohighlong (.Econs ifso .Enil))
              (.Eop .Ohighlong (.Econs ifnot .Enil)))
            (SelectOp.select .Tint cond args
              (.Eop .Olowlong (.Econs ifso .Enil))
              (.Eop .Olowlong (.Econs ifnot .Enil)))
      | _ => longconst I64.zero

end SplitLong
end LCC
