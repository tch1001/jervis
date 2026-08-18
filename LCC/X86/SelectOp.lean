/-
  LCC — Lean C Compiler
  Port of CompCert `x86/SelectOp.v`.
-/
import LCC.Backend.CminorSel
import LCC.Common.Builtins
import LCC.X86.Machregs

namespace LCC
namespace SelectOp

open CminorSel

/-! ## Constants and addresses -/

/-- Constructive interface for CompCert's extracted
    `SelectOp.symbol_is_relocatable` oracle. -/
class SymbolRelocationOracle : Type where
  symbol_is_relocatable : Ident → Bool

/-- `SelectOp.symbol_is_relocatable`. -/
def symbol_is_relocatable [oracle : SymbolRelocationOracle]
    (id : Ident) : Bool :=
  oracle.symbol_is_relocatable id

/-- `SelectOp.Olea_ptr`. -/
def Olea_ptr (addr : Addressing) : Operation :=
  if Archi.ptr64 then .Oleal addr else .Olea addr

/-- `SelectOp.addrsymbol`. -/
def addrsymbol [SymbolRelocationOracle] (id : Ident) (ofs : Ptrofs) : Expr :=
  if symbol_is_relocatable id then
    if POfs.eq ofs POfs.zero then
      .Eop (.Oindirectsymbol id) .Enil
    else
      .Eop (Olea_ptr (.Aindexed (POfs.unsigned ofs)))
        (.Econs (.Eop (.Oindirectsymbol id) .Enil) .Enil)
  else .Eop (Olea_ptr (.Aglobal id ofs)) .Enil

/-- `SelectOp.addrstack`. -/
def addrstack (ofs : Ptrofs) : Expr :=
  .Eop (Olea_ptr (.Ainstack ofs)) .Enil

/-! ## 32-bit integer smart constructors -/

/-- `SelectOp.notint`. -/
def notint (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ointconst (I32.not n)) .Enil
  | .Eop (.Oxorimm n) (.Econs e₁ .Enil) =>
      .Eop (.Oxorimm (I32.not n)) (.Econs e₁ .Enil)
  | _ => .Eop .Onot (.Econs e .Enil)

/-- `SelectOp.addimm`. -/
def addimm (n : Int32) (e : Expr) : Expr :=
  if I32.eq n I32.zero then e
  else
    match e with
    | .Eop (.Ointconst m) .Enil =>
        .Eop (.Ointconst (I32.add n m)) .Enil
    | .Eop (.Olea addr) args =>
        .Eop (.Olea (offset_addressing_total addr (I32.signed n))) args
    | _ => .Eop (.Olea (.Aindexed (I32.signed n))) (.Econs e .Enil)

/-- `SelectOp.add`. -/
def add (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Ointconst n₁) .Enil, t₂ => addimm n₁ t₂
  | t₁, .Eop (.Ointconst n₂) .Enil => addimm n₂ t₁
  | .Eop (.Olea (.Aindexed n₁)) (.Econs t₁ .Enil),
      .Eop (.Olea (.Aindexed n₂)) (.Econs t₂ .Enil) =>
      .Eop (.Olea (.Aindexed2 (n₁ + n₂))) (.Econs t₁ (.Econs t₂ .Enil))
  | .Eop (.Olea (.Aindexed n₁)) (.Econs t₁ .Enil),
      .Eop (.Olea (.Ascaled scale n₂)) (.Econs t₂ .Enil) =>
      .Eop (.Olea (.Aindexed2scaled scale (n₁ + n₂)))
        (.Econs t₁ (.Econs t₂ .Enil))
  | .Eop (.Olea (.Ascaled scale n₁)) (.Econs t₁ .Enil),
      .Eop (.Olea (.Aindexed n₂)) (.Econs t₂ .Enil) =>
      .Eop (.Olea (.Aindexed2scaled scale (n₁ + n₂)))
        (.Econs t₂ (.Econs t₁ .Enil))
  | .Eop (.Olea (.Aindexed n₁)) (.Econs t₁ .Enil),
      .Eop (.Olea (.Aglobal id ofs)) .Enil =>
      .Eop (.Olea (.Abased id (POfs.add ofs (POfs.repr n₁))))
        (.Econs t₁ .Enil)
  | .Eop (.Olea (.Aglobal id ofs)) .Enil,
      .Eop (.Olea (.Aindexed n₂)) (.Econs t₂ .Enil) =>
      .Eop (.Olea (.Abased id (POfs.add ofs (POfs.repr n₂))))
        (.Econs t₂ .Enil)
  | .Eop (.Olea (.Ascaled scale n₁)) (.Econs t₁ .Enil),
      .Eop (.Olea (.Aglobal id ofs)) .Enil =>
      .Eop (.Olea (.Abasedscaled scale id (POfs.add ofs (POfs.repr n₁))))
        (.Econs t₁ .Enil)
  | .Eop (.Olea (.Aglobal id ofs)) .Enil,
      .Eop (.Olea (.Ascaled scale n₂)) (.Econs t₂ .Enil) =>
      .Eop (.Olea (.Abasedscaled scale id (POfs.add ofs (POfs.repr n₂))))
        (.Econs t₂ .Enil)
  | .Eop (.Olea (.Ascaled scale n)) (.Econs t₁ .Enil), t₂ =>
      .Eop (.Olea (.Aindexed2scaled scale n)) (.Econs t₂ (.Econs t₁ .Enil))
  | t₁, .Eop (.Olea (.Ascaled scale n)) (.Econs t₂ .Enil) =>
      .Eop (.Olea (.Aindexed2scaled scale n)) (.Econs t₁ (.Econs t₂ .Enil))
  | .Eop (.Olea (.Aindexed n)) (.Econs t₁ .Enil), t₂ =>
      .Eop (.Olea (.Aindexed2 n)) (.Econs t₁ (.Econs t₂ .Enil))
  | t₁, .Eop (.Olea (.Aindexed n)) (.Econs t₂ .Enil) =>
      .Eop (.Olea (.Aindexed2 n)) (.Econs t₁ (.Econs t₂ .Enil))
  | _, _ =>
      .Eop (.Olea (.Aindexed2 0)) (.Econs e₁ (.Econs e₂ .Enil))

/-- `SelectOp.negint`. -/
def negint (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ointconst (I32.neg n)) .Enil
  | _ => .Eop .Oneg (.Econs e .Enil)

/-- `SelectOp.sub`. -/
def sub (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | t₁, .Eop (.Ointconst n₂) .Enil => addimm (I32.neg n₂) t₁
  | .Eop (.Olea (.Aindexed n₁)) (.Econs t₁ .Enil),
      .Eop (.Olea (.Aindexed n₂)) (.Econs t₂ .Enil) =>
      addimm (I32.repr (n₁ - n₂))
        (.Eop .Osub (.Econs t₁ (.Econs t₂ .Enil)))
  | .Eop (.Olea (.Aindexed n₁)) (.Econs t₁ .Enil), t₂ =>
      addimm (I32.repr n₁) (.Eop .Osub (.Econs t₁ (.Econs t₂ .Enil)))
  | t₁, .Eop (.Olea (.Aindexed n₂)) (.Econs t₂ .Enil) =>
      addimm (I32.repr (-n₂)) (.Eop .Osub (.Econs t₁ (.Econs t₂ .Enil)))
  | _, _ => .Eop .Osub (.Econs e₁ (.Econs e₂ .Enil))

/-- `SelectOp.shift_is_scale`. -/
def shift_is_scale (n : Int32) : Bool :=
  I32.eq n (I32.repr 1) || I32.eq n (I32.repr 2) ||
    I32.eq n (I32.repr 3)

/-- `SelectOp.shlimm`. -/
def shlimm (e : Expr) (n : Int32) : Expr :=
  if I32.eq n I32.zero then e
  else if !I32.ltu n I32.iwordsize then
    .Eop .Oshl (.Econs e (.Econs (.Eop (.Ointconst n) .Enil) .Enil))
  else
    match e with
    | .Eop (.Ointconst n₁) .Enil =>
        .Eop (.Ointconst (I32.shl n₁ n)) .Enil
    | .Eop (.Oshlimm n₁) (.Econs t₁ .Enil) =>
        if I32.ltu (I32.add n n₁) I32.iwordsize then
          .Eop (.Oshlimm (I32.add n n₁)) (.Econs t₁ .Enil)
        else .Eop (.Oshlimm n) (.Econs e .Enil)
    | .Eop (.Olea (.Aindexed n₁)) (.Econs t₁ .Enil) =>
        if shift_is_scale n then
          .Eop (.Olea (.Ascaled (I32.unsigned (I32.shl I32.one n))
            (I32.unsigned (I32.shl (I32.repr n₁) n)))) (.Econs t₁ .Enil)
        else .Eop (.Oshlimm n) (.Econs e .Enil)
    | _ =>
        if shift_is_scale n then
          .Eop (.Olea (.Ascaled (I32.unsigned (I32.shl I32.one n)) 0))
            (.Econs e .Enil)
        else .Eop (.Oshlimm n) (.Econs e .Enil)

/-- `SelectOp.shruimm`. -/
def shruimm (e : Expr) (n : Int32) : Expr :=
  if I32.eq n I32.zero then e
  else if !I32.ltu n I32.iwordsize then
    .Eop .Oshru (.Econs e (.Econs (.Eop (.Ointconst n) .Enil) .Enil))
  else
    match e with
    | .Eop (.Ointconst n₁) .Enil =>
        .Eop (.Ointconst (I32.shru n₁ n)) .Enil
    | .Eop (.Oshruimm n₁) (.Econs t₁ .Enil) =>
        if I32.ltu (I32.add n n₁) I32.iwordsize then
          .Eop (.Oshruimm (I32.add n n₁)) (.Econs t₁ .Enil)
        else .Eop (.Oshruimm n) (.Econs e .Enil)
    | _ => .Eop (.Oshruimm n) (.Econs e .Enil)

/-- `SelectOp.shrimm`. -/
def shrimm (e : Expr) (n : Int32) : Expr :=
  if I32.eq n I32.zero then e
  else if !I32.ltu n I32.iwordsize then
    .Eop .Oshr (.Econs e (.Econs (.Eop (.Ointconst n) .Enil) .Enil))
  else
    match e with
    | .Eop (.Ointconst n₁) .Enil =>
        .Eop (.Ointconst (I32.shr n₁ n)) .Enil
    | .Eop (.Oshrimm n₁) (.Econs t₁ .Enil) =>
        if I32.ltu (I32.add n n₁) I32.iwordsize then
          .Eop (.Oshrimm (I32.add n n₁)) (.Econs t₁ .Enil)
        else .Eop (.Oshrimm n) (.Econs e .Enil)
    | _ => .Eop (.Oshrimm n) (.Econs e .Enil)

/-- `SelectOp.mulimm_base`. -/
def mulimm_base (n : Int32) (e : Expr) : Expr :=
  match I32.one_bits n with
  | [i] => shlimm e i
  | [i, j] =>
      .Elet e (add (shlimm (.Eletvar 0) i) (shlimm (.Eletvar 0) j))
  | _ => .Eop (.Omulimm n) (.Econs e .Enil)

/-- `SelectOp.mulimm`. -/
def mulimm (n : Int32) (e : Expr) : Expr :=
  if I32.eq n I32.zero then .Eop (.Ointconst I32.zero) .Enil
  else if I32.eq n I32.one then e
  else
    match e with
    | .Eop (.Ointconst n₂) .Enil =>
        .Eop (.Ointconst (I32.mul n n₂)) .Enil
    | .Eop (.Olea (.Aindexed n₂)) (.Econs t₂ .Enil) =>
        addimm (I32.mul n (I32.repr n₂)) (mulimm_base n t₂)
    | _ => mulimm_base n e

/-- `SelectOp.mul`. -/
def mul (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Ointconst n₁) .Enil, t₂ => mulimm n₁ t₂
  | t₁, .Eop (.Ointconst n₂) .Enil => mulimm n₂ t₁
  | _, _ => .Eop .Omul (.Econs e₁ (.Econs e₂ .Enil))

def mulhs (e₁ e₂ : Expr) : Expr :=
  .Eop .Omulhs (.Econs e₁ (.Econs e₂ .Enil))

def mulhu (e₁ e₂ : Expr) : Expr :=
  .Eop .Omulhu (.Econs e₁ (.Econs e₂ .Enil))

/-! ## Bitwise operators -/

/-- `SelectOp.andimm`. -/
def andimm (n : Int32) (e : Expr) : Expr :=
  if I32.eq n I32.zero then .Eop (.Ointconst I32.zero) .Enil
  else if I32.eq n I32.mone then e
  else
    match e with
    | .Eop (.Ointconst n₂) .Enil =>
        .Eop (.Ointconst (I32.and n n₂)) .Enil
    | .Eop (.Oandimm n₂) (.Econs t₂ .Enil) =>
        .Eop (.Oandimm (I32.and n n₂)) (.Econs t₂ .Enil)
    | .Eop .Ocast8unsigned (.Econs t₂ .Enil) =>
        .Eop (.Oandimm (I32.and n (I32.repr 255))) (.Econs t₂ .Enil)
    | .Eop .Ocast16unsigned (.Econs t₂ .Enil) =>
        .Eop (.Oandimm (I32.and n (I32.repr 65535))) (.Econs t₂ .Enil)
    | _ => .Eop (.Oandimm n) (.Econs e .Enil)

/-- `SelectOp.and`. -/
def and (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Ointconst n₁) .Enil, t₂ => andimm n₁ t₂
  | t₁, .Eop (.Ointconst n₂) .Enil => andimm n₂ t₁
  | _, _ => .Eop .Oand (.Econs e₁ (.Econs e₂ .Enil))

/-- `SelectOp.orimm`. -/
def orimm (n : Int32) (e : Expr) : Expr :=
  if I32.eq n I32.zero then e
  else if I32.eq n I32.mone then .Eop (.Ointconst I32.mone) .Enil
  else
    match e with
    | .Eop (.Ointconst n₂) .Enil =>
        .Eop (.Ointconst (I32.or n n₂)) .Enil
    | .Eop (.Oorimm n₂) (.Econs t₂ .Enil) =>
        .Eop (.Oorimm (I32.or n n₂)) (.Econs t₂ .Enil)
    | _ => .Eop (.Oorimm n) (.Econs e .Enil)

/-- `SelectOp.same_expr_pure`. -/
def same_expr_pure (e₁ e₂ : Expr) : Bool :=
  match e₁, e₂ with
  | .Evar id₁, .Evar id₂ => decide (id₁ = id₂)
  | _, _ => false

/-- `SelectOp.or`. -/
def or (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Ointconst n₁) .Enil, t₂ => orimm n₁ t₂
  | t₁, .Eop (.Ointconst n₂) .Enil => orimm n₂ t₁
  | .Eop (.Oshlimm n₁) (.Econs t₁ .Enil),
      .Eop (.Oshruimm n₂) (.Econs t₂ .Enil) =>
      if I32.eq (I32.add n₁ n₂) I32.iwordsize then
        if same_expr_pure t₁ t₂ then
          .Eop (.Ororimm n₂) (.Econs t₁ .Enil)
        else .Eop (.Oshldimm n₁) (.Econs t₁ (.Econs t₂ .Enil))
      else .Eop .Oor (.Econs e₁ (.Econs e₂ .Enil))
  | .Eop (.Oshruimm n₂) (.Econs t₂ .Enil),
      .Eop (.Oshlimm n₁) (.Econs t₁ .Enil) =>
      if I32.eq (I32.add n₁ n₂) I32.iwordsize then
        if same_expr_pure t₁ t₂ then
          .Eop (.Ororimm n₂) (.Econs t₁ .Enil)
        else .Eop (.Oshldimm n₁) (.Econs t₁ (.Econs t₂ .Enil))
      else .Eop .Oor (.Econs e₁ (.Econs e₂ .Enil))
  | _, _ => .Eop .Oor (.Econs e₁ (.Econs e₂ .Enil))

/-- `SelectOp.xorimm`. -/
def xorimm (n : Int32) (e : Expr) : Expr :=
  if I32.eq n I32.zero then e
  else
    match e with
    | .Eop (.Ointconst n₂) .Enil =>
        .Eop (.Ointconst (I32.xor n n₂)) .Enil
    | .Eop (.Oxorimm n₂) (.Econs t₂ .Enil) =>
        .Eop (.Oxorimm (I32.xor n n₂)) (.Econs t₂ .Enil)
    | .Eop .Onot (.Econs t₂ .Enil) =>
        .Eop (.Oxorimm (I32.not n)) (.Econs t₂ .Enil)
    | _ => .Eop (.Oxorimm n) (.Econs e .Enil)

/-- `SelectOp.xor`. -/
def xor (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Ointconst n₁) .Enil, t₂ => xorimm n₁ t₂
  | t₁, .Eop (.Ointconst n₂) .Enil => xorimm n₂ t₁
  | _, _ => .Eop .Oxor (.Econs e₁ (.Econs e₂ .Enil))

/-! ## Division bases and general shifts -/

def divu_base (e₁ e₂ : Expr) : Expr :=
  .Eop .Odivu (.Econs e₁ (.Econs e₂ .Enil))

def modu_base (e₁ e₂ : Expr) : Expr :=
  .Eop .Omodu (.Econs e₁ (.Econs e₂ .Enil))

def divs_base (e₁ e₂ : Expr) : Expr :=
  .Eop .Odiv (.Econs e₁ (.Econs e₂ .Enil))

def mods_base (e₁ e₂ : Expr) : Expr :=
  .Eop .Omod (.Econs e₁ (.Econs e₂ .Enil))

/-- `SelectOp.shrximm`. -/
def shrximm (e : Expr) (n : Int32) : Expr :=
  if I32.eq n I32.zero then e else .Eop (.Oshrximm n) (.Econs e .Enil)

/-- `SelectOp.shl`. -/
def shl (e₁ e₂ : Expr) : Expr :=
  match e₂ with
  | .Eop (.Ointconst n₂) .Enil => shlimm e₁ n₂
  | _ => .Eop .Oshl (.Econs e₁ (.Econs e₂ .Enil))

/-- `SelectOp.shr`. -/
def shr (e₁ e₂ : Expr) : Expr :=
  match e₂ with
  | .Eop (.Ointconst n₂) .Enil => shrimm e₁ n₂
  | _ => .Eop .Oshr (.Econs e₁ (.Econs e₂ .Enil))

/-- `SelectOp.shru`. -/
def shru (e₁ e₂ : Expr) : Expr :=
  match e₂ with
  | .Eop (.Ointconst n₂) .Enil => shruimm e₁ n₂
  | _ => .Eop .Oshru (.Econs e₁ (.Econs e₂ .Enil))

/-! ## Floating-point arithmetic -/

def negf (e : Expr) : Expr := .Eop .Onegf (.Econs e .Enil)
def absf (e : Expr) : Expr := .Eop .Oabsf (.Econs e .Enil)
def addf (e₁ e₂ : Expr) : Expr := .Eop .Oaddf (.Econs e₁ (.Econs e₂ .Enil))
def subf (e₁ e₂ : Expr) : Expr := .Eop .Osubf (.Econs e₁ (.Econs e₂ .Enil))
def mulf (e₁ e₂ : Expr) : Expr := .Eop .Omulf (.Econs e₁ (.Econs e₂ .Enil))

def negfs (e : Expr) : Expr := .Eop .Onegfs (.Econs e .Enil)
def absfs (e : Expr) : Expr := .Eop .Oabsfs (.Econs e .Enil)
def addfs (e₁ e₂ : Expr) : Expr := .Eop .Oaddfs (.Econs e₁ (.Econs e₂ .Enil))
def subfs (e₁ e₂ : Expr) : Expr := .Eop .Osubfs (.Econs e₁ (.Econs e₂ .Enil))
def mulfs (e₁ e₂ : Expr) : Expr := .Eop .Omulfs (.Econs e₁ (.Econs e₂ .Enil))

/-! ## Comparisons -/

/-- `SelectOp.compimm`. -/
def compimm (default : Comparison → Int32 → Condition)
    (sem : Comparison → Int32 → Int32 → Bool) (c : Comparison)
    (e : Expr) (n : Int32) : Expr :=
  match c, e with
  | c, .Eop (.Ointconst n₁) .Enil =>
      .Eop (.Ointconst (if sem c n₁ n then I32.one else I32.zero)) .Enil
  | .Ceq, .Eop (.Ocmp cond) args =>
      if n = I32.zero then .Eop (.Ocmp (negate_condition cond)) args
      else if n = I32.one then .Eop (.Ocmp cond) args
      else .Eop (.Ointconst I32.zero) .Enil
  | .Cne, .Eop (.Ocmp cond) args =>
      if n = I32.zero then .Eop (.Ocmp cond) args
      else if n = I32.one then .Eop (.Ocmp (negate_condition cond)) args
      else .Eop (.Ointconst I32.one) .Enil
  | .Ceq, .Eop (.Oandimm mask) (.Econs t .Enil) =>
      if n = I32.zero then .Eop (.Ocmp (.Cmaskzero mask)) (.Econs t .Enil)
      else .Eop (.Ocmp (default .Ceq n)) (.Econs e .Enil)
  | .Cne, .Eop (.Oandimm mask) (.Econs t .Enil) =>
      if n = I32.zero then .Eop (.Ocmp (.Cmasknotzero mask)) (.Econs t .Enil)
      else .Eop (.Ocmp (default .Cne n)) (.Econs e .Enil)
  | c, _ => .Eop (.Ocmp (default c n)) (.Econs e .Enil)

/-- `SelectOp.comp`. -/
def comp (c : Comparison) (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Ointconst n₁) .Enil, t₂ =>
      compimm Condition.Ccompimm I32.cmp (swapComparison c) t₂ n₁
  | t₁, .Eop (.Ointconst n₂) .Enil =>
      compimm Condition.Ccompimm I32.cmp c t₁ n₂
  | _, _ => .Eop (.Ocmp (.Ccomp c)) (.Econs e₁ (.Econs e₂ .Enil))

/-- `SelectOp.compu`. -/
def compu (c : Comparison) (e₁ e₂ : Expr) : Expr :=
  match e₁, e₂ with
  | .Eop (.Ointconst n₁) .Enil, t₂ =>
      compimm Condition.Ccompuimm I32.cmpu (swapComparison c) t₂ n₁
  | t₁, .Eop (.Ointconst n₂) .Enil =>
      compimm Condition.Ccompuimm I32.cmpu c t₁ n₂
  | _, _ => .Eop (.Ocmp (.Ccompu c)) (.Econs e₁ (.Econs e₂ .Enil))

def compf (c : Comparison) (e₁ e₂ : Expr) : Expr :=
  .Eop (.Ocmp (.Ccompf c)) (.Econs e₁ (.Econs e₂ .Enil))

def compfs (c : Comparison) (e₁ e₂ : Expr) : Expr :=
  .Eop (.Ocmp (.Ccompfs c)) (.Econs e₁ (.Econs e₂ .Enil))

/-! ## Integer conversions -/

/-- `SelectOp.cast8unsigned`. -/
def cast8unsigned (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil =>
      .Eop (.Ointconst (I32.zero_ext 8 n)) .Enil
  | .Eop (.Oandimm n) (.Econs t .Enil) =>
      andimm (I32.and (I32.repr 255) n) t
  | _ => .Eop .Ocast8unsigned (.Econs e .Enil)

/-- `SelectOp.cast8signed`. -/
def cast8signed (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil =>
      .Eop (.Ointconst (I32.sign_ext 8 n)) .Enil
  | _ => .Eop .Ocast8signed (.Econs e .Enil)

/-- `SelectOp.cast16unsigned`. -/
def cast16unsigned (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil =>
      .Eop (.Ointconst (I32.zero_ext 16 n)) .Enil
  | .Eop (.Oandimm n) (.Econs t .Enil) =>
      andimm (I32.and (I32.repr 65535) n) t
  | _ => .Eop .Ocast16unsigned (.Econs e .Enil)

/-- `SelectOp.cast16signed`. -/
def cast16signed (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil =>
      .Eop (.Ointconst (I32.sign_ext 16 n)) .Enil
  | _ => .Eop .Ocast16signed (.Econs e .Enil)

/-! ## Conditional selection -/

/-- `SelectOp.select_supported`. -/
def select_supported : Typ → Bool
  | .Tint => true
  | .Tlong => Archi.ptr64
  | _ => false

/-- `SelectOp.select_swap`. -/
def select_swap : Condition → Bool
  | .Ccompf .Cne | .Ccompfs .Cne | .Cnotcompf .Ceq | .Cnotcompfs .Ceq => true
  | _ => false

/-- `SelectOp.select`. -/
def select (ty : Typ) (cond : Condition) (args : ExprList)
    (ifso ifnot : Expr) : Expr :=
  if select_swap cond then
    .Eop (.Osel (negate_condition cond) ty)
      (.Econs ifnot (.Econs ifso args))
  else .Eop (.Osel cond ty) (.Econs ifso (.Econs ifnot args))

/-! ## Floating-point conversions -/

private def ox8000_0000 : Int32 := I32.repr I32.half_modulus

def singleoffloat (e : Expr) : Expr := .Eop .Osingleoffloat (.Econs e .Enil)
def floatofsingle (e : Expr) : Expr := .Eop .Ofloatofsingle (.Econs e .Enil)
def intoffloat (e : Expr) : Expr := .Eop .Ointoffloat (.Econs e .Enil)

/-- `SelectOp.floatofint`. -/
def floatofint (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil =>
      .Eop (.Ofloatconst (Float.of_int n)) .Enil
  | _ => .Eop .Ofloatofint (.Econs e .Enil)

/-- `SelectOp.intuoffloat`. -/
def intuoffloat (e : Expr) : Expr :=
  if Archi.splitlong then
    .Elet e
      (.Elet (.Eop (.Ofloatconst (Float.of_intu ox8000_0000)) .Enil)
        (.Econdition
          (.CEcond (.Ccompf .Clt) (.Econs (.Eletvar 1) (.Econs (.Eletvar 0) .Enil)))
          (intoffloat (.Eletvar 1))
          (addimm ox8000_0000
            (intoffloat (subf (.Eletvar 1) (.Eletvar 0))))))
  else
    .Eop .Olowlong
      (.Econs (.Eop .Olongoffloat (.Econs e .Enil)) .Enil)

/-- `SelectOp.floatofintu`. -/
def floatofintu (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil =>
      .Eop (.Ofloatconst (Float.of_intu n)) .Enil
  | _ =>
      if Archi.splitlong then
        let f := .Eop (.Ofloatconst (Float.of_intu ox8000_0000)) .Enil
        .Elet e
          (.Econdition
            (.CEcond (.Ccompuimm .Clt ox8000_0000) (.Econs (.Eletvar 0) .Enil))
            (floatofint (.Eletvar 0))
            (addf
              (floatofint (addimm (I32.neg ox8000_0000) (.Eletvar 0))) f))
      else
        .Eop .Ofloatoflong
          (.Econs (.Eop .Ocast32unsigned (.Econs e .Enil)) .Enil)

def intofsingle (e : Expr) : Expr := .Eop .Ointofsingle (.Econs e .Enil)

/-- `SelectOp.singleofint`. -/
def singleofint (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil =>
      .Eop (.Osingleconst (Float32'.of_int n)) .Enil
  | _ => .Eop .Osingleofint (.Econs e .Enil)

def intuofsingle (e : Expr) : Expr := intuoffloat (floatofsingle e)

/-- `SelectOp.singleofintu`. -/
def singleofintu (e : Expr) : Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil =>
      .Eop (.Osingleconst (Float32'.of_intu n)) .Enil
  | _ => singleoffloat (floatofintu e)

/-! ## Addressing modes -/

/-- `SelectOp.addressing`.  The source's `chunk` parameter is intentionally
    unused: address recognition is independent of the access chunk. -/
def addressing (_chunk : MemoryChunk) (e : Expr) : Addressing × ExprList :=
  match e with
  | .Eop (.Olea addr) args =>
      if !Archi.ptr64 && addressing_valid addr then (addr, args)
      else (.Aindexed 0, .Econs e .Enil)
  | .Eop (.Oleal addr) args =>
      if Archi.ptr64 && addressing_valid addr then (addr, args)
      else (.Aindexed 0, .Econs e .Enil)
  | _ => (.Aindexed 0, .Econs e .Enil)

/-! ## Arguments of builtins -/

/-- `SelectOp.builtin_arg_addr`. -/
def builtin_arg_addr (addr : Addressing) (args : ExprList) : BuiltinArg Expr :=
  match addr, args with
  | .Aindexed n, .Econs e .Enil =>
      .BA_addptr (.BA e)
        (if Archi.ptr64 then .BA_long (I64.repr n) else .BA_int (I32.repr n))
  | .Aglobal id ofs, .Enil => .BA_addrglobal id ofs
  | .Ainstack ofs, .Enil => .BA_addrstack ofs
  | _, _ => .BA (.Eop (Olea_ptr addr) args)

/-- `SelectOp.builtin_arg`. -/
def builtin_arg (e : Expr) : BuiltinArg Expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .BA_int n
  | .Eop (.Olongconst n) .Enil => .BA_long n
  | .Eop (.Olea addr) args =>
      if Archi.ptr64 then .BA e else builtin_arg_addr addr args
  | .Eop (.Oleal addr) args =>
      if Archi.ptr64 then builtin_arg_addr addr args else .BA e
  | .Eop .Omakelong
      (.Econs (.Eop (.Ointconst hi) .Enil)
        (.Econs (.Eop (.Ointconst lo) .Enil) .Enil)) =>
      .BA_long (I64.ofwords hi lo)
  | .Eop .Omakelong (.Econs hi (.Econs lo .Enil)) =>
      .BA_splitlong (.BA hi) (.BA lo)
  | .Eload chunk (.Aglobal id ofs) .Enil => .BA_loadglobal chunk id ofs
  | .Eload chunk (.Ainstack ofs) .Enil => .BA_loadstack chunk ofs
  | _ => .BA e

/-! ## Platform-specific known builtins -/

/-- `SelectOp.platform_builtin`. -/
def platform_builtin : platform_builtin → ExprList → Option Expr
  | .BI_fmax, .Econs e₁ (.Econs e₂ .Enil) =>
      some (.Eop .Omaxf (.Econs e₁ (.Econs e₂ .Enil)))
  | .BI_fmin, .Econs e₁ (.Econs e₂ .Enil) =>
      some (.Eop .Ominf (.Econs e₁ (.Econs e₂ .Enil)))
  | _, _ => none

end SelectOp
end LCC
