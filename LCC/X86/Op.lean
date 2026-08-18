/-
  LCC — Lean C Compiler
  Port of CompCert `x86/Op.v`.
-/
import LCC.Common.Globalenvs

namespace LCC

open Typ

/-! ## Conditions, addressing modes, and operations -/

/-- `Op.condition`. -/
inductive Condition : Type where
  | Ccomp (c : Comparison)
  | Ccompu (c : Comparison)
  | Ccompimm (c : Comparison) (n : Int32)
  | Ccompuimm (c : Comparison) (n : Int32)
  | Ccompl (c : Comparison)
  | Ccomplu (c : Comparison)
  | Ccomplimm (c : Comparison) (n : Int64)
  | Ccompluimm (c : Comparison) (n : Int64)
  | Ccompf (c : Comparison)
  | Cnotcompf (c : Comparison)
  | Ccompfs (c : Comparison)
  | Cnotcompfs (c : Comparison)
  | Cmaskzero (n : Int32)
  | Cmasknotzero (n : Int32)
  deriving DecidableEq

/-- `Op.addressing`. -/
inductive Addressing : Type where
  | Aindexed (ofs : Int)
  | Aindexed2 (ofs : Int)
  | Ascaled (scale ofs : Int)
  | Aindexed2scaled (scale ofs : Int)
  | Aglobal (id : Ident) (ofs : Ptrofs)
  | Abased (id : Ident) (ofs : Ptrofs)
  | Abasedscaled (scale : Int) (id : Ident) (ofs : Ptrofs)
  | Ainstack (ofs : Ptrofs)
  deriving DecidableEq

/-- `Op.operation`. -/
inductive Operation : Type where
  | Omove
  | Ointconst (n : Int32)
  | Olongconst (n : Int64)
  | Ofloatconst (n : Float)
  | Osingleconst (n : Float32')
  | Oindirectsymbol (id : Ident)
  | Ocast8signed | Ocast8unsigned | Ocast16signed | Ocast16unsigned
  | Oneg | Osub | Omul | Omulimm (n : Int32) | Omulhs | Omulhu
  | Odiv | Odivu | Omod | Omodu
  | Oand | Oandimm (n : Int32) | Oor | Oorimm (n : Int32)
  | Oxor | Oxorimm (n : Int32) | Onot
  | Oshl | Oshlimm (n : Int32) | Oshr | Oshrimm (n : Int32)
  | Oshrximm (n : Int32) | Oshru | Oshruimm (n : Int32)
  | Ororimm (n : Int32) | Oshldimm (n : Int32)
  | Olea (a : Addressing)
  | Omakelong | Olowlong | Ohighlong | Ocast32signed | Ocast32unsigned
  | Onegl | Oaddlimm (n : Int64) | Osubl | Omull | Omullimm (n : Int64)
  | Omullhs | Omullhu | Odivl | Odivlu | Omodl | Omodlu
  | Oandl | Oandlimm (n : Int64) | Oorl | Oorlimm (n : Int64)
  | Oxorl | Oxorlimm (n : Int64) | Onotl
  | Oshll | Oshllimm (n : Int32) | Oshrl | Oshrlimm (n : Int32)
  | Oshrxlimm (n : Int32) | Oshrlu | Oshrluimm (n : Int32)
  | Ororlimm (n : Int32) | Oleal (a : Addressing)
  | Onegf | Oabsf | Oaddf | Osubf | Omulf | Odivf | Omaxf | Ominf
  | Onegfs | Oabsfs | Oaddfs | Osubfs | Omulfs | Odivfs
  | Osingleoffloat | Ofloatofsingle
  | Ointoffloat | Ofloatofint | Ointofsingle | Osingleofint
  | Olongoffloat | Ofloatoflong | Olongofsingle | Osingleoflong
  | Ocmp (cond : Condition)
  | Osel (cond : Condition) (ty : Typ)
  deriving DecidableEq

/-- `Op.eq_condition`. -/
def eq_condition (x y : Condition) : Decidable (x = y) := inferInstance

/-- `Op.eq_addressing`. -/
def eq_addressing (x y : Addressing) : Decidable (x = y) := inferInstance

/-- `Op.beq_operation`. -/
def beq_operation (x y : Operation) : Bool := decide (x = y)

/-- `Op.eq_operation`. -/
def eq_operation (x y : Operation) : Decidable (x = y) := inferInstance

/-! ## Floating-point maximum and minimum -/

def float_max (f₁ f₂ : Float) : Float :=
  match Float.compare f₁ f₂ with
  | some .gt => f₁
  | some .eq | some .lt | none => f₂

def maxf : Val → Val → Val
  | .Vfloat f₁, .Vfloat f₂ => .Vfloat (float_max f₁ f₂)
  | _, _ => .Vundef

def float_min (f₁ f₂ : Float) : Float :=
  match Float.compare f₁ f₂ with
  | some .lt => f₁
  | some .eq | some .gt | none => f₂

def minf : Val → Val → Val
  | .Vfloat f₁, .Vfloat f₂ => .Vfloat (float_min f₁ f₂)
  | _, _ => .Vundef

/-! ## Addressing-mode range checks -/

/-- `Op.offset_in_range`. -/
def offset_in_range (n : Int) : Bool :=
  decide (I32.min_signed ≤ n) && decide (n ≤ I32.max_signed)

def ptroffset_min : Int := -16777216
def ptroffset_max : Int := 16777215

/-- `Op.ptroffset_in_range`. -/
def ptroffset_in_range (n : Ptrofs) : Bool :=
  decide (ptroffset_min ≤ I64.signed n) &&
    decide (I64.signed n ≤ ptroffset_max)

/-- `Op.addressing_valid`. -/
def addressing_valid (a : Addressing) : Bool :=
  if Archi.ptr64 then
    match a with
    | .Aindexed n | .Aindexed2 n => offset_in_range n
    | .Ascaled _ ofs | .Aindexed2scaled _ ofs => offset_in_range ofs
    | .Aglobal _ ofs | .Abased _ ofs | .Abasedscaled _ _ ofs =>
        ptroffset_in_range ofs
    | .Ainstack ofs => offset_in_range (I64.signed ofs)
  else true

/-! ## Executable evaluation -/

/-- `Op.eval_condition`. -/
def eval_condition (cond : Condition) (vl : List Val) (m : Mem) : Option Bool :=
  match cond, vl with
  | .Ccomp c, [v₁, v₂] => Val.cmp_bool c v₁ v₂
  | .Ccompu c, [v₁, v₂] => Val.cmpu_bool (Mem.valid_pointer m) c v₁ v₂
  | .Ccompimm c n, [v₁] => Val.cmp_bool c v₁ (.Vint n)
  | .Ccompuimm c n, [v₁] => Val.cmpu_bool (Mem.valid_pointer m) c v₁ (.Vint n)
  | .Ccompl c, [v₁, v₂] => Val.cmpl_bool c v₁ v₂
  | .Ccomplu c, [v₁, v₂] => Val.cmplu_bool (Mem.valid_pointer m) c v₁ v₂
  | .Ccomplimm c n, [v₁] => Val.cmpl_bool c v₁ (.Vlong n)
  | .Ccompluimm c n, [v₁] => Val.cmplu_bool (Mem.valid_pointer m) c v₁ (.Vlong n)
  | .Ccompf c, [v₁, v₂] => Val.cmpf_bool c v₁ v₂
  | .Cnotcompf c, [v₁, v₂] => (Val.cmpf_bool c v₁ v₂).map (!·)
  | .Ccompfs c, [v₁, v₂] => Val.cmpfs_bool c v₁ v₂
  | .Cnotcompfs c, [v₁, v₂] => (Val.cmpfs_bool c v₁ v₂).map (!·)
  | .Cmaskzero n, [v₁] => Val.maskzero_bool v₁ n
  | .Cmasknotzero n, [v₁] => (Val.maskzero_bool v₁ n).map (!·)
  | _, _ => none

universe u

/-- `Op.eval_addressing32`. -/
def eval_addressing32 {F V : Type u} (ge : Genv.T F V) (sp : Val)
    (addr : Addressing) (vl : List Val) : Option Val :=
  match addr, vl with
  | .Aindexed n, [v₁] => some (Val.add v₁ (.Vint (I32.repr n)))
  | .Aindexed2 n, [v₁, v₂] =>
      some (Val.add (Val.add v₁ v₂) (.Vint (I32.repr n)))
  | .Ascaled sc ofs, [v₁] =>
      some (Val.add (Val.mul v₁ (.Vint (I32.repr sc))) (.Vint (I32.repr ofs)))
  | .Aindexed2scaled sc ofs, [v₁, v₂] =>
      some (Val.add v₁ (Val.add (Val.mul v₂ (.Vint (I32.repr sc)))
        (.Vint (I32.repr ofs))))
  | .Aglobal id ofs, [] =>
      if Archi.ptr64 then none else some (Genv.symbol_address ge id ofs)
  | .Abased id ofs, [v₁] =>
      if Archi.ptr64 then none else some (Val.add (Genv.symbol_address ge id ofs) v₁)
  | .Abasedscaled sc id ofs, [v₁] =>
      if Archi.ptr64 then none else
        some (Val.add (Genv.symbol_address ge id ofs) (Val.mul v₁ (.Vint (I32.repr sc))))
  | .Ainstack ofs, [] =>
      if Archi.ptr64 then none else some (Val.offset_ptr sp ofs)
  | _, _ => none

/-- `Op.eval_addressing64`. -/
def eval_addressing64 {F V : Type u} (ge : Genv.T F V) (sp : Val)
    (addr : Addressing) (vl : List Val) : Option Val :=
  match addr, vl with
  | .Aindexed n, [v₁] => some (Val.addl v₁ (.Vlong (I64.repr n)))
  | .Aindexed2 n, [v₁, v₂] =>
      some (Val.addl (Val.addl v₁ v₂) (.Vlong (I64.repr n)))
  | .Ascaled sc ofs, [v₁] =>
      some (Val.addl (Val.mull v₁ (.Vlong (I64.repr sc))) (.Vlong (I64.repr ofs)))
  | .Aindexed2scaled sc ofs, [v₁, v₂] =>
      some (Val.addl v₁ (Val.addl (Val.mull v₂ (.Vlong (I64.repr sc)))
        (.Vlong (I64.repr ofs))))
  | .Aglobal id ofs, [] =>
      if Archi.ptr64 then some (Genv.symbol_address ge id ofs) else none
  | .Ainstack ofs, [] =>
      if Archi.ptr64 then some (Val.offset_ptr sp ofs) else none
  | _, _ => none

/-- `Op.eval_addressing`. -/
def eval_addressing {F V : Type u} (ge : Genv.T F V) (sp : Val)
    (addr : Addressing) (vl : List Val) : Option Val :=
  if Archi.ptr64 then eval_addressing64 ge sp addr vl
  else eval_addressing32 ge sp addr vl

/-- `Op.eval_operation`. -/
def eval_operation {F V : Type u} (ge : Genv.T F V) (sp : Val)
    (op : Operation) (vl : List Val) (m : Mem) : Option Val :=
  match op, vl with
  | .Omove, [v₁] => some v₁
  | .Ointconst n, [] => some (.Vint n)
  | .Olongconst n, [] => some (.Vlong n)
  | .Ofloatconst n, [] => some (.Vfloat n)
  | .Osingleconst n, [] => some (.Vsingle n)
  | .Oindirectsymbol id, [] => some (Genv.symbol_address ge id POfs.zero)
  | .Ocast8signed, [v₁] => some (Val.sign_ext 8 v₁)
  | .Ocast8unsigned, [v₁] => some (Val.zero_ext 8 v₁)
  | .Ocast16signed, [v₁] => some (Val.sign_ext 16 v₁)
  | .Ocast16unsigned, [v₁] => some (Val.zero_ext 16 v₁)
  | .Oneg, [v₁] => some (Val.neg v₁)
  | .Osub, [v₁, v₂] => some (Val.sub v₁ v₂)
  | .Omul, [v₁, v₂] => some (Val.mul v₁ v₂)
  | .Omulimm n, [v₁] => some (Val.mul v₁ (.Vint n))
  | .Omulhs, [v₁, v₂] => some (Val.mulhs v₁ v₂)
  | .Omulhu, [v₁, v₂] => some (Val.mulhu v₁ v₂)
  | .Odiv, [v₁, v₂] => Val.divs v₁ v₂
  | .Odivu, [v₁, v₂] => Val.divu v₁ v₂
  | .Omod, [v₁, v₂] => Val.mods v₁ v₂
  | .Omodu, [v₁, v₂] => Val.modu v₁ v₂
  | .Oand, [v₁, v₂] => some (Val.and v₁ v₂)
  | .Oandimm n, [v₁] => some (Val.and v₁ (.Vint n))
  | .Oor, [v₁, v₂] => some (Val.or v₁ v₂)
  | .Oorimm n, [v₁] => some (Val.or v₁ (.Vint n))
  | .Oxor, [v₁, v₂] => some (Val.xor v₁ v₂)
  | .Oxorimm n, [v₁] => some (Val.xor v₁ (.Vint n))
  | .Onot, [v₁] => some (Val.notint v₁)
  | .Oshl, [v₁, v₂] => some (Val.shl v₁ v₂)
  | .Oshlimm n, [v₁] => some (Val.shl v₁ (.Vint n))
  | .Oshr, [v₁, v₂] => some (Val.shr v₁ v₂)
  | .Oshrimm n, [v₁] => some (Val.shr v₁ (.Vint n))
  | .Oshrximm n, [v₁] => Val.shrx v₁ (.Vint n)
  | .Oshru, [v₁, v₂] => some (Val.shru v₁ v₂)
  | .Oshruimm n, [v₁] => some (Val.shru v₁ (.Vint n))
  | .Ororimm n, [v₁] => some (Val.ror v₁ (.Vint n))
  | .Oshldimm n, [v₁, v₂] =>
      some (Val.or (Val.shl v₁ (.Vint n))
        (Val.shru v₂ (.Vint (I32.sub I32.iwordsize n))))
  | .Olea addr, _ => eval_addressing32 ge sp addr vl
  | .Omakelong, [v₁, v₂] => some (Val.longofwords v₁ v₂)
  | .Olowlong, [v₁] => some (Val.loword v₁)
  | .Ohighlong, [v₁] => some (Val.hiword v₁)
  | .Ocast32signed, [v₁] => some (Val.longofint v₁)
  | .Ocast32unsigned, [v₁] => some (Val.longofintu v₁)
  | .Onegl, [v₁] => some (Val.negl v₁)
  | .Oaddlimm n, [v₁] => some (Val.addl v₁ (.Vlong n))
  | .Osubl, [v₁, v₂] => some (Val.subl v₁ v₂)
  | .Omull, [v₁, v₂] => some (Val.mull v₁ v₂)
  | .Omullimm n, [v₁] => some (Val.mull v₁ (.Vlong n))
  | .Omullhs, [v₁, v₂] => some (Val.mullhs v₁ v₂)
  | .Omullhu, [v₁, v₂] => some (Val.mullhu v₁ v₂)
  | .Odivl, [v₁, v₂] => Val.divls v₁ v₂
  | .Odivlu, [v₁, v₂] => Val.divlu v₁ v₂
  | .Omodl, [v₁, v₂] => Val.modls v₁ v₂
  | .Omodlu, [v₁, v₂] => Val.modlu v₁ v₂
  | .Oandl, [v₁, v₂] => some (Val.andl v₁ v₂)
  | .Oandlimm n, [v₁] => some (Val.andl v₁ (.Vlong n))
  | .Oorl, [v₁, v₂] => some (Val.orl v₁ v₂)
  | .Oorlimm n, [v₁] => some (Val.orl v₁ (.Vlong n))
  | .Oxorl, [v₁, v₂] => some (Val.xorl v₁ v₂)
  | .Oxorlimm n, [v₁] => some (Val.xorl v₁ (.Vlong n))
  | .Onotl, [v₁] => some (Val.notl v₁)
  | .Oshll, [v₁, v₂] => some (Val.shll v₁ v₂)
  | .Oshllimm n, [v₁] => some (Val.shll v₁ (.Vint n))
  | .Oshrl, [v₁, v₂] => some (Val.shrl v₁ v₂)
  | .Oshrlimm n, [v₁] => some (Val.shrl v₁ (.Vint n))
  | .Oshrxlimm n, [v₁] => Val.shrxl v₁ (.Vint n)
  | .Oshrlu, [v₁, v₂] => some (Val.shrlu v₁ v₂)
  | .Oshrluimm n, [v₁] => some (Val.shrlu v₁ (.Vint n))
  | .Ororlimm n, [v₁] => some (Val.rorl v₁ (.Vint n))
  | .Oleal addr, _ => eval_addressing64 ge sp addr vl
  | .Onegf, [v₁] => some (Val.negf v₁)
  | .Oabsf, [v₁] => some (Val.absf v₁)
  | .Oaddf, [v₁, v₂] => some (Val.addf v₁ v₂)
  | .Osubf, [v₁, v₂] => some (Val.subf v₁ v₂)
  | .Omulf, [v₁, v₂] => some (Val.mulf v₁ v₂)
  | .Odivf, [v₁, v₂] => some (Val.divf v₁ v₂)
  | .Omaxf, [v₁, v₂] => some (maxf v₁ v₂)
  | .Ominf, [v₁, v₂] => some (minf v₁ v₂)
  | .Onegfs, [v₁] => some (Val.negfs v₁)
  | .Oabsfs, [v₁] => some (Val.absfs v₁)
  | .Oaddfs, [v₁, v₂] => some (Val.addfs v₁ v₂)
  | .Osubfs, [v₁, v₂] => some (Val.subfs v₁ v₂)
  | .Omulfs, [v₁, v₂] => some (Val.mulfs v₁ v₂)
  | .Odivfs, [v₁, v₂] => some (Val.divfs v₁ v₂)
  | .Osingleoffloat, [v₁] => some (Val.singleoffloat v₁)
  | .Ofloatofsingle, [v₁] => some (Val.floatofsingle v₁)
  | .Ointoffloat, [v₁] => Val.intoffloat v₁
  | .Ofloatofint, [v₁] => Val.floatofint v₁
  | .Ointofsingle, [v₁] => Val.intofsingle v₁
  | .Osingleofint, [v₁] => Val.singleofint v₁
  | .Olongoffloat, [v₁] => Val.longoffloat v₁
  | .Ofloatoflong, [v₁] => Val.floatoflong v₁
  | .Olongofsingle, [v₁] => Val.longofsingle v₁
  | .Osingleoflong, [v₁] => Val.singleoflong v₁
  | .Ocmp c, _ => some (Val.of_optbool (eval_condition c vl m))
  | .Osel c ty, v₁ :: v₂ :: args =>
      some (Val.select (eval_condition c args m) v₁ v₂ ty)
  | _, _ => none

/-! ## Static typing -/

/-- `Op.type_of_condition`. -/
def type_of_condition : Condition → List Typ
  | .Ccomp _ | .Ccompu _ => [Tint, Tint]
  | .Ccompimm _ _ | .Ccompuimm _ _ => [Tint]
  | .Ccompl _ | .Ccomplu _ => [Tlong, Tlong]
  | .Ccomplimm _ _ | .Ccompluimm _ _ => [Tlong]
  | .Ccompf _ | .Cnotcompf _ => [Tfloat, Tfloat]
  | .Ccompfs _ | .Cnotcompfs _ => [Tsingle, Tsingle]
  | .Cmaskzero _ | .Cmasknotzero _ => [Tint]

/-- `Op.type_of_addressing_gen`. -/
def type_of_addressing_gen (tyA : Typ) : Addressing → List Typ
  | .Aindexed _ | .Ascaled _ _ | .Abased _ _ | .Abasedscaled _ _ _ => [tyA]
  | .Aindexed2 _ | .Aindexed2scaled _ _ => [tyA, tyA]
  | .Aglobal _ _ | .Ainstack _ => []

def type_of_addressing : Addressing → List Typ := type_of_addressing_gen Tptr
def type_of_addressing32 : Addressing → List Typ := type_of_addressing_gen Tint
def type_of_addressing64 : Addressing → List Typ := type_of_addressing_gen Tlong

/-- `Op.type_of_operation`. -/
def type_of_operation : Operation → List Typ × Typ
  | .Omove => ([], Tint)
  | .Ointconst _ => ([], Tint)
  | .Olongconst _ => ([], Tlong)
  | .Ofloatconst _ => ([], Tfloat)
  | .Osingleconst _ => ([], Tsingle)
  | .Oindirectsymbol _ => ([], Tptr)
  | .Ocast8signed | .Ocast8unsigned | .Ocast16signed | .Ocast16unsigned
  | .Oneg | .Omulimm _ | .Oandimm _ | .Oorimm _ | .Oxorimm _ | .Onot
  | .Oshlimm _ | .Oshrimm _ | .Oshrximm _ | .Oshruimm _ | .Ororimm _ =>
      ([Tint], Tint)
  | .Osub | .Omul | .Omulhs | .Omulhu | .Odiv | .Odivu | .Omod | .Omodu
  | .Oand | .Oor | .Oxor | .Oshl | .Oshr | .Oshru | .Oshldimm _ =>
      ([Tint, Tint], Tint)
  | .Olea addr => (type_of_addressing32 addr, Tint)
  | .Omakelong => ([Tint, Tint], Tlong)
  | .Olowlong | .Ohighlong => ([Tlong], Tint)
  | .Ocast32signed | .Ocast32unsigned => ([Tint], Tlong)
  | .Onegl | .Oaddlimm _ | .Omullimm _ | .Oandlimm _ | .Oorlimm _
  | .Oxorlimm _ | .Onotl | .Oshllimm _ | .Oshrlimm _ | .Oshrxlimm _
  | .Oshrluimm _ | .Ororlimm _ => ([Tlong], Tlong)
  | .Osubl | .Omull | .Omullhs | .Omullhu | .Odivl | .Odivlu | .Omodl
  | .Omodlu | .Oandl | .Oorl | .Oxorl => ([Tlong, Tlong], Tlong)
  | .Oshll | .Oshrl | .Oshrlu => ([Tlong, Tint], Tlong)
  | .Oleal addr => (type_of_addressing64 addr, Tlong)
  | .Onegf | .Oabsf => ([Tfloat], Tfloat)
  | .Oaddf | .Osubf | .Omulf | .Odivf | .Omaxf | .Ominf =>
      ([Tfloat, Tfloat], Tfloat)
  | .Onegfs | .Oabsfs => ([Tsingle], Tsingle)
  | .Oaddfs | .Osubfs | .Omulfs | .Odivfs => ([Tsingle, Tsingle], Tsingle)
  | .Osingleoffloat => ([Tfloat], Tsingle)
  | .Ofloatofsingle => ([Tsingle], Tfloat)
  | .Ointoffloat => ([Tfloat], Tint)
  | .Ofloatofint => ([Tint], Tfloat)
  | .Ointofsingle => ([Tsingle], Tint)
  | .Osingleofint => ([Tint], Tsingle)
  | .Olongoffloat => ([Tfloat], Tlong)
  | .Ofloatoflong => ([Tlong], Tfloat)
  | .Olongofsingle => ([Tsingle], Tlong)
  | .Osingleoflong => ([Tlong], Tsingle)
  | .Ocmp c => (type_of_condition c, Tint)
  | .Osel c ty => (ty :: ty :: type_of_condition c, ty)

/-! ## Basic evaluation and typing laws -/

theorem eval_addressing_Aglobal {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (id : Ident) (ofs : Ptrofs) :
    eval_addressing ge sp (.Aglobal id ofs) [] =
      some (Genv.symbol_address ge id ofs) := by
  simp [eval_addressing, eval_addressing64, Archi.ptr64]

theorem eval_addressing_Ainstack {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (ofs : Ptrofs) :
    eval_addressing ge sp (.Ainstack ofs) [] = some (Val.offset_ptr sp ofs) := by
  simp [eval_addressing, eval_addressing64, Archi.ptr64]

theorem eval_addressing_Ainstack_inv {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (ofs : Ptrofs) (vl : List Val) (v : Val)
    (h : eval_addressing ge sp (.Ainstack ofs) vl = some v) :
    vl = [] ∧ v = Val.offset_ptr sp ofs := by
  cases vl with
  | nil =>
    simp [eval_addressing, eval_addressing64, Archi.ptr64] at h
    exact ⟨rfl, h.symm⟩
  | cons v vl => simp [eval_addressing, eval_addressing64, Archi.ptr64] at h

private theorem type_add (v₁ v₂ : Val) : Val.has_type (Val.add v₁ v₂) Tint := by
  cases v₁ <;> cases v₂ <;> simp [Val.add, Val.has_type, Archi.ptr64]

private theorem type_addl (v₁ v₂ : Val) : Val.has_type (Val.addl v₁ v₂) Tlong := by
  cases v₁ <;> cases v₂ <;> simp [Val.addl, Val.has_type, Archi.ptr64]

private theorem type_symbol_address {F V : Type u} (ge : Genv.T F V)
    (id : Ident) (ofs : Ptrofs) :
    Val.has_type (Genv.symbol_address ge id ofs) Tlong := by
  simp only [Genv.symbol_address]
  split <;> simp [Val.has_type, Archi.ptr64]

private theorem type_offset_ptr (sp : Val) (ofs : Ptrofs) :
    Val.has_type (Val.offset_ptr sp ofs) Tlong := by
  cases sp <;> simp [Val.offset_ptr, Val.has_type, Archi.ptr64]

/-- `Op.type_of_addressing64_sound`. -/
theorem type_of_addressing64_sound {F V : Type u} (ge : Genv.T F V)
    (addr : Addressing) (vl : List Val) (sp v : Val)
    (h : eval_addressing64 ge sp addr vl = some v) : Val.has_type v Tlong := by
  simp only [eval_addressing64] at h
  split at h <;> try contradiction
  all_goals cases h
  all_goals first
    | exact type_addl _ _
    | exact type_symbol_address _ _ _
    | exact type_offset_ptr _ _

/-- `Op.type_of_addressing32_sound`. -/
theorem type_of_addressing32_sound {F V : Type u} (ge : Genv.T F V)
    (addr : Addressing) (vl : List Val) (sp v : Val)
    (h : eval_addressing32 ge sp addr vl = some v) : Val.has_type v Tint := by
  simp only [eval_addressing32] at h
  split at h <;> try contradiction
  all_goals simp at h
  all_goals cases h
  all_goals exact type_add _ _

/-- `Op.type_of_addressing_sound`. -/
theorem type_of_addressing_sound {F V : Type u} (ge : Genv.T F V)
    (addr : Addressing) (vl : List Val) (sp v : Val)
    (h : eval_addressing ge sp addr vl = some v) : Val.has_type v Tptr := by
  simpa [eval_addressing, Tptr, Archi.ptr64] using
    (type_of_addressing64_sound ge addr vl sp v h)

/-! ## Operation result typing -/

private def evalUnaryList (f : Val → Val) : List Val → Option Val
  | [v] => some (f v)
  | _ => none

private theorem evalUnaryList_type (f : Val → Val) (ty : Typ)
    (hf : ∀ v, Val.has_type (f v) ty) (vl : List Val) (v : Val)
    (h : evalUnaryList f vl = some v) : Val.has_type v ty := by
  simp only [evalUnaryList] at h
  split at h <;> try contradiction
  cases h
  exact hf _

private def evalBinaryList (f : Val → Val → Val) : List Val → Option Val
  | [v₁, v₂] => some (f v₁ v₂)
  | _ => none

private theorem evalBinaryList_type (f : Val → Val → Val) (ty : Typ)
    (hf : ∀ v₁ v₂, Val.has_type (f v₁ v₂) ty)
    (vl : List Val) (v : Val) (h : evalBinaryList f vl = some v) :
    Val.has_type v ty := by
  simp only [evalBinaryList] at h
  split at h <;> try contradiction
  cases h
  exact hf _ _

private def evalPartialUnaryList (f : Val → Option Val) :
    List Val → Option Val
  | [v] => f v
  | _ => none

private theorem evalPartialUnaryList_type (f : Val → Option Val) (ty : Typ)
    (hf : ∀ v₁ v, f v₁ = some v → Val.has_type v ty)
    (vl : List Val) (v : Val) (h : evalPartialUnaryList f vl = some v) :
    Val.has_type v ty := by
  simp only [evalPartialUnaryList] at h
  split at h <;> try contradiction
  exact hf _ _ h

private def evalPartialBinaryList (f : Val → Val → Option Val) :
    List Val → Option Val
  | [v₁, v₂] => f v₁ v₂
  | _ => none

private theorem evalPartialBinaryList_type (f : Val → Val → Option Val)
    (ty : Typ)
    (hf : ∀ v₁ v₂ v, f v₁ v₂ = some v → Val.has_type v ty)
    (vl : List Val) (v : Val) (h : evalPartialBinaryList f vl = some v) :
    Val.has_type v ty := by
  simp only [evalPartialBinaryList] at h
  split at h <;> try contradiction
  exact hf _ _ _ h

private def evalNullaryList (v : Val) : List Val → Option Val
  | [] => some v
  | _ => none

private theorem evalNullaryList_type (v : Val) (ty : Typ)
    (hv : Val.has_type v ty) (vl : List Val) (r : Val)
    (h : evalNullaryList v vl = some r) : Val.has_type r ty := by
  simp only [evalNullaryList] at h
  split at h <;> try contradiction
  cases h
  exact hv

private theorem type_ite_int (b : Bool) (n : Int32) :
    Val.has_type (if b then .Vint n else .Vundef) Tint := by
  cases b <;> trivial

private inductive IntUnary where
  | sign8 | zero8 | sign16 | zero16 | neg
  | mulImm (n : Int32) | andImm (n : Int32) | orImm (n : Int32)
  | xorImm (n : Int32) | not | shlImm (n : Int32) | shrImm (n : Int32)
  | shruImm (n : Int32) | rorImm (n : Int32)

private def IntUnary.operation : IntUnary → Operation
  | .sign8 => .Ocast8signed
  | .zero8 => .Ocast8unsigned
  | .sign16 => .Ocast16signed
  | .zero16 => .Ocast16unsigned
  | .neg => .Oneg
  | .mulImm n => .Omulimm n
  | .andImm n => .Oandimm n
  | .orImm n => .Oorimm n
  | .xorImm n => .Oxorimm n
  | .not => .Onot
  | .shlImm n => .Oshlimm n
  | .shrImm n => .Oshrimm n
  | .shruImm n => .Oshruimm n
  | .rorImm n => .Ororimm n

private def IntUnary.eval : IntUnary → Val → Val
  | .sign8, v => Val.sign_ext 8 v
  | .zero8, v => Val.zero_ext 8 v
  | .sign16, v => Val.sign_ext 16 v
  | .zero16, v => Val.zero_ext 16 v
  | .neg, v => Val.neg v
  | .mulImm n, v => Val.mul v (.Vint n)
  | .andImm n, v => Val.and v (.Vint n)
  | .orImm n, v => Val.or v (.Vint n)
  | .xorImm n, v => Val.xor v (.Vint n)
  | .not, v => Val.notint v
  | .shlImm n, v => Val.shl v (.Vint n)
  | .shrImm n, v => Val.shr v (.Vint n)
  | .shruImm n, v => Val.shru v (.Vint n)
  | .rorImm n, v => Val.ror v (.Vint n)

private theorem IntUnary.eval_type (op : IntUnary) (v : Val) :
    Val.has_type (op.eval v) Tint := by
  cases op <;> cases v <;>
    simp [IntUnary.eval, Val.sign_ext, Val.zero_ext, Val.neg, Val.mul,
      Val.and, Val.or, Val.xor, Val.notint, Val.shl, Val.shr, Val.shru,
      Val.ror, Val.has_type]
  all_goals simpa [Val.has_type, Archi.ptr64] using (type_ite_int _ _)

private theorem IntUnary.eval_operation_eq {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : IntUnary) (vl : List Val) (m : Mem) :
    eval_operation ge sp op.operation vl m = evalUnaryList op.eval vl := by
  cases op <;> cases vl with
  | nil => rfl
  | cons v tail => cases tail <;> rfl

private theorem IntUnary.sound {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : IntUnary) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp op.operation vl m = some v) :
    Val.has_type v Tint := by
  rw [IntUnary.eval_operation_eq] at h
  exact evalUnaryList_type op.eval Tint op.eval_type vl v h

private theorem type_int_or (v₁ v₂ : Val) :
    Val.has_type (Val.or v₁ v₂) Tint := by
  cases v₁ <;> cases v₂ <;> trivial

private inductive IntBinary where
  | sub | mul | mulhs | mulhu | and | or | xor | shl | shr | shru
  | shld (n : Int32)

private def IntBinary.operation : IntBinary → Operation
  | .sub => .Osub
  | .mul => .Omul
  | .mulhs => .Omulhs
  | .mulhu => .Omulhu
  | .and => .Oand
  | .or => .Oor
  | .xor => .Oxor
  | .shl => .Oshl
  | .shr => .Oshr
  | .shru => .Oshru
  | .shld n => .Oshldimm n

private def IntBinary.eval : IntBinary → Val → Val → Val
  | .sub, v₁, v₂ => Val.sub v₁ v₂
  | .mul, v₁, v₂ => Val.mul v₁ v₂
  | .mulhs, v₁, v₂ => Val.mulhs v₁ v₂
  | .mulhu, v₁, v₂ => Val.mulhu v₁ v₂
  | .and, v₁, v₂ => Val.and v₁ v₂
  | .or, v₁, v₂ => Val.or v₁ v₂
  | .xor, v₁, v₂ => Val.xor v₁ v₂
  | .shl, v₁, v₂ => Val.shl v₁ v₂
  | .shr, v₁, v₂ => Val.shr v₁ v₂
  | .shru, v₁, v₂ => Val.shru v₁ v₂
  | .shld n, v₁, v₂ =>
      Val.or (Val.shl v₁ (.Vint n))
        (Val.shru v₂ (.Vint (I32.sub I32.iwordsize n)))

private theorem IntBinary.eval_type (op : IntBinary) (v₁ v₂ : Val) :
    Val.has_type (op.eval v₁ v₂) Tint := by
  cases op <;> cases v₁ <;> cases v₂ <;>
    simp [IntBinary.eval, Val.sub, Val.mul, Val.mulhs, Val.mulhu, Val.and,
      Val.or, Val.xor, Val.shl, Val.shr, Val.shru, Val.has_type,
      Archi.ptr64]
  all_goals first
    | simpa [Val.has_type, Archi.ptr64] using (type_ite_int _ _)
    | simpa [Val.has_type, Val.or, Archi.ptr64] using (type_int_or _ _)

private theorem IntBinary.eval_operation_eq {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : IntBinary) (vl : List Val) (m : Mem) :
    eval_operation ge sp op.operation vl m = evalBinaryList op.eval vl := by
  cases op <;> cases vl with
  | nil => rfl
  | cons v₁ tail =>
      cases tail with
      | nil => rfl
      | cons v₂ rest => cases rest <;> rfl

private theorem IntBinary.sound {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : IntBinary) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp op.operation vl m = some v) :
    Val.has_type v Tint := by
  rw [IntBinary.eval_operation_eq] at h
  exact evalBinaryList_type op.eval Tint op.eval_type vl v h

private inductive IntPartial where
  | divs | divu | mods | modu

private def IntPartial.operation : IntPartial → Operation
  | .divs => .Odiv
  | .divu => .Odivu
  | .mods => .Omod
  | .modu => .Omodu

private def IntPartial.eval : IntPartial → Val → Val → Option Val
  | .divs, v₁, v₂ => Val.divs v₁ v₂
  | .divu, v₁, v₂ => Val.divu v₁ v₂
  | .mods, v₁, v₂ => Val.mods v₁ v₂
  | .modu, v₁, v₂ => Val.modu v₁ v₂

private theorem IntPartial.eval_type (op : IntPartial) (v₁ v₂ v : Val)
    (h : op.eval v₁ v₂ = some v) : Val.has_type v Tint := by
  cases op <;> cases v₁ <;> cases v₂ <;>
    simp [IntPartial.eval, Val.divs, Val.divu, Val.mods, Val.modu] at h
  all_goals rcases h with ⟨_, rfl⟩
  all_goals trivial

private theorem IntPartial.eval_operation_eq {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : IntPartial) (vl : List Val) (m : Mem) :
    eval_operation ge sp op.operation vl m =
      evalPartialBinaryList op.eval vl := by
  cases op <;> cases vl with
  | nil => rfl
  | cons v₁ tail =>
      cases tail with
      | nil => rfl
      | cons v₂ rest => cases rest <;> rfl

private theorem IntPartial.sound {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : IntPartial) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp op.operation vl m = some v) :
    Val.has_type v Tint := by
  rw [IntPartial.eval_operation_eq] at h
  exact evalPartialBinaryList_type op.eval Tint op.eval_type vl v h

private theorem type_shrx (n : Int32) (v₁ v : Val)
    (h : Val.shrx v₁ (.Vint n) = some v) : Val.has_type v Tint := by
  cases v₁ <;> simp [Val.shrx] at h
  rcases h with ⟨_, rfl⟩
  trivial

private theorem sound_shrx {F V : Type u} (ge : Genv.T F V) (sp : Val)
    (n : Int32) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp (.Oshrximm n) vl m = some v) :
    Val.has_type v Tint := by
  have heq : eval_operation ge sp (.Oshrximm n) vl m =
      evalPartialUnaryList (fun v => Val.shrx v (.Vint n)) vl := by
    cases vl with
    | nil => rfl
    | cons v tail => cases tail <;> rfl
  rw [heq] at h
  exact evalPartialUnaryList_type _ Tint (type_shrx n) vl v h

private inductive Nullary where
  | int (n : Int32) | long (n : Int64) | float (n : Float)
  | single (n : Float32') | symbol (id : Ident)

private def Nullary.operation : Nullary → Operation
  | .int n => .Ointconst n
  | .long n => .Olongconst n
  | .float n => .Ofloatconst n
  | .single n => .Osingleconst n
  | .symbol id => .Oindirectsymbol id

private def Nullary.outType : Nullary → Typ
  | .int _ => Tint
  | .long _ => Tlong
  | .float _ => Tfloat
  | .single _ => Tsingle
  | .symbol _ => Tptr

private def Nullary.result {F V : Type u} (ge : Genv.T F V) : Nullary → Val
  | .int n => .Vint n
  | .long n => .Vlong n
  | .float n => .Vfloat n
  | .single n => .Vsingle n
  | .symbol id => Genv.symbol_address ge id POfs.zero

private theorem Nullary.result_type {F V : Type u} (ge : Genv.T F V)
    (op : Nullary) : Val.has_type (op.result ge) op.outType := by
  cases op <;> try trivial
  simpa [Nullary.result, Nullary.outType, Tptr, Archi.ptr64] using
    (type_symbol_address ge _ POfs.zero)

private theorem Nullary.eval_operation_eq {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : Nullary) (vl : List Val) (m : Mem) :
    eval_operation ge sp op.operation vl m = evalNullaryList (op.result ge) vl := by
  cases op <;> cases vl <;> rfl

private theorem Nullary.sound {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : Nullary) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp op.operation vl m = some v) :
    Val.has_type v op.outType := by
  rw [Nullary.eval_operation_eq] at h
  exact evalNullaryList_type (op.result ge) op.outType (op.result_type ge) vl v h

private theorem sound_lea32 {F V : Type u} (ge : Genv.T F V) (sp : Val)
    (addr : Addressing) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp (.Olea addr) vl m = some v) :
    Val.has_type v Tint := by
  have heq : eval_operation ge sp (.Olea addr) vl m =
      eval_addressing32 ge sp addr vl := by cases vl <;> rfl
  rw [heq] at h
  exact type_of_addressing32_sound ge addr vl sp v h

private theorem sound_lea64 {F V : Type u} (ge : Genv.T F V) (sp : Val)
    (addr : Addressing) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp (.Oleal addr) vl m = some v) :
    Val.has_type v Tlong := by
  have heq : eval_operation ge sp (.Oleal addr) vl m =
      eval_addressing64 ge sp addr vl := by cases vl <;> rfl
  rw [heq] at h
  exact type_of_addressing64_sound ge addr vl sp v h

private theorem type_ite_long (b : Bool) (n : Int64) :
    Val.has_type (if b then .Vlong n else .Vundef) Tlong := by
  cases b <;> trivial

private theorem type_ite_long_prop (p : Prop) [Decidable p] (n : Int64) :
    Val.has_type (if p then .Vlong n else .Vundef) Tlong := by
  by_cases p <;> simp_all [Val.has_type]

private inductive LongUnary where
  | neg | addImm (n : Int64) | mulImm (n : Int64) | andImm (n : Int64)
  | orImm (n : Int64) | xorImm (n : Int64) | not
  | shlImm (n : Int32) | shrImm (n : Int32) | shruImm (n : Int32)
  | rorImm (n : Int32)

private def LongUnary.operation : LongUnary → Operation
  | .neg => .Onegl
  | .addImm n => .Oaddlimm n
  | .mulImm n => .Omullimm n
  | .andImm n => .Oandlimm n
  | .orImm n => .Oorlimm n
  | .xorImm n => .Oxorlimm n
  | .not => .Onotl
  | .shlImm n => .Oshllimm n
  | .shrImm n => .Oshrlimm n
  | .shruImm n => .Oshrluimm n
  | .rorImm n => .Ororlimm n

private def LongUnary.eval : LongUnary → Val → Val
  | .neg, v => Val.negl v
  | .addImm n, v => Val.addl v (.Vlong n)
  | .mulImm n, v => Val.mull v (.Vlong n)
  | .andImm n, v => Val.andl v (.Vlong n)
  | .orImm n, v => Val.orl v (.Vlong n)
  | .xorImm n, v => Val.xorl v (.Vlong n)
  | .not, v => Val.notl v
  | .shlImm n, v => Val.shll v (.Vint n)
  | .shrImm n, v => Val.shrl v (.Vint n)
  | .shruImm n, v => Val.shrlu v (.Vint n)
  | .rorImm n, v => Val.rorl v (.Vint n)

private theorem LongUnary.eval_type (op : LongUnary) (v : Val) :
    Val.has_type (op.eval v) Tlong := by
  cases op <;> cases v <;>
    simp [LongUnary.eval, Val.negl, Val.addl, Val.mull, Val.andl, Val.orl,
      Val.xorl, Val.notl, Val.shll, Val.shrl, Val.shrlu, Val.rorl,
      Val.has_type, Archi.ptr64]
  all_goals first
    | simpa [Val.has_type, Archi.ptr64] using (type_ite_long _ _)
    | simpa [Val.has_type, Archi.ptr64] using (type_ite_long_prop _ _)

private theorem LongUnary.eval_operation_eq {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : LongUnary) (vl : List Val) (m : Mem) :
    eval_operation ge sp op.operation vl m = evalUnaryList op.eval vl := by
  cases op <;> cases vl with
  | nil => rfl
  | cons v tail => cases tail <;> rfl

private theorem LongUnary.sound {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : LongUnary) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp op.operation vl m = some v) :
    Val.has_type v Tlong := by
  rw [LongUnary.eval_operation_eq] at h
  exact evalUnaryList_type op.eval Tlong op.eval_type vl v h

private inductive LongBinary where
  | sub | mul | mulhs | mulhu | and | or | xor

private def LongBinary.operation : LongBinary → Operation
  | .sub => .Osubl
  | .mul => .Omull
  | .mulhs => .Omullhs
  | .mulhu => .Omullhu
  | .and => .Oandl
  | .or => .Oorl
  | .xor => .Oxorl

private def LongBinary.eval : LongBinary → Val → Val → Val
  | .sub, v₁, v₂ => Val.subl v₁ v₂
  | .mul, v₁, v₂ => Val.mull v₁ v₂
  | .mulhs, v₁, v₂ => Val.mullhs v₁ v₂
  | .mulhu, v₁, v₂ => Val.mullhu v₁ v₂
  | .and, v₁, v₂ => Val.andl v₁ v₂
  | .or, v₁, v₂ => Val.orl v₁ v₂
  | .xor, v₁, v₂ => Val.xorl v₁ v₂

private theorem LongBinary.eval_type (op : LongBinary) (v₁ v₂ : Val) :
    Val.has_type (op.eval v₁ v₂) Tlong := by
  cases op <;> cases v₁ <;> cases v₂ <;>
    simp [LongBinary.eval, Val.subl, Val.mull, Val.mullhs, Val.mullhu,
      Val.andl, Val.orl, Val.xorl, Val.has_type, Archi.ptr64]
  all_goals first
    | simpa [Val.has_type, Archi.ptr64] using (type_ite_long _ _)
    | simpa [Val.has_type, Archi.ptr64] using (type_ite_long_prop _ _)

private theorem LongBinary.eval_operation_eq {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : LongBinary) (vl : List Val) (m : Mem) :
    eval_operation ge sp op.operation vl m = evalBinaryList op.eval vl := by
  cases op <;> cases vl with
  | nil => rfl
  | cons v₁ tail =>
      cases tail with
      | nil => rfl
      | cons v₂ rest => cases rest <;> rfl

private theorem LongBinary.sound {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : LongBinary) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp op.operation vl m = some v) :
    Val.has_type v Tlong := by
  rw [LongBinary.eval_operation_eq] at h
  exact evalBinaryList_type op.eval Tlong op.eval_type vl v h

private inductive LongPartial where
  | divs | divu | mods | modu

private def LongPartial.operation : LongPartial → Operation
  | .divs => .Odivl
  | .divu => .Odivlu
  | .mods => .Omodl
  | .modu => .Omodlu

private def LongPartial.eval : LongPartial → Val → Val → Option Val
  | .divs, v₁, v₂ => Val.divls v₁ v₂
  | .divu, v₁, v₂ => Val.divlu v₁ v₂
  | .mods, v₁, v₂ => Val.modls v₁ v₂
  | .modu, v₁, v₂ => Val.modlu v₁ v₂

private theorem LongPartial.eval_type (op : LongPartial) (v₁ v₂ v : Val)
    (h : op.eval v₁ v₂ = some v) : Val.has_type v Tlong := by
  cases op <;> cases v₁ <;> cases v₂ <;>
    simp [LongPartial.eval, Val.divls, Val.divlu, Val.modls, Val.modlu] at h
  all_goals rcases h with ⟨_, rfl⟩
  all_goals trivial

private theorem LongPartial.eval_operation_eq {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : LongPartial) (vl : List Val) (m : Mem) :
    eval_operation ge sp op.operation vl m =
      evalPartialBinaryList op.eval vl := by
  cases op <;> cases vl with
  | nil => rfl
  | cons v₁ tail =>
      cases tail with
      | nil => rfl
      | cons v₂ rest => cases rest <;> rfl

private theorem LongPartial.sound {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : LongPartial) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp op.operation vl m = some v) :
    Val.has_type v Tlong := by
  rw [LongPartial.eval_operation_eq] at h
  exact evalPartialBinaryList_type op.eval Tlong op.eval_type vl v h

private inductive LongShift where
  | shl | shr | shru

private def LongShift.operation : LongShift → Operation
  | .shl => .Oshll
  | .shr => .Oshrl
  | .shru => .Oshrlu

private def LongShift.eval : LongShift → Val → Val → Val
  | .shl, v₁, v₂ => Val.shll v₁ v₂
  | .shr, v₁, v₂ => Val.shrl v₁ v₂
  | .shru, v₁, v₂ => Val.shrlu v₁ v₂

private theorem LongShift.eval_type (op : LongShift) (v₁ v₂ : Val) :
    Val.has_type (op.eval v₁ v₂) Tlong := by
  cases op <;> cases v₁ <;> cases v₂ <;>
    simp [LongShift.eval, Val.shll, Val.shrl, Val.shrlu, Val.has_type]
  all_goals simpa [Val.has_type, Archi.ptr64] using (type_ite_long _ _)

private theorem LongShift.eval_operation_eq {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : LongShift) (vl : List Val) (m : Mem) :
    eval_operation ge sp op.operation vl m = evalBinaryList op.eval vl := by
  cases op <;> cases vl with
  | nil => rfl
  | cons v₁ tail =>
      cases tail with
      | nil => rfl
      | cons v₂ rest => cases rest <;> rfl

private theorem LongShift.sound {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : LongShift) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp op.operation vl m = some v) :
    Val.has_type v Tlong := by
  rw [LongShift.eval_operation_eq] at h
  exact evalBinaryList_type op.eval Tlong op.eval_type vl v h

private theorem type_shrxl (n : Int32) (v₁ v : Val)
    (h : Val.shrxl v₁ (.Vint n) = some v) : Val.has_type v Tlong := by
  cases v₁ <;> simp [Val.shrxl] at h
  rcases h with ⟨_, rfl⟩
  trivial

private theorem sound_shrxl {F V : Type u} (ge : Genv.T F V) (sp : Val)
    (n : Int32) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp (.Oshrxlimm n) vl m = some v) :
    Val.has_type v Tlong := by
  have heq : eval_operation ge sp (.Oshrxlimm n) vl m =
      evalPartialUnaryList (fun v => Val.shrxl v (.Vint n)) vl := by
    cases vl with
    | nil => rfl
    | cons v tail => cases tail <;> rfl
  rw [heq] at h
  exact evalPartialUnaryList_type _ Tlong (type_shrxl n) vl v h

private theorem type_longofwords (v₁ v₂ : Val) :
    Val.has_type (Val.longofwords v₁ v₂) Tlong := by
  cases v₁ <;> cases v₂ <;> trivial

private theorem sound_makelong {F V : Type u} (ge : Genv.T F V) (sp : Val)
    (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp .Omakelong vl m = some v) :
    Val.has_type v Tlong := by
  have heq : eval_operation ge sp .Omakelong vl m =
      evalBinaryList Val.longofwords vl := by
    cases vl with
    | nil => rfl
    | cons v₁ tail =>
        cases tail with
        | nil => rfl
        | cons v₂ rest => cases rest <;> rfl
  rw [heq] at h
  exact evalBinaryList_type Val.longofwords Tlong type_longofwords vl v h

private inductive WordUnary where
  | low | high | signed | unsigned

private def WordUnary.operation : WordUnary → Operation
  | .low => .Olowlong
  | .high => .Ohighlong
  | .signed => .Ocast32signed
  | .unsigned => .Ocast32unsigned

private def WordUnary.outType : WordUnary → Typ
  | .low | .high => Tint
  | .signed | .unsigned => Tlong

private def WordUnary.eval : WordUnary → Val → Val
  | .low, v => Val.loword v
  | .high, v => Val.hiword v
  | .signed, v => Val.longofint v
  | .unsigned, v => Val.longofintu v

private theorem WordUnary.eval_type (op : WordUnary) (v : Val) :
    Val.has_type (op.eval v) op.outType := by
  cases op <;> cases v <;> trivial

private theorem WordUnary.eval_operation_eq {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : WordUnary) (vl : List Val) (m : Mem) :
    eval_operation ge sp op.operation vl m = evalUnaryList op.eval vl := by
  cases op <;> cases vl with
  | nil => rfl
  | cons v tail => cases tail <;> rfl

private theorem WordUnary.sound {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : WordUnary) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp op.operation vl m = some v) :
    Val.has_type v op.outType := by
  rw [WordUnary.eval_operation_eq] at h
  exact evalUnaryList_type op.eval op.outType op.eval_type vl v h

private inductive FloatUnary where
  | neg | abs

private def FloatUnary.operation : FloatUnary → Operation
  | .neg => .Onegf
  | .abs => .Oabsf

private def FloatUnary.eval : FloatUnary → Val → Val
  | .neg, v => Val.negf v
  | .abs, v => Val.absf v

private theorem FloatUnary.eval_type (op : FloatUnary) (v : Val) :
    Val.has_type (op.eval v) Tfloat := by
  cases op <;> cases v <;>
    simp [FloatUnary.eval, Val.negf, Val.absf, Val.has_type]

private theorem FloatUnary.eval_operation_eq {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : FloatUnary) (vl : List Val) (m : Mem) :
    eval_operation ge sp op.operation vl m = evalUnaryList op.eval vl := by
  cases op <;> cases vl with
  | nil => rfl
  | cons v tail => cases tail <;> rfl

private theorem FloatUnary.sound {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : FloatUnary) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp op.operation vl m = some v) :
    Val.has_type v Tfloat := by
  rw [FloatUnary.eval_operation_eq] at h
  exact evalUnaryList_type op.eval Tfloat op.eval_type vl v h

private inductive FloatBinary where
  | add | sub | mul | div | max | min

private def FloatBinary.operation : FloatBinary → Operation
  | .add => .Oaddf
  | .sub => .Osubf
  | .mul => .Omulf
  | .div => .Odivf
  | .max => .Omaxf
  | .min => .Ominf

private def FloatBinary.eval : FloatBinary → Val → Val → Val
  | .add, v₁, v₂ => Val.addf v₁ v₂
  | .sub, v₁, v₂ => Val.subf v₁ v₂
  | .mul, v₁, v₂ => Val.mulf v₁ v₂
  | .div, v₁, v₂ => Val.divf v₁ v₂
  | .max, v₁, v₂ => maxf v₁ v₂
  | .min, v₁, v₂ => minf v₁ v₂

private theorem FloatBinary.eval_type (op : FloatBinary) (v₁ v₂ : Val) :
    Val.has_type (op.eval v₁ v₂) Tfloat := by
  cases op <;> cases v₁ <;> cases v₂ <;>
    simp [FloatBinary.eval, Val.addf, Val.subf, Val.mulf, Val.divf, maxf,
      minf, Val.has_type]

private theorem FloatBinary.eval_operation_eq {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : FloatBinary) (vl : List Val) (m : Mem) :
    eval_operation ge sp op.operation vl m = evalBinaryList op.eval vl := by
  cases op <;> cases vl with
  | nil => rfl
  | cons v₁ tail =>
      cases tail with
      | nil => rfl
      | cons v₂ rest => cases rest <;> rfl

private theorem FloatBinary.sound {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : FloatBinary) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp op.operation vl m = some v) :
    Val.has_type v Tfloat := by
  rw [FloatBinary.eval_operation_eq] at h
  exact evalBinaryList_type op.eval Tfloat op.eval_type vl v h

private inductive SingleUnary where
  | neg | abs

private def SingleUnary.operation : SingleUnary → Operation
  | .neg => .Onegfs
  | .abs => .Oabsfs

private def SingleUnary.eval : SingleUnary → Val → Val
  | .neg, v => Val.negfs v
  | .abs, v => Val.absfs v

private theorem SingleUnary.eval_type (op : SingleUnary) (v : Val) :
    Val.has_type (op.eval v) Tsingle := by
  cases op <;> cases v <;>
    simp [SingleUnary.eval, Val.negfs, Val.absfs, Val.has_type]

private theorem SingleUnary.eval_operation_eq {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : SingleUnary) (vl : List Val) (m : Mem) :
    eval_operation ge sp op.operation vl m = evalUnaryList op.eval vl := by
  cases op <;> cases vl with
  | nil => rfl
  | cons v tail => cases tail <;> rfl

private theorem SingleUnary.sound {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : SingleUnary) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp op.operation vl m = some v) :
    Val.has_type v Tsingle := by
  rw [SingleUnary.eval_operation_eq] at h
  exact evalUnaryList_type op.eval Tsingle op.eval_type vl v h

private inductive SingleBinary where
  | add | sub | mul | div

private def SingleBinary.operation : SingleBinary → Operation
  | .add => .Oaddfs
  | .sub => .Osubfs
  | .mul => .Omulfs
  | .div => .Odivfs

private def SingleBinary.eval : SingleBinary → Val → Val → Val
  | .add, v₁, v₂ => Val.addfs v₁ v₂
  | .sub, v₁, v₂ => Val.subfs v₁ v₂
  | .mul, v₁, v₂ => Val.mulfs v₁ v₂
  | .div, v₁, v₂ => Val.divfs v₁ v₂

private theorem SingleBinary.eval_type (op : SingleBinary) (v₁ v₂ : Val) :
    Val.has_type (op.eval v₁ v₂) Tsingle := by
  cases op <;> cases v₁ <;> cases v₂ <;>
    simp [SingleBinary.eval, Val.addfs, Val.subfs, Val.mulfs, Val.divfs,
      Val.has_type]

private theorem SingleBinary.eval_operation_eq {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : SingleBinary) (vl : List Val) (m : Mem) :
    eval_operation ge sp op.operation vl m = evalBinaryList op.eval vl := by
  cases op <;> cases vl with
  | nil => rfl
  | cons v₁ tail =>
      cases tail with
      | nil => rfl
      | cons v₂ rest => cases rest <;> rfl

private theorem SingleBinary.sound {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : SingleBinary) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp op.operation vl m = some v) :
    Val.has_type v Tsingle := by
  rw [SingleBinary.eval_operation_eq] at h
  exact evalBinaryList_type op.eval Tsingle op.eval_type vl v h

private inductive FloatCast where
  | singleOfFloat | floatOfSingle

private def FloatCast.operation : FloatCast → Operation
  | .singleOfFloat => .Osingleoffloat
  | .floatOfSingle => .Ofloatofsingle

private def FloatCast.outType : FloatCast → Typ
  | .singleOfFloat => Tsingle
  | .floatOfSingle => Tfloat

private def FloatCast.eval : FloatCast → Val → Val
  | .singleOfFloat, v => Val.singleoffloat v
  | .floatOfSingle, v => Val.floatofsingle v

private theorem FloatCast.eval_type (op : FloatCast) (v : Val) :
    Val.has_type (op.eval v) op.outType := by
  cases op <;> cases v <;> trivial

private theorem FloatCast.eval_operation_eq {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : FloatCast) (vl : List Val) (m : Mem) :
    eval_operation ge sp op.operation vl m = evalUnaryList op.eval vl := by
  cases op <;> cases vl with
  | nil => rfl
  | cons v tail => cases tail <;> rfl

private theorem FloatCast.sound {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : FloatCast) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp op.operation vl m = some v) :
    Val.has_type v op.outType := by
  rw [FloatCast.eval_operation_eq] at h
  exact evalUnaryList_type op.eval op.outType op.eval_type vl v h

private inductive Conversion where
  | intOfFloat | floatOfInt | intOfSingle | singleOfInt
  | longOfFloat | floatOfLong | longOfSingle | singleOfLong

private def Conversion.operation : Conversion → Operation
  | .intOfFloat => .Ointoffloat
  | .floatOfInt => .Ofloatofint
  | .intOfSingle => .Ointofsingle
  | .singleOfInt => .Osingleofint
  | .longOfFloat => .Olongoffloat
  | .floatOfLong => .Ofloatoflong
  | .longOfSingle => .Olongofsingle
  | .singleOfLong => .Osingleoflong

private def Conversion.eval : Conversion → Val → Option Val
  | .intOfFloat, v => Val.intoffloat v
  | .floatOfInt, v => Val.floatofint v
  | .intOfSingle, v => Val.intofsingle v
  | .singleOfInt, v => Val.singleofint v
  | .longOfFloat, v => Val.longoffloat v
  | .floatOfLong, v => Val.floatoflong v
  | .longOfSingle, v => Val.longofsingle v
  | .singleOfLong, v => Val.singleoflong v

private def Conversion.outType : Conversion → Typ
  | .intOfFloat | .intOfSingle => Tint
  | .floatOfInt | .floatOfLong => Tfloat
  | .singleOfInt | .singleOfLong => Tsingle
  | .longOfFloat | .longOfSingle => Tlong

private theorem Conversion.eval_type (op : Conversion) (v₁ v : Val)
    (h : op.eval v₁ = some v) : Val.has_type v op.outType := by
  cases op <;> cases v₁ <;>
    simp [Conversion.eval, Val.intoffloat, Val.floatofint,
      Val.intofsingle, Val.singleofint, Val.longoffloat, Val.floatoflong,
      Val.longofsingle, Val.singleoflong] at h
  all_goals first
    | (rcases h with ⟨_, _, rfl⟩; trivial)
    | (cases h; trivial)

private theorem Conversion.eval_operation_eq {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : Conversion) (vl : List Val) (m : Mem) :
    eval_operation ge sp op.operation vl m =
      evalPartialUnaryList op.eval vl := by
  cases op <;> cases vl with
  | nil => rfl
  | cons v tail => cases tail <;> rfl

private theorem Conversion.sound {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : Conversion) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp op.operation vl m = some v) :
    Val.has_type v op.outType := by
  rw [Conversion.eval_operation_eq] at h
  exact evalPartialUnaryList_type op.eval op.outType op.eval_type vl v h

private theorem type_of_optbool (ob : Option Bool) :
    Val.has_type (Val.of_optbool ob) Tint := by
  cases ob with
  | none => trivial
  | some b => cases b <;> trivial

private theorem sound_cmp {F V : Type u} (ge : Genv.T F V) (sp : Val)
    (cond : Condition) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp (.Ocmp cond) vl m = some v) :
    Val.has_type v Tint := by
  have heq : eval_operation ge sp (.Ocmp cond) vl m =
      some (Val.of_optbool (eval_condition cond vl m)) := by
    cases vl <;> rfl
  rw [heq] at h
  cases h
  exact type_of_optbool _

private def evalSelectList (f : List Val → Option Bool) (ty : Typ) :
    List Val → Option Val
  | v₁ :: v₂ :: args => some (Val.select (f args) v₁ v₂ ty)
  | _ => none

private theorem evalSelectList_type (f : List Val → Option Bool) (ty : Typ)
    (vl : List Val) (v : Val) (h : evalSelectList f ty vl = some v) :
    Val.has_type v ty := by
  simp only [evalSelectList] at h
  split at h <;> try contradiction
  cases h
  simp only [Val.select]
  split
  · exact Val.normalize_type _ _
  · trivial

private theorem sound_select {F V : Type u} (ge : Genv.T F V) (sp : Val)
    (cond : Condition) (ty : Typ) (vl : List Val) (m : Mem) (v : Val)
    (h : eval_operation ge sp (.Osel cond ty) vl m = some v) :
    Val.has_type v ty := by
  have heq : eval_operation ge sp (.Osel cond ty) vl m =
      evalSelectList (fun args => eval_condition cond args m) ty vl := by
    cases vl with
    | nil => rfl
    | cons v₁ tail => cases tail <;> rfl
  rw [heq] at h
  exact evalSelectList_type _ ty vl v h

/-- `Op.type_of_operation_sound`. -/
theorem type_of_operation_sound {F V : Type u} (ge : Genv.T F V)
    (op : Operation) (vl : List Val) (sp v : Val) (m : Mem)
    (hne : op ≠ .Omove)
    (h : eval_operation ge sp op vl m = some v) :
    Val.has_type v (type_of_operation op).2 := by
  cases op with
  | Omove => exact (hne rfl).elim
  | Ointconst n => exact Nullary.sound ge sp (.int n) vl m v h
  | Olongconst n => exact Nullary.sound ge sp (.long n) vl m v h
  | Ofloatconst n => exact Nullary.sound ge sp (.float n) vl m v h
  | Osingleconst n => exact Nullary.sound ge sp (.single n) vl m v h
  | Oindirectsymbol id => exact Nullary.sound ge sp (.symbol id) vl m v h
  | Ocast8signed => exact IntUnary.sound ge sp .sign8 vl m v h
  | Ocast8unsigned => exact IntUnary.sound ge sp .zero8 vl m v h
  | Ocast16signed => exact IntUnary.sound ge sp .sign16 vl m v h
  | Ocast16unsigned => exact IntUnary.sound ge sp .zero16 vl m v h
  | Oneg => exact IntUnary.sound ge sp .neg vl m v h
  | Osub => exact IntBinary.sound ge sp .sub vl m v h
  | Omul => exact IntBinary.sound ge sp .mul vl m v h
  | Omulimm n => exact IntUnary.sound ge sp (.mulImm n) vl m v h
  | Omulhs => exact IntBinary.sound ge sp .mulhs vl m v h
  | Omulhu => exact IntBinary.sound ge sp .mulhu vl m v h
  | Odiv => exact IntPartial.sound ge sp .divs vl m v h
  | Odivu => exact IntPartial.sound ge sp .divu vl m v h
  | Omod => exact IntPartial.sound ge sp .mods vl m v h
  | Omodu => exact IntPartial.sound ge sp .modu vl m v h
  | Oand => exact IntBinary.sound ge sp .and vl m v h
  | Oandimm n => exact IntUnary.sound ge sp (.andImm n) vl m v h
  | Oor => exact IntBinary.sound ge sp .or vl m v h
  | Oorimm n => exact IntUnary.sound ge sp (.orImm n) vl m v h
  | Oxor => exact IntBinary.sound ge sp .xor vl m v h
  | Oxorimm n => exact IntUnary.sound ge sp (.xorImm n) vl m v h
  | Onot => exact IntUnary.sound ge sp .not vl m v h
  | Oshl => exact IntBinary.sound ge sp .shl vl m v h
  | Oshlimm n => exact IntUnary.sound ge sp (.shlImm n) vl m v h
  | Oshr => exact IntBinary.sound ge sp .shr vl m v h
  | Oshrimm n => exact IntUnary.sound ge sp (.shrImm n) vl m v h
  | Oshrximm n => exact sound_shrx ge sp n vl m v h
  | Oshru => exact IntBinary.sound ge sp .shru vl m v h
  | Oshruimm n => exact IntUnary.sound ge sp (.shruImm n) vl m v h
  | Ororimm n => exact IntUnary.sound ge sp (.rorImm n) vl m v h
  | Oshldimm n => exact IntBinary.sound ge sp (.shld n) vl m v h
  | Olea addr => exact sound_lea32 ge sp addr vl m v h
  | Omakelong => exact sound_makelong ge sp vl m v h
  | Olowlong => exact WordUnary.sound ge sp .low vl m v h
  | Ohighlong => exact WordUnary.sound ge sp .high vl m v h
  | Ocast32signed => exact WordUnary.sound ge sp .signed vl m v h
  | Ocast32unsigned => exact WordUnary.sound ge sp .unsigned vl m v h
  | Onegl => exact LongUnary.sound ge sp .neg vl m v h
  | Oaddlimm n => exact LongUnary.sound ge sp (.addImm n) vl m v h
  | Osubl => exact LongBinary.sound ge sp .sub vl m v h
  | Omull => exact LongBinary.sound ge sp .mul vl m v h
  | Omullimm n => exact LongUnary.sound ge sp (.mulImm n) vl m v h
  | Omullhs => exact LongBinary.sound ge sp .mulhs vl m v h
  | Omullhu => exact LongBinary.sound ge sp .mulhu vl m v h
  | Odivl => exact LongPartial.sound ge sp .divs vl m v h
  | Odivlu => exact LongPartial.sound ge sp .divu vl m v h
  | Omodl => exact LongPartial.sound ge sp .mods vl m v h
  | Omodlu => exact LongPartial.sound ge sp .modu vl m v h
  | Oandl => exact LongBinary.sound ge sp .and vl m v h
  | Oandlimm n => exact LongUnary.sound ge sp (.andImm n) vl m v h
  | Oorl => exact LongBinary.sound ge sp .or vl m v h
  | Oorlimm n => exact LongUnary.sound ge sp (.orImm n) vl m v h
  | Oxorl => exact LongBinary.sound ge sp .xor vl m v h
  | Oxorlimm n => exact LongUnary.sound ge sp (.xorImm n) vl m v h
  | Onotl => exact LongUnary.sound ge sp .not vl m v h
  | Oshll => exact LongShift.sound ge sp .shl vl m v h
  | Oshllimm n => exact LongUnary.sound ge sp (.shlImm n) vl m v h
  | Oshrl => exact LongShift.sound ge sp .shr vl m v h
  | Oshrlimm n => exact LongUnary.sound ge sp (.shrImm n) vl m v h
  | Oshrxlimm n => exact sound_shrxl ge sp n vl m v h
  | Oshrlu => exact LongShift.sound ge sp .shru vl m v h
  | Oshrluimm n => exact LongUnary.sound ge sp (.shruImm n) vl m v h
  | Ororlimm n => exact LongUnary.sound ge sp (.rorImm n) vl m v h
  | Oleal addr => exact sound_lea64 ge sp addr vl m v h
  | Onegf => exact FloatUnary.sound ge sp .neg vl m v h
  | Oabsf => exact FloatUnary.sound ge sp .abs vl m v h
  | Oaddf => exact FloatBinary.sound ge sp .add vl m v h
  | Osubf => exact FloatBinary.sound ge sp .sub vl m v h
  | Omulf => exact FloatBinary.sound ge sp .mul vl m v h
  | Odivf => exact FloatBinary.sound ge sp .div vl m v h
  | Omaxf => exact FloatBinary.sound ge sp .max vl m v h
  | Ominf => exact FloatBinary.sound ge sp .min vl m v h
  | Onegfs => exact SingleUnary.sound ge sp .neg vl m v h
  | Oabsfs => exact SingleUnary.sound ge sp .abs vl m v h
  | Oaddfs => exact SingleBinary.sound ge sp .add vl m v h
  | Osubfs => exact SingleBinary.sound ge sp .sub vl m v h
  | Omulfs => exact SingleBinary.sound ge sp .mul vl m v h
  | Odivfs => exact SingleBinary.sound ge sp .div vl m v h
  | Osingleoffloat => exact FloatCast.sound ge sp .singleOfFloat vl m v h
  | Ofloatofsingle => exact FloatCast.sound ge sp .floatOfSingle vl m v h
  | Ointoffloat => exact Conversion.sound ge sp .intOfFloat vl m v h
  | Ofloatofint => exact Conversion.sound ge sp .floatOfInt vl m v h
  | Ointofsingle => exact Conversion.sound ge sp .intOfSingle vl m v h
  | Osingleofint => exact Conversion.sound ge sp .singleOfInt vl m v h
  | Olongoffloat => exact Conversion.sound ge sp .longOfFloat vl m v h
  | Ofloatoflong => exact Conversion.sound ge sp .floatOfLong vl m v h
  | Olongofsingle => exact Conversion.sound ge sp .longOfSingle vl m v h
  | Osingleoflong => exact Conversion.sound ge sp .singleOfLong vl m v h
  | Ocmp cond => exact sound_cmp ge sp cond vl m v h
  | Osel cond ty => exact sound_select ge sp cond ty vl m v h

/-! ## Manipulating and transforming operations -/

/-- `Op.is_move_operation`. -/
def is_move_operation {A : Type u} (op : Operation) (args : List A) : Option A :=
  match op, args with
  | .Omove, [arg] => some arg
  | _, _ => none

/-- `Op.is_move_operation_correct`. -/
theorem is_move_operation_correct {A : Type u} (op : Operation) (args : List A)
    (a : A) (h : is_move_operation op args = some a) :
    op = .Omove ∧ args = [a] := by
  cases op <;> simp only [is_move_operation] at h
  case Omove =>
    cases args with
    | nil => contradiction
    | cons arg tail =>
        cases tail with
        | nil =>
            cases h
            exact ⟨rfl, rfl⟩
        | cons arg' tail => contradiction
  all_goals contradiction

/-- `Op.negate_condition`. -/
def negate_condition : Condition → Condition
  | .Ccomp c => .Ccomp (negateComparison c)
  | .Ccompu c => .Ccompu (negateComparison c)
  | .Ccompimm c n => .Ccompimm (negateComparison c) n
  | .Ccompuimm c n => .Ccompuimm (negateComparison c) n
  | .Ccompl c => .Ccompl (negateComparison c)
  | .Ccomplu c => .Ccomplu (negateComparison c)
  | .Ccomplimm c n => .Ccomplimm (negateComparison c) n
  | .Ccompluimm c n => .Ccompluimm (negateComparison c) n
  | .Ccompf c => .Cnotcompf c
  | .Cnotcompf c => .Ccompf c
  | .Ccompfs c => .Cnotcompfs c
  | .Cnotcompfs c => .Ccompfs c
  | .Cmaskzero n => .Cmasknotzero n
  | .Cmasknotzero n => .Cmaskzero n

private theorem option_map_not_involutive (x : Option Bool) :
    (x.map Bool.not).map Bool.not = x := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

/-- `Op.eval_negate_condition`. -/
theorem eval_negate_condition (cond : Condition) (vl : List Val) (m : Mem) :
    eval_condition (negate_condition cond) vl m =
      (eval_condition cond vl m).map Bool.not := by
  cases cond <;>
    (cases vl with
    | nil => rfl
    | cons v₁ tail =>
        cases tail with
        | nil =>
            simp only [negate_condition, eval_condition,
              Val.negate_cmp_bool, Val.negate_cmpu_bool,
              Val.negate_cmpl_bool, Val.negate_cmplu_bool,
              option_map_not_involutive, Option.map_none]
        | cons v₂ tail =>
            cases tail with
            | nil =>
                simp only [negate_condition, eval_condition,
                  Val.negate_cmp_bool, Val.negate_cmpu_bool,
                  Val.negate_cmpl_bool, Val.negate_cmplu_bool,
                  option_map_not_involutive, Option.map_none]
            | cons v₃ tail => rfl)

/-! ### Shifting stack-relative references -/

/-- `Op.shift_stack_addressing`. -/
def shift_stack_addressing (delta : Int) : Addressing → Addressing
  | .Ainstack ofs => .Ainstack (POfs.add ofs (POfs.repr delta))
  | addr => addr

/-- `Op.shift_stack_operation`. -/
def shift_stack_operation (delta : Int) : Operation → Operation
  | .Olea addr => .Olea (shift_stack_addressing delta addr)
  | .Oleal addr => .Oleal (shift_stack_addressing delta addr)
  | op => op

/-- `Op.type_shift_stack_addressing`. -/
theorem type_shift_stack_addressing (delta : Int) (addr : Addressing) :
    type_of_addressing (shift_stack_addressing delta addr) =
      type_of_addressing addr := by
  cases addr <;> rfl

/-- `Op.type_shift_stack_operation`. -/
theorem type_shift_stack_operation (delta : Int) (op : Operation) :
    type_of_operation (shift_stack_operation delta op) = type_of_operation op := by
  cases op <;> try rfl
  · rename_i addr
    cases addr <;> rfl
  · rename_i addr
    cases addr <;> rfl

private theorem offset_ptr_shift_stack (sp : Block) (ofs : Ptrofs)
    (delta : Int) :
    Val.offset_ptr (.Vptr sp POfs.zero)
        (POfs.add ofs (POfs.repr delta)) =
      Val.offset_ptr (.Vptr sp (POfs.repr delta)) ofs := by
  apply congrArg (Val.Vptr sp)
  rw [POfs.add_commut POfs.zero, POfs.add_zero, POfs.add_commut ofs]

/-- `Op.eval_shift_stack_addressing32`. -/
theorem eval_shift_stack_addressing32 {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (addr : Addressing) (vl : List Val) (delta : Int) :
    eval_addressing32 ge (.Vptr sp POfs.zero)
        (shift_stack_addressing delta addr) vl =
      eval_addressing32 ge (.Vptr sp (POfs.repr delta)) addr vl := by
  cases addr <;>
    (cases vl with
    | nil =>
        simp [shift_stack_addressing, eval_addressing32, Archi.ptr64]
    | cons v₁ tail =>
        cases tail with
        | nil => rfl
        | cons v₂ tail =>
            cases tail <;> rfl)

/-- `Op.eval_shift_stack_addressing64`. -/
theorem eval_shift_stack_addressing64 {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (addr : Addressing) (vl : List Val) (delta : Int) :
    eval_addressing64 ge (.Vptr sp POfs.zero)
        (shift_stack_addressing delta addr) vl =
      eval_addressing64 ge (.Vptr sp (POfs.repr delta)) addr vl := by
  cases addr <;>
    (cases vl with
    | nil =>
        simp [shift_stack_addressing, eval_addressing64, Archi.ptr64,
          offset_ptr_shift_stack]
    | cons v₁ tail =>
        cases tail with
        | nil => rfl
        | cons v₂ tail =>
            cases tail <;> rfl)

/-- `Op.eval_shift_stack_addressing`. -/
theorem eval_shift_stack_addressing {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (addr : Addressing) (vl : List Val) (delta : Int) :
    eval_addressing ge (.Vptr sp POfs.zero)
        (shift_stack_addressing delta addr) vl =
      eval_addressing ge (.Vptr sp (POfs.repr delta)) addr vl := by
  simpa [eval_addressing, Archi.ptr64] using
    eval_shift_stack_addressing64 ge sp addr vl delta

/-- `Op.eval_shift_stack_operation`. -/
private theorem IntUnary.eval_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (op : IntUnary) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta op.operation) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) op.operation vl m := by
  rw [show shift_stack_operation delta op.operation = op.operation by
    cases op <;> rfl]
  exact (op.eval_operation_eq ge _ vl m).trans
    (op.eval_operation_eq ge _ vl m).symm

private theorem IntBinary.eval_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (op : IntBinary) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta op.operation) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) op.operation vl m := by
  rw [show shift_stack_operation delta op.operation = op.operation by
    cases op <;> rfl]
  exact (op.eval_operation_eq ge _ vl m).trans
    (op.eval_operation_eq ge _ vl m).symm

private theorem IntPartial.eval_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (op : IntPartial) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta op.operation) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) op.operation vl m := by
  rw [show shift_stack_operation delta op.operation = op.operation by
    cases op <;> rfl]
  exact (op.eval_operation_eq ge _ vl m).trans
    (op.eval_operation_eq ge _ vl m).symm

private theorem Nullary.eval_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (op : Nullary) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta op.operation) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) op.operation vl m := by
  rw [show shift_stack_operation delta op.operation = op.operation by
    cases op <;> rfl]
  exact (op.eval_operation_eq ge _ vl m).trans
    (op.eval_operation_eq ge _ vl m).symm

private theorem LongUnary.eval_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (op : LongUnary) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta op.operation) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) op.operation vl m := by
  rw [show shift_stack_operation delta op.operation = op.operation by
    cases op <;> rfl]
  exact (op.eval_operation_eq ge _ vl m).trans
    (op.eval_operation_eq ge _ vl m).symm

private theorem LongBinary.eval_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (op : LongBinary) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta op.operation) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) op.operation vl m := by
  rw [show shift_stack_operation delta op.operation = op.operation by
    cases op <;> rfl]
  exact (op.eval_operation_eq ge _ vl m).trans
    (op.eval_operation_eq ge _ vl m).symm

private theorem LongPartial.eval_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (op : LongPartial) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta op.operation) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) op.operation vl m := by
  rw [show shift_stack_operation delta op.operation = op.operation by
    cases op <;> rfl]
  exact (op.eval_operation_eq ge _ vl m).trans
    (op.eval_operation_eq ge _ vl m).symm

private theorem LongShift.eval_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (op : LongShift) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta op.operation) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) op.operation vl m := by
  rw [show shift_stack_operation delta op.operation = op.operation by
    cases op <;> rfl]
  exact (op.eval_operation_eq ge _ vl m).trans
    (op.eval_operation_eq ge _ vl m).symm

private theorem WordUnary.eval_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (op : WordUnary) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta op.operation) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) op.operation vl m := by
  rw [show shift_stack_operation delta op.operation = op.operation by
    cases op <;> rfl]
  exact (op.eval_operation_eq ge _ vl m).trans
    (op.eval_operation_eq ge _ vl m).symm

private theorem FloatUnary.eval_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (op : FloatUnary) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta op.operation) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) op.operation vl m := by
  rw [show shift_stack_operation delta op.operation = op.operation by
    cases op <;> rfl]
  exact (op.eval_operation_eq ge _ vl m).trans
    (op.eval_operation_eq ge _ vl m).symm

private theorem FloatBinary.eval_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (op : FloatBinary) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta op.operation) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) op.operation vl m := by
  rw [show shift_stack_operation delta op.operation = op.operation by
    cases op <;> rfl]
  exact (op.eval_operation_eq ge _ vl m).trans
    (op.eval_operation_eq ge _ vl m).symm

private theorem SingleUnary.eval_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (op : SingleUnary) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta op.operation) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) op.operation vl m := by
  rw [show shift_stack_operation delta op.operation = op.operation by
    cases op <;> rfl]
  exact (op.eval_operation_eq ge _ vl m).trans
    (op.eval_operation_eq ge _ vl m).symm

private theorem SingleBinary.eval_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (op : SingleBinary) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta op.operation) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) op.operation vl m := by
  rw [show shift_stack_operation delta op.operation = op.operation by
    cases op <;> rfl]
  exact (op.eval_operation_eq ge _ vl m).trans
    (op.eval_operation_eq ge _ vl m).symm

private theorem FloatCast.eval_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (op : FloatCast) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta op.operation) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) op.operation vl m := by
  rw [show shift_stack_operation delta op.operation = op.operation by
    cases op <;> rfl]
  exact (op.eval_operation_eq ge _ vl m).trans
    (op.eval_operation_eq ge _ vl m).symm

private theorem Conversion.eval_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (op : Conversion) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta op.operation) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) op.operation vl m := by
  rw [show shift_stack_operation delta op.operation = op.operation by
    cases op <;> rfl]
  exact (op.eval_operation_eq ge _ vl m).trans
    (op.eval_operation_eq ge _ vl m).symm

private theorem eval_move_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta .Omove) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) .Omove vl m := by
  cases vl with
  | nil => rfl
  | cons v tail => cases tail <;> rfl

private theorem eval_shrx_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (n : Int32) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta (.Oshrximm n)) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) (.Oshrximm n) vl m := by
  cases vl with
  | nil => rfl
  | cons v tail => cases tail <;> rfl

private theorem eval_shrxl_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (n : Int32) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta (.Oshrxlimm n)) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) (.Oshrxlimm n) vl m := by
  cases vl with
  | nil => rfl
  | cons v tail => cases tail <;> rfl

private theorem eval_makelong_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta .Omakelong) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) .Omakelong vl m := by
  cases vl with
  | nil => rfl
  | cons v₁ tail =>
      cases tail with
      | nil => rfl
      | cons v₂ tail => cases tail <;> rfl

private theorem eval_cmp_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (cond : Condition) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta (.Ocmp cond)) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) (.Ocmp cond) vl m := by
  cases vl <;> rfl

private theorem eval_select_shift_stack {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (cond : Condition) (ty : Typ) (vl : List Val) (m : Mem)
    (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta (.Osel cond ty)) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) (.Osel cond ty) vl m := by
  cases vl with
  | nil => rfl
  | cons v₁ tail => cases tail <;> rfl

theorem eval_shift_stack_operation {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (op : Operation) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero)
        (shift_stack_operation delta op) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) op vl m := by
  cases op with
  | Omove => exact eval_move_shift_stack ge sp vl m delta
  | Ointconst n => exact Nullary.eval_shift_stack ge sp (.int n) vl m delta
  | Olongconst n => exact Nullary.eval_shift_stack ge sp (.long n) vl m delta
  | Ofloatconst n => exact Nullary.eval_shift_stack ge sp (.float n) vl m delta
  | Osingleconst n => exact Nullary.eval_shift_stack ge sp (.single n) vl m delta
  | Oindirectsymbol id => exact Nullary.eval_shift_stack ge sp (.symbol id) vl m delta
  | Ocast8signed => exact IntUnary.eval_shift_stack ge sp .sign8 vl m delta
  | Ocast8unsigned => exact IntUnary.eval_shift_stack ge sp .zero8 vl m delta
  | Ocast16signed => exact IntUnary.eval_shift_stack ge sp .sign16 vl m delta
  | Ocast16unsigned => exact IntUnary.eval_shift_stack ge sp .zero16 vl m delta
  | Oneg => exact IntUnary.eval_shift_stack ge sp .neg vl m delta
  | Osub => exact IntBinary.eval_shift_stack ge sp .sub vl m delta
  | Omul => exact IntBinary.eval_shift_stack ge sp .mul vl m delta
  | Omulimm n => exact IntUnary.eval_shift_stack ge sp (.mulImm n) vl m delta
  | Omulhs => exact IntBinary.eval_shift_stack ge sp .mulhs vl m delta
  | Omulhu => exact IntBinary.eval_shift_stack ge sp .mulhu vl m delta
  | Odiv => exact IntPartial.eval_shift_stack ge sp .divs vl m delta
  | Odivu => exact IntPartial.eval_shift_stack ge sp .divu vl m delta
  | Omod => exact IntPartial.eval_shift_stack ge sp .mods vl m delta
  | Omodu => exact IntPartial.eval_shift_stack ge sp .modu vl m delta
  | Oand => exact IntBinary.eval_shift_stack ge sp .and vl m delta
  | Oandimm n => exact IntUnary.eval_shift_stack ge sp (.andImm n) vl m delta
  | Oor => exact IntBinary.eval_shift_stack ge sp .or vl m delta
  | Oorimm n => exact IntUnary.eval_shift_stack ge sp (.orImm n) vl m delta
  | Oxor => exact IntBinary.eval_shift_stack ge sp .xor vl m delta
  | Oxorimm n => exact IntUnary.eval_shift_stack ge sp (.xorImm n) vl m delta
  | Onot => exact IntUnary.eval_shift_stack ge sp .not vl m delta
  | Oshl => exact IntBinary.eval_shift_stack ge sp .shl vl m delta
  | Oshlimm n => exact IntUnary.eval_shift_stack ge sp (.shlImm n) vl m delta
  | Oshr => exact IntBinary.eval_shift_stack ge sp .shr vl m delta
  | Oshrimm n => exact IntUnary.eval_shift_stack ge sp (.shrImm n) vl m delta
  | Oshrximm n => exact eval_shrx_shift_stack ge sp n vl m delta
  | Oshru => exact IntBinary.eval_shift_stack ge sp .shru vl m delta
  | Oshruimm n => exact IntUnary.eval_shift_stack ge sp (.shruImm n) vl m delta
  | Ororimm n => exact IntUnary.eval_shift_stack ge sp (.rorImm n) vl m delta
  | Oshldimm n => exact IntBinary.eval_shift_stack ge sp (.shld n) vl m delta
  | Olea addr => exact eval_shift_stack_addressing32 ge sp addr vl delta
  | Omakelong => exact eval_makelong_shift_stack ge sp vl m delta
  | Olowlong => exact WordUnary.eval_shift_stack ge sp .low vl m delta
  | Ohighlong => exact WordUnary.eval_shift_stack ge sp .high vl m delta
  | Ocast32signed => exact WordUnary.eval_shift_stack ge sp .signed vl m delta
  | Ocast32unsigned => exact WordUnary.eval_shift_stack ge sp .unsigned vl m delta
  | Onegl => exact LongUnary.eval_shift_stack ge sp .neg vl m delta
  | Oaddlimm n => exact LongUnary.eval_shift_stack ge sp (.addImm n) vl m delta
  | Osubl => exact LongBinary.eval_shift_stack ge sp .sub vl m delta
  | Omull => exact LongBinary.eval_shift_stack ge sp .mul vl m delta
  | Omullimm n => exact LongUnary.eval_shift_stack ge sp (.mulImm n) vl m delta
  | Omullhs => exact LongBinary.eval_shift_stack ge sp .mulhs vl m delta
  | Omullhu => exact LongBinary.eval_shift_stack ge sp .mulhu vl m delta
  | Odivl => exact LongPartial.eval_shift_stack ge sp .divs vl m delta
  | Odivlu => exact LongPartial.eval_shift_stack ge sp .divu vl m delta
  | Omodl => exact LongPartial.eval_shift_stack ge sp .mods vl m delta
  | Omodlu => exact LongPartial.eval_shift_stack ge sp .modu vl m delta
  | Oandl => exact LongBinary.eval_shift_stack ge sp .and vl m delta
  | Oandlimm n => exact LongUnary.eval_shift_stack ge sp (.andImm n) vl m delta
  | Oorl => exact LongBinary.eval_shift_stack ge sp .or vl m delta
  | Oorlimm n => exact LongUnary.eval_shift_stack ge sp (.orImm n) vl m delta
  | Oxorl => exact LongBinary.eval_shift_stack ge sp .xor vl m delta
  | Oxorlimm n => exact LongUnary.eval_shift_stack ge sp (.xorImm n) vl m delta
  | Onotl => exact LongUnary.eval_shift_stack ge sp .not vl m delta
  | Oshll => exact LongShift.eval_shift_stack ge sp .shl vl m delta
  | Oshllimm n => exact LongUnary.eval_shift_stack ge sp (.shlImm n) vl m delta
  | Oshrl => exact LongShift.eval_shift_stack ge sp .shr vl m delta
  | Oshrlimm n => exact LongUnary.eval_shift_stack ge sp (.shrImm n) vl m delta
  | Oshrxlimm n => exact eval_shrxl_shift_stack ge sp n vl m delta
  | Oshrlu => exact LongShift.eval_shift_stack ge sp .shru vl m delta
  | Oshrluimm n => exact LongUnary.eval_shift_stack ge sp (.shruImm n) vl m delta
  | Ororlimm n => exact LongUnary.eval_shift_stack ge sp (.rorImm n) vl m delta
  | Oleal addr => exact eval_shift_stack_addressing64 ge sp addr vl delta
  | Onegf => exact FloatUnary.eval_shift_stack ge sp .neg vl m delta
  | Oabsf => exact FloatUnary.eval_shift_stack ge sp .abs vl m delta
  | Oaddf => exact FloatBinary.eval_shift_stack ge sp .add vl m delta
  | Osubf => exact FloatBinary.eval_shift_stack ge sp .sub vl m delta
  | Omulf => exact FloatBinary.eval_shift_stack ge sp .mul vl m delta
  | Odivf => exact FloatBinary.eval_shift_stack ge sp .div vl m delta
  | Omaxf => exact FloatBinary.eval_shift_stack ge sp .max vl m delta
  | Ominf => exact FloatBinary.eval_shift_stack ge sp .min vl m delta
  | Onegfs => exact SingleUnary.eval_shift_stack ge sp .neg vl m delta
  | Oabsfs => exact SingleUnary.eval_shift_stack ge sp .abs vl m delta
  | Oaddfs => exact SingleBinary.eval_shift_stack ge sp .add vl m delta
  | Osubfs => exact SingleBinary.eval_shift_stack ge sp .sub vl m delta
  | Omulfs => exact SingleBinary.eval_shift_stack ge sp .mul vl m delta
  | Odivfs => exact SingleBinary.eval_shift_stack ge sp .div vl m delta
  | Osingleoffloat => exact FloatCast.eval_shift_stack ge sp .singleOfFloat vl m delta
  | Ofloatofsingle => exact FloatCast.eval_shift_stack ge sp .floatOfSingle vl m delta
  | Ointoffloat => exact Conversion.eval_shift_stack ge sp .intOfFloat vl m delta
  | Ofloatofint => exact Conversion.eval_shift_stack ge sp .floatOfInt vl m delta
  | Ointofsingle => exact Conversion.eval_shift_stack ge sp .intOfSingle vl m delta
  | Osingleofint => exact Conversion.eval_shift_stack ge sp .singleOfInt vl m delta
  | Olongoffloat => exact Conversion.eval_shift_stack ge sp .longOfFloat vl m delta
  | Ofloatoflong => exact Conversion.eval_shift_stack ge sp .floatOfLong vl m delta
  | Olongofsingle => exact Conversion.eval_shift_stack ge sp .longOfSingle vl m delta
  | Osingleoflong => exact Conversion.eval_shift_stack ge sp .singleOfLong vl m delta
  | Ocmp cond => exact eval_cmp_shift_stack ge sp cond vl m delta
  | Osel cond ty => exact eval_select_shift_stack ge sp cond ty vl m delta

/-! ### Offsetting addressing modes -/

/-- `Op.offset_addressing_total`. -/
def offset_addressing_total (addr : Addressing) (delta : Int) : Addressing :=
  match addr with
  | .Aindexed n => .Aindexed (n + delta)
  | .Aindexed2 n => .Aindexed2 (n + delta)
  | .Ascaled sc n => .Ascaled sc (n + delta)
  | .Aindexed2scaled sc n => .Aindexed2scaled sc (n + delta)
  | .Aglobal id n => .Aglobal id (POfs.add n (POfs.repr delta))
  | .Abased id n => .Abased id (POfs.add n (POfs.repr delta))
  | .Abasedscaled sc id n =>
      .Abasedscaled sc id (POfs.add n (POfs.repr delta))
  | .Ainstack n => .Ainstack (POfs.add n (POfs.repr delta))

/-- `Op.offset_addressing`. -/
def offset_addressing (addr : Addressing) (delta : Int) : Option Addressing :=
  let addr' := offset_addressing_total addr delta
  if addressing_valid addr' then some addr' else none

private theorem i32_add_reprs (x y : Int) :
    I32.add (I32.repr x) (I32.repr y) = I32.repr (x + y) :=
  (BitVec.ofInt_add x y).symm

private theorem i64_add_reprs (x y : Int) :
    I64.add (I64.repr x) (I64.repr y) = I64.repr (x + y) :=
  (BitVec.ofInt_add x y).symm

private theorem add_offset32 (x : Val) (ofs delta : Int) :
    Val.add x (.Vint (I32.repr (ofs + delta))) =
      Val.add (Val.add x (.Vint (I32.repr ofs)))
        (.Vint (I32.repr delta)) := by
  have hv : (.Vint (I32.repr (ofs + delta)) : Val) =
      Val.add (.Vint (I32.repr ofs)) (.Vint (I32.repr delta)) :=
    congrArg Val.Vint (i32_add_reprs ofs delta).symm
  rw [hv]
  exact (Val.add_assoc _ _ _).symm

private theorem add_offset64 (x : Val) (ofs delta : Int) :
    Val.addl x (.Vlong (I64.repr (ofs + delta))) =
      Val.addl (Val.addl x (.Vlong (I64.repr ofs)))
        (.Vlong (I64.repr delta)) := by
  have hv : (.Vlong (I64.repr (ofs + delta)) : Val) =
      Val.addl (.Vlong (I64.repr ofs)) (.Vlong (I64.repr delta)) :=
    congrArg Val.Vlong (i64_add_reprs ofs delta).symm
  rw [hv]
  exact (Val.addl_assoc _ _ _).symm

private theorem symbol_offset64 {F V : Type u} (ge : Genv.T F V)
    (id : Ident) (ofs : Ptrofs) (delta : Int) :
    Genv.symbol_address ge id (POfs.add ofs (POfs.repr delta)) =
      Val.addl (Genv.symbol_address ge id ofs) (.Vlong (I64.repr delta)) := by
  change Genv.symbol_address ge id (POfs.add ofs (I64.repr delta)) = _
  simpa only [POfs.of_int64_eq] using
    Genv.shift_symbol_address_64 ge id ofs (I64.repr delta) rfl

private theorem offset_ptr_addl (sp : Val) (ofs : Ptrofs) (delta : Int) :
    Val.offset_ptr sp (POfs.add ofs (POfs.repr delta)) =
      Val.addl (Val.offset_ptr sp ofs) (.Vlong (I64.repr delta)) := by
  cases sp <;> simp [Val.offset_ptr, Val.addl, POfs.repr,
    POfs.of_int64_eq, POfs.add_assoc, Archi.ptr64]

/-- `Op.eval_offset_addressing_total_32`. -/
theorem eval_offset_addressing_total_32 {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (addr : Addressing) (args : List Val) (delta : Int) (v : Val)
    (h : eval_addressing32 ge sp addr args = some v) :
    eval_addressing32 ge sp (offset_addressing_total addr delta) args =
      some (Val.add v (.Vint (I32.repr delta))) := by
  cases addr with
  | Aindexed ofs =>
      cases args with
      | nil => simp [eval_addressing32] at h
      | cons v₁ tail =>
          cases tail with
          | nil =>
              simp only [eval_addressing32, Option.some.injEq] at h
              subst v
              exact congrArg some (add_offset32 v₁ ofs delta)
          | cons v₂ tail => simp [eval_addressing32] at h
  | Aindexed2 ofs =>
      cases args with
      | nil => simp [eval_addressing32] at h
      | cons v₁ tail =>
          cases tail with
          | nil => simp [eval_addressing32] at h
          | cons v₂ tail =>
              cases tail with
              | nil =>
                  simp only [eval_addressing32, Option.some.injEq] at h
                  subst v
                  exact congrArg some
                    (add_offset32 (Val.add v₁ v₂) ofs delta)
              | cons v₃ tail => simp [eval_addressing32] at h
  | Ascaled sc ofs =>
      cases args with
      | nil => simp [eval_addressing32] at h
      | cons v₁ tail =>
          cases tail with
          | nil =>
              simp only [eval_addressing32, Option.some.injEq] at h
              subst v
              exact congrArg some
                (add_offset32 (Val.mul v₁ (.Vint (I32.repr sc))) ofs delta)
          | cons v₂ tail => simp [eval_addressing32] at h
  | Aindexed2scaled sc ofs =>
      cases args with
      | nil => simp [eval_addressing32] at h
      | cons v₁ tail =>
          cases tail with
          | nil => simp [eval_addressing32] at h
          | cons v₂ tail =>
              cases tail with
              | nil =>
                  simp only [eval_addressing32, Option.some.injEq] at h
                  subst v
                  apply congrArg some
                  simpa only [Val.add_assoc] using
                    add_offset32
                      (Val.add v₁ (Val.mul v₂ (.Vint (I32.repr sc))))
                      ofs delta
              | cons v₃ tail => simp [eval_addressing32] at h
  | Aglobal id ofs =>
      cases args with
      | nil => simp [eval_addressing32, Archi.ptr64] at h
      | cons v₁ tail =>
          cases tail with
          | nil => simp [eval_addressing32] at h
          | cons v₂ tail => cases tail <;> simp [eval_addressing32] at h
  | Abased id ofs =>
      cases args with
      | nil => simp [eval_addressing32] at h
      | cons v₁ tail =>
          cases tail with
          | nil => simp [eval_addressing32, Archi.ptr64] at h
          | cons v₂ tail => cases tail <;> simp [eval_addressing32] at h
  | Abasedscaled sc id ofs =>
      cases args with
      | nil => simp [eval_addressing32] at h
      | cons v₁ tail =>
          cases tail with
          | nil => simp [eval_addressing32, Archi.ptr64] at h
          | cons v₂ tail => cases tail <;> simp [eval_addressing32] at h
  | Ainstack ofs =>
      cases args with
      | nil => simp [eval_addressing32, Archi.ptr64] at h
      | cons v₁ tail =>
          cases tail with
          | nil => simp [eval_addressing32] at h
          | cons v₂ tail => cases tail <;> simp [eval_addressing32] at h

/-- `Op.eval_offset_addressing_total_64`. -/
theorem eval_offset_addressing_total_64 {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (addr : Addressing) (args : List Val) (delta : Int) (v : Val)
    (h : eval_addressing64 ge sp addr args = some v) :
    eval_addressing64 ge sp (offset_addressing_total addr delta) args =
      some (Val.addl v (.Vlong (I64.repr delta))) := by
  cases addr with
  | Aindexed ofs =>
      cases args with
      | nil => simp [eval_addressing64] at h
      | cons v₁ tail =>
          cases tail with
          | nil =>
              simp only [eval_addressing64, Option.some.injEq] at h
              subst v
              exact congrArg some (add_offset64 v₁ ofs delta)
          | cons v₂ tail => simp [eval_addressing64] at h
  | Aindexed2 ofs =>
      cases args with
      | nil => simp [eval_addressing64] at h
      | cons v₁ tail =>
          cases tail with
          | nil => simp [eval_addressing64] at h
          | cons v₂ tail =>
              cases tail with
              | nil =>
                  simp only [eval_addressing64, Option.some.injEq] at h
                  subst v
                  exact congrArg some
                    (add_offset64 (Val.addl v₁ v₂) ofs delta)
              | cons v₃ tail => simp [eval_addressing64] at h
  | Ascaled sc ofs =>
      cases args with
      | nil => simp [eval_addressing64] at h
      | cons v₁ tail =>
          cases tail with
          | nil =>
              simp only [eval_addressing64, Option.some.injEq] at h
              subst v
              exact congrArg some
                (add_offset64 (Val.mull v₁ (.Vlong (I64.repr sc))) ofs delta)
          | cons v₂ tail => simp [eval_addressing64] at h
  | Aindexed2scaled sc ofs =>
      cases args with
      | nil => simp [eval_addressing64] at h
      | cons v₁ tail =>
          cases tail with
          | nil => simp [eval_addressing64] at h
          | cons v₂ tail =>
              cases tail with
              | nil =>
                  simp only [eval_addressing64, Option.some.injEq] at h
                  subst v
                  apply congrArg some
                  simpa only [Val.addl_assoc] using
                    add_offset64
                      (Val.addl v₁ (Val.mull v₂ (.Vlong (I64.repr sc))))
                      ofs delta
              | cons v₃ tail => simp [eval_addressing64] at h
  | Aglobal id ofs =>
      cases args with
      | nil =>
          simp only [eval_addressing64, Archi.ptr64, if_true,
            Option.some.injEq] at h ⊢
          subst v
          exact congrArg some (symbol_offset64 ge id ofs delta)
      | cons v tail => simp [eval_addressing64] at h
  | Abased id ofs => simp [eval_addressing64] at h
  | Abasedscaled sc id ofs => simp [eval_addressing64] at h
  | Ainstack ofs =>
      cases args with
      | nil =>
          simp only [eval_addressing64, Archi.ptr64, if_true,
            Option.some.injEq] at h ⊢
          subst v
          exact congrArg some (offset_ptr_addl sp ofs delta)
      | cons v tail => simp [eval_addressing64] at h

/-- `Op.eval_offset_addressing`. -/
theorem eval_offset_addressing {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (addr : Addressing) (args : List Val) (delta : Int)
    (addr' : Addressing) (v : Val)
    (_hoffset : offset_addressing addr delta = some addr')
    (_heval : eval_addressing ge sp addr args = some v)
    (hptr : Archi.ptr64 = false) :
    eval_addressing ge sp addr' args =
      some (Val.add v (.Vint (I32.repr delta))) := by
  simp [Archi.ptr64] at hptr

/-! ### Operation analyses -/

/-- `Op.is_trivial_op`. -/
def is_trivial_op : Operation → Bool
  | .Omove | .Ointconst _ | .Olongconst _ => true
  | .Olea (.Aglobal _ _) | .Olea (.Ainstack _) => true
  | .Oleal (.Aglobal _ _) | .Oleal (.Ainstack _) => true
  | _ => false

/-- `Op.condition_depends_on_memory`. -/
def condition_depends_on_memory : Condition → Bool
  | .Ccompu _ | .Ccompuimm _ _ => !Archi.ptr64
  | .Ccomplu _ | .Ccompluimm _ _ => Archi.ptr64
  | _ => false

/-- `Op.op_depends_on_memory`. -/
def op_depends_on_memory : Operation → Bool
  | .Ocmp c | .Osel c _ => condition_depends_on_memory c
  | _ => false

private theorem cmpu_bool_memory_irrel (validPtr : Block → Int → Bool)
    (c : Comparison) (v₁ v₂ : Val) :
    Val.cmpu_bool validPtr c v₁ v₂ =
      Val.cmpu_bool (fun _ _ => false) c v₁ v₂ := by
  cases v₁ <;> cases v₂ <;>
    simp [Val.cmpu_bool, Archi.ptr64]

/-- `Op.condition_depends_on_memory_correct`. -/
theorem condition_depends_on_memory_correct (c : Condition) (args : List Val)
    (m₁ m₂ : Mem) (h : condition_depends_on_memory c = false) :
    eval_condition c args m₁ = eval_condition c args m₂ := by
  cases c <;>
    (cases args with
    | nil =>
        simp_all [condition_depends_on_memory, eval_condition, Archi.ptr64]
    | cons v₁ tail =>
        cases tail with
        | nil =>
            simp_all [condition_depends_on_memory, eval_condition, Archi.ptr64,
              cmpu_bool_memory_irrel]
        | cons v₂ tail =>
            cases tail with
            | nil =>
                simp_all [condition_depends_on_memory, eval_condition,
                  Archi.ptr64, cmpu_bool_memory_irrel]
            | cons v₃ tail =>
                simp_all [condition_depends_on_memory, eval_condition,
                  Archi.ptr64])

private theorem IntUnary.eval_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : IntUnary) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp op.operation vl m₁ =
      eval_operation ge sp op.operation vl m₂ :=
  (op.eval_operation_eq ge sp vl m₁).trans
    (op.eval_operation_eq ge sp vl m₂).symm

private theorem IntBinary.eval_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : IntBinary) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp op.operation vl m₁ =
      eval_operation ge sp op.operation vl m₂ :=
  (op.eval_operation_eq ge sp vl m₁).trans
    (op.eval_operation_eq ge sp vl m₂).symm

private theorem IntPartial.eval_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : IntPartial) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp op.operation vl m₁ =
      eval_operation ge sp op.operation vl m₂ :=
  (op.eval_operation_eq ge sp vl m₁).trans
    (op.eval_operation_eq ge sp vl m₂).symm

private theorem Nullary.eval_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : Nullary) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp op.operation vl m₁ =
      eval_operation ge sp op.operation vl m₂ :=
  (op.eval_operation_eq ge sp vl m₁).trans
    (op.eval_operation_eq ge sp vl m₂).symm

private theorem LongUnary.eval_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : LongUnary) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp op.operation vl m₁ =
      eval_operation ge sp op.operation vl m₂ :=
  (op.eval_operation_eq ge sp vl m₁).trans
    (op.eval_operation_eq ge sp vl m₂).symm

private theorem LongBinary.eval_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : LongBinary) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp op.operation vl m₁ =
      eval_operation ge sp op.operation vl m₂ :=
  (op.eval_operation_eq ge sp vl m₁).trans
    (op.eval_operation_eq ge sp vl m₂).symm

private theorem LongPartial.eval_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : LongPartial) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp op.operation vl m₁ =
      eval_operation ge sp op.operation vl m₂ :=
  (op.eval_operation_eq ge sp vl m₁).trans
    (op.eval_operation_eq ge sp vl m₂).symm

private theorem LongShift.eval_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : LongShift) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp op.operation vl m₁ =
      eval_operation ge sp op.operation vl m₂ :=
  (op.eval_operation_eq ge sp vl m₁).trans
    (op.eval_operation_eq ge sp vl m₂).symm

private theorem WordUnary.eval_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : WordUnary) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp op.operation vl m₁ =
      eval_operation ge sp op.operation vl m₂ :=
  (op.eval_operation_eq ge sp vl m₁).trans
    (op.eval_operation_eq ge sp vl m₂).symm

private theorem FloatUnary.eval_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : FloatUnary) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp op.operation vl m₁ =
      eval_operation ge sp op.operation vl m₂ :=
  (op.eval_operation_eq ge sp vl m₁).trans
    (op.eval_operation_eq ge sp vl m₂).symm

private theorem FloatBinary.eval_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : FloatBinary) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp op.operation vl m₁ =
      eval_operation ge sp op.operation vl m₂ :=
  (op.eval_operation_eq ge sp vl m₁).trans
    (op.eval_operation_eq ge sp vl m₂).symm

private theorem SingleUnary.eval_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : SingleUnary) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp op.operation vl m₁ =
      eval_operation ge sp op.operation vl m₂ :=
  (op.eval_operation_eq ge sp vl m₁).trans
    (op.eval_operation_eq ge sp vl m₂).symm

private theorem SingleBinary.eval_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : SingleBinary) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp op.operation vl m₁ =
      eval_operation ge sp op.operation vl m₂ :=
  (op.eval_operation_eq ge sp vl m₁).trans
    (op.eval_operation_eq ge sp vl m₂).symm

private theorem FloatCast.eval_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : FloatCast) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp op.operation vl m₁ =
      eval_operation ge sp op.operation vl m₂ :=
  (op.eval_operation_eq ge sp vl m₁).trans
    (op.eval_operation_eq ge sp vl m₂).symm

private theorem Conversion.eval_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : Conversion) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp op.operation vl m₁ =
      eval_operation ge sp op.operation vl m₂ :=
  (op.eval_operation_eq ge sp vl m₁).trans
    (op.eval_operation_eq ge sp vl m₂).symm

private theorem eval_move_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp .Omove vl m₁ = eval_operation ge sp .Omove vl m₂ := by
  cases vl with
  | nil => rfl
  | cons v tail => cases tail <;> rfl

private theorem eval_shrx_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (n : Int32) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp (.Oshrximm n) vl m₁ =
      eval_operation ge sp (.Oshrximm n) vl m₂ := by
  cases vl with
  | nil => rfl
  | cons v tail => cases tail <;> rfl

private theorem eval_shrxl_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (n : Int32) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp (.Oshrxlimm n) vl m₁ =
      eval_operation ge sp (.Oshrxlimm n) vl m₂ := by
  cases vl with
  | nil => rfl
  | cons v tail => cases tail <;> rfl

private theorem eval_makelong_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp .Omakelong vl m₁ =
      eval_operation ge sp .Omakelong vl m₂ := by
  cases vl with
  | nil => rfl
  | cons v₁ tail =>
      cases tail with
      | nil => rfl
      | cons v₂ tail => cases tail <;> rfl

private theorem eval_lea32_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (addr : Addressing) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp (.Olea addr) vl m₁ =
      eval_operation ge sp (.Olea addr) vl m₂ := by
  cases vl <;> rfl

private theorem eval_lea64_memory_irrel {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (addr : Addressing) (vl : List Val) (m₁ m₂ : Mem) :
    eval_operation ge sp (.Oleal addr) vl m₁ =
      eval_operation ge sp (.Oleal addr) vl m₂ := by
  cases vl <;> rfl

private theorem eval_cmp_eq {F V : Type u} (ge : Genv.T F V) (sp : Val)
    (cond : Condition) (vl : List Val) (m : Mem) :
    eval_operation ge sp (.Ocmp cond) vl m =
      some (Val.of_optbool (eval_condition cond vl m)) := by
  cases vl <;> rfl

private theorem eval_select_eq {F V : Type u} (ge : Genv.T F V) (sp : Val)
    (cond : Condition) (ty : Typ) (vl : List Val) (m : Mem) :
    eval_operation ge sp (.Osel cond ty) vl m =
      evalSelectList (fun args => eval_condition cond args m) ty vl := by
  cases vl with
  | nil => rfl
  | cons v₁ tail => cases tail <;> rfl

/-- `Op.op_depends_on_memory_correct`. -/
theorem op_depends_on_memory_correct {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : Operation) (args : List Val) (m₁ m₂ : Mem)
    (h : op_depends_on_memory op = false) :
    eval_operation ge sp op args m₁ = eval_operation ge sp op args m₂ := by
  cases op with
  | Omove => exact eval_move_memory_irrel ge sp args m₁ m₂
  | Ointconst n => exact Nullary.eval_memory_irrel ge sp (.int n) args m₁ m₂
  | Olongconst n => exact Nullary.eval_memory_irrel ge sp (.long n) args m₁ m₂
  | Ofloatconst n => exact Nullary.eval_memory_irrel ge sp (.float n) args m₁ m₂
  | Osingleconst n => exact Nullary.eval_memory_irrel ge sp (.single n) args m₁ m₂
  | Oindirectsymbol id => exact Nullary.eval_memory_irrel ge sp (.symbol id) args m₁ m₂
  | Ocast8signed => exact IntUnary.eval_memory_irrel ge sp .sign8 args m₁ m₂
  | Ocast8unsigned => exact IntUnary.eval_memory_irrel ge sp .zero8 args m₁ m₂
  | Ocast16signed => exact IntUnary.eval_memory_irrel ge sp .sign16 args m₁ m₂
  | Ocast16unsigned => exact IntUnary.eval_memory_irrel ge sp .zero16 args m₁ m₂
  | Oneg => exact IntUnary.eval_memory_irrel ge sp .neg args m₁ m₂
  | Osub => exact IntBinary.eval_memory_irrel ge sp .sub args m₁ m₂
  | Omul => exact IntBinary.eval_memory_irrel ge sp .mul args m₁ m₂
  | Omulimm n => exact IntUnary.eval_memory_irrel ge sp (.mulImm n) args m₁ m₂
  | Omulhs => exact IntBinary.eval_memory_irrel ge sp .mulhs args m₁ m₂
  | Omulhu => exact IntBinary.eval_memory_irrel ge sp .mulhu args m₁ m₂
  | Odiv => exact IntPartial.eval_memory_irrel ge sp .divs args m₁ m₂
  | Odivu => exact IntPartial.eval_memory_irrel ge sp .divu args m₁ m₂
  | Omod => exact IntPartial.eval_memory_irrel ge sp .mods args m₁ m₂
  | Omodu => exact IntPartial.eval_memory_irrel ge sp .modu args m₁ m₂
  | Oand => exact IntBinary.eval_memory_irrel ge sp .and args m₁ m₂
  | Oandimm n => exact IntUnary.eval_memory_irrel ge sp (.andImm n) args m₁ m₂
  | Oor => exact IntBinary.eval_memory_irrel ge sp .or args m₁ m₂
  | Oorimm n => exact IntUnary.eval_memory_irrel ge sp (.orImm n) args m₁ m₂
  | Oxor => exact IntBinary.eval_memory_irrel ge sp .xor args m₁ m₂
  | Oxorimm n => exact IntUnary.eval_memory_irrel ge sp (.xorImm n) args m₁ m₂
  | Onot => exact IntUnary.eval_memory_irrel ge sp .not args m₁ m₂
  | Oshl => exact IntBinary.eval_memory_irrel ge sp .shl args m₁ m₂
  | Oshlimm n => exact IntUnary.eval_memory_irrel ge sp (.shlImm n) args m₁ m₂
  | Oshr => exact IntBinary.eval_memory_irrel ge sp .shr args m₁ m₂
  | Oshrimm n => exact IntUnary.eval_memory_irrel ge sp (.shrImm n) args m₁ m₂
  | Oshrximm n => exact eval_shrx_memory_irrel ge sp n args m₁ m₂
  | Oshru => exact IntBinary.eval_memory_irrel ge sp .shru args m₁ m₂
  | Oshruimm n => exact IntUnary.eval_memory_irrel ge sp (.shruImm n) args m₁ m₂
  | Ororimm n => exact IntUnary.eval_memory_irrel ge sp (.rorImm n) args m₁ m₂
  | Oshldimm n => exact IntBinary.eval_memory_irrel ge sp (.shld n) args m₁ m₂
  | Olea addr => exact eval_lea32_memory_irrel ge sp addr args m₁ m₂
  | Omakelong => exact eval_makelong_memory_irrel ge sp args m₁ m₂
  | Olowlong => exact WordUnary.eval_memory_irrel ge sp .low args m₁ m₂
  | Ohighlong => exact WordUnary.eval_memory_irrel ge sp .high args m₁ m₂
  | Ocast32signed => exact WordUnary.eval_memory_irrel ge sp .signed args m₁ m₂
  | Ocast32unsigned => exact WordUnary.eval_memory_irrel ge sp .unsigned args m₁ m₂
  | Onegl => exact LongUnary.eval_memory_irrel ge sp .neg args m₁ m₂
  | Oaddlimm n => exact LongUnary.eval_memory_irrel ge sp (.addImm n) args m₁ m₂
  | Osubl => exact LongBinary.eval_memory_irrel ge sp .sub args m₁ m₂
  | Omull => exact LongBinary.eval_memory_irrel ge sp .mul args m₁ m₂
  | Omullimm n => exact LongUnary.eval_memory_irrel ge sp (.mulImm n) args m₁ m₂
  | Omullhs => exact LongBinary.eval_memory_irrel ge sp .mulhs args m₁ m₂
  | Omullhu => exact LongBinary.eval_memory_irrel ge sp .mulhu args m₁ m₂
  | Odivl => exact LongPartial.eval_memory_irrel ge sp .divs args m₁ m₂
  | Odivlu => exact LongPartial.eval_memory_irrel ge sp .divu args m₁ m₂
  | Omodl => exact LongPartial.eval_memory_irrel ge sp .mods args m₁ m₂
  | Omodlu => exact LongPartial.eval_memory_irrel ge sp .modu args m₁ m₂
  | Oandl => exact LongBinary.eval_memory_irrel ge sp .and args m₁ m₂
  | Oandlimm n => exact LongUnary.eval_memory_irrel ge sp (.andImm n) args m₁ m₂
  | Oorl => exact LongBinary.eval_memory_irrel ge sp .or args m₁ m₂
  | Oorlimm n => exact LongUnary.eval_memory_irrel ge sp (.orImm n) args m₁ m₂
  | Oxorl => exact LongBinary.eval_memory_irrel ge sp .xor args m₁ m₂
  | Oxorlimm n => exact LongUnary.eval_memory_irrel ge sp (.xorImm n) args m₁ m₂
  | Onotl => exact LongUnary.eval_memory_irrel ge sp .not args m₁ m₂
  | Oshll => exact LongShift.eval_memory_irrel ge sp .shl args m₁ m₂
  | Oshllimm n => exact LongUnary.eval_memory_irrel ge sp (.shlImm n) args m₁ m₂
  | Oshrl => exact LongShift.eval_memory_irrel ge sp .shr args m₁ m₂
  | Oshrlimm n => exact LongUnary.eval_memory_irrel ge sp (.shrImm n) args m₁ m₂
  | Oshrxlimm n => exact eval_shrxl_memory_irrel ge sp n args m₁ m₂
  | Oshrlu => exact LongShift.eval_memory_irrel ge sp .shru args m₁ m₂
  | Oshrluimm n => exact LongUnary.eval_memory_irrel ge sp (.shruImm n) args m₁ m₂
  | Ororlimm n => exact LongUnary.eval_memory_irrel ge sp (.rorImm n) args m₁ m₂
  | Oleal addr => exact eval_lea64_memory_irrel ge sp addr args m₁ m₂
  | Onegf => exact FloatUnary.eval_memory_irrel ge sp .neg args m₁ m₂
  | Oabsf => exact FloatUnary.eval_memory_irrel ge sp .abs args m₁ m₂
  | Oaddf => exact FloatBinary.eval_memory_irrel ge sp .add args m₁ m₂
  | Osubf => exact FloatBinary.eval_memory_irrel ge sp .sub args m₁ m₂
  | Omulf => exact FloatBinary.eval_memory_irrel ge sp .mul args m₁ m₂
  | Odivf => exact FloatBinary.eval_memory_irrel ge sp .div args m₁ m₂
  | Omaxf => exact FloatBinary.eval_memory_irrel ge sp .max args m₁ m₂
  | Ominf => exact FloatBinary.eval_memory_irrel ge sp .min args m₁ m₂
  | Onegfs => exact SingleUnary.eval_memory_irrel ge sp .neg args m₁ m₂
  | Oabsfs => exact SingleUnary.eval_memory_irrel ge sp .abs args m₁ m₂
  | Oaddfs => exact SingleBinary.eval_memory_irrel ge sp .add args m₁ m₂
  | Osubfs => exact SingleBinary.eval_memory_irrel ge sp .sub args m₁ m₂
  | Omulfs => exact SingleBinary.eval_memory_irrel ge sp .mul args m₁ m₂
  | Odivfs => exact SingleBinary.eval_memory_irrel ge sp .div args m₁ m₂
  | Osingleoffloat => exact FloatCast.eval_memory_irrel ge sp .singleOfFloat args m₁ m₂
  | Ofloatofsingle => exact FloatCast.eval_memory_irrel ge sp .floatOfSingle args m₁ m₂
  | Ointoffloat => exact Conversion.eval_memory_irrel ge sp .intOfFloat args m₁ m₂
  | Ofloatofint => exact Conversion.eval_memory_irrel ge sp .floatOfInt args m₁ m₂
  | Ointofsingle => exact Conversion.eval_memory_irrel ge sp .intOfSingle args m₁ m₂
  | Osingleofint => exact Conversion.eval_memory_irrel ge sp .singleOfInt args m₁ m₂
  | Olongoffloat => exact Conversion.eval_memory_irrel ge sp .longOfFloat args m₁ m₂
  | Ofloatoflong => exact Conversion.eval_memory_irrel ge sp .floatOfLong args m₁ m₂
  | Olongofsingle => exact Conversion.eval_memory_irrel ge sp .longOfSingle args m₁ m₂
  | Osingleoflong => exact Conversion.eval_memory_irrel ge sp .singleOfLong args m₁ m₂
  | Ocmp cond =>
      change condition_depends_on_memory cond = false at h
      rw [eval_cmp_eq ge sp cond args m₁, eval_cmp_eq ge sp cond args m₂,
        condition_depends_on_memory_correct cond args m₁ m₂ h]
  | Osel cond ty =>
      change condition_depends_on_memory cond = false at h
      rw [eval_select_eq ge sp cond ty args m₁,
        eval_select_eq ge sp cond ty args m₂]
      cases args with
      | nil => rfl
      | cons v₁ tail =>
          cases tail with
          | nil => rfl
          | cons v₂ rest =>
              simp only [evalSelectList]
              rw [condition_depends_on_memory_correct cond rest m₁ m₂ h]

/-! ### Global variables mentioned by operations -/

/-- `Op.globals_addressing`. -/
def globals_addressing : Addressing → List Ident
  | .Aglobal id _ | .Abased id _ | .Abasedscaled _ id _ => [id]
  | _ => []

/-- `Op.globals_operation`. -/
def globals_operation : Operation → List Ident
  | .Oindirectsymbol id => [id]
  | .Olea addr | .Oleal addr => globals_addressing addr
  | _ => []

/-! ## Invariance under global-environment transformations -/

private theorem symbol_address_preserved {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂)
    (agreeOnSymbols : ∀ id, Genv.find_symbol ge₂ id = Genv.find_symbol ge₁ id)
    (id : Ident) (ofs : Ptrofs) :
    Genv.symbol_address ge₂ id ofs = Genv.symbol_address ge₁ id ofs := by
  simp only [Genv.symbol_address, agreeOnSymbols id]

/-- `Op.eval_addressing32_preserved`. -/
theorem eval_addressing32_preserved {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂)
    (_agreeOnSymbols : ∀ id, Genv.find_symbol ge₂ id = Genv.find_symbol ge₁ id)
    (sp : Val) (addr : Addressing) (vl : List Val) :
    eval_addressing32 ge₂ sp addr vl = eval_addressing32 ge₁ sp addr vl := by
  cases addr <;>
    (cases vl with
    | nil => simp [eval_addressing32, Archi.ptr64]
    | cons v₁ tail =>
        cases tail with
        | nil => simp [eval_addressing32, Archi.ptr64]
        | cons v₂ tail => cases tail <;> rfl)

/-- `Op.eval_addressing64_preserved`. -/
theorem eval_addressing64_preserved {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂)
    (agreeOnSymbols : ∀ id, Genv.find_symbol ge₂ id = Genv.find_symbol ge₁ id)
    (sp : Val) (addr : Addressing) (vl : List Val) :
    eval_addressing64 ge₂ sp addr vl = eval_addressing64 ge₁ sp addr vl := by
  cases addr <;>
    (cases vl with
    | nil =>
        simp [eval_addressing64, Archi.ptr64,
          symbol_address_preserved ge₁ ge₂ agreeOnSymbols]
    | cons v₁ tail =>
        cases tail with
        | nil => rfl
        | cons v₂ tail => cases tail <;> rfl)

/-- `Op.eval_addressing_preserved`. -/
theorem eval_addressing_preserved {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂)
    (agreeOnSymbols : ∀ id, Genv.find_symbol ge₂ id = Genv.find_symbol ge₁ id)
    (sp : Val) (addr : Addressing) (vl : List Val) :
    eval_addressing ge₂ sp addr vl = eval_addressing ge₁ sp addr vl := by
  simpa [eval_addressing, Archi.ptr64] using
    eval_addressing64_preserved ge₁ ge₂ agreeOnSymbols sp addr vl

private theorem eval_operation_preserved_of_common
    {F₁ F₂ V₁ V₂ : Type u}
    {ge₁ : Genv.T F₁ V₁} {ge₂ : Genv.T F₂ V₂}
    {sp : Val} {op : Operation} {vl : List Val} {m : Mem} {rhs : Option Val}
    (h₂ : eval_operation ge₂ sp op vl m = rhs)
    (h₁ : eval_operation ge₁ sp op vl m = rhs) :
    eval_operation ge₂ sp op vl m = eval_operation ge₁ sp op vl m :=
  h₂.trans h₁.symm

private theorem Nullary.eval_preserved {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂)
    (sp : Val) (op : Nullary) (vl : List Val) (m : Mem)
    (hresult : op.result ge₂ = op.result ge₁) :
    eval_operation ge₂ sp op.operation vl m =
      eval_operation ge₁ sp op.operation vl m := by
  rw [op.eval_operation_eq ge₂, op.eval_operation_eq ge₁, hresult]

private theorem eval_move_preserved {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂)
    (sp : Val) (vl : List Val) (m : Mem) :
    eval_operation ge₂ sp .Omove vl m = eval_operation ge₁ sp .Omove vl m := by
  cases vl with
  | nil => rfl
  | cons v tail => cases tail <;> rfl

private theorem eval_shrx_preserved {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂)
    (sp : Val) (n : Int32) (vl : List Val) (m : Mem) :
    eval_operation ge₂ sp (.Oshrximm n) vl m =
      eval_operation ge₁ sp (.Oshrximm n) vl m := by
  cases vl with
  | nil => rfl
  | cons v tail => cases tail <;> rfl

private theorem eval_shrxl_preserved {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂)
    (sp : Val) (n : Int32) (vl : List Val) (m : Mem) :
    eval_operation ge₂ sp (.Oshrxlimm n) vl m =
      eval_operation ge₁ sp (.Oshrxlimm n) vl m := by
  cases vl with
  | nil => rfl
  | cons v tail => cases tail <;> rfl

private theorem eval_makelong_preserved {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂)
    (sp : Val) (vl : List Val) (m : Mem) :
    eval_operation ge₂ sp .Omakelong vl m =
      eval_operation ge₁ sp .Omakelong vl m := by
  cases vl with
  | nil => rfl
  | cons v₁ tail =>
      cases tail with
      | nil => rfl
      | cons v₂ rest => cases rest <;> rfl

private theorem eval_lea32_preserved {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂)
    (agreeOnSymbols : ∀ id, Genv.find_symbol ge₂ id = Genv.find_symbol ge₁ id)
    (sp : Val) (addr : Addressing) (vl : List Val) (m : Mem) :
    eval_operation ge₂ sp (.Olea addr) vl m =
      eval_operation ge₁ sp (.Olea addr) vl m := by
  change eval_addressing32 ge₂ sp addr vl = eval_addressing32 ge₁ sp addr vl
  exact eval_addressing32_preserved ge₁ ge₂ agreeOnSymbols sp addr vl

private theorem eval_lea64_preserved {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂)
    (agreeOnSymbols : ∀ id, Genv.find_symbol ge₂ id = Genv.find_symbol ge₁ id)
    (sp : Val) (addr : Addressing) (vl : List Val) (m : Mem) :
    eval_operation ge₂ sp (.Oleal addr) vl m =
      eval_operation ge₁ sp (.Oleal addr) vl m := by
  change eval_addressing64 ge₂ sp addr vl = eval_addressing64 ge₁ sp addr vl
  exact eval_addressing64_preserved ge₁ ge₂ agreeOnSymbols sp addr vl

private theorem eval_cmp_preserved {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂)
    (sp : Val) (cond : Condition) (vl : List Val) (m : Mem) :
    eval_operation ge₂ sp (.Ocmp cond) vl m =
      eval_operation ge₁ sp (.Ocmp cond) vl m := by
  rw [eval_cmp_eq ge₂, eval_cmp_eq ge₁]

private theorem eval_select_preserved {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂)
    (sp : Val) (cond : Condition) (ty : Typ) (vl : List Val) (m : Mem) :
    eval_operation ge₂ sp (.Osel cond ty) vl m =
      eval_operation ge₁ sp (.Osel cond ty) vl m := by
  rw [eval_select_eq ge₂, eval_select_eq ge₁]

/-- `Op.eval_operation_preserved`. -/
theorem eval_operation_preserved {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂)
    (agreeOnSymbols : ∀ id, Genv.find_symbol ge₂ id = Genv.find_symbol ge₁ id)
    (sp : Val) (op : Operation) (vl : List Val) (m : Mem) :
    eval_operation ge₂ sp op vl m = eval_operation ge₁ sp op vl m := by
  cases op with
  | Omove => exact eval_move_preserved ge₁ ge₂ sp vl m
  | Ointconst n =>
      exact Nullary.eval_preserved ge₁ ge₂ sp (.int n) vl m rfl
  | Olongconst n =>
      exact Nullary.eval_preserved ge₁ ge₂ sp (.long n) vl m rfl
  | Ofloatconst n =>
      exact Nullary.eval_preserved ge₁ ge₂ sp (.float n) vl m rfl
  | Osingleconst n =>
      exact Nullary.eval_preserved ge₁ ge₂ sp (.single n) vl m rfl
  | Oindirectsymbol id =>
      exact Nullary.eval_preserved ge₁ ge₂ sp (.symbol id) vl m
        (symbol_address_preserved ge₁ ge₂ agreeOnSymbols id POfs.zero)
  | Ocast8signed =>
      exact eval_operation_preserved_of_common
        (IntUnary.eval_operation_eq ge₂ sp .sign8 vl m)
        (IntUnary.eval_operation_eq ge₁ sp .sign8 vl m)
  | Ocast8unsigned =>
      exact eval_operation_preserved_of_common
        (IntUnary.eval_operation_eq ge₂ sp .zero8 vl m)
        (IntUnary.eval_operation_eq ge₁ sp .zero8 vl m)
  | Ocast16signed =>
      exact eval_operation_preserved_of_common
        (IntUnary.eval_operation_eq ge₂ sp .sign16 vl m)
        (IntUnary.eval_operation_eq ge₁ sp .sign16 vl m)
  | Ocast16unsigned =>
      exact eval_operation_preserved_of_common
        (IntUnary.eval_operation_eq ge₂ sp .zero16 vl m)
        (IntUnary.eval_operation_eq ge₁ sp .zero16 vl m)
  | Oneg =>
      exact eval_operation_preserved_of_common
        (IntUnary.eval_operation_eq ge₂ sp .neg vl m)
        (IntUnary.eval_operation_eq ge₁ sp .neg vl m)
  | Osub =>
      exact eval_operation_preserved_of_common
        (IntBinary.eval_operation_eq ge₂ sp .sub vl m)
        (IntBinary.eval_operation_eq ge₁ sp .sub vl m)
  | Omul =>
      exact eval_operation_preserved_of_common
        (IntBinary.eval_operation_eq ge₂ sp .mul vl m)
        (IntBinary.eval_operation_eq ge₁ sp .mul vl m)
  | Omulimm n =>
      exact eval_operation_preserved_of_common
        (IntUnary.eval_operation_eq ge₂ sp (.mulImm n) vl m)
        (IntUnary.eval_operation_eq ge₁ sp (.mulImm n) vl m)
  | Omulhs =>
      exact eval_operation_preserved_of_common
        (IntBinary.eval_operation_eq ge₂ sp .mulhs vl m)
        (IntBinary.eval_operation_eq ge₁ sp .mulhs vl m)
  | Omulhu =>
      exact eval_operation_preserved_of_common
        (IntBinary.eval_operation_eq ge₂ sp .mulhu vl m)
        (IntBinary.eval_operation_eq ge₁ sp .mulhu vl m)
  | Odiv =>
      exact eval_operation_preserved_of_common
        (IntPartial.eval_operation_eq ge₂ sp .divs vl m)
        (IntPartial.eval_operation_eq ge₁ sp .divs vl m)
  | Odivu =>
      exact eval_operation_preserved_of_common
        (IntPartial.eval_operation_eq ge₂ sp .divu vl m)
        (IntPartial.eval_operation_eq ge₁ sp .divu vl m)
  | Omod =>
      exact eval_operation_preserved_of_common
        (IntPartial.eval_operation_eq ge₂ sp .mods vl m)
        (IntPartial.eval_operation_eq ge₁ sp .mods vl m)
  | Omodu =>
      exact eval_operation_preserved_of_common
        (IntPartial.eval_operation_eq ge₂ sp .modu vl m)
        (IntPartial.eval_operation_eq ge₁ sp .modu vl m)
  | Oand =>
      exact eval_operation_preserved_of_common
        (IntBinary.eval_operation_eq ge₂ sp .and vl m)
        (IntBinary.eval_operation_eq ge₁ sp .and vl m)
  | Oandimm n =>
      exact eval_operation_preserved_of_common
        (IntUnary.eval_operation_eq ge₂ sp (.andImm n) vl m)
        (IntUnary.eval_operation_eq ge₁ sp (.andImm n) vl m)
  | Oor =>
      exact eval_operation_preserved_of_common
        (IntBinary.eval_operation_eq ge₂ sp .or vl m)
        (IntBinary.eval_operation_eq ge₁ sp .or vl m)
  | Oorimm n =>
      exact eval_operation_preserved_of_common
        (IntUnary.eval_operation_eq ge₂ sp (.orImm n) vl m)
        (IntUnary.eval_operation_eq ge₁ sp (.orImm n) vl m)
  | Oxor =>
      exact eval_operation_preserved_of_common
        (IntBinary.eval_operation_eq ge₂ sp .xor vl m)
        (IntBinary.eval_operation_eq ge₁ sp .xor vl m)
  | Oxorimm n =>
      exact eval_operation_preserved_of_common
        (IntUnary.eval_operation_eq ge₂ sp (.xorImm n) vl m)
        (IntUnary.eval_operation_eq ge₁ sp (.xorImm n) vl m)
  | Onot =>
      exact eval_operation_preserved_of_common
        (IntUnary.eval_operation_eq ge₂ sp .not vl m)
        (IntUnary.eval_operation_eq ge₁ sp .not vl m)
  | Oshl =>
      exact eval_operation_preserved_of_common
        (IntBinary.eval_operation_eq ge₂ sp .shl vl m)
        (IntBinary.eval_operation_eq ge₁ sp .shl vl m)
  | Oshlimm n =>
      exact eval_operation_preserved_of_common
        (IntUnary.eval_operation_eq ge₂ sp (.shlImm n) vl m)
        (IntUnary.eval_operation_eq ge₁ sp (.shlImm n) vl m)
  | Oshr =>
      exact eval_operation_preserved_of_common
        (IntBinary.eval_operation_eq ge₂ sp .shr vl m)
        (IntBinary.eval_operation_eq ge₁ sp .shr vl m)
  | Oshrimm n =>
      exact eval_operation_preserved_of_common
        (IntUnary.eval_operation_eq ge₂ sp (.shrImm n) vl m)
        (IntUnary.eval_operation_eq ge₁ sp (.shrImm n) vl m)
  | Oshrximm n => exact eval_shrx_preserved ge₁ ge₂ sp n vl m
  | Oshru =>
      exact eval_operation_preserved_of_common
        (IntBinary.eval_operation_eq ge₂ sp .shru vl m)
        (IntBinary.eval_operation_eq ge₁ sp .shru vl m)
  | Oshruimm n =>
      exact eval_operation_preserved_of_common
        (IntUnary.eval_operation_eq ge₂ sp (.shruImm n) vl m)
        (IntUnary.eval_operation_eq ge₁ sp (.shruImm n) vl m)
  | Ororimm n =>
      exact eval_operation_preserved_of_common
        (IntUnary.eval_operation_eq ge₂ sp (.rorImm n) vl m)
        (IntUnary.eval_operation_eq ge₁ sp (.rorImm n) vl m)
  | Oshldimm n =>
      exact eval_operation_preserved_of_common
        (IntBinary.eval_operation_eq ge₂ sp (.shld n) vl m)
        (IntBinary.eval_operation_eq ge₁ sp (.shld n) vl m)
  | Olea addr => exact eval_lea32_preserved ge₁ ge₂ agreeOnSymbols sp addr vl m
  | Omakelong => exact eval_makelong_preserved ge₁ ge₂ sp vl m
  | Olowlong =>
      exact eval_operation_preserved_of_common
        (WordUnary.eval_operation_eq ge₂ sp .low vl m)
        (WordUnary.eval_operation_eq ge₁ sp .low vl m)
  | Ohighlong =>
      exact eval_operation_preserved_of_common
        (WordUnary.eval_operation_eq ge₂ sp .high vl m)
        (WordUnary.eval_operation_eq ge₁ sp .high vl m)
  | Ocast32signed =>
      exact eval_operation_preserved_of_common
        (WordUnary.eval_operation_eq ge₂ sp .signed vl m)
        (WordUnary.eval_operation_eq ge₁ sp .signed vl m)
  | Ocast32unsigned =>
      exact eval_operation_preserved_of_common
        (WordUnary.eval_operation_eq ge₂ sp .unsigned vl m)
        (WordUnary.eval_operation_eq ge₁ sp .unsigned vl m)
  | Onegl =>
      exact eval_operation_preserved_of_common
        (LongUnary.eval_operation_eq ge₂ sp .neg vl m)
        (LongUnary.eval_operation_eq ge₁ sp .neg vl m)
  | Oaddlimm n =>
      exact eval_operation_preserved_of_common
        (LongUnary.eval_operation_eq ge₂ sp (.addImm n) vl m)
        (LongUnary.eval_operation_eq ge₁ sp (.addImm n) vl m)
  | Osubl =>
      exact eval_operation_preserved_of_common
        (LongBinary.eval_operation_eq ge₂ sp .sub vl m)
        (LongBinary.eval_operation_eq ge₁ sp .sub vl m)
  | Omull =>
      exact eval_operation_preserved_of_common
        (LongBinary.eval_operation_eq ge₂ sp .mul vl m)
        (LongBinary.eval_operation_eq ge₁ sp .mul vl m)
  | Omullimm n =>
      exact eval_operation_preserved_of_common
        (LongUnary.eval_operation_eq ge₂ sp (.mulImm n) vl m)
        (LongUnary.eval_operation_eq ge₁ sp (.mulImm n) vl m)
  | Omullhs =>
      exact eval_operation_preserved_of_common
        (LongBinary.eval_operation_eq ge₂ sp .mulhs vl m)
        (LongBinary.eval_operation_eq ge₁ sp .mulhs vl m)
  | Omullhu =>
      exact eval_operation_preserved_of_common
        (LongBinary.eval_operation_eq ge₂ sp .mulhu vl m)
        (LongBinary.eval_operation_eq ge₁ sp .mulhu vl m)
  | Odivl =>
      exact eval_operation_preserved_of_common
        (LongPartial.eval_operation_eq ge₂ sp .divs vl m)
        (LongPartial.eval_operation_eq ge₁ sp .divs vl m)
  | Odivlu =>
      exact eval_operation_preserved_of_common
        (LongPartial.eval_operation_eq ge₂ sp .divu vl m)
        (LongPartial.eval_operation_eq ge₁ sp .divu vl m)
  | Omodl =>
      exact eval_operation_preserved_of_common
        (LongPartial.eval_operation_eq ge₂ sp .mods vl m)
        (LongPartial.eval_operation_eq ge₁ sp .mods vl m)
  | Omodlu =>
      exact eval_operation_preserved_of_common
        (LongPartial.eval_operation_eq ge₂ sp .modu vl m)
        (LongPartial.eval_operation_eq ge₁ sp .modu vl m)
  | Oandl =>
      exact eval_operation_preserved_of_common
        (LongBinary.eval_operation_eq ge₂ sp .and vl m)
        (LongBinary.eval_operation_eq ge₁ sp .and vl m)
  | Oandlimm n =>
      exact eval_operation_preserved_of_common
        (LongUnary.eval_operation_eq ge₂ sp (.andImm n) vl m)
        (LongUnary.eval_operation_eq ge₁ sp (.andImm n) vl m)
  | Oorl =>
      exact eval_operation_preserved_of_common
        (LongBinary.eval_operation_eq ge₂ sp .or vl m)
        (LongBinary.eval_operation_eq ge₁ sp .or vl m)
  | Oorlimm n =>
      exact eval_operation_preserved_of_common
        (LongUnary.eval_operation_eq ge₂ sp (.orImm n) vl m)
        (LongUnary.eval_operation_eq ge₁ sp (.orImm n) vl m)
  | Oxorl =>
      exact eval_operation_preserved_of_common
        (LongBinary.eval_operation_eq ge₂ sp .xor vl m)
        (LongBinary.eval_operation_eq ge₁ sp .xor vl m)
  | Oxorlimm n =>
      exact eval_operation_preserved_of_common
        (LongUnary.eval_operation_eq ge₂ sp (.xorImm n) vl m)
        (LongUnary.eval_operation_eq ge₁ sp (.xorImm n) vl m)
  | Onotl =>
      exact eval_operation_preserved_of_common
        (LongUnary.eval_operation_eq ge₂ sp .not vl m)
        (LongUnary.eval_operation_eq ge₁ sp .not vl m)
  | Oshll =>
      exact eval_operation_preserved_of_common
        (LongShift.eval_operation_eq ge₂ sp .shl vl m)
        (LongShift.eval_operation_eq ge₁ sp .shl vl m)
  | Oshllimm n =>
      exact eval_operation_preserved_of_common
        (LongUnary.eval_operation_eq ge₂ sp (.shlImm n) vl m)
        (LongUnary.eval_operation_eq ge₁ sp (.shlImm n) vl m)
  | Oshrl =>
      exact eval_operation_preserved_of_common
        (LongShift.eval_operation_eq ge₂ sp .shr vl m)
        (LongShift.eval_operation_eq ge₁ sp .shr vl m)
  | Oshrlimm n =>
      exact eval_operation_preserved_of_common
        (LongUnary.eval_operation_eq ge₂ sp (.shrImm n) vl m)
        (LongUnary.eval_operation_eq ge₁ sp (.shrImm n) vl m)
  | Oshrxlimm n => exact eval_shrxl_preserved ge₁ ge₂ sp n vl m
  | Oshrlu =>
      exact eval_operation_preserved_of_common
        (LongShift.eval_operation_eq ge₂ sp .shru vl m)
        (LongShift.eval_operation_eq ge₁ sp .shru vl m)
  | Oshrluimm n =>
      exact eval_operation_preserved_of_common
        (LongUnary.eval_operation_eq ge₂ sp (.shruImm n) vl m)
        (LongUnary.eval_operation_eq ge₁ sp (.shruImm n) vl m)
  | Ororlimm n =>
      exact eval_operation_preserved_of_common
        (LongUnary.eval_operation_eq ge₂ sp (.rorImm n) vl m)
        (LongUnary.eval_operation_eq ge₁ sp (.rorImm n) vl m)
  | Oleal addr => exact eval_lea64_preserved ge₁ ge₂ agreeOnSymbols sp addr vl m
  | Onegf =>
      exact eval_operation_preserved_of_common
        (FloatUnary.eval_operation_eq ge₂ sp .neg vl m)
        (FloatUnary.eval_operation_eq ge₁ sp .neg vl m)
  | Oabsf =>
      exact eval_operation_preserved_of_common
        (FloatUnary.eval_operation_eq ge₂ sp .abs vl m)
        (FloatUnary.eval_operation_eq ge₁ sp .abs vl m)
  | Oaddf =>
      exact eval_operation_preserved_of_common
        (FloatBinary.eval_operation_eq ge₂ sp .add vl m)
        (FloatBinary.eval_operation_eq ge₁ sp .add vl m)
  | Osubf =>
      exact eval_operation_preserved_of_common
        (FloatBinary.eval_operation_eq ge₂ sp .sub vl m)
        (FloatBinary.eval_operation_eq ge₁ sp .sub vl m)
  | Omulf =>
      exact eval_operation_preserved_of_common
        (FloatBinary.eval_operation_eq ge₂ sp .mul vl m)
        (FloatBinary.eval_operation_eq ge₁ sp .mul vl m)
  | Odivf =>
      exact eval_operation_preserved_of_common
        (FloatBinary.eval_operation_eq ge₂ sp .div vl m)
        (FloatBinary.eval_operation_eq ge₁ sp .div vl m)
  | Omaxf =>
      exact eval_operation_preserved_of_common
        (FloatBinary.eval_operation_eq ge₂ sp .max vl m)
        (FloatBinary.eval_operation_eq ge₁ sp .max vl m)
  | Ominf =>
      exact eval_operation_preserved_of_common
        (FloatBinary.eval_operation_eq ge₂ sp .min vl m)
        (FloatBinary.eval_operation_eq ge₁ sp .min vl m)
  | Onegfs =>
      exact eval_operation_preserved_of_common
        (SingleUnary.eval_operation_eq ge₂ sp .neg vl m)
        (SingleUnary.eval_operation_eq ge₁ sp .neg vl m)
  | Oabsfs =>
      exact eval_operation_preserved_of_common
        (SingleUnary.eval_operation_eq ge₂ sp .abs vl m)
        (SingleUnary.eval_operation_eq ge₁ sp .abs vl m)
  | Oaddfs =>
      exact eval_operation_preserved_of_common
        (SingleBinary.eval_operation_eq ge₂ sp .add vl m)
        (SingleBinary.eval_operation_eq ge₁ sp .add vl m)
  | Osubfs =>
      exact eval_operation_preserved_of_common
        (SingleBinary.eval_operation_eq ge₂ sp .sub vl m)
        (SingleBinary.eval_operation_eq ge₁ sp .sub vl m)
  | Omulfs =>
      exact eval_operation_preserved_of_common
        (SingleBinary.eval_operation_eq ge₂ sp .mul vl m)
        (SingleBinary.eval_operation_eq ge₁ sp .mul vl m)
  | Odivfs =>
      exact eval_operation_preserved_of_common
        (SingleBinary.eval_operation_eq ge₂ sp .div vl m)
        (SingleBinary.eval_operation_eq ge₁ sp .div vl m)
  | Osingleoffloat =>
      exact eval_operation_preserved_of_common
        (FloatCast.eval_operation_eq ge₂ sp .singleOfFloat vl m)
        (FloatCast.eval_operation_eq ge₁ sp .singleOfFloat vl m)
  | Ofloatofsingle =>
      exact eval_operation_preserved_of_common
        (FloatCast.eval_operation_eq ge₂ sp .floatOfSingle vl m)
        (FloatCast.eval_operation_eq ge₁ sp .floatOfSingle vl m)
  | Ointoffloat =>
      exact eval_operation_preserved_of_common
        (Conversion.eval_operation_eq ge₂ sp .intOfFloat vl m)
        (Conversion.eval_operation_eq ge₁ sp .intOfFloat vl m)
  | Ofloatofint =>
      exact eval_operation_preserved_of_common
        (Conversion.eval_operation_eq ge₂ sp .floatOfInt vl m)
        (Conversion.eval_operation_eq ge₁ sp .floatOfInt vl m)
  | Ointofsingle =>
      exact eval_operation_preserved_of_common
        (Conversion.eval_operation_eq ge₂ sp .intOfSingle vl m)
        (Conversion.eval_operation_eq ge₁ sp .intOfSingle vl m)
  | Osingleofint =>
      exact eval_operation_preserved_of_common
        (Conversion.eval_operation_eq ge₂ sp .singleOfInt vl m)
        (Conversion.eval_operation_eq ge₁ sp .singleOfInt vl m)
  | Olongoffloat =>
      exact eval_operation_preserved_of_common
        (Conversion.eval_operation_eq ge₂ sp .longOfFloat vl m)
        (Conversion.eval_operation_eq ge₁ sp .longOfFloat vl m)
  | Ofloatoflong =>
      exact eval_operation_preserved_of_common
        (Conversion.eval_operation_eq ge₂ sp .floatOfLong vl m)
        (Conversion.eval_operation_eq ge₁ sp .floatOfLong vl m)
  | Olongofsingle =>
      exact eval_operation_preserved_of_common
        (Conversion.eval_operation_eq ge₂ sp .longOfSingle vl m)
        (Conversion.eval_operation_eq ge₁ sp .longOfSingle vl m)
  | Osingleoflong =>
      exact eval_operation_preserved_of_common
        (Conversion.eval_operation_eq ge₂ sp .singleOfLong vl m)
        (Conversion.eval_operation_eq ge₁ sp .singleOfLong vl m)
  | Ocmp cond => exact eval_cmp_preserved ge₁ ge₂ sp cond vl m
  | Osel cond ty => exact eval_select_preserved ge₁ ge₂ sp cond ty vl m

/-! ## Compatibility with memory injections -/

private theorem evalUnaryList_inject {f : Val.Meminj} {op : Val → Val}
    {vl₁ vl₂ : List Val} {v₁ : Val} (hvals : Val.inject_list f vl₁ vl₂)
    (heval : evalUnaryList op vl₁ = some v₁)
    (hop : ∀ {x₁ x₂}, Val.inject f x₁ x₂ →
      Val.inject f (op x₁) (op x₂)) :
    ∃ v₂, evalUnaryList op vl₂ = some v₂ ∧ Val.inject f v₁ v₂ := by
  cases hvals with
  | inject_list_nil => simp [evalUnaryList] at heval
  | inject_list_cons hx htail =>
      cases htail with
      | inject_list_nil =>
          simp only [evalUnaryList, Option.some.injEq] at heval
          subst v₁
          exact ⟨_, rfl, hop hx⟩
      | inject_list_cons hy hrest => simp [evalUnaryList] at heval

private theorem evalBinaryList_inject {f : Val.Meminj}
    {op : Val → Val → Val} {vl₁ vl₂ : List Val} {v₁ : Val}
    (hvals : Val.inject_list f vl₁ vl₂)
    (heval : evalBinaryList op vl₁ = some v₁)
    (hop : ∀ {x₁ y₁ x₂ y₂}, Val.inject f x₁ x₂ →
      Val.inject f y₁ y₂ → Val.inject f (op x₁ y₁) (op x₂ y₂)) :
    ∃ v₂, evalBinaryList op vl₂ = some v₂ ∧ Val.inject f v₁ v₂ := by
  cases hvals with
  | inject_list_nil => simp [evalBinaryList] at heval
  | inject_list_cons hx htail =>
      cases htail with
      | inject_list_nil => simp [evalBinaryList] at heval
      | inject_list_cons hy hrest =>
          cases hrest with
          | inject_list_nil =>
              simp only [evalBinaryList, Option.some.injEq] at heval
              subst v₁
              exact ⟨_, rfl, hop hx hy⟩
          | inject_list_cons hz htail => simp [evalBinaryList] at heval

private theorem evalPartialUnaryList_inject {f : Val.Meminj}
    {op : Val → Option Val} {vl₁ vl₂ : List Val} {v₁ : Val}
    (hvals : Val.inject_list f vl₁ vl₂)
    (heval : evalPartialUnaryList op vl₁ = some v₁)
    (hop : ∀ {x₁ x₂ r₁}, Val.inject f x₁ x₂ → op x₁ = some r₁ →
      ∃ r₂, op x₂ = some r₂ ∧ Val.inject f r₁ r₂) :
    ∃ v₂, evalPartialUnaryList op vl₂ = some v₂ ∧ Val.inject f v₁ v₂ := by
  cases hvals with
  | inject_list_nil => simp [evalPartialUnaryList] at heval
  | inject_list_cons hx htail =>
      cases htail with
      | inject_list_nil => exact hop hx heval
      | inject_list_cons hy hrest => simp [evalPartialUnaryList] at heval

private theorem evalPartialBinaryList_inject {f : Val.Meminj}
    {op : Val → Val → Option Val} {vl₁ vl₂ : List Val} {v₁ : Val}
    (hvals : Val.inject_list f vl₁ vl₂)
    (heval : evalPartialBinaryList op vl₁ = some v₁)
    (hop : ∀ {x₁ y₁ x₂ y₂ r₁}, Val.inject f x₁ x₂ →
      Val.inject f y₁ y₂ → op x₁ y₁ = some r₁ →
      ∃ r₂, op x₂ y₂ = some r₂ ∧ Val.inject f r₁ r₂) :
    ∃ v₂, evalPartialBinaryList op vl₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  cases hvals with
  | inject_list_nil => simp [evalPartialBinaryList] at heval
  | inject_list_cons hx htail =>
      cases htail with
      | inject_list_nil => simp [evalPartialBinaryList] at heval
      | inject_list_cons hy hrest =>
          cases hrest with
          | inject_list_nil => exact hop hx hy heval
          | inject_list_cons hz htail => simp [evalPartialBinaryList] at heval

/-- `Op.eval_condition_inj`. -/
theorem eval_condition_inj {f : Val.Meminj} {m₁ m₂ : Mem}
    (validPointer : ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
      Mem.valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      Mem.valid_pointer m₂ b₂
        (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (weakPointer : ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
      Mem.weak_valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      Mem.weak_valid_pointer m₂ b₂
        (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (noOverflow : ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
      Mem.weak_valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      0 ≤ POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ∧
        POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ≤
          POfs.max_unsigned)
    (differentPointers : ∀ b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂,
      b₁ ≠ b₂ → Mem.valid_pointer m₁ b₁ (POfs.unsigned ofs₁) = true →
      Mem.valid_pointer m₁ b₂ (POfs.unsigned ofs₂) = true →
      f b₁ = some (b₁', delta₁) → f b₂ = some (b₂', delta₂) →
      b₁' ≠ b₂' ∨ POfs.unsigned (POfs.add ofs₁ (POfs.repr delta₁)) ≠
        POfs.unsigned (POfs.add ofs₂ (POfs.repr delta₂)))
    {cond : Condition} {vl₁ vl₂ : List Val} {b : Bool}
    (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_condition cond vl₁ m₁ = some b) :
    eval_condition cond vl₂ m₂ = some b := by
  cases hvals with
  | inject_list_nil => cases cond <;> simp [eval_condition] at heval
  | inject_list_cons h₁ htail =>
      cases htail with
      | inject_list_nil =>
          cases cond <;> simp only [eval_condition] at heval ⊢
          case Ccomp => contradiction
          case Ccompu => contradiction
          case Ccompimm c n =>
            exact Val.cmp_bool_inject f c _ _ _ _ b h₁ (.inject_int n) heval
          case Ccompuimm c n =>
            exact Val.cmpu_bool_inject f _ _ c _ _ _ _ b validPointer
              weakPointer noOverflow differentPointers h₁ (.inject_int n) heval
          case Ccompl => contradiction
          case Ccomplu => contradiction
          case Ccomplimm =>
            cases h₁ <;> first | exact heval | contradiction
          case Ccompluimm c n =>
            exact Val.cmplu_bool_inject f _ _ c _ _ _ _ b validPointer
              weakPointer noOverflow differentPointers h₁ (.inject_long n) heval
          case Ccompf => contradiction
          case Cnotcompf => contradiction
          case Ccompfs => contradiction
          case Cnotcompfs => contradiction
          case Cmaskzero =>
            cases h₁ <;> first | exact heval | contradiction
          case Cmasknotzero =>
            cases h₁ <;> first | exact heval | contradiction
      | inject_list_cons h₂ htail₂ =>
          cases htail₂ with
          | inject_list_nil =>
              cases cond <;> simp only [eval_condition] at heval ⊢
              case Ccomp c =>
                exact Val.cmp_bool_inject f c _ _ _ _ b h₁ h₂ heval
              case Ccompu c =>
                exact Val.cmpu_bool_inject f _ _ c _ _ _ _ b validPointer
                  weakPointer noOverflow differentPointers h₁ h₂ heval
              case Ccompimm => contradiction
              case Ccompuimm => contradiction
              case Ccompl =>
                cases h₁ <;> cases h₂ <;>
                  first | exact heval | contradiction
              case Ccomplu c =>
                exact Val.cmplu_bool_inject f _ _ c _ _ _ _ b validPointer
                  weakPointer noOverflow differentPointers h₁ h₂ heval
              case Ccomplimm => contradiction
              case Ccompluimm => contradiction
              case Ccompf =>
                cases h₁ <;> cases h₂ <;>
                  first | exact heval | contradiction
              case Cnotcompf =>
                cases h₁ <;> cases h₂ <;>
                  first | exact heval | contradiction
              case Ccompfs =>
                cases h₁ <;> cases h₂ <;>
                  first | exact heval | contradiction
              case Cnotcompfs =>
                cases h₁ <;> cases h₂ <;>
                  first | exact heval | contradiction
              case Cmaskzero => contradiction
              case Cmasknotzero => contradiction
          | inject_list_cons h₃ htail₃ =>
              cases cond <;> simp [eval_condition] at heval

private theorem val_mul_inject {f : Val.Meminj} {v₁ v₂ v₁' v₂' : Val}
    (h₁ : Val.inject f v₁ v₁') (h₂ : Val.inject f v₂ v₂') :
    Val.inject f (Val.mul v₁ v₂) (Val.mul v₁' v₂') := by
  cases h₁ <;> cases h₂ <;> simp [Val.mul] <;> constructor

private theorem val_mull_inject {f : Val.Meminj} {v₁ v₂ v₁' v₂' : Val}
    (h₁ : Val.inject f v₁ v₁') (h₂ : Val.inject f v₂ v₂') :
    Val.inject f (Val.mull v₁ v₂) (Val.mull v₁' v₂') := by
  cases h₁ <;> cases h₂ <;> simp [Val.mull] <;> constructor

/-- `Op.eval_addressing32_inj`. -/
theorem eval_addressing32_inj {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    {sp₁ sp₂ : Val} {addr : Addressing} {vl₁ vl₂ : List Val} {v₁ : Val}
    (hsymbol : ∀ id ofs, id ∈ globals_addressing addr →
      Val.inject f (Genv.symbol_address ge₁ id ofs)
        (Genv.symbol_address ge₂ id ofs))
    (_hsp : Val.inject f sp₁ sp₂) (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_addressing32 ge₁ sp₁ addr vl₁ = some v₁) :
    ∃ v₂, eval_addressing32 ge₂ sp₂ addr vl₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  cases hvals with
  | inject_list_nil =>
      cases addr <;> simp [eval_addressing32, Archi.ptr64] at heval
  | inject_list_cons h₁ htail =>
      cases htail with
      | inject_list_nil =>
          cases addr <;> simp [eval_addressing32, Archi.ptr64] at heval
          · cases heval
            exact ⟨_, rfl, Val.add_inject f _ _ _ _ h₁ (.inject_int _)⟩
          · cases heval
            exact ⟨_, rfl, Val.add_inject f _ _ _ _
              (val_mul_inject h₁ (.inject_int _)) (.inject_int _)⟩
      | inject_list_cons h₂ htail₂ =>
          cases htail₂ with
          | inject_list_nil =>
              cases addr <;> simp [eval_addressing32] at heval
              · cases heval
                exact ⟨_, rfl, Val.add_inject f _ _ _ _
                  (Val.add_inject f _ _ _ _ h₁ h₂) (.inject_int _)⟩
              · cases heval
                exact ⟨_, rfl, Val.add_inject f _ _ _ _ h₁
                  (Val.add_inject f _ _ _ _
                    (val_mul_inject h₂ (.inject_int _)) (.inject_int _))⟩
          | inject_list_cons h₃ htail₃ =>
              cases addr <;> simp [eval_addressing32] at heval

/-- `Op.eval_addressing64_inj`. -/
theorem eval_addressing64_inj {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    {sp₁ sp₂ : Val} {addr : Addressing} {vl₁ vl₂ : List Val} {v₁ : Val}
    (hsymbol : ∀ id ofs, id ∈ globals_addressing addr →
      Val.inject f (Genv.symbol_address ge₁ id ofs)
        (Genv.symbol_address ge₂ id ofs))
    (hsp : Val.inject f sp₁ sp₂) (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_addressing64 ge₁ sp₁ addr vl₁ = some v₁) :
    ∃ v₂, eval_addressing64 ge₂ sp₂ addr vl₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  cases hvals with
  | inject_list_nil =>
      cases addr <;> simp [eval_addressing64, Archi.ptr64] at heval
      · cases heval
        exact ⟨_, rfl, hsymbol _ _ (by simp [globals_addressing])⟩
      · cases heval
        exact ⟨_, rfl, Val.offset_ptr_inject f _ _ _ hsp⟩
  | inject_list_cons h₁ htail =>
      cases htail with
      | inject_list_nil =>
          cases addr <;> simp [eval_addressing64] at heval
          · cases heval
            exact ⟨_, rfl, Val.addl_inject f _ _ _ _ h₁ (.inject_long _)⟩
          · cases heval
            exact ⟨_, rfl, Val.addl_inject f _ _ _ _
              (val_mull_inject h₁ (.inject_long _)) (.inject_long _)⟩
      | inject_list_cons h₂ htail₂ =>
          cases htail₂ with
          | inject_list_nil =>
              cases addr <;> simp [eval_addressing64] at heval
              · cases heval
                exact ⟨_, rfl, Val.addl_inject f _ _ _ _
                  (Val.addl_inject f _ _ _ _ h₁ h₂) (.inject_long _)⟩
              · cases heval
                exact ⟨_, rfl, Val.addl_inject f _ _ _ _ h₁
                  (Val.addl_inject f _ _ _ _
                    (val_mull_inject h₂ (.inject_long _)) (.inject_long _))⟩
          | inject_list_cons h₃ htail₃ =>
              cases addr <;> simp [eval_addressing64] at heval

/-- `Op.eval_addressing_inj`. -/
theorem eval_addressing_inj {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    {sp₁ sp₂ : Val} {addr : Addressing} {vl₁ vl₂ : List Val} {v₁ : Val}
    (hsymbol : ∀ id ofs, id ∈ globals_addressing addr →
      Val.inject f (Genv.symbol_address ge₁ id ofs)
        (Genv.symbol_address ge₂ id ofs))
    (hsp : Val.inject f sp₁ sp₂) (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_addressing ge₁ sp₁ addr vl₁ = some v₁) :
    ∃ v₂, eval_addressing ge₂ sp₂ addr vl₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  simp only [eval_addressing, Archi.ptr64] at heval ⊢
  exact eval_addressing64_inj ge₁ ge₂ hsymbol hsp hvals heval

private theorem evalNullaryList_inject {f : Val.Meminj}
    {v₁ v₂ r₁ : Val} {vl₁ vl₂ : List Val}
    (hvals : Val.inject_list f vl₁ vl₂)
    (heval : evalNullaryList v₁ vl₁ = some r₁)
    (hv : Val.inject f v₁ v₂) :
    ∃ r₂, evalNullaryList v₂ vl₂ = some r₂ ∧ Val.inject f r₁ r₂ := by
  cases hvals with
  | inject_list_nil =>
      simp only [evalNullaryList, Option.some.injEq] at heval
      subst r₁
      exact ⟨v₂, rfl, hv⟩
  | inject_list_cons hx htail => simp [evalNullaryList] at heval

private theorem IntUnary.inject_eval {f : Val.Meminj} (op : IntUnary)
    {v₁ v₂ : Val} (hv : Val.inject f v₁ v₂) :
    Val.inject f (op.eval v₁) (op.eval v₂) := by
  cases op <;> cases hv <;>
    simp [IntUnary.eval, Val.sign_ext, Val.zero_ext, Val.neg, Val.mul,
      Val.and, Val.or, Val.xor, Val.notint, Val.shl, Val.shr, Val.shru,
      Val.ror] <;> try constructor
  all_goals split <;> constructor

private theorem IntUnary.eval_operation_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) (op : IntUnary)
    {vl₁ vl₂ : List Val} {v₁ : Val}
    (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_operation ge₁ sp₁ op.operation vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ op.operation vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  rw [op.eval_operation_eq] at heval ⊢
  exact evalUnaryList_inject hvals heval op.inject_eval

private theorem IntBinary.inject_eval {f : Val.Meminj} (op : IntBinary)
    {v₁ v₂ v₁' v₂' : Val} (h₁ : Val.inject f v₁ v₁')
    (h₂ : Val.inject f v₂ v₂') :
    Val.inject f (op.eval v₁ v₂) (op.eval v₁' v₂') := by
  cases op with
  | sub => exact Val.sub_inject f _ _ _ _ h₁ h₂
  | mul => exact val_mul_inject h₁ h₂
  | mulhs | mulhu | and | or | xor | shl | shr | shru | shld _ =>
      cases h₁ <;> cases h₂ <;>
        simp [IntBinary.eval, Val.mulhs, Val.mulhu, Val.and, Val.or,
          Val.xor, Val.shl, Val.shr, Val.shru] <;> try constructor
      all_goals split <;> try constructor
      all_goals split <;> constructor

private theorem IntBinary.eval_operation_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) (op : IntBinary)
    {vl₁ vl₂ : List Val} {v₁ : Val}
    (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_operation ge₁ sp₁ op.operation vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ op.operation vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  rw [op.eval_operation_eq] at heval ⊢
  exact evalBinaryList_inject hvals heval op.inject_eval

private theorem IntPartial.inject_eval {f : Val.Meminj} (op : IntPartial)
    {v₁ v₂ v₁' v₂' r₁ : Val} (h₁ : Val.inject f v₁ v₁')
    (h₂ : Val.inject f v₂ v₂') (heval : op.eval v₁ v₂ = some r₁) :
    ∃ r₂, op.eval v₁' v₂' = some r₂ ∧ Val.inject f r₁ r₂ := by
  cases op with
  | divs =>
      cases h₁ <;> cases h₂ <;>
        simp [IntPartial.eval, Val.divs] at heval ⊢
      obtain ⟨⟨hz, hover⟩, rfl⟩ := heval
      exact ⟨_, ⟨⟨hz, hover⟩, rfl⟩, .inject_int _⟩
  | divu =>
      cases h₁ <;> cases h₂ <;>
        simp [IntPartial.eval, Val.divu] at heval ⊢
      obtain ⟨hz, rfl⟩ := heval
      exact ⟨_, ⟨hz, rfl⟩, .inject_int _⟩
  | mods =>
      cases h₁ <;> cases h₂ <;>
        simp [IntPartial.eval, Val.mods] at heval ⊢
      obtain ⟨⟨hz, hover⟩, rfl⟩ := heval
      exact ⟨_, ⟨⟨hz, hover⟩, rfl⟩, .inject_int _⟩
  | modu =>
      cases h₁ <;> cases h₂ <;>
        simp [IntPartial.eval, Val.modu] at heval ⊢
      obtain ⟨hz, rfl⟩ := heval
      exact ⟨_, ⟨hz, rfl⟩, .inject_int _⟩

private theorem IntPartial.eval_operation_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) (op : IntPartial)
    {vl₁ vl₂ : List Val} {v₁ : Val}
    (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_operation ge₁ sp₁ op.operation vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ op.operation vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  rw [op.eval_operation_eq] at heval ⊢
  exact evalPartialBinaryList_inject hvals heval op.inject_eval

private theorem LongUnary.inject_eval {f : Val.Meminj} (op : LongUnary)
    {v₁ v₂ : Val} (hv : Val.inject f v₁ v₂) :
    Val.inject f (op.eval v₁) (op.eval v₂) := by
  cases op with
  | addImm n => exact Val.addl_inject f _ _ _ _ hv (.inject_long n)
  | neg | mulImm _ | andImm _ | orImm _ | xorImm _ | not
  | shlImm _ | shrImm _ | shruImm _ | rorImm _ =>
      cases hv <;>
        simp [LongUnary.eval, Val.negl, Val.mull, Val.andl, Val.orl,
          Val.xorl, Val.notl, Val.shll, Val.shrl, Val.shrlu, Val.rorl] <;>
        try constructor
      all_goals split <;> constructor

private theorem LongUnary.eval_operation_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) (op : LongUnary)
    {vl₁ vl₂ : List Val} {v₁ : Val} (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_operation ge₁ sp₁ op.operation vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ op.operation vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  rw [op.eval_operation_eq] at heval ⊢
  exact evalUnaryList_inject hvals heval op.inject_eval

private theorem LongBinary.inject_eval {f : Val.Meminj} (op : LongBinary)
    {v₁ v₂ v₁' v₂' : Val} (h₁ : Val.inject f v₁ v₁')
    (h₂ : Val.inject f v₂ v₂') :
    Val.inject f (op.eval v₁ v₂) (op.eval v₁' v₂') := by
  cases op with
  | sub => exact Val.subl_inject f _ _ _ _ h₁ h₂
  | mul => exact val_mull_inject h₁ h₂
  | mulhs | mulhu | and | or | xor =>
      cases h₁ <;> cases h₂ <;>
        simp [LongBinary.eval, Val.mullhs, Val.mullhu, Val.andl,
          Val.orl, Val.xorl] <;> constructor

private theorem LongBinary.eval_operation_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) (op : LongBinary)
    {vl₁ vl₂ : List Val} {v₁ : Val} (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_operation ge₁ sp₁ op.operation vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ op.operation vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  rw [op.eval_operation_eq] at heval ⊢
  exact evalBinaryList_inject hvals heval op.inject_eval

private theorem LongPartial.inject_eval {f : Val.Meminj} (op : LongPartial)
    {v₁ v₂ v₁' v₂' r₁ : Val} (h₁ : Val.inject f v₁ v₁')
    (h₂ : Val.inject f v₂ v₂') (heval : op.eval v₁ v₂ = some r₁) :
    ∃ r₂, op.eval v₁' v₂' = some r₂ ∧ Val.inject f r₁ r₂ := by
  cases op with
  | divs =>
      cases h₁ <;> cases h₂ <;>
        simp [LongPartial.eval, Val.divls] at heval ⊢
      obtain ⟨⟨hz, hover⟩, rfl⟩ := heval
      exact ⟨_, ⟨⟨hz, hover⟩, rfl⟩, .inject_long _⟩
  | divu =>
      cases h₁ <;> cases h₂ <;>
        simp [LongPartial.eval, Val.divlu] at heval ⊢
      obtain ⟨hz, rfl⟩ := heval
      exact ⟨_, ⟨hz, rfl⟩, .inject_long _⟩
  | mods =>
      cases h₁ <;> cases h₂ <;>
        simp [LongPartial.eval, Val.modls] at heval ⊢
      obtain ⟨⟨hz, hover⟩, rfl⟩ := heval
      exact ⟨_, ⟨⟨hz, hover⟩, rfl⟩, .inject_long _⟩
  | modu =>
      cases h₁ <;> cases h₂ <;>
        simp [LongPartial.eval, Val.modlu] at heval ⊢
      obtain ⟨hz, rfl⟩ := heval
      exact ⟨_, ⟨hz, rfl⟩, .inject_long _⟩

private theorem LongPartial.eval_operation_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) (op : LongPartial)
    {vl₁ vl₂ : List Val} {v₁ : Val} (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_operation ge₁ sp₁ op.operation vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ op.operation vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  rw [op.eval_operation_eq] at heval ⊢
  exact evalPartialBinaryList_inject hvals heval op.inject_eval

private theorem LongShift.inject_eval {f : Val.Meminj} (op : LongShift)
    {v₁ v₂ v₁' v₂' : Val} (h₁ : Val.inject f v₁ v₁')
    (h₂ : Val.inject f v₂ v₂') :
    Val.inject f (op.eval v₁ v₂) (op.eval v₁' v₂') := by
  cases op <;> cases h₁ <;> cases h₂ <;>
    simp [LongShift.eval, Val.shll, Val.shrl, Val.shrlu] <;> try constructor
  all_goals split <;> constructor

private theorem LongShift.eval_operation_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) (op : LongShift)
    {vl₁ vl₂ : List Val} {v₁ : Val} (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_operation ge₁ sp₁ op.operation vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ op.operation vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  rw [op.eval_operation_eq] at heval ⊢
  exact evalBinaryList_inject hvals heval op.inject_eval

private theorem WordUnary.inject_eval {f : Val.Meminj} (op : WordUnary)
    {v₁ v₂ : Val} (hv : Val.inject f v₁ v₂) :
    Val.inject f (op.eval v₁) (op.eval v₂) := by
  cases op with
  | low => exact Val.loword_inject f _ _ hv
  | high => exact Val.hiword_inject f _ _ hv
  | signed | unsigned =>
      cases hv <;>
        simp [WordUnary.eval, Val.longofint, Val.longofintu] <;> constructor

private theorem WordUnary.eval_operation_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) (op : WordUnary)
    {vl₁ vl₂ : List Val} {v₁ : Val} (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_operation ge₁ sp₁ op.operation vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ op.operation vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  rw [op.eval_operation_eq] at heval ⊢
  exact evalUnaryList_inject hvals heval op.inject_eval

private theorem FloatUnary.inject_eval {f : Val.Meminj} (op : FloatUnary)
    {v₁ v₂ : Val} (hv : Val.inject f v₁ v₂) :
    Val.inject f (op.eval v₁) (op.eval v₂) := by
  cases op <;> cases hv <;>
    simp [FloatUnary.eval, Val.negf, Val.absf] <;> constructor

private theorem FloatUnary.eval_operation_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) (op : FloatUnary)
    {vl₁ vl₂ : List Val} {v₁ : Val} (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_operation ge₁ sp₁ op.operation vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ op.operation vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  rw [op.eval_operation_eq] at heval ⊢
  exact evalUnaryList_inject hvals heval op.inject_eval

private theorem FloatBinary.inject_eval {f : Val.Meminj} (op : FloatBinary)
    {v₁ v₂ v₁' v₂' : Val} (h₁ : Val.inject f v₁ v₁')
    (h₂ : Val.inject f v₂ v₂') :
    Val.inject f (op.eval v₁ v₂) (op.eval v₁' v₂') := by
  cases op <;> cases h₁ <;> cases h₂ <;>
    simp [FloatBinary.eval, Val.addf, Val.subf, Val.mulf, Val.divf,
      maxf, minf] <;> constructor

private theorem FloatBinary.eval_operation_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) (op : FloatBinary)
    {vl₁ vl₂ : List Val} {v₁ : Val} (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_operation ge₁ sp₁ op.operation vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ op.operation vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  rw [op.eval_operation_eq] at heval ⊢
  exact evalBinaryList_inject hvals heval op.inject_eval

private theorem SingleUnary.inject_eval {f : Val.Meminj} (op : SingleUnary)
    {v₁ v₂ : Val} (hv : Val.inject f v₁ v₂) :
    Val.inject f (op.eval v₁) (op.eval v₂) := by
  cases op <;> cases hv <;>
    simp [SingleUnary.eval, Val.negfs, Val.absfs] <;> constructor

private theorem SingleUnary.eval_operation_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) (op : SingleUnary)
    {vl₁ vl₂ : List Val} {v₁ : Val} (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_operation ge₁ sp₁ op.operation vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ op.operation vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  rw [op.eval_operation_eq] at heval ⊢
  exact evalUnaryList_inject hvals heval op.inject_eval

private theorem SingleBinary.inject_eval {f : Val.Meminj}
    (op : SingleBinary) {v₁ v₂ v₁' v₂' : Val}
    (h₁ : Val.inject f v₁ v₁') (h₂ : Val.inject f v₂ v₂') :
    Val.inject f (op.eval v₁ v₂) (op.eval v₁' v₂') := by
  cases op <;> cases h₁ <;> cases h₂ <;>
    simp [SingleBinary.eval, Val.addfs, Val.subfs, Val.mulfs,
      Val.divfs] <;> constructor

private theorem SingleBinary.eval_operation_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) (op : SingleBinary)
    {vl₁ vl₂ : List Val} {v₁ : Val} (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_operation ge₁ sp₁ op.operation vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ op.operation vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  rw [op.eval_operation_eq] at heval ⊢
  exact evalBinaryList_inject hvals heval op.inject_eval

private theorem FloatCast.inject_eval {f : Val.Meminj} (op : FloatCast)
    {v₁ v₂ : Val} (hv : Val.inject f v₁ v₂) :
    Val.inject f (op.eval v₁) (op.eval v₂) := by
  cases op <;> cases hv <;>
    simp [FloatCast.eval, Val.singleoffloat, Val.floatofsingle] <;> constructor

private theorem FloatCast.eval_operation_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) (op : FloatCast)
    {vl₁ vl₂ : List Val} {v₁ : Val} (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_operation ge₁ sp₁ op.operation vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ op.operation vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  rw [op.eval_operation_eq] at heval ⊢
  exact evalUnaryList_inject hvals heval op.inject_eval

private theorem Conversion.inject_eval {f : Val.Meminj} (op : Conversion)
    {v₁ v₂ r₁ : Val} (hv : Val.inject f v₁ v₂)
    (heval : op.eval v₁ = some r₁) :
    ∃ r₂, op.eval v₂ = some r₂ ∧ Val.inject f r₁ r₂ := by
  cases op <;> cases hv <;>
    simp [Conversion.eval, Val.intoffloat, Val.floatofint,
      Val.intofsingle, Val.singleofint, Val.longoffloat, Val.floatoflong,
      Val.longofsingle, Val.singleoflong] at heval ⊢
  all_goals first
    | (obtain ⟨h₁, h₂, rfl⟩ := heval; exact ⟨_, ⟨h₁, h₂, rfl⟩, by constructor⟩)
    | (cases heval; first
        | exact .inject_int _
        | exact .inject_long _
        | exact .inject_float _
        | exact .inject_single _)

private theorem Conversion.eval_operation_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) (op : Conversion)
    {vl₁ vl₂ : List Val} {v₁ : Val} (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_operation ge₁ sp₁ op.operation vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ op.operation vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  rw [op.eval_operation_eq] at heval ⊢
  exact evalPartialUnaryList_inject hvals heval op.inject_eval

private theorem eval_move_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) {vl₁ vl₂ : List Val} {v₁ : Val}
    (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_operation ge₁ sp₁ .Omove vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ .Omove vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  have hs : eval_operation ge₁ sp₁ .Omove vl₁ m₁ =
      evalUnaryList (fun v => v) vl₁ := by
    cases vl₁ with
    | nil => rfl
    | cons v tail => cases tail <;> rfl
  have ht : eval_operation ge₂ sp₂ .Omove vl₂ m₂ =
      evalUnaryList (fun v => v) vl₂ := by
    cases vl₂ with
    | nil => rfl
    | cons v tail => cases tail <;> rfl
  rw [hs] at heval
  rw [ht]
  exact evalUnaryList_inject hvals heval (fun hv => hv)

private theorem Nullary.eval_operation_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) (op : Nullary)
    {vl₁ vl₂ : List Val} {v₁ : Val} (hvals : Val.inject_list f vl₁ vl₂)
    (hresult : Val.inject f (op.result ge₁) (op.result ge₂))
    (heval : eval_operation ge₁ sp₁ op.operation vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ op.operation vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  rw [op.eval_operation_eq] at heval ⊢
  exact evalNullaryList_inject hvals heval hresult

private theorem shrx_inject_eval {f : Val.Meminj} (n : Int32)
    {v₁ v₂ r₁ : Val} (hv : Val.inject f v₁ v₂)
    (heval : Val.shrx v₁ (.Vint n) = some r₁) :
    ∃ r₂, Val.shrx v₂ (.Vint n) = some r₂ ∧ Val.inject f r₁ r₂ := by
  cases hv <;> simp [Val.shrx] at heval ⊢
  obtain ⟨hrange, rfl⟩ := heval
  exact ⟨_, ⟨hrange, rfl⟩, .inject_int _⟩

private theorem eval_shrx_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) (n : Int32)
    {vl₁ vl₂ : List Val} {v₁ : Val} (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_operation ge₁ sp₁ (.Oshrximm n) vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ (.Oshrximm n) vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  have hs : eval_operation ge₁ sp₁ (.Oshrximm n) vl₁ m₁ =
      evalPartialUnaryList (fun v => Val.shrx v (.Vint n)) vl₁ := by
    cases vl₁ with
    | nil => rfl
    | cons v tail => cases tail <;> rfl
  have ht : eval_operation ge₂ sp₂ (.Oshrximm n) vl₂ m₂ =
      evalPartialUnaryList (fun v => Val.shrx v (.Vint n)) vl₂ := by
    cases vl₂ with
    | nil => rfl
    | cons v tail => cases tail <;> rfl
  rw [hs] at heval
  rw [ht]
  exact evalPartialUnaryList_inject hvals heval (shrx_inject_eval n)

private theorem shrxl_inject_eval {f : Val.Meminj} (n : Int32)
    {v₁ v₂ r₁ : Val} (hv : Val.inject f v₁ v₂)
    (heval : Val.shrxl v₁ (.Vint n) = some r₁) :
    ∃ r₂, Val.shrxl v₂ (.Vint n) = some r₂ ∧ Val.inject f r₁ r₂ := by
  cases hv <;> simp [Val.shrxl] at heval ⊢
  obtain ⟨hrange, rfl⟩ := heval
  exact ⟨_, ⟨hrange, rfl⟩, .inject_long _⟩

private theorem eval_shrxl_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) (n : Int32)
    {vl₁ vl₂ : List Val} {v₁ : Val} (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_operation ge₁ sp₁ (.Oshrxlimm n) vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ (.Oshrxlimm n) vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  have hs : eval_operation ge₁ sp₁ (.Oshrxlimm n) vl₁ m₁ =
      evalPartialUnaryList (fun v => Val.shrxl v (.Vint n)) vl₁ := by
    cases vl₁ with
    | nil => rfl
    | cons v tail => cases tail <;> rfl
  have ht : eval_operation ge₂ sp₂ (.Oshrxlimm n) vl₂ m₂ =
      evalPartialUnaryList (fun v => Val.shrxl v (.Vint n)) vl₂ := by
    cases vl₂ with
    | nil => rfl
    | cons v tail => cases tail <;> rfl
  rw [hs] at heval
  rw [ht]
  exact evalPartialUnaryList_inject hvals heval (shrxl_inject_eval n)

private theorem eval_makelong_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) {vl₁ vl₂ : List Val} {v₁ : Val}
    (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_operation ge₁ sp₁ .Omakelong vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ .Omakelong vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  have hs : eval_operation ge₁ sp₁ .Omakelong vl₁ m₁ =
      evalBinaryList Val.longofwords vl₁ := by
    cases vl₁ with
    | nil => rfl
    | cons v tail => cases tail with
      | nil => rfl
      | cons w rest => cases rest <;> rfl
  have ht : eval_operation ge₂ sp₂ .Omakelong vl₂ m₂ =
      evalBinaryList Val.longofwords vl₂ := by
    cases vl₂ with
    | nil => rfl
    | cons v tail => cases tail with
      | nil => rfl
      | cons w rest => cases rest <;> rfl
  rw [hs] at heval
  rw [ht]
  exact evalBinaryList_inject hvals heval (fun h₁ h₂ =>
    Val.longofwords_inject f _ _ _ _ h₁ h₂)

private theorem eval_cmp_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) (cond : Condition)
    {vl₁ vl₂ : List Val} {v₁ : Val} (_hvals : Val.inject_list f vl₁ vl₂)
    (hcond : ∀ {b}, eval_condition cond vl₁ m₁ = some b →
      eval_condition cond vl₂ m₂ = some b)
    (heval : eval_operation ge₁ sp₁ (.Ocmp cond) vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ (.Ocmp cond) vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  rw [eval_cmp_eq] at heval ⊢
  cases heval
  cases hc : eval_condition cond vl₁ m₁ with
  | none => exact ⟨_, rfl, .val_inject_undef _⟩
  | some b =>
      rw [hcond hc]
      exact ⟨_, rfl, by cases b <;> constructor⟩

private theorem eval_select_inject {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    (sp₁ sp₂ : Val) (m₁ m₂ : Mem) (cond : Condition) (ty : Typ)
    {vl₁ vl₂ : List Val} {v₁ : Val} (hvals : Val.inject_list f vl₁ vl₂)
    (hcond : ∀ {args₁ args₂ b}, Val.inject_list f args₁ args₂ →
      eval_condition cond args₁ m₁ = some b →
      eval_condition cond args₂ m₂ = some b)
    (heval : eval_operation ge₁ sp₁ (.Osel cond ty) vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ (.Osel cond ty) vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  rw [eval_select_eq] at heval ⊢
  cases hvals with
  | inject_list_nil => simp [evalSelectList] at heval
  | @inject_list_cons x₁ x₂ xs₁ xs₂ hv₁ htail =>
      cases htail with
      | inject_list_nil => simp [evalSelectList] at heval
      | @inject_list_cons y₁ y₂ ys₁ ys₂ hv₂ hargs =>
          simp only [evalSelectList, Option.some.injEq] at heval
          subst v₁
          cases hc : eval_condition cond _ m₁ with
          | none =>
              exact ⟨_, rfl, Val.select_inject f none
                (eval_condition cond _ m₂) _ _ _ _ ty (Or.inl rfl) hv₁ hv₂⟩
          | some b =>
              have hc₂ := hcond hargs hc
              refine ⟨Val.select (some b) x₂ y₂ ty, ?_, ?_⟩
              · simp only [evalSelectList]
                rw [hc₂]
              · exact Val.select_inject f (some b) (some b)
                  _ _ _ _ ty (Or.inr rfl) hv₁ hv₂

/-- `Op.eval_operation_inj`. -/
theorem eval_operation_inj {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    {m₁ m₂ : Mem}
    (validPointer : ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
      Mem.valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      Mem.valid_pointer m₂ b₂
        (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (weakPointer : ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
      Mem.weak_valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      Mem.weak_valid_pointer m₂ b₂
        (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (noOverflow : ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
      Mem.weak_valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      0 ≤ POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ∧
        POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ≤
          POfs.max_unsigned)
    (differentPointers : ∀ b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂,
      b₁ ≠ b₂ → Mem.valid_pointer m₁ b₁ (POfs.unsigned ofs₁) = true →
      Mem.valid_pointer m₁ b₂ (POfs.unsigned ofs₂) = true →
      f b₁ = some (b₁', delta₁) → f b₂ = some (b₂', delta₂) →
      b₁' ≠ b₂' ∨ POfs.unsigned (POfs.add ofs₁ (POfs.repr delta₁)) ≠
        POfs.unsigned (POfs.add ofs₂ (POfs.repr delta₂)))
    {op : Operation} {sp₁ sp₂ : Val} {vl₁ vl₂ : List Val} {v₁ : Val}
    (hsymbol : ∀ id ofs, id ∈ globals_operation op →
      Val.inject f (Genv.symbol_address ge₁ id ofs)
        (Genv.symbol_address ge₂ id ofs))
    (hsp : Val.inject f sp₁ sp₂) (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_operation ge₁ sp₁ op vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ op vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ := by
  cases op with
  | Omove => exact eval_move_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ hvals heval
  | Ointconst n =>
      exact Nullary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂
        (.int n) hvals (.inject_int n) heval
  | Olongconst n =>
      exact Nullary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂
        (.long n) hvals (.inject_long n) heval
  | Ofloatconst n =>
      exact Nullary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂
        (.float n) hvals (.inject_float n) heval
  | Osingleconst n =>
      exact Nullary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂
        (.single n) hvals (.inject_single n) heval
  | Oindirectsymbol id =>
      exact Nullary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂
        (.symbol id) hvals (hsymbol id POfs.zero (by simp [globals_operation])) heval
  | Ocast8signed => exact IntUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .sign8 hvals heval
  | Ocast8unsigned => exact IntUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .zero8 hvals heval
  | Ocast16signed => exact IntUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .sign16 hvals heval
  | Ocast16unsigned => exact IntUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .zero16 hvals heval
  | Oneg => exact IntUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .neg hvals heval
  | Osub => exact IntBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .sub hvals heval
  | Omul => exact IntBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .mul hvals heval
  | Omulimm n => exact IntUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ (.mulImm n) hvals heval
  | Omulhs => exact IntBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .mulhs hvals heval
  | Omulhu => exact IntBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .mulhu hvals heval
  | Odiv => exact IntPartial.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .divs hvals heval
  | Odivu => exact IntPartial.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .divu hvals heval
  | Omod => exact IntPartial.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .mods hvals heval
  | Omodu => exact IntPartial.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .modu hvals heval
  | Oand => exact IntBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .and hvals heval
  | Oandimm n => exact IntUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ (.andImm n) hvals heval
  | Oor => exact IntBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .or hvals heval
  | Oorimm n => exact IntUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ (.orImm n) hvals heval
  | Oxor => exact IntBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .xor hvals heval
  | Oxorimm n => exact IntUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ (.xorImm n) hvals heval
  | Onot => exact IntUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .not hvals heval
  | Oshl => exact IntBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .shl hvals heval
  | Oshlimm n => exact IntUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ (.shlImm n) hvals heval
  | Oshr => exact IntBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .shr hvals heval
  | Oshrimm n => exact IntUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ (.shrImm n) hvals heval
  | Oshrximm n => exact eval_shrx_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ n hvals heval
  | Oshru => exact IntBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .shru hvals heval
  | Oshruimm n => exact IntUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ (.shruImm n) hvals heval
  | Ororimm n => exact IntUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ (.rorImm n) hvals heval
  | Oshldimm n => exact IntBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ (.shld n) hvals heval
  | Olea addr =>
      change eval_addressing32 ge₁ sp₁ addr vl₁ = some v₁ at heval
      change ∃ v₂, eval_addressing32 ge₂ sp₂ addr vl₂ = some v₂ ∧ Val.inject f v₁ v₂
      exact eval_addressing32_inj ge₁ ge₂
        (fun id ofs hin => hsymbol id ofs (by simpa [globals_operation] using hin))
        hsp hvals heval
  | Omakelong => exact eval_makelong_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ hvals heval
  | Olowlong => exact WordUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .low hvals heval
  | Ohighlong => exact WordUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .high hvals heval
  | Ocast32signed => exact WordUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .signed hvals heval
  | Ocast32unsigned => exact WordUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .unsigned hvals heval
  | Onegl => exact LongUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .neg hvals heval
  | Oaddlimm n => exact LongUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ (.addImm n) hvals heval
  | Osubl => exact LongBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .sub hvals heval
  | Omull => exact LongBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .mul hvals heval
  | Omullimm n => exact LongUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ (.mulImm n) hvals heval
  | Omullhs => exact LongBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .mulhs hvals heval
  | Omullhu => exact LongBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .mulhu hvals heval
  | Odivl => exact LongPartial.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .divs hvals heval
  | Odivlu => exact LongPartial.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .divu hvals heval
  | Omodl => exact LongPartial.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .mods hvals heval
  | Omodlu => exact LongPartial.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .modu hvals heval
  | Oandl => exact LongBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .and hvals heval
  | Oandlimm n => exact LongUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ (.andImm n) hvals heval
  | Oorl => exact LongBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .or hvals heval
  | Oorlimm n => exact LongUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ (.orImm n) hvals heval
  | Oxorl => exact LongBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .xor hvals heval
  | Oxorlimm n => exact LongUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ (.xorImm n) hvals heval
  | Onotl => exact LongUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .not hvals heval
  | Oshll => exact LongShift.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .shl hvals heval
  | Oshllimm n => exact LongUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ (.shlImm n) hvals heval
  | Oshrl => exact LongShift.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .shr hvals heval
  | Oshrlimm n => exact LongUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ (.shrImm n) hvals heval
  | Oshrxlimm n => exact eval_shrxl_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ n hvals heval
  | Oshrlu => exact LongShift.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .shru hvals heval
  | Oshrluimm n => exact LongUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ (.shruImm n) hvals heval
  | Ororlimm n => exact LongUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ (.rorImm n) hvals heval
  | Oleal addr =>
      change eval_addressing64 ge₁ sp₁ addr vl₁ = some v₁ at heval
      change ∃ v₂, eval_addressing64 ge₂ sp₂ addr vl₂ = some v₂ ∧ Val.inject f v₁ v₂
      exact eval_addressing64_inj ge₁ ge₂
        (fun id ofs hin => hsymbol id ofs (by simpa [globals_operation] using hin))
        hsp hvals heval
  | Onegf => exact FloatUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .neg hvals heval
  | Oabsf => exact FloatUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .abs hvals heval
  | Oaddf => exact FloatBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .add hvals heval
  | Osubf => exact FloatBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .sub hvals heval
  | Omulf => exact FloatBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .mul hvals heval
  | Odivf => exact FloatBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .div hvals heval
  | Omaxf => exact FloatBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .max hvals heval
  | Ominf => exact FloatBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .min hvals heval
  | Onegfs => exact SingleUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .neg hvals heval
  | Oabsfs => exact SingleUnary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .abs hvals heval
  | Oaddfs => exact SingleBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .add hvals heval
  | Osubfs => exact SingleBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .sub hvals heval
  | Omulfs => exact SingleBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .mul hvals heval
  | Odivfs => exact SingleBinary.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .div hvals heval
  | Osingleoffloat => exact FloatCast.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .singleOfFloat hvals heval
  | Ofloatofsingle => exact FloatCast.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .floatOfSingle hvals heval
  | Ointoffloat => exact Conversion.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .intOfFloat hvals heval
  | Ofloatofint => exact Conversion.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .floatOfInt hvals heval
  | Ointofsingle => exact Conversion.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .intOfSingle hvals heval
  | Osingleofint => exact Conversion.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .singleOfInt hvals heval
  | Olongoffloat => exact Conversion.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .longOfFloat hvals heval
  | Ofloatoflong => exact Conversion.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .floatOfLong hvals heval
  | Olongofsingle => exact Conversion.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .longOfSingle hvals heval
  | Osingleoflong => exact Conversion.eval_operation_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ .singleOfLong hvals heval
  | Ocmp cond =>
      exact eval_cmp_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ cond hvals
        (fun hb => eval_condition_inj validPointer weakPointer noOverflow
          differentPointers hvals hb) heval
  | Osel cond ty =>
      exact eval_select_inject ge₁ ge₂ sp₁ sp₂ m₁ m₂ cond ty hvals
        (fun hargs hb => eval_condition_inj validPointer weakPointer noOverflow
          differentPointers hargs hb) heval

/-! ## Handling of builtin arguments -/

/-- `Op.builtin_arg_ok_1`. -/
def builtin_arg_ok_1 {A : Type} (ba : BuiltinArg A)
    (c : BuiltinArgConstraint) : Bool :=
  match c, ba with
  | .OK_all, _ => true
  | .OK_const, .BA_int _ => true
  | .OK_const, .BA_long _ => true
  | .OK_const, .BA_float _ => true
  | .OK_const, .BA_single _ => true
  | .OK_addrstack, .BA_addrstack _ => true
  | .OK_addressing, .BA_addrstack _ => true
  | .OK_addressing, .BA_addrglobal _ _ => true
  | .OK_addressing, .BA_addptr (.BA _) (.BA_int _) => true
  | .OK_addressing, .BA_addptr (.BA _) (.BA_long _) => true
  | _, _ => false

/-- `Op.builtin_arg_ok`. -/
def builtin_arg_ok {A : Type} (ba : BuiltinArg A)
    (c : BuiltinArgConstraint) : Bool :=
  match ba with
  | .BA _ => true
  | .BA_splitlong (.BA _) (.BA _) => true
  | _ => builtin_arg_ok_1 ba c

end LCC
