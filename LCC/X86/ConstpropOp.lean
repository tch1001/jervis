/-
  LCC — Lean C Compiler
  Port of CompCert `x86/ConstpropOp.v`.

  Machine-dependent strength reduction for constant propagation.
  Coq's generated `Nondetfunction` case families are represented by
  equivalent priority-preserving direct pattern matches.
-/
import LCC.X86.ValueAOp
import LCC.X86.SelectOp

namespace LCC
namespace ConstpropOp

open ValueDomain ValueAOp

/-! ## Converting known values to constants -/

/-- `ConstpropOp.Olea_ptr`. -/
def Olea_ptr (addr : Addressing) : Operation :=
  if Archi.ptr64 then .Oleal addr else .Olea addr

/-- `ConstpropOp.const_for_result`. -/
def const_for_result [CompilerOptions] [SelectOp.SymbolRelocationOracle] :
    aval → Option Operation
  | .I n | .IU n => some (.Ointconst n)
  | .L n => if Archi.ptr64 then some (.Olongconst n) else none
  | .F n => if generate_float_constants () then some (.Ofloatconst n) else none
  | .FS n => if generate_float_constants () then some (.Osingleconst n) else none
  | .Ptr (.Gl id ofs) =>
      if SelectOp.symbol_is_relocatable id then
        if POfs.eq ofs POfs.zero then some (.Oindirectsymbol id) else none
      else some (Olea_ptr (.Aglobal id ofs))
  | .Ptr (.Stk ofs) => some (Olea_ptr (.Ainstack ofs))
  | _ => none

/-! ## Conditions and selections -/

/-- `ConstpropOp.cond_strength_reduction`. -/
def cond_strength_reduction (cond : Condition) (args : List reg)
    (vl : List aval) : Condition × List reg :=
  match cond, args, vl with
  | .Ccomp c, [_r₁, r₂], [.I n₁, _v₂] =>
      (.Ccompimm (swapComparison c) n₁, [r₂])
  | .Ccomp c, [r₁, _r₂], [_v₁, .I n₂] => (.Ccompimm c n₂, [r₁])
  | .Ccompu c, [_r₁, r₂], [.I n₁, _v₂] =>
      (.Ccompuimm (swapComparison c) n₁, [r₂])
  | .Ccompu c, [r₁, _r₂], [_v₁, .I n₂] => (.Ccompuimm c n₂, [r₁])
  | .Ccompl c, [_r₁, r₂], [.L n₁, _v₂] =>
      (.Ccomplimm (swapComparison c) n₁, [r₂])
  | .Ccompl c, [r₁, _r₂], [_v₁, .L n₂] => (.Ccomplimm c n₂, [r₁])
  | .Ccomplu c, [_r₁, r₂], [.L n₁, _v₂] =>
      (.Ccompluimm (swapComparison c) n₁, [r₂])
  | .Ccomplu c, [r₁, _r₂], [_v₁, .L n₂] => (.Ccompluimm c n₂, [r₁])
  | _, _, _ => (cond, args)

/-- `ConstpropOp.make_cmp_base`. -/
def make_cmp_base (c : Condition) (args : List reg) (vl : List aval) :
    Operation × List reg :=
  let (c', args') := cond_strength_reduction c args vl
  (.Ocmp c', args')

/-- `ConstpropOp.make_cmp_imm_eq`. -/
def make_cmp_imm_eq (c : Condition) (args : List reg) (vl : List aval)
    (n : Int32) (r₁ : reg) (v₁ : aval) : Operation × List reg :=
  if I32.eq n I32.one && vincl v₁ (.Uns .Ptop 1) then (.Omove, [r₁])
  else if I32.eq n I32.zero && vincl v₁ (.Uns .Ptop 1) then
    (.Oxorimm I32.one, [r₁])
  else make_cmp_base c args vl

/-- `ConstpropOp.make_cmp_imm_ne`. -/
def make_cmp_imm_ne (c : Condition) (args : List reg) (vl : List aval)
    (n : Int32) (r₁ : reg) (v₁ : aval) : Operation × List reg :=
  if I32.eq n I32.zero && vincl v₁ (.Uns .Ptop 1) then (.Omove, [r₁])
  else if I32.eq n I32.one && vincl v₁ (.Uns .Ptop 1) then
    (.Oxorimm I32.one, [r₁])
  else make_cmp_base c args vl

/-- `ConstpropOp.make_cmp`. -/
def make_cmp (c : Condition) (args : List reg) (vl : List aval) :
    Operation × List reg :=
  match c, args, vl with
  | .Ccompimm .Ceq n, [r₁], [v₁] => make_cmp_imm_eq c args vl n r₁ v₁
  | .Ccompimm .Cne n, [r₁], [v₁] => make_cmp_imm_ne c args vl n r₁ v₁
  | .Ccompuimm .Ceq n, [r₁], [v₁] => make_cmp_imm_eq c args vl n r₁ v₁
  | .Ccompuimm .Cne n, [r₁], [v₁] => make_cmp_imm_ne c args vl n r₁ v₁
  | _, _, _ => make_cmp_base c args vl

/-- `ConstpropOp.make_select`. -/
def make_select [CompilerOptions] (c : Condition) (ty : Typ)
    (r₁ r₂ : reg) (args : List reg) (vl : List aval) : Operation × List reg :=
  match resolve_branch (eval_static_condition c vl) with
  | some b => (.Omove, [if b then r₁ else r₂])
  | none =>
      let (c', args') := cond_strength_reduction c args vl
      (.Osel c' ty, r₁ :: r₂ :: args')

/-! ## Addressing-mode strength reduction -/

/-- `ConstpropOp.addr_strength_reduction_32_generic`. -/
def addr_strength_reduction_32_generic (addr : Addressing) (args : List reg)
    (vl : List aval) : Addressing × List reg :=
  match addr, args, vl with
  | .Aindexed2 ofs, [_r₁, r₂], [.I n₁, _v₂] =>
      (.Aindexed (I32.signed n₁ + ofs), [r₂])
  | .Aindexed2 ofs, [r₁, _r₂], [_v₁, .I n₂] =>
      (.Aindexed (I32.signed n₂ + ofs), [r₁])
  | .Aindexed2scaled sc ofs, [r₁, _r₂], [_v₁, .I n₂] =>
      (.Aindexed (I32.signed n₂ * sc + ofs), [r₁])
  | .Aindexed2scaled sc ofs, [_r₁, r₂], [.I n₁, _v₂] =>
      (.Ascaled sc (I32.signed n₁ + ofs), [r₂])
  | _, _, _ => (addr, args)

/-- `ConstpropOp.addr_strength_reduction_32`. -/
def addr_strength_reduction_32 (addr : Addressing) (args : List reg)
    (vl : List aval) : Addressing × List reg :=
  if Archi.ptr64 then addr_strength_reduction_32_generic addr args vl
  else
    match addr, args, vl with
    | .Aindexed ofs, [_r₁], [.Ptr (.Gl id n)] =>
        (.Aglobal id (POfs.add n (POfs.repr ofs)), [])
    | .Aindexed ofs, [_r₁], [.Ptr (.Stk n)] =>
        (.Ainstack (POfs.add n (POfs.repr ofs)), [])
    | .Aindexed2 ofs, [_r₁, _r₂], [.Ptr (.Gl id n₁), .I n₂] =>
        (.Aglobal id (POfs.add (POfs.add n₁ (POfs.of_int n₂)) (POfs.repr ofs)), [])
    | .Aindexed2 ofs, [_r₁, _r₂], [.I n₁, .Ptr (.Gl id n₂)] =>
        (.Aglobal id (POfs.add (POfs.add n₂ (POfs.of_int n₁)) (POfs.repr ofs)), [])
    | .Aindexed2 ofs, [_r₁, _r₂], [.Ptr (.Stk n₁), .I n₂] =>
        (.Ainstack (POfs.add (POfs.add n₁ (POfs.of_int n₂)) (POfs.repr ofs)), [])
    | .Aindexed2 ofs, [_r₁, _r₂], [.I n₁, .Ptr (.Stk n₂)] =>
        (.Ainstack (POfs.add (POfs.add (POfs.of_int n₁) n₂) (POfs.repr ofs)), [])
    | .Aindexed2 ofs, [_r₁, r₂], [.Ptr (.Gl id n₁), _v₂] =>
        (.Abased id (POfs.add n₁ (POfs.repr ofs)), [r₂])
    | .Aindexed2 ofs, [r₁, _r₂], [_v₁, .Ptr (.Gl id n₂)] =>
        (.Abased id (POfs.add n₂ (POfs.repr ofs)), [r₁])
    | .Aindexed2scaled sc ofs, [_r₁, _r₂],
        [.Ptr (.Gl id n₁), .I n₂] =>
        (.Aglobal id
          (POfs.add
            (POfs.add n₁ (POfs.of_int (I32.mul n₂ (I32.repr sc))))
            (POfs.repr ofs)), [])
    | .Aindexed2scaled sc ofs, [_r₁, r₂], [.Ptr (.Gl id n₁), _v₂] =>
        (.Abasedscaled sc id (POfs.add n₁ (POfs.repr ofs)), [r₂])
    | .Abased id ofs, [_r₁], [.I n₁] =>
        (.Aglobal id (POfs.add ofs (POfs.of_int n₁)), [])
    | .Abasedscaled sc id ofs, [_r₁], [.I n₁] =>
        (.Aglobal id (POfs.add ofs (POfs.of_int (I32.mul n₁ (I32.repr sc)))), [])
    | _, _, _ => addr_strength_reduction_32_generic addr args vl

/-- `ConstpropOp.addr_strength_reduction_64_generic`. -/
def addr_strength_reduction_64_generic (addr : Addressing) (args : List reg)
    (vl : List aval) : Addressing × List reg :=
  match addr, args, vl with
  | .Aindexed2 ofs, [_r₁, r₂], [.L n₁, _v₂] =>
      (.Aindexed (I64.signed n₁ + ofs), [r₂])
  | .Aindexed2 ofs, [r₁, _r₂], [_v₁, .L n₂] =>
      (.Aindexed (I64.signed n₂ + ofs), [r₁])
  | .Aindexed2scaled sc ofs, [r₁, _r₂], [_v₁, .L n₂] =>
      (.Aindexed (I64.signed n₂ * sc + ofs), [r₁])
  | .Aindexed2scaled sc ofs, [_r₁, r₂], [.L n₁, _v₂] =>
      (.Ascaled sc (I64.signed n₁ + ofs), [r₂])
  | _, _, _ => (addr, args)

/-- `ConstpropOp.addr_strength_reduction_64`. -/
def addr_strength_reduction_64 (addr : Addressing) (args : List reg)
    (vl : List aval) : Addressing × List reg :=
  if !Archi.ptr64 then addr_strength_reduction_64_generic addr args vl
  else
    match addr, args, vl with
    | .Aindexed ofs, [_r₁], [.Ptr (.Gl id n)] =>
        (.Aglobal id (POfs.add n (POfs.repr ofs)), [])
    | .Aindexed ofs, [_r₁], [.Ptr (.Stk n)] =>
        (.Ainstack (POfs.add n (POfs.repr ofs)), [])
    | .Aindexed2 ofs, [_r₁, _r₂], [.Ptr (.Gl id n₁), .L n₂] =>
        (.Aglobal id (POfs.add (POfs.add n₁ (POfs.of_int64 n₂)) (POfs.repr ofs)), [])
    | .Aindexed2 ofs, [_r₁, _r₂], [.L n₁, .Ptr (.Gl id n₂)] =>
        (.Aglobal id (POfs.add (POfs.add n₂ (POfs.of_int64 n₁)) (POfs.repr ofs)), [])
    | .Aindexed2 ofs, [_r₁, _r₂], [.Ptr (.Stk n₁), .L n₂] =>
        (.Ainstack (POfs.add (POfs.add n₁ (POfs.of_int64 n₂)) (POfs.repr ofs)), [])
    | .Aindexed2 ofs, [_r₁, _r₂], [.L n₁, .Ptr (.Stk n₂)] =>
        (.Ainstack (POfs.add (POfs.add (POfs.of_int64 n₁) n₂) (POfs.repr ofs)), [])
    | .Aindexed2scaled sc ofs, [_r₁, _r₂],
        [.Ptr (.Gl id n₁), .L n₂] =>
        (.Aglobal id
          (POfs.add
            (POfs.add n₁ (POfs.of_int64 (I64.mul n₂ (I64.repr sc))))
            (POfs.repr ofs)), [])
    | _, _, _ => addr_strength_reduction_64_generic addr args vl

/-- `ConstpropOp.addr_strength_reduction`. -/
def addr_strength_reduction (addr : Addressing) (args : List reg)
    (vl : List aval) : Addressing × List reg :=
  let result :=
    if Archi.ptr64 then addr_strength_reduction_64 addr args vl
    else addr_strength_reduction_32 addr args vl
  if addressing_valid result.1 then result else (addr, args)

/-! ## Operation smart constructors -/

/-- `ConstpropOp.make_addimm`. -/
def make_addimm (n : Int32) (r : reg) : Operation × List reg :=
  if I32.eq n I32.zero then (.Omove, [r])
  else (.Olea (.Aindexed (I32.signed n)), [r])

/-- `ConstpropOp.make_shlimm`. -/
def make_shlimm (n : Int32) (r₁ r₂ : reg) : Operation × List reg :=
  if I32.eq n I32.zero then (.Omove, [r₁])
  else if I32.ltu n I32.iwordsize then (.Oshlimm n, [r₁])
  else (.Oshl, [r₁, r₂])

/-- `ConstpropOp.make_shrimm`. -/
def make_shrimm (n : Int32) (r₁ r₂ : reg) : Operation × List reg :=
  if I32.eq n I32.zero then (.Omove, [r₁])
  else if I32.ltu n I32.iwordsize then (.Oshrimm n, [r₁])
  else (.Oshr, [r₁, r₂])

/-- `ConstpropOp.make_shruimm`. -/
def make_shruimm (n : Int32) (r₁ r₂ : reg) : Operation × List reg :=
  if I32.eq n I32.zero then (.Omove, [r₁])
  else if I32.ltu n I32.iwordsize then (.Oshruimm n, [r₁])
  else (.Oshru, [r₁, r₂])

/-- `ConstpropOp.make_mulimm`. -/
def make_mulimm (n : Int32) (r : reg) : Operation × List reg :=
  if I32.eq n I32.zero then (.Ointconst I32.zero, [])
  else if I32.eq n I32.one then (.Omove, [r])
  else
    match I32.is_power2 n with
    | some l => (.Oshlimm l, [r])
    | none => (.Omulimm n, [r])

/-- `ConstpropOp.make_andimm`. -/
def make_andimm (n : Int32) (r : reg) (a : aval) : Operation × List reg :=
  if I32.eq n I32.zero then (.Ointconst I32.zero, [])
  else if I32.eq n I32.mone then (.Omove, [r])
  else if match a with
    | .Uns _ m => I32.eq (I32.zero_ext m (I32.not n)) I32.zero
    | _ => false
  then (.Omove, [r])
  else (.Oandimm n, [r])

/-- `ConstpropOp.make_orimm`. -/
def make_orimm (n : Int32) (r : reg) : Operation × List reg :=
  if I32.eq n I32.zero then (.Omove, [r])
  else if I32.eq n I32.mone then (.Ointconst I32.mone, [])
  else (.Oorimm n, [r])

/-- `ConstpropOp.make_xorimm`. -/
def make_xorimm (n : Int32) (r : reg) : Operation × List reg :=
  if I32.eq n I32.zero then (.Omove, [r])
  else if I32.eq n I32.mone then (.Onot, [r])
  else (.Oxorimm n, [r])

/-- `ConstpropOp.make_divimm`. -/
def make_divimm (n : Int32) (r₁ r₂ : reg) : Operation × List reg :=
  if I32.eq n I32.one then (.Omove, [r₁])
  else
    match I32.is_power2 n with
    | some l =>
        if I32.ltu l (I32.repr 31) then (.Oshrximm l, [r₁])
        else (.Odiv, [r₁, r₂])
    | none => (.Odiv, [r₁, r₂])

/-- `ConstpropOp.make_divuimm`. -/
def make_divuimm (n : Int32) (r₁ r₂ : reg) : Operation × List reg :=
  if I32.eq n I32.one then (.Omove, [r₁])
  else
    match I32.is_power2 n with
    | some l => (.Oshruimm l, [r₁])
    | none => (.Odivu, [r₁, r₂])

/-- `ConstpropOp.make_moduimm`. -/
def make_moduimm (n : Int32) (r₁ r₂ : reg) : Operation × List reg :=
  match I32.is_power2 n with
  | some _ => (.Oandimm (I32.sub n I32.one), [r₁])
  | none => (.Omodu, [r₁, r₂])

/-- `ConstpropOp.make_addlimm`. -/
def make_addlimm (n : Int64) (r : reg) : Operation × List reg :=
  if I64.eq n I64.zero then (.Omove, [r])
  else (.Oleal (.Aindexed (I64.signed n)), [r])

/-- `ConstpropOp.make_shllimm`. -/
def make_shllimm (n : Int32) (r₁ r₂ : reg) : Operation × List reg :=
  if I32.eq n I32.zero then (.Omove, [r₁])
  else if I32.ltu n I64.iwordsize' then (.Oshllimm n, [r₁])
  else (.Oshll, [r₁, r₂])

/-- `ConstpropOp.make_shrlimm`. -/
def make_shrlimm (n : Int32) (r₁ r₂ : reg) : Operation × List reg :=
  if I32.eq n I32.zero then (.Omove, [r₁])
  else if I32.ltu n I64.iwordsize' then (.Oshrlimm n, [r₁])
  else (.Oshrl, [r₁, r₂])

/-- `ConstpropOp.make_shrluimm`. -/
def make_shrluimm (n : Int32) (r₁ r₂ : reg) : Operation × List reg :=
  if I32.eq n I32.zero then (.Omove, [r₁])
  else if I32.ltu n I64.iwordsize' then (.Oshrluimm n, [r₁])
  else (.Oshrlu, [r₁, r₂])

/-- `ConstpropOp.make_mullimm`. -/
def make_mullimm (n : Int64) (r : reg) : Operation × List reg :=
  if I64.eq n I64.zero then (.Olongconst I64.zero, [])
  else if I64.eq n I64.one then (.Omove, [r])
  else
    match I64.is_power2' n with
    | some l => (.Oshllimm l, [r])
    | none => (.Omullimm n, [r])

/-- `ConstpropOp.make_andlimm`. -/
def make_andlimm (n : Int64) (r : reg) (_a : aval) : Operation × List reg :=
  if I64.eq n I64.zero then (.Olongconst I64.zero, [])
  else if I64.eq n I64.mone then (.Omove, [r])
  else (.Oandlimm n, [r])

/-- `ConstpropOp.make_orlimm`. -/
def make_orlimm (n : Int64) (r : reg) : Operation × List reg :=
  if I64.eq n I64.zero then (.Omove, [r])
  else if I64.eq n I64.mone then (.Olongconst I64.mone, [])
  else (.Oorlimm n, [r])

/-- `ConstpropOp.make_xorlimm`. -/
def make_xorlimm (n : Int64) (r : reg) : Operation × List reg :=
  if I64.eq n I64.zero then (.Omove, [r])
  else if I64.eq n I64.mone then (.Onotl, [r])
  else (.Oxorlimm n, [r])

/-- `ConstpropOp.make_divlimm`. -/
def make_divlimm (n : Int64) (r₁ r₂ : reg) : Operation × List reg :=
  match I64.is_power2' n with
  | some l =>
      if I32.ltu l (I32.repr 63) then (.Oshrxlimm l, [r₁])
      else (.Odivl, [r₁, r₂])
  | none => (.Odivl, [r₁, r₂])

/-- `ConstpropOp.make_divluimm`. -/
def make_divluimm (n : Int64) (r₁ r₂ : reg) : Operation × List reg :=
  match I64.is_power2' n with
  | some l => (.Oshrluimm l, [r₁])
  | none => (.Odivlu, [r₁, r₂])

/-- `ConstpropOp.make_modluimm`. -/
def make_modluimm (n : Int64) (r₁ r₂ : reg) : Operation × List reg :=
  match I64.is_power2 n with
  | some _ => (.Oandlimm (I64.sub n I64.one), [r₁])
  | none => (.Omodlu, [r₁, r₂])

/-- `ConstpropOp.make_mulfimm`. -/
def make_mulfimm (n : Float) (r r₁ r₂ : reg) : Operation × List reg :=
  if n = Float.of_int (I32.repr 2) then (.Oaddf, [r, r])
  else (.Omulf, [r₁, r₂])

/-- `ConstpropOp.make_mulfsimm`. -/
def make_mulfsimm (n : Float32') (r r₁ r₂ : reg) : Operation × List reg :=
  if n = Float32'.of_int (I32.repr 2) then (.Oaddfs, [r, r])
  else (.Omulfs, [r₁, r₂])

/-- `ConstpropOp.make_cast8signed`. -/
def make_cast8signed (r : reg) (a : aval) : Operation × List reg :=
  if vincl a (.Sgn .Ptop 8) then (.Omove, [r]) else (.Ocast8signed, [r])

/-- `ConstpropOp.make_cast8unsigned`. -/
def make_cast8unsigned (r : reg) (a : aval) : Operation × List reg :=
  if vincl a (.Uns .Ptop 8) then (.Omove, [r]) else (.Ocast8unsigned, [r])

/-- `ConstpropOp.make_cast16signed`. -/
def make_cast16signed (r : reg) (a : aval) : Operation × List reg :=
  if vincl a (.Sgn .Ptop 16) then (.Omove, [r]) else (.Ocast16signed, [r])

/-- `ConstpropOp.make_cast16unsigned`. -/
def make_cast16unsigned (r : reg) (a : aval) : Operation × List reg :=
  if vincl a (.Uns .Ptop 16) then (.Omove, [r]) else (.Ocast16unsigned, [r])

/-! ## Whole-operation strength reduction -/

/-- `ConstpropOp.op_strength_reduction`. -/
def op_strength_reduction [CompilerOptions] (op : Operation) (args : List reg)
    (vl : List aval) : Operation × List reg :=
  match op, args, vl with
  | .Ocast8signed, [r₁], [v₁] => make_cast8signed r₁ v₁
  | .Ocast8unsigned, [r₁], [v₁] => make_cast8unsigned r₁ v₁
  | .Ocast16signed, [r₁], [v₁] => make_cast16signed r₁ v₁
  | .Ocast16unsigned, [r₁], [v₁] => make_cast16unsigned r₁ v₁
  | .Osub, [r₁, _r₂], [_v₁, .I n₂] => make_addimm (I32.neg n₂) r₁
  | .Omul, [_r₁, r₂], [.I n₁, _v₂] => make_mulimm n₁ r₂
  | .Omul, [r₁, _r₂], [_v₁, .I n₂] => make_mulimm n₂ r₁
  | .Odiv, [r₁, r₂], [_v₁, .I n₂] => make_divimm n₂ r₁ r₂
  | .Odivu, [r₁, r₂], [_v₁, .I n₂] => make_divuimm n₂ r₁ r₂
  | .Omodu, [r₁, r₂], [_v₁, .I n₂] => make_moduimm n₂ r₁ r₂
  | .Oand, [_r₁, r₂], [.I n₁, v₂] => make_andimm n₁ r₂ v₂
  | .Oand, [r₁, _r₂], [v₁, .I n₂] => make_andimm n₂ r₁ v₁
  | .Oandimm n, [r₁], [v₁] => make_andimm n r₁ v₁
  | .Oor, [_r₁, r₂], [.I n₁, _v₂] => make_orimm n₁ r₂
  | .Oor, [r₁, _r₂], [_v₁, .I n₂] => make_orimm n₂ r₁
  | .Oxor, [_r₁, r₂], [.I n₁, _v₂] => make_xorimm n₁ r₂
  | .Oxor, [r₁, _r₂], [_v₁, .I n₂] => make_xorimm n₂ r₁
  | .Oshl, [r₁, r₂], [_v₁, .I n₂] => make_shlimm n₂ r₁ r₂
  | .Oshr, [r₁, r₂], [_v₁, .I n₂] => make_shrimm n₂ r₁ r₂
  | .Oshru, [r₁, r₂], [_v₁, .I n₂] => make_shruimm n₂ r₁ r₂
  | .Olea addr, _, _ =>
      let (addr', args') := addr_strength_reduction_32 addr args vl
      (.Olea addr', args')
  | .Osubl, [r₁, _r₂], [_v₁, .L n₂] => make_addlimm (I64.neg n₂) r₁
  | .Omull, [_r₁, r₂], [.L n₁, _v₂] => make_mullimm n₁ r₂
  | .Omull, [r₁, _r₂], [_v₁, .L n₂] => make_mullimm n₂ r₁
  | .Odivl, [r₁, r₂], [_v₁, .L n₂] => make_divlimm n₂ r₁ r₂
  | .Odivlu, [r₁, r₂], [_v₁, .L n₂] => make_divluimm n₂ r₁ r₂
  | .Omodlu, [r₁, r₂], [_v₁, .L n₂] => make_modluimm n₂ r₁ r₂
  | .Oandl, [_r₁, r₂], [.L n₁, v₂] => make_andlimm n₁ r₂ v₂
  | .Oandl, [r₁, _r₂], [v₁, .L n₂] => make_andlimm n₂ r₁ v₁
  | .Oandlimm n, [r₁], [v₁] => make_andlimm n r₁ v₁
  | .Oorl, [_r₁, r₂], [.L n₁, _v₂] => make_orlimm n₁ r₂
  | .Oorl, [r₁, _r₂], [_v₁, .L n₂] => make_orlimm n₂ r₁
  | .Oxorl, [_r₁, r₂], [.L n₁, _v₂] => make_xorlimm n₁ r₂
  | .Oxorl, [r₁, _r₂], [_v₁, .L n₂] => make_xorlimm n₂ r₁
  | .Oshll, [r₁, r₂], [_v₁, .I n₂] => make_shllimm n₂ r₁ r₂
  | .Oshrl, [r₁, r₂], [_v₁, .I n₂] => make_shrlimm n₂ r₁ r₂
  | .Oshrlu, [r₁, r₂], [_v₁, .I n₂] => make_shrluimm n₂ r₁ r₂
  | .Oleal addr, _, _ =>
      let (addr', args') := addr_strength_reduction_64 addr args vl
      (.Oleal addr', args')
  | .Ocmp c, _, _ => make_cmp c args vl
  | .Osel c ty, r₁ :: r₂ :: condArgs, _v₁ :: _v₂ :: condVals =>
      make_select c ty r₁ r₂ condArgs condVals
  | .Omulf, [r₁, r₂], [_v₁, .F n₂] => make_mulfimm n₂ r₁ r₁ r₂
  | .Omulf, [r₁, r₂], [.F n₁, _v₂] => make_mulfimm n₁ r₂ r₁ r₂
  | .Omulfs, [r₁, r₂], [_v₁, .FS n₂] => make_mulfsimm n₂ r₁ r₁ r₂
  | .Omulfs, [r₁, r₂], [.FS n₁, _v₂] => make_mulfsimm n₁ r₂ r₁ r₂
  | _, _, _ => (op, args)

end ConstpropOp
end LCC
