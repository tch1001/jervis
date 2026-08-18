/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/Cshmgen.v`.

  Translation from Clight to Csharpminor, resolving all C type-dependent
  operations and structured control constructs.
-/
import LCC.Cfrontend.Clight
import LCC.Cfrontend.Csharpminor
import LCC.X86.Conventions1

namespace LCC
namespace Cshmgen

open Ctypes Cop Cminor

abbrev expr := Csharpminor.Expr
abbrev stmt := Csharpminor.Stmt
abbrev lbl_stmt := Csharpminor.LblStmt
abbrev function := Csharpminor.Function
abbrev fundef := Csharpminor.fundef
abbrev program := Csharpminor.program

def make_intconst (n : Int32) : expr := .Econst (.Ointconst n)
def make_longconst (n : Int64) : expr := .Econst (.Olongconst n)
def make_floatconst (f : Float) : expr := .Econst (.Ofloatconst f)
def make_singleconst (f : Float32') : expr := .Econst (.Osingleconst f)

def make_ptrofsconst (n : Int) : expr :=
  if Archi.ptr64 then make_longconst (I64.repr n) else make_intconst (I32.repr n)

def make_singleoffloat (e : expr) : expr := .Eunop .Osingleoffloat e
def make_floatofsingle (e : expr) : expr := .Eunop .Ofloatofsingle e

def make_floatofint (e : expr) : signedness → expr
  | .Signed => .Eunop .Ofloatofint e
  | .Unsigned => .Eunop .Ofloatofintu e

def make_singleofint (e : expr) : signedness → expr
  | .Signed => .Eunop .Osingleofint e
  | .Unsigned => .Eunop .Osingleofintu e

def make_intoffloat (e : expr) : signedness → expr
  | .Signed => .Eunop .Ointoffloat e
  | .Unsigned => .Eunop .Ointuoffloat e

def make_intofsingle (e : expr) : signedness → expr
  | .Signed => .Eunop .Ointofsingle e
  | .Unsigned => .Eunop .Ointuofsingle e

def make_longofint (e : expr) : signedness → expr
  | .Signed => .Eunop .Olongofint e
  | .Unsigned => .Eunop .Olongofintu e

def make_floatoflong (e : expr) : signedness → expr
  | .Signed => .Eunop .Ofloatoflong e
  | .Unsigned => .Eunop .Ofloatoflongu e

def make_singleoflong (e : expr) : signedness → expr
  | .Signed => .Eunop .Osingleoflong e
  | .Unsigned => .Eunop .Osingleoflongu e

def make_longoffloat (e : expr) : signedness → expr
  | .Signed => .Eunop .Olongoffloat e
  | .Unsigned => .Eunop .Olonguoffloat e

def make_longofsingle (e : expr) : signedness → expr
  | .Signed => .Eunop .Olongofsingle e
  | .Unsigned => .Eunop .Olonguofsingle e

def make_cmpu_ne_zero (e : expr) : expr :=
  match e with
  | .Ebinop (.Ocmp _) _ _
  | .Ebinop (.Ocmpu _) _ _
  | .Ebinop (.Ocmpf _) _ _
  | .Ebinop (.Ocmpfs _) _ _
  | .Ebinop (.Ocmpl _) _ _
  | .Ebinop (.Ocmplu _) _ _ => e
  | _ => .Ebinop (.Ocmpu .Cne) e (make_intconst I32.zero)

def sizeof (ce : composite_env) (t : Ctypes.type) : Res Int :=
  if complete_type ce t then .ok (Ctypes.sizeof ce t)
  else .error (msg "incomplete type")

def alignof (ce : composite_env) (t : Ctypes.type) : Res Int :=
  if complete_type ce t then .ok (Ctypes.alignof ce t)
  else .error (msg "incomplete type")

def make_cast_int (e : expr) : intsize → signedness → expr
  | .I8, .Signed => .Eunop .Ocast8signed e
  | .I8, .Unsigned => .Eunop .Ocast8unsigned e
  | .I16, .Signed => .Eunop .Ocast16signed e
  | .I16, .Unsigned => .Eunop .Ocast16unsigned e
  | .I32, _ => e
  | .IBool, _ => make_cmpu_ne_zero e

def make_cast (fromTy toTy : Ctypes.type) (e : expr) : Res expr :=
  match classify_cast fromTy toTy with
  | .cast_case_pointer => .ok e
  | .cast_case_i2i sz si => .ok (make_cast_int e sz si)
  | .cast_case_f2f | .cast_case_s2s | .cast_case_l2l => .ok e
  | .cast_case_f2s => .ok (make_singleoffloat e)
  | .cast_case_s2f => .ok (make_floatofsingle e)
  | .cast_case_i2f si => .ok (make_floatofint e si)
  | .cast_case_i2s si => .ok (make_singleofint e si)
  | .cast_case_f2i sz si => .ok (make_cast_int (make_intoffloat e si) sz si)
  | .cast_case_s2i sz si => .ok (make_cast_int (make_intofsingle e si) sz si)
  | .cast_case_i2l si => .ok (make_longofint e si)
  | .cast_case_l2i sz si => .ok (make_cast_int (.Eunop .Ointoflong e) sz si)
  | .cast_case_l2f si => .ok (make_floatoflong e si)
  | .cast_case_l2s si => .ok (make_singleoflong e si)
  | .cast_case_f2l si => .ok (make_longoffloat e si)
  | .cast_case_s2l si => .ok (make_longofsingle e si)
  | .cast_case_i2bool => .ok (make_cmpu_ne_zero e)
  | .cast_case_f2bool =>
      .ok (.Ebinop (.Ocmpf .Cne) e (make_floatconst Float.zero))
  | .cast_case_s2bool =>
      .ok (.Ebinop (.Ocmpfs .Cne) e (make_singleconst Float32'.zero))
  | .cast_case_l2bool =>
      .ok (.Ebinop (.Ocmplu .Cne) e (make_longconst I64.zero))
  | .cast_case_struct .. | .cast_case_union .. | .cast_case_void => .ok e
  | .cast_case_default => .error (msg "Cshmgen.make_cast")

def make_boolean (e : expr) (ty : Ctypes.type) : expr :=
  match classify_bool ty with
  | .bool_case_i => make_cmpu_ne_zero e
  | .bool_case_f => .Ebinop (.Ocmpf .Cne) e (make_floatconst Float.zero)
  | .bool_case_s => .Ebinop (.Ocmpfs .Cne) e (make_singleconst Float32'.zero)
  | .bool_case_l => .Ebinop (.Ocmplu .Cne) e (make_longconst I64.zero)
  | .bool_default => e

def make_notbool (e : expr) (ty : Ctypes.type) : Res expr :=
  match classify_bool ty with
  | .bool_case_i => .ok (.Ebinop (.Ocmpu .Ceq) e (make_intconst I32.zero))
  | .bool_case_f => .ok (.Ebinop (.Ocmpf .Ceq) e (make_floatconst Float.zero))
  | .bool_case_s =>
      .ok (.Ebinop (.Ocmpfs .Ceq) e (make_singleconst Float32'.zero))
  | .bool_case_l => .ok (.Ebinop (.Ocmplu .Ceq) e (make_longconst I64.zero))
  | .bool_default => .error (msg "Cshmgen.make_notbool")

def make_neg (e : expr) (ty : Ctypes.type) : Res expr :=
  match classify_neg ty with
  | .neg_case_i _ => .ok (.Eunop .Onegint e)
  | .neg_case_f => .ok (.Eunop .Onegf e)
  | .neg_case_s => .ok (.Eunop .Onegfs e)
  | .neg_case_l _ => .ok (.Eunop .Onegl e)
  | .neg_default => .error (msg "Cshmgen.make_neg")

def make_absfloat (e : expr) (ty : Ctypes.type) : Res expr :=
  match classify_neg ty with
  | .neg_case_i sg => .ok (.Eunop .Oabsf (make_floatofint e sg))
  | .neg_case_f => .ok (.Eunop .Oabsf e)
  | .neg_case_s => .ok (.Eunop .Oabsf (make_floatofsingle e))
  | .neg_case_l sg => .ok (.Eunop .Oabsf (make_floatoflong e sg))
  | .neg_default => .error (msg "Cshmgen.make_absfloat")

def make_notint (e : expr) (ty : Ctypes.type) : Res expr :=
  match classify_notint ty with
  | .notint_case_i _ => .ok (.Eunop .Onotint e)
  | .notint_case_l _ => .ok (.Eunop .Onotl e)
  | .notint_default => .error (msg "Cshmgen.make_notint")

def make_binarith (iop iopu fop sop lop lopu : BinaryOperation)
    (e₁ : expr) (ty₁ : Ctypes.type) (e₂ : expr) (ty₂ : Ctypes.type) :
    Res expr := do
  let c := classify_binarith ty₁ ty₂
  let ty := binarith_type c
  let e₁' ← make_cast ty₁ ty e₁
  let e₂' ← make_cast ty₂ ty e₂
  match c with
  | .bin_case_i .Signed => .ok (.Ebinop iop e₁' e₂')
  | .bin_case_i .Unsigned => .ok (.Ebinop iopu e₁' e₂')
  | .bin_case_f => .ok (.Ebinop fop e₁' e₂')
  | .bin_case_s => .ok (.Ebinop sop e₁' e₂')
  | .bin_case_l .Signed => .ok (.Ebinop lop e₁' e₂')
  | .bin_case_l .Unsigned => .ok (.Ebinop lopu e₁' e₂')
  | .bin_default => .error (msg "Cshmgen.make_binarith")

def make_add_ptr_int (ce : composite_env) (ty : Ctypes.type)
    (si : signedness) (e₁ e₂ : expr) : Res expr := do
  let sz ← sizeof ce ty
  if Archi.ptr64 then
    .ok (.Ebinop .Oaddl e₁
      (.Ebinop .Omull (make_longconst (I64.repr sz)) (make_longofint e₂ si)))
  else
    .ok (.Ebinop .Oadd e₁ (.Ebinop .Omul (make_intconst (I32.repr sz)) e₂))

def make_add_ptr_long (ce : composite_env) (ty : Ctypes.type)
    (e₁ e₂ : expr) : Res expr := do
  let sz ← sizeof ce ty
  if Archi.ptr64 then
    .ok (.Ebinop .Oaddl e₁ (.Ebinop .Omull (make_longconst (I64.repr sz)) e₂))
  else
    .ok (.Ebinop .Oadd e₁
      (.Ebinop .Omul (make_intconst (I32.repr sz)) (.Eunop .Ointoflong e₂)))

def make_add (ce : composite_env) (e₁ : expr) (ty₁ : Ctypes.type)
    (e₂ : expr) (ty₂ : Ctypes.type) : Res expr :=
  match classify_add ty₁ ty₂ with
  | .add_case_pi ty si => make_add_ptr_int ce ty si e₁ e₂
  | .add_case_pl ty => make_add_ptr_long ce ty e₁ e₂
  | .add_case_ip si ty => make_add_ptr_int ce ty si e₂ e₁
  | .add_case_lp ty => make_add_ptr_long ce ty e₂ e₁
  | .add_default =>
      make_binarith .Oadd .Oadd .Oaddf .Oaddfs .Oaddl .Oaddl e₁ ty₁ e₂ ty₂

def make_sub (ce : composite_env) (e₁ : expr) (ty₁ : Ctypes.type)
    (e₂ : expr) (ty₂ : Ctypes.type) : Res expr :=
  match classify_sub ty₁ ty₂ with
  | .sub_case_pi ty si => do
      let sz ← sizeof ce ty
      if Archi.ptr64 then
        .ok (.Ebinop .Osubl e₁
          (.Ebinop .Omull (make_longconst (I64.repr sz)) (make_longofint e₂ si)))
      else
        .ok (.Ebinop .Osub e₁ (.Ebinop .Omul (make_intconst (I32.repr sz)) e₂))
  | .sub_case_pp ty => do
      let sz ← sizeof ce ty
      if Archi.ptr64 then
        .ok (.Ebinop .Odivl (.Ebinop .Osubl e₁ e₂) (make_longconst (I64.repr sz)))
      else
        .ok (.Ebinop .Odiv (.Ebinop .Osub e₁ e₂) (make_intconst (I32.repr sz)))
  | .sub_case_pl ty => do
      let sz ← sizeof ce ty
      if Archi.ptr64 then
        .ok (.Ebinop .Osubl e₁ (.Ebinop .Omull (make_longconst (I64.repr sz)) e₂))
      else
        .ok (.Ebinop .Osub e₁ (.Ebinop .Omul (make_intconst (I32.repr sz))
          (.Eunop .Ointoflong e₂)))
  | .sub_default =>
      make_binarith .Osub .Osub .Osubf .Osubfs .Osubl .Osubl e₁ ty₁ e₂ ty₂

def make_mul (e₁ : expr) (ty₁ : Ctypes.type) (e₂ : expr) (ty₂ : Ctypes.type) :=
  make_binarith .Omul .Omul .Omulf .Omulfs .Omull .Omull e₁ ty₁ e₂ ty₂

def make_div (e₁ : expr) (ty₁ : Ctypes.type) (e₂ : expr) (ty₂ : Ctypes.type) :=
  make_binarith .Odiv .Odivu .Odivf .Odivfs .Odivl .Odivlu e₁ ty₁ e₂ ty₂

def make_binarith_int (iop iopu lop lopu : BinaryOperation)
    (e₁ : expr) (ty₁ : Ctypes.type) (e₂ : expr) (ty₂ : Ctypes.type) :
    Res expr := do
  let c := classify_binarith ty₁ ty₂
  let ty := binarith_type c
  let e₁' ← make_cast ty₁ ty e₁
  let e₂' ← make_cast ty₂ ty e₂
  match c with
  | .bin_case_i .Signed => .ok (.Ebinop iop e₁' e₂')
  | .bin_case_i .Unsigned => .ok (.Ebinop iopu e₁' e₂')
  | .bin_case_l .Signed => .ok (.Ebinop lop e₁' e₂')
  | .bin_case_l .Unsigned => .ok (.Ebinop lopu e₁' e₂')
  | _ => .error (msg "Cshmgen.make_binarith_int")

def make_mod (e₁ : expr) (ty₁ : Ctypes.type) (e₂ : expr) (ty₂ : Ctypes.type) :=
  make_binarith_int .Omod .Omodu .Omodl .Omodlu e₁ ty₁ e₂ ty₂
def make_and (e₁ : expr) (ty₁ : Ctypes.type) (e₂ : expr) (ty₂ : Ctypes.type) :=
  make_binarith_int .Oand .Oand .Oandl .Oandl e₁ ty₁ e₂ ty₂
def make_or (e₁ : expr) (ty₁ : Ctypes.type) (e₂ : expr) (ty₂ : Ctypes.type) :=
  make_binarith_int .Oor .Oor .Oorl .Oorl e₁ ty₁ e₂ ty₂
def make_xor (e₁ : expr) (ty₁ : Ctypes.type) (e₂ : expr) (ty₂ : Ctypes.type) :=
  make_binarith_int .Oxor .Oxor .Oxorl .Oxorl e₁ ty₁ e₂ ty₂

def make_shl (e₁ : expr) (ty₁ : Ctypes.type) (e₂ : expr) (ty₂ : Ctypes.type) :
    Res expr :=
  match classify_shift ty₁ ty₂ with
  | .shift_case_ii _ => .ok (.Ebinop .Oshl e₁ e₂)
  | .shift_case_li _ => .ok (.Ebinop .Oshll e₁ e₂)
  | .shift_case_il _ => .ok (.Ebinop .Oshl e₁ (.Eunop .Ointoflong e₂))
  | .shift_case_ll _ => .ok (.Ebinop .Oshll e₁ (.Eunop .Ointoflong e₂))
  | .shift_default => .error (msg "Cshmgen.make_shl")

def make_shr (e₁ : expr) (ty₁ : Ctypes.type) (e₂ : expr) (ty₂ : Ctypes.type) :
    Res expr :=
  match classify_shift ty₁ ty₂ with
  | .shift_case_ii .Signed => .ok (.Ebinop .Oshr e₁ e₂)
  | .shift_case_ii .Unsigned => .ok (.Ebinop .Oshru e₁ e₂)
  | .shift_case_li .Signed => .ok (.Ebinop .Oshrl e₁ e₂)
  | .shift_case_li .Unsigned => .ok (.Ebinop .Oshrlu e₁ e₂)
  | .shift_case_il .Signed => .ok (.Ebinop .Oshr e₁ (.Eunop .Ointoflong e₂))
  | .shift_case_il .Unsigned => .ok (.Ebinop .Oshru e₁ (.Eunop .Ointoflong e₂))
  | .shift_case_ll .Signed => .ok (.Ebinop .Oshrl e₁ (.Eunop .Ointoflong e₂))
  | .shift_case_ll .Unsigned => .ok (.Ebinop .Oshrlu e₁ (.Eunop .Ointoflong e₂))
  | .shift_default => .error (msg "Cshmgen.make_shr")

def make_cmp_ptr (c : Comparison) (e₁ e₂ : expr) : expr :=
  .Ebinop (if Archi.ptr64 then .Ocmplu c else .Ocmpu c) e₁ e₂

def make_cmp (c : Comparison) (e₁ : expr) (ty₁ : Ctypes.type)
    (e₂ : expr) (ty₂ : Ctypes.type) : Res expr :=
  match classify_cmp ty₁ ty₂ with
  | .cmp_case_pp => .ok (make_cmp_ptr c e₁ e₂)
  | .cmp_case_pi si =>
      .ok (make_cmp_ptr c e₁ (if Archi.ptr64 then make_longofint e₂ si else e₂))
  | .cmp_case_ip si =>
      .ok (make_cmp_ptr c (if Archi.ptr64 then make_longofint e₁ si else e₁) e₂)
  | .cmp_case_pl =>
      .ok (make_cmp_ptr c e₁ (if Archi.ptr64 then e₂ else .Eunop .Ointoflong e₂))
  | .cmp_case_lp =>
      .ok (make_cmp_ptr c (if Archi.ptr64 then e₁ else .Eunop .Ointoflong e₁) e₂)
  | .cmp_default =>
      make_binarith (.Ocmp c) (.Ocmpu c) (.Ocmpf c) (.Ocmpfs c)
        (.Ocmpl c) (.Ocmplu c) e₁ ty₁ e₂ ty₂

def make_extract_bitfield (sz : intsize) (sg : signedness) (pos width : Int)
    (addr : expr) : Res expr :=
  if 0 ≤ pos && 0 < width && pos + width ≤ bitsize_carrier sz then
    let amount₁ := I32.repr ((I32.wordsize : Int) - first_bit sz pos width - width)
    let amount₂ := I32.repr ((I32.wordsize : Int) - width)
    let e₁ := Csharpminor.Expr.Eload (chunk_for_carrier sz) addr
    let e₂ := Csharpminor.Expr.Ebinop .Oshl e₁ (make_intconst amount₁)
    let op := if sz = .IBool || sg = .Unsigned then .Oshru else .Oshr
    .ok (.Ebinop op e₂ (make_intconst amount₂))
  else .error (msg "Cshmgen.extract_bitfield")

def make_load (addr : expr) (ty : Ctypes.type) (bf : bitfield) : Res expr :=
  match bf with
  | .Full =>
      match access_mode ty with
      | .By_value chunk => .ok (.Eload chunk addr)
      | .By_reference | .By_copy => .ok addr
      | .By_nothing => .error (msg "Cshmgen.make_load")
  | .Bits sz sg pos width => make_extract_bitfield sz sg pos width addr

def make_store_bitfield (sz : intsize) (_sg : signedness) (pos width : Int)
    (addr value : expr) : Res stmt :=
  if 0 ≤ pos && 0 < width && pos + width ≤ bitsize_carrier sz then
    let amount := first_bit sz pos width
    let mask := I32.shl (I32.repr ((2 : Int) ^ width.toNat - 1))
      (I32.repr amount)
    let e₁ := Csharpminor.Expr.Eload (chunk_for_carrier sz) addr
    let e₂ := Csharpminor.Expr.Ebinop .Oshl value (make_intconst (I32.repr amount))
    let e₃ := Csharpminor.Expr.Ebinop .Oor
      (.Ebinop .Oand e₂ (make_intconst mask))
      (.Ebinop .Oand e₁ (make_intconst (I32.not mask)))
    .ok (.Sstore (chunk_for_carrier sz) addr e₃)
  else .error (msg "Cshmgen.make_store_bitfield")

def make_memcpy (ce : composite_env) (dst src : expr) (ty : Ctypes.type) :
    Res stmt := do
  let sz ← sizeof ce ty
  .ok (.Sbuiltin none (.EF_memcpy sz (Ctypes.alignof_blockcopy ce ty)) [dst, src])

def make_store (ce : composite_env) (addr : expr) (ty : Ctypes.type)
    (bf : bitfield) (rhs : expr) : Res stmt :=
  match bf with
  | .Full =>
      match access_mode ty with
      | .By_value chunk => .ok (.Sstore chunk addr rhs)
      | .By_copy => make_memcpy ce addr rhs ty
      | _ => .error (msg "Cshmgen.make_store")
  | .Bits sz sg pos width => make_store_bitfield sz sg pos width addr rhs

def transl_unop (op : Cop.unary_operation) (a : expr) (ty : Ctypes.type) :
    Res expr :=
  match op with
  | .Onotbool => make_notbool a ty
  | .Onotint => make_notint a ty
  | .Oneg => make_neg a ty
  | .Oabsfloat => make_absfloat a ty

def transl_binop (ce : composite_env) (op : Cop.binary_operation)
    (a : expr) (ta : Ctypes.type) (b : expr) (tb : Ctypes.type) : Res expr :=
  match op with
  | .Oadd => make_add ce a ta b tb
  | .Osub => make_sub ce a ta b tb
  | .Omul => make_mul a ta b tb
  | .Odiv => make_div a ta b tb
  | .Omod => make_mod a ta b tb
  | .Oand => make_and a ta b tb
  | .Oor => make_or a ta b tb
  | .Oxor => make_xor a ta b tb
  | .Oshl => make_shl a ta b tb
  | .Oshr => make_shr a ta b tb
  | .Oeq => make_cmp .Ceq a ta b tb
  | .One => make_cmp .Cne a ta b tb
  | .Olt => make_cmp .Clt a ta b tb
  | .Ogt => make_cmp .Cgt a ta b tb
  | .Ole => make_cmp .Cle a ta b tb
  | .Oge => make_cmp .Cge a ta b tb

def make_field_access (ce : composite_env) (ty : Ctypes.type) (field : Ident)
    (a : expr) : Res (expr × bitfield) := do
  let (ofs, bf) ←
    match ty with
    | .Tstruct id _ =>
        match PTree.get id ce with
        | none => .error [.MSG "Undefined struct ", .CTX id]
        | some co => field_offset ce field co.co_members
    | .Tunion id _ =>
        match PTree.get id ce with
        | none => .error [.MSG "Undefined union ", .CTX id]
        | some co => union_field_offset ce field co.co_members
    | _ => .error (msg "Cshmgen.make_field_access")
  let a' := if Archi.ptr64 then
    Csharpminor.Expr.Ebinop .Oaddl a (make_longconst (I64.repr ofs))
  else Csharpminor.Expr.Ebinop .Oadd a (make_intconst (I32.repr ofs))
  .ok (a', bf)

mutual
  def transl_expr (ce : composite_env) : Clight.expr → Res expr
    | .Econst_int n _ => .ok (make_intconst n)
    | .Econst_float n _ => .ok (make_floatconst n)
    | .Econst_single n _ => .ok (make_singleconst n)
    | .Econst_long n _ => .ok (make_longconst n)
    | .Evar id ty => make_load (.Eaddrof id) ty .Full
    | .Etempvar id _ => .ok (.Evar id)
    | .Ederef arg ty => do
        let targ ← transl_expr ce arg
        make_load targ ty .Full
    | .Eaddrof arg _ => do
        let (targ, bf) ← transl_lvalue ce arg
        match bf with
        | .Full => .ok targ
        | .Bits .. => .error (msg "Cshmgen.transl_expr: addrof bitfield")
    | .Eunop op arg _ => do
        let targ ← transl_expr ce arg
        transl_unop op targ (Clight.typeof arg)
    | .Ebinop op left right _ => do
        let tleft ← transl_expr ce left
        let tright ← transl_expr ce right
        transl_binop ce op tleft (Clight.typeof left) tright (Clight.typeof right)
    | .Ecast arg ty => do
        let targ ← transl_expr ce arg
        make_cast (Clight.typeof arg) ty targ
    | .Efield arg field ty => do
        let targ ← transl_expr ce arg
        let (addr, bf) ← make_field_access ce (Clight.typeof arg) field targ
        make_load addr ty bf
    | .Esizeof ty _ => do
        let sz ← sizeof ce ty
        .ok (make_ptrofsconst sz)
    | .Ealignof ty _ => do
        let al ← alignof ce ty
        .ok (make_ptrofsconst al)

  def transl_lvalue (ce : composite_env) : Clight.expr → Res (expr × bitfield)
    | .Evar id _ => .ok (.Eaddrof id, .Full)
    | .Ederef arg _ => do
        let targ ← transl_expr ce arg
        .ok (targ, .Full)
    | .Efield arg field _ => do
        let targ ← transl_expr ce arg
        make_field_access ce (Clight.typeof arg) field targ
    | _ => .error (msg "Cshmgen.transl_lvalue")
end

def transl_arglist (ce : composite_env) :
    List Clight.expr → List Ctypes.type → Res (List expr)
  | [], [] => .ok []
  | arg :: args, ty :: tys => do
      let targ ← transl_expr ce arg
      let targ' ← make_cast (Clight.typeof arg) ty targ
      let targs ← transl_arglist ce args tys
      .ok (targ' :: targs)
  | arg :: args, [] => do
      let targ ← transl_expr ce arg
      let targ' ← make_cast (Clight.typeof arg)
        (default_argument_conversion (Clight.typeof arg)) targ
      let targs ← transl_arglist ce args []
      .ok (targ' :: targs)
  | _, _ => .error (msg "Cshmgen.transl_arglist: arity mismatch")

def typlist_of_arglist : List Clight.expr → List Ctypes.type → List Xtype
  | [], _ => []
  | _ :: args, ty :: tys => argtype_of_type ty :: typlist_of_arglist args tys
  | arg :: args, [] =>
      argtype_of_type (default_argument_conversion (Clight.typeof arg)) ::
        typlist_of_arglist args []

def make_normalization (ty : Ctypes.type) (a : expr) : expr :=
  match ty with
  | .Tint .IBool _ _ => .Eunop .Ocast8unsigned a
  | .Tint .I8 .Signed _ => .Eunop .Ocast8signed a
  | .Tint .I8 .Unsigned _ => .Eunop .Ocast8unsigned a
  | .Tint .I16 .Signed _ => .Eunop .Ocast16signed a
  | .Tint .I16 .Unsigned _ => .Eunop .Ocast16unsigned a
  | _ => a

def make_funcall (dst : Option Ident) (tres : Ctypes.type) (sg : Signature)
    (fn : expr) (args : List expr) : stmt :=
  match dst, return_value_needs_normalization sg.sig_res with
  | some id, true =>
      .Sseq (.Scall dst sg fn args) (.Sset id (make_normalization tres (.Evar id)))
  | _, _ => .Scall dst sg fn args

mutual
  def transl_statement (ce : composite_env) (tyret : Ctypes.type)
      (nbrk ncnt : Nat) : Clight.statement → Res stmt
    | .Sskip => .ok .Sskip
    | .Sassign lhs rhs => do
        let (tlhs, bf) ← transl_lvalue ce lhs
        let trhs ← transl_expr ce rhs
        let trhs' ← make_cast (Clight.typeof rhs) (Clight.typeof lhs) trhs
        make_store ce tlhs (Clight.typeof lhs) bf trhs'
    | .Sset id rhs => do
        let trhs ← transl_expr ce rhs
        .ok (.Sset id trhs)
    | .Scall dst fn args =>
        match classify_fun (Clight.typeof fn) with
        | .fun_case_f params res cc => do
            let tfn ← transl_expr ce fn
            let targs ← transl_arglist ce args params
            let sg : Signature :=
              { sig_args := typlist_of_arglist args params
                sig_res := rettype_of_type res
                sig_cc := cc }
            .ok (make_funcall dst res sg tfn targs)
        | _ => .error (msg "Cshmgen.transl_stmt(call)")
    | .Sbuiltin dst ef tyargs args => do
        let targs ← transl_arglist ce args tyargs
        .ok (.Sbuiltin dst ef targs)
    | .Ssequence first second => do
        let first' ← transl_statement ce tyret nbrk ncnt first
        let second' ← transl_statement ce tyret nbrk ncnt second
        .ok (.Sseq first' second')
    | .Sifthenelse cond ifso ifnot => do
        let tcond ← transl_expr ce cond
        let ifso' ← transl_statement ce tyret nbrk ncnt ifso
        let ifnot' ← transl_statement ce tyret nbrk ncnt ifnot
        .ok (.Sifthenelse (make_boolean tcond (Clight.typeof cond)) ifso' ifnot')
    | .Sloop body iter => do
        let body' ← transl_statement ce tyret 1 0 body
        let iter' ← transl_statement ce tyret 0 (ncnt + 1) iter
        .ok (.Sblock (.Sloop (.Sseq (.Sblock body') iter')))
    | .Sbreak => .ok (.Sexit nbrk)
    | .Scontinue => .ok (.Sexit ncnt)
    | .Sreturn (some arg) => do
        let targ ← transl_expr ce arg
        let targ' ← make_cast (Clight.typeof arg) tyret targ
        .ok (.Sreturn (some targ'))
    | .Sreturn none => .ok (.Sreturn none)
    | .Sswitch arg cases => do
        let targ ← transl_expr ce arg
        let cases' ← transl_lbl_stmt ce tyret 0 (ncnt + 1) cases
        match classify_switch (Clight.typeof arg) with
        | .switch_case_i => .ok (.Sblock (.Sswitch false targ cases'))
        | .switch_case_l => .ok (.Sblock (.Sswitch true targ cases'))
        | .switch_default => .error (msg "Cshmgen.transl_stmt(switch)")
    | .Slabel lbl body => do
        let body' ← transl_statement ce tyret nbrk ncnt body
        .ok (.Slabel lbl body')
    | .Sgoto lbl => .ok (.Sgoto lbl)

  def transl_lbl_stmt (ce : composite_env) (tyret : Ctypes.type)
      (nbrk ncnt : Nat) : Clight.labeled_statements → Res lbl_stmt
    | .LSnil => .ok .LSnil
    | .LScons key body tail => do
        let body' ← transl_statement ce tyret nbrk ncnt body
        let tail' ← transl_lbl_stmt ce tyret nbrk ncnt tail
        .ok (.LScons key body' tail')
end

def transl_var (ce : composite_env) (v : Ident × Ctypes.type) :
    Res (Ident × Int) := do
  let sz ← sizeof ce v.2
  .ok (v.1, sz)

def signature_of_function (f : Clight.function) : Signature :=
  { sig_args := f.fn_params.map (fun p => argtype_of_type p.2)
    sig_res := rettype_of_type f.fn_return
    sig_cc := f.fn_callconv }

def transl_function (ce : composite_env) (f : Clight.function) : Res function := do
  let body ← transl_statement ce f.fn_return 1 0 f.fn_body
  let vars ← Res.mmap (transl_var ce) f.fn_vars
  .ok
    { fn_sig := signature_of_function f
      fn_params := f.fn_params.map Prod.fst
      fn_vars := vars
      fn_temps := f.fn_temps.map Prod.fst
      fn_body := body }

def transl_fundef (ce : composite_env) (_id : Ident) :
    Clight.fundef → Res fundef
  | .Internal f => do
      let tf ← transl_function ce f
      .ok (.Internal tf)
  | .External ef args res cc =>
      if ef_sig ef = signature_of_type args res cc then .ok (.External ef)
      else .error (msg "Cshmgen.transl_fundef: wrong external signature")

def transl_globvar (_id : Ident) (_ty : Ctypes.type) : Res Unit := .ok ()

def transl_program (p : Clight.program) : Res program :=
  transform_partial_program2 (transl_fundef p.prog_comp_env) transl_globvar
    (Ctypes.program_of_program p)

end Cshmgen
end LCC
