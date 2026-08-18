/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/Cop.v`.
-/
import LCC.Cfrontend.Ctypes
import LCC.Common.Memory

namespace LCC
namespace Cop

open Ctypes Ctypes.type Ctypes.intsize Ctypes.signedness Ctypes.floatsize

/-! ## Syntax of operators -/

inductive unary_operation : Type where
  | Onotbool
  | Onotint
  | Oneg
  | Oabsfloat
  deriving DecidableEq, Repr

inductive binary_operation : Type where
  | Oadd
  | Osub
  | Omul
  | Odiv
  | Omod
  | Oand
  | Oor
  | Oxor
  | Oshl
  | Oshr
  | Oeq
  | One
  | Olt
  | Ogt
  | Ole
  | Oge
  deriving DecidableEq, Repr

inductive incr_or_decr : Type where
  | Incr
  | Decr
  deriving DecidableEq, Repr

/-! ## Type classification and semantics of operators -/

inductive classify_cast_cases : Type where
  | cast_case_pointer
  | cast_case_i2i (sz₂ : intsize) (si₂ : signedness)
  | cast_case_f2f
  | cast_case_s2s
  | cast_case_f2s
  | cast_case_s2f
  | cast_case_i2f (si₁ : signedness)
  | cast_case_i2s (si₁ : signedness)
  | cast_case_f2i (sz₂ : intsize) (si₂ : signedness)
  | cast_case_s2i (sz₂ : intsize) (si₂ : signedness)
  | cast_case_l2l
  | cast_case_i2l (si₁ : signedness)
  | cast_case_l2i (sz₂ : intsize) (si₂ : signedness)
  | cast_case_l2f (si₁ : signedness)
  | cast_case_l2s (si₁ : signedness)
  | cast_case_f2l (si₂ : signedness)
  | cast_case_s2l (si₂ : signedness)
  | cast_case_i2bool
  | cast_case_l2bool
  | cast_case_f2bool
  | cast_case_s2bool
  | cast_case_struct (id₁ id₂ : Ident)
  | cast_case_union (id₁ id₂ : Ident)
  | cast_case_void
  | cast_case_default
  deriving DecidableEq, Repr

def classify_cast (tfrom tto : Ctypes.type) : classify_cast_cases :=
  match tto, tfrom with
  | .Tvoid, _ => .cast_case_void
  | .Tint sz₂ si₂ _, .Tint _ _ _ =>
      match sz₂ with
      | .IBool => .cast_case_i2bool
      | .I32 =>
          if Archi.ptr64 then .cast_case_i2i sz₂ si₂
          else .cast_case_pointer
      | _ => .cast_case_i2i sz₂ si₂
  | .Tint sz₂ si₂ _, .Tlong _ _ =>
      if sz₂ = .IBool then .cast_case_l2bool else .cast_case_l2i sz₂ si₂
  | .Tint sz₂ si₂ _, .Tfloat .F64 _ =>
      if sz₂ = .IBool then .cast_case_f2bool else .cast_case_f2i sz₂ si₂
  | .Tint sz₂ si₂ _, .Tfloat .F32 _ =>
      if sz₂ = .IBool then .cast_case_s2bool else .cast_case_s2i sz₂ si₂
  | .Tint sz₂ si₂ _, .Tpointer _ _
  | .Tint sz₂ si₂ _, .Tarray _ _ _
  | .Tint sz₂ si₂ _, .Tfunction _ _ _ =>
      if Archi.ptr64 then
        if sz₂ = .IBool then .cast_case_l2bool else .cast_case_l2i sz₂ si₂
      else
        match sz₂ with
        | .IBool => .cast_case_i2bool
        | .I32 => .cast_case_pointer
        | _ => .cast_case_i2i sz₂ si₂
  | .Tlong _ _, .Tlong _ _ =>
      if Archi.ptr64 then .cast_case_pointer else .cast_case_l2l
  | .Tlong _ _, .Tint _ si₁ _ => .cast_case_i2l si₁
  | .Tlong si₂ _, .Tfloat .F64 _ => .cast_case_f2l si₂
  | .Tlong si₂ _, .Tfloat .F32 _ => .cast_case_s2l si₂
  | .Tlong si₂ _, .Tpointer _ _
  | .Tlong si₂ _, .Tarray _ _ _
  | .Tlong si₂ _, .Tfunction _ _ _ =>
      if Archi.ptr64 then .cast_case_pointer else .cast_case_i2l si₂
  | .Tfloat .F64 _, .Tint _ si₁ _ => .cast_case_i2f si₁
  | .Tfloat .F32 _, .Tint _ si₁ _ => .cast_case_i2s si₁
  | .Tfloat .F64 _, .Tlong si₁ _ => .cast_case_l2f si₁
  | .Tfloat .F32 _, .Tlong si₁ _ => .cast_case_l2s si₁
  | .Tfloat .F64 _, .Tfloat .F64 _ => .cast_case_f2f
  | .Tfloat .F32 _, .Tfloat .F32 _ => .cast_case_s2s
  | .Tfloat .F64 _, .Tfloat .F32 _ => .cast_case_s2f
  | .Tfloat .F32 _, .Tfloat .F64 _ => .cast_case_f2s
  | .Tpointer _ _, .Tint _ si _ =>
      if Archi.ptr64 then .cast_case_i2l si else .cast_case_pointer
  | .Tpointer _ _, .Tlong _ _ =>
      if Archi.ptr64 then .cast_case_pointer else .cast_case_l2i .I32 .Unsigned
  | .Tpointer _ _, .Tpointer _ _
  | .Tpointer _ _, .Tarray _ _ _
  | .Tpointer _ _, .Tfunction _ _ _ => .cast_case_pointer
  | .Tstruct id₂ _, .Tstruct id₁ _ => .cast_case_struct id₁ id₂
  | .Tunion id₂ _, .Tunion id₁ _ => .cast_case_union id₁ id₂
  | _, _ => .cast_case_default

def cast_int_int (sz : intsize) (sg : signedness) (i : Int32) : Int32 :=
  match sz, sg with
  | .I8, .Signed => I32.sign_ext 8 i
  | .I8, .Unsigned => I32.zero_ext 8 i
  | .I16, .Signed => I32.sign_ext 16 i
  | .I16, .Unsigned => I32.zero_ext 16 i
  | .I32, _ => i
  | .IBool, _ => if I32.eq i I32.zero then I32.zero else I32.one

def cast_int_float (si : signedness) (i : Int32) : Float :=
  match si with
  | .Signed => Float.of_int i
  | .Unsigned => Float.of_intu i

def cast_float_int (si : signedness) (f : Float) : Option Int32 :=
  match si with
  | .Signed => Float.to_int f
  | .Unsigned => Float.to_intu f

def cast_int_single (si : signedness) (i : Int32) : Float32' :=
  match si with
  | .Signed => Float32'.of_int i
  | .Unsigned => Float32'.of_intu i

def cast_single_int (si : signedness) (f : Float32') : Option Int32 :=
  match si with
  | .Signed => Float32'.to_int f
  | .Unsigned => Float32'.to_intu f

def cast_int_long (si : signedness) (i : Int32) : Int64 :=
  match si with
  | .Signed => I64.repr (I32.signed i)
  | .Unsigned => I64.repr (I32.unsigned i)

def cast_long_float (si : signedness) (i : Int64) : Float :=
  match si with
  | .Signed => Float.of_long i
  | .Unsigned => Float.of_longu i

def cast_long_single (si : signedness) (i : Int64) : Float32' :=
  match si with
  | .Signed => Float32'.of_long i
  | .Unsigned => Float32'.of_longu i

def cast_float_long (si : signedness) (f : Float) : Option Int64 :=
  match si with
  | .Signed => Float.to_long f
  | .Unsigned => Float.to_longu f

def cast_single_long (si : signedness) (f : Float32') : Option Int64 :=
  match si with
  | .Signed => Float32'.to_long f
  | .Unsigned => Float32'.to_longu f

def sem_cast (v : Val) (t₁ t₂ : Ctypes.type) (m : Mem) : Option Val :=
  match classify_cast t₁ t₂ with
  | .cast_case_pointer =>
      match v with
      | .Vptr _ _ => some v
      | .Vint _ => if Archi.ptr64 then none else some v
      | .Vlong _ => if Archi.ptr64 then some v else none
      | _ => none
  | .cast_case_i2i sz₂ si₂ =>
      match v with
      | .Vint i => some (.Vint (cast_int_int sz₂ si₂ i))
      | _ => none
  | .cast_case_f2f =>
      match v with
      | .Vfloat f => some (.Vfloat f)
      | _ => none
  | .cast_case_s2s =>
      match v with
      | .Vsingle f => some (.Vsingle f)
      | _ => none
  | .cast_case_s2f =>
      match v with
      | .Vsingle f => some (.Vfloat (Float.of_single f))
      | _ => none
  | .cast_case_f2s =>
      match v with
      | .Vfloat f => some (.Vsingle (Float.to_single f))
      | _ => none
  | .cast_case_i2f si₁ =>
      match v with
      | .Vint i => some (.Vfloat (cast_int_float si₁ i))
      | _ => none
  | .cast_case_i2s si₁ =>
      match v with
      | .Vint i => some (.Vsingle (cast_int_single si₁ i))
      | _ => none
  | .cast_case_f2i sz₂ si₂ =>
      match v with
      | .Vfloat f => (cast_float_int si₂ f).map fun i =>
          .Vint (cast_int_int sz₂ si₂ i)
      | _ => none
  | .cast_case_s2i sz₂ si₂ =>
      match v with
      | .Vsingle f => (cast_single_int si₂ f).map fun i =>
          .Vint (cast_int_int sz₂ si₂ i)
      | _ => none
  | .cast_case_i2bool =>
      match v with
      | .Vint n =>
          some (.Vint (if I32.eq n I32.zero then I32.zero else I32.one))
      | .Vptr b ofs =>
          if Archi.ptr64 then none
          else if Mem.weak_valid_pointer m b (POfs.unsigned ofs) then
            some Vone
          else none
      | _ => none
  | .cast_case_l2bool =>
      match v with
      | .Vlong n =>
          some (.Vint (if I64.eq n I64.zero then I32.zero else I32.one))
      | .Vptr b ofs =>
          if !Archi.ptr64 then none
          else if Mem.weak_valid_pointer m b (POfs.unsigned ofs) then
            some Vone
          else none
      | _ => none
  | .cast_case_f2bool =>
      match v with
      | .Vfloat f =>
          some (.Vint (if Float.cmp .Ceq f Float.zero then I32.zero else I32.one))
      | _ => none
  | .cast_case_s2bool =>
      match v with
      | .Vsingle f =>
          some (.Vint
            (if Float32'.cmp .Ceq f Float32'.zero then I32.zero else I32.one))
      | _ => none
  | .cast_case_l2l =>
      match v with
      | .Vlong n => some (.Vlong n)
      | _ => none
  | .cast_case_i2l si =>
      match v with
      | .Vint n => some (.Vlong (cast_int_long si n))
      | _ => none
  | .cast_case_l2i sz si =>
      match v with
      | .Vlong n => some (.Vint (cast_int_int sz si (I32.repr (I64.unsigned n))))
      | _ => none
  | .cast_case_l2f si₁ =>
      match v with
      | .Vlong i => some (.Vfloat (cast_long_float si₁ i))
      | _ => none
  | .cast_case_l2s si₁ =>
      match v with
      | .Vlong i => some (.Vsingle (cast_long_single si₁ i))
      | _ => none
  | .cast_case_f2l si₂ =>
      match v with
      | .Vfloat f => (cast_float_long si₂ f).map Val.Vlong
      | _ => none
  | .cast_case_s2l si₂ =>
      match v with
      | .Vsingle f => (cast_single_long si₂ f).map Val.Vlong
      | _ => none
  | .cast_case_struct id₁ id₂ =>
      match v with
      | .Vptr _ _ => if id₁ = id₂ then some v else none
      | _ => none
  | .cast_case_union id₁ id₂ =>
      match v with
      | .Vptr _ _ => if id₁ = id₂ then some v else none
      | _ => none
  | .cast_case_void => some v
  | .cast_case_default => none

inductive classify_bool_cases : Type where
  | bool_case_i
  | bool_case_l
  | bool_case_f
  | bool_case_s
  | bool_default
  deriving DecidableEq

def classify_bool (ty : Ctypes.type) : classify_bool_cases :=
  match typeconv ty with
  | .Tint _ _ _ => .bool_case_i
  | .Tpointer _ _ => if Archi.ptr64 then .bool_case_l else .bool_case_i
  | .Tfloat .F64 _ => .bool_case_f
  | .Tfloat .F32 _ => .bool_case_s
  | .Tlong _ _ => .bool_case_l
  | _ => .bool_default

def bool_val (v : Val) (t : Ctypes.type) (m : Mem) : Option Bool :=
  match classify_bool t with
  | .bool_case_i =>
      match v with
      | .Vint n => some (!(I32.eq n I32.zero))
      | .Vptr b ofs =>
          if Archi.ptr64 then none
          else if Mem.weak_valid_pointer m b (POfs.unsigned ofs) then some true
          else none
      | _ => none
  | .bool_case_l =>
      match v with
      | .Vlong n => some (!(I64.eq n I64.zero))
      | .Vptr b ofs =>
          if !Archi.ptr64 then none
          else if Mem.weak_valid_pointer m b (POfs.unsigned ofs) then some true
          else none
      | _ => none
  | .bool_case_f =>
      match v with
      | .Vfloat f => some (!(Float.cmp .Ceq f Float.zero))
      | _ => none
  | .bool_case_s =>
      match v with
      | .Vsingle f => some (!(Float32'.cmp .Ceq f Float32'.zero))
      | _ => none
  | .bool_default => none

def sem_notbool (v : Val) (ty : Ctypes.type) (m : Mem) : Option Val :=
  (bool_val v ty m).map fun b => Val.of_bool (!b)

inductive classify_neg_cases : Type where
  | neg_case_i (s : signedness)
  | neg_case_f
  | neg_case_s
  | neg_case_l (s : signedness)
  | neg_default
  deriving DecidableEq

def classify_neg (ty : Ctypes.type) : classify_neg_cases :=
  match ty with
  | .Tint .I32 .Unsigned _ => .neg_case_i .Unsigned
  | .Tint _ _ _ => .neg_case_i .Signed
  | .Tfloat .F64 _ => .neg_case_f
  | .Tfloat .F32 _ => .neg_case_s
  | .Tlong si _ => .neg_case_l si
  | _ => .neg_default

def sem_neg (v : Val) (ty : Ctypes.type) : Option Val :=
  match classify_neg ty with
  | .neg_case_i _ =>
      match v with
      | .Vint n => some (.Vint (I32.neg n))
      | _ => none
  | .neg_case_f =>
      match v with
      | .Vfloat f => some (.Vfloat (Float.neg f))
      | _ => none
  | .neg_case_s =>
      match v with
      | .Vsingle f => some (.Vsingle (Float32'.neg f))
      | _ => none
  | .neg_case_l _ =>
      match v with
      | .Vlong n => some (.Vlong (I64.neg n))
      | _ => none
  | .neg_default => none

def sem_absfloat (v : Val) (ty : Ctypes.type) : Option Val :=
  match classify_neg ty with
  | .neg_case_i sg =>
      match v with
      | .Vint n => some (.Vfloat (Float.abs (cast_int_float sg n)))
      | _ => none
  | .neg_case_f =>
      match v with
      | .Vfloat f => some (.Vfloat (Float.abs f))
      | _ => none
  | .neg_case_s =>
      match v with
      | .Vsingle f => some (.Vfloat (Float.abs (Float.of_single f)))
      | _ => none
  | .neg_case_l sg =>
      match v with
      | .Vlong n => some (.Vfloat (Float.abs (cast_long_float sg n)))
      | _ => none
  | .neg_default => none

inductive classify_notint_cases : Type where
  | notint_case_i (s : signedness)
  | notint_case_l (s : signedness)
  | notint_default
  deriving DecidableEq, Repr

def classify_notint (ty : Ctypes.type) : classify_notint_cases :=
  match ty with
  | .Tint .I32 .Unsigned _ => .notint_case_i .Unsigned
  | .Tint _ _ _ => .notint_case_i .Signed
  | .Tlong si _ => .notint_case_l si
  | _ => .notint_default

def sem_notint (v : Val) (ty : Ctypes.type) : Option Val :=
  match classify_notint ty with
  | .notint_case_i _ =>
      match v with
      | .Vint n => some (.Vint (I32.not n))
      | _ => none
  | .notint_case_l _ =>
      match v with
      | .Vlong n => some (.Vlong (I64.not n))
      | _ => none
  | .notint_default => none

inductive binarith_cases : Type where
  | bin_case_i (s : signedness)
  | bin_case_l (s : signedness)
  | bin_case_f
  | bin_case_s
  | bin_default
  deriving DecidableEq, Repr

def classify_binarith (ty₁ ty₂ : Ctypes.type) : binarith_cases :=
  match ty₁, ty₂ with
  | .Tint .I32 .Unsigned _, .Tint _ _ _ => .bin_case_i .Unsigned
  | .Tint _ _ _, .Tint .I32 .Unsigned _ => .bin_case_i .Unsigned
  | .Tint _ _ _, .Tint _ _ _ => .bin_case_i .Signed
  | .Tlong .Signed _, .Tlong .Signed _ => .bin_case_l .Signed
  | .Tlong _ _, .Tlong _ _ => .bin_case_l .Unsigned
  | .Tlong sg _, .Tint _ _ _ => .bin_case_l sg
  | .Tint _ _ _, .Tlong sg _ => .bin_case_l sg
  | .Tfloat .F32 _, .Tfloat .F32 _ => .bin_case_s
  | .Tfloat _ _, .Tfloat _ _ => .bin_case_f
  | .Tfloat .F64 _, .Tint _ _ _
  | .Tfloat .F64 _, .Tlong _ _ => .bin_case_f
  | .Tint _ _ _, .Tfloat .F64 _
  | .Tlong _ _, .Tfloat .F64 _ => .bin_case_f
  | .Tfloat .F32 _, .Tint _ _ _
  | .Tfloat .F32 _, .Tlong _ _ => .bin_case_s
  | .Tint _ _ _, .Tfloat .F32 _
  | .Tlong _ _, .Tfloat .F32 _ => .bin_case_s
  | _, _ => .bin_default

def binarith_type : binarith_cases → Ctypes.type
  | .bin_case_i sg => .Tint .I32 sg noattr
  | .bin_case_l sg => .Tlong sg noattr
  | .bin_case_f => .Tfloat .F64 noattr
  | .bin_case_s => .Tfloat .F32 noattr
  | .bin_default => .Tvoid

def sem_binarith
    (semInt : signedness → Int32 → Int32 → Option Val)
    (semLong : signedness → Int64 → Int64 → Option Val)
    (semFloat : Float → Float → Option Val)
    (semSingle : Float32' → Float32' → Option Val)
    (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val) (t₂ : Ctypes.type)
    (m : Mem) : Option Val := do
  let c := classify_binarith t₁ t₂
  let t := binarith_type c
  let v₁' ← sem_cast v₁ t₁ t m
  let v₂' ← sem_cast v₂ t₂ t m
  match c, v₁', v₂' with
  | .bin_case_i sg, .Vint n₁, .Vint n₂ => semInt sg n₁ n₂
  | .bin_case_l sg, .Vlong n₁, .Vlong n₂ => semLong sg n₁ n₂
  | .bin_case_f, .Vfloat n₁, .Vfloat n₂ => semFloat n₁ n₂
  | .bin_case_s, .Vsingle n₁, .Vsingle n₂ => semSingle n₁ n₂
  | _, _, _ => none

inductive classify_add_cases : Type where
  | add_case_pi (ty : Ctypes.type) (si : signedness)
  | add_case_pl (ty : Ctypes.type)
  | add_case_ip (si : signedness) (ty : Ctypes.type)
  | add_case_lp (ty : Ctypes.type)
  | add_default
  deriving DecidableEq

def classify_add (ty₁ ty₂ : Ctypes.type) : classify_add_cases :=
  match typeconv ty₁, typeconv ty₂ with
  | .Tpointer ty _, .Tint _ si _ => .add_case_pi ty si
  | .Tpointer ty _, .Tlong _ _ => .add_case_pl ty
  | .Tint _ si _, .Tpointer ty _ => .add_case_ip si ty
  | .Tlong _ _, .Tpointer ty _ => .add_case_lp ty
  | _, _ => .add_default

def ptrofs_of_int (si : signedness) (n : Int32) : Ptrofs :=
  match si with
  | .Signed => POfs.repr (I32.signed n)
  | .Unsigned => POfs.repr (I32.unsigned n)

def sem_add_ptr_int (cenv : composite_env) (ty : Ctypes.type)
    (si : signedness) (v₁ v₂ : Val) : Option Val :=
  match v₁, v₂ with
  | .Vptr b₁ ofs₁, .Vint n₂ =>
      let n₂ := ptrofs_of_int si n₂
      some (.Vptr b₁
        (POfs.add ofs₁ (I64.mul (POfs.repr (sizeof cenv ty)) n₂)))
  | .Vint n₁, .Vint n₂ =>
      if Archi.ptr64 then none
      else some (.Vint (I32.add n₁ (I32.mul (I32.repr (sizeof cenv ty)) n₂)))
  | .Vlong n₁, .Vint n₂ =>
      let n₂ := cast_int_long si n₂
      if Archi.ptr64 then
        some (.Vlong (I64.add n₁ (I64.mul (I64.repr (sizeof cenv ty)) n₂)))
      else none
  | _, _ => none

def sem_add_ptr_long (cenv : composite_env) (ty : Ctypes.type)
    (v₁ v₂ : Val) : Option Val :=
  match v₁, v₂ with
  | .Vptr b₁ ofs₁, .Vlong n₂ =>
      let n₂ := POfs.of_int64 n₂
      some (.Vptr b₁
        (POfs.add ofs₁ (I64.mul (POfs.repr (sizeof cenv ty)) n₂)))
  | .Vint n₁, .Vlong n₂ =>
      let n₂ := I32.repr (I64.unsigned n₂)
      if Archi.ptr64 then none
      else some (.Vint (I32.add n₁ (I32.mul (I32.repr (sizeof cenv ty)) n₂)))
  | .Vlong n₁, .Vlong n₂ =>
      if Archi.ptr64 then
        some (.Vlong (I64.add n₁ (I64.mul (I64.repr (sizeof cenv ty)) n₂)))
      else none
  | _, _ => none

def sem_add (cenv : composite_env) (v₁ : Val) (t₁ : Ctypes.type)
    (v₂ : Val) (t₂ : Ctypes.type) (m : Mem) : Option Val :=
  match classify_add t₁ t₂ with
  | .add_case_pi ty si => sem_add_ptr_int cenv ty si v₁ v₂
  | .add_case_pl ty => sem_add_ptr_long cenv ty v₁ v₂
  | .add_case_ip si ty => sem_add_ptr_int cenv ty si v₂ v₁
  | .add_case_lp ty => sem_add_ptr_long cenv ty v₂ v₁
  | .add_default =>
      sem_binarith
        (fun _ n₁ n₂ => some (.Vint (I32.add n₁ n₂)))
        (fun _ n₁ n₂ => some (.Vlong (I64.add n₁ n₂)))
        (fun n₁ n₂ => some (.Vfloat (Float.add n₁ n₂)))
        (fun n₁ n₂ => some (.Vsingle (Float32'.add n₁ n₂)))
        v₁ t₁ v₂ t₂ m

inductive classify_sub_cases : Type where
  | sub_case_pi (ty : Ctypes.type) (si : signedness)
  | sub_case_pp (ty : Ctypes.type)
  | sub_case_pl (ty : Ctypes.type)
  | sub_default
  deriving DecidableEq

def classify_sub (ty₁ ty₂ : Ctypes.type) : classify_sub_cases :=
  match typeconv ty₁, typeconv ty₂ with
  | .Tpointer ty _, .Tint _ si _ => .sub_case_pi ty si
  | .Tpointer ty _, .Tpointer _ _ => .sub_case_pp ty
  | .Tpointer ty _, .Tlong _ _ => .sub_case_pl ty
  | _, _ => .sub_default

def sem_sub (cenv : composite_env) (v₁ : Val) (t₁ : Ctypes.type)
    (v₂ : Val) (t₂ : Ctypes.type) (m : Mem) : Option Val :=
  match classify_sub t₁ t₂ with
  | .sub_case_pi ty si =>
      match v₁, v₂ with
      | .Vptr b₁ ofs₁, .Vint n₂ =>
          let n₂ := ptrofs_of_int si n₂
          some (.Vptr b₁
            (POfs.sub ofs₁ (I64.mul (POfs.repr (sizeof cenv ty)) n₂)))
      | .Vint n₁, .Vint n₂ =>
          if Archi.ptr64 then none
          else some (.Vint
            (I32.sub n₁ (I32.mul (I32.repr (sizeof cenv ty)) n₂)))
      | .Vlong n₁, .Vint n₂ =>
          let n₂ := cast_int_long si n₂
          if Archi.ptr64 then some (.Vlong
            (I64.sub n₁ (I64.mul (I64.repr (sizeof cenv ty)) n₂)))
          else none
      | _, _ => none
  | .sub_case_pl ty =>
      match v₁, v₂ with
      | .Vptr b₁ ofs₁, .Vlong n₂ =>
          let n₂ := POfs.of_int64 n₂
          some (.Vptr b₁
            (POfs.sub ofs₁ (I64.mul (POfs.repr (sizeof cenv ty)) n₂)))
      | .Vint n₁, .Vlong n₂ =>
          let n₂ := I32.repr (I64.unsigned n₂)
          if Archi.ptr64 then none
          else some (.Vint
            (I32.sub n₁ (I32.mul (I32.repr (sizeof cenv ty)) n₂)))
      | .Vlong n₁, .Vlong n₂ =>
          if Archi.ptr64 then some (.Vlong
            (I64.sub n₁ (I64.mul (I64.repr (sizeof cenv ty)) n₂)))
          else none
      | _, _ => none
  | .sub_case_pp ty =>
      match v₁, v₂ with
      | .Vptr b₁ ofs₁, .Vptr b₂ ofs₂ =>
          if b₁ = b₂ then
            let sz := sizeof cenv ty
            if 0 < sz ∧ sz ≤ I64.max_signed then
              some (Vptrofs
                (I64.divs (POfs.sub ofs₁ ofs₂) (POfs.repr sz)))
            else none
          else none
      | _, _ => none
  | .sub_default =>
      sem_binarith
        (fun _ n₁ n₂ => some (.Vint (I32.sub n₁ n₂)))
        (fun _ n₁ n₂ => some (.Vlong (I64.sub n₁ n₂)))
        (fun n₁ n₂ => some (.Vfloat (Float.sub n₁ n₂)))
        (fun n₁ n₂ => some (.Vsingle (Float32'.sub n₁ n₂)))
        v₁ t₁ v₂ t₂ m

def sem_mul (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val)
    (t₂ : Ctypes.type) (m : Mem) : Option Val :=
  sem_binarith
    (fun _ n₁ n₂ => some (.Vint (I32.mul n₁ n₂)))
    (fun _ n₁ n₂ => some (.Vlong (I64.mul n₁ n₂)))
    (fun n₁ n₂ => some (.Vfloat (Float.mul n₁ n₂)))
    (fun n₁ n₂ => some (.Vsingle (Float32'.mul n₁ n₂)))
    v₁ t₁ v₂ t₂ m

def sem_div (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val)
    (t₂ : Ctypes.type) (m : Mem) : Option Val :=
  sem_binarith
    (fun sg n₁ n₂ =>
      match sg with
      | .Signed =>
          if I32.eq n₂ I32.zero ||
              (I32.eq n₁ (I32.repr I32.min_signed) && I32.eq n₂ I32.mone)
          then none else some (.Vint (I32.divs n₁ n₂))
      | .Unsigned =>
          if I32.eq n₂ I32.zero then none else some (.Vint (I32.divu n₁ n₂)))
    (fun sg n₁ n₂ =>
      match sg with
      | .Signed =>
          if I64.eq n₂ I64.zero ||
              (I64.eq n₁ (I64.repr I64.min_signed) && I64.eq n₂ I64.mone)
          then none else some (.Vlong (I64.divs n₁ n₂))
      | .Unsigned =>
          if I64.eq n₂ I64.zero then none else some (.Vlong (I64.divu n₁ n₂)))
    (fun n₁ n₂ => some (.Vfloat (Float.div n₁ n₂)))
    (fun n₁ n₂ => some (.Vsingle (Float32'.div n₁ n₂)))
    v₁ t₁ v₂ t₂ m

def sem_mod (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val)
    (t₂ : Ctypes.type) (m : Mem) : Option Val :=
  sem_binarith
    (fun sg n₁ n₂ =>
      match sg with
      | .Signed =>
          if I32.eq n₂ I32.zero ||
              (I32.eq n₁ (I32.repr I32.min_signed) && I32.eq n₂ I32.mone)
          then none else some (.Vint (I32.mods n₁ n₂))
      | .Unsigned =>
          if I32.eq n₂ I32.zero then none else some (.Vint (I32.modu n₁ n₂)))
    (fun sg n₁ n₂ =>
      match sg with
      | .Signed =>
          if I64.eq n₂ I64.zero ||
              (I64.eq n₁ (I64.repr I64.min_signed) && I64.eq n₂ I64.mone)
          then none else some (.Vlong (I64.mods n₁ n₂))
      | .Unsigned =>
          if I64.eq n₂ I64.zero then none else some (.Vlong (I64.modu n₁ n₂)))
    (fun _ _ => none) (fun _ _ => none) v₁ t₁ v₂ t₂ m

def sem_and (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val)
    (t₂ : Ctypes.type) (m : Mem) : Option Val :=
  sem_binarith
    (fun _ n₁ n₂ => some (.Vint (I32.and n₁ n₂)))
    (fun _ n₁ n₂ => some (.Vlong (I64.and n₁ n₂)))
    (fun _ _ => none) (fun _ _ => none) v₁ t₁ v₂ t₂ m

def sem_or (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val)
    (t₂ : Ctypes.type) (m : Mem) : Option Val :=
  sem_binarith
    (fun _ n₁ n₂ => some (.Vint (I32.or n₁ n₂)))
    (fun _ n₁ n₂ => some (.Vlong (I64.or n₁ n₂)))
    (fun _ _ => none) (fun _ _ => none) v₁ t₁ v₂ t₂ m

def sem_xor (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val)
    (t₂ : Ctypes.type) (m : Mem) : Option Val :=
  sem_binarith
    (fun _ n₁ n₂ => some (.Vint (I32.xor n₁ n₂)))
    (fun _ n₁ n₂ => some (.Vlong (I64.xor n₁ n₂)))
    (fun _ _ => none) (fun _ _ => none) v₁ t₁ v₂ t₂ m

inductive classify_shift_cases : Type where
  | shift_case_ii (s : signedness)
  | shift_case_ll (s : signedness)
  | shift_case_il (s : signedness)
  | shift_case_li (s : signedness)
  | shift_default
  deriving DecidableEq, Repr

def classify_shift (ty₁ ty₂ : Ctypes.type) : classify_shift_cases :=
  match typeconv ty₁, typeconv ty₂ with
  | .Tint .I32 .Unsigned _, .Tint _ _ _ => .shift_case_ii .Unsigned
  | .Tint _ _ _, .Tint _ _ _ => .shift_case_ii .Signed
  | .Tint .I32 .Unsigned _, .Tlong _ _ => .shift_case_il .Unsigned
  | .Tint _ _ _, .Tlong _ _ => .shift_case_il .Signed
  | .Tlong s _, .Tint _ _ _ => .shift_case_li s
  | .Tlong s _, .Tlong _ _ => .shift_case_ll s
  | _, _ => .shift_default

def sem_shift
    (semInt : signedness → Int32 → Int32 → Int32)
    (semLong : signedness → Int64 → Int64 → Int64)
    (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val) (t₂ : Ctypes.type) :
    Option Val :=
  match classify_shift t₁ t₂ with
  | .shift_case_ii sg =>
      match v₁, v₂ with
      | .Vint n₁, .Vint n₂ =>
          if I32.ltu n₂ I32.iwordsize then some (.Vint (semInt sg n₁ n₂))
          else none
      | _, _ => none
  | .shift_case_il sg =>
      match v₁, v₂ with
      | .Vint n₁, .Vlong n₂ =>
          if I64.ltu n₂ (I64.repr 32) then
            some (.Vint (semInt sg n₁ (I64.loword n₂)))
          else none
      | _, _ => none
  | .shift_case_li sg =>
      match v₁, v₂ with
      | .Vlong n₁, .Vint n₂ =>
          if I32.ltu n₂ I64.iwordsize' then
            some (.Vlong (semLong sg n₁ (I64.repr (I32.unsigned n₂))))
          else none
      | _, _ => none
  | .shift_case_ll sg =>
      match v₁, v₂ with
      | .Vlong n₁, .Vlong n₂ =>
          if I64.ltu n₂ I64.iwordsize then some (.Vlong (semLong sg n₁ n₂))
          else none
      | _, _ => none
  | .shift_default => none

def sem_shl (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val)
    (t₂ : Ctypes.type) : Option Val :=
  sem_shift (fun _ => I32.shl) (fun _ => I64.shl) v₁ t₁ v₂ t₂

def sem_shr (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val)
    (t₂ : Ctypes.type) : Option Val :=
  sem_shift
    (fun sg => match sg with | .Signed => I32.shr | .Unsigned => I32.shru)
    (fun sg => match sg with | .Signed => I64.shr | .Unsigned => I64.shru)
    v₁ t₁ v₂ t₂

inductive classify_cmp_cases : Type where
  | cmp_case_pp
  | cmp_case_pi (si : signedness)
  | cmp_case_ip (si : signedness)
  | cmp_case_pl
  | cmp_case_lp
  | cmp_default
  deriving DecidableEq, Repr

def classify_cmp (ty₁ ty₂ : Ctypes.type) : classify_cmp_cases :=
  match typeconv ty₁, typeconv ty₂ with
  | .Tpointer _ _, .Tpointer _ _ => .cmp_case_pp
  | .Tpointer _ _, .Tint _ si _ => .cmp_case_pi si
  | .Tint _ si _, .Tpointer _ _ => .cmp_case_ip si
  | .Tpointer _ _, .Tlong _ _ => .cmp_case_pl
  | .Tlong _ _, .Tpointer _ _ => .cmp_case_lp
  | _, _ => .cmp_default

def cmp_ptr (m : Mem) (c : Comparison) (v₁ v₂ : Val) : Option Val :=
  (if Archi.ptr64 then Val.cmplu_bool (Mem.valid_pointer m) c v₁ v₂
   else Val.cmpu_bool (Mem.valid_pointer m) c v₁ v₂).map Val.of_bool

def sem_cmp (c : Comparison) (v₁ : Val) (t₁ : Ctypes.type)
    (v₂ : Val) (t₂ : Ctypes.type) (m : Mem) : Option Val :=
  match classify_cmp t₁ t₂ with
  | .cmp_case_pp => cmp_ptr m c v₁ v₂
  | .cmp_case_pi si =>
      match v₂ with
      | .Vint n₂ => cmp_ptr m c v₁ (Vptrofs (ptrofs_of_int si n₂))
      | .Vptr _ _ => if Archi.ptr64 then none else cmp_ptr m c v₁ v₂
      | _ => none
  | .cmp_case_ip si =>
      match v₁ with
      | .Vint n₁ => cmp_ptr m c (Vptrofs (ptrofs_of_int si n₁)) v₂
      | .Vptr _ _ => if Archi.ptr64 then none else cmp_ptr m c v₁ v₂
      | _ => none
  | .cmp_case_pl =>
      match v₂ with
      | .Vlong n₂ => cmp_ptr m c v₁ (Vptrofs (POfs.of_int64 n₂))
      | .Vptr _ _ => if Archi.ptr64 then cmp_ptr m c v₁ v₂ else none
      | _ => none
  | .cmp_case_lp =>
      match v₁ with
      | .Vlong n₁ => cmp_ptr m c (Vptrofs (POfs.of_int64 n₁)) v₂
      | .Vptr _ _ => if Archi.ptr64 then cmp_ptr m c v₁ v₂ else none
      | _ => none
  | .cmp_default =>
      sem_binarith
        (fun sg n₁ n₂ => some (Val.of_bool
          (match sg with | .Signed => I32.cmp c n₁ n₂
                         | .Unsigned => I32.cmpu c n₁ n₂)))
        (fun sg n₁ n₂ => some (Val.of_bool
          (match sg with | .Signed => I64.cmp c n₁ n₂
                         | .Unsigned => I64.cmpu c n₁ n₂)))
        (fun n₁ n₂ => some (Val.of_bool (Float.cmp c n₁ n₂)))
        (fun n₁ n₂ => some (Val.of_bool (Float32'.cmp c n₁ n₂)))
        v₁ t₁ v₂ t₂ m

inductive classify_fun_cases : Type where
  | fun_case_f (targs : List Ctypes.type) (tres : Ctypes.type)
      (cc : CallingConvention)
  | fun_default
  deriving DecidableEq

def classify_fun (ty : Ctypes.type) : classify_fun_cases :=
  match ty with
  | .Tfunction args res cc => .fun_case_f args res cc
  | .Tpointer (.Tfunction args res cc) _ => .fun_case_f args res cc
  | _ => .fun_default

inductive classify_switch_cases : Type where
  | switch_case_i
  | switch_case_l
  | switch_default
  deriving DecidableEq, Repr

def classify_switch (ty : Ctypes.type) : classify_switch_cases :=
  match ty with
  | .Tint _ _ _ => .switch_case_i
  | .Tlong _ _ => .switch_case_l
  | _ => .switch_default

def sem_switch_arg (v : Val) (ty : Ctypes.type) : Option Int :=
  match classify_switch ty, v with
  | .switch_case_i, .Vint n => some (I32.unsigned n)
  | .switch_case_l, .Vlong n => some (I64.unsigned n)
  | _, _ => none

def sem_unary_operation (op : unary_operation) (v : Val)
    (ty : Ctypes.type) (m : Mem) : Option Val :=
  match op with
  | .Onotbool => sem_notbool v ty m
  | .Onotint => sem_notint v ty
  | .Oneg => sem_neg v ty
  | .Oabsfloat => sem_absfloat v ty

def sem_binary_operation (cenv : composite_env) (op : binary_operation)
    (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val) (t₂ : Ctypes.type)
    (m : Mem) : Option Val :=
  match op with
  | .Oadd => sem_add cenv v₁ t₁ v₂ t₂ m
  | .Osub => sem_sub cenv v₁ t₁ v₂ t₂ m
  | .Omul => sem_mul v₁ t₁ v₂ t₂ m
  | .Odiv => sem_div v₁ t₁ v₂ t₂ m
  | .Omod => sem_mod v₁ t₁ v₂ t₂ m
  | .Oand => sem_and v₁ t₁ v₂ t₂ m
  | .Oor => sem_or v₁ t₁ v₂ t₂ m
  | .Oxor => sem_xor v₁ t₁ v₂ t₂ m
  | .Oshl => sem_shl v₁ t₁ v₂ t₂
  | .Oshr => sem_shr v₁ t₁ v₂ t₂
  | .Oeq => sem_cmp .Ceq v₁ t₁ v₂ t₂ m
  | .One => sem_cmp .Cne v₁ t₁ v₂ t₂ m
  | .Olt => sem_cmp .Clt v₁ t₁ v₂ t₂ m
  | .Ogt => sem_cmp .Cgt v₁ t₁ v₂ t₂ m
  | .Ole => sem_cmp .Cle v₁ t₁ v₂ t₂ m
  | .Oge => sem_cmp .Cge v₁ t₁ v₂ t₂ m

def sem_incrdecr (cenv : composite_env) (id : incr_or_decr) (v : Val)
    (ty : Ctypes.type) (m : Mem) : Option Val :=
  match id with
  | .Incr => sem_add cenv v ty (.Vint I32.one) type_int32s m
  | .Decr => sem_sub cenv v ty (.Vint I32.one) type_int32s m

def incrdecr_type (ty : Ctypes.type) : Ctypes.type :=
  match typeconv ty with
  | .Tpointer ty a => .Tpointer ty a
  | .Tint sz sg _ => .Tint sz sg noattr
  | .Tlong sg _ => .Tlong sg noattr
  | .Tfloat sz _ => .Tfloat sz noattr
  | _ => .Tvoid

def chunk_for_carrier : intsize → MemoryChunk
  | .I8 | .IBool => .Mint8unsigned
  | .I16 => .Mint16unsigned
  | .I32 => .Mint32

def bitsize_carrier : intsize → Int
  | .I8 | .IBool => 8
  | .I16 => 16
  | .I32 => 32

def first_bit (sz : intsize) (pos width : Int) : Int :=
  if Archi.big_endian then bitsize_carrier sz - pos - width else pos

private def unsigned_bitfield_extract (pos width : Int) (n : Int32) : Int32 :=
  I32.zero_ext width.toNat (I32.shru n (I32.repr pos))

private def signed_bitfield_extract (pos width : Int) (n : Int32) : Int32 :=
  I32.sign_ext width.toNat (I32.shru n (I32.repr pos))

private def bitfield_insert_int (pos width : Int) (n p : Int32) : Int32 :=
  let mask := I32.shl (I32.repr ((2 : Int) ^ width.toNat - 1)) (I32.repr pos)
  I32.or (I32.shl (I32.zero_ext width.toNat p) (I32.repr pos))
    (I32.and n (I32.not mask))

def bitfield_extract (sz : intsize) (sg : signedness) (pos width : Int)
    (c : Int32) : Int32 :=
  if sz = .IBool || sg = .Unsigned then
    unsigned_bitfield_extract (first_bit sz pos width) width c
  else signed_bitfield_extract (first_bit sz pos width) width c

def bitfield_normalize (sz : intsize) (sg : signedness) (width : Int)
    (n : Int32) : Int32 :=
  if sz = .IBool || sg = .Unsigned then I32.zero_ext width.toNat n
  else I32.sign_ext width.toNat n

inductive load_bitfield : Ctypes.type → intsize → signedness → Int → Int →
    Mem → Val → Val → Prop where
  | load_bitfield_intro (sz : intsize) (sg₁ : signedness) (a : attr)
      (sg : signedness) (pos width : Int) (m : Mem) (addr : Val) (c : Int32)
      (hpos : 0 ≤ pos) (hwidth : 0 < width ∧ width ≤ bitsize_intsize sz)
      (hfit : pos + width ≤ bitsize_carrier sz)
      (hsg : sg₁ = if width < bitsize_intsize sz then .Signed else sg)
      (hload : Mem.loadv (chunk_for_carrier sz) m addr = some (.Vint c)) :
      load_bitfield (.Tint sz sg₁ a) sz sg pos width m addr
        (.Vint (bitfield_extract sz sg pos width c))

inductive store_bitfield : Ctypes.type → intsize → signedness → Int → Int →
    Mem → Val → Val → Mem → Val → Prop where
  | store_bitfield_intro (sz : intsize) (sg₁ : signedness) (a : attr)
      (sg : signedness) (pos width : Int) (m : Mem) (addr : Val)
      (c n : Int32) (m' : Mem)
      (hpos : 0 ≤ pos) (hwidth : 0 < width ∧ width ≤ bitsize_intsize sz)
      (hfit : pos + width ≤ bitsize_carrier sz)
      (hsg : sg₁ = if width < bitsize_intsize sz then .Signed else sg)
      (hload : Mem.loadv (chunk_for_carrier sz) m addr = some (.Vint c))
      (hstore : Mem.storev (chunk_for_carrier sz) m addr
        (.Vint (bitfield_insert_int (first_bit sz pos width) width c n)) = some m') :
      store_bitfield (.Tint sz sg₁ a) sz sg pos width m addr (.Vint n) m'
        (.Vint (bitfield_normalize sz sg width n))

theorem val_inject_vtrue (f : Val.Meminj) : Val.inject f Vtrue Vtrue :=
  .inject_int _

theorem val_inject_vfalse (f : Val.Meminj) : Val.inject f Vfalse Vfalse :=
  .inject_int _

theorem val_inject_of_bool (f : Val.Meminj) (b : Bool) :
    Val.inject f (Val.of_bool b) (Val.of_bool b) := by
  cases b <;> exact .inject_int _

theorem val_inject_vptrofs (f : Val.Meminj) (n : Ptrofs) :
    Val.inject f (Vptrofs n) (Vptrofs n) :=
  Val.inject_ptrofs f n

theorem sem_cast_inj
    (f : Val.Meminj) (m m' : Mem)
    (weak_valid_pointer_inj :
      ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
        Mem.weak_valid_pointer m b₁ (POfs.unsigned ofs) = true →
        Mem.weak_valid_pointer m' b₂
          (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (v₁ : Val) (ty₁ ty : Ctypes.type) (v tv₁ : Val)
    (hsem : sem_cast v₁ ty₁ ty m = some v)
    (hinj : Val.inject f v₁ tv₁) :
    ∃ tv, sem_cast tv₁ ty₁ ty m' = some tv ∧ Val.inject f v tv := by
  unfold sem_cast at hsem ⊢
  cases hc : classify_cast ty₁ ty <;> cases hinj <;>
    simp_all [Archi.ptr64]
  all_goals try subst v
  all_goals try exact .inject_int _
  all_goals try exact .inject_long _
  all_goals try exact .inject_float _
  all_goals try exact .inject_single _
  all_goals try exact .val_inject_undef _
  all_goals try exact .inject_ptr _ _ _ _ _ (by assumption) rfl
  case cast_case_f2i.inject_float =>
    obtain ⟨a, ha, rfl⟩ := hsem
    exact ⟨_, ⟨a, ha, rfl⟩, .inject_int _⟩
  case cast_case_s2i.inject_single =>
    obtain ⟨a, ha, rfl⟩ := hsem
    exact ⟨_, ⟨a, ha, rfl⟩, .inject_int _⟩
  case cast_case_f2l.inject_float =>
    obtain ⟨a, ha, rfl⟩ := hsem
    exact ⟨_, ⟨a, ha, rfl⟩, .inject_long _⟩
  case cast_case_s2l.inject_single =>
    obtain ⟨a, ha, rfl⟩ := hsem
    exact ⟨_, ⟨a, ha, rfl⟩, .inject_long _⟩
  case cast_case_l2bool.inject_ptr =>
    obtain ⟨hvalid, rfl⟩ := hsem
    refine ⟨Vone, ⟨?_, rfl⟩, .inject_int _⟩
    exact weak_valid_pointer_inj _ _ _ _ (by assumption) hvalid
  case cast_case_struct.inject_ptr =>
    obtain ⟨_, rfl⟩ := hsem
    exact .inject_ptr _ _ _ _ _ (by assumption) rfl
  case cast_case_union.inject_ptr =>
    obtain ⟨_, rfl⟩ := hsem
    exact .inject_ptr _ _ _ _ _ (by assumption) rfl

theorem bool_val_inj
    (f : Val.Meminj) (m m' : Mem)
    (weak_valid_pointer_inj :
      ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
        Mem.weak_valid_pointer m b₁ (POfs.unsigned ofs) = true →
        Mem.weak_valid_pointer m' b₂
          (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (v : Val) (ty : Ctypes.type) (b : Bool) (tv : Val)
    (hbool : bool_val v ty m = some b)
    (hinj : Val.inject f v tv) : bool_val tv ty m' = some b := by
  unfold bool_val at hbool ⊢
  cases hc : classify_bool ty <;> cases hinj <;>
    simp_all [Archi.ptr64]
  exact weak_valid_pointer_inj _ _ _ _ (by assumption) hbool.1

theorem sem_unary_operation_inj
    (f : Val.Meminj) (m m' : Mem)
    (weak_valid_pointer_inj :
      ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
        Mem.weak_valid_pointer m b₁ (POfs.unsigned ofs) = true →
        Mem.weak_valid_pointer m' b₂
          (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (op : unary_operation) (v₁ : Val) (ty : Ctypes.type) (v tv₁ : Val)
    (hsem : sem_unary_operation op v₁ ty m = some v)
    (hinj : Val.inject f v₁ tv₁) :
    ∃ tv, sem_unary_operation op tv₁ ty m' = some tv ∧
      Val.inject f v tv := by
  cases op with
  | Onotbool =>
      simp only [sem_unary_operation, sem_notbool] at hsem ⊢
      cases hb : bool_val v₁ ty m with
      | none => simp [hb] at hsem
      | some b =>
          simp only [hb, Option.map] at hsem
          cases hsem
          have hb' := bool_val_inj f m m' weak_valid_pointer_inj
            v₁ ty b tv₁ hb hinj
          rw [hb']
          cases b <;> exact ⟨_, rfl, .inject_int _⟩
  | Onotint =>
      simp only [sem_unary_operation] at hsem ⊢
      unfold sem_notint at hsem ⊢
      cases hc : classify_notint ty <;> cases hinj <;> simp_all
      all_goals try subst v
      all_goals first | exact .inject_int _ | exact .inject_long _
  | Oneg =>
      simp only [sem_unary_operation] at hsem ⊢
      unfold sem_neg at hsem ⊢
      cases hc : classify_neg ty <;> cases hinj <;> simp_all
      all_goals try subst v
      all_goals first
        | exact .inject_int _ | exact .inject_long _
        | exact .inject_float _ | exact .inject_single _
  | Oabsfloat =>
      simp only [sem_unary_operation] at hsem ⊢
      unfold sem_absfloat at hsem ⊢
      cases hc : classify_neg ty <;> cases hinj <;> simp_all
      all_goals try subst v
      all_goals exact .inject_float _

def optval_self_injects (ov : Option Val) : Prop :=
  match ov with
  | some (.Vptr _ _) => False
  | _ => True

private theorem inject_self_of_optval (f : Val.Meminj) (ov : Option Val)
    (v : Val) (heq : ov = some v) (hself : optval_self_injects ov) :
    Val.inject f v v := by
  subst ov
  cases v <;> simp [optval_self_injects] at hself ⊢
  all_goals constructor

theorem sem_binarith_inject
    (f : Val.Meminj) (m m' : Mem)
    (weak_valid_pointer_inj :
      ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
        Mem.weak_valid_pointer m b₁ (POfs.unsigned ofs) = true →
        Mem.weak_valid_pointer m' b₂
          (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (semInt : signedness → Int32 → Int32 → Option Val)
    (semLong : signedness → Int64 → Int64 → Option Val)
    (semFloat : Float → Float → Option Val)
    (semSingle : Float32' → Float32' → Option Val)
    (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val) (t₂ : Ctypes.type)
    (v v₁' v₂' : Val)
    (hsem : sem_binarith semInt semLong semFloat semSingle
      v₁ t₁ v₂ t₂ m = some v)
    (hinj₁ : Val.inject f v₁ v₁') (hinj₂ : Val.inject f v₂ v₂')
    (hInt : ∀ sg n₁ n₂, optval_self_injects (semInt sg n₁ n₂))
    (hLong : ∀ sg n₁ n₂, optval_self_injects (semLong sg n₁ n₂))
    (hFloat : ∀ n₁ n₂, optval_self_injects (semFloat n₁ n₂))
    (hSingle : ∀ n₁ n₂, optval_self_injects (semSingle n₁ n₂)) :
    ∃ v', sem_binarith semInt semLong semFloat semSingle
      v₁' t₁ v₂' t₂ m' = some v' ∧ Val.inject f v v' := by
  unfold sem_binarith at hsem ⊢
  let c := classify_binarith t₁ t₂
  let t := binarith_type c
  cases hcast₁ : sem_cast v₁ t₁ t m with
  | none => simp [c, t, hcast₁] at hsem
  | some w₁ =>
      cases hcast₂ : sem_cast v₂ t₂ t m with
      | none => simp [c, t, hcast₁, hcast₂] at hsem
      | some w₂ =>
          obtain ⟨w₁', hcast₁', hinjW₁⟩ := sem_cast_inj f m m'
            weak_valid_pointer_inj v₁ t₁ t w₁ v₁' hcast₁ hinj₁
          obtain ⟨w₂', hcast₂', hinjW₂⟩ := sem_cast_inj f m m'
            weak_valid_pointer_inj v₂ t₂ t w₂ v₂' hcast₂ hinj₂
          simp only [c, t, hcast₁', hcast₂', Option.bind_eq_bind] at ⊢
          cases hc : c <;> cases hinjW₁ <;> cases hinjW₂ <;>
            simp_all [c, t]
          all_goals first
            | exact inject_self_of_optval f _ v hsem (hInt _ _ _)
            | exact inject_self_of_optval f _ v hsem (hLong _ _ _)
            | exact inject_self_of_optval f _ v hsem (hFloat _ _)
            | exact inject_self_of_optval f _ v hsem (hSingle _ _)

theorem sem_shift_inject
    (f : Val.Meminj)
    (semInt : signedness → Int32 → Int32 → Int32)
    (semLong : signedness → Int64 → Int64 → Int64)
    (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val) (t₂ : Ctypes.type)
    (v v₁' v₂' : Val)
    (hsem : sem_shift semInt semLong v₁ t₁ v₂ t₂ = some v)
    (hinj₁ : Val.inject f v₁ v₁') (hinj₂ : Val.inject f v₂ v₂') :
    ∃ v', sem_shift semInt semLong v₁' t₁ v₂' t₂ = some v' ∧
      Val.inject f v v' := by
  unfold sem_shift at hsem ⊢
  cases hc : classify_shift t₁ t₂ <;> cases hinj₁ <;> cases hinj₂ <;>
    simp_all
  all_goals try subst v
  all_goals rw [← hsem.2]
  all_goals first | exact .inject_int _ | exact .inject_long _

theorem sem_cmp_ptr_inj
    (f : Val.Meminj) (m m' : Mem)
    (valid_pointer_inj :
      ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
        Mem.valid_pointer m b₁ (POfs.unsigned ofs) = true →
        Mem.valid_pointer m' b₂
          (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (weak_valid_pointer_inj :
      ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
        Mem.weak_valid_pointer m b₁ (POfs.unsigned ofs) = true →
        Mem.weak_valid_pointer m' b₂
          (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (weak_valid_pointer_no_overflow :
      ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
        Mem.weak_valid_pointer m b₁ (POfs.unsigned ofs) = true →
        0 ≤ POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ∧
        POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ≤ POfs.max_unsigned)
    (valid_different_pointers_inj :
      ∀ b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂,
        b₁ ≠ b₂ → Mem.valid_pointer m b₁ (POfs.unsigned ofs₁) = true →
        Mem.valid_pointer m b₂ (POfs.unsigned ofs₂) = true →
        f b₁ = some (b₁', delta₁) → f b₂ = some (b₂', delta₂) →
        b₁' ≠ b₂' ∨
          POfs.unsigned (POfs.add ofs₁ (POfs.repr delta₁)) ≠
          POfs.unsigned (POfs.add ofs₂ (POfs.repr delta₂)))
    (c : Comparison) (v₁ v₂ v tv₁ tv₂ : Val)
    (hsem : cmp_ptr m c v₁ v₂ = some v)
    (hinj₁ : Val.inject f v₁ tv₁) (hinj₂ : Val.inject f v₂ tv₂) :
    ∃ tv, cmp_ptr m' c tv₁ tv₂ = some tv ∧ Val.inject f v tv := by
  simp only [cmp_ptr, Archi.ptr64, if_true] at hsem ⊢
  cases hb : Val.cmplu_bool (Mem.valid_pointer m) c v₁ v₂ with
  | none => simp [hb] at hsem
  | some b =>
      simp only [hb, Option.map] at hsem
      cases hsem
      have hweak : ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
          Val.weak_valid_ptr (Mem.valid_pointer m) b₁ (POfs.unsigned ofs) = true →
          Val.weak_valid_ptr (Mem.valid_pointer m') b₂
            (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true := by
        intro b₁ ofs b₂ delta hf hv
        exact weak_valid_pointer_inj b₁ ofs b₂ delta hf hv
      have hno : ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
          Val.weak_valid_ptr (Mem.valid_pointer m) b₁ (POfs.unsigned ofs) = true →
          0 ≤ POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ∧
          POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ≤
            POfs.max_unsigned := by
        intro b₁ ofs b₂ delta hf hv
        exact weak_valid_pointer_no_overflow b₁ ofs b₂ delta hf hv
      have hb' := Val.cmplu_bool_inject f (Mem.valid_pointer m)
        (Mem.valid_pointer m') c v₁ v₂ tv₁ tv₂ b valid_pointer_inj
        hweak hno valid_different_pointers_inj hinj₁ hinj₂ hb
      rw [hb']
      cases b <;> exact ⟨_, rfl, .inject_int _⟩

theorem sem_cmp_inj
    (f : Val.Meminj) (m m' : Mem)
    (valid_pointer_inj :
      ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
        Mem.valid_pointer m b₁ (POfs.unsigned ofs) = true →
        Mem.valid_pointer m' b₂
          (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (weak_valid_pointer_inj :
      ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
        Mem.weak_valid_pointer m b₁ (POfs.unsigned ofs) = true →
        Mem.weak_valid_pointer m' b₂
          (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (weak_valid_pointer_no_overflow :
      ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
        Mem.weak_valid_pointer m b₁ (POfs.unsigned ofs) = true →
        0 ≤ POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ∧
        POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ≤ POfs.max_unsigned)
    (valid_different_pointers_inj :
      ∀ b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂,
        b₁ ≠ b₂ → Mem.valid_pointer m b₁ (POfs.unsigned ofs₁) = true →
        Mem.valid_pointer m b₂ (POfs.unsigned ofs₂) = true →
        f b₁ = some (b₁', delta₁) → f b₂ = some (b₂', delta₂) →
        b₁' ≠ b₂' ∨
          POfs.unsigned (POfs.add ofs₁ (POfs.repr delta₁)) ≠
          POfs.unsigned (POfs.add ofs₂ (POfs.repr delta₂)))
    (c : Comparison) (v₁ tv₁ : Val) (ty₁ : Ctypes.type)
    (v₂ tv₂ : Val) (ty₂ : Ctypes.type) (v : Val)
    (hsem : sem_cmp c v₁ ty₁ v₂ ty₂ m = some v)
    (hinj₁ : Val.inject f v₁ tv₁) (hinj₂ : Val.inject f v₂ tv₂) :
    ∃ tv, sem_cmp c tv₁ ty₁ tv₂ ty₂ m' = some tv ∧
      Val.inject f v tv := by
  unfold sem_cmp at hsem ⊢
  cases hc : classify_cmp ty₁ ty₂ with
  | cmp_case_pp =>
      simp only [hc] at hsem ⊢
      exact sem_cmp_ptr_inj f m m' valid_pointer_inj
        weak_valid_pointer_inj weak_valid_pointer_no_overflow
        valid_different_pointers_inj c v₁ v₂ v tv₁ tv₂ hsem hinj₁ hinj₂
  | cmp_case_pi si =>
      simp only [hc] at hsem ⊢
      cases hinj₂ <;> simp_all [Archi.ptr64]
      exact sem_cmp_ptr_inj f m m' valid_pointer_inj
        weak_valid_pointer_inj weak_valid_pointer_no_overflow
        valid_different_pointers_inj c v₁ (Vptrofs (ptrofs_of_int si _)) v
        tv₁ (Vptrofs (ptrofs_of_int si _)) hsem hinj₁ (Val.inject_ptrofs f _)
  | cmp_case_ip si =>
      simp only [hc] at hsem ⊢
      cases hinj₁ <;> simp_all [Archi.ptr64]
      exact sem_cmp_ptr_inj f m m' valid_pointer_inj
        weak_valid_pointer_inj weak_valid_pointer_no_overflow
        valid_different_pointers_inj c (Vptrofs (ptrofs_of_int si _)) v₂ v
        (Vptrofs (ptrofs_of_int si _)) tv₂ hsem (Val.inject_ptrofs f _) hinj₂
  | cmp_case_pl =>
      simp only [hc] at hsem ⊢
      cases hinj₂ with
      | inject_long i =>
          simp_all
          exact sem_cmp_ptr_inj f m m' valid_pointer_inj
            weak_valid_pointer_inj weak_valid_pointer_no_overflow
            valid_different_pointers_inj c v₁ (Vptrofs (POfs.of_int64 i)) v
            tv₁ (Vptrofs (POfs.of_int64 i)) hsem hinj₁
            (Val.inject_ptrofs f _)
      | inject_ptr b₁ ofs₁ b₂ ofs₂ delta hf heq =>
          simp_all [Archi.ptr64]
          exact sem_cmp_ptr_inj f m m' valid_pointer_inj
            weak_valid_pointer_inj weak_valid_pointer_no_overflow
            valid_different_pointers_inj c v₁ (.Vptr b₁ ofs₁) v
            tv₁ (.Vptr b₂ (POfs.add ofs₁ (POfs.repr delta))) hsem hinj₁
            (.inject_ptr _ _ _ _ _ hf rfl)
      | _ => simp_all
  | cmp_case_lp =>
      simp only [hc] at hsem ⊢
      cases hinj₁ with
      | inject_long i =>
          simp_all
          exact sem_cmp_ptr_inj f m m' valid_pointer_inj
            weak_valid_pointer_inj weak_valid_pointer_no_overflow
            valid_different_pointers_inj c (Vptrofs (POfs.of_int64 i)) v₂ v
            (Vptrofs (POfs.of_int64 i)) tv₂ hsem (Val.inject_ptrofs f _) hinj₂
      | inject_ptr b₁ ofs₁ b₂ ofs₂ delta hf heq =>
          simp_all [Archi.ptr64]
          exact sem_cmp_ptr_inj f m m' valid_pointer_inj
            weak_valid_pointer_inj weak_valid_pointer_no_overflow
            valid_different_pointers_inj c (.Vptr b₁ ofs₁) v₂ v
            (.Vptr b₂ (POfs.add ofs₁ (POfs.repr delta))) tv₂ hsem
            (.inject_ptr _ _ _ _ _ hf rfl) hinj₂
      | _ => simp_all
  | cmp_default =>
      simp only [hc] at hsem ⊢
      have hself : ∀ b, optval_self_injects (some (Val.of_bool b)) := by
        intro b
        cases b <;> trivial
      apply sem_binarith_inject f m m' weak_valid_pointer_inj
        (fun sg n₁ n₂ => some (Val.of_bool
          (match sg with | .Signed => I32.cmp c n₁ n₂
                         | .Unsigned => I32.cmpu c n₁ n₂)))
        (fun sg n₁ n₂ => some (Val.of_bool
          (match sg with | .Signed => I64.cmp c n₁ n₂
                         | .Unsigned => I64.cmpu c n₁ n₂)))
        (fun n₁ n₂ => some (Val.of_bool (Float.cmp c n₁ n₂)))
        (fun n₁ n₂ => some (Val.of_bool (Float32'.cmp c n₁ n₂)))
        v₁ ty₁ v₂ ty₂ v tv₁ tv₂ hsem hinj₁ hinj₂
      all_goals intros <;> exact hself _

private theorem sem_add_ptr_int_inject
    (f : Val.Meminj) (cenv : composite_env) (ty : Ctypes.type)
    (si : signedness) (v₁ v₂ tv₁ tv₂ v : Val)
    (hinj₁ : Val.inject f v₁ tv₁) (hinj₂ : Val.inject f v₂ tv₂)
    (hsem : sem_add_ptr_int cenv ty si v₁ v₂ = some v) :
    ∃ tv, sem_add_ptr_int cenv ty si tv₁ tv₂ = some tv ∧
      Val.inject f v tv := by
  unfold sem_add_ptr_int at hsem ⊢
  cases hinj₁ <;> cases hinj₂ <;> simp_all [Archi.ptr64]
  all_goals try subst v
  all_goals first
    | exact .inject_long _
    | exact .inject_int _
    | (apply Val.inject.inject_ptr <;> try assumption
       rw [POfs.add_assoc, POfs.add_assoc,
         POfs.add_commut (POfs.repr _)])

private theorem sem_add_ptr_long_inject
    (f : Val.Meminj) (cenv : composite_env) (ty : Ctypes.type)
    (v₁ v₂ tv₁ tv₂ v : Val)
    (hinj₁ : Val.inject f v₁ tv₁) (hinj₂ : Val.inject f v₂ tv₂)
    (hsem : sem_add_ptr_long cenv ty v₁ v₂ = some v) :
    ∃ tv, sem_add_ptr_long cenv ty tv₁ tv₂ = some tv ∧
      Val.inject f v tv := by
  unfold sem_add_ptr_long at hsem ⊢
  cases hinj₁ <;> cases hinj₂ <;> simp_all [Archi.ptr64]
  all_goals try subst v
  all_goals first
    | exact .inject_long _
    | exact .inject_int _
    | (apply Val.inject.inject_ptr <;> try assumption
       rw [POfs.add_assoc, POfs.add_assoc,
         POfs.add_commut (POfs.repr _)])

private theorem sem_sub_inject
    (f : Val.Meminj) (m m' : Mem) (cenv : composite_env)
    (weak_valid_pointer_inj :
      ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
        Mem.weak_valid_pointer m b₁ (POfs.unsigned ofs) = true →
        Mem.weak_valid_pointer m' b₂
          (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (v₁ tv₁ : Val) (ty₁ : Ctypes.type) (v₂ tv₂ : Val)
    (ty₂ : Ctypes.type) (v : Val)
    (hsem : sem_sub cenv v₁ ty₁ v₂ ty₂ m = some v)
    (hinj₁ : Val.inject f v₁ tv₁) (hinj₂ : Val.inject f v₂ tv₂) :
    ∃ tv, sem_sub cenv tv₁ ty₁ tv₂ ty₂ m' = some tv ∧
      Val.inject f v tv := by
  unfold sem_sub at hsem ⊢
  cases hc : classify_sub ty₁ ty₂ with
  | sub_case_pi ty si =>
      simp only [hc] at hsem ⊢
      cases hinj₁ <;> cases hinj₂ <;> simp_all [Archi.ptr64]
      all_goals try subst v
      all_goals first
        | exact .inject_long _
        | exact .inject_int _
        | (apply Val.inject.inject_ptr <;> try assumption
           rw [POfs.sub_add_l])
  | sub_case_pl ty =>
      simp only [hc] at hsem ⊢
      cases hinj₁ <;> cases hinj₂ <;> simp_all [Archi.ptr64]
      all_goals try subst v
      all_goals first
        | exact .inject_long _
        | exact .inject_int _
        | (apply Val.inject.inject_ptr <;> try assumption
           rw [POfs.sub_add_l])
  | sub_case_pp ty =>
      simp only [hc] at hsem ⊢
      cases hinj₁ <;> cases hinj₂ <;> simp_all
      obtain ⟨rfl, _, rfl⟩ := hsem
      rw [POfs.sub_shifted]
      exact Val.inject_ptrofs f _
  | sub_default =>
      simp only [hc] at hsem ⊢
      apply sem_binarith_inject f m m' weak_valid_pointer_inj
        (fun _ n₁ n₂ => some (.Vint (I32.sub n₁ n₂)))
        (fun _ n₁ n₂ => some (.Vlong (I64.sub n₁ n₂)))
        (fun n₁ n₂ => some (.Vfloat (Float.sub n₁ n₂)))
        (fun n₁ n₂ => some (.Vsingle (Float32'.sub n₁ n₂)))
        v₁ ty₁ v₂ ty₂ v tv₁ tv₂ hsem hinj₁ hinj₂
      all_goals intros <;> trivial

private theorem sem_add_inject
    (f : Val.Meminj) (m m' : Mem) (cenv : composite_env)
    (weak_valid_pointer_inj :
      ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
        Mem.weak_valid_pointer m b₁ (POfs.unsigned ofs) = true →
        Mem.weak_valid_pointer m' b₂
          (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (v₁ tv₁ : Val) (ty₁ : Ctypes.type) (v₂ tv₂ : Val)
    (ty₂ : Ctypes.type) (v : Val)
    (hsem : sem_add cenv v₁ ty₁ v₂ ty₂ m = some v)
    (hinj₁ : Val.inject f v₁ tv₁) (hinj₂ : Val.inject f v₂ tv₂) :
    ∃ tv, sem_add cenv tv₁ ty₁ tv₂ ty₂ m' = some tv ∧
      Val.inject f v tv := by
  unfold sem_add at hsem ⊢
  cases hc : classify_add ty₁ ty₂ with
  | add_case_pi ty si =>
      simp only [hc] at hsem ⊢
      exact sem_add_ptr_int_inject f cenv ty si v₁ v₂ tv₁ tv₂ v
        hinj₁ hinj₂ hsem
  | add_case_pl ty =>
      simp only [hc] at hsem ⊢
      exact sem_add_ptr_long_inject f cenv ty v₁ v₂ tv₁ tv₂ v
        hinj₁ hinj₂ hsem
  | add_case_ip si ty =>
      simp only [hc] at hsem ⊢
      exact sem_add_ptr_int_inject f cenv ty si v₂ v₁ tv₂ tv₁ v
        hinj₂ hinj₁ hsem
  | add_case_lp ty =>
      simp only [hc] at hsem ⊢
      exact sem_add_ptr_long_inject f cenv ty v₂ v₁ tv₂ tv₁ v
        hinj₂ hinj₁ hsem
  | add_default =>
      simp only [hc] at hsem ⊢
      apply sem_binarith_inject f m m' weak_valid_pointer_inj
        (fun _ n₁ n₂ => some (.Vint (I32.add n₁ n₂)))
        (fun _ n₁ n₂ => some (.Vlong (I64.add n₁ n₂)))
        (fun n₁ n₂ => some (.Vfloat (Float.add n₁ n₂)))
        (fun n₁ n₂ => some (.Vsingle (Float32'.add n₁ n₂)))
        v₁ ty₁ v₂ ty₂ v tv₁ tv₂ hsem hinj₁ hinj₂
      all_goals intros <;> trivial

theorem sem_binary_operation_inj
    (f : Val.Meminj) (m m' : Mem)
    (valid_pointer_inj :
      ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
        Mem.valid_pointer m b₁ (POfs.unsigned ofs) = true →
        Mem.valid_pointer m' b₂
          (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (weak_valid_pointer_inj :
      ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
        Mem.weak_valid_pointer m b₁ (POfs.unsigned ofs) = true →
        Mem.weak_valid_pointer m' b₂
          (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (weak_valid_pointer_no_overflow :
      ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
        Mem.weak_valid_pointer m b₁ (POfs.unsigned ofs) = true →
        0 ≤ POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ∧
        POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ≤ POfs.max_unsigned)
    (valid_different_pointers_inj :
      ∀ b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂,
        b₁ ≠ b₂ → Mem.valid_pointer m b₁ (POfs.unsigned ofs₁) = true →
        Mem.valid_pointer m b₂ (POfs.unsigned ofs₂) = true →
        f b₁ = some (b₁', delta₁) → f b₂ = some (b₂', delta₂) →
        b₁' ≠ b₂' ∨
          POfs.unsigned (POfs.add ofs₁ (POfs.repr delta₁)) ≠
          POfs.unsigned (POfs.add ofs₂ (POfs.repr delta₂)))
    (cenv : composite_env) (op : binary_operation)
    (v₁ : Val) (ty₁ : Ctypes.type) (v₂ : Val) (ty₂ : Ctypes.type)
    (v tv₁ tv₂ : Val)
    (hsem : sem_binary_operation cenv op v₁ ty₁ v₂ ty₂ m = some v)
    (hinj₁ : Val.inject f v₁ tv₁) (hinj₂ : Val.inject f v₂ tv₂) :
    ∃ tv, sem_binary_operation cenv op tv₁ ty₁ tv₂ ty₂ m' =
      some tv ∧ Val.inject f v tv := by
  cases op with
  | Oadd =>
      simp only [sem_binary_operation] at hsem ⊢
      exact sem_add_inject f m m' cenv weak_valid_pointer_inj
        v₁ tv₁ ty₁ v₂ tv₂ ty₂ v hsem hinj₁ hinj₂
  | Osub =>
      simp only [sem_binary_operation] at hsem ⊢
      exact sem_sub_inject f m m' cenv weak_valid_pointer_inj
        v₁ tv₁ ty₁ v₂ tv₂ ty₂ v hsem hinj₁ hinj₂
  | Omul =>
      simp only [sem_binary_operation, sem_mul] at hsem ⊢
      apply sem_binarith_inject f m m' weak_valid_pointer_inj
        (fun _ n₁ n₂ => some (.Vint (I32.mul n₁ n₂)))
        (fun _ n₁ n₂ => some (.Vlong (I64.mul n₁ n₂)))
        (fun n₁ n₂ => some (.Vfloat (Float.mul n₁ n₂)))
        (fun n₁ n₂ => some (.Vsingle (Float32'.mul n₁ n₂)))
        v₁ ty₁ v₂ ty₂ v tv₁ tv₂ hsem hinj₁ hinj₂
      all_goals intros <;> trivial
  | Odiv =>
      simp only [sem_binary_operation, sem_div] at hsem ⊢
      apply sem_binarith_inject f m m' weak_valid_pointer_inj
        (fun sg n₁ n₂ =>
          match sg with
          | .Signed => if I32.eq n₂ I32.zero ||
              (I32.eq n₁ (I32.repr I32.min_signed) && I32.eq n₂ I32.mone)
            then none else some (.Vint (I32.divs n₁ n₂))
          | .Unsigned => if I32.eq n₂ I32.zero then none
            else some (.Vint (I32.divu n₁ n₂)))
        (fun sg n₁ n₂ =>
          match sg with
          | .Signed => if I64.eq n₂ I64.zero ||
              (I64.eq n₁ (I64.repr I64.min_signed) && I64.eq n₂ I64.mone)
            then none else some (.Vlong (I64.divs n₁ n₂))
          | .Unsigned => if I64.eq n₂ I64.zero then none
            else some (.Vlong (I64.divu n₁ n₂)))
        (fun n₁ n₂ => some (.Vfloat (Float.div n₁ n₂)))
        (fun n₁ n₂ => some (.Vsingle (Float32'.div n₁ n₂)))
        v₁ ty₁ v₂ ty₂ v tv₁ tv₂ hsem hinj₁ hinj₂
      · intro sg n₁ n₂
        cases sg with
        | Signed =>
            cases h : (I32.eq n₂ I32.zero ||
              (I32.eq n₁ (I32.repr I32.min_signed) && I32.eq n₂ I32.mone)) <;>
              simp [optval_self_injects]
        | Unsigned =>
            cases h : I32.eq n₂ I32.zero <;> simp [optval_self_injects]
      · intro sg n₁ n₂
        cases sg with
        | Signed =>
            cases h : (I64.eq n₂ I64.zero ||
              (I64.eq n₁ (I64.repr I64.min_signed) && I64.eq n₂ I64.mone)) <;>
              simp [optval_self_injects]
        | Unsigned =>
            cases h : I64.eq n₂ I64.zero <;> simp [optval_self_injects]
      · intros
        trivial
      · intros
        trivial
  | Omod =>
      simp only [sem_binary_operation, sem_mod] at hsem ⊢
      apply sem_binarith_inject f m m' weak_valid_pointer_inj
        (fun sg n₁ n₂ =>
          match sg with
          | .Signed => if I32.eq n₂ I32.zero ||
              (I32.eq n₁ (I32.repr I32.min_signed) && I32.eq n₂ I32.mone)
            then none else some (.Vint (I32.mods n₁ n₂))
          | .Unsigned => if I32.eq n₂ I32.zero then none
            else some (.Vint (I32.modu n₁ n₂)))
        (fun sg n₁ n₂ =>
          match sg with
          | .Signed => if I64.eq n₂ I64.zero ||
              (I64.eq n₁ (I64.repr I64.min_signed) && I64.eq n₂ I64.mone)
            then none else some (.Vlong (I64.mods n₁ n₂))
          | .Unsigned => if I64.eq n₂ I64.zero then none
            else some (.Vlong (I64.modu n₁ n₂)))
        (fun _ _ => none) (fun _ _ => none)
        v₁ ty₁ v₂ ty₂ v tv₁ tv₂ hsem hinj₁ hinj₂
      · intro sg n₁ n₂
        cases sg with
        | Signed =>
            cases h : (I32.eq n₂ I32.zero ||
              (I32.eq n₁ (I32.repr I32.min_signed) && I32.eq n₂ I32.mone)) <;>
              simp [optval_self_injects]
        | Unsigned =>
            cases h : I32.eq n₂ I32.zero <;> simp [optval_self_injects]
      · intro sg n₁ n₂
        cases sg with
        | Signed =>
            cases h : (I64.eq n₂ I64.zero ||
              (I64.eq n₁ (I64.repr I64.min_signed) && I64.eq n₂ I64.mone)) <;>
              simp [optval_self_injects]
        | Unsigned =>
            cases h : I64.eq n₂ I64.zero <;> simp [optval_self_injects]
      · intros
        trivial
      · intros
        trivial
  | Oand =>
      simp only [sem_binary_operation, sem_and] at hsem ⊢
      apply sem_binarith_inject f m m' weak_valid_pointer_inj
        (fun _ n₁ n₂ => some (.Vint (I32.and n₁ n₂)))
        (fun _ n₁ n₂ => some (.Vlong (I64.and n₁ n₂)))
        (fun _ _ => none) (fun _ _ => none)
        v₁ ty₁ v₂ ty₂ v tv₁ tv₂ hsem hinj₁ hinj₂
      all_goals intros <;> trivial
  | Oor =>
      simp only [sem_binary_operation, sem_or] at hsem ⊢
      apply sem_binarith_inject f m m' weak_valid_pointer_inj
        (fun _ n₁ n₂ => some (.Vint (I32.or n₁ n₂)))
        (fun _ n₁ n₂ => some (.Vlong (I64.or n₁ n₂)))
        (fun _ _ => none) (fun _ _ => none)
        v₁ ty₁ v₂ ty₂ v tv₁ tv₂ hsem hinj₁ hinj₂
      all_goals intros <;> trivial
  | Oxor =>
      simp only [sem_binary_operation, sem_xor] at hsem ⊢
      apply sem_binarith_inject f m m' weak_valid_pointer_inj
        (fun _ n₁ n₂ => some (.Vint (I32.xor n₁ n₂)))
        (fun _ n₁ n₂ => some (.Vlong (I64.xor n₁ n₂)))
        (fun _ _ => none) (fun _ _ => none)
        v₁ ty₁ v₂ ty₂ v tv₁ tv₂ hsem hinj₁ hinj₂
      all_goals intros <;> trivial
  | Oshl =>
      simp only [sem_binary_operation, sem_shl] at hsem ⊢
      exact sem_shift_inject f (fun _ => I32.shl) (fun _ => I64.shl)
        v₁ ty₁ v₂ ty₂ v tv₁ tv₂ hsem hinj₁ hinj₂
  | Oshr =>
      simp only [sem_binary_operation, sem_shr] at hsem ⊢
      exact sem_shift_inject f
        (fun sg => match sg with | .Signed => I32.shr | .Unsigned => I32.shru)
        (fun sg => match sg with | .Signed => I64.shr | .Unsigned => I64.shru)
        v₁ ty₁ v₂ ty₂ v tv₁ tv₂ hsem hinj₁ hinj₂
  | Oeq =>
      simp only [sem_binary_operation] at hsem ⊢
      exact sem_cmp_inj f m m' valid_pointer_inj weak_valid_pointer_inj
        weak_valid_pointer_no_overflow valid_different_pointers_inj .Ceq
        v₁ tv₁ ty₁ v₂ tv₂ ty₂ v hsem hinj₁ hinj₂
  | One =>
      simp only [sem_binary_operation] at hsem ⊢
      exact sem_cmp_inj f m m' valid_pointer_inj weak_valid_pointer_inj
        weak_valid_pointer_no_overflow valid_different_pointers_inj .Cne
        v₁ tv₁ ty₁ v₂ tv₂ ty₂ v hsem hinj₁ hinj₂
  | Olt =>
      simp only [sem_binary_operation] at hsem ⊢
      exact sem_cmp_inj f m m' valid_pointer_inj weak_valid_pointer_inj
        weak_valid_pointer_no_overflow valid_different_pointers_inj .Clt
        v₁ tv₁ ty₁ v₂ tv₂ ty₂ v hsem hinj₁ hinj₂
  | Ogt =>
      simp only [sem_binary_operation] at hsem ⊢
      exact sem_cmp_inj f m m' valid_pointer_inj weak_valid_pointer_inj
        weak_valid_pointer_no_overflow valid_different_pointers_inj .Cgt
        v₁ tv₁ ty₁ v₂ tv₂ ty₂ v hsem hinj₁ hinj₂
  | Ole =>
      simp only [sem_binary_operation] at hsem ⊢
      exact sem_cmp_inj f m m' valid_pointer_inj weak_valid_pointer_inj
        weak_valid_pointer_no_overflow valid_different_pointers_inj .Cle
        v₁ tv₁ ty₁ v₂ tv₂ ty₂ v hsem hinj₁ hinj₂
  | Oge =>
      simp only [sem_binary_operation] at hsem ⊢
      exact sem_cmp_inj f m m' valid_pointer_inj weak_valid_pointer_inj
        weak_valid_pointer_no_overflow valid_different_pointers_inj .Cge
        v₁ tv₁ ty₁ v₂ tv₂ ty₂ v hsem hinj₁ hinj₂

theorem sem_cast_inject
    (f : Val.Meminj) (v₁ : Val) (ty₁ ty : Ctypes.type)
    (m : Mem) (v tv₁ : Val) (tm : Mem)
    (hsem : sem_cast v₁ ty₁ ty m = some v)
    (hinj : Val.inject f v₁ tv₁) (hmem : Mem.inject f m tm) :
    ∃ tv, sem_cast tv₁ ty₁ ty tm = some tv ∧ Val.inject f v tv := by
  apply sem_cast_inj f m tm
  · intro b₁ ofs b₂ delta hf hp
    exact Mem.weak_valid_pointer_inject_val hmem hp
      (.inject_ptr _ _ _ _ _ hf rfl)
  · exact hsem
  · exact hinj

theorem sem_unary_operation_inject
    (f : Val.Meminj) (m m' : Mem) (op : unary_operation)
    (v₁ : Val) (ty₁ : Ctypes.type) (v tv₁ : Val)
    (hsem : sem_unary_operation op v₁ ty₁ m = some v)
    (hinj : Val.inject f v₁ tv₁) (hmem : Mem.inject f m m') :
    ∃ tv, sem_unary_operation op tv₁ ty₁ m' = some tv ∧
      Val.inject f v tv := by
  apply sem_unary_operation_inj f m m'
  · intro b₁ ofs b₂ delta hf hp
    exact Mem.weak_valid_pointer_inject_val hmem hp
      (.inject_ptr _ _ _ _ _ hf rfl)
  · exact hsem
  · exact hinj

theorem sem_binary_operation_inject
    (f : Val.Meminj) (m m' : Mem) (cenv : composite_env)
    (op : binary_operation) (v₁ : Val) (ty₁ : Ctypes.type)
    (v₂ : Val) (ty₂ : Ctypes.type) (v tv₁ tv₂ : Val)
    (hsem : sem_binary_operation cenv op v₁ ty₁ v₂ ty₂ m = some v)
    (hinj₁ : Val.inject f v₁ tv₁) (hinj₂ : Val.inject f v₂ tv₂)
    (hmem : Mem.inject f m m') :
    ∃ tv, sem_binary_operation cenv op tv₁ ty₁ tv₂ ty₂ m' = some tv ∧
      Val.inject f v tv := by
  apply sem_binary_operation_inj f m m'
  · intro b₁ ofs b₂ delta hf hp
    exact Mem.valid_pointer_inject_val hmem hp
      (.inject_ptr _ _ _ _ _ hf rfl)
  · intro b₁ ofs b₂ delta hf hp
    exact Mem.weak_valid_pointer_inject_val hmem hp
      (.inject_ptr _ _ _ _ _ hf rfl)
  · intro b₁ ofs b₂ delta hf hp
    exact Mem.weak_valid_pointer_inject_no_overflow hmem hp hf
  · intro b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂ hne hp₁ hp₂ hf₁ hf₂
    exact Mem.different_pointers_inject hmem hne hp₁ hp₂ hf₁ hf₂
  · exact hsem
  · exact hinj₁
  · exact hinj₂

theorem bool_val_inject
    (f : Val.Meminj) (m m' : Mem) (v : Val) (ty : Ctypes.type)
    (b : Bool) (tv : Val) (hbool : bool_val v ty m = some b)
    (hinj : Val.inject f v tv) (hmem : Mem.inject f m m') :
    bool_val tv ty m' = some b := by
  apply bool_val_inj f m m'
  · intro b₁ ofs b₂ delta hf hp
    exact Mem.weak_valid_pointer_inject_val hmem hp
      (.inject_ptr _ _ _ _ _ hf rfl)
  · exact hbool
  · exact hinj

theorem cast_bool_bool_val (v : Val) (t : Ctypes.type) (m : Mem) :
    sem_cast v t (.Tint .IBool .Signed noattr) m =
      match bool_val v t m with
      | none => none
      | some b => some (Val.of_bool b) := by
  have hclass : classify_cast t (.Tint .IBool .Signed noattr) =
      match classify_bool t with
      | .bool_case_i => .cast_case_i2bool
      | .bool_case_l => .cast_case_l2bool
      | .bool_case_f => .cast_case_f2bool
      | .bool_case_s => .cast_case_s2bool
      | .bool_default => .cast_case_default := by
    cases t with
    | Tvoid => rfl
    | Tint sz sg a => cases sz <;> rfl
    | Tlong sg a => rfl
    | Tfloat sz a => cases sz <;> rfl
    | Tpointer elt a => simp [classify_cast, classify_bool, Ctypes.typeconv,
        Ctypes.remove_attributes, Ctypes.change_attributes, Archi.ptr64]
    | Tarray elt sz a => simp [classify_cast, classify_bool, Ctypes.typeconv,
        Archi.ptr64]
    | Tfunction args res cc => simp [classify_cast, classify_bool,
        Ctypes.typeconv, Archi.ptr64]
    | Tstruct id a => rfl
    | Tunion id a => rfl
  unfold sem_cast bool_val
  rw [hclass]
  cases hc : classify_bool t <;> cases v <;> simp [Archi.ptr64] <;>
    split <;> simp_all [Val.of_bool, Vone, Vtrue, Vfalse]

theorem notbool_bool_val (v : Val) (t : Ctypes.type) (m : Mem) :
    sem_notbool v t m =
      match bool_val v t m with
      | none => none
      | some b => some (Val.of_bool (!b)) := by
  unfold sem_notbool
  cases bool_val v t m <;> rfl

inductive val_casted : Val → Ctypes.type → Prop where
  | val_casted_int (sz : intsize) (si : signedness) (a : attr) (n : Int32)
      (hcast : cast_int_int sz si n = n) :
      val_casted (.Vint n) (.Tint sz si a)
  | val_casted_float (a : attr) (n : Float) :
      val_casted (.Vfloat n) (.Tfloat .F64 a)
  | val_casted_single (a : attr) (n : Float32') :
      val_casted (.Vsingle n) (.Tfloat .F32 a)
  | val_casted_long (si : signedness) (a : attr) (n : Int64) :
      val_casted (.Vlong n) (.Tlong si a)
  | val_casted_ptr_ptr (b : Block) (ofs : Ptrofs) (ty : Ctypes.type)
      (a : attr) : val_casted (.Vptr b ofs) (.Tpointer ty a)
  | val_casted_int_ptr (n : Int32) (ty : Ctypes.type) (a : attr)
      (hptr : Archi.ptr64 = false) :
      val_casted (.Vint n) (.Tpointer ty a)
  | val_casted_ptr_int (b : Block) (ofs : Ptrofs) (si : signedness)
      (a : attr) (hptr : Archi.ptr64 = false) :
      val_casted (.Vptr b ofs) (.Tint .I32 si a)
  | val_casted_long_ptr (n : Int64) (ty : Ctypes.type) (a : attr)
      (hptr : Archi.ptr64 = true) :
      val_casted (.Vlong n) (.Tpointer ty a)
  | val_casted_ptr_long (b : Block) (ofs : Ptrofs) (si : signedness)
      (a : attr) (hptr : Archi.ptr64 = true) :
      val_casted (.Vptr b ofs) (.Tlong si a)
  | val_casted_struct (id : Ident) (a : attr) (b : Block) (ofs : Ptrofs) :
      val_casted (.Vptr b ofs) (.Tstruct id a)
  | val_casted_union (id : Ident) (a : attr) (b : Block) (ofs : Ptrofs) :
      val_casted (.Vptr b ofs) (.Tunion id a)
  | val_casted_void (v : Val) : val_casted v .Tvoid

theorem cast_int_int_idem (sz : intsize) (sg : signedness)
    (i : Int32) : cast_int_int sz sg (cast_int_int sz sg i) =
      cast_int_int sz sg i := by
  cases sz with
  | I8 => cases sg <;> simp [cast_int_int, I32.sign_ext_idem,
      I32.zero_ext_idem]
  | I16 => cases sg <;> simp [cast_int_int, I32.sign_ext_idem,
      I32.zero_ext_idem]
  | I32 => cases sg <;> rfl
  | IBool =>
      have hz : I32.eq I32.zero I32.zero = true := I32.eq_true _
      have ho : I32.eq I32.one I32.zero = false := by decide
      cases h : I32.eq i I32.zero <;> cases sg <;>
        simp [cast_int_int, h, hz, ho]

theorem cast_val_is_casted (v : Val) (ty ty' : Ctypes.type)
    (v' : Val) (m : Mem) (hsem : sem_cast v ty ty' m = some v') :
    val_casted v' ty' := by
  unfold sem_cast at hsem
  cases ty <;> cases ty' <;> cases v
  all_goals try cases ‹intsize›
  all_goals try cases ‹intsize›
  all_goals try cases ‹floatsize›
  all_goals try cases ‹floatsize›
  all_goals simp_all [classify_cast, Archi.ptr64]
  all_goals repeat' first | split at hsem | simp_all
  all_goals try obtain ⟨a, ha, rfl⟩ := hsem
  all_goals try obtain ⟨ha, rfl⟩ := hsem
  all_goals try subst v'
  all_goals first
    | exact .val_casted_void _
    | exact .val_casted_float _ _
    | exact .val_casted_single _ _
    | exact .val_casted_long _ _ _
    | exact .val_casted_ptr_ptr _ _ _ _
    | exact .val_casted_long_ptr _ _ _ rfl
    | exact .val_casted_ptr_long _ _ _ _ rfl
    | exact .val_casted_struct _ _ _ _
    | exact .val_casted_union _ _ _ _
    | (apply val_casted.val_casted_int
       first
       | exact cast_int_int_idem _ _ _
       | (cases ‹signedness› <;> decide))

theorem cast_val_casted (v : Val) (ty : Ctypes.type) (m : Mem)
    (hcasted : val_casted v ty) : sem_cast v ty ty m = some v := by
  cases hcasted with
  | val_casted_int sz si a n hcast =>
      cases sz <;>
        simp [sem_cast, classify_cast, cast_int_int, Archi.ptr64] at hcast ⊢ <;>
        exact hcast
  | val_casted_float => simp [sem_cast, classify_cast]
  | val_casted_single => simp [sem_cast, classify_cast]
  | val_casted_long => simp [sem_cast, classify_cast, Archi.ptr64]
  | val_casted_ptr_ptr => simp [sem_cast, classify_cast]
  | val_casted_int_ptr n ty a hptr => simp [Archi.ptr64] at hptr
  | val_casted_ptr_int b ofs si a hptr => simp [Archi.ptr64] at hptr
  | val_casted_long_ptr n ty a hptr =>
      simp [sem_cast, classify_cast, Archi.ptr64]
  | val_casted_ptr_long b ofs si a hptr =>
      simp [sem_cast, classify_cast, Archi.ptr64]
  | val_casted_struct => simp [sem_cast, classify_cast]
  | val_casted_union => simp [sem_cast, classify_cast]
  | val_casted_void => simp [sem_cast, classify_cast]

theorem cast_idempotent (v : Val) (ty ty' : Ctypes.type)
    (v' : Val) (m : Mem) (hsem : sem_cast v ty ty' m = some v') :
    sem_cast v' ty' ty' m = some v' :=
  cast_val_casted v' ty' m
    (cast_val_is_casted v ty ty' v' m hsem)

theorem val_casted_has_argtype (v : Val) (ty : Ctypes.type)
    (hcasted : val_casted v ty) :
    Val.has_argtype v (argtype_of_type ty) := by
  cases hcasted with
  | val_casted_int sz si a n hcast =>
      cases sz with
      | I8 =>
          cases si <;>
            simpa [argtype_of_type, Val.has_argtype, cast_int_int] using hcast.symm
      | I16 =>
          cases si <;>
            simpa [argtype_of_type, Val.has_argtype, cast_int_int] using hcast.symm
      | I32 => simp [argtype_of_type, Val.has_argtype]
      | IBool =>
          cases heq : I32.eq n I32.zero with
          | false =>
              simp [cast_int_int, heq] at hcast
              exact Or.inr hcast.symm
          | true =>
              simp [cast_int_int, heq] at hcast
              exact Or.inl hcast.symm
  | val_casted_float => trivial
  | val_casted_single => trivial
  | val_casted_long => trivial
  | val_casted_ptr_ptr => trivial
  | val_casted_int_ptr n ty a hptr => exact hptr
  | val_casted_ptr_int b ofs si a hptr => exact hptr
  | val_casted_long_ptr n ty a hptr => exact hptr
  | val_casted_ptr_long b ofs si a hptr => exact hptr
  | val_casted_struct => trivial
  | val_casted_union => trivial
  | val_casted_void => trivial

theorem val_casted_has_type (v : Val) (ty : Ctypes.type)
    (hcasted : val_casted v ty) (hne : ty ≠ .Tvoid) :
    Val.has_type v (typ_of_type ty) := by
  cases hcasted <;>
    simp_all [typ_of_type, Tptr, Val.has_type, Archi.ptr64]

namespace ArithConv

inductive int_type : Type where
  | _Bool
  | Char | SChar | UChar
  | Short | UShort
  | Int | UInt
  | Long | ULong
  | Longlong | ULonglong
  deriving DecidableEq

inductive arith_type : Type where
  | I (it : int_type)
  | Float
  | Double
  | Longdouble
  deriving DecidableEq

def eq_int_type (x y : int_type) : Decidable (x = y) := inferInstance

def is_unsigned : int_type → Bool
  | ._Bool => true
  | .Char | .SChar => false
  | .UChar => true
  | .Short => false
  | .UShort => true
  | .Int => false
  | .UInt => true
  | .Long => false
  | .ULong => true
  | .Longlong => false
  | .ULonglong => true

def unsigned_type : int_type → int_type
  | .Char | .SChar => .UChar
  | .Short => .UShort
  | .Int => .UInt
  | .Long => .ULong
  | .Longlong => .ULonglong
  | t => t

def int_sizeof : int_type → Int
  | ._Bool | .Char | .SChar | .UChar => 1
  | .Short | .UShort => 2
  | .Int | .UInt | .Long | .ULong => 4
  | .Longlong | .ULonglong => 8

def rank : int_type → Int
  | ._Bool => 1
  | .Char | .SChar | .UChar => 2
  | .Short | .UShort => 3
  | .Int | .UInt => 4
  | .Long | .ULong => 5
  | .Longlong | .ULonglong => 6

def integer_promotion (t : int_type) : int_type :=
  if rank t < rank .Int then .Int else t

def usual_arithmetic_conversion : arith_type → arith_type → arith_type
  | .Longdouble, _ | _, .Longdouble => .Longdouble
  | .Double, _ | _, .Double => .Double
  | .Float, _ | _, .Float => .Float
  | .I i₁, .I i₂ =>
      let j₁ := integer_promotion i₁
      let j₂ := integer_promotion i₂
      if j₁ = j₂ then .I j₁
      else
        match is_unsigned j₁, is_unsigned j₂ with
        | true, true | false, false =>
            if rank j₁ < rank j₂ then .I j₂ else .I j₁
        | true, false =>
            if rank j₂ ≤ rank j₁ then .I j₁
            else if int_sizeof j₁ < int_sizeof j₂ then .I j₂
            else .I (unsigned_type j₂)
        | false, true =>
            if rank j₁ ≤ rank j₂ then .I j₂
            else if int_sizeof j₂ < int_sizeof j₁ then .I j₁
            else .I (unsigned_type j₁)

def proj_type : arith_type → Ctypes.type
  | .I ._Bool => .Tint .IBool .Unsigned noattr
  | .I .Char => .Tint .I8 .Unsigned noattr
  | .I .SChar => .Tint .I8 .Signed noattr
  | .I .UChar => .Tint .I8 .Unsigned noattr
  | .I .Short => .Tint .I16 .Signed noattr
  | .I .UShort => .Tint .I16 .Unsigned noattr
  | .I .Int => .Tint .I32 .Signed noattr
  | .I .UInt => .Tint .I32 .Unsigned noattr
  | .I .Long => .Tint .I32 .Signed noattr
  | .I .ULong => .Tint .I32 .Unsigned noattr
  | .I .Longlong => .Tlong .Signed noattr
  | .I .ULonglong => .Tlong .Unsigned noattr
  | .Float => .Tfloat .F32 noattr
  | .Double | .Longdouble => .Tfloat .F64 noattr

theorem typeconv_integer_promotion (i : int_type) :
    typeconv (proj_type (.I i)) = proj_type (.I (integer_promotion i)) := by
  cases i <;> rfl

theorem classify_binarith_arithmetic_conversion (t₁ t₂ : arith_type) :
    binarith_type (classify_binarith (proj_type t₁) (proj_type t₂)) =
      proj_type (usual_arithmetic_conversion t₁ t₂) := by
  cases t₁ <;> cases t₂ <;> try rfl
  case I.I i₁ i₂ => cases i₁ <;> cases i₂ <;> rfl
  all_goals cases ‹int_type› <;> rfl

end ArithConv

end Cop
end LCC
