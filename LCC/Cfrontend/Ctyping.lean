/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/Ctyping.v`.

  Typing rules, executable type checking, and subject reduction for CompCert C.
-/
import LCC.Cfrontend.Csem

namespace LCC
namespace Ctyping

open Ctypes Cop Csyntax Csem
open Ctypes.type Ctypes.intsize Ctypes.signedness Ctypes.floatsize
open Cop.unary_operation Cop.binary_operation Cop.incr_or_decr
open Csyntax.expr Csyntax.exprlist Csyntax.statement Csyntax.labeled_statements

def strict : Bool := false

def size_t : Ctypes.type :=
  if Archi.ptr64 then .Tlong .Unsigned noattr else .Tint .I32 .Unsigned noattr

def ptrdiff_t : Ctypes.type :=
  if Archi.ptr64 then .Tlong .Signed noattr else .Tint .I32 .Signed noattr

/-! ## Operations over types -/

def attr_add_volatile (vol : Bool) (a : attr) : attr :=
  { attr_volatile := a.attr_volatile || vol
    attr_alignas := a.attr_alignas }

def type_of_member (a : attr) (f : Ident) (m : members) : Res Ctypes.type := do
  let ty <- field_type f m
  .ok (change_attributes (attr_add_volatile a.attr_volatile) ty)

def type_unop (op : unary_operation) (ty : Ctypes.type) : Res Ctypes.type :=
  match op with
  | .Onotbool =>
      match classify_bool ty with
      | .bool_default => .error (msg "operator !")
      | _ => .ok (.Tint .I32 .Signed noattr)
  | .Onotint =>
      match classify_notint ty with
      | .notint_case_i sg => .ok (.Tint .I32 sg noattr)
      | .notint_case_l sg => .ok (.Tlong sg noattr)
      | .notint_default => .error (msg "operator ~")
  | .Oneg =>
      match classify_neg ty with
      | .neg_case_i sg => .ok (.Tint .I32 sg noattr)
      | .neg_case_f => .ok (.Tfloat .F64 noattr)
      | .neg_case_s => .ok (.Tfloat .F32 noattr)
      | .neg_case_l sg => .ok (.Tlong sg noattr)
      | .neg_default => .error (msg "operator prefix -")
  | .Oabsfloat =>
      match classify_neg ty with
      | .neg_default => .error (msg "operator __builtin_fabs")
      | _ => .ok (.Tfloat .F64 noattr)

def binarith_type (ty1 ty2 : Ctypes.type) (m : String) : Res Ctypes.type :=
  match classify_binarith ty1 ty2 with
  | .bin_case_i sg => .ok (.Tint .I32 sg noattr)
  | .bin_case_l sg => .ok (.Tlong sg noattr)
  | .bin_case_f => .ok (.Tfloat .F64 noattr)
  | .bin_case_s => .ok (.Tfloat .F32 noattr)
  | .bin_default => .error (msg m)

def binarith_int_type (ty1 ty2 : Ctypes.type) (m : String) : Res Ctypes.type :=
  match classify_binarith ty1 ty2 with
  | .bin_case_i sg => .ok (.Tint .I32 sg noattr)
  | .bin_case_l sg => .ok (.Tlong sg noattr)
  | _ => .error (msg m)

def shift_op_type (ty1 ty2 : Ctypes.type) (m : String) : Res Ctypes.type :=
  match classify_shift ty1 ty2 with
  | .shift_case_ii sg | .shift_case_il sg => .ok (.Tint .I32 sg noattr)
  | .shift_case_li sg | .shift_case_ll sg => .ok (.Tlong sg noattr)
  | .shift_default => .error (msg m)

def comparison_type (ty1 ty2 : Ctypes.type) (m : String) : Res Ctypes.type :=
  match classify_cmp ty1 ty2 with
  | .cmp_default =>
      match classify_binarith ty1 ty2 with
      | .bin_default => .error (msg m)
      | _ => .ok (.Tint .I32 .Signed noattr)
  | _ => .ok (.Tint .I32 .Signed noattr)

def type_binop (op : binary_operation) (ty1 ty2 : Ctypes.type) : Res Ctypes.type :=
  match op with
  | .Oadd =>
      match classify_add ty1 ty2 with
      | .add_case_pi ty _ | .add_case_ip _ ty
      | .add_case_pl ty | .add_case_lp ty => .ok (.Tpointer ty noattr)
      | .add_default => binarith_type ty1 ty2 "operator +"
  | .Osub =>
      match classify_sub ty1 ty2 with
      | .sub_case_pi ty _ | .sub_case_pl ty => .ok (.Tpointer ty noattr)
      | .sub_case_pp _ => .ok ptrdiff_t
      | .sub_default => binarith_type ty1 ty2 "operator infix -"
  | .Omul => binarith_type ty1 ty2 "operator infix *"
  | .Odiv => binarith_type ty1 ty2 "operator /"
  | .Omod => binarith_int_type ty1 ty2 "operator %"
  | .Oand => binarith_int_type ty1 ty2 "operator &"
  | .Oor => binarith_int_type ty1 ty2 "operator |"
  | .Oxor => binarith_int_type ty1 ty2 "operator ^"
  | .Oshl => shift_op_type ty1 ty2 "operator <<"
  | .Oshr => shift_op_type ty1 ty2 "operator >>"
  | .Oeq => comparison_type ty1 ty2 "operator =="
  | .One => comparison_type ty1 ty2 "operator !="
  | .Olt => comparison_type ty1 ty2 "operator <"
  | .Ogt => comparison_type ty1 ty2 "operator >"
  | .Ole => comparison_type ty1 ty2 "operator <="
  | .Oge => comparison_type ty1 ty2 "operator >="

def type_deref (ty : Ctypes.type) : Res Ctypes.type :=
  match ty with
  | .Tpointer tyelt _ | .Tarray tyelt _ _ => .ok tyelt
  | .Tfunction .. => .ok ty
  | _ => .error (msg "operator prefix *")

def attr_combine (a1 a2 : attr) : attr :=
  { attr_volatile := a1.attr_volatile || a2.attr_volatile
    attr_alignas :=
      match a1.attr_alignas, a2.attr_alignas with
      | none, al2 => al2
      | al1, none => al1
      | some n1, some n2 => some (max n1 n2) }

abbrev intsize_eq : DecidableEq intsize := inferInstance
abbrev signedness_eq : DecidableEq signedness := inferInstance
abbrev floatsize_eq : DecidableEq floatsize := inferInstance

def callconv_combine (cc1 cc2 : CallingConvention) : Res CallingConvention :=
  if cc1.cc_vararg = cc2.cc_vararg then
    .ok { cc_vararg := cc1.cc_vararg
          cc_unproto := cc1.cc_unproto && cc2.cc_unproto
          cc_structret := cc1.cc_structret }
  else .error (msg "incompatible calling conventions")

mutual
  def type_combine (ty1 ty2 : Ctypes.type) : Res Ctypes.type :=
    match ty1, ty2 with
    | .Tvoid, .Tvoid => .ok .Tvoid
    | .Tint sz1 sg1 a1, .Tint sz2 sg2 a2 =>
        if sz1 = sz2 && sg1 = sg2 then
          .ok (.Tint sz1 sg1 (attr_combine a1 a2))
        else .error (msg "incompatible int types")
    | .Tlong sg1 a1, .Tlong sg2 a2 =>
        if sg1 = sg2 then .ok (.Tlong sg1 (attr_combine a1 a2))
        else .error (msg "incompatible long types")
    | .Tfloat sz1 a1, .Tfloat sz2 a2 =>
        if sz1 = sz2 then .ok (.Tfloat sz1 (attr_combine a1 a2))
        else .error (msg "incompatible float types")
    | .Tpointer t1 a1, .Tpointer t2 a2 => do
        let t <- type_combine t1 t2
        .ok (.Tpointer t (attr_combine a1 a2))
    | .Tarray t1 sz1 a1, .Tarray t2 sz2 a2 => do
        let t <- type_combine t1 t2
        if sz1 = sz2 then .ok (.Tarray t sz1 (attr_combine a1 a2))
        else .error (msg "incompatible array types")
    | .Tfunction args1 res1 cc1, .Tfunction args2 res2 cc2 => do
        let res <- type_combine res1 res2
        let args <-
          if cc1.cc_unproto then .ok args2
          else if cc2.cc_unproto then .ok args1
          else typelist_combine args1 args2
        let cc <- callconv_combine cc1 cc2
        .ok (.Tfunction args res cc)
    | .Tstruct id1 a1, .Tstruct id2 a2 =>
        if id1 = id2 then .ok (.Tstruct id1 (attr_combine a1 a2))
        else .error (msg "incompatible struct types")
    | .Tunion id1 a1, .Tunion id2 a2 =>
        if id1 = id2 then .ok (.Tunion id1 (attr_combine a1 a2))
        else .error (msg "incompatible union types")
    | _, _ => .error (msg "incompatible types")
  termination_by sizeOf ty1 + sizeOf ty2
  decreasing_by all_goals simp_wf <;> omega

  def typelist_combine (tl1 tl2 : List Ctypes.type) : Res (List Ctypes.type) :=
    match tl1, tl2 with
    | [], [] => .ok []
    | t1 :: rest1, t2 :: rest2 => do
        let t <- type_combine t1 t2
        let tl <- typelist_combine rest1 rest2
        .ok (t :: tl)
    | _, _ => .error (msg "incompatible function types")
  termination_by sizeOf tl1 + sizeOf tl2
  decreasing_by all_goals simp_wf <;> omega
end

def is_void : Ctypes.type -> Bool
  | .Tvoid => true
  | _ => false

def type_conditional (ty1 ty2 : Ctypes.type) : Res Ctypes.type :=
  match typeconv ty1, typeconv ty2 with
  | .Tint .., .Tint .. | .Tint .., .Tlong .. | .Tint .., .Tfloat ..
  | .Tlong .., .Tint .. | .Tlong .., .Tlong .. | .Tlong .., .Tfloat ..
  | .Tfloat .., .Tint .. | .Tfloat .., .Tlong .. | .Tfloat .., .Tfloat .. =>
      binarith_type ty1 ty2 "conditional expression"
  | .Tpointer t1 _, .Tpointer t2 _ =>
      let t :=
        if is_void t1 || is_void t2 then .Tvoid
        else match type_combine t1 t2 with | .ok t => t | .error _ => .Tvoid
      .ok (.Tpointer t noattr)
  | .Tpointer t1 _, .Tint .. => .ok (.Tpointer t1 noattr)
  | .Tint .., .Tpointer t2 _ => .ok (.Tpointer t2 noattr)
  | t1, t2 => type_combine t1 t2

/-! ## Specification of the type system -/

abbrev typenv := PTree.t Ctypes.type

def wt_cast (fromTy toTy : Ctypes.type) : Prop :=
  classify_cast fromTy toTy ≠ .cast_case_default

def wt_bool (ty : Ctypes.type) : Prop :=
  classify_bool ty ≠ .bool_default

def wt_int (n : Int32) (sz : intsize) (sg : signedness) : Prop :=
  match sz, sg with
  | .IBool, _ => n = I32.zero \/ n = I32.one
  | .I8, .Unsigned => I32.zero_ext 8 n = n
  | .I8, .Signed => I32.sign_ext 8 n = n
  | .I16, .Unsigned => I32.zero_ext 16 n = n
  | .I16, .Signed => I32.sign_ext 16 n = n
  | .I32, _ => True

inductive wt_val : Val -> Ctypes.type -> Prop where
  | wt_val_int (n sz sg a) : wt_int n sz sg -> wt_val (.Vint n) (.Tint sz sg a)
  | wt_val_ptr_int (b ofs sg a) : Archi.ptr64 = false ->
      wt_val (.Vptr b ofs) (.Tint .I32 sg a)
  | wt_val_long (n sg a) : wt_val (.Vlong n) (.Tlong sg a)
  | wt_val_ptr_long (b ofs sg a) : Archi.ptr64 = true ->
      wt_val (.Vptr b ofs) (.Tlong sg a)
  | wt_val_float (f a) : wt_val (.Vfloat f) (.Tfloat .F64 a)
  | wt_val_single (f a) : wt_val (.Vsingle f) (.Tfloat .F32 a)
  | wt_val_pointer (b ofs ty a) : wt_val (.Vptr b ofs) (.Tpointer ty a)
  | wt_val_int_pointer (n ty a) : Archi.ptr64 = false ->
      wt_val (.Vint n) (.Tpointer ty a)
  | wt_val_long_pointer (n ty a) : Archi.ptr64 = true ->
      wt_val (.Vlong n) (.Tpointer ty a)
  | wt_val_array (b ofs ty sz a) : wt_val (.Vptr b ofs) (.Tarray ty sz a)
  | wt_val_function (b ofs tyargs tyres cc) :
      wt_val (.Vptr b ofs) (.Tfunction tyargs tyres cc)
  | wt_val_struct (b ofs id a) : wt_val (.Vptr b ofs) (.Tstruct id a)
  | wt_val_union (b ofs id a) : wt_val (.Vptr b ofs) (.Tunion id a)
  | wt_val_undef (ty) : wt_val .Vundef ty
  | wt_val_void (v) : wt_val v .Tvoid

inductive wt_arguments : exprlist -> List Ctypes.type -> Prop where
  | wt_arg_nil : wt_arguments .Enil []
  | wt_arg_cons (a al ty tyl) : wt_cast (typeof a) ty -> wt_arguments al tyl ->
      wt_arguments (.Econs a al) (ty :: tyl)
  | wt_arg_extra (a al) : strict = false -> wt_arguments (.Econs a al) []

def subtype (t1 t2 : Ctypes.type) : Prop :=
  forall v, wt_val v t1 -> wt_val v t2

mutual
  inductive wt_rvalue (ce : composite_env) (e : typenv) : expr -> Prop where
    | wt_Eval (v ty) : wt_val v ty -> wt_rvalue ce e (.Eval v ty)
    | wt_Evalof (l) : wt_lvalue ce e l ->
        wt_rvalue ce e (.Evalof l (typeof l))
    | wt_Eaddrof (l) : wt_lvalue ce e l ->
        wt_rvalue ce e (.Eaddrof l (.Tpointer (typeof l) noattr))
    | wt_Eunop (op r ty) : wt_rvalue ce e r -> type_unop op (typeof r) = .ok ty ->
        wt_rvalue ce e (.Eunop op r ty)
    | wt_Ebinop (op r1 r2 ty) : wt_rvalue ce e r1 -> wt_rvalue ce e r2 ->
        type_binop op (typeof r1) (typeof r2) = .ok ty ->
        wt_rvalue ce e (.Ebinop op r1 r2 ty)
    | wt_Ecast (r ty) : wt_rvalue ce e r -> wt_cast (typeof r) ty ->
        wt_rvalue ce e (.Ecast r ty)
    | wt_Eseqand (r1 r2) : wt_rvalue ce e r1 -> wt_rvalue ce e r2 ->
        wt_bool (typeof r1) -> wt_bool (typeof r2) ->
        wt_rvalue ce e (.Eseqand r1 r2 (.Tint .I32 .Signed noattr))
    | wt_Eseqor (r1 r2) : wt_rvalue ce e r1 -> wt_rvalue ce e r2 ->
        wt_bool (typeof r1) -> wt_bool (typeof r2) ->
        wt_rvalue ce e (.Eseqor r1 r2 (.Tint .I32 .Signed noattr))
    | wt_Econdition (r1 r2 r3 ty) : wt_rvalue ce e r1 -> wt_rvalue ce e r2 ->
        wt_rvalue ce e r3 -> wt_bool (typeof r1) -> wt_cast (typeof r2) ty ->
        wt_cast (typeof r3) ty -> wt_rvalue ce e (.Econdition r1 r2 r3 ty)
    | wt_Esizeof (ty) : wt_rvalue ce e (.Esizeof ty size_t)
    | wt_Ealignof (ty) : wt_rvalue ce e (.Ealignof ty size_t)
    | wt_Eassign (l r) : wt_lvalue ce e l -> wt_rvalue ce e r ->
        wt_cast (typeof r) (typeof l) -> wt_rvalue ce e (.Eassign l r (typeof l))
    | wt_Eassignop (op l r ty) : wt_lvalue ce e l -> wt_rvalue ce e r ->
        type_binop op (typeof l) (typeof r) = .ok ty -> wt_cast ty (typeof l) ->
        wt_rvalue ce e (.Eassignop op l r ty (typeof l))
    | wt_Epostincr (id l ty) : wt_lvalue ce e l ->
        type_binop (match id with | .Incr => .Oadd | .Decr => .Osub)
          (typeof l) (.Tint .I32 .Signed noattr) = .ok ty ->
        wt_cast (incrdecr_type (typeof l)) (typeof l) ->
        wt_rvalue ce e (.Epostincr id l (typeof l))
    | wt_Ecomma (r1 r2) : wt_rvalue ce e r1 -> wt_rvalue ce e r2 ->
        wt_rvalue ce e (.Ecomma r1 r2 (typeof r2))
    | wt_Ecall (r1 rargs tyargs tyres cconv) : wt_rvalue ce e r1 ->
        wt_exprlist ce e rargs -> classify_fun (typeof r1) = .fun_case_f tyargs tyres cconv ->
        wt_arguments rargs tyargs -> wt_rvalue ce e (.Ecall r1 rargs tyres)
    | wt_Ebuiltin (ef tyargs rargs ty) : wt_exprlist ce e rargs ->
        wt_arguments rargs tyargs ->
        ((ty = .Tvoid /\ (ef_sig ef).sig_res = .Xvoid) \/
          (tyargs = [type_bool, ty, ty] /\
            let t := typ_of_type ty
            let x := inj_type t
            let sg : Signature := ⟨[.Xint, x, x], x, cc_default⟩
            ef = .EF_builtin "__builtin_sel" sg)) ->
        wt_rvalue ce e (.Ebuiltin ef tyargs rargs ty)
    | wt_Eparen (r tycast ty) : wt_rvalue ce e r -> wt_cast (typeof r) tycast ->
        subtype tycast ty -> wt_rvalue ce e (.Eparen r tycast ty)

  inductive wt_lvalue (ce : composite_env) (e : typenv) : expr -> Prop where
    | wt_Eloc (b ofs bf ty) : wt_lvalue ce e (.Eloc b ofs bf ty)
    | wt_Evar (x ty) : PTree.get x e = some ty -> wt_lvalue ce e (.Evar x ty)
    | wt_Ederef (r ty) : wt_rvalue ce e r -> type_deref (typeof r) = .ok ty ->
        wt_lvalue ce e (.Ederef r ty)
    | wt_Efield (r f id a co ty) : wt_rvalue ce e r ->
        (typeof r = .Tstruct id a \/ typeof r = .Tunion id a) ->
        PTree.get id ce = some co -> type_of_member a f co.co_members = .ok ty ->
        wt_lvalue ce e (.Efield r f ty)

  inductive wt_exprlist (ce : composite_env) (e : typenv) : exprlist -> Prop where
    | wt_Enil : wt_exprlist ce e .Enil
    | wt_Econs (r1 rl) : wt_rvalue ce e r1 -> wt_exprlist ce e rl ->
        wt_exprlist ce e (.Econs r1 rl)
end

def wt_expr_kind (ce : composite_env) (e : typenv) (k : kind) (a : expr) : Prop :=
  match k with | .RV => wt_rvalue ce e a | .LV => wt_lvalue ce e a

def expr_kind : expr -> kind
  | .Eloc .. | .Evar .. | .Ederef .. | .Efield .. => .LV
  | _ => .RV

def wt_expr (ce : composite_env) (e : typenv) (a : expr) : Prop :=
  match expr_kind a with | .RV => wt_rvalue ce e a | .LV => wt_lvalue ce e a

mutual
  inductive wt_stmt (ce : composite_env) (e : typenv) (rt : Ctypes.type) :
      statement -> Prop where
    | wt_Sskip : wt_stmt ce e rt .Sskip
    | wt_Sdo (r) : wt_rvalue ce e r -> wt_stmt ce e rt (.Sdo r)
    | wt_Ssequence (s1 s2) : wt_stmt ce e rt s1 -> wt_stmt ce e rt s2 ->
        wt_stmt ce e rt (.Ssequence s1 s2)
    | wt_Sifthenelse (r s1 s2) : wt_rvalue ce e r -> wt_stmt ce e rt s1 ->
        wt_stmt ce e rt s2 -> wt_bool (typeof r) ->
        wt_stmt ce e rt (.Sifthenelse r s1 s2)
    | wt_Swhile (r s) : wt_rvalue ce e r -> wt_stmt ce e rt s ->
        wt_bool (typeof r) -> wt_stmt ce e rt (.Swhile r s)
    | wt_Sdowhile (r s) : wt_rvalue ce e r -> wt_stmt ce e rt s ->
        wt_bool (typeof r) -> wt_stmt ce e rt (.Sdowhile r s)
    | wt_Sfor (s1 r s2 s3) : wt_rvalue ce e r -> wt_stmt ce e rt s1 ->
        wt_stmt ce e rt s2 -> wt_stmt ce e rt s3 -> wt_bool (typeof r) ->
        wt_stmt ce e rt (.Sfor s1 r s2 s3)
    | wt_Sbreak : wt_stmt ce e rt .Sbreak
    | wt_Scontinue : wt_stmt ce e rt .Scontinue
    | wt_Sreturn_none : wt_stmt ce e rt (.Sreturn none)
    | wt_Sreturn_some (r) : wt_rvalue ce e r -> wt_cast (typeof r) rt ->
        wt_stmt ce e rt (.Sreturn (some r))
    | wt_Sswitch (r ls sg sz a) : wt_rvalue ce e r ->
        (typeof r = .Tint sz sg a \/ typeof r = .Tlong sg a) ->
        wt_lblstmts ce e rt ls -> wt_stmt ce e rt (.Sswitch r ls)
    | wt_Slabel (lbl s) : wt_stmt ce e rt s -> wt_stmt ce e rt (.Slabel lbl s)
    | wt_Sgoto (lbl) : wt_stmt ce e rt (.Sgoto lbl)

  inductive wt_lblstmts (ce : composite_env) (e : typenv) (rt : Ctypes.type) :
      labeled_statements -> Prop where
    | wt_LSnil : wt_lblstmts ce e rt .LSnil
    | wt_LScons (case s ls) : wt_stmt ce e rt s -> wt_lblstmts ce e rt ls ->
        wt_lblstmts ce e rt (.LScons case s ls)
end

def bind_vars (e : typenv) : List (Ident × Ctypes.type) -> typenv
  | [] => e
  | (id, ty) :: l => bind_vars (PTree.set id ty e) l

inductive wt_function (ce : composite_env) (e : typenv) : Csyntax.function -> Prop where
  | wt_function_intro (f) :
      wt_stmt ce (bind_vars (bind_vars e f.fn_params) f.fn_vars)
        f.fn_return f.fn_body -> wt_function ce e f

def bind_globdef (e : typenv) :
    List (Ident × Globdef Csyntax.fundef Ctypes.type) -> typenv
  | [] => e
  | (id, .Gfun fd) :: l => bind_globdef (PTree.set id (type_of_fundef fd) e) l
  | (id, .Gvar v) :: l => bind_globdef (PTree.set id v.gvar_info e) l

inductive wt_fundef (ce : composite_env) (e : typenv) : Csyntax.fundef -> Prop where
  | wt_fundef_internal (f) : wt_function ce e f -> wt_fundef ce e (.Internal f)
  | wt_fundef_external (ef targs tres cc) :
      (ef_sig ef).sig_res = rettype_of_type tres ->
      wt_fundef ce e (.External ef targs tres cc)

inductive wt_program : Csyntax.program -> Prop where
  | wt_program_intro (p)
      (h : let e := bind_globdef (PTree.empty Ctypes.type) p.prog_defs
        forall id fd, (id, Globdef.Gfun fd) ∈ p.prog_defs ->
          wt_fundef p.prog_comp_env e fd) : wt_program p

/-! ## Type checking -/

def check_cast (t1 t2 : Ctypes.type) : Res Unit :=
  match classify_cast t1 t2 with
  | .cast_case_default => .error (msg "illegal cast")
  | _ => .ok ()

def check_bool (t : Ctypes.type) : Res Unit :=
  match classify_bool t with
  | .bool_default => .error (msg "not a boolean")
  | _ => .ok ()

def check_literal (v : Val) (t : Ctypes.type) : Res Unit :=
  match v, t with
  | .Vint _, .Tint .I32 _ _ => .ok ()
  | .Vint _, .Tpointer _ _ => .ok ()
  | .Vlong _, .Tlong _ _ => .ok ()
  | .Vsingle _, .Tfloat .F32 _ => .ok ()
  | .Vfloat _, .Tfloat .F64 _ => .ok ()
  | _, _ => .error (msg "wrong literal")

def check_arguments : exprlist -> List Ctypes.type -> Res Unit
  | .Enil, [] => .ok ()
  | .Enil, _ => .error (msg "not enough arguments")
  | _, [] => if strict then .error (msg "too many arguments") else .ok ()
  | .Econs e1 el, ty1 :: tyl => do
      let _ <- check_cast (typeof e1) ty1
      check_arguments el tyl

def check_rval : expr -> Res Unit
  | .Eloc .. | .Evar .. | .Ederef .. | .Efield .. =>
      .error (msg "not a r-value")
  | _ => .ok ()

def check_lval : expr -> Res Unit
  | .Eloc .. | .Evar .. | .Ederef .. | .Efield .. => .ok ()
  | _ => .error (msg "not a l-value")

def check_rvals : exprlist -> Res Unit
  | .Enil => .ok ()
  | .Econs e1 el => do
      let _ <- check_rval e1
      check_rvals el

/-! ### Smart constructors -/

def evar (e : typenv) (x : Ident) : Res expr :=
  match PTree.get x e with
  | some ty => .ok (.Evar x ty)
  | none => .error [.MSG "unbound variable ", .CTX x]

def ederef (r : expr) : Res expr := do
  let _ <- check_rval r
  let ty <- type_deref (typeof r)
  .ok (.Ederef r ty)

def efield (ce : composite_env) (r : expr) (f : Ident) : Res expr := do
  let _ <- check_rval r
  match typeof r with
  | .Tstruct id a | .Tunion id a =>
      match PTree.get id ce with
      | none => .error [.MSG "unbound composite ", .CTX id]
      | some co => do
          let ty <- type_of_member a f co.co_members
          .ok (.Efield r f ty)
  | _ => .error [.MSG "argument of .", .CTX f,
      .MSG " is not a struct or union"]

def econst_int (n : Int32) (sg : signedness) : expr :=
  .Eval (.Vint n) (.Tint .I32 sg noattr)

def econst_ptr_int (n : Int32) (ty : Ctypes.type) : expr :=
  .Eval (if Archi.ptr64 then .Vlong (I64.repr (I32.unsigned n)) else .Vint n)
    (.Tpointer ty noattr)

def econst_long (n : Int64) (sg : signedness) : expr :=
  .Eval (.Vlong n) (.Tlong sg noattr)

def econst_ptr_long (n : Int64) (ty : Ctypes.type) : expr :=
  .Eval (if Archi.ptr64 then .Vlong n else .Vint (I64.loword n))
    (.Tpointer ty noattr)

def econst_float (n : Float) : expr :=
  .Eval (.Vfloat n) (.Tfloat .F64 noattr)

def econst_single (n : Float32') : expr :=
  .Eval (.Vsingle n) (.Tfloat .F32 noattr)

def evalof (l : expr) : Res expr := do
  let _ <- check_lval l
  .ok (.Evalof l (typeof l))

def eaddrof (l : expr) : Res expr := do
  let _ <- check_lval l
  .ok (.Eaddrof l (.Tpointer (typeof l) noattr))

def eunop (op : unary_operation) (r : expr) : Res expr := do
  let _ <- check_rval r
  let ty <- type_unop op (typeof r)
  .ok (.Eunop op r ty)

def ebinop (op : binary_operation) (r1 r2 : expr) : Res expr := do
  let _ <- check_rval r1
  let _ <- check_rval r2
  let ty <- type_binop op (typeof r1) (typeof r2)
  .ok (.Ebinop op r1 r2 ty)

def ecast (ty : Ctypes.type) (r : expr) : Res expr := do
  let _ <- check_rval r
  let _ <- check_cast (typeof r) ty
  .ok (.Ecast r ty)

def eseqand (r1 r2 : expr) : Res expr := do
  let _ <- check_rval r1
  let _ <- check_rval r2
  let _ <- check_bool (typeof r1)
  let _ <- check_bool (typeof r2)
  .ok (.Eseqand r1 r2 type_int32s)

def eseqor (r1 r2 : expr) : Res expr := do
  let _ <- check_rval r1
  let _ <- check_rval r2
  let _ <- check_bool (typeof r1)
  let _ <- check_bool (typeof r2)
  .ok (.Eseqor r1 r2 type_int32s)

def econdition (r1 r2 r3 : expr) : Res expr := do
  let _ <- check_rval r1
  let _ <- check_rval r2
  let _ <- check_rval r3
  let _ <- check_bool (typeof r1)
  let ty <- type_conditional (typeof r2) (typeof r3)
  .ok (.Econdition r1 r2 r3 ty)

def econdition' (r1 r2 r3 : expr) (ty : Ctypes.type) : Res expr := do
  let _ <- check_rval r1
  let _ <- check_rval r2
  let _ <- check_rval r3
  let _ <- check_bool (typeof r1)
  let _ <- check_cast (typeof r2) ty
  let _ <- check_cast (typeof r3) ty
  .ok (.Econdition r1 r2 r3 ty)

def esizeof (ty : Ctypes.type) : expr := .Esizeof ty size_t

def ealignof (ty : Ctypes.type) : expr := .Ealignof ty size_t

def eassign (l r : expr) : Res expr := do
  let _ <- check_lval l
  let _ <- check_rval r
  let _ <- check_cast (typeof r) (typeof l)
  .ok (.Eassign l r (typeof l))

def eassignop (op : binary_operation) (l r : expr) : Res expr := do
  let _ <- check_lval l
  let _ <- check_rval r
  let ty <- type_binop op (typeof l) (typeof r)
  let _ <- check_cast ty (typeof l)
  .ok (.Eassignop op l r ty (typeof l))

def epostincrdecr (id : incr_or_decr) (l : expr) : Res expr := do
  let _ <- check_lval l
  let _ <- type_binop (match id with | .Incr => .Oadd | .Decr => .Osub)
    (typeof l) type_int32s
  let _ <- check_cast (incrdecr_type (typeof l)) (typeof l)
  .ok (.Epostincr id l (typeof l))

def epostincr (l : expr) : Res expr := epostincrdecr .Incr l
def epostdecr (l : expr) : Res expr := epostincrdecr .Decr l

def epreincr (l : expr) : Res expr :=
  eassignop .Oadd l (.Eval (.Vint I32.one) type_int32s)

def epredecr (l : expr) : Res expr :=
  eassignop .Osub l (.Eval (.Vint I32.one) type_int32s)

def ecomma (r1 r2 : expr) : Res expr := do
  let _ <- check_rval r1
  let _ <- check_rval r2
  .ok (.Ecomma r1 r2 (typeof r2))

def ecall (fn : expr) (args : exprlist) : Res expr := do
  let _ <- check_rval fn
  let _ <- check_rvals args
  match classify_fun (typeof fn) with
  | .fun_case_f tyargs tyres _ => do
      let _ <- check_arguments args tyargs
      .ok (.Ecall fn args tyres)
  | .fun_default => .error (msg "call: not a function")

def ebuiltin (ef : ExternalFunction) (tyargs : List Ctypes.type)
    (args : exprlist) (tyres : Ctypes.type) : Res expr := do
  let _ <- check_rvals args
  let _ <- check_arguments args tyargs
  if decide (tyres = .Tvoid) && decide ((ef_sig ef).sig_res = .Xvoid) then
    .ok (.Ebuiltin ef tyargs args tyres)
  else .error (msg "builtin: wrong type decoration")

def eselection (r1 r2 r3 : expr) : Res expr := do
  let _ <- check_rval r1
  let _ <- check_rval r2
  let _ <- check_rval r3
  let _ <- check_bool (typeof r1)
  let ty <- type_conditional (typeof r2) (typeof r3)
  .ok (Eselection r1 r2 r3 ty)

def sdo (a : expr) : Res statement := do
  let _ <- check_rval a
  .ok (.Sdo a)

def sifthenelse (a : expr) (s1 s2 : statement) : Res statement := do
  let _ <- check_rval a
  let _ <- check_bool (typeof a)
  .ok (.Sifthenelse a s1 s2)

def swhile (a : expr) (s : statement) : Res statement := do
  let _ <- check_rval a
  let _ <- check_bool (typeof a)
  .ok (.Swhile a s)

def sdowhile (a : expr) (s : statement) : Res statement := do
  let _ <- check_rval a
  let _ <- check_bool (typeof a)
  .ok (.Sdowhile a s)

def sfor (s1 : statement) (a : expr) (s2 s3 : statement) : Res statement := do
  let _ <- check_rval a
  let _ <- check_bool (typeof a)
  .ok (.Sfor s1 a s2 s3)

def sreturn (rt : Ctypes.type) (a : expr) : Res statement := do
  let _ <- check_rval a
  let _ <- check_cast (typeof a) rt
  .ok (.Sreturn (some a))

def sswitch (a : expr) (sl : labeled_statements) : Res statement := do
  let _ <- check_rval a
  match typeof a with
  | .Tint .. | .Tlong .. => .ok (.Sswitch a sl)
  | _ => .error (msg "wrong type for argument of switch")

/-! ### Rebuilding type checker -/

mutual
  def retype_expr (ce : composite_env) (e : typenv) : expr -> Res expr
    | .Eval (.Vint n) (.Tint _ sg _) => .ok (econst_int n sg)
    | .Eval (.Vint n) (.Tpointer ty _) => .ok (econst_ptr_int n ty)
    | .Eval (.Vlong n) (.Tlong sg _) => .ok (econst_long n sg)
    | .Eval (.Vfloat n) _ => .ok (econst_float n)
    | .Eval (.Vsingle n) _ => .ok (econst_single n)
    | .Eval _ _ => .error (msg "bad literal")
    | .Evar x _ => evar e x
    | .Efield r f _ => do
        let r' <- retype_expr ce e r
        efield ce r' f
    | .Evalof l _ => do
        let l' <- retype_expr ce e l
        evalof l'
    | .Ederef r _ => do
        let r' <- retype_expr ce e r
        ederef r'
    | .Eaddrof l _ => do
        let l' <- retype_expr ce e l
        eaddrof l'
    | .Eunop op r _ => do
        let r' <- retype_expr ce e r
        eunop op r'
    | .Ebinop op r1 r2 _ => do
        let r1' <- retype_expr ce e r1
        let r2' <- retype_expr ce e r2
        ebinop op r1' r2'
    | .Ecast r ty => do
        let r' <- retype_expr ce e r
        ecast ty r'
    | .Eseqand r1 r2 _ => do
        let r1' <- retype_expr ce e r1
        let r2' <- retype_expr ce e r2
        eseqand r1' r2'
    | .Eseqor r1 r2 _ => do
        let r1' <- retype_expr ce e r1
        let r2' <- retype_expr ce e r2
        eseqor r1' r2'
    | .Econdition r1 r2 r3 _ => do
        let r1' <- retype_expr ce e r1
        let r2' <- retype_expr ce e r2
        let r3' <- retype_expr ce e r3
        econdition r1' r2' r3'
    | .Esizeof ty _ => .ok (esizeof ty)
    | .Ealignof ty _ => .ok (ealignof ty)
    | .Eassign l r _ => do
        let l' <- retype_expr ce e l
        let r' <- retype_expr ce e r
        eassign l' r'
    | .Eassignop op l r _ _ => do
        let l' <- retype_expr ce e l
        let r' <- retype_expr ce e r
        eassignop op l' r'
    | .Epostincr id l _ => do
        let l' <- retype_expr ce e l
        epostincrdecr id l'
    | .Ecomma r1 r2 _ => do
        let r1' <- retype_expr ce e r1
        let r2' <- retype_expr ce e r2
        ecomma r1' r2'
    | .Ecall r1 rl _ => do
        let r1' <- retype_expr ce e r1
        let rl' <- retype_exprlist ce e rl
        ecall r1' rl'
    | .Ebuiltin ef tyargs rl tyres => do
        let rl' <- retype_exprlist ce e rl
        ebuiltin ef tyargs rl' tyres
    | .Eloc .. => .error (msg "Eloc in source")
    | .Eparen .. => .error (msg "Eparen in source")

  def retype_exprlist (ce : composite_env) (e : typenv) : exprlist -> Res exprlist
    | .Enil => .ok .Enil
    | .Econs a1 al => do
        let a1' <- retype_expr ce e a1
        let al' <- retype_exprlist ce e al
        let _ <- check_rval a1'
        .ok (.Econs a1' al')
end

mutual
  def retype_stmt (ce : composite_env) (e : typenv) (rt : Ctypes.type) :
      statement -> Res statement
    | .Sskip => .ok .Sskip
    | .Sdo a => do
        let a' <- retype_expr ce e a
        sdo a'
    | .Ssequence s1 s2 => do
        let s1' <- retype_stmt ce e rt s1
        let s2' <- retype_stmt ce e rt s2
        .ok (.Ssequence s1' s2')
    | .Sifthenelse a s1 s2 => do
        let a' <- retype_expr ce e a
        let s1' <- retype_stmt ce e rt s1
        let s2' <- retype_stmt ce e rt s2
        sifthenelse a' s1' s2'
    | .Swhile a s => do
        let a' <- retype_expr ce e a
        let s' <- retype_stmt ce e rt s
        swhile a' s'
    | .Sdowhile a s => do
        let a' <- retype_expr ce e a
        let s' <- retype_stmt ce e rt s
        sdowhile a' s'
    | .Sfor s1 a s2 s3 => do
        let a' <- retype_expr ce e a
        let s1' <- retype_stmt ce e rt s1
        let s2' <- retype_stmt ce e rt s2
        let s3' <- retype_stmt ce e rt s3
        sfor s1' a' s2' s3'
    | .Sbreak => .ok .Sbreak
    | .Scontinue => .ok .Scontinue
    | .Sreturn none => .ok (.Sreturn none)
    | .Sreturn (some a) => do
        let a' <- retype_expr ce e a
        sreturn rt a'
    | .Sswitch a sl => do
        let a' <- retype_expr ce e a
        let sl' <- retype_lblstmts ce e rt sl
        sswitch a' sl'
    | .Slabel lbl s => do
        let s' <- retype_stmt ce e rt s
        .ok (.Slabel lbl s')
    | .Sgoto lbl => .ok (.Sgoto lbl)

  def retype_lblstmts (ce : composite_env) (e : typenv) (rt : Ctypes.type) :
      labeled_statements -> Res labeled_statements
    | .LSnil => .ok .LSnil
    | .LScons case s sl => do
        let s' <- retype_stmt ce e rt s
        let sl' <- retype_lblstmts ce e rt sl
        .ok (.LScons case s' sl')
end

def retype_function (ce : composite_env) (e : typenv)
    (f : Csyntax.function) : Res Csyntax.function := do
  let e := bind_vars (bind_vars e f.fn_params) f.fn_vars
  let s <- retype_stmt ce e f.fn_return f.fn_body
  .ok { fn_return := f.fn_return
        fn_callconv := f.fn_callconv
        fn_params := f.fn_params
        fn_vars := f.fn_vars
        fn_body := s }

def retype_fundef (ce : composite_env) (e : typenv) :
    Csyntax.fundef -> Res Csyntax.fundef
  | .Internal f => do
      let f' <- retype_function ce e f
      .ok (.Internal f')
  | fd@(.External ef _ tres _) =>
      if (ef_sig ef).sig_res = rettype_of_type tres then .ok fd
      else Res.assertionFailed

def typecheck_program (p : Csyntax.program) : Res Csyntax.program := do
  let e := bind_globdef (PTree.empty Ctypes.type) p.prog_defs
  let ce := p.prog_comp_env
  let tp <- transform_partial_program (retype_fundef ce e)
    (Ctypes.program_of_program p)
  .ok { prog_defs := tp.prog_defs
        prog_public := p.prog_public
        prog_main := p.prog_main
        prog_types := p.prog_types
        prog_comp_env := ce
        prog_comp_env_eq := p.prog_comp_env_eq }

/-! ## Soundness of the smart constructors -/

theorem check_cast_sound {t1 t2 : Ctypes.type} {x : Unit}
    (h : check_cast t1 t2 = .ok x) : wt_cast t1 t2 := by
  cases hc : classify_cast t1 t2 <;>
    simp [check_cast, hc, wt_cast] at h ⊢

theorem check_bool_sound {t : Ctypes.type} {x : Unit}
    (h : check_bool t = .ok x) : wt_bool t := by
  cases hc : classify_bool t <;>
    simp [check_bool, hc, wt_bool] at h ⊢

theorem check_arguments_sound (el : exprlist) (tl : List Ctypes.type) (x : Unit)
    (h : check_arguments el tl = .ok x) : wt_arguments el tl := by
  cases el with
  | Enil =>
      cases tl with
      | nil => exact .wt_arg_nil
      | cons ty tys => simp [check_arguments] at h
  | Econs a al =>
      cases tl with
      | nil => exact .wt_arg_extra a al rfl
      | cons ty tys =>
          simp only [check_arguments] at h
          obtain ⟨u, hcast, hrest⟩ := Res.bind_inversion h
          exact .wt_arg_cons a al ty tys (check_cast_sound hcast)
            (check_arguments_sound al tys u hrest)
termination_by sizeOf el
decreasing_by subst_vars; simp_wf; omega

theorem check_rval_sound {a : expr} {x : Unit}
    (h : check_rval a = .ok x) : expr_kind a = .RV := by
  cases a <;> simp [check_rval, expr_kind] at h ⊢

theorem check_lval_sound {a : expr} {x : Unit}
    (h : check_lval a = .ok x) : expr_kind a = .LV := by
  cases a <;> simp [check_lval, expr_kind] at h ⊢

private def arithmetic_type : Ctypes.type -> Prop
  | .Tint .. | .Tlong .. | .Tfloat .. => True
  | _ => False

private theorem arithmetic_cast {t1 t2 : Ctypes.type}
    (h1 : arithmetic_type t1) (h2 : arithmetic_type t2) : wt_cast t1 t2 := by
  cases t1 <;> cases t2 <;> simp [arithmetic_type] at h1 h2
  all_goals try cases ‹intsize›
  all_goals try cases ‹intsize›
  all_goals try cases ‹floatsize›
  all_goals try cases ‹floatsize›
  all_goals simp [wt_cast, classify_cast, Archi.ptr64]

private theorem classify_binarith_arithmetic {t1 t2 : Ctypes.type}
    (h : classify_binarith t1 t2 ≠ .bin_default) :
    arithmetic_type t1 /\ arithmetic_type t2 := by
  cases t1 <;> cases t2 <;>
    simp [classify_binarith, arithmetic_type] at h ⊢

theorem binarith_type_cast {t1 t2 : Ctypes.type} {m : String} {t : Ctypes.type}
    (h : binarith_type t1 t2 m = .ok t) : wt_cast t1 t /\ wt_cast t2 t := by
  have hc : classify_binarith t1 t2 ≠ .bin_default := by
    intro heq
    simp [binarith_type, heq] at h
  obtain ⟨ha1, ha2⟩ := classify_binarith_arithmetic hc
  have hat : arithmetic_type t := by
    cases hcase : classify_binarith t1 t2 <;>
      simp [binarith_type, hcase] at h
    all_goals subst t <;> simp [arithmetic_type]
  exact ⟨arithmetic_cast ha1 hat, arithmetic_cast ha2 hat⟩

theorem typeconv_cast {t1 t2 : Ctypes.type}
    (h : wt_cast (typeconv t1) t2) : wt_cast t1 t2 := by
  unfold wt_cast at h ⊢
  cases t1 <;> cases t2
  all_goals try cases ‹intsize›
  all_goals try cases ‹intsize›
  all_goals try cases ‹floatsize›
  all_goals try cases ‹floatsize›
  all_goals simp [typeconv, type_int32s, remove_attributes, change_attributes,
    classify_cast, Archi.ptr64] at h ⊢

theorem wt_bool_cast {ty : Ctypes.type} (h : wt_bool ty) :
    wt_cast ty type_bool := by
  apply typeconv_cast
  unfold wt_bool at h
  unfold wt_cast
  cases hc : typeconv ty
  all_goals try cases ‹floatsize›
  all_goals simp [classify_bool, hc, type_bool, classify_cast,
    Archi.ptr64] at h ⊢

theorem wt_cast_int (i1 : intsize) (s1 : signedness) (a1 : attr)
    (i2 : intsize) (s2 : signedness) (a2 : attr) :
    wt_cast (.Tint i1 s1 a1) (.Tint i2 s2 a2) := by
  cases i2 <;> simp [wt_cast, classify_cast, Archi.ptr64]

theorem type_combine_cast {t1 t2 t : Ctypes.type}
    (h : type_combine t1 t2 = .ok t)
    (h1 : (fun ty : Ctypes.type =>
      match ty with | .Tarray .. | .Tfunction .. => False | _ => True) t1)
    (h2 : (fun ty : Ctypes.type =>
      match ty with | .Tarray .. | .Tfunction .. => False | _ => True) t2) :
    wt_cast t1 t /\ wt_cast t2 t := by
  cases t1 with
  | Tvoid =>
      cases t2 <;> simp [type_combine] at h
      subst t
      exact ⟨by simp [wt_cast, classify_cast], by simp [wt_cast, classify_cast]⟩
  | Tint sz1 sg1 a1 =>
      cases t2 with
      | Tint sz2 sg2 a2 =>
          simp only [type_combine] at h
          split at h
          · cases h
            exact ⟨wt_cast_int sz1 sg1 a1 sz1 sg1 (attr_combine a1 a2),
              wt_cast_int sz2 sg2 a2 sz1 sg1 (attr_combine a1 a2)⟩
          · contradiction
      | _ => simp [type_combine] at h
  | Tlong sg1 a1 =>
      cases t2 with
      | Tlong sg2 a2 =>
          simp only [type_combine] at h
          split at h
          · cases h
            constructor <;> simp [wt_cast, classify_cast, Archi.ptr64]
          · contradiction
      | _ => simp [type_combine] at h
  | Tfloat sz1 a1 =>
      cases t2 with
      | Tfloat sz2 a2 =>
          simp only [type_combine] at h
          split at h
          · cases h
            subst sz2
            cases sz1 <;> constructor <;> simp [wt_cast, classify_cast]
          · contradiction
      | _ => simp [type_combine] at h
  | Tpointer elem1 a1 =>
      cases t2 with
      | Tpointer elem2 a2 =>
          simp only [type_combine] at h
          obtain ⟨elem, helem, hout⟩ := Res.bind_inversion h
          cases hout
          constructor <;> simp [wt_cast, classify_cast]
      | _ => simp [type_combine] at h
  | Tarray => contradiction
  | Tfunction => contradiction
  | Tstruct id1 a1 =>
      cases t2 with
      | Tstruct id2 a2 =>
          simp only [type_combine] at h
          split at h
          · cases h
            constructor <;> simp [wt_cast, classify_cast]
          · contradiction
      | _ => simp [type_combine] at h
  | Tunion id1 a1 =>
      cases t2 with
      | Tunion id2 a2 =>
          simp only [type_combine] at h
          split at h
          · cases h
            constructor <;> simp [wt_cast, classify_cast]
          · contradiction
      | _ => simp [type_combine] at h

private theorem converted_scalar_to_pointer {src converted elt : Ctypes.type}
    (hc : typeconv src = converted)
    (hs : match converted with | .Tint .. | .Tpointer .. => True | _ => False) :
    wt_cast src (.Tpointer elt noattr) := by
  apply typeconv_cast
  rw [hc]
  cases converted <;> simp [wt_cast, classify_cast, Archi.ptr64] at hs ⊢

theorem type_conditional_cast {t1 t2 t : Ctypes.type}
    (h : type_conditional t1 t2 = .ok t) : wt_cast t1 t /\ wt_cast t2 t := by
  have hshape (x : Ctypes.type) :
      match typeconv x with | .Tarray .. | .Tfunction .. => False | _ => True := by
    cases x
    case Tint sz sg a => cases sz <;> simp [typeconv, type_int32s,
      remove_attributes, change_attributes]
    all_goals simp [typeconv, remove_attributes, change_attributes]
  have hfallback (hc : type_combine (typeconv t1) (typeconv t2) = .ok t) :
      wt_cast t1 t /\ wt_cast t2 t := by
    obtain ⟨h1, h2⟩ := @type_combine_cast (typeconv t1) (typeconv t2) t
      hc (hshape t1) (hshape t2)
    exact ⟨typeconv_cast h1, typeconv_cast h2⟩
  cases tc1 : typeconv t1 <;> cases tc2 : typeconv t2 <;>
    simp only [type_conditional, tc1, tc2] at h
  all_goals try exact binarith_type_cast h
  all_goals try { apply hfallback; simpa only [tc1, tc2] using h }
  all_goals simp at h
  all_goals subst t
  all_goals exact ⟨converted_scalar_to_pointer tc1 (by simp),
    converted_scalar_to_pointer tc2 (by simp)⟩

section SoundnessConstructors

variable (ce : composite_env) (e : typenv) (rt : Ctypes.type)

theorem check_rval_wt {a : expr} {x : Unit} (hwa : wt_expr ce e a)
    (hc : check_rval a = .ok x) : wt_rvalue ce e a := by
  unfold wt_expr at hwa
  rw [check_rval_sound hc] at hwa
  exact hwa

theorem check_lval_wt {a : expr} {x : Unit} (hwa : wt_expr ce e a)
    (hc : check_lval a = .ok x) : wt_lvalue ce e a := by
  unfold wt_expr at hwa
  rw [check_lval_sound hc] at hwa
  exact hwa

theorem evar_sound {x : Ident} {a : expr} (h : evar e x = .ok a) :
    wt_expr ce e a := by
  unfold evar at h
  cases hg : PTree.get x e with
  | none => simp [hg] at h
  | some ty =>
      simp [hg] at h
      subst a
      exact wt_lvalue.wt_Evar x ty hg

theorem ederef_sound {r a : expr} (h : ederef r = .ok a)
    (hwr : wt_expr ce e r) : wt_expr ce e a := by
  obtain ⟨u, hrval, h⟩ := Res.bind_inversion h
  obtain ⟨ty, hty, hout⟩ := Res.bind_inversion h
  cases hout
  exact wt_lvalue.wt_Ederef r ty (check_rval_wt ce e hwr hrval) hty

theorem efield_sound {r : expr} {f : Ident} {a : expr}
    (h : efield ce r f = .ok a) (hwr : wt_expr ce e r) : wt_expr ce e a := by
  unfold efield at h
  obtain ⟨u, hrval, h⟩ := Res.bind_inversion h
  have hrr := check_rval_wt ce e hwr hrval
  cases hty : typeof r with
  | Tstruct id attr | Tunion id attr =>
      cases hce : PTree.get id ce with
      | none => simp [hty, hce] at h
      | some co =>
          simp only [hty, hce] at h
          obtain ⟨ty, hmember, hout⟩ := Res.bind_inversion h
          cases hout
          apply wt_lvalue.wt_Efield r f id attr co ty hrr
          · first | exact Or.inl hty | exact Or.inr hty
          · exact hce
          · exact hmember
  | _ => simp [hty] at h

theorem econst_int_sound (n : Int32) (sg : signedness) :
    wt_expr ce e (econst_int n sg) := by
  exact wt_rvalue.wt_Eval _ _ (.wt_val_int n .I32 sg noattr trivial)

theorem econst_ptr_int_sound (n : Int32) (ty : Ctypes.type) :
    wt_expr ce e (econst_ptr_int n ty) := by
  simp only [econst_ptr_int, Archi.ptr64, ↓reduceIte]
  exact wt_rvalue.wt_Eval _ _ (.wt_val_long_pointer _ _ _ rfl)

theorem econst_long_sound (n : Int64) (sg : signedness) :
    wt_expr ce e (econst_long n sg) := by
  exact wt_rvalue.wt_Eval _ _ (.wt_val_long n sg noattr)

theorem econst_ptr_long_sound (n : Int64) (ty : Ctypes.type) :
    wt_expr ce e (econst_ptr_long n ty) := by
  simp only [econst_ptr_long, Archi.ptr64, ↓reduceIte]
  exact wt_rvalue.wt_Eval _ _ (.wt_val_long_pointer _ _ _ rfl)

theorem econst_float_sound (n : Float) : wt_expr ce e (econst_float n) := by
  exact wt_rvalue.wt_Eval _ _ (.wt_val_float n noattr)

theorem econst_single_sound (n : Float32') : wt_expr ce e (econst_single n) := by
  exact wt_rvalue.wt_Eval _ _ (.wt_val_single n noattr)

theorem evalof_sound {l a : expr} (h : evalof l = .ok a)
    (hwl : wt_expr ce e l) : wt_expr ce e a := by
  obtain ⟨u, hlval, hout⟩ := Res.bind_inversion h
  cases hout
  exact wt_rvalue.wt_Evalof l (check_lval_wt ce e hwl hlval)

theorem eaddrof_sound {l a : expr} (h : eaddrof l = .ok a)
    (hwl : wt_expr ce e l) : wt_expr ce e a := by
  obtain ⟨u, hlval, hout⟩ := Res.bind_inversion h
  cases hout
  exact wt_rvalue.wt_Eaddrof l (check_lval_wt ce e hwl hlval)

theorem eunop_sound {op : unary_operation} {r a : expr}
    (h : eunop op r = .ok a) (hwr : wt_expr ce e r) : wt_expr ce e a := by
  obtain ⟨u, hrval, h⟩ := Res.bind_inversion h
  obtain ⟨ty, hty, hout⟩ := Res.bind_inversion h
  cases hout
  exact wt_rvalue.wt_Eunop op r ty (check_rval_wt ce e hwr hrval) hty

theorem ebinop_sound {op : binary_operation} {r1 r2 a : expr}
    (h : ebinop op r1 r2 = .ok a) (hw1 : wt_expr ce e r1)
    (hw2 : wt_expr ce e r2) : wt_expr ce e a := by
  obtain ⟨u1, hrval1, h⟩ := Res.bind_inversion h
  obtain ⟨u2, hrval2, h⟩ := Res.bind_inversion h
  obtain ⟨ty, hty, hout⟩ := Res.bind_inversion h
  cases hout
  exact wt_rvalue.wt_Ebinop op r1 r2 ty
    (check_rval_wt ce e hw1 hrval1) (check_rval_wt ce e hw2 hrval2) hty

theorem ecast_sound {ty : Ctypes.type} {r a : expr}
    (h : ecast ty r = .ok a) (hwr : wt_expr ce e r) : wt_expr ce e a := by
  obtain ⟨u1, hrval, h⟩ := Res.bind_inversion h
  obtain ⟨u2, hcast, hout⟩ := Res.bind_inversion h
  cases hout
  exact wt_rvalue.wt_Ecast r ty (check_rval_wt ce e hwr hrval)
    (check_cast_sound hcast)

theorem eseqand_sound {r1 r2 a : expr} (h : eseqand r1 r2 = .ok a)
    (hw1 : wt_expr ce e r1) (hw2 : wt_expr ce e r2) : wt_expr ce e a := by
  obtain ⟨u1, hr1, h⟩ := Res.bind_inversion h
  obtain ⟨u2, hr2, h⟩ := Res.bind_inversion h
  obtain ⟨u3, hb1, h⟩ := Res.bind_inversion h
  obtain ⟨u4, hb2, hout⟩ := Res.bind_inversion h
  cases hout
  exact wt_rvalue.wt_Eseqand r1 r2 (check_rval_wt ce e hw1 hr1)
    (check_rval_wt ce e hw2 hr2) (check_bool_sound hb1) (check_bool_sound hb2)

theorem eseqor_sound {r1 r2 a : expr} (h : eseqor r1 r2 = .ok a)
    (hw1 : wt_expr ce e r1) (hw2 : wt_expr ce e r2) : wt_expr ce e a := by
  obtain ⟨u1, hr1, h⟩ := Res.bind_inversion h
  obtain ⟨u2, hr2, h⟩ := Res.bind_inversion h
  obtain ⟨u3, hb1, h⟩ := Res.bind_inversion h
  obtain ⟨u4, hb2, hout⟩ := Res.bind_inversion h
  cases hout
  exact wt_rvalue.wt_Eseqor r1 r2 (check_rval_wt ce e hw1 hr1)
    (check_rval_wt ce e hw2 hr2) (check_bool_sound hb1) (check_bool_sound hb2)

theorem econdition_sound {r1 r2 r3 a : expr}
    (h : econdition r1 r2 r3 = .ok a) (hw1 : wt_expr ce e r1)
    (hw2 : wt_expr ce e r2) (hw3 : wt_expr ce e r3) : wt_expr ce e a := by
  obtain ⟨u1, hr1, h⟩ := Res.bind_inversion h
  obtain ⟨u2, hr2, h⟩ := Res.bind_inversion h
  obtain ⟨u3, hr3, h⟩ := Res.bind_inversion h
  obtain ⟨u4, hb1, h⟩ := Res.bind_inversion h
  obtain ⟨ty, hty, hout⟩ := Res.bind_inversion h
  cases hout
  obtain ⟨hc2, hc3⟩ := type_conditional_cast hty
  exact wt_rvalue.wt_Econdition r1 r2 r3 ty
    (check_rval_wt ce e hw1 hr1) (check_rval_wt ce e hw2 hr2)
    (check_rval_wt ce e hw3 hr3) (check_bool_sound hb1) hc2 hc3

theorem econdition'_sound {r1 r2 r3 a : expr} {ty : Ctypes.type}
    (h : econdition' r1 r2 r3 ty = .ok a) (hw1 : wt_expr ce e r1)
    (hw2 : wt_expr ce e r2) (hw3 : wt_expr ce e r3) : wt_expr ce e a := by
  obtain ⟨u1, hr1, h⟩ := Res.bind_inversion h
  obtain ⟨u2, hr2, h⟩ := Res.bind_inversion h
  obtain ⟨u3, hr3, h⟩ := Res.bind_inversion h
  obtain ⟨u4, hb1, h⟩ := Res.bind_inversion h
  obtain ⟨u5, hc2, h⟩ := Res.bind_inversion h
  obtain ⟨u6, hc3, hout⟩ := Res.bind_inversion h
  cases hout
  exact wt_rvalue.wt_Econdition r1 r2 r3 ty
    (check_rval_wt ce e hw1 hr1) (check_rval_wt ce e hw2 hr2)
    (check_rval_wt ce e hw3 hr3) (check_bool_sound hb1)
    (check_cast_sound hc2) (check_cast_sound hc3)

theorem esizeof_sound (ty : Ctypes.type) : wt_expr ce e (esizeof ty) :=
  wt_rvalue.wt_Esizeof ty

theorem ealignof_sound (ty : Ctypes.type) : wt_expr ce e (ealignof ty) :=
  wt_rvalue.wt_Ealignof ty

theorem eassign_sound {l r a : expr} (h : eassign l r = .ok a)
    (hwl : wt_expr ce e l) (hwr : wt_expr ce e r) : wt_expr ce e a := by
  obtain ⟨u1, hl, h⟩ := Res.bind_inversion h
  obtain ⟨u2, hr, h⟩ := Res.bind_inversion h
  obtain ⟨u3, hc, hout⟩ := Res.bind_inversion h
  cases hout
  exact wt_rvalue.wt_Eassign l r (check_lval_wt ce e hwl hl)
    (check_rval_wt ce e hwr hr) (check_cast_sound hc)

theorem eassignop_sound {op : binary_operation} {l r a : expr}
    (h : eassignop op l r = .ok a) (hwl : wt_expr ce e l)
    (hwr : wt_expr ce e r) : wt_expr ce e a := by
  obtain ⟨u1, hl, h⟩ := Res.bind_inversion h
  obtain ⟨u2, hr, h⟩ := Res.bind_inversion h
  obtain ⟨ty, hty, h⟩ := Res.bind_inversion h
  obtain ⟨u3, hc, hout⟩ := Res.bind_inversion h
  cases hout
  exact wt_rvalue.wt_Eassignop op l r ty (check_lval_wt ce e hwl hl)
    (check_rval_wt ce e hwr hr) hty (check_cast_sound hc)

theorem epostincrdecr_sound {id : incr_or_decr} {l a : expr}
    (h : epostincrdecr id l = .ok a) (hwl : wt_expr ce e l) : wt_expr ce e a := by
  obtain ⟨u1, hl, h⟩ := Res.bind_inversion h
  obtain ⟨ty, hty, h⟩ := Res.bind_inversion h
  obtain ⟨u2, hc, hout⟩ := Res.bind_inversion h
  cases hout
  exact wt_rvalue.wt_Epostincr id l ty (check_lval_wt ce e hwl hl) hty
    (check_cast_sound hc)

theorem ecomma_sound {r1 r2 a : expr} (h : ecomma r1 r2 = .ok a)
    (hw1 : wt_expr ce e r1) (hw2 : wt_expr ce e r2) : wt_expr ce e a := by
  obtain ⟨u1, hr1, h⟩ := Res.bind_inversion h
  obtain ⟨u2, hr2, hout⟩ := Res.bind_inversion h
  cases hout
  exact wt_rvalue.wt_Ecomma r1 r2 (check_rval_wt ce e hw1 hr1)
    (check_rval_wt ce e hw2 hr2)

theorem ecall_sound {fn : expr} {args : exprlist} {a : expr}
    (h : ecall fn args = .ok a) (hwfn : wt_expr ce e fn)
    (hwargs : wt_exprlist ce e args) : wt_expr ce e a := by
  obtain ⟨u1, hfn, h⟩ := Res.bind_inversion h
  obtain ⟨u2, hargs, h⟩ := Res.bind_inversion h
  cases hcf : classify_fun (typeof fn) with
  | fun_default => simp [hcf] at h
  | fun_case_f tyargs tyres cc =>
      simp only [hcf] at h
      obtain ⟨u3, hcheck, hout⟩ := Res.bind_inversion h
      cases hout
      exact wt_rvalue.wt_Ecall fn args tyargs tyres cc
        (check_rval_wt ce e hwfn hfn) hwargs hcf
        (check_arguments_sound args tyargs u3 hcheck)

theorem ebuiltin_sound {ef : ExternalFunction} {tyargs : List Ctypes.type}
    {args : exprlist} {tyres : Ctypes.type} {a : expr}
    (h : ebuiltin ef tyargs args tyres = .ok a)
    (hwargs : wt_exprlist ce e args) : wt_expr ce e a := by
  obtain ⟨u1, hrvals, h⟩ := Res.bind_inversion h
  obtain ⟨u2, hargs, h⟩ := Res.bind_inversion h
  split at h
  next hy =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
    obtain ⟨hty, hres⟩ := hy
    cases h
    exact wt_rvalue.wt_Ebuiltin ef tyargs args tyres hwargs
      (check_arguments_sound args tyargs u2 hargs) (Or.inl ⟨hty, hres⟩)
  next hn => simp at h

theorem eselection_sound {r1 r2 r3 a : expr}
    (h : eselection r1 r2 r3 = .ok a) (hw1 : wt_expr ce e r1)
    (hw2 : wt_expr ce e r2) (hw3 : wt_expr ce e r3) : wt_expr ce e a := by
  obtain ⟨u1, hr1, h⟩ := Res.bind_inversion h
  obtain ⟨u2, hr2, h⟩ := Res.bind_inversion h
  obtain ⟨u3, hr3, h⟩ := Res.bind_inversion h
  obtain ⟨u4, hb1, h⟩ := Res.bind_inversion h
  obtain ⟨ty, hty, hout⟩ := Res.bind_inversion h
  cases hout
  obtain ⟨hc2, hc3⟩ := type_conditional_cast hty
  have wr1 := check_rval_wt ce e hw1 hr1
  have wr2 := check_rval_wt ce e hw2 hr2
  have wr3 := check_rval_wt ce e hw3 hr3
  unfold Eselection
  apply wt_rvalue.wt_Ebuiltin
  · exact .wt_Econs r1 _ wr1 (.wt_Econs r2 _ wr2 (.wt_Econs r3 _ wr3 .wt_Enil))
  · exact .wt_arg_cons r1 _ type_bool _ (wt_bool_cast (check_bool_sound hb1))
      (.wt_arg_cons r2 _ ty _ hc2 (.wt_arg_cons r3 _ ty [] hc3 .wt_arg_nil))
  · exact Or.inr ⟨rfl, rfl⟩

theorem sdo_sound {a : expr} {s : statement} (h : sdo a = .ok s)
    (hwa : wt_expr ce e a) : wt_stmt ce e rt s := by
  obtain ⟨u, hr, hout⟩ := Res.bind_inversion h
  cases hout
  exact .wt_Sdo a (check_rval_wt ce e hwa hr)

theorem sifthenelse_sound {a : expr} {s1 s2 s : statement}
    (h : sifthenelse a s1 s2 = .ok s) (hwa : wt_expr ce e a)
    (hw1 : wt_stmt ce e rt s1) (hw2 : wt_stmt ce e rt s2) : wt_stmt ce e rt s := by
  obtain ⟨u1, hr, h⟩ := Res.bind_inversion h
  obtain ⟨u2, hb, hout⟩ := Res.bind_inversion h
  cases hout
  exact .wt_Sifthenelse a s1 s2 (check_rval_wt ce e hwa hr) hw1 hw2
    (check_bool_sound hb)

theorem swhile_sound {a : expr} {s1 s : statement}
    (h : swhile a s1 = .ok s) (hwa : wt_expr ce e a)
    (hws : wt_stmt ce e rt s1) : wt_stmt ce e rt s := by
  obtain ⟨u1, hr, h⟩ := Res.bind_inversion h
  obtain ⟨u2, hb, hout⟩ := Res.bind_inversion h
  cases hout
  exact .wt_Swhile a s1 (check_rval_wt ce e hwa hr) hws (check_bool_sound hb)

theorem sdowhile_sound {a : expr} {s1 s : statement}
    (h : sdowhile a s1 = .ok s) (hwa : wt_expr ce e a)
    (hws : wt_stmt ce e rt s1) : wt_stmt ce e rt s := by
  obtain ⟨u1, hr, h⟩ := Res.bind_inversion h
  obtain ⟨u2, hb, hout⟩ := Res.bind_inversion h
  cases hout
  exact .wt_Sdowhile a s1 (check_rval_wt ce e hwa hr) hws (check_bool_sound hb)

theorem sfor_sound {s1 : statement} {a : expr} {s2 s3 s : statement}
    (h : sfor s1 a s2 s3 = .ok s) (hw1 : wt_stmt ce e rt s1)
    (hwa : wt_expr ce e a) (hw2 : wt_stmt ce e rt s2)
    (hw3 : wt_stmt ce e rt s3) : wt_stmt ce e rt s := by
  obtain ⟨u1, hr, h⟩ := Res.bind_inversion h
  obtain ⟨u2, hb, hout⟩ := Res.bind_inversion h
  cases hout
  exact .wt_Sfor s1 a s2 s3 (check_rval_wt ce e hwa hr) hw1 hw2 hw3
    (check_bool_sound hb)

theorem sreturn_sound {a : expr} {s : statement} (h : sreturn rt a = .ok s)
    (hwa : wt_expr ce e a) : wt_stmt ce e rt s := by
  obtain ⟨u1, hr, h⟩ := Res.bind_inversion h
  obtain ⟨u2, hc, hout⟩ := Res.bind_inversion h
  cases hout
  exact .wt_Sreturn_some a (check_rval_wt ce e hwa hr) (check_cast_sound hc)

theorem sswitch_sound {a : expr} {sl : labeled_statements} {s : statement}
    (h : sswitch a sl = .ok s) (hwa : wt_expr ce e a)
    (hwsl : wt_lblstmts ce e rt sl) : wt_stmt ce e rt s := by
  obtain ⟨u, hr, h⟩ := Res.bind_inversion h
  have hwr := check_rval_wt ce e hwa hr
  cases hty : typeof a with
  | Tint sz sg attr =>
      simp [hty] at h
      subst s
      exact .wt_Sswitch a sl sg sz attr hwr (Or.inl hty) hwsl
  | Tlong sg attr =>
      simp [hty] at h
      subst s
      exact .wt_Sswitch a sl sg .I32 attr hwr (Or.inr hty) hwsl
  | _ => simp [hty] at h

end SoundnessConstructors

mutual
  theorem retype_expr_sound (ce : composite_env) (e : typenv) (a a' : expr)
      (h : retype_expr ce e a = .ok a') : wt_expr ce e a' := by
    cases a with
    | Eval v ty =>
        cases v with
        | Vundef => simp [retype_expr] at h
        | Vint n =>
            cases ty <;> simp [retype_expr] at h
            next sz sg attr =>
              subst a'
              exact econst_int_sound ce e n sg
            next elt attr =>
              subst a'
              exact econst_ptr_int_sound ce e n elt
        | Vlong n =>
            cases ty <;> simp [retype_expr] at h
            next sg attr =>
              subst a'
              exact econst_long_sound ce e n sg
        | Vfloat n =>
            simp [retype_expr] at h
            subst a'
            exact econst_float_sound ce e n
        | Vsingle n =>
            simp [retype_expr] at h
            subst a'
            exact econst_single_sound ce e n
        | Vptr b ofs => simp [retype_expr] at h
    | Evar x ty => exact evar_sound ce e h
    | Efield r f ty =>
        obtain ⟨r', hr, hout⟩ := Res.bind_inversion h
        exact efield_sound ce e hout (retype_expr_sound ce e r r' hr)
    | Evalof l ty =>
        obtain ⟨l', hl, hout⟩ := Res.bind_inversion h
        exact evalof_sound ce e hout (retype_expr_sound ce e l l' hl)
    | Ederef r ty =>
        obtain ⟨r', hr, hout⟩ := Res.bind_inversion h
        exact ederef_sound ce e hout (retype_expr_sound ce e r r' hr)
    | Eaddrof l ty =>
        obtain ⟨l', hl, hout⟩ := Res.bind_inversion h
        exact eaddrof_sound ce e hout (retype_expr_sound ce e l l' hl)
    | Eunop op r ty =>
        obtain ⟨r', hr, hout⟩ := Res.bind_inversion h
        exact eunop_sound ce e hout (retype_expr_sound ce e r r' hr)
    | Ebinop op r1 r2 ty =>
        obtain ⟨r1', hr1, h⟩ := Res.bind_inversion h
        obtain ⟨r2', hr2, hout⟩ := Res.bind_inversion h
        exact ebinop_sound ce e hout (retype_expr_sound ce e r1 r1' hr1)
          (retype_expr_sound ce e r2 r2' hr2)
    | Ecast r ty =>
        obtain ⟨r', hr, hout⟩ := Res.bind_inversion h
        exact ecast_sound ce e hout (retype_expr_sound ce e r r' hr)
    | Eseqand r1 r2 ty =>
        obtain ⟨r1', hr1, h⟩ := Res.bind_inversion h
        obtain ⟨r2', hr2, hout⟩ := Res.bind_inversion h
        exact eseqand_sound ce e hout (retype_expr_sound ce e r1 r1' hr1)
          (retype_expr_sound ce e r2 r2' hr2)
    | Eseqor r1 r2 ty =>
        obtain ⟨r1', hr1, h⟩ := Res.bind_inversion h
        obtain ⟨r2', hr2, hout⟩ := Res.bind_inversion h
        exact eseqor_sound ce e hout (retype_expr_sound ce e r1 r1' hr1)
          (retype_expr_sound ce e r2 r2' hr2)
    | Econdition r1 r2 r3 ty =>
        obtain ⟨r1', hr1, h⟩ := Res.bind_inversion h
        obtain ⟨r2', hr2, h⟩ := Res.bind_inversion h
        obtain ⟨r3', hr3, hout⟩ := Res.bind_inversion h
        exact econdition_sound ce e hout (retype_expr_sound ce e r1 r1' hr1)
          (retype_expr_sound ce e r2 r2' hr2)
          (retype_expr_sound ce e r3 r3' hr3)
    | Esizeof ty tyann =>
        simp [retype_expr] at h
        subst a'
        exact esizeof_sound ce e ty
    | Ealignof ty tyann =>
        simp [retype_expr] at h
        subst a'
        exact ealignof_sound ce e ty
    | Eassign l r ty =>
        obtain ⟨l', hl, h⟩ := Res.bind_inversion h
        obtain ⟨r', hr, hout⟩ := Res.bind_inversion h
        exact eassign_sound ce e hout (retype_expr_sound ce e l l' hl)
          (retype_expr_sound ce e r r' hr)
    | Eassignop op l r tyres ty =>
        obtain ⟨l', hl, h⟩ := Res.bind_inversion h
        obtain ⟨r', hr, hout⟩ := Res.bind_inversion h
        exact eassignop_sound ce e hout (retype_expr_sound ce e l l' hl)
          (retype_expr_sound ce e r r' hr)
    | Epostincr id l ty =>
        obtain ⟨l', hl, hout⟩ := Res.bind_inversion h
        exact epostincrdecr_sound ce e hout (retype_expr_sound ce e l l' hl)
    | Ecomma r1 r2 ty =>
        obtain ⟨r1', hr1, h⟩ := Res.bind_inversion h
        obtain ⟨r2', hr2, hout⟩ := Res.bind_inversion h
        exact ecomma_sound ce e hout (retype_expr_sound ce e r1 r1' hr1)
          (retype_expr_sound ce e r2 r2' hr2)
    | Ecall fn args ty =>
        obtain ⟨fn', hfn, h⟩ := Res.bind_inversion h
        obtain ⟨args', hargs, hout⟩ := Res.bind_inversion h
        exact ecall_sound ce e hout (retype_expr_sound ce e fn fn' hfn)
          (retype_exprlist_sound ce e args args' hargs)
    | Ebuiltin ef tyargs args tyres =>
        obtain ⟨args', hargs, hout⟩ := Res.bind_inversion h
        exact ebuiltin_sound ce e hout (retype_exprlist_sound ce e args args' hargs)
    | Eloc b ofs bf ty => simp [retype_expr] at h
    | Eparen r tycast ty => simp [retype_expr] at h
  termination_by sizeOf a
  decreasing_by all_goals subst_vars <;> simp_wf <;> omega

  theorem retype_exprlist_sound (ce : composite_env) (e : typenv)
      (al al' : exprlist) (h : retype_exprlist ce e al = .ok al') :
      wt_exprlist ce e al' := by
    cases al with
    | Enil =>
        simp [retype_exprlist] at h
        subst al'
        exact .wt_Enil
    | Econs a tail =>
        obtain ⟨a', ha, h⟩ := Res.bind_inversion h
        obtain ⟨tail', htail, h⟩ := Res.bind_inversion h
        obtain ⟨u, hrval, hout⟩ := Res.bind_inversion h
        cases hout
        exact .wt_Econs a' tail'
          (check_rval_wt ce e (retype_expr_sound ce e a a' ha) hrval)
          (retype_exprlist_sound ce e tail tail' htail)
  termination_by sizeOf al
  decreasing_by all_goals subst_vars <;> simp_wf <;> omega
end

mutual
  theorem retype_stmt_sound (ce : composite_env) (e : typenv) (rt : Ctypes.type)
      (s s' : statement) (h : retype_stmt ce e rt s = .ok s') :
      wt_stmt ce e rt s' := by
    cases s with
    | Sskip =>
        simp [retype_stmt] at h
        subst s'
        exact .wt_Sskip
    | Sdo a =>
        obtain ⟨a', ha, hout⟩ := Res.bind_inversion h
        exact sdo_sound ce e rt hout (retype_expr_sound ce e a a' ha)
    | Ssequence s1 s2 =>
        obtain ⟨s1', hs1, h⟩ := Res.bind_inversion h
        obtain ⟨s2', hs2, hout⟩ := Res.bind_inversion h
        cases hout
        exact .wt_Ssequence s1' s2' (retype_stmt_sound ce e rt s1 s1' hs1)
          (retype_stmt_sound ce e rt s2 s2' hs2)
    | Sifthenelse a s1 s2 =>
        obtain ⟨a', ha, h⟩ := Res.bind_inversion h
        obtain ⟨s1', hs1, h⟩ := Res.bind_inversion h
        obtain ⟨s2', hs2, hout⟩ := Res.bind_inversion h
        exact sifthenelse_sound ce e rt hout (retype_expr_sound ce e a a' ha)
          (retype_stmt_sound ce e rt s1 s1' hs1)
          (retype_stmt_sound ce e rt s2 s2' hs2)
    | Swhile a body =>
        obtain ⟨a', ha, h⟩ := Res.bind_inversion h
        obtain ⟨body', hb, hout⟩ := Res.bind_inversion h
        exact swhile_sound ce e rt hout (retype_expr_sound ce e a a' ha)
          (retype_stmt_sound ce e rt body body' hb)
    | Sdowhile a body =>
        obtain ⟨a', ha, h⟩ := Res.bind_inversion h
        obtain ⟨body', hb, hout⟩ := Res.bind_inversion h
        exact sdowhile_sound ce e rt hout (retype_expr_sound ce e a a' ha)
          (retype_stmt_sound ce e rt body body' hb)
    | Sfor init cond iter body =>
        obtain ⟨cond', hc, h⟩ := Res.bind_inversion h
        obtain ⟨init', hi, h⟩ := Res.bind_inversion h
        obtain ⟨iter', hit, h⟩ := Res.bind_inversion h
        obtain ⟨body', hb, hout⟩ := Res.bind_inversion h
        exact sfor_sound ce e rt hout (retype_stmt_sound ce e rt init init' hi)
          (retype_expr_sound ce e cond cond' hc)
          (retype_stmt_sound ce e rt iter iter' hit)
          (retype_stmt_sound ce e rt body body' hb)
    | Sbreak =>
        simp [retype_stmt] at h
        subst s'
        exact .wt_Sbreak
    | Scontinue =>
        simp [retype_stmt] at h
        subst s'
        exact .wt_Scontinue
    | Sreturn result =>
        cases result with
        | none =>
            simp [retype_stmt] at h
            subst s'
            exact .wt_Sreturn_none
        | some a =>
            obtain ⟨a', ha, hout⟩ := Res.bind_inversion h
            exact sreturn_sound ce e rt hout (retype_expr_sound ce e a a' ha)
    | Sswitch a sl =>
        obtain ⟨a', ha, h⟩ := Res.bind_inversion h
        obtain ⟨sl', hsl, hout⟩ := Res.bind_inversion h
        exact sswitch_sound ce e rt hout (retype_expr_sound ce e a a' ha)
          (retype_lblstmts_sound ce e rt sl sl' hsl)
    | Slabel lbl body =>
        obtain ⟨body', hb, hout⟩ := Res.bind_inversion h
        cases hout
        exact .wt_Slabel lbl body' (retype_stmt_sound ce e rt body body' hb)
    | Sgoto lbl =>
        simp [retype_stmt] at h
        subst s'
        exact .wt_Sgoto lbl
  termination_by sizeOf s
  decreasing_by all_goals subst_vars <;> simp_wf <;> omega

  theorem retype_lblstmts_sound (ce : composite_env) (e : typenv)
      (rt : Ctypes.type) (sl sl' : labeled_statements)
      (h : retype_lblstmts ce e rt sl = .ok sl') : wt_lblstmts ce e rt sl' := by
    cases sl with
    | LSnil =>
        simp [retype_lblstmts] at h
        subst sl'
        exact .wt_LSnil
    | LScons case body tail =>
        obtain ⟨body', hb, h⟩ := Res.bind_inversion h
        obtain ⟨tail', ht, hout⟩ := Res.bind_inversion h
        cases hout
        exact .wt_LScons case body' tail'
          (retype_stmt_sound ce e rt body body' hb)
          (retype_lblstmts_sound ce e rt tail tail' ht)
  termination_by sizeOf sl
  decreasing_by all_goals subst_vars <;> simp_wf <;> omega
end

theorem retype_function_sound {ce : composite_env} {e : typenv}
    {f f' : Csyntax.function} (h : retype_function ce e f = .ok f') :
    wt_function ce e f' := by
  obtain ⟨body, hbody, hout⟩ := Res.bind_inversion h
  cases hout
  apply wt_function.wt_function_intro
  exact retype_stmt_sound ce (bind_vars (bind_vars e f.fn_params) f.fn_vars)
    f.fn_return f.fn_body body hbody

theorem retype_fundef_sound {ce : composite_env} {e : typenv}
    {fd fd' : Csyntax.fundef} (h : retype_fundef ce e fd = .ok fd') :
    wt_fundef ce e fd' := by
  unfold retype_fundef at h
  cases fd with
  | Internal f =>
      obtain ⟨f', hf, hout⟩ := Res.bind_inversion h
      cases hout
      exact .wt_fundef_internal f' (retype_function_sound hf)
  | External ef args res cc =>
      by_cases heq : (ef_sig ef).sig_res = rettype_of_type res
      · simp [heq] at h
        subst fd'
        exact .wt_fundef_external ef args res cc heq
      · simp [heq, Res.assertionFailed] at h

private theorem retype_fundef_type {ce : composite_env} {e : typenv}
    {fd fd' : Csyntax.fundef} (h : retype_fundef ce e fd = .ok fd') :
    type_of_fundef fd' = type_of_fundef fd := by
  unfold retype_fundef at h
  cases fd with
  | Internal f =>
      obtain ⟨f', hf, hout⟩ := Res.bind_inversion h
      cases hout
      obtain ⟨body, hbody, hfout⟩ := Res.bind_inversion hf
      cases hfout
      rfl
  | External ef args res cc =>
      by_cases heq : (ef_sig ef).sig_res = rettype_of_type res
      · simp [heq] at h
        subst fd'
        rfl
      · simp [heq, Res.assertionFailed] at h

private theorem bind_globdef_match (ce : composite_env) (e base : typenv)
    {ctx : Program Csyntax.fundef Ctypes.type}
    {l1 l2 : List (Ident × Globdef Csyntax.fundef Ctypes.type)}
    (hm : ListForall2
      (match_ident_globdef
        (fun _ f tf => retype_fundef ce e f = .ok tf) Eq ctx) l1 l2) :
    bind_globdef base l2 = bind_globdef base l1 := by
  induction hm generalizing base with
  | nil => rfl
  | @cons a1 a2 l1 l2 hhead htail ih =>
      rcases a1 with ⟨id1, gd1⟩
      rcases a2 with ⟨id2, gd2⟩
      rcases hhead with ⟨hid, hgd⟩
      change id1 = id2 at hid
      change match_globdef (fun _ f tf => retype_fundef ce e f = .ok tf)
        Eq ctx gd1 gd2 at hgd
      subst id2
      cases hgd with
      | fun_def horder htrans =>
          simp only [bind_globdef]
          rw [retype_fundef_type htrans]
          exact ih _
      | var_def hvar =>
          cases hvar with
          | intro hinfo =>
              subst_vars
              simp only [bind_globdef]
              exact ih _

theorem typecheck_program_sound {p p' : Csyntax.program}
    (h : typecheck_program p = .ok p') : wt_program p' := by
  unfold typecheck_program at h
  obtain ⟨tp, htp, hout⟩ := Res.bind_inversion h
  cases hout
  let ce := p.prog_comp_env
  let e := bind_globdef (PTree.empty Ctypes.type) p.prog_defs
  have hm := match_transform_partial_program (retype_fundef ce e)
    (Ctypes.program_of_program p) tp htp
  have henv : bind_globdef (PTree.empty Ctypes.type) tp.prog_defs = e := by
    exact bind_globdef_match ce e (PTree.empty Ctypes.type) hm.1
  apply wt_program.wt_program_intro
  dsimp only
  rw [henv]
  intro id fd hmem
  obtain ⟨src, hsrc, hrel⟩ := ListForall2.in_right hm.1 hmem
  rcases src with ⟨srcId, srcDef⟩
  rcases hrel with ⟨hid, hgd⟩
  simp only at hid
  subst srcId
  cases hgd with
  | fun_def horder htrans => exact retype_fundef_sound htrans

/-! ## Subject reduction -/

theorem pres_cast_int_int (sz : intsize) (sg : signedness) (n : Int32) :
    wt_int (cast_int_int sz sg n) sz sg := by
  cases sz with
  | I8 =>
      cases sg <;> simp [wt_int, cast_int_int, I32.sign_ext_idem,
        I32.zero_ext_idem]
  | I16 =>
      cases sg <;> simp [wt_int, cast_int_int, I32.sign_ext_idem,
        I32.zero_ext_idem]
  | I32 => trivial
  | IBool =>
      cases hzero : I32.eq n I32.zero <;>
        simp [wt_int, cast_int_int, hzero]

theorem wt_val_casted {v : Val} {ty : Ctypes.type} (h : val_casted v ty) :
    wt_val v ty := by
  cases h with
  | val_casted_int sz sg a n hcast =>
      apply wt_val.wt_val_int
      rw [← hcast]
      exact pres_cast_int_int sz sg n
  | val_casted_float => exact .wt_val_float _ _
  | val_casted_single => exact .wt_val_single _ _
  | val_casted_long => exact .wt_val_long _ _ _
  | val_casted_ptr_ptr => exact .wt_val_pointer _ _ _ _
  | val_casted_int_ptr n ty a hptr => exact .wt_val_int_pointer n ty a hptr
  | val_casted_ptr_int b ofs sg a hptr => exact .wt_val_ptr_int b ofs sg a hptr
  | val_casted_long_ptr n ty a hptr => exact .wt_val_long_pointer n ty a hptr
  | val_casted_ptr_long b ofs sg a hptr => exact .wt_val_ptr_long b ofs sg a hptr
  | val_casted_struct => exact .wt_val_struct _ _ _ _
  | val_casted_union => exact .wt_val_union _ _ _ _
  | val_casted_void => exact .wt_val_void _

theorem pres_sem_cast {m : Mem} {v2 : Val} {ty2 : Ctypes.type}
    {v1 : Val} {ty1 : Ctypes.type} (_hw : wt_val v1 ty1)
    (hsem : sem_cast v1 ty1 ty2 m = some v2) : wt_val v2 ty2 := by
  exact wt_val_casted (cast_val_is_casted v1 ty1 ty2 v2 m hsem)

theorem pres_sem_binarith
    (semInt : signedness -> Int32 -> Int32 -> Option Val)
    (semLong : signedness -> Int64 -> Int64 -> Option Val)
    (semFloat : Float -> Float -> Option Val)
    (semSingle : Float32' -> Float32' -> Option Val)
    {v1 : Val} {ty1 : Ctypes.type} {v2 : Val} {ty2 : Ctypes.type}
    {m : Mem} {v : Val} {ty : Ctypes.type} {message : String}
    (hi : forall sg n1 n2,
      match semInt sg n1 n2 with
      | none | some (.Vint _) | some .Vundef => True | _ => False)
    (hl : forall sg n1 n2,
      match semLong sg n1 n2 with
      | none | some (.Vlong _) | some .Vundef => True | _ => False)
    (hf : forall n1 n2,
      match semFloat n1 n2 with
      | none | some (.Vfloat _) | some .Vundef => True | _ => False)
    (hs : forall n1 n2,
      match semSingle n1 n2 with
      | none | some (.Vsingle _) | some .Vundef => True | _ => False)
    (hsem : sem_binarith semInt semLong semFloat semSingle
      v1 ty1 v2 ty2 m = some v)
    (hty : binarith_type ty1 ty2 message = .ok ty) : wt_val v ty := by
  cases hc : classify_binarith ty1 ty2 with
  | bin_default => simp [binarith_type, hc] at hty
  | bin_case_i sg =>
      simp [binarith_type, hc] at hty
      subst ty
      simp only [sem_binarith, hc, Cop.binarith_type] at hsem
      cases h1 : sem_cast v1 ty1 (.Tint .I32 sg noattr) m with
      | none => simp [h1] at hsem
      | some v1' =>
          simp only [h1] at hsem
          cases h2 : sem_cast v2 ty2 (.Tint .I32 sg noattr) m with
          | none => simp [h2] at hsem
          | some v2' =>
              simp only [h2] at hsem
              cases v1' <;> cases v2' <;> simp at hsem
              next n1 n2 =>
                have hh := hi sg n1 n2
                rw [hsem] at hh
                cases v <;> simp at hh
                · exact .wt_val_undef _
                · exact .wt_val_int _ .I32 sg noattr trivial
  | bin_case_l sg =>
      simp [binarith_type, hc] at hty
      subst ty
      simp only [sem_binarith, hc, Cop.binarith_type] at hsem
      cases h1 : sem_cast v1 ty1 (.Tlong sg noattr) m with
      | none => simp [h1] at hsem
      | some v1' =>
          simp only [h1] at hsem
          cases h2 : sem_cast v2 ty2 (.Tlong sg noattr) m with
          | none => simp [h2] at hsem
          | some v2' =>
              simp only [h2] at hsem
              cases v1' <;> cases v2' <;> simp at hsem
              next n1 n2 =>
                have hh := hl sg n1 n2
                rw [hsem] at hh
                cases v <;> simp at hh
                · exact .wt_val_undef _
                · exact .wt_val_long _ sg noattr
  | bin_case_f =>
      simp [binarith_type, hc] at hty
      subst ty
      simp only [sem_binarith, hc, Cop.binarith_type] at hsem
      cases h1 : sem_cast v1 ty1 (.Tfloat .F64 noattr) m with
      | none => simp [h1] at hsem
      | some v1' =>
          simp only [h1] at hsem
          cases h2 : sem_cast v2 ty2 (.Tfloat .F64 noattr) m with
          | none => simp [h2] at hsem
          | some v2' =>
              simp only [h2] at hsem
              cases v1' <;> cases v2' <;> simp at hsem
              next n1 n2 =>
                have hh := hf n1 n2
                rw [hsem] at hh
                cases v <;> simp at hh
                · exact .wt_val_undef _
                · exact .wt_val_float _ noattr
  | bin_case_s =>
      simp [binarith_type, hc] at hty
      subst ty
      simp only [sem_binarith, hc, Cop.binarith_type] at hsem
      cases h1 : sem_cast v1 ty1 (.Tfloat .F32 noattr) m with
      | none => simp [h1] at hsem
      | some v1' =>
          simp only [h1] at hsem
          cases h2 : sem_cast v2 ty2 (.Tfloat .F32 noattr) m with
          | none => simp [h2] at hsem
          | some v2' =>
              simp only [h2] at hsem
              cases v1' <;> cases v2' <;> simp at hsem
              next n1 n2 =>
                have hh := hs n1 n2
                rw [hsem] at hh
                cases v <;> simp at hh
                · exact .wt_val_undef _
                · exact .wt_val_single _ noattr

theorem pres_sem_binarith_int
    (semInt : signedness -> Int32 -> Int32 -> Option Val)
    (semLong : signedness -> Int64 -> Int64 -> Option Val)
    {v1 : Val} {ty1 : Ctypes.type} {v2 : Val} {ty2 : Ctypes.type}
    {m : Mem} {v : Val} {ty : Ctypes.type} {message : String}
    (hi : forall sg n1 n2,
      match semInt sg n1 n2 with
      | none | some (.Vint _) | some .Vundef => True | _ => False)
    (hl : forall sg n1 n2,
      match semLong sg n1 n2 with
      | none | some (.Vlong _) | some .Vundef => True | _ => False)
    (hsem : sem_binarith semInt semLong (fun _ _ => none) (fun _ _ => none)
      v1 ty1 v2 ty2 m = some v)
    (hty : binarith_int_type ty1 ty2 message = .ok ty) : wt_val v ty := by
  apply pres_sem_binarith semInt semLong (fun _ _ => none) (fun _ _ => none)
    (message := message) hi hl (by intros; trivial) (by intros; trivial) hsem
  cases hc : classify_binarith ty1 ty2 <;>
    simp [binarith_int_type, binarith_type, hc] at hty ⊢
  all_goals exact hty

theorem pres_sem_shift
    (semInt : signedness -> Int32 -> Int32 -> Int32)
    (semLong : signedness -> Int64 -> Int64 -> Int64)
    {ty1 ty2 : Ctypes.type} {message : String} {ty : Ctypes.type}
    {v1 v2 v : Val} (hty : shift_op_type ty1 ty2 message = .ok ty)
    (hsem : sem_shift semInt semLong v1 ty1 v2 ty2 = some v) : wt_val v ty := by
  cases hc : classify_shift ty1 ty2 with
  | shift_default => simp [shift_op_type, hc] at hty
  | shift_case_ii sg =>
      simp [shift_op_type, hc] at hty
      subst ty
      simp only [sem_shift, hc] at hsem
      cases v1 <;> cases v2 <;> simp at hsem
      next n1 n2 =>
        rcases hsem with ⟨_, rfl⟩
        exact .wt_val_int _ .I32 sg noattr trivial
  | shift_case_il sg =>
      simp [shift_op_type, hc] at hty
      subst ty
      simp only [sem_shift, hc] at hsem
      cases v1 <;> cases v2 <;> simp at hsem
      next n1 n2 =>
        rcases hsem with ⟨_, rfl⟩
        exact .wt_val_int _ .I32 sg noattr trivial
  | shift_case_li sg =>
      simp [shift_op_type, hc] at hty
      subst ty
      simp only [sem_shift, hc] at hsem
      cases v1 <;> cases v2 <;> simp at hsem
      next n1 n2 =>
        rcases hsem with ⟨_, rfl⟩
        exact .wt_val_long _ sg noattr
  | shift_case_ll sg =>
      simp [shift_op_type, hc] at hty
      subst ty
      simp only [sem_shift, hc] at hsem
      cases v1 <;> cases v2 <;> simp at hsem
      next n1 n2 =>
        rcases hsem with ⟨_, rfl⟩
        exact .wt_val_long _ sg noattr

private theorem wt_val_of_bool (b : Bool) : wt_val (Val.of_bool b) type_int32s := by
  cases b <;> exact .wt_val_int _ .I32 .Signed noattr trivial

private theorem option_map_of_bool_wt {o : Option Bool} {v : Val}
    (h : o.map Val.of_bool = some v) : wt_val v type_int32s := by
  cases o with
  | none => simp at h
  | some b =>
      simp at h
      subst v
      exact wt_val_of_bool b

private theorem cmp_ptr_wt {m : Mem} {c : Comparison} {v1 v2 v : Val}
    (h : cmp_ptr m c v1 v2 = some v) : wt_val v type_int32s := by
  unfold cmp_ptr at h
  simp only [Archi.ptr64, ↓reduceIte] at h
  exact option_map_of_bool_wt h

private theorem sem_binarith_bool_wt
    (semInt : signedness -> Int32 -> Int32 -> Bool)
    (semLong : signedness -> Int64 -> Int64 -> Bool)
    (semFloat : Float -> Float -> Bool)
    (semSingle : Float32' -> Float32' -> Bool)
    {v1 : Val} {ty1 : Ctypes.type} {v2 : Val} {ty2 : Ctypes.type}
    {m : Mem} {v : Val}
    (hsem : sem_binarith
      (fun sg n1 n2 => some (Val.of_bool (semInt sg n1 n2)))
      (fun sg n1 n2 => some (Val.of_bool (semLong sg n1 n2)))
      (fun n1 n2 => some (Val.of_bool (semFloat n1 n2)))
      (fun n1 n2 => some (Val.of_bool (semSingle n1 n2)))
      v1 ty1 v2 ty2 m = some v) : wt_val v type_int32s := by
  cases hc : classify_binarith ty1 ty2 with
  | bin_default => simp [sem_binarith, hc, Cop.binarith_type] at hsem
  | bin_case_i sg =>
      simp only [sem_binarith, hc, Cop.binarith_type] at hsem
      cases h1 : sem_cast v1 ty1 (.Tint .I32 sg noattr) m with
      | none => simp [h1] at hsem
      | some x1 =>
          simp only [h1] at hsem
          cases h2 : sem_cast v2 ty2 (.Tint .I32 sg noattr) m with
          | none => simp [h2] at hsem
          | some x2 =>
              simp only [h2] at hsem
              cases x1 <;> cases x2 <;> simp at hsem
              next n1 n2 =>
                subst v
                exact wt_val_of_bool _
  | bin_case_l sg =>
      simp only [sem_binarith, hc, Cop.binarith_type] at hsem
      cases h1 : sem_cast v1 ty1 (.Tlong sg noattr) m with
      | none => simp [h1] at hsem
      | some x1 =>
          simp only [h1] at hsem
          cases h2 : sem_cast v2 ty2 (.Tlong sg noattr) m with
          | none => simp [h2] at hsem
          | some x2 =>
              simp only [h2] at hsem
              cases x1 <;> cases x2 <;> simp at hsem
              next n1 n2 =>
                subst v
                exact wt_val_of_bool _
  | bin_case_f =>
      simp only [sem_binarith, hc, Cop.binarith_type] at hsem
      cases h1 : sem_cast v1 ty1 (.Tfloat .F64 noattr) m with
      | none => simp [h1] at hsem
      | some x1 =>
          simp only [h1] at hsem
          cases h2 : sem_cast v2 ty2 (.Tfloat .F64 noattr) m with
          | none => simp [h2] at hsem
          | some x2 =>
              simp only [h2] at hsem
              cases x1 <;> cases x2 <;> simp at hsem
              next n1 n2 =>
                subst v
                exact wt_val_of_bool _
  | bin_case_s =>
      simp only [sem_binarith, hc, Cop.binarith_type] at hsem
      cases h1 : sem_cast v1 ty1 (.Tfloat .F32 noattr) m with
      | none => simp [h1] at hsem
      | some x1 =>
          simp only [h1] at hsem
          cases h2 : sem_cast v2 ty2 (.Tfloat .F32 noattr) m with
          | none => simp [h2] at hsem
          | some x2 =>
              simp only [h2] at hsem
              cases x1 <;> cases x2 <;> simp at hsem
              next n1 n2 =>
                subst v
                exact wt_val_of_bool _

theorem pres_sem_cmp {ty1 ty2 : Ctypes.type} {message : String}
    {ty : Ctypes.type} {c : Comparison} {v1 v2 : Val} {m : Mem} {v : Val}
    (hty : comparison_type ty1 ty2 message = .ok ty)
    (hsem : sem_cmp c v1 ty1 v2 ty2 m = some v) : wt_val v ty := by
  have hty' : ty = type_int32s := by
    unfold comparison_type at hty
    cases hc : classify_cmp ty1 ty2 with
    | cmp_default =>
        simp only [hc] at hty
        cases hb : classify_binarith ty1 ty2 <;> simp [hb] at hty
        all_goals exact hty.symm
    | _ => simp [hc] at hty; exact hty.symm
  subst ty
  cases hc : classify_cmp ty1 ty2 with
  | cmp_case_pp => exact cmp_ptr_wt (by simpa [sem_cmp, hc] using hsem)
  | cmp_case_pi sg =>
      simp only [sem_cmp, hc] at hsem
      cases v2 <;> simp [Archi.ptr64] at hsem
      · exact cmp_ptr_wt hsem
  | cmp_case_ip sg =>
      simp only [sem_cmp, hc] at hsem
      cases v1 <;> simp [Archi.ptr64] at hsem
      · exact cmp_ptr_wt hsem
  | cmp_case_pl =>
      simp only [sem_cmp, hc] at hsem
      cases v2 <;> simp [Archi.ptr64] at hsem
      · exact cmp_ptr_wt hsem
      · exact cmp_ptr_wt hsem
  | cmp_case_lp =>
      simp only [sem_cmp, hc] at hsem
      cases v1 <;> simp [Archi.ptr64] at hsem
      · exact cmp_ptr_wt hsem
      · exact cmp_ptr_wt hsem
  | cmp_default =>
      simp only [sem_cmp, hc] at hsem
      exact sem_binarith_bool_wt
        (fun (sg : signedness) (n1 n2 : Int32) => match sg with
          | .Signed => I32.cmp c n1 n2 | .Unsigned => I32.cmpu c n1 n2)
        (fun (sg : signedness) (n1 n2 : Int64) => match sg with
          | .Signed => I64.cmp c n1 n2 | .Unsigned => I64.cmpu c n1 n2)
        (fun (n1 n2 : Float) => Float.cmp c n1 n2)
        (fun (n1 n2 : Float32') => Float32'.cmp c n1 n2) hsem

private theorem sem_add_ptr_int_wt {ce : composite_env} {ty : Ctypes.type}
    {sg : signedness} {v1 v2 v : Val}
    (h : sem_add_ptr_int ce ty sg v1 v2 = some v) :
    wt_val v (.Tpointer ty noattr) := by
  cases v1 <;> cases v2 <;>
    simp [sem_add_ptr_int, Archi.ptr64] at h
  all_goals subst v
  all_goals first
    | exact .wt_val_pointer _ _ _ _
    | exact .wt_val_long_pointer _ _ _ rfl

private theorem sem_add_ptr_long_wt {ce : composite_env} {ty : Ctypes.type}
    {v1 v2 v : Val} (h : sem_add_ptr_long ce ty v1 v2 = some v) :
    wt_val v (.Tpointer ty noattr) := by
  cases v1 <;> cases v2 <;>
    simp [sem_add_ptr_long, Archi.ptr64] at h
  all_goals subst v
  all_goals first
    | exact .wt_val_pointer _ _ _ _
    | exact .wt_val_long_pointer _ _ _ rfl

private theorem sem_sub_ptr_int_wt {ce : composite_env} {ty : Ctypes.type}
    {sg : signedness} {v1 v2 v : Val}
    (h : (match v1, v2 with
      | .Vptr b ofs, .Vint n =>
          some (.Vptr b (POfs.sub ofs
            (I64.mul (POfs.repr (sizeof ce ty)) (ptrofs_of_int sg n))))
      | .Vint n1, .Vint n2 =>
          if Archi.ptr64 then none else
            some (.Vint (I32.sub n1 (I32.mul (I32.repr (sizeof ce ty)) n2)))
      | .Vlong n1, .Vint n2 =>
          if Archi.ptr64 then some (.Vlong
            (I64.sub n1 (I64.mul (I64.repr (sizeof ce ty)) (cast_int_long sg n2))))
          else none
      | _, _ => none) = some v) : wt_val v (.Tpointer ty noattr) := by
  cases v1 <;> cases v2 <;> simp [Archi.ptr64] at h
  all_goals subst v
  all_goals first
    | exact .wt_val_pointer _ _ _ _
    | exact .wt_val_long_pointer _ _ _ rfl

private theorem sem_sub_ptr_long_wt {ce : composite_env} {ty : Ctypes.type}
    {v1 v2 v : Val}
    (h : (match v1, v2 with
      | .Vptr b ofs, .Vlong n => some (.Vptr b
          (POfs.sub ofs (I64.mul (POfs.repr (sizeof ce ty)) (POfs.of_int64 n))))
      | .Vint n1, .Vlong n2 =>
          if Archi.ptr64 then none else some (.Vint
            (I32.sub n1 (I32.mul (I32.repr (sizeof ce ty))
              (I32.repr (I64.unsigned n2)))))
      | .Vlong n1, .Vlong n2 =>
          if Archi.ptr64 then some (.Vlong
            (I64.sub n1 (I64.mul (I64.repr (sizeof ce ty)) n2))) else none
      | _, _ => none) = some v) : wt_val v (.Tpointer ty noattr) := by
  cases v1 <;> cases v2 <;> simp [Archi.ptr64] at h
  all_goals subst v
  all_goals first
    | exact .wt_val_pointer _ _ _ _
    | exact .wt_val_long_pointer _ _ _ rfl

private theorem if_none_vint_shape (p : Prop) [Decidable p] (n : Int32) :
    match if p then (none : Option Val) else some (Vint n) with
    | none | some (Vint _) | some Vundef => True
    | _ => False := by
  by_cases h : p
  · rw [if_pos h]
    trivial
  · rw [if_neg h]
    trivial

private theorem if_none_vlong_shape (p : Prop) [Decidable p] (n : Int64) :
    match if p then (none : Option Val) else some (Vlong n) with
    | none | some (Vlong _) | some Vundef => True
    | _ => False := by
  by_cases h : p
  · rw [if_pos h]
    trivial
  · rw [if_neg h]
    trivial

theorem pres_sem_binop {ce : composite_env} {op : binary_operation}
    {ty1 ty2 ty : Ctypes.type} {v1 v2 v : Val} {m : Mem}
    (hty : type_binop op ty1 ty2 = .ok ty)
    (hsem : sem_binary_operation ce op v1 ty1 v2 ty2 m = some v)
    (hw1 : wt_val v1 ty1) (hw2 : wt_val v2 ty2) : wt_val v ty := by
  cases op with
  | Oadd =>
      simp only [type_binop] at hty
      simp only [sem_binary_operation] at hsem
      cases hc : classify_add ty1 ty2 with
      | add_case_pi elt sg =>
          simp [hc] at hty
          subst ty
          simp only [sem_add, hc] at hsem
          exact sem_add_ptr_int_wt hsem
      | add_case_pl elt =>
          simp [hc] at hty
          subst ty
          simp only [sem_add, hc] at hsem
          exact sem_add_ptr_long_wt hsem
      | add_case_ip sg elt =>
          simp [hc] at hty
          subst ty
          simp only [sem_add, hc] at hsem
          exact sem_add_ptr_int_wt hsem
      | add_case_lp elt =>
          simp [hc] at hty
          subst ty
          simp only [sem_add, hc] at hsem
          exact sem_add_ptr_long_wt hsem
      | add_default =>
          simp only [hc] at hty
          simp only [sem_add, hc] at hsem
          exact pres_sem_binarith _ _ _ _ (by intros; trivial) (by intros; trivial)
            (by intros; trivial) (by intros; trivial) hsem hty
  | Osub =>
      simp only [type_binop] at hty
      simp only [sem_binary_operation] at hsem
      cases hc : classify_sub ty1 ty2 with
      | sub_case_pi elt sg =>
          simp [hc] at hty
          subst ty
          simp only [sem_sub, hc] at hsem
          exact sem_sub_ptr_int_wt hsem
      | sub_case_pl elt =>
          simp [hc] at hty
          subst ty
          simp only [sem_sub, hc] at hsem
          exact sem_sub_ptr_long_wt hsem
      | sub_case_pp elt =>
          simp [hc] at hty
          subst ty
          simp only [sem_sub, hc] at hsem
          cases v1 <;> cases v2 <;> simp at hsem
          next b1 ofs1 b2 ofs2 =>
            rcases hsem with ⟨rfl, _, rfl⟩
            exact .wt_val_long _ .Signed noattr
      | sub_default =>
          simp only [hc] at hty
          simp only [sem_sub, hc] at hsem
          exact pres_sem_binarith _ _ _ _ (by intros; trivial) (by intros; trivial)
            (by intros; trivial) (by intros; trivial) hsem hty
  | Omul =>
      unfold sem_binary_operation sem_mul at hsem
      exact pres_sem_binarith _ _ _ _ (by intros; trivial) (by intros; trivial)
        (by intros; trivial) (by intros; trivial) hsem hty
  | Odiv =>
      unfold sem_binary_operation sem_div at hsem
      exact pres_sem_binarith _ _ _ _
        (by intros sg n1 n2; cases sg <;> apply if_none_vint_shape)
        (by intros sg n1 n2; cases sg <;> apply if_none_vlong_shape)
        (by intros; trivial) (by intros; trivial) hsem hty
  | Omod =>
      unfold sem_binary_operation sem_mod at hsem
      exact pres_sem_binarith_int _ _
        (by intros sg n1 n2; cases sg <;> apply if_none_vint_shape)
        (by intros sg n1 n2; cases sg <;> apply if_none_vlong_shape) hsem hty
  | Oand =>
      unfold sem_binary_operation sem_and at hsem
      exact pres_sem_binarith_int _ _ (by intros; trivial) (by intros; trivial)
        hsem hty
  | Oor =>
      unfold sem_binary_operation sem_or at hsem
      exact pres_sem_binarith_int _ _ (by intros; trivial) (by intros; trivial)
        hsem hty
  | Oxor =>
      unfold sem_binary_operation sem_xor at hsem
      exact pres_sem_binarith_int _ _ (by intros; trivial) (by intros; trivial)
        hsem hty
  | Oshl =>
      exact pres_sem_shift _ _ hty (by simpa [sem_binary_operation, sem_shl] using hsem)
  | Oshr =>
      exact pres_sem_shift _ _ hty (by simpa [sem_binary_operation, sem_shr] using hsem)
  | Oeq => exact pres_sem_cmp hty (by simpa [sem_binary_operation] using hsem)
  | One => exact pres_sem_cmp hty (by simpa [sem_binary_operation] using hsem)
  | Olt => exact pres_sem_cmp hty (by simpa [sem_binary_operation] using hsem)
  | Ogt => exact pres_sem_cmp hty (by simpa [sem_binary_operation] using hsem)
  | Ole => exact pres_sem_cmp hty (by simpa [sem_binary_operation] using hsem)
  | Oge => exact pres_sem_cmp hty (by simpa [sem_binary_operation] using hsem)

theorem pres_sem_unop {op : unary_operation} {ty1 ty : Ctypes.type}
    {v1 : Val} {m : Mem} {v : Val} (hty : type_unop op ty1 = .ok ty)
    (hsem : sem_unary_operation op v1 ty1 m = some v)
    (hw1 : wt_val v1 ty1) : wt_val v ty := by
  cases op with
  | Onotbool =>
      cases hc : classify_bool ty1 <;> simp [type_unop, hc] at hty
      all_goals
        subst ty
        unfold sem_unary_operation sem_notbool at hsem
        cases hb : bool_val v1 ty1 m with
        | none => simp [hb] at hsem
        | some b =>
            simp [hb] at hsem
            subst v
            exact wt_val_of_bool _
  | Onotint =>
      cases hc : classify_notint ty1 with
      | notint_default => simp [type_unop, hc] at hty
      | notint_case_i sg =>
          simp [type_unop, hc] at hty
          subst ty
          simp only [sem_unary_operation, sem_notint, hc] at hsem
          cases v1 <;> simp at hsem
          subst v
          exact .wt_val_int _ .I32 sg noattr trivial
      | notint_case_l sg =>
          simp [type_unop, hc] at hty
          subst ty
          simp only [sem_unary_operation, sem_notint, hc] at hsem
          cases v1 <;> simp at hsem
          subst v
          exact .wt_val_long _ sg noattr
  | Oneg =>
      cases hc : classify_neg ty1 with
      | neg_default => simp [type_unop, hc] at hty
      | neg_case_i sg =>
          simp [type_unop, hc] at hty
          subst ty
          simp only [sem_unary_operation, sem_neg, hc] at hsem
          cases v1 <;> simp at hsem
          subst v
          exact .wt_val_int _ .I32 sg noattr trivial
      | neg_case_l sg =>
          simp [type_unop, hc] at hty
          subst ty
          simp only [sem_unary_operation, sem_neg, hc] at hsem
          cases v1 <;> simp at hsem
          subst v
          exact .wt_val_long _ sg noattr
      | neg_case_f =>
          simp [type_unop, hc] at hty
          subst ty
          simp only [sem_unary_operation, sem_neg, hc] at hsem
          cases v1 <;> simp at hsem
          subst v
          exact .wt_val_float _ noattr
      | neg_case_s =>
          simp [type_unop, hc] at hty
          subst ty
          simp only [sem_unary_operation, sem_neg, hc] at hsem
          cases v1 <;> simp at hsem
          subst v
          exact .wt_val_single _ noattr
  | Oabsfloat =>
      cases hc : classify_neg ty1 with
      | neg_default => simp [type_unop, hc] at hty
      | _ =>
          simp [type_unop, hc] at hty
          subst ty
          simp only [sem_unary_operation, sem_absfloat, hc] at hsem
          cases v1 <;> simp at hsem
          subst v
          exact .wt_val_float _ noattr

theorem has_rettype_wt_val {v : Val} {ty : Ctypes.type}
    (h : Val.has_rettype v (rettype_of_type ty)) : wt_val v ty := by
  cases ty <;> cases v
  all_goals try cases ‹intsize›
  all_goals try cases ‹signedness›
  all_goals try cases ‹floatsize›
  all_goals simp [rettype_of_type, Val.has_rettype, Archi.ptr64] at h
  all_goals first
    | exact .wt_val_undef _
    | exact .wt_val_void _
    | exact .wt_val_long _ _ _
    | exact .wt_val_ptr_long _ _ _ _ rfl
    | exact .wt_val_float _ _
    | exact .wt_val_single _ _
    | exact .wt_val_pointer _ _ _ _
    | exact .wt_val_long_pointer _ _ _ rfl
    | exact .wt_val_array _ _ _ _ _
    | exact .wt_val_function _ _ _ _ _
    | exact .wt_val_struct _ _ _ _
    | exact .wt_val_union _ _ _ _
    | skip
  all_goals
    apply wt_val.wt_val_int
    simp only [wt_int] <;> first | exact h | exact h.symm

private theorem access_mode_has_rettype_wt {ty : Ctypes.type}
    {chunk : MemoryChunk} {v : Val} (hmode : access_mode ty = .By_value chunk)
    (hret : Val.has_rettype v (xtype_of_chunk chunk)) : wt_val v ty := by
  cases ty
  all_goals try cases ‹intsize›
  all_goals try cases ‹signedness›
  all_goals try cases ‹floatsize›
  all_goals simp [access_mode, Mptr, Archi.ptr64] at hmode
  all_goals subst chunk
  all_goals cases v <;>
    simp [xtype_of_chunk, Val.has_rettype, Archi.ptr64] at hret
  all_goals first
    | exact .wt_val_undef _
    | exact .wt_val_long _ _ _
    | exact .wt_val_ptr_long _ _ _ _ rfl
    | exact .wt_val_float _ _
    | exact .wt_val_single _ _
    | exact .wt_val_pointer _ _ _ _
    | exact .wt_val_long_pointer _ _ _ rfl
    | skip
  all_goals
    apply wt_val.wt_val_int
    simp only [wt_int] <;> first | exact hret | exact hret.symm

theorem wt_load_result {ty : Ctypes.type} {chunk : MemoryChunk} (v : Val)
    (hmode : access_mode ty = .By_value chunk) :
    wt_val (Val.load_result chunk v) ty := by
  exact access_mode_has_rettype_wt hmode (Val.load_result_xtype chunk v)

theorem wt_decode_val {ty : Ctypes.type} {chunk : MemoryChunk} (vl : List Memval)
    (hmode : access_mode ty = .By_value chunk) : wt_val (decode_val chunk vl) ty := by
  exact access_mode_has_rettype_wt hmode (decode_val_xtype chunk vl)

theorem wt_bitfield_normalize (sz : intsize) (sg : signedness) (width : Int)
    (sg1 : signedness) (n : Int32)
    (hwidth : 0 < width /\ width <= bitsize_intsize sz)
    (hsg : sg1 = if width < bitsize_intsize sz then .Signed else sg) :
    wt_int (bitfield_normalize sz sg width n) sz sg1 := by
  cases sz with
  | I8 =>
      simp only [bitsize_intsize] at hwidth hsg
      cases sg with
      | Signed =>
          have hsg1 : sg1 = .Signed := by split at hsg <;> simpa using hsg
          rw [hsg1]
          change I32.sign_ext 8 (I32.sign_ext width.toNat n) =
            I32.sign_ext width.toNat n
          exact I32.sign_ext_widen n width.toNat 8 (by omega) (by omega)
      | Unsigned =>
          split at hsg
          · subst sg1
            change I32.sign_ext 8 (I32.zero_ext width.toNat n) =
              I32.zero_ext width.toNat n
            exact I32.sign_zero_ext_widen n width.toNat 8 (by omega)
          · subst sg1
            change I32.zero_ext 8 (I32.zero_ext width.toNat n) =
              I32.zero_ext width.toNat n
            exact I32.zero_ext_widen n width.toNat 8 (by omega)
  | I16 =>
      simp only [bitsize_intsize] at hwidth hsg
      cases sg with
      | Signed =>
          have hsg1 : sg1 = .Signed := by split at hsg <;> simpa using hsg
          rw [hsg1]
          change I32.sign_ext 16 (I32.sign_ext width.toNat n) =
            I32.sign_ext width.toNat n
          exact I32.sign_ext_widen n width.toNat 16 (by omega) (by omega)
      | Unsigned =>
          split at hsg
          · subst sg1
            change I32.sign_ext 16 (I32.zero_ext width.toNat n) =
              I32.zero_ext width.toNat n
            exact I32.sign_zero_ext_widen n width.toNat 16 (by omega)
          · subst sg1
            change I32.zero_ext 16 (I32.zero_ext width.toNat n) =
              I32.zero_ext width.toNat n
            exact I32.zero_ext_widen n width.toNat 16 (by omega)
  | I32 => trivial
  | IBool =>
      simp only [bitsize_intsize] at hwidth
      have hw : width = 1 := by omega
      subst width
      change I32.zero_ext 1 n = I32.zero \/ I32.zero_ext 1 n = I32.one
      have hor : I32.unsigned (I32.zero_ext 1 n) = 0 \/
          I32.unsigned (I32.zero_ext 1 n) = 1 := by
        rw [I32.zero_ext_mod]
        have hp : (2 : Int) ^ (1 : Nat) = 2 := by decide
        rw [hp]
        have hnonneg : 0 <= I32.unsigned n % (2 : Int) :=
          Int.emod_nonneg _ (by decide)
        have hlt : I32.unsigned n % (2 : Int) < 2 :=
          Int.emod_lt_of_pos _ (by decide)
        omega
      rcases hor with hz | ho
      · left
        rw [← I32.repr_unsigned (I32.zero_ext 1 n), hz]
        rfl
      · right
        rw [← I32.repr_unsigned (I32.zero_ext 1 n), ho]
        rfl

private theorem wt_mem_loadv {ty : Ctypes.type} {chunk : MemoryChunk}
    {m : Mem} {b : Block} {ofs : Ptrofs} {v : Val}
    (hmode : access_mode ty = .By_value chunk)
    (hload : Mem.loadv chunk m (.Vptr b ofs) = some v) : wt_val v ty := by
  have hload' : Mem.load chunk m b (POfs.unsigned ofs) = some v :=
    Mem.loadv_load chunk b ofs v m hload
  rw [Mem.load_result chunk m b (POfs.unsigned ofs) v hload']
  exact wt_decode_val _ hmode

private theorem bitfield_extract_eq_normalize (sz : intsize) (sg : signedness)
    (pos width : Int) (c : Int32) :
    bitfield_extract sz sg pos width c =
      bitfield_normalize sz sg width
        (I32.shru c (I32.repr (first_bit sz pos width))) := by
  cases sz <;> cases sg <;> rfl

theorem wt_deref_loc {ge : Csem.genv} {ty : Ctypes.type} {m : Mem}
    {b : Block} {ofs : Ptrofs} {bf : bitfield} {t : Trace} {v : Val}
    (h : deref_loc ge ty m b ofs bf t v) : wt_val v ty := by
  cases h with
  | deref_loc_value chunk v hmode hvolatile hload =>
      exact wt_mem_loadv hmode hload
  | deref_loc_volatile chunk t v hmode hvolatile hload =>
      cases hload with
      | volatile_load_vol id ev source hvol hfind hmatch =>
          exact wt_load_result source hmode
      | volatile_load_nonvol value hvol hload =>
          exact wt_mem_loadv hmode hload
  | deref_loc_reference hmode =>
      cases ty
      all_goals try cases ‹intsize›
      all_goals try cases ‹signedness›
      all_goals try cases ‹floatsize›
      all_goals simp [access_mode] at hmode
      all_goals first
        | exact .wt_val_array _ _ _ _ _
        | exact .wt_val_function _ _ _ _ _
  | deref_loc_copy hmode =>
      cases ty
      all_goals try cases ‹intsize›
      all_goals try cases ‹signedness›
      all_goals try cases ‹floatsize›
      all_goals simp [access_mode] at hmode
      all_goals first
        | exact .wt_val_struct _ _ _ _
        | exact .wt_val_union _ _ _ _
  | deref_loc_bitfield sz sg pos width value hload =>
      cases hload with
      | load_bitfield_intro sz sg1 attr sg pos width m addr c hpos hwidth hfit hsg hmem =>
          apply wt_val.wt_val_int
          have hn := wt_bitfield_normalize sz sg width sg1
            (I32.shru c (I32.repr (first_bit sz pos width))) hwidth hsg
          simpa only [bitfield_extract_eq_normalize] using hn

theorem wt_assign_loc {ge : Csem.genv} {ty : Ctypes.type} {m : Mem}
    {b : Block} {ofs : Ptrofs} {bf : bitfield} {v : Val} {t : Trace}
    {m' : Mem} {v' : Val} (h : assign_loc ge ty m b ofs bf v t m' v')
    (hw : wt_val v ty) : wt_val v' ty := by
  cases h with
  | assign_loc_value => exact hw
  | assign_loc_volatile => exact hw
  | assign_loc_copy => exact hw
  | assign_loc_bitfield sz sg pos width value m' result hstore =>
      cases hstore with
      | store_bitfield_intro sz sg1 attr sg pos width m addr c n m'
          hpos hwidth hfit hsg hload hsave =>
          exact .wt_val_int _ sz sg1 attr
            (wt_bitfield_normalize sz sg width sg1 n hwidth hsg)

theorem wt_cast_self {t1 t2 : Ctypes.type} (h : wt_cast t1 t2) :
    wt_cast t2 t2 := by
  cases t1 <;> cases t2
  all_goals try cases ‹intsize›
  all_goals try cases ‹intsize›
  all_goals try cases ‹floatsize›
  all_goals try cases ‹floatsize›
  all_goals simp [wt_cast, classify_cast, Archi.ptr64] at h ⊢

theorem binarith_type_int32s {ty1 : Ctypes.type} {message : String}
    {ty2 : Ctypes.type} (h : binarith_type ty1 type_int32s message = .ok ty2) :
    ty2 = incrdecr_type ty1 := by
  cases ty1
  all_goals try cases ‹intsize›
  all_goals try cases ‹signedness›
  all_goals try cases ‹floatsize›
  all_goals simp [binarith_type, classify_binarith, incrdecr_type, typeconv,
    type_int32s, remove_attributes, change_attributes] at h ⊢
  all_goals exact h.symm

theorem type_add_int32s {ty1 ty2 : Ctypes.type}
    (h : type_binop .Oadd ty1 type_int32s = .ok ty2) :
    ty2 = incrdecr_type ty1 := by
  cases ty1
  all_goals try cases ‹intsize›
  all_goals try cases ‹signedness›
  all_goals try cases ‹floatsize›
  all_goals simp [type_binop, classify_add, typeconv, type_int32s,
    remove_attributes, change_attributes, binarith_type, classify_binarith,
    incrdecr_type] at h ⊢
  all_goals exact h.symm

theorem type_sub_int32s {ty1 ty2 : Ctypes.type}
    (h : type_binop .Osub ty1 type_int32s = .ok ty2) :
    ty2 = incrdecr_type ty1 := by
  cases ty1
  all_goals try cases ‹intsize›
  all_goals try cases ‹signedness›
  all_goals try cases ‹floatsize›
  all_goals simp [type_binop, classify_sub, typeconv, type_int32s,
    remove_attributes, change_attributes, binarith_type, classify_binarith,
    incrdecr_type] at h ⊢
  all_goals exact h.symm

private theorem subtype_bool_int32s : subtype type_bool type_int32s := by
  intro v h
  cases h with
  | wt_val_int n sz sg a hn => exact .wt_val_int n .I32 .Signed noattr trivial
  | wt_val_undef => exact .wt_val_undef type_int32s

theorem wt_rred [ExternalCalls] {ge : Csem.genv} {tenv : typenv}
    {a a' : expr} {m m' : Mem} {t : Trace}
    (hred : rred ge a m t a' m') (hw : wt_rvalue ge tenv a) :
    wt_rvalue ge tenv a' := by
  cases hred with
  | red_rvalof b ofs bf ty m t v hderef =>
      cases hw with
      | wt_Evalof l hl => exact .wt_Eval v ty (wt_deref_loc hderef)
  | red_addrof b ofs ty1 ty m =>
      cases hw with
      | wt_Eaddrof l hl => exact .wt_Eval _ _ (.wt_val_pointer b ofs ty1 noattr)
  | red_unop op v1 ty1 ty m v hsem =>
      cases hw with
      | wt_Eunop op r ty hwr hty =>
          cases hwr with
          | wt_Eval v1 ty1 hv =>
              exact .wt_Eval v ty (pres_sem_unop hty hsem hv)
  | red_binop op v1 ty1 v2 ty2 ty m v hsem =>
      cases hw with
      | wt_Ebinop op r1 r2 ty hwr1 hwr2 hty =>
          cases hwr1 with
          | wt_Eval v1 ty1 hv1 =>
              cases hwr2 with
              | wt_Eval v2 ty2 hv2 =>
                  exact .wt_Eval v ty (pres_sem_binop hty hsem hv1 hv2)
  | red_cast ty v1 ty1 m v hsem =>
      cases hw with
      | wt_Ecast r ty hwr hcast =>
          cases hwr with
          | wt_Eval v1 ty1 hv =>
              exact .wt_Eval v ty (pres_sem_cast hv hsem)
  | red_seqand_true v1 ty1 r2 ty m hbool =>
      cases hw with
      | wt_Eseqand r1 r2 hwr1 hwr2 hb1 hb2 =>
          apply wt_rvalue.wt_Eparen
          · exact hwr2
          · exact wt_bool_cast hb2
          · exact subtype_bool_int32s
  | red_seqand_false v1 ty1 r2 ty m hbool =>
      cases hw with
      | wt_Eseqand r1 r2 hwr1 hwr2 hb1 hb2 =>
          exact .wt_Eval _ _ (.wt_val_int I32.zero .I32 .Signed noattr trivial)
  | red_seqor_true v1 ty1 r2 ty m hbool =>
      cases hw with
      | wt_Eseqor r1 r2 hwr1 hwr2 hb1 hb2 =>
          exact .wt_Eval _ _ (.wt_val_int I32.one .I32 .Signed noattr trivial)
  | red_seqor_false v1 ty1 r2 ty m hbool =>
      cases hw with
      | wt_Eseqor r1 r2 hwr1 hwr2 hb1 hb2 =>
          apply wt_rvalue.wt_Eparen
          · exact hwr2
          · exact wt_bool_cast hb2
          · exact subtype_bool_int32s
  | red_condition v1 ty1 r1 r2 ty b m hbool =>
      cases hw with
      | wt_Econdition _ _ _ _ hwr1 hwr2 hwr3 hb hc2 hc3 =>
          cases b
          · change wt_rvalue ge tenv (.Eparen r2 ty ty)
            apply wt_rvalue.wt_Eparen
            · exact hwr3
            · exact hc3
            · intro _ hv
              exact hv
          · change wt_rvalue ge tenv (.Eparen r1 ty ty)
            apply wt_rvalue.wt_Eparen
            · exact hwr2
            · exact hc2
            · intro _ hv
              exact hv
  | red_sizeof ty1 ty m =>
      cases hw
      exact .wt_Eval _ _ (.wt_val_long _ .Unsigned noattr)
  | red_alignof ty1 ty m =>
      cases hw
      exact .wt_Eval _ _ (.wt_val_long _ .Unsigned noattr)
  | red_assign b ofs ty1 bf v2 ty2 m v t m' v' hcast hassign =>
      cases hw with
      | wt_Eassign l r hl hr hwcast =>
          cases hr with
          | wt_Eval v2 ty2 hv2 =>
              exact .wt_Eval v' ty1
                (wt_assign_loc hassign (pres_sem_cast hv2 hcast))
  | red_assignop op b ofs ty1 bf v2 ty2 tyres m t v1 hderef =>
      cases hw with
      | wt_Eassignop op l r tyres hl hr hty hcast =>
          cases hr with
          | wt_Eval v2 ty2 hv2 =>
              apply wt_rvalue.wt_Eassign
              · exact hl
              · apply wt_rvalue.wt_Ebinop
                · exact .wt_Eval v1 ty1 (wt_deref_loc hderef)
                · exact .wt_Eval v2 ty2 hv2
                · exact hty
              · exact hcast
  | red_postincr id b ofs ty bf m t v1 op hderef hop =>
      cases hw with
      | wt_Epostincr id l tyres hl hty hcast =>
          subst op
          have hv1 : wt_val v1 ty := wt_deref_loc hderef
          cases id with
          | Incr =>
              have heq := type_add_int32s hty
              subst tyres
              apply wt_rvalue.wt_Ecomma
              · apply wt_rvalue.wt_Eassign
                · exact hl
                · apply wt_rvalue.wt_Ebinop
                  · exact .wt_Eval v1 ty hv1
                  · exact .wt_Eval _ _
                      (.wt_val_int I32.one .I32 .Signed noattr trivial)
                  · exact hty
                · exact hcast
              · exact .wt_Eval v1 ty hv1
          | Decr =>
              have heq := type_sub_int32s hty
              subst tyres
              apply wt_rvalue.wt_Ecomma
              · apply wt_rvalue.wt_Eassign
                · exact hl
                · apply wt_rvalue.wt_Ebinop
                  · exact .wt_Eval v1 ty hv1
                  · exact .wt_Eval _ _
                      (.wt_val_int I32.one .I32 .Signed noattr trivial)
                  · exact hty
                · exact hcast
              · exact .wt_Eval v1 ty hv1
  | red_comma v ty1 r2 ty m htype =>
      cases hw with
      | wt_Ecomma r1 r2 hwr1 hwr2 => exact hwr2
  | red_paren v1 ty1 ty2 ty m v hcast =>
      cases hw with
      | wt_Eparen r tycast ty hwr hwcast hsub =>
          cases hwr with
          | wt_Eval v1 ty1 hv => exact .wt_Eval v ty (hsub v (pres_sem_cast hv hcast))
  | red_builtin ef tyargs el ty m vargs t vres m' hargs hext =>
      cases hw with
      | wt_Ebuiltin ef tyargs el ty hwl hwa hdecor =>
          rcases hdecor with hvoid | hselect
          · rcases hvoid with ⟨rfl, hsig⟩
            exact .wt_Eval vres .Tvoid (.wt_val_void vres)
          · rcases hselect with ⟨rfl, hef⟩
            dsimp at hef
            subst ef
            let T := typ_of_type ty
            let X := inj_type T
            let sg : Signature := ⟨[.Xint, X, X], X, cc_default⟩
            have hlk : lookup_builtin_function "__builtin_sel" sg =
                some (.BI_standard (.BI_select T)) := by
              dsimp [sg, X, T]
              cases ty with
              | Tvoid => rfl
              | Tint sz si attr => cases sz <;> rfl
              | Tlong si attr => rfl
              | Tfloat sz attr => cases sz <;> rfl
              | Tpointer elem attr => simp [typ_of_type, Tptr,
                  lookup_builtin_function, lookup_builtin,
                  standard_builtin_table, standard_builtin_sig, inj_type,
                  Archi.ptr64]
              | Tarray elem sz attr => simp [typ_of_type, Tptr,
                  lookup_builtin_function, lookup_builtin,
                  standard_builtin_table, standard_builtin_sig, inj_type,
                  Archi.ptr64]
              | Tfunction args res cc => simp [typ_of_type, Tptr,
                  lookup_builtin_function, lookup_builtin,
                  standard_builtin_table, standard_builtin_sig, inj_type,
                  Archi.ptr64]
              | Tstruct id attr => simp [typ_of_type, Tptr,
                  lookup_builtin_function, lookup_builtin,
                  standard_builtin_table, standard_builtin_sig, inj_type,
                  Archi.ptr64]
              | Tunion id attr => simp [typ_of_type, Tptr,
                  lookup_builtin_function, lookup_builtin,
                  standard_builtin_table, standard_builtin_sig, inj_type,
                  Archi.ptr64]
            cases hargs with
            | cast_args_cons v0 ty0 el0 targ0 targs0 v0' vl0 hc0 htail0 =>
              cases htail0 with
              | cast_args_cons v1 ty1 el1 targ1 targs1 v1' vl1 hc1 htail1 =>
                cases htail1 with
                | cast_args_cons v2 ty2 el2 targ2 targs2 v2' vl2 hc2 htail2 =>
                  cases htail2
                  change builtin_or_external_sem "__builtin_sel" sg ge
                    [v0', v1', v2'] m t vres m' at hext
                  rw [builtin_or_external_sem, hlk] at hext
                  cases hext
                  rename_i hsem
                  cases v0' <;>
                    simp [builtin_function_sem, standard_builtin_sem] at hsem
                  rename_i n
                  subst vres
                  by_cases hvoid : ty = .Tvoid
                  · subst ty
                    exact .wt_Eval _ _ (.wt_val_void _)
                  · have hcasted : val_casted
                        (if I32.eq n I32.zero then v2' else v1') ty := by
                      split
                      · exact cast_val_is_casted v2 ty2 ty v2' m hc2
                      · exact cast_val_is_casted v1 ty1 ty v1' m hc1
                    have htype : Val.has_type
                        (if I32.eq n I32.zero then v2' else v1') T :=
                      val_casted_has_type _ ty hcasted hvoid
                    rw [Val.normalize_idem _ T htype]
                    exact .wt_Eval _ _ (wt_val_casted hcasted)

theorem wt_lred {ge : Csem.genv} {tenv : typenv} {e : env}
    {a a' : expr} {m m' : Mem} (hred : lred ge e a m a' m')
    (hw : wt_lvalue ge tenv a) : wt_lvalue ge tenv a' := by
  cases hred <;> exact .wt_Eloc _ _ _ _

theorem rred_same_type [ExternalCalls] {ge : Csem.genv} {a a' : expr}
    {m m' : Mem} {t : Trace} (hred : rred ge a m t a' m') :
    typeof a' = typeof a := by
  cases hred
  all_goals try rfl
  case red_comma htype => exact htype

theorem lred_same_type {ge : Csem.genv} {e : env} {a a' : expr}
    {m m' : Mem} (hred : lred ge e a m a' m') : typeof a' = typeof a := by
  cases hred <;> rfl

section WT_CONTEXT

variable {cenv : composite_env} {tenv : typenv} {a a' : expr}

theorem wt_subexpr {kfrom kto : kind} {C : expr → expr}
    (hctx : context kfrom kto C)
    (hw : wt_expr_kind cenv tenv kto (C a)) :
    wt_expr_kind cenv tenv kfrom a := by
  induction hctx using Csem.context.rec
      (motive_2 := fun C _ => wt_exprlist cenv tenv (C a) →
        wt_expr_kind cenv tenv kfrom a) with
  | ctx_top => exact hw
  | ctx_deref C ty hinner ih
  | ctx_field C f ty hinner ih
  | ctx_rvalof C ty hinner ih
  | ctx_addrof C ty hinner ih
  | ctx_unop C op ty hinner ih
  | ctx_binop_left C op e2 ty hinner ih
  | ctx_binop_right C op e1 ty hinner ih
  | ctx_cast C ty hinner ih
  | ctx_seqand C r2 ty hinner ih
  | ctx_seqor C r2 ty hinner ih
  | ctx_condition C r2 r3 ty hinner ih
  | ctx_assign_left C e2 ty hinner ih
  | ctx_assign_right C e1 ty hinner ih
  | ctx_assignop_left C op e2 tyres ty hinner ih
  | ctx_assignop_right C op e1 tyres ty hinner ih
  | ctx_postincr C id ty hinner ih
  | ctx_call_left C el ty hinner ih
  | ctx_call_right C e1 ty hinner ih
  | ctx_builtin C ef tyargs ty hinner ih
  | ctx_comma C e2 ty hinner ih
  | ctx_paren C tycast ty hinner ih =>
      simp only [wt_expr_kind] at hw ⊢
      cases hw
      solve_by_elim
  | ctx_list_head C el hinner ih =>
      cases ‹wt_exprlist cenv tenv _›
      exact ih (by assumption)
  | ctx_list_tail C e1 hinner ih =>
      cases ‹wt_exprlist cenv tenv _›
      exact ih (by assumption)

theorem wt_subexprlist {kfrom : kind} {C : expr → exprlist}
    (hctx : contextlist kfrom C) (hw : wt_exprlist cenv tenv (C a)) :
    wt_expr_kind cenv tenv kfrom a := by
  induction hctx using Csem.contextlist.rec
      (motive_1 := fun _ _ _ => True) with
  | ctx_list_head C el hinner ih =>
      cases hw
      exact wt_subexpr hinner (by assumption)
  | ctx_list_tail C e1 hinner ih =>
      cases hw
      exact ih (by assumption)
  | _ => trivial

theorem typeof_context {a a' : expr} (hsame : typeof a' = typeof a)
    {kfrom kto : kind} {C : expr → expr} (hctx : context kfrom kto C) :
    typeof (C a') = typeof (C a) := by
  induction hctx using Csem.context.rec (motive_2 := fun _ _ => True) <;>
    simp_all [typeof]

theorem wt_arguments_context {a a' : expr} (hsame : typeof a' = typeof a)
    {k : kind} {C : expr → exprlist} (hctx : contextlist k C)
    {tyl : List Ctypes.type} (hw : wt_arguments (C a) tyl) :
    wt_arguments (C a') tyl := by
  revert tyl
  induction hctx using Csem.contextlist.rec
      (motive_1 := fun _ _ _ => True) with
  | ctx_list_head C el hhead ih =>
      intro tyl hw
      cases hw with
      | wt_arg_cons _ _ ty tyl hcast htail =>
          apply wt_arguments.wt_arg_cons
          · rw [typeof_context hsame hhead]
            exact hcast
          · exact htail
      | wt_arg_extra _ _ hstrict => exact .wt_arg_extra _ _ hstrict
  | ctx_list_tail C e1 htail ih =>
      intro tyl hw
      cases hw with
      | wt_arg_cons _ _ ty tyl hcast htail =>
          exact .wt_arg_cons _ _ _ _ hcast (ih htail)
      | wt_arg_extra _ _ hstrict => exact .wt_arg_extra _ _ hstrict
  | _ => trivial

theorem wt_context {a a' : expr} (hsame : typeof a' = typeof a)
      {cenv : composite_env} {tenv : typenv} {kfrom kto : kind}
      {C : expr → expr} (hctx : context kfrom kto C)
      (hw : wt_expr_kind cenv tenv kto (C a))
      (hbase : wt_expr_kind cenv tenv kfrom a') :
      wt_expr_kind cenv tenv kto (C a') := by
    induction hctx using Csem.context.rec
        (motive_2 := fun C _ => wt_exprlist cenv tenv (C a) →
          wt_expr_kind cenv tenv kfrom a' →
          wt_exprlist cenv tenv (C a')) with
    | ctx_top => exact hbase
    | ctx_deref C ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Ederef r _ hwr hty =>
            apply wt_lvalue.wt_Ederef
            · exact ih hwr
            · rw [typeof_context hsame hinner]
              exact hty
    | ctx_field C f ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Efield r _ id attr co _ hwr hshape hco hmember =>
            apply wt_lvalue.wt_Efield
            · exact ih hwr
            · rw [typeof_context hsame hinner]
              exact hshape
            · exact hco
            · exact hmember
    | ctx_rvalof C ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Evalof l hl =>
            have hl' := ih hl
            rw [← typeof_context hsame hinner]
            exact .wt_Evalof _ hl'
    | ctx_addrof C ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Eaddrof l hl =>
            have hl' := ih hl
            rw [← typeof_context hsame hinner]
            exact .wt_Eaddrof _ hl'
    | ctx_unop C op ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Eunop _ r _ hwr hty =>
            apply wt_rvalue.wt_Eunop
            · exact ih hwr
            · rw [typeof_context hsame hinner]
              exact hty
    | ctx_binop_left C op e2 ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Ebinop _ r1 r2 _ hw1 hw2 hty =>
            apply wt_rvalue.wt_Ebinop
            · exact ih hw1
            · exact hw2
            · rw [typeof_context hsame hinner]
              exact hty
    | ctx_binop_right C op e1 ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Ebinop _ r1 r2 _ hw1 hw2 hty =>
            apply wt_rvalue.wt_Ebinop
            · exact hw1
            · exact ih hw2
            · rw [typeof_context hsame hinner]
              exact hty
    | ctx_cast C ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Ecast r _ hwr hcast =>
            apply wt_rvalue.wt_Ecast
            · exact ih hwr
            · rw [typeof_context hsame hinner]
              exact hcast
    | ctx_seqand C r2 ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Eseqand r1 r2 hw1 hw2 hb1 hb2 =>
            apply wt_rvalue.wt_Eseqand
            · exact ih hw1
            · exact hw2
            · rw [typeof_context hsame hinner]
              exact hb1
            · exact hb2
    | ctx_seqor C r2 ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Eseqor r1 r2 hw1 hw2 hb1 hb2 =>
            apply wt_rvalue.wt_Eseqor
            · exact ih hw1
            · exact hw2
            · rw [typeof_context hsame hinner]
              exact hb1
            · exact hb2
    | ctx_condition C r2 r3 ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Econdition r1 r2 r3 _ hw1 hw2 hw3 hb hc2 hc3 =>
            apply wt_rvalue.wt_Econdition
            · exact ih hw1
            · exact hw2
            · exact hw3
            · rw [typeof_context hsame hinner]
              exact hb
            · exact hc2
            · exact hc3
    | ctx_assign_left C e2 ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Eassign l r hl hr hcast =>
            rw [← typeof_context hsame hinner]
            apply wt_rvalue.wt_Eassign
            · exact ih hl
            · exact hr
            · rw [typeof_context hsame hinner]
              exact hcast
    | ctx_assign_right C e1 ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Eassign l r hl hr hcast =>
            apply wt_rvalue.wt_Eassign
            · exact hl
            · exact ih hr
            · rw [typeof_context hsame hinner]
              exact hcast
    | ctx_assignop_left C op e2 tyres ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Eassignop op l r tyres hl hr hty hcast =>
            rw [← typeof_context hsame hinner]
            apply wt_rvalue.wt_Eassignop
            · exact ih hl
            · exact hr
            · rw [typeof_context hsame hinner]
              exact hty
            · rw [typeof_context hsame hinner]
              exact hcast
    | ctx_assignop_right C op e1 tyres ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Eassignop op l r tyres hl hr hty hcast =>
            apply wt_rvalue.wt_Eassignop
            · exact hl
            · exact ih hr
            · rw [typeof_context hsame hinner]
              exact hty
            · exact hcast
    | ctx_postincr C id ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Epostincr id l tyres hl hty hcast =>
            rw [← typeof_context hsame hinner]
            apply wt_rvalue.wt_Epostincr
            · exact ih hl
            · rw [typeof_context hsame hinner]
              exact hty
            · rw [typeof_context hsame hinner]
              exact hcast
    | ctx_call_left C el ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Ecall fn args tyargs tyres cc hfn hargs hclass hwargs =>
            apply wt_rvalue.wt_Ecall
            · exact ih hfn
            · exact hargs
            · rw [typeof_context hsame hinner]
              exact hclass
            · exact hwargs
    | ctx_call_right C e1 ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Ecall fn args tyargs tyres cc hfn hargs hclass hwargs =>
            apply wt_rvalue.wt_Ecall
            · exact hfn
            · exact ih hargs hbase
            · exact hclass
            · exact wt_arguments_context hsame hinner hwargs
    | ctx_builtin C ef tyargs ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Ebuiltin ef tyargs args ty hargs hwargs hdecor =>
            apply wt_rvalue.wt_Ebuiltin
            · exact ih hargs hbase
            · exact wt_arguments_context hsame hinner hwargs
            · exact hdecor
    | ctx_comma C e2 ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Ecomma r1 r2 hw1 hw2 =>
            apply wt_rvalue.wt_Ecomma
            · exact ih hw1
            · exact hw2
    | ctx_paren C tycast ty hinner ih =>
        simp only [wt_expr_kind] at hw ⊢
        cases hw with
        | wt_Eparen r tycast ty hwr hcast hsub =>
            apply wt_rvalue.wt_Eparen
            · exact ih hwr
            · rw [typeof_context hsame hinner]
              exact hcast
            · exact hsub
    | ctx_list_head C el hinner ih =>
        cases ‹wt_exprlist cenv tenv _› with
        | wt_Econs r rl hhead htail =>
            exact .wt_Econs _ _ (ih hhead) htail
    | ctx_list_tail C e1 hinner ih =>
        cases ‹wt_exprlist cenv tenv _› with
        | wt_Econs r rl hhead htail =>
            exact .wt_Econs _ _ hhead (ih htail hbase)

theorem wt_contextlist {a a' : expr} (hsame : typeof a' = typeof a)
      {cenv : composite_env} {tenv : typenv} {kfrom : kind}
      {C : expr → exprlist} (hctx : contextlist kfrom C)
      (hw : wt_exprlist cenv tenv (C a))
      (hbase : wt_expr_kind cenv tenv kfrom a') :
      wt_exprlist cenv tenv (C a') := by
    induction hctx using Csem.contextlist.rec
        (motive_1 := fun _ _ _ => True) with
    | ctx_list_head C el hinner ih =>
        cases hw with
        | wt_Econs r rl hhead htail =>
            exact .wt_Econs _ _ (wt_context hsame hinner hhead hbase) htail
    | ctx_list_tail C e1 hinner ih =>
        cases hw with
        | wt_Econs r rl hhead htail =>
            exact .wt_Econs _ _ hhead (ih htail)
    | _ => trivial

end WT_CONTEXT

private theorem wt_select_switch_default_aux {ce : composite_env} {e : typenv}
    {rt : Ctypes.type} {sl : labeled_statements}
    (hw : wt_lblstmts ce e rt sl) :
    wt_lblstmts ce e rt (select_switch_default sl) := by
  cases hw with
  | wt_LSnil => exact .wt_LSnil
  | wt_LScons c s tail hstmt htail =>
      cases c with
      | none => exact .wt_LScons _ _ _ hstmt htail
      | some z => exact wt_select_switch_default_aux (sl := tail) htail
termination_by sl

private theorem wt_select_switch_case_aux (n : Int) {ce : composite_env}
    {e : typenv} {rt : Ctypes.type} {sl sl' : labeled_statements}
    (hw : wt_lblstmts ce e rt sl)
    (hfind : select_switch_case n sl = some sl') :
    wt_lblstmts ce e rt sl' := by
  cases hw with
  | wt_LSnil => simp [select_switch_case] at hfind
  | wt_LScons c s tail hstmt htail =>
      cases c with
      | none => exact wt_select_switch_case_aux n (sl := tail) htail hfind
      | some z =>
          simp only [select_switch_case] at hfind
          split at hfind
          · cases hfind
            exact .wt_LScons _ _ _ hstmt htail
          · exact wt_select_switch_case_aux n (sl := tail) htail hfind
termination_by sl

theorem wt_select_switch (n : Int) {ce : composite_env} {e : typenv}
    {rt : Ctypes.type} {sl : labeled_statements}
    (hw : wt_lblstmts ce e rt sl) :
    wt_lblstmts ce e rt (select_switch n sl) := by
  unfold select_switch
  cases hfind : select_switch_case n sl with
  | none => exact wt_select_switch_default_aux hw
  | some sl' => exact wt_select_switch_case_aux n hw hfind

theorem wt_seq_of_ls {ce : composite_env} {e : typenv} {rt : Ctypes.type}
    {sl : labeled_statements} (hw : wt_lblstmts ce e rt sl) :
    wt_stmt ce e rt (seq_of_labeled_statement sl) := by
  cases hw with
  | wt_LSnil => exact .wt_Sskip
  | wt_LScons c s tail hstmt htail =>
      exact .wt_Ssequence _ _ hstmt (wt_seq_of_ls (sl := tail) htail)
termination_by sl

section PRESERVATION

variable (prog : Csyntax.program)

mutual
  inductive wt_expr_cont : typenv → Csyntax.function → cont → Prop where
    | wt_Kdo (te f k) : wt_stmt_cont te f k →
        wt_expr_cont te f (.Kdo k)
    | wt_Kifthenelse (te f s1 s2 k) : wt_stmt_cont te f k →
        wt_stmt (globalenv prog) te f.fn_return s1 →
        wt_stmt (globalenv prog) te f.fn_return s2 →
        wt_expr_cont te f (.Kifthenelse s1 s2 k)
    | wt_Kwhile1 (te f r s k) : wt_stmt_cont te f k →
        wt_rvalue (globalenv prog) te r →
        wt_stmt (globalenv prog) te f.fn_return s → wt_bool (typeof r) →
        wt_expr_cont te f (.Kwhile1 r s k)
    | wt_Kdowhile2 (te f r s k) : wt_stmt_cont te f k →
        wt_rvalue (globalenv prog) te r →
        wt_stmt (globalenv prog) te f.fn_return s → wt_bool (typeof r) →
        wt_expr_cont te f (.Kdowhile2 r s k)
    | wt_Kfor2 (te f r s2 s3 k) : wt_stmt_cont te f k →
        wt_rvalue (globalenv prog) te r →
        wt_stmt (globalenv prog) te f.fn_return s2 →
        wt_stmt (globalenv prog) te f.fn_return s3 →
        classify_bool (typeof r) ≠ .bool_default →
        wt_expr_cont te f (.Kfor2 r s2 s3 k)
    | wt_Kswitch1 (te f ls k) : wt_stmt_cont te f k →
        wt_lblstmts (globalenv prog) te f.fn_return ls →
        wt_expr_cont te f (.Kswitch1 ls k)
    | wt_Kreturn (te f k) : wt_stmt_cont te f k →
        wt_expr_cont te f (.Kreturn k)

  inductive wt_stmt_cont : typenv → Csyntax.function → cont → Prop where
    | wt_Kseq (te f s k) : wt_stmt_cont te f k →
        wt_stmt (globalenv prog) te f.fn_return s →
        wt_stmt_cont te f (.Kseq s k)
    | wt_Kwhile2 (te f r s k) : wt_stmt_cont te f k →
        wt_rvalue (globalenv prog) te r →
        wt_stmt (globalenv prog) te f.fn_return s → wt_bool (typeof r) →
        wt_stmt_cont te f (.Kwhile2 r s k)
    | wt_Kdowhile1 (te f r s k) : wt_stmt_cont te f k →
        wt_rvalue (globalenv prog) te r →
        wt_stmt (globalenv prog) te f.fn_return s → wt_bool (typeof r) →
        wt_stmt_cont te f (.Kdowhile1 r s k)
    | wt_Kfor3 (te f r s2 s3 k) : wt_stmt_cont te f k →
        wt_rvalue (globalenv prog) te r →
        wt_stmt (globalenv prog) te f.fn_return s2 →
        wt_stmt (globalenv prog) te f.fn_return s3 → wt_bool (typeof r) →
        wt_stmt_cont te f (.Kfor3 r s2 s3 k)
    | wt_Kfor4 (te f r s2 s3 k) : wt_stmt_cont te f k →
        wt_rvalue (globalenv prog) te r →
        wt_stmt (globalenv prog) te f.fn_return s2 →
        wt_stmt (globalenv prog) te f.fn_return s3 → wt_bool (typeof r) →
        wt_stmt_cont te f (.Kfor4 r s2 s3 k)
    | wt_Kswitch2 (te f k) : wt_stmt_cont te f k →
        wt_stmt_cont te f (.Kswitch2 k)
    | wt_Kstop' (te f) : wt_stmt_cont te f .Kstop
    | wt_Kcall' (te f f' e C ty k) : wt_call_cont (.Kcall f' e C ty k) ty →
        ty = f.fn_return → wt_stmt_cont te f (.Kcall f' e C ty k)

  inductive wt_call_cont : cont → Ctypes.type → Prop where
    | wt_Kstop (ty) : wt_call_cont .Kstop ty
    | wt_Kcall (te f e C ty k) : wt_expr_cont te f k →
        wt_stmt (globalenv prog) te f.fn_return f.fn_body →
        (∀ v, wt_val v ty →
          wt_rvalue (globalenv prog) te (C (.Eval v ty))) →
        wt_call_cont (.Kcall f e C ty k) ty
end

theorem is_wt_call_cont {te : typenv} {f : Csyntax.function} {k : cont}
    (hcall : is_call_cont k) (hw : wt_stmt_cont prog te f k) :
    wt_call_cont prog k f.fn_return := by
  cases hw <;> simp [is_call_cont] at hcall
  · exact .wt_Kstop _
  · rename_i hcont heq
    simpa [heq] using hcont

theorem wt_call_cont_stmt_cont {te : typenv} {f : Csyntax.function} {k : cont}
    (hw : wt_call_cont prog k f.fn_return) : wt_stmt_cont prog te f k := by
  cases hw with
  | wt_Kstop => exact .wt_Kstop' _ _
  | wt_Kcall te' f' e C ty k hwk hwbody hplug =>
      exact .wt_Kcall' _ _ _ _ _ _ _
        (.wt_Kcall _ _ _ _ _ _ hwk hwbody hplug) rfl

theorem call_cont_wt {te : typenv} {f : Csyntax.function} {k : cont}
    (hw : wt_stmt_cont prog te f k) :
    wt_call_cont prog (call_cont k) f.fn_return := by
  induction hw using wt_stmt_cont.rec
      (motive_1 := fun _ _ _ _ => True)
      (motive_3 := fun _ _ _ => True) with
  | wt_Kseq te f s k hwk hstmt ih
  | wt_Kwhile2 te f r s k hwk hwr hstmt hbool ih
  | wt_Kdowhile1 te f r s k hwk hwr hstmt hbool ih
  | wt_Kfor3 te f r s2 s3 k hwk hwr hw2 hw3 hbool ih
  | wt_Kfor4 te f r s2 s3 k hwk hwr hw2 hw3 hbool ih
  | wt_Kswitch2 te f k hwk ih => simpa [call_cont] using ih
  | wt_Kstop' => exact .wt_Kstop _
  | wt_Kcall' te f f' e C ty k hcall heq ih => simpa [call_cont, heq] using hcall
  | _ => trivial

theorem call_cont_wt' {te : typenv} {f : Csyntax.function} {k : cont}
    (hw : wt_stmt_cont prog te f k) :
    wt_stmt_cont prog te f (call_cont k) := by
  exact wt_call_cont_stmt_cont prog (call_cont_wt prog hw)

def fundef_return : Csyntax.fundef → Ctypes.type
  | .Internal f => f.fn_return
  | .External _ _ tres _ => tres

theorem wt_find_funct (WTPROG : wt_program prog) {v : Val}
    {fd : Csyntax.fundef}
    (hfind : Genv.find_funct (globalenv prog).genv_genv v = some fd) :
    wt_fundef (globalenv prog) (bind_globdef (PTree.empty Ctypes.type)
      prog.prog_defs) fd := by
  cases WTPROG with
  | wt_program_intro hall =>
      exact Genv.find_funct_prop _ (Ctypes.program_of_program prog) hall
        (by simpa [globalenv] using hfind)

inductive wt_state : state → Prop where
  | wt_stmt_state (f s k e m te)
      (hwk : wt_stmt_cont prog te f k)
      (hwbody : wt_stmt (globalenv prog) te f.fn_return f.fn_body)
      (hwstmt : wt_stmt (globalenv prog) te f.fn_return s) :
      wt_state (.State f s k e m)
  | wt_expr_state (f r k e m te)
      (hwk : wt_expr_cont prog te f k)
      (hwbody : wt_stmt (globalenv prog) te f.fn_return f.fn_body)
      (hwexpr : wt_rvalue (globalenv prog) te r) :
      wt_state (.ExprState f r k e m)
  | wt_call_state (b fd vargs k m)
      (hwk : wt_call_cont prog k (fundef_return fd))
      (hwfd : wt_fundef (globalenv prog)
        (bind_globdef (PTree.empty Ctypes.type) prog.prog_defs) fd)
      (hfind : Genv.find_funct (globalenv prog).genv_genv b = some fd) :
      wt_state (.Callstate fd vargs k m)
  | wt_return_state (v k m ty)
      (hwk : wt_call_cont prog k ty) (hwval : wt_val v ty) :
      wt_state (.Returnstate v k m)
  | wt_stuck_state : wt_state .Stuckstate

theorem wt_find_label (lbl : label) {e : typenv} {f : Csyntax.function}
    {s : statement} (hw : wt_stmt (globalenv prog) e f.fn_return s)
    {k : cont} {s' : statement} {k' : cont}
    (hfind : find_label lbl s k = some (s', k'))
    (hwk : wt_stmt_cont prog e f k) :
    wt_stmt (globalenv prog) e f.fn_return s' ∧
      wt_stmt_cont prog e f k' := by
  revert k s' k'
  induction hw using wt_stmt.rec
      (motive_2 := fun ls _ => ∀ k s' k',
        find_label_ls lbl ls k = some (s', k') →
        wt_stmt_cont prog e f k →
        wt_stmt (globalenv prog) e f.fn_return s' ∧
          wt_stmt_cont prog e f k') with
  | wt_Sskip
  | wt_Sdo
  | wt_Sbreak
  | wt_Scontinue
  | wt_Sreturn_none
  | wt_Sreturn_some
  | wt_Sgoto =>
      intro k s' k' hfind hwk
      simp [find_label] at hfind
  | wt_Ssequence s1 s2 hw1 hw2 ih1 ih2 =>
      intro k s' k' hfind hwk
      cases hfirst : find_label lbl s1 (.Kseq s2 k) with
      | none =>
          simp only [find_label, hfirst] at hfind
          exact ih2 (k := k) (s' := s') (k' := k') hfind hwk
      | some sk =>
          rcases sk with ⟨sx, kx⟩
          simp only [find_label, hfirst] at hfind
          cases hfind
          exact ih1 (k := .Kseq s2 k) (s' := s') (k' := k') hfirst
            (.wt_Kseq _ _ _ _ hwk hw2)
  | wt_Sifthenelse r s1 s2 hwr hw1 hw2 hbool ih1 ih2 =>
      intro k s' k' hfind hwk
      cases hfirst : find_label lbl s1 k with
      | none =>
          simp only [find_label, hfirst] at hfind
          exact ih2 (k := k) (s' := s') (k' := k') hfind hwk
      | some sk =>
          rcases sk with ⟨sx, kx⟩
          simp only [find_label, hfirst] at hfind
          cases hfind
          exact ih1 (k := k) (s' := s') (k' := k') hfirst hwk
  | wt_Swhile r s hwr hwbody hbool ih =>
      intro k s' k' hfind hwk
      exact ih (k := .Kwhile2 r s k) (s' := s') (k' := k') hfind
        (.wt_Kwhile2 _ _ _ _ _ hwk hwr hwbody hbool)
  | wt_Sdowhile r s hwr hwbody hbool ih =>
      intro k s' k' hfind hwk
      exact ih (k := .Kdowhile1 r s k) (s' := s') (k' := k') hfind
        (.wt_Kdowhile1 _ _ _ _ _ hwk hwr hwbody hbool)
  | wt_Sfor init r iter body hwr hwinit hwiter hwbody hbool
      ihinit ihiter ihbody =>
      intro k s' k' hfind hwk
      have hwloop : wt_stmt (globalenv prog) e f.fn_return
          (.Sfor .Sskip r iter body) :=
        .wt_Sfor _ _ _ _ hwr .wt_Sskip hwiter hwbody hbool
      cases hinit : find_label lbl init
          (.Kseq (.Sfor .Sskip r iter body) k) with
      | some sk =>
          rcases sk with ⟨sx, kx⟩
          simp only [find_label, hinit] at hfind
          cases hfind
          exact ihinit (k := .Kseq (.Sfor .Sskip r iter body) k)
            (s' := s') (k' := k') hinit
            (.wt_Kseq _ _ _ _ hwk hwloop)
      | none =>
          cases hbodyfind : find_label lbl body (.Kfor3 r iter body k) with
          | some sk =>
              rcases sk with ⟨sx, kx⟩
              simp only [find_label, hinit, hbodyfind] at hfind
              cases hfind
              exact ihbody (k := .Kfor3 r iter body k)
                (s' := s') (k' := k') hbodyfind
                (.wt_Kfor3 _ _ _ _ _ _ hwk hwr hwiter hwbody hbool)
          | none =>
              simp only [find_label, hinit, hbodyfind] at hfind
              exact ihiter (k := .Kfor4 r iter body k)
                (s' := s') (k' := k') hfind
                (.wt_Kfor4 _ _ _ _ _ _ hwk hwr hwiter hwbody hbool)
  | wt_Sswitch r ls sg sz attr hwr hshape hwls ihls =>
      intro k s' k' hfind hwk
      exact ihls (.Kswitch2 k) s' k' hfind (.wt_Kswitch2 _ _ _ hwk)
  | wt_Slabel lbl0 body hwbody ih =>
      intro k s' k' hfind hwk
      simp only [find_label] at hfind
      split at hfind
      · cases hfind
        exact ⟨hwbody, hwk⟩
      · exact ih (k := k) (s' := s') (k' := k') hfind hwk
  | wt_LSnil =>
      rename_i k s' k' hfind hwk
      simp [find_label_ls] at hfind
  | wt_LScons c s tail hwstmt hwtail ihstmt ihtail =>
      rename_i k s' k' hfind hwk
      cases hstmtfind : find_label lbl s
          (.Kseq (seq_of_labeled_statement tail) k) with
      | some sk =>
          rcases sk with ⟨sx, kx⟩
          simp only [find_label_ls, hstmtfind] at hfind
          cases hfind
          exact ihstmt (k := .Kseq (seq_of_labeled_statement tail) k)
            (s' := s') (k' := k') hstmtfind
            (.wt_Kseq _ _ _ _ hwk (wt_seq_of_ls hwtail))
      | none =>
          simp only [find_label_ls, hstmtfind] at hfind
          exact ihtail k s' k' hfind hwk

theorem preservation_estep [ExternalCalls] (WTPROG : wt_program prog)
    {S S' : state} {t : Trace}
    (hstep : estep (globalenv prog) S t S') (hwstate : wt_state prog S) :
    wt_state prog S' := by
  cases hstep with
  | step_lred C f a k e m a' m' hred hctx =>
      cases hwstate with
      | wt_expr_state f r k e m te hwk hwbody hwexpr =>
          apply wt_state.wt_expr_state (te := te)
          · exact hwk
          · exact hwbody
          · apply wt_context (lred_same_type hred) hctx hwexpr
            exact wt_lred hred (wt_subexpr hctx hwexpr)
  | step_rred C f a k e m t a' m' hred hctx =>
      cases hwstate with
      | wt_expr_state f r k e m te hwk hwbody hwexpr =>
          apply wt_state.wt_expr_state (te := te)
          · exact hwk
          · exact hwbody
          · apply wt_context (rred_same_type hred) hctx hwexpr
            exact wt_rred hred (wt_subexpr hctx hwexpr)
  | step_call C f a k e m fd vargs ty hred hctx =>
      cases hwstate with
      | wt_expr_state f r k e m te hwk hwbody hwexpr =>
          have hwa : wt_rvalue (globalenv prog) te a := wt_subexpr hctx hwexpr
          cases hred with
          | red_call vf tyf m tyargs tyres cconv el ty fd vargs hfind hargs
              htype hclass =>
              cases hwa with
              | wt_Ecall fn args tyargs' tyres' cconv' hwfn hwargs
                  hclass' hwarguments =>
                  have htyres : tyres = ty := by
                    simp only [typeof] at hclass'
                    rw [hclass] at hclass'
                    cases hclass'
                    rfl
                  have hret : fundef_return fd = ty := by
                    cases fd with
                    | Internal fn =>
                        simp [type_of_fundef, type_of_function] at htype
                        exact htype.2.1.trans htyres
                    | External ef args res cc =>
                        simp [type_of_fundef] at htype
                        exact htype.2.1.trans htyres
                  apply wt_state.wt_call_state
                  · rw [hret]
                    apply wt_call_cont.wt_Kcall
                    · exact hwk
                    · exact hwbody
                    · intro v hv
                      apply wt_context (a := .Ecall (.Eval vf tyf) el ty)
                        (a' := .Eval v ty) rfl hctx hwexpr
                      exact .wt_Eval v ty hv
                  · exact wt_find_funct prog WTPROG hfind
                  · exact hfind
  | step_stuck => exact .wt_stuck_state

theorem preservation_sstep [ExternalCalls]
    {S S' : state} {t : Trace}
    (hstep : sstep (globalenv prog) S t S') (hwstate : wt_state prog S) :
    wt_state prog S' := by
  cases hstep with
  | step_do_1 f x k e m =>
      cases hwstate with
      | wt_stmt_state f s k e m te hwk hwbody hwstmt =>
          cases hwstmt with
          | wt_Sdo r hwr =>
              exact .wt_expr_state _ _ _ _ _ te (.wt_Kdo _ _ _ hwk) hwbody hwr
  | step_do_2 f v ty k e m =>
      cases hwstate with
      | wt_expr_state f r k' e m te hwk hwbody hwexpr =>
          cases hwk with
          | wt_Kdo te f k hwk =>
              exact .wt_stmt_state _ _ _ _ _ te hwk hwbody .wt_Sskip
  | step_seq f s1 s2 k e m =>
      cases hwstate with
      | wt_stmt_state f s k e m te hwk hwbody hwstmt =>
          cases hwstmt with
          | wt_Ssequence s1 s2 hw1 hw2 =>
              exact .wt_stmt_state _ _ _ _ _ te
                (.wt_Kseq _ _ _ _ hwk hw2) hwbody hw1
  | step_skip_seq f s k e m =>
      cases hwstate with
      | wt_stmt_state f s0 k' e m te hwk hwbody hwstmt =>
          cases hwk with
          | wt_Kseq te f s k hwk hws =>
              exact .wt_stmt_state _ _ _ _ _ te hwk hwbody hws
  | step_continue_seq f s k e m =>
      cases hwstate with
      | wt_stmt_state f s0 k' e m te hwk hwbody hwstmt =>
          cases hwk with
          | wt_Kseq te f s k hwk hws =>
              exact .wt_stmt_state _ _ _ _ _ te hwk hwbody .wt_Scontinue
  | step_break_seq f s k e m =>
      cases hwstate with
      | wt_stmt_state f s0 k' e m te hwk hwbody hwstmt =>
          cases hwk with
          | wt_Kseq te f s k hwk hws =>
              exact .wt_stmt_state _ _ _ _ _ te hwk hwbody .wt_Sbreak
  | step_ifthenelse_1 f a s1 s2 k e m =>
      cases hwstate with
      | wt_stmt_state f s k e m te hwk hwbody hwstmt =>
          cases hwstmt with
          | wt_Sifthenelse r s1 s2 hwr hw1 hw2 hbool =>
              exact .wt_expr_state _ _ _ _ _ te
                (.wt_Kifthenelse _ _ _ _ _ hwk hw1 hw2) hwbody hwr
  | step_ifthenelse_2 f v ty s1 s2 k e m b hbool =>
      cases hwstate with
      | wt_expr_state f r k' e m te hwk hwbody hwexpr =>
          cases hwk with
          | wt_Kifthenelse te f s1 s2 k hwk hw1 hw2 =>
              cases b
              · exact .wt_stmt_state _ _ _ _ _ te hwk hwbody hw2
              · exact .wt_stmt_state _ _ _ _ _ te hwk hwbody hw1
  | step_while f r s k e m =>
      cases hwstate with
      | wt_stmt_state f stmt k e m te hwk hwbody hwstmt =>
          cases hwstmt with
          | wt_Swhile r s hwr hws hbool =>
              exact .wt_expr_state _ _ _ _ _ te
                (.wt_Kwhile1 _ _ _ _ _ hwk hwr hws hbool) hwbody hwr
  | step_while_false f v ty r s k e m hbool =>
      cases hwstate with
      | wt_expr_state f x k' e m te hwk hwbody hwexpr =>
          cases hwk with
          | wt_Kwhile1 te f r s k hwk hwr hws hwtbool =>
              exact .wt_stmt_state _ _ _ _ _ te hwk hwbody .wt_Sskip
  | step_while_true f v ty r s k e m hbool =>
      cases hwstate with
      | wt_expr_state f x k' e m te hwk hwbody hwexpr =>
          cases hwk with
          | wt_Kwhile1 te f r s k hwk hwr hws hwtbool =>
              exact .wt_stmt_state _ _ _ _ _ te
                (.wt_Kwhile2 _ _ _ _ _ hwk hwr hws hwtbool) hwbody hws
  | step_skip_or_continue_while f s0 r s k e m hkind =>
      cases hwstate with
      | wt_stmt_state f stmt k' e m te hwk hwbody hwstmt =>
          cases hwk with
          | wt_Kwhile2 te f r s k hwk hwr hws hbool =>
              exact .wt_stmt_state _ _ _ _ _ te hwk hwbody
                (.wt_Swhile _ _ hwr hws hbool)
  | step_break_while f r s k e m =>
      cases hwstate with
      | wt_stmt_state f stmt k' e m te hwk hwbody hwstmt =>
          cases hwk with
          | wt_Kwhile2 te f r s k hwk hwr hws hbool =>
              exact .wt_stmt_state _ _ _ _ _ te hwk hwbody .wt_Sskip
  | step_dowhile f r s k e m =>
      cases hwstate with
      | wt_stmt_state f stmt k e m te hwk hwbody hwstmt =>
          cases hwstmt with
          | wt_Sdowhile r s hwr hws hbool =>
              exact .wt_stmt_state _ _ _ _ _ te
                (.wt_Kdowhile1 _ _ _ _ _ hwk hwr hws hbool) hwbody hws
  | step_skip_or_continue_dowhile f s0 r s k e m hkind =>
      cases hwstate with
      | wt_stmt_state f stmt k' e m te hwk hwbody hwstmt =>
          cases hwk with
          | wt_Kdowhile1 te f r s k hwk hwr hws hbool =>
              exact .wt_expr_state _ _ _ _ _ te
                (.wt_Kdowhile2 _ _ _ _ _ hwk hwr hws hbool) hwbody hwr
  | step_dowhile_false f v ty r s k e m hbool =>
      cases hwstate with
      | wt_expr_state f x k' e m te hwk hwbody hwexpr =>
          cases hwk with
          | wt_Kdowhile2 te f r s k hwk hwr hws hwtbool =>
              exact .wt_stmt_state _ _ _ _ _ te hwk hwbody .wt_Sskip
  | step_dowhile_true f v ty r s k e m hbool =>
      cases hwstate with
      | wt_expr_state f x k' e m te hwk hwbody hwexpr =>
          cases hwk with
          | wt_Kdowhile2 te f r s k hwk hwr hws hwtbool =>
              exact .wt_stmt_state _ _ _ _ _ te hwk hwbody
                (.wt_Sdowhile _ _ hwr hws hwtbool)
  | step_break_dowhile f r s k e m =>
      cases hwstate with
      | wt_stmt_state f stmt k' e m te hwk hwbody hwstmt =>
          cases hwk with
          | wt_Kdowhile1 te f r s k hwk hwr hws hbool =>
              exact .wt_stmt_state _ _ _ _ _ te hwk hwbody .wt_Sskip
  | step_for_start f init r iter body k e m hnskip =>
      cases hwstate with
      | wt_stmt_state f stmt k e m te hwk hwfun hwstmt =>
          cases hwstmt with
          | wt_Sfor init r iter body hwr hwinit hwiter hwbody hbool =>
              have hwloop : wt_stmt (globalenv prog) te f.fn_return
                  (.Sfor .Sskip r iter body) :=
                .wt_Sfor _ _ _ _ hwr .wt_Sskip hwiter hwbody hbool
              exact .wt_stmt_state _ _ _ _ _ te
                (.wt_Kseq _ _ _ _ hwk hwloop) hwfun hwinit
  | step_for f r iter body k e m =>
      cases hwstate with
      | wt_stmt_state f stmt k e m te hwk hwfun hwstmt =>
          cases hwstmt with
          | wt_Sfor init r iter body hwr hwinit hwiter hwbody hbool =>
              exact .wt_expr_state _ _ _ _ _ te
                (.wt_Kfor2 _ _ _ _ _ _ hwk hwr hwiter hwbody hbool) hwfun hwr
  | step_for_false f v ty r iter body k e m hbool =>
      cases hwstate with
      | wt_expr_state f x k' e m te hwk hwfun hwexpr =>
          cases hwk with
          | wt_Kfor2 te f r iter body k hwk hwr hwiter hwbody hwtbool =>
              exact .wt_stmt_state _ _ _ _ _ te hwk hwfun .wt_Sskip
  | step_for_true f v ty r iter body k e m hbool =>
      cases hwstate with
      | wt_expr_state f x k' e m te hwk hwfun hwexpr =>
          cases hwk with
          | wt_Kfor2 te f r iter body k hwk hwr hwiter hwbody hwtbool =>
              exact .wt_stmt_state _ _ _ _ _ te
                (.wt_Kfor3 _ _ _ _ _ _ hwk hwr hwiter hwbody hwtbool)
                hwfun hwbody
  | step_skip_or_continue_for3 f x r iter body k e m hkind =>
      cases hwstate with
      | wt_stmt_state f stmt k' e m te hwk hwfun hwstmt =>
          cases hwk with
          | wt_Kfor3 te f r iter body k hwk hwr hwiter hwbody hbool =>
              exact .wt_stmt_state _ _ _ _ _ te
                (.wt_Kfor4 _ _ _ _ _ _ hwk hwr hwiter hwbody hbool)
                hwfun hwiter
  | step_break_for3 f r iter body k e m =>
      cases hwstate with
      | wt_stmt_state f stmt k' e m te hwk hwfun hwstmt =>
          cases hwk with
          | wt_Kfor3 te f r iter body k hwk hwr hwiter hwbody hbool =>
              exact .wt_stmt_state _ _ _ _ _ te hwk hwfun .wt_Sskip
  | step_skip_for4 f r iter body k e m =>
      cases hwstate with
      | wt_stmt_state f stmt k' e m te hwk hwfun hwstmt =>
          cases hwk with
          | wt_Kfor4 te f r iter body k hwk hwr hwiter hwbody hbool =>
              exact .wt_stmt_state _ _ _ _ _ te hwk hwfun
                (.wt_Sfor _ _ _ _ hwr .wt_Sskip hwiter hwbody hbool)
  | step_return_0 f k e m m' hfree =>
      cases hwstate with
      | wt_stmt_state f stmt k e m te hwk hwbody hwstmt =>
          exact .wt_return_state _ _ _ _ (call_cont_wt prog hwk)
            (.wt_val_undef f.fn_return)
  | step_return_1 f x k e m =>
      cases hwstate with
      | wt_stmt_state f stmt k e m te hwk hwbody hwstmt =>
          cases hwstmt with
          | wt_Sreturn_some r hwr hcast =>
              exact .wt_expr_state _ _ _ _ _ te (.wt_Kreturn _ _ _ hwk)
                hwbody hwr
  | step_return_2 f v1 ty k e m v2 m' hcast hfree =>
      cases hwstate with
      | wt_expr_state f r k' e m te hwk hwbody hwexpr =>
          cases hwk with
          | wt_Kreturn te f k hwk =>
              cases hwexpr with
              | wt_Eval v1 ty hwval =>
                  exact .wt_return_state _ _ _ _ (call_cont_wt prog hwk)
                    (pres_sem_cast hwval hcast)
  | step_skip_call f k e m m' hcall hfree =>
      cases hwstate with
      | wt_stmt_state f stmt k e m te hwk hwbody hwstmt =>
          exact .wt_return_state _ _ _ _ (is_wt_call_cont prog hcall hwk)
            (.wt_val_undef f.fn_return)
  | step_switch f r ls k e m =>
      cases hwstate with
      | wt_stmt_state f stmt k e m te hwk hwbody hwstmt =>
          cases hwstmt with
          | wt_Sswitch r ls sg sz attr hwr hshape hwls =>
              exact .wt_expr_state _ _ _ _ _ te
                (.wt_Kswitch1 _ _ _ _ hwk hwls) hwbody hwr
  | step_expr_switch f ty ls k e m v n hswitch =>
      cases hwstate with
      | wt_expr_state f r k' e m te hwk hwbody hwexpr =>
          cases hwk with
          | wt_Kswitch1 te f ls k hwk hwls =>
              exact .wt_stmt_state _ _ _ _ _ te (.wt_Kswitch2 _ _ _ hwk)
                hwbody (wt_seq_of_ls (wt_select_switch n hwls))
  | step_skip_break_switch f x k e m hkind =>
      cases hwstate with
      | wt_stmt_state f stmt k' e m te hwk hwbody hwstmt =>
          cases hwk with
          | wt_Kswitch2 te f k hwk =>
              exact .wt_stmt_state _ _ _ _ _ te hwk hwbody .wt_Sskip
  | step_continue_switch f k e m =>
      cases hwstate with
      | wt_stmt_state f stmt k' e m te hwk hwbody hwstmt =>
          cases hwk with
          | wt_Kswitch2 te f k hwk =>
              exact .wt_stmt_state _ _ _ _ _ te hwk hwbody .wt_Scontinue
  | step_label f lbl s k e m =>
      cases hwstate with
      | wt_stmt_state f stmt k e m te hwk hwbody hwstmt =>
          cases hwstmt with
          | wt_Slabel lbl s hws =>
              exact .wt_stmt_state _ _ _ _ _ te hwk hwbody hws
  | step_goto f lbl k e m s' k' hfind =>
      cases hwstate with
      | wt_stmt_state f stmt k e m te hwk hwbody hwstmt =>
          have hlabel := wt_find_label prog lbl hwbody hfind (call_cont_wt' prog hwk)
          exact .wt_stmt_state _ _ _ _ _ te hlabel.2 hwbody hlabel.1
  | step_internal_function f vargs k m e m1 m2 hnorepet halloc hbind =>
      cases hwstate with
      | wt_call_state b fd vargs k m hwk hwfd hfind =>
          cases hwfd with
          | wt_fundef_internal f hwfun =>
              cases hwfun with
              | wt_function_intro hwbody =>
                  let te := bind_vars
                    (bind_vars (bind_globdef (PTree.empty Ctypes.type)
                      prog.prog_defs) f.fn_params) f.fn_vars
                  exact .wt_stmt_state _ _ _ _ _ te
                    (wt_call_cont_stmt_cont prog hwk) hwbody hwbody
  | step_external_function ef targs tres cc vargs k m vres t m' hext =>
      cases hwstate with
      | wt_call_state b fd vargs k m hwk hwfd hfind =>
          cases hwfd with
          | wt_fundef_external ef targs tres cc hsig =>
              have hret : Val.has_rettype vres (rettype_of_type tres) := by
                rw [← hsig]
                exact external_call_well_typed_gen ef (globalenv prog) vargs
                  m t vres m' hext
              exact .wt_return_state _ _ _ _ hwk (has_rettype_wt_val hret)
  | step_returnstate v f e C ty k m =>
      cases hwstate with
      | wt_return_state v k' m ty' hwk hwval =>
          cases hwk with
          | wt_Kcall te f e C ty k hwcont hwbody hplug =>
              exact .wt_expr_state _ _ _ _ _ te hwcont hwbody (hplug v hwval)

theorem preservation [ExternalCalls] (WTPROG : wt_program prog)
    {S S' : state} {t : Trace} (hstep : step (globalenv prog) S t S')
    (hwstate : wt_state prog S) : wt_state prog S' := by
  rcases hstep with hestep | hsstep
  · exact preservation_estep prog WTPROG hestep hwstate
  · exact preservation_sstep prog hsstep hwstate

theorem wt_initial_state (WTPROG : wt_program prog) {S : state}
    (hinit : initial_state prog S) : wt_state prog S := by
  cases hinit with
  | initial_state_intro b fd m hmem hsymbol hfun htype =>
      have hfind : Genv.find_funct (globalenv prog).genv_genv
          (.Vptr b POfs.zero) = some fd := by
        rw [Genv.find_funct_find_funct_ptr]
        exact hfun
      exact .wt_call_state (.Vptr b POfs.zero) fd [] .Kstop m
        (.wt_Kstop _) (wt_find_funct prog WTPROG hfind) hfind

end PRESERVATION

private theorem cast_int_bool_of_wt (n : Int32) (sg : signedness)
    (hw : wt_int n .IBool sg) :
    (if I32.eq n I32.zero then I32.zero else I32.one) = n := by
  simp only [wt_int] at hw
  rcases hw with rfl | rfl <;> rfl

private theorem cast_int_int_of_wt (n : Int32) (sz : intsize)
    (sg : signedness) (hw : wt_int n sz sg) : cast_int_int sz sg n = n := by
  cases sz with
  | I8 => cases sg <;> simpa [wt_int, cast_int_int] using hw
  | I16 => cases sg <;> simpa [wt_int, cast_int_int] using hw
  | I32 => rfl
  | IBool => exact cast_int_bool_of_wt n sg hw

theorem sem_cast_already_typed {v : Val} {t1 t2 : Ctypes.type} {m : Mem}
    (hw : wt_val v t2) :
    sem_cast v t1 t2 m = some v ∨ sem_cast v t1 t2 m = none := by
  cases hw with
  | wt_val_int n sz sg a hn =>
      have hnorm := cast_int_int_of_wt n sz sg hn
      cases sz <;> cases t1
      all_goals try cases ‹floatsize›
      all_goals simp_all [sem_cast, classify_cast, Archi.ptr64]
      exact cast_int_bool_of_wt n sg hn
  | wt_val_ptr_int b ofs sg a hptr =>
      simp [Archi.ptr64] at hptr
  | wt_val_long n sg a =>
      cases t1
      all_goals try cases ‹floatsize›
      all_goals simp [sem_cast, classify_cast, Archi.ptr64]
  | wt_val_ptr_long b ofs sg a hptr =>
      cases t1
      all_goals try cases ‹floatsize›
      all_goals simp [sem_cast, classify_cast, Archi.ptr64]
  | wt_val_float f a =>
      cases t1
      all_goals try cases ‹floatsize›
      all_goals simp [sem_cast, classify_cast]
  | wt_val_single f a =>
      cases t1
      all_goals try cases ‹floatsize›
      all_goals simp [sem_cast, classify_cast]
  | wt_val_pointer b ofs ty a =>
      cases t1 <;> simp [sem_cast, classify_cast, Archi.ptr64]
  | wt_val_int_pointer n ty a hptr =>
      simp [Archi.ptr64] at hptr
  | wt_val_long_pointer n ty a hptr =>
      cases t1 <;> simp [sem_cast, classify_cast, Archi.ptr64]
  | wt_val_array b ofs ty sz a =>
      cases t1 <;> simp [sem_cast, classify_cast]
  | wt_val_function b ofs tyargs tyres cc =>
      cases t1 <;> simp [sem_cast, classify_cast]
  | wt_val_struct b ofs id a =>
      cases t1 <;> simp [sem_cast, classify_cast]
      exact Decidable.em _
  | wt_val_union b ofs id a =>
      cases t1 <;> simp [sem_cast, classify_cast]
      exact Decidable.em _
  | wt_val_undef ty =>
      generalize hcase : classify_cast t1 t2 = c
      cases c <;> simp [sem_cast, hcase]
  | wt_val_void v =>
      exact Or.inl rfl

theorem sem_cast_already_typed_idem {v : Val} {t1 t2 : Ctypes.type}
    {m : Mem} {v' : Val} (hcast : sem_cast v t1 t2 m = some v')
    (hw : wt_val v t2) : v' = v := by
  rcases sem_cast_already_typed hw with hsame | hnone
  · exact Option.some.inj (hcast.symm.trans hsame)
  · rw [hnone] at hcast
    contradiction

end Ctyping
end LCC
