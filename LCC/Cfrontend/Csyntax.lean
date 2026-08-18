/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/Csyntax.v`.

  This module defines the abstract syntax of CompCert C.  Expressions carry
  their C types, while function definitions and programs reuse the generic
  compilation-unit structures from `Ctypes`.
-/
import LCC.Cfrontend.Cop

namespace LCC
namespace Csyntax

open Ctypes Cop

/-! ## Expressions -/

mutual
  /-- `Csyntax.expr`. -/
  inductive expr : Type where
    | Eval (v : Val) (ty : Ctypes.type)
    | Evar (x : Ident) (ty : Ctypes.type)
    | Efield (l : expr) (f : Ident) (ty : Ctypes.type)
    | Evalof (l : expr) (ty : Ctypes.type)
    | Ederef (r : expr) (ty : Ctypes.type)
    | Eaddrof (l : expr) (ty : Ctypes.type)
    | Eunop (op : unary_operation) (r : expr) (ty : Ctypes.type)
    | Ebinop (op : binary_operation) (r₁ r₂ : expr) (ty : Ctypes.type)
    | Ecast (r : expr) (ty : Ctypes.type)
    | Eseqand (r₁ r₂ : expr) (ty : Ctypes.type)
    | Eseqor (r₁ r₂ : expr) (ty : Ctypes.type)
    | Econdition (r₁ r₂ r₃ : expr) (ty : Ctypes.type)
    | Esizeof (ty' ty : Ctypes.type)
    | Ealignof (ty' ty : Ctypes.type)
    | Eassign (l r : expr) (ty : Ctypes.type)
    | Eassignop (op : binary_operation) (l r : expr)
        (tyres ty : Ctypes.type)
    | Epostincr (id : incr_or_decr) (l : expr) (ty : Ctypes.type)
    | Ecomma (r₁ r₂ : expr) (ty : Ctypes.type)
    | Ecall (r₁ : expr) (rargs : exprlist) (ty : Ctypes.type)
    | Ebuiltin (ef : ExternalFunction) (tyargs : List Ctypes.type)
        (rargs : exprlist) (ty : Ctypes.type)
    | Eloc (b : Block) (ofs : Ptrofs) (bf : bitfield) (ty : Ctypes.type)
    | Eparen (r : expr) (tycast ty : Ctypes.type)

  /-- `Csyntax.exprlist`. -/
  inductive exprlist : Type where
    | Enil
    | Econs (r₁ : expr) (rl : exprlist)
end

/-- `Csyntax.Eindex`: derived array indexing. -/
def Eindex (r₁ r₂ : expr) (ty : Ctypes.type) : expr :=
  .Ederef (.Ebinop .Oadd r₁ r₂ (.Tpointer ty noattr)) ty

/-- `Csyntax.Epreincr`: derived pre-increment and pre-decrement. -/
def Epreincr (id : incr_or_decr) (l : expr) (ty : Ctypes.type) : expr :=
  .Eassignop
    (match id with
      | .Incr => .Oadd
      | .Decr => .Osub)
    l (.Eval (.Vint I32.one) type_int32s) (typeconv ty) ty

/-- `Csyntax.Eselection`: eager conditional selection. -/
def Eselection (r₁ r₂ r₃ : expr) (ty : Ctypes.type) : expr :=
  let t := inj_type (typ_of_type ty)
  let sg : Signature := ⟨[.Xint, t, t], t, cc_default⟩
  .Ebuiltin (.EF_builtin "__builtin_sel" sg)
    [type_bool, ty, ty]
    (.Econs r₁ (.Econs r₂ (.Econs r₃ .Enil))) ty

/-- `Csyntax.typeof`: the type annotation carried by an expression. -/
def typeof : expr → Ctypes.type
  | .Eval _ ty
  | .Evar _ ty
  | .Efield _ _ ty
  | .Evalof _ ty
  | .Ederef _ ty
  | .Eaddrof _ ty
  | .Eunop _ _ ty
  | .Ebinop _ _ _ ty
  | .Ecast _ ty
  | .Eseqand _ _ ty
  | .Eseqor _ _ ty
  | .Econdition _ _ _ ty
  | .Esizeof _ ty
  | .Ealignof _ ty
  | .Eassign _ _ ty
  | .Eassignop _ _ _ _ ty
  | .Epostincr _ _ ty
  | .Ecomma _ _ ty
  | .Ecall _ _ ty
  | .Ebuiltin _ _ _ ty
  | .Eloc _ _ _ ty
  | .Eparen _ _ ty => ty

/-! ## Statements -/

/-- `Csyntax.label`. -/
abbrev label := Ident

mutual
  /-- `Csyntax.statement`. -/
  inductive statement : Type where
    | Sskip
    | Sdo (r : expr)
    | Ssequence (first second : statement)
    | Sifthenelse (cond : expr) (ifso ifnot : statement)
    | Swhile (cond : expr) (body : statement)
    | Sdowhile (cond : expr) (body : statement)
    | Sfor (init : statement) (cond : expr) (iter body : statement)
    | Sbreak
    | Scontinue
    | Sreturn (result : Option expr)
    | Sswitch (arg : expr) (cases : labeled_statements)
    | Slabel (lbl : label) (body : statement)
    | Sgoto (lbl : label)

  /-- `Csyntax.labeled_statements`. -/
  inductive labeled_statements : Type where
    | LSnil
    | LScons (key : Option Int) (body : statement)
        (tail : labeled_statements)
end

/-! ## Functions and compilation units -/

/-- `Csyntax.function`. -/
structure function : Type where
  fn_return : Ctypes.type
  fn_callconv : CallingConvention
  fn_params : List (Ident × Ctypes.type)
  fn_vars : List (Ident × Ctypes.type)
  fn_body : statement

/-- `Csyntax.var_names`. -/
def var_names (vars : List (Ident × Ctypes.type)) : List Ident :=
  vars.map Prod.fst

/-- `Csyntax.fundef`. -/
abbrev fundef := Ctypes.fundef function

/-- `Csyntax.type_of_function`. -/
def type_of_function (f : function) : Ctypes.type :=
  .Tfunction (type_of_params f.fn_params) f.fn_return f.fn_callconv

/-- `Csyntax.type_of_fundef`. -/
def type_of_fundef : fundef → Ctypes.type
  | .Internal f => type_of_function f
  | .External _ args res cc => .Tfunction args res cc

/-- `Csyntax.program`. -/
abbrev program := Ctypes.program function

end Csyntax
end LCC
