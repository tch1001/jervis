/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/SimplLocals.v`.

  This pass lifts scalar locals whose addresses are never taken into Clight
  temporaries.
-/
import LCC.Cfrontend.Clight
import LCC.Lib.FSetAVLplus
import LCC.Driver.Compopts
import LCC.X86.Conventions1

namespace LCC
namespace SimplLocals

open Ctypes Cop Clight

namespace VSet

abbrev t := FSetAVLplus.t Pos
abbrev In (x : Pos) (s : t) := FSetAVLplus.In x s
abbrev empty : t := FSetAVLplus.empty
abbrev mem (x : Pos) (s : t) : Bool := FSetAVLplus.mem x s
abbrev add (x : Pos) (s : t) : t := FSetAVLplus.add x s
abbrev singleton (x : Pos) : t := FSetAVLplus.singleton x
abbrev union (left right : t) : t := FSetAVLplus.union left right

end VSet

abbrev compilenv := VSet.t

def is_liftable_var (cenv : compilenv) : expr → Option Ident
  | .Evar id _ => if VSet.mem id cenv then some id else none
  | _ => none

def make_cast (a : expr) (tto : Ctypes.type) : expr :=
  match classify_cast (typeof a) tto with
  | .cast_case_pointer
  | .cast_case_i2i .I32 _
  | .cast_case_f2f
  | .cast_case_s2s
  | .cast_case_l2l
  | .cast_case_struct ..
  | .cast_case_union ..
  | .cast_case_void => a
  | _ => .Ecast a tto

def Sdebug_temp (id : Ident) (ty : Ctypes.type) : statement :=
  .Sbuiltin none (.EF_debug (.xO .xH) id [typ_of_type ty])
    [typeconv ty] [.Etempvar id ty]

def Sdebug_var (id : Ident) (ty : Ctypes.type) : statement :=
  .Sbuiltin none (.EF_debug (.xI (.xO .xH)) id [Tptr])
    [.Tpointer ty noattr] [.Eaddrof (.Evar id ty) (.Tpointer ty noattr)]

def Sset_debug [CompilerOptions] (id : Ident) (ty : Ctypes.type)
    (a : expr) : statement :=
  if debug () then
    .Ssequence (.Sset id (make_cast a ty)) (Sdebug_temp id ty)
  else .Sset id (make_cast a ty)

def simpl_expr (cenv : compilenv) : expr → expr
  | a@(.Econst_int ..)
  | a@(.Econst_float ..)
  | a@(.Econst_single ..)
  | a@(.Econst_long ..)
  | a@(.Esizeof ..)
  | a@(.Ealignof ..) => a
  | .Evar id ty => if VSet.mem id cenv then .Etempvar id ty else .Evar id ty
  | .Etempvar id ty => .Etempvar id ty
  | .Ederef a ty => .Ederef (simpl_expr cenv a) ty
  | .Eaddrof a ty => .Eaddrof (simpl_expr cenv a) ty
  | .Eunop op a ty => .Eunop op (simpl_expr cenv a) ty
  | .Ebinop op a₁ a₂ ty =>
      .Ebinop op (simpl_expr cenv a₁) (simpl_expr cenv a₂) ty
  | .Ecast a ty => .Ecast (simpl_expr cenv a) ty
  | .Efield a field ty => .Efield (simpl_expr cenv a) field ty

def simpl_exprlist (cenv : compilenv) (args : List expr) : List expr :=
  args.map (simpl_expr cenv)

def check_temp (cenv : compilenv) (id : Ident) : Res Unit :=
  if VSet.mem id cenv then .error [.MSG "bad temporary ", .CTX id]
  else .ok ()

def check_opttemp (cenv : compilenv) : Option Ident → Res Unit
  | some id => check_temp cenv id
  | none => .ok ()

mutual
  def simpl_stmt [CompilerOptions] (cenv : compilenv) : statement → Res statement
    | .Sskip => .ok .Sskip
    | .Sassign lhs rhs =>
        match is_liftable_var cenv lhs with
        | some id => .ok (Sset_debug id (typeof lhs) (simpl_expr cenv rhs))
        | none => .ok (.Sassign (simpl_expr cenv lhs) (simpl_expr cenv rhs))
    | .Sset id rhs => do
        let _ ← check_temp cenv id
        .ok (.Sset id (simpl_expr cenv rhs))
    | .Scall dst fn args => do
        let _ ← check_opttemp cenv dst
        .ok (.Scall dst (simpl_expr cenv fn) (simpl_exprlist cenv args))
    | .Sbuiltin dst ef tyargs args => do
        let _ ← check_opttemp cenv dst
        .ok (.Sbuiltin dst ef tyargs (simpl_exprlist cenv args))
    | .Ssequence first second => do
        let first' ← simpl_stmt cenv first
        let second' ← simpl_stmt cenv second
        .ok (.Ssequence first' second')
    | .Sifthenelse cond ifso ifnot => do
        let ifso' ← simpl_stmt cenv ifso
        let ifnot' ← simpl_stmt cenv ifnot
        .ok (.Sifthenelse (simpl_expr cenv cond) ifso' ifnot')
    | .Sloop body iter => do
        let body' ← simpl_stmt cenv body
        let iter' ← simpl_stmt cenv iter
        .ok (.Sloop body' iter')
    | .Sbreak => .ok .Sbreak
    | .Scontinue => .ok .Scontinue
    | .Sreturn result => .ok (.Sreturn (result.map (simpl_expr cenv)))
    | .Sswitch arg cases => do
        let cases' ← simpl_lblstmt cenv cases
        .ok (.Sswitch (simpl_expr cenv arg) cases')
    | .Slabel lbl body => do
        let body' ← simpl_stmt cenv body
        .ok (.Slabel lbl body')
    | .Sgoto lbl => .ok (.Sgoto lbl)

  def simpl_lblstmt [CompilerOptions] (cenv : compilenv) :
      labeled_statements → Res labeled_statements
    | .LSnil => .ok .LSnil
    | .LScons key body tail => do
        let body' ← simpl_stmt cenv body
        let tail' ← simpl_lblstmt cenv tail
        .ok (.LScons key body' tail')
end

def store_params (cenv : compilenv) :
    List (Ident × Ctypes.type) → statement → statement
  | [], s => s
  | (id, ty) :: params, s =>
      if VSet.mem id cenv then
        if parameter_needs_normalization (argtype_of_type ty) then
          .Ssequence (.Sset id (make_cast (.Etempvar id ty) ty))
            (store_params cenv params s)
        else store_params cenv params s
      else
        .Ssequence (.Sassign (.Evar id ty) (.Etempvar id ty))
          (store_params cenv params s)

def addr_taken_expr : expr → VSet.t
  | .Econst_int .. | .Econst_float .. | .Econst_single .. | .Econst_long ..
  | .Evar .. | .Etempvar .. | .Esizeof .. | .Ealignof .. => VSet.empty
  | .Ederef a _ => addr_taken_expr a
  | .Eaddrof (.Evar id _) _ => VSet.singleton id
  | .Eaddrof a _ => addr_taken_expr a
  | .Eunop _ a _ => addr_taken_expr a
  | .Ebinop _ a₁ a₂ _ => VSet.union (addr_taken_expr a₁) (addr_taken_expr a₂)
  | .Ecast a _ => addr_taken_expr a
  | .Efield a _ _ => addr_taken_expr a

def addr_taken_exprlist : List expr → VSet.t
  | [] => VSet.empty
  | a :: args => VSet.union (addr_taken_expr a) (addr_taken_exprlist args)

mutual
  def addr_taken_stmt : statement → VSet.t
    | .Sskip | .Sbreak | .Scontinue | .Sreturn none | .Sgoto _ => VSet.empty
    | .Sassign lhs rhs => VSet.union (addr_taken_expr lhs) (addr_taken_expr rhs)
    | .Sset _ rhs => addr_taken_expr rhs
    | .Scall _ fn args =>
        VSet.union (addr_taken_expr fn) (addr_taken_exprlist args)
    | .Sbuiltin _ _ _ args => addr_taken_exprlist args
    | .Ssequence first second | .Sloop first second =>
        VSet.union (addr_taken_stmt first) (addr_taken_stmt second)
    | .Sifthenelse cond ifso ifnot =>
        VSet.union (addr_taken_expr cond)
          (VSet.union (addr_taken_stmt ifso) (addr_taken_stmt ifnot))
    | .Sreturn (some arg) => addr_taken_expr arg
    | .Sswitch arg cases =>
        VSet.union (addr_taken_expr arg) (addr_taken_lblstmt cases)
    | .Slabel _ body => addr_taken_stmt body

  def addr_taken_lblstmt : labeled_statements → VSet.t
    | .LSnil => VSet.empty
    | .LScons _ body tail =>
        VSet.union (addr_taken_stmt body) (addr_taken_lblstmt tail)
end

def add_local_variable (atk : VSet.t) (idTy : Ident × Ctypes.type)
    (cenv : compilenv) : compilenv :=
  match idTy with
  | (id, ty) =>
      match access_mode ty with
      | .By_value _ => if VSet.mem id atk then cenv else VSet.add id cenv
      | _ => cenv

def cenv_for (f : function) : compilenv :=
  let atk := addr_taken_stmt f.fn_body
  (f.fn_params ++ f.fn_vars).foldr (add_local_variable atk) VSet.empty

def add_debug_var (idTy : Ident × Ctypes.type) (s : statement) : statement :=
  .Ssequence (Sdebug_var idTy.1 idTy.2) s

def add_debug_vars [CompilerOptions] (vars : List (Ident × Ctypes.type))
    (s : statement) : statement :=
  if debug () then vars.foldr add_debug_var s else s

def add_debug_param (idTy : Ident × Ctypes.type) (s : statement) : statement :=
  .Ssequence (Sdebug_temp idTy.1 idTy.2) s

def add_debug_params [CompilerOptions] (params : List (Ident × Ctypes.type))
    (s : statement) : statement :=
  if debug () then params.foldr add_debug_param s else s

def remove_lifted (cenv : compilenv) (vars : List (Ident × Ctypes.type)) :=
  vars.filter fun idTy => !(VSet.mem idTy.1 cenv)

def add_lifted (cenv : compilenv) (vars₁ vars₂ : List (Ident × Ctypes.type)) :=
  vars₁.filter (fun idTy => VSet.mem idTy.1 cenv) ++ vars₂

def transf_function [CompilerOptions] (f : function) : Res function := do
  let cenv := cenv_for f
  if !decide (ListDisjoint (var_names f.fn_params) (var_names f.fn_temps)) then
    Res.assertionFailed
  else
    let body' ← simpl_stmt cenv f.fn_body
    let vars' := remove_lifted cenv (f.fn_params ++ f.fn_vars)
    let temps' := add_lifted cenv f.fn_vars f.fn_temps
    .ok
      { fn_return := f.fn_return
        fn_callconv := f.fn_callconv
        fn_params := f.fn_params
        fn_vars := vars'
        fn_temps := temps'
        fn_body := add_debug_params f.fn_params
          (store_params cenv f.fn_params (add_debug_vars vars' body')) }

def transf_fundef [CompilerOptions] : fundef → Res fundef
  | .Internal f => do
      let tf ← transf_function f
      .ok (.Internal tf)
  | .External ef args res cc => .ok (.External ef args res cc)

def transf_program [CompilerOptions] (p : program) : Res program := do
  let p₁ ← transform_partial_program transf_fundef
    (Ctypes.program_of_program p)
  .ok
    { prog_defs := p₁.prog_defs
      prog_public := p₁.prog_public
      prog_main := p₁.prog_main
      prog_types := p.prog_types
      prog_comp_env := p.prog_comp_env
      prog_comp_env_eq := p.prog_comp_env_eq }

end SimplLocals
end LCC
