/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/SimplExpr.v`.

  Translation from CompCert C to Clight.  Side effects are pulled out of
  expressions and emitted as Clight statements.
-/
import LCC.Cfrontend.Csyntax
import LCC.Cfrontend.Clight

namespace LCC
namespace SimplExpr

open Ctypes Cop

abbrev expr := Clight.expr
abbrev statement := Clight.statement
abbrev labeled_statements := Clight.labeled_statements
abbrev function := Clight.function
abbrev fundef := Clight.fundef
abbrev program := Clight.program

structure generator : Type where
  gen_next : Ident
  gen_trail : List (Ident × Ctypes.type)

inductive result (A : Type) (g : generator) : Type where
  | Err (message : Errmsg)
  | Res (value : A) (next : generator)
      (hnext : Pos.le g.gen_next next.gen_next)

abbrev mon (A : Type) := (g : generator) → result A g

def ret {A : Type} (value : A) : mon A :=
  fun g => .Res value g (Pos.le_refl g.gen_next)

def error {A : Type} (message : Errmsg) : mon A :=
  fun _ => .Err message

def bind {A B : Type} (x : mon A) (f : A → mon B) : mon B :=
  fun g =>
    match x g with
    | .Err message => .Err message
    | .Res value g' hnext =>
        match f value g' with
        | .Err message => .Err message
        | .Res value' g'' hnext' =>
            .Res value' g'' (Pos.le_trans hnext hnext')

def bind2 {A B C : Type} (x : mon (A × B))
    (f : A → B → mon C) : mon C :=
  bind x fun value => f value.1 value.2

instance : Monad mon where
  pure := @ret
  bind := @bind

class FreshIdentOracle : Type where
  first_unused_ident : Unit → Ident

def first_unused_ident [FreshIdentOracle] : Unit → Ident :=
  FreshIdentOracle.first_unused_ident

def initial_generator [FreshIdentOracle] (x : Unit) : generator :=
  { gen_next := first_unused_ident x, gen_trail := [] }

def gensym (ty : Ctypes.type) : mon Ident :=
  fun g =>
    .Res g.gen_next
      { gen_next := g.gen_next.succ
        gen_trail := (g.gen_next, ty) :: g.gen_trail }
      (Pos.le_succ g.gen_next)

def makeseq_rec : statement → List statement → statement
  | s, [] => s
  | s, s' :: tail => makeseq_rec (.Ssequence s s') tail

def makeseq (statements : List statement) : statement :=
  makeseq_rec .Sskip statements

section Translation

variable (ce : composite_env)

def eval_simpl_expr : expr → Option Val
  | .Econst_int value _ => some (.Vint value)
  | .Econst_float value _ => some (.Vfloat value)
  | .Econst_single value _ => some (.Vsingle value)
  | .Econst_long value _ => some (.Vlong value)
  | .Ecast arg ty => do
      let value ← eval_simpl_expr arg
      sem_cast value (Clight.typeof arg) ty Mem.empty
  | _ => none

def makeif (arg : expr) (ifso ifnot : statement) : statement :=
  match eval_simpl_expr arg with
  | some value =>
      match bool_val value (Clight.typeof arg) Mem.empty with
      | some true => ifso
      | some false => ifnot
      | none => .Sifthenelse arg ifso ifnot
  | none => .Sifthenelse arg ifso ifnot

def Ederef' (arg : expr) (ty : Ctypes.type) : expr :=
  match arg with
  | .Eaddrof inner _ =>
      if ty = Clight.typeof inner then inner else .Ederef arg ty
  | _ => .Ederef arg ty

def Eaddrof' (arg : expr) (ty : Ctypes.type) : expr :=
  match arg with
  | .Ederef inner _ =>
      if ty = Clight.typeof inner then inner else .Eaddrof arg ty
  | _ => .Eaddrof arg ty

def transl_incrdecr (kind : incr_or_decr) (arg : expr)
    (ty : Ctypes.type) : expr :=
  match kind with
  | .Incr =>
      .Ebinop .Oadd arg (.Econst_int I32.one type_int32s)
        (incrdecr_type ty)
  | .Decr =>
      .Ebinop .Osub arg (.Econst_int I32.one type_int32s)
        (incrdecr_type ty)

def is_bitfield_access_aux
    (fn : composite_env → Ident → members → Res (Int × bitfield))
    (id field : Ident) : mon bitfield :=
  match PTree.get id ce with
  | none => error [.MSG "unknown composite ", .CTX id]
  | some co =>
      match fn ce field co.co_members with
      | .ok (_, bf) => ret bf
      | .error _ => error [.MSG "unknown field ", .CTX field]

def is_bitfield_access (lvalue : expr) : mon bitfield :=
  match lvalue with
  | .Efield record field _ =>
      match Clight.typeof record with
      | .Tstruct id _ => is_bitfield_access_aux ce field_offset id field
      | .Tunion id _ => is_bitfield_access_aux ce union_field_offset id field
      | _ => error (msg "is_bitfield_access")
  | _ => ret .Full

def chunk_for_volatile_type (ty : Ctypes.type)
    (bf : bitfield) : Option MemoryChunk :=
  if type_is_volatile ty then
    match access_mode ty with
    | .By_value chunk =>
        match bf with
        | .Full => some chunk
        | .Bits .. => none
    | _ => none
  else none

def make_set (bf : bitfield) (id : Ident) (lvalue : expr) : statement :=
  match chunk_for_volatile_type (Clight.typeof lvalue) bf with
  | none => .Sset id lvalue
  | some chunk =>
      let ptrTy := .Tpointer (Clight.typeof lvalue) noattr
      .Sbuiltin (some id) (.EF_vload chunk) [ptrTy]
        [.Eaddrof lvalue ptrTy]

def transl_valof (ty : Ctypes.type) (lvalue : expr) : mon (List statement × expr) :=
  if type_is_volatile ty then do
    let temp ← gensym ty
    let bf ← is_bitfield_access ce lvalue
    ret ([make_set bf temp lvalue], .Etempvar temp ty)
  else
    ret ([], lvalue)

def make_assign (bf : bitfield) (left right : expr) : statement :=
  match chunk_for_volatile_type (Clight.typeof left) bf with
  | none => .Sassign left right
  | some chunk =>
      let ty := Clight.typeof left
      let ptrTy := .Tpointer ty noattr
      .Sbuiltin none (.EF_vstore chunk) [ptrTy, ty]
        [.Eaddrof left ptrTy, right]

def make_normalize (sz : intsize) (sg : signedness) (width : Int)
    (arg : expr) : expr :=
  let intconst (value : Int) := .Econst_int (I32.repr value) type_int32s
  if sz = .IBool || sg = .Unsigned then
    let mask := (2 : Int) ^ width.toNat - 1
    .Ebinop .Oand arg (intconst mask) (Clight.typeof arg)
  else
    let amount := (I32.wordsize : Int) - width
    .Ebinop .Oshr
      (.Ebinop .Oshl arg (intconst amount) type_int32s)
      (intconst amount) (Clight.typeof arg)

def make_assign_value : bitfield → expr → expr
  | .Full, right => right
  | .Bits sz sg _ width, right => make_normalize sz sg width right

inductive set_destination : Type where
  | SDbase (castTy ty : Ctypes.type) (temp : Ident)
  | SDcons (castTy ty : Ctypes.type) (temp : Ident)
      (tail : set_destination)

inductive destination : Type where
  | For_val
  | For_effects
  | For_set (dest : set_destination)

def dummy_expr : expr := .Econst_int I32.zero type_int32s

def do_set : set_destination → expr → List statement
  | .SDbase castTy _ temp, arg => [.Sset temp (.Ecast arg castTy)]
  | .SDcons castTy ty temp tail, arg =>
      .Sset temp (.Ecast arg castTy) :: do_set tail (.Etempvar temp ty)

def finish (dest : destination) (statements : List statement)
    (arg : expr) : List statement × expr :=
  match dest with
  | .For_val | .For_effects => (statements, arg)
  | .For_set setDest => (statements ++ do_set setDest arg, arg)

def sd_temp : set_destination → Ident
  | .SDbase _ _ temp | .SDcons _ _ temp _ => temp

def sd_head_type : set_destination → Ctypes.type
  | .SDbase _ ty _ | .SDcons _ ty _ _ => ty

def temp_for_sd (ty : Ctypes.type) (dest : set_destination) : mon Ident :=
  if ty = sd_head_type dest then ret (sd_temp dest) else gensym ty

mutual
  def transl_expr (dest : destination) : Csyntax.expr → mon (List statement × expr)
    | .Eloc .. => error (msg "SimplExpr.transl_expr: Eloc")
    | .Evar id ty => ret (finish dest [] (.Evar id ty))
    | .Ederef arg ty => do
        let (statements, arg') ← transl_expr .For_val arg
        ret (finish dest statements (Ederef' arg' ty))
    | .Efield record field ty => do
        let (statements, record') ← transl_expr .For_val record
        ret (finish dest statements (.Efield record' field ty))
    | .Eval (.Vint value) ty => ret (finish dest [] (.Econst_int value ty))
    | .Eval (.Vfloat value) ty => ret (finish dest [] (.Econst_float value ty))
    | .Eval (.Vsingle value) ty => ret (finish dest [] (.Econst_single value ty))
    | .Eval (.Vlong value) ty => ret (finish dest [] (.Econst_long value ty))
    | .Eval _ _ => error (msg "SimplExpr.transl_expr: Eval")
    | .Esizeof source ty => ret (finish dest [] (.Esizeof source ty))
    | .Ealignof source ty => ret (finish dest [] (.Ealignof source ty))
    | .Evalof lvalue _ => do
        let (statements₁, lvalue') ← transl_expr .For_val lvalue
        let (statements₂, arg') ← transl_valof ce (Csyntax.typeof lvalue) lvalue'
        ret (finish dest (statements₁ ++ statements₂) arg')
    | .Eaddrof lvalue ty => do
        let (statements, lvalue') ← transl_expr .For_val lvalue
        ret (finish dest statements (Eaddrof' lvalue' ty))
    | .Eunop op arg ty => do
        let (statements, arg') ← transl_expr .For_val arg
        ret (finish dest statements (.Eunop op arg' ty))
    | .Ebinop op left right ty => do
        let (statements₁, left') ← transl_expr .For_val left
        let (statements₂, right') ← transl_expr .For_val right
        ret (finish dest (statements₁ ++ statements₂)
          (.Ebinop op left' right' ty))
    | .Ecast arg ty =>
        match dest with
        | .For_val | .For_set _ => do
            let (statements, arg') ← transl_expr .For_val arg
            ret (finish dest statements (.Ecast arg' ty))
        | .For_effects => transl_expr .For_effects arg
    | .Eseqand left right ty => do
        let (statements₁, left') ← transl_expr .For_val left
        match dest with
        | .For_val => do
            let temp ← gensym ty
            let setDest := set_destination.SDbase type_bool ty temp
            let (statements₂, _) ← transl_expr (.For_set setDest) right
            ret
              (statements₁ ++
                [makeif left' (makeseq statements₂)
                  (.Sset temp (.Econst_int I32.zero ty))],
               .Etempvar temp ty)
        | .For_effects => do
            let (statements₂, _) ← transl_expr .For_effects right
            ret
              (statements₁ ++ [makeif left' (makeseq statements₂) .Sskip],
               dummy_expr)
        | .For_set setDest => do
            let temp ← temp_for_sd ty setDest
            let setDest' := set_destination.SDcons type_bool ty temp setDest
            let (statements₂, _) ← transl_expr (.For_set setDest') right
            ret
              (statements₁ ++
                [makeif left' (makeseq statements₂)
                  (makeseq (do_set setDest (.Econst_int I32.zero ty)))],
               dummy_expr)
    | .Eseqor left right ty => do
        let (statements₁, left') ← transl_expr .For_val left
        match dest with
        | .For_val => do
            let temp ← gensym ty
            let setDest := set_destination.SDbase type_bool ty temp
            let (statements₂, _) ← transl_expr (.For_set setDest) right
            ret
              (statements₁ ++
                [makeif left' (.Sset temp (.Econst_int I32.one ty))
                  (makeseq statements₂)],
               .Etempvar temp ty)
        | .For_effects => do
            let (statements₂, _) ← transl_expr .For_effects right
            ret
              (statements₁ ++ [makeif left' .Sskip (makeseq statements₂)],
               dummy_expr)
        | .For_set setDest => do
            let temp ← temp_for_sd ty setDest
            let setDest' := set_destination.SDcons type_bool ty temp setDest
            let (statements₂, _) ← transl_expr (.For_set setDest') right
            ret
              (statements₁ ++
                [makeif left'
                  (makeseq (do_set setDest (.Econst_int I32.one ty)))
                  (makeseq statements₂)],
               dummy_expr)
    | .Econdition cond ifso ifnot ty => do
        let (statements₁, cond') ← transl_expr .For_val cond
        match dest with
        | .For_val => do
            let temp ← gensym ty
            let setDest := set_destination.SDbase ty ty temp
            let (statements₂, _) ← transl_expr (.For_set setDest) ifso
            let (statements₃, _) ← transl_expr (.For_set setDest) ifnot
            ret
              (statements₁ ++
                [makeif cond' (makeseq statements₂) (makeseq statements₃)],
               .Etempvar temp ty)
        | .For_effects => do
            let (statements₂, _) ← transl_expr .For_effects ifso
            let (statements₃, _) ← transl_expr .For_effects ifnot
            ret
              (statements₁ ++
                [makeif cond' (makeseq statements₂) (makeseq statements₃)],
               dummy_expr)
        | .For_set setDest => do
            let temp ← temp_for_sd ty setDest
            let setDest' := set_destination.SDcons ty ty temp setDest
            let (statements₂, _) ← transl_expr (.For_set setDest') ifso
            let (statements₃, _) ← transl_expr (.For_set setDest') ifnot
            ret
              (statements₁ ++
                [makeif cond' (makeseq statements₂) (makeseq statements₃)],
               dummy_expr)
    | .Eassign left right _ => do
        let (statements₁, left') ← transl_expr .For_val left
        let (statements₂, right') ← transl_expr .For_val right
        let bf ← is_bitfield_access ce left'
        let leftTy := Csyntax.typeof left
        match dest with
        | .For_val | .For_set _ => do
            let temp ← gensym leftTy
            ret (finish dest
              (statements₁ ++ statements₂ ++
                [.Sset temp (.Ecast right' leftTy),
                 make_assign bf left' (.Etempvar temp leftTy)])
              (make_assign_value bf (.Etempvar temp leftTy)))
        | .For_effects =>
            ret
              (statements₁ ++ statements₂ ++ [make_assign bf left' right'],
               dummy_expr)
    | .Eassignop op left right resultTy _ => do
        let leftTy := Csyntax.typeof left
        let (statements₁, left') ← transl_expr .For_val left
        let (statements₂, right') ← transl_expr .For_val right
        let (statements₃, oldValue) ← transl_valof ce leftTy left'
        let bf ← is_bitfield_access ce left'
        match dest with
        | .For_val | .For_set _ => do
            let temp ← gensym leftTy
            ret (finish dest
              (statements₁ ++ statements₂ ++ statements₃ ++
                [.Sset temp (.Ecast (.Ebinop op oldValue right' resultTy) leftTy),
                 make_assign bf left' (.Etempvar temp leftTy)])
              (make_assign_value bf (.Etempvar temp leftTy)))
        | .For_effects =>
            ret
              (statements₁ ++ statements₂ ++ statements₃ ++
                [make_assign bf left' (.Ebinop op oldValue right' resultTy)],
               dummy_expr)
    | .Epostincr kind lvalue _ => do
        let ty := Csyntax.typeof lvalue
        let (statements₁, lvalue') ← transl_expr .For_val lvalue
        let bf ← is_bitfield_access ce lvalue'
        match dest with
        | .For_val | .For_set _ => do
            let temp ← gensym ty
            ret (finish dest
              (statements₁ ++
                [make_set bf temp lvalue',
                 make_assign bf lvalue'
                   (transl_incrdecr kind (.Etempvar temp ty) ty)])
              (.Etempvar temp ty))
        | .For_effects => do
            let (statements₂, oldValue) ← transl_valof ce ty lvalue'
            ret
              (statements₁ ++ statements₂ ++
                [make_assign bf lvalue' (transl_incrdecr kind oldValue ty)],
               dummy_expr)
    | .Ecomma first second _ => do
        let (statements₁, _) ← transl_expr .For_effects first
        let (statements₂, result) ← transl_expr dest second
        ret (statements₁ ++ statements₂, result)
    | .Ecall fn args ty => do
        let (statements₁, fn') ← transl_expr .For_val fn
        let (statements₂, args') ← transl_exprlist args
        match dest with
        | .For_val | .For_set _ => do
            let temp ← gensym ty
            ret (finish dest
              (statements₁ ++ statements₂ ++ [.Scall (some temp) fn' args'])
              (.Etempvar temp ty))
        | .For_effects =>
            ret (statements₁ ++ statements₂ ++ [.Scall none fn' args'],
              dummy_expr)
    | .Ebuiltin ef argTys args ty => do
        let (statements, args') ← transl_exprlist args
        match dest with
        | .For_val | .For_set _ => do
            let temp ← gensym ty
            ret (finish dest
              (statements ++ [.Sbuiltin (some temp) ef argTys args'])
              (.Etempvar temp ty))
        | .For_effects =>
            ret (statements ++ [.Sbuiltin none ef argTys args'], dummy_expr)
    | .Eparen .. => error (msg "SimplExpr.transl_expr: paren")

  def transl_exprlist : Csyntax.exprlist → mon (List statement × List expr)
    | .Enil => ret ([], [])
    | .Econs head tail => do
        let (statements₁, head') ← transl_expr .For_val head
        let (statements₂, tail') ← transl_exprlist tail
        ret (statements₁ ++ statements₂, head' :: tail')
end

def transl_expression (source : Csyntax.expr) : mon (statement × expr) := do
  let (statements, result) ← transl_expr ce .For_val source
  ret (makeseq statements, result)

def transl_expr_stmt (source : Csyntax.expr) : mon statement := do
  let (statements, _) ← transl_expr ce .For_effects source
  ret (makeseq statements)

def transl_if (source : Csyntax.expr) (ifso ifnot : statement) : mon statement := do
  let (statements, result) ← transl_expr ce .For_val source
  ret (makeseq (statements ++ [makeif result ifso ifnot]))

def expr_true : expr := .Econst_int I32.one type_int32s

def is_Sskip : Csyntax.statement → Bool
  | .Sskip => true
  | _ => false

mutual
  def transl_stmt : Csyntax.statement → mon statement
    | .Sskip => ret .Sskip
    | .Sdo arg => transl_expr_stmt ce arg
    | .Ssequence first second => do
        let first' ← transl_stmt first
        let second' ← transl_stmt second
        ret (.Ssequence first' second')
    | .Sifthenelse cond ifso ifnot => do
        let ifso' ← transl_stmt ifso
        let ifnot' ← transl_stmt ifnot
        let (condStmt, cond') ← transl_expression ce cond
        if is_Sskip ifso && is_Sskip ifnot then
          ret (.Ssequence condStmt .Sskip)
        else
          ret (.Ssequence condStmt (.Sifthenelse cond' ifso' ifnot'))
    | .Swhile cond body => do
        let cond' ← transl_if ce cond .Sskip .Sbreak
        let body' ← transl_stmt body
        ret (.Sloop (.Ssequence cond' body') .Sskip)
    | .Sdowhile cond body => do
        let cond' ← transl_if ce cond .Sskip .Sbreak
        let body' ← transl_stmt body
        ret (.Sloop body' cond')
    | .Sfor init cond iter body => do
        let init' ← transl_stmt init
        let cond' ← transl_if ce cond .Sskip .Sbreak
        let iter' ← transl_stmt iter
        let body' ← transl_stmt body
        if is_Sskip init then
          ret (.Sloop (.Ssequence cond' body') iter')
        else
          ret (.Ssequence init' (.Sloop (.Ssequence cond' body') iter'))
    | .Sbreak => ret .Sbreak
    | .Scontinue => ret .Scontinue
    | .Sreturn none => ret (.Sreturn none)
    | .Sreturn (some result) => do
        let (resultStmt, result') ← transl_expression ce result
        ret (.Ssequence resultStmt (.Sreturn (some result')))
    | .Sswitch arg cases => do
        let (argStmt, arg') ← transl_expression ce arg
        let cases' ← transl_lblstmt cases
        ret (.Ssequence argStmt (.Sswitch arg' cases'))
    | .Slabel label body => do
        let body' ← transl_stmt body
        ret (.Slabel label body')
    | .Sgoto label => ret (.Sgoto label)

  def transl_lblstmt : Csyntax.labeled_statements → mon labeled_statements
    | .LSnil => ret .LSnil
    | .LScons key body tail => do
        let body' ← transl_stmt body
        let tail' ← transl_lblstmt tail
        ret (.LScons key body' tail')
end

def transl_function [FreshIdentOracle] (f : Csyntax.function) : Res function :=
  match transl_stmt ce f.fn_body (initial_generator ()) with
  | .Err message => .error message
  | .Res body g _ => .ok
      { fn_return := f.fn_return
        fn_callconv := f.fn_callconv
        fn_params := f.fn_params
        fn_vars := f.fn_vars
        fn_temps := g.gen_trail
        fn_body := body }

def transl_fundef [FreshIdentOracle] : Csyntax.fundef → Res fundef
  | .Internal f => do
      let f' ← transl_function ce f
      .ok (.Internal f')
  | .External ef args res cc => .ok (.External ef args res cc)

end Translation

def transl_program [FreshIdentOracle] (p : Csyntax.program) : Res program := do
  let p' ← transform_partial_program (transl_fundef p.prog_comp_env)
    (Ctypes.program_of_program p)
  .ok
    { prog_defs := p'.prog_defs
      prog_public := p'.prog_public
      prog_main := p'.prog_main
      prog_types := p.prog_types
      prog_comp_env := p.prog_comp_env
      prog_comp_env_eq := p.prog_comp_env_eq }

end SimplExpr
end LCC
