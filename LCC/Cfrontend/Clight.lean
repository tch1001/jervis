/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/Clight.v`.

  Clight is the pure-expression, statement-oriented subset of CompCert C.
-/
import LCC.Cfrontend.Cop
import LCC.Common.Smallstep

namespace LCC
namespace Clight

open Ctypes Cop

/-! ## Abstract syntax -/

inductive expr : Type where
  | Econst_int (value : Int32) (ty : Ctypes.type)
  | Econst_float (value : Float) (ty : Ctypes.type)
  | Econst_single (value : Float32') (ty : Ctypes.type)
  | Econst_long (value : Int64) (ty : Ctypes.type)
  | Evar (id : Ident) (ty : Ctypes.type)
  | Etempvar (id : Ident) (ty : Ctypes.type)
  | Ederef (arg : expr) (ty : Ctypes.type)
  | Eaddrof (arg : expr) (ty : Ctypes.type)
  | Eunop (op : unary_operation) (arg : expr) (ty : Ctypes.type)
  | Ebinop (op : binary_operation) (left right : expr) (ty : Ctypes.type)
  | Ecast (arg : expr) (ty : Ctypes.type)
  | Efield (arg : expr) (field : Ident) (ty : Ctypes.type)
  | Esizeof (source result : Ctypes.type)
  | Ealignof (source result : Ctypes.type)

def typeof : expr → Ctypes.type
  | .Econst_int _ ty
  | .Econst_float _ ty
  | .Econst_single _ ty
  | .Econst_long _ ty
  | .Evar _ ty
  | .Etempvar _ ty
  | .Ederef _ ty
  | .Eaddrof _ ty
  | .Eunop _ _ ty
  | .Ebinop _ _ _ ty
  | .Ecast _ ty
  | .Efield _ _ ty
  | .Esizeof _ ty
  | .Ealignof _ ty => ty

abbrev label := Ident

mutual
  inductive statement : Type where
    | Sskip
    | Sassign (lhs rhs : expr)
    | Sset (id : Ident) (rhs : expr)
    | Scall (dst : Option Ident) (fn : expr) (args : List expr)
    | Sbuiltin (dst : Option Ident) (ef : ExternalFunction)
        (tyargs : List Ctypes.type) (args : List expr)
    | Ssequence (first second : statement)
    | Sifthenelse (cond : expr) (ifso ifnot : statement)
    | Sloop (body iter : statement)
    | Sbreak
    | Scontinue
    | Sreturn (result : Option expr)
    | Sswitch (arg : expr) (cases : labeled_statements)
    | Slabel (lbl : label) (body : statement)
    | Sgoto (lbl : label)

  inductive labeled_statements : Type where
    | LSnil
    | LScons (key : Option Int) (body : statement)
        (tail : labeled_statements)
end

def Swhile (e : expr) (s : statement) : statement :=
  .Sloop (.Ssequence (.Sifthenelse e .Sskip .Sbreak) s) .Sskip

def Sdowhile (s : statement) (e : expr) : statement :=
  .Sloop s (.Sifthenelse e .Sskip .Sbreak)

def Sfor (s₁ : statement) (e₂ : expr) (s₃ s₄ : statement) : statement :=
  .Ssequence s₁
    (.Sloop (.Ssequence (.Sifthenelse e₂ .Sskip .Sbreak) s₃) s₄)

structure function : Type where
  fn_return : Ctypes.type
  fn_callconv : CallingConvention
  fn_params : List (Ident × Ctypes.type)
  fn_vars : List (Ident × Ctypes.type)
  fn_temps : List (Ident × Ctypes.type)
  fn_body : statement

def var_names (vars : List (Ident × Ctypes.type)) : List Ident :=
  vars.map Prod.fst

abbrev fundef := Ctypes.fundef function

def type_of_function (f : function) : Ctypes.type :=
  .Tfunction (type_of_params f.fn_params) f.fn_return f.fn_callconv

def type_of_fundef : fundef → Ctypes.type
  | .Internal f => type_of_function f
  | .External _ args res cc => .Tfunction args res cc

abbrev program := Ctypes.program function

/-! ## Environments and locations -/

structure genv : Type where
  genv_genv : Genv.T fundef Ctypes.type
  genv_cenv : composite_env

instance : Coe genv (Genv.T fundef Ctypes.type) := ⟨genv.genv_genv⟩
instance : Coe genv composite_env := ⟨genv.genv_cenv⟩

def globalenv (p : program) : genv :=
  { genv_genv := Genv.globalenv p
    genv_cenv := p.prog_comp_env }

abbrev env := PTree.t (Block × Ctypes.type)

def empty_env : env := PTree.empty (Block × Ctypes.type)

abbrev temp_env := PTree.t Val

inductive deref_loc (ty : Ctypes.type) (m : Mem) (b : Block)
    (ofs : Ptrofs) : bitfield → Val → Prop where
  | deref_loc_value (chunk v)
      (hmode : access_mode ty = .By_value chunk)
      (hload : Mem.loadv chunk m (.Vptr b ofs) = some v) :
      deref_loc ty m b ofs .Full v
  | deref_loc_reference
      (hmode : access_mode ty = .By_reference) :
      deref_loc ty m b ofs .Full (.Vptr b ofs)
  | deref_loc_copy
      (hmode : access_mode ty = .By_copy) :
      deref_loc ty m b ofs .Full (.Vptr b ofs)
  | deref_loc_bitfield (sz sg pos width v)
      (hload : load_bitfield ty sz sg pos width m (.Vptr b ofs) v) :
      deref_loc ty m b ofs (.Bits sz sg pos width) v

inductive assign_loc (ce : composite_env) (ty : Ctypes.type) (m : Mem)
    (b : Block) (ofs : Ptrofs) : bitfield → Val → Mem → Prop where
  | assign_loc_value (v chunk m')
      (hmode : access_mode ty = .By_value chunk)
      (hstore : Mem.storev chunk m (.Vptr b ofs) v = some m') :
      assign_loc ce ty m b ofs .Full v m'
  | assign_loc_copy (b' ofs' bytes m')
      (hmode : access_mode ty = .By_copy)
      (hsrcAlign : sizeof ce ty > 0 →
        alignof_blockcopy ce ty ∣ POfs.unsigned ofs')
      (hdstAlign : sizeof ce ty > 0 →
        alignof_blockcopy ce ty ∣ POfs.unsigned ofs)
      (hseparated : b' ≠ b ∨ POfs.unsigned ofs' = POfs.unsigned ofs ∨
        POfs.unsigned ofs' + sizeof ce ty ≤ POfs.unsigned ofs ∨
        POfs.unsigned ofs + sizeof ce ty ≤ POfs.unsigned ofs')
      (hload : Mem.loadbytes m b' (POfs.unsigned ofs') (sizeof ce ty) =
        some bytes)
      (hstore : Mem.storebytes m b (POfs.unsigned ofs) bytes = some m') :
      assign_loc ce ty m b ofs .Full (.Vptr b' ofs') m'
  | assign_loc_bitfield (sz sg pos width v m' v')
      (hstore : store_bitfield ty sz sg pos width m (.Vptr b ofs) v m' v') :
      assign_loc ce ty m b ofs (.Bits sz sg pos width) v m'

/-! ## Function-entry machinery -/

inductive alloc_variables (ge : genv) :
    env → Mem → List (Ident × Ctypes.type) → env → Mem → Prop where
  | alloc_variables_nil (e m) : alloc_variables ge e m [] e m
  | alloc_variables_cons (e m id ty vars m₁ b₁ m₂ e₂)
      (halloc : Mem.alloc m 0 (sizeof ge ty) = (m₁, b₁))
      (htail : alloc_variables ge (PTree.set id (b₁, ty) e) m₁ vars e₂ m₂) :
      alloc_variables ge e m ((id, ty) :: vars) e₂ m₂

inductive bind_parameters (ge : genv) (e : env) :
    Mem → List (Ident × Ctypes.type) → List Val → Mem → Prop where
  | bind_parameters_nil (m) : bind_parameters ge e m [] [] m
  | bind_parameters_cons (m id ty params v₁ vl b m₁ m₂)
      (hget : PTree.get id e = some (b, ty))
      (hassign : assign_loc ge ty m b POfs.zero .Full v₁ m₁)
      (htail : bind_parameters ge e m₁ params vl m₂) :
      bind_parameters ge e m ((id, ty) :: params) (v₁ :: vl) m₂

def create_undef_temps : List (Ident × Ctypes.type) → temp_env
  | [] => PTree.empty Val
  | (id, _) :: temps => PTree.set id .Vundef (create_undef_temps temps)

def bind_parameter_temps :
    List (Ident × Ctypes.type) → List Val → temp_env → Option temp_env
  | [], [], le => some le
  | (id, _) :: formals, v :: args, le =>
      bind_parameter_temps formals args (PTree.set id v le)
  | _, _, _ => none

def block_of_binding (ge : genv) :
    Ident × (Block × Ctypes.type) → Block × Int × Int
  | (_, (b, ty)) => (b, 0, sizeof ge ty)

def blocks_of_env (ge : genv) (e : env) : List (Block × Int × Int) :=
  (PTree.elements e).map (block_of_binding ge)

def set_opttemp (optid : Option Ident) (v : Val) (le : temp_env) : temp_env :=
  match optid with
  | none => le
  | some id => PTree.set id v le

def select_switch_default : labeled_statements → labeled_statements
  | .LSnil => .LSnil
  | sl@(.LScons none _ _) => sl
  | .LScons (some _) _ tail => select_switch_default tail

def select_switch_case (n : Int) :
    labeled_statements → Option labeled_statements
  | .LSnil => none
  | .LScons none _ tail => select_switch_case n tail
  | sl@(.LScons (some c) _ tail) =>
      if c = n then some sl else select_switch_case n tail

def select_switch (n : Int) (sl : labeled_statements) : labeled_statements :=
  match select_switch_case n sl with
  | some selected => selected
  | none => select_switch_default sl

def seq_of_labeled_statement : labeled_statements → statement
  | .LSnil => .Sskip
  | .LScons _ body tail => .Ssequence body (seq_of_labeled_statement tail)

/-! ## Evaluation of expressions -/

mutual
  inductive eval_expr (ge : genv) (e : env) (le : temp_env) (m : Mem) :
      expr → Val → Prop where
    | eval_Econst_int (i ty) :
        eval_expr ge e le m (.Econst_int i ty) (.Vint i)
    | eval_Econst_float (f ty) :
        eval_expr ge e le m (.Econst_float f ty) (.Vfloat f)
    | eval_Econst_single (f ty) :
        eval_expr ge e le m (.Econst_single f ty) (.Vsingle f)
    | eval_Econst_long (i ty) :
        eval_expr ge e le m (.Econst_long i ty) (.Vlong i)
    | eval_Etempvar (id ty v)
        (hget : PTree.get id le = some v) :
        eval_expr ge e le m (.Etempvar id ty) v
    | eval_Eaddrof (a ty loc ofs)
        (hlvalue : eval_lvalue ge e le m a loc ofs .Full) :
        eval_expr ge e le m (.Eaddrof a ty) (.Vptr loc ofs)
    | eval_Eunop (op a ty v₁ v)
        (harg : eval_expr ge e le m a v₁)
        (heval : sem_unary_operation op v₁ (typeof a) m = some v) :
        eval_expr ge e le m (.Eunop op a ty) v
    | eval_Ebinop (op a₁ a₂ ty v₁ v₂ v)
        (hleft : eval_expr ge e le m a₁ v₁)
        (hright : eval_expr ge e le m a₂ v₂)
        (heval : sem_binary_operation ge op v₁ (typeof a₁) v₂ (typeof a₂) m =
          some v) :
        eval_expr ge e le m (.Ebinop op a₁ a₂ ty) v
    | eval_Ecast (a ty v₁ v)
        (harg : eval_expr ge e le m a v₁)
        (heval : sem_cast v₁ (typeof a) ty m = some v) :
        eval_expr ge e le m (.Ecast a ty) v
    | eval_Esizeof (ty₁ ty) :
        eval_expr ge e le m (.Esizeof ty₁ ty)
          (Vptrofs (POfs.repr (sizeof ge ty₁)))
    | eval_Ealignof (ty₁ ty) :
        eval_expr ge e le m (.Ealignof ty₁ ty)
          (Vptrofs (POfs.repr (alignof ge ty₁)))
    | eval_Elvalue (a loc ofs bf v)
        (hlvalue : eval_lvalue ge e le m a loc ofs bf)
        (hderef : deref_loc (typeof a) m loc ofs bf v) :
        eval_expr ge e le m a v

  inductive eval_lvalue (ge : genv) (e : env) (le : temp_env) (m : Mem) :
      expr → Block → Ptrofs → bitfield → Prop where
    | eval_Evar_local (id loc ty)
        (hget : PTree.get id e = some (loc, ty)) :
        eval_lvalue ge e le m (.Evar id ty) loc POfs.zero .Full
    | eval_Evar_global (id loc ty)
        (hlocal : PTree.get id e = none)
        (hsymbol : Genv.find_symbol ge.genv_genv id = some loc) :
        eval_lvalue ge e le m (.Evar id ty) loc POfs.zero .Full
    | eval_Ederef (a ty loc ofs)
        (harg : eval_expr ge e le m a (.Vptr loc ofs)) :
        eval_lvalue ge e le m (.Ederef a ty) loc ofs .Full
    | eval_Efield_struct (a field ty loc ofs id co attr delta bf)
        (harg : eval_expr ge e le m a (.Vptr loc ofs))
        (htype : typeof a = .Tstruct id attr)
        (hcomp : PTree.get id ge.genv_cenv = some co)
        (hoff : field_offset ge field co.co_members = .ok (delta, bf)) :
        eval_lvalue ge e le m (.Efield a field ty) loc
          (POfs.add ofs (POfs.repr delta)) bf
    | eval_Efield_union (a field ty loc ofs id co attr delta bf)
        (harg : eval_expr ge e le m a (.Vptr loc ofs))
        (htype : typeof a = .Tunion id attr)
        (hcomp : PTree.get id ge.genv_cenv = some co)
        (hoff : union_field_offset ge field co.co_members = .ok (delta, bf)) :
        eval_lvalue ge e le m (.Efield a field ty) loc
          (POfs.add ofs (POfs.repr delta)) bf
end

inductive eval_exprlist (ge : genv) (e : env) (le : temp_env) (m : Mem) :
    List expr → List Ctypes.type → List Val → Prop where
  | eval_Enil : eval_exprlist ge e le m [] [] []
  | eval_Econs (a bl ty tyl v₁ v₂ vl)
      (harg : eval_expr ge e le m a v₁)
      (hcast : sem_cast v₁ (typeof a) ty m = some v₂)
      (htail : eval_exprlist ge e le m bl tyl vl) :
      eval_exprlist ge e le m (a :: bl) (ty :: tyl) (v₂ :: vl)

/-! ## Continuations and states -/

inductive cont : Type where
  | Kstop
  | Kseq (s : statement) (k : cont)
  | Kloop1 (body iter : statement) (k : cont)
  | Kloop2 (body iter : statement) (k : cont)
  | Kswitch (k : cont)
  | Kcall (dst : Option Ident) (f : function) (e : env) (le : temp_env)
      (k : cont)

def call_cont : cont → cont
  | .Kseq _ k | .Kloop1 _ _ k | .Kloop2 _ _ k | .Kswitch k => call_cont k
  | k => k

def is_call_cont : cont → Prop
  | .Kstop | .Kcall .. => True
  | _ => False

inductive state : Type where
  | State (f : function) (s : statement) (k : cont) (e : env)
      (le : temp_env) (m : Mem)
  | Callstate (fd : fundef) (args : List Val) (k : cont) (m : Mem)
  | Returnstate (res : Val) (k : cont) (m : Mem)

mutual
  def find_label (lbl : label) : statement → cont → Option (statement × cont)
    | .Ssequence first second, k =>
        match find_label lbl first (.Kseq second k) with
        | some result => some result
        | none => find_label lbl second k
    | .Sifthenelse _ ifso ifnot, k =>
        match find_label lbl ifso k with
        | some result => some result
        | none => find_label lbl ifnot k
    | .Sloop body iter, k =>
        match find_label lbl body (.Kloop1 body iter k) with
        | some result => some result
        | none => find_label lbl iter (.Kloop2 body iter k)
    | .Sswitch _ cases, k => find_label_ls lbl cases (.Kswitch k)
    | .Slabel lbl' body, k =>
        if lbl = lbl' then some (body, k) else find_label lbl body k
    | _, _ => none

  def find_label_ls (lbl : label) :
      labeled_statements → cont → Option (statement × cont)
    | .LSnil, _ => none
    | .LScons _ body tail, k =>
        match find_label lbl body
            (.Kseq (seq_of_labeled_statement tail) k) with
        | some result => some result
        | none => find_label_ls lbl tail k
end

/-! ## Transition semantics -/

inductive step [ExternalCalls] (ge : genv)
    (function_entry : function → List Val → Mem → env → temp_env → Mem → Prop) :
    state → Trace → state → Prop where
  | step_assign (f a₁ a₂ k e le m loc ofs bf v₂ v m')
      (hlvalue : eval_lvalue ge e le m a₁ loc ofs bf)
      (hrvalue : eval_expr ge e le m a₂ v₂)
      (hcast : sem_cast v₂ (typeof a₂) (typeof a₁) m = some v)
      (hassign : assign_loc ge (typeof a₁) m loc ofs bf v m') :
      step ge function_entry (.State f (.Sassign a₁ a₂) k e le m) E0
        (.State f .Sskip k e le m')
  | step_set (f id a k e le m v)
      (heval : eval_expr ge e le m a v) :
      step ge function_entry (.State f (.Sset id a) k e le m) E0
        (.State f .Sskip k e (PTree.set id v le) m)
  | step_call (f optid a al k e le m tyargs tyres cconv vf vargs fd)
      (hclass : classify_fun (typeof a) = .fun_case_f tyargs tyres cconv)
      (hfn : eval_expr ge e le m a vf)
      (hargs : eval_exprlist ge e le m al tyargs vargs)
      (hfind : Genv.find_funct ge.genv_genv vf = some fd)
      (htype : type_of_fundef fd = .Tfunction tyargs tyres cconv) :
      step ge function_entry (.State f (.Scall optid a al) k e le m) E0
        (.Callstate fd vargs (.Kcall optid f e le k) m)
  | step_builtin (f optid ef tyargs al k e le m vargs t vres m')
      (hargs : eval_exprlist ge e le m al tyargs vargs)
      (hext : external_call ef (Genv.to_senv ge.genv_genv)
        vargs m t vres m') :
      step ge function_entry (.State f (.Sbuiltin optid ef tyargs al) k e le m)
        t (.State f .Sskip k e (set_opttemp optid vres le) m')
  | step_seq (f s₁ s₂ k e le m) :
      step ge function_entry (.State f (.Ssequence s₁ s₂) k e le m) E0
        (.State f s₁ (.Kseq s₂ k) e le m)
  | step_skip_seq (f s k e le m) :
      step ge function_entry (.State f .Sskip (.Kseq s k) e le m) E0
        (.State f s k e le m)
  | step_continue_seq (f s k e le m) :
      step ge function_entry (.State f .Scontinue (.Kseq s k) e le m) E0
        (.State f .Scontinue k e le m)
  | step_break_seq (f s k e le m) :
      step ge function_entry (.State f .Sbreak (.Kseq s k) e le m) E0
        (.State f .Sbreak k e le m)
  | step_ifthenelse (f a s₁ s₂ k e le m v₁ b)
      (heval : eval_expr ge e le m a v₁)
      (hbool : bool_val v₁ (typeof a) m = some b) :
      step ge function_entry (.State f (.Sifthenelse a s₁ s₂) k e le m) E0
        (.State f (if b then s₁ else s₂) k e le m)
  | step_loop (f s₁ s₂ k e le m) :
      step ge function_entry (.State f (.Sloop s₁ s₂) k e le m) E0
        (.State f s₁ (.Kloop1 s₁ s₂ k) e le m)
  | step_skip_or_continue_loop1 (f s₁ s₂ k e le m x)
      (hx : x = .Sskip ∨ x = .Scontinue) :
      step ge function_entry (.State f x (.Kloop1 s₁ s₂ k) e le m) E0
        (.State f s₂ (.Kloop2 s₁ s₂ k) e le m)
  | step_break_loop1 (f s₁ s₂ k e le m) :
      step ge function_entry (.State f .Sbreak (.Kloop1 s₁ s₂ k) e le m) E0
        (.State f .Sskip k e le m)
  | step_skip_loop2 (f s₁ s₂ k e le m) :
      step ge function_entry (.State f .Sskip (.Kloop2 s₁ s₂ k) e le m) E0
        (.State f (.Sloop s₁ s₂) k e le m)
  | step_break_loop2 (f s₁ s₂ k e le m) :
      step ge function_entry (.State f .Sbreak (.Kloop2 s₁ s₂ k) e le m) E0
        (.State f .Sskip k e le m)
  | step_return_0 (f k e le m m')
      (hfree : Mem.free_list m (blocks_of_env ge e) = some m') :
      step ge function_entry (.State f (.Sreturn none) k e le m) E0
        (.Returnstate .Vundef (call_cont k) m')
  | step_return_1 (f a k e le m v v' m')
      (heval : eval_expr ge e le m a v)
      (hcast : sem_cast v (typeof a) f.fn_return m = some v')
      (hfree : Mem.free_list m (blocks_of_env ge e) = some m') :
      step ge function_entry (.State f (.Sreturn (some a)) k e le m) E0
        (.Returnstate v' (call_cont k) m')
  | step_skip_call (f k e le m m')
      (hcall : is_call_cont k)
      (hfree : Mem.free_list m (blocks_of_env ge e) = some m') :
      step ge function_entry (.State f .Sskip k e le m) E0
        (.Returnstate .Vundef k m')
  | step_switch (f a sl k e le m v n)
      (heval : eval_expr ge e le m a v)
      (hswitch : sem_switch_arg v (typeof a) = some n) :
      step ge function_entry (.State f (.Sswitch a sl) k e le m) E0
        (.State f (seq_of_labeled_statement (select_switch n sl))
          (.Kswitch k) e le m)
  | step_skip_break_switch (f x k e le m)
      (hx : x = .Sskip ∨ x = .Sbreak) :
      step ge function_entry (.State f x (.Kswitch k) e le m) E0
        (.State f .Sskip k e le m)
  | step_continue_switch (f k e le m) :
      step ge function_entry (.State f .Scontinue (.Kswitch k) e le m) E0
        (.State f .Scontinue k e le m)
  | step_label (f lbl s k e le m) :
      step ge function_entry (.State f (.Slabel lbl s) k e le m) E0
        (.State f s k e le m)
  | step_goto (f lbl k e le m s' k')
      (hfind : find_label lbl f.fn_body (call_cont k) = some (s', k')) :
      step ge function_entry (.State f (.Sgoto lbl) k e le m) E0
        (.State f s' k' e le m)
  | step_internal_function (f vargs k m e le m₁)
      (hentry : function_entry f vargs m e le m₁) :
      step ge function_entry (.Callstate (.Internal f) vargs k m) E0
        (.State f f.fn_body k e le m₁)
  | step_external_function (ef targs tres cconv vargs k m vres t m')
      (hext : external_call ef (Genv.to_senv ge.genv_genv)
        vargs m t vres m') :
      step ge function_entry
        (.Callstate (.External ef targs tres cconv) vargs k m) t
        (.Returnstate vres k m')
  | step_returnstate (v optid f e le k m) :
      step ge function_entry (.Returnstate v (.Kcall optid f e le k) m) E0
        (.State f .Sskip k e (set_opttemp optid v le) m)

/-! ## Whole-program states and the two entry conventions -/

inductive initial_state (p : program) : state → Prop where
  | initial_state_intro (b f m₀)
      (hmem : Genv.init_mem (Ctypes.program_of_program p) = some m₀)
      (hsymbol : Genv.find_symbol
        (Genv.globalenv (Ctypes.program_of_program p)) p.prog_main = some b)
      (hfun : Genv.find_funct_ptr
        (Genv.globalenv (Ctypes.program_of_program p)) b = some f)
      (htype : type_of_fundef f =
        .Tfunction [] type_int32s cc_default) :
      initial_state p (.Callstate f [] .Kstop m₀)

inductive final_state : state → Int32 → Prop where
  | final_state_intro (result m) :
      final_state (.Returnstate (.Vint result) .Kstop m) result

inductive function_entry1 (ge : genv) (f : function) (vargs : List Val)
    (m : Mem) (e : env) (le : temp_env) (m' : Mem) : Prop where
  | function_entry1_intro (m₁)
      (hnorepet : ListNorepet (var_names f.fn_params ++ var_names f.fn_vars))
      (halloc : alloc_variables ge empty_env m
        (f.fn_params ++ f.fn_vars) e m₁)
      (hbind : bind_parameters ge e m₁ f.fn_params vargs m')
      (htemps : le = create_undef_temps f.fn_temps) :
      function_entry1 ge f vargs m e le m'

def step1 [ExternalCalls] (ge : genv) := step ge (function_entry1 ge)

inductive function_entry2 (ge : genv) (f : function) (vargs : List Val)
    (m : Mem) (e : env) (le : temp_env) (m' : Mem) : Prop where
  | function_entry2_intro
      (hvars : ListNorepet (var_names f.fn_vars))
      (hparams : ListNorepet (var_names f.fn_params))
      (hdisjoint : ListDisjoint (var_names f.fn_params) (var_names f.fn_temps))
      (halloc : alloc_variables ge empty_env m f.fn_vars e m')
      (hbind : bind_parameter_temps f.fn_params vargs
        (create_undef_temps f.fn_temps) = some le) :
      function_entry2 ge f vargs m e le m'

def step2 [ExternalCalls] (ge : genv) := step ge (function_entry2 ge)

def semantics1 [ExternalCalls] (p : program) : Smallstep.Semantics :=
  let ge := globalenv p
  Smallstep.Semantics.ofGenv (fun _ => step1 ge) (initial_state p) final_state
    ge.genv_genv

def semantics2 [ExternalCalls] (p : program) : Smallstep.Semantics :=
  let ge := globalenv p
  Smallstep.Semantics.ofGenv (fun _ => step2 ge) (initial_state p) final_state
    ge.genv_genv

theorem semantics_receptive [ExternalCalls] (p : program) :
    Smallstep.Receptive (semantics1 p) := by
  constructor
  · intro s t₁ s₁ t₂ hstep hmatch
    change step1 (globalenv p) s t₁ s₁ at hstep
    change MatchTraces (Genv.to_senv (globalenv p).genv_genv) t₁ t₂ at hmatch
    have silent (ht : t₁ = E0) :
        ∃ s₂, step1 (globalenv p) s t₂ s₂ := by
      subst t₁
      cases hmatch
      exact ⟨s₁, hstep⟩
    cases hstep with
    | step_builtin f optid ef tyargs al k e le m vargs t vres m'
        hargs hext =>
        obtain ⟨vres₂, m₂, hext₂⟩ :=
          external_call_receptive ef _ _ _ _ _ _ _ hext hmatch
        exact ⟨.State f .Sskip k e (set_opttemp optid vres₂ le) m₂,
          .step_builtin f optid ef tyargs al k e le m vargs t₂ vres₂ m₂
            hargs hext₂⟩
    | step_external_function ef targs tres cconv vargs k m vres t m' hext =>
        obtain ⟨vres₂, m₂, hext₂⟩ :=
          external_call_receptive ef _ _ _ _ _ _ _ hext hmatch
        exact ⟨.Returnstate vres₂ k m₂,
          .step_external_function ef targs tres cconv vargs k m vres₂ t₂ m₂
            hext₂⟩
    | _ => exact silent rfl
  · intro s t s' hstep
    change step1 (globalenv p) s t s' at hstep
    cases hstep with
    | step_builtin _ _ ef _ _ _ _ _ m vargs t vres m' _ hext =>
        exact external_call_trace_length ef _ vargs m t vres m' hext
    | step_external_function ef _ _ _ vargs _ m vres t m' hext =>
        exact external_call_trace_length ef _ vargs m t vres m' hext
    | _ => simp [E0]

end Clight
end LCC
