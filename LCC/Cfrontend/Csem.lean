/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/Csem.v`.

  Dynamic semantics for the CompCert C language.
-/
import LCC.Cfrontend.Csyntax
import LCC.Common.Smallstep

namespace LCC
namespace Csem

open Ctypes Cop Csyntax

/-! ## Operational semantics -/

structure genv : Type where
  genv_genv : Genv.T fundef Ctypes.type
  genv_cenv : composite_env

instance : Coe genv (Genv.T fundef Ctypes.type) := ⟨genv.genv_genv⟩
instance : Coe genv composite_env := ⟨genv.genv_cenv⟩
instance : Coe genv Senv.T := ⟨fun ge => Genv.to_senv ge.genv_genv⟩

def globalenv (p : program) : genv :=
  { genv_genv := Genv.globalenv p
    genv_cenv := p.prog_comp_env }

abbrev env := PTree.t (Block × Ctypes.type)

def empty_env : env := PTree.empty (Block × Ctypes.type)

inductive deref_loc (ge : genv) (ty : Ctypes.type) (m : Mem) (b : Block)
    (ofs : Ptrofs) : bitfield → Trace → Val → Prop where
  | deref_loc_value (chunk v)
      (hmode : access_mode ty = .By_value chunk)
      (hvolatile : type_is_volatile ty = false)
      (hload : Mem.loadv chunk m (.Vptr b ofs) = some v) :
      deref_loc ge ty m b ofs .Full E0 v
  | deref_loc_volatile (chunk t v)
      (hmode : access_mode ty = .By_value chunk)
      (hvolatile : type_is_volatile ty = true)
      (hload : VolatileLoad ge chunk m b ofs t v) :
      deref_loc ge ty m b ofs .Full t v
  | deref_loc_reference
      (hmode : access_mode ty = .By_reference) :
      deref_loc ge ty m b ofs .Full E0 (.Vptr b ofs)
  | deref_loc_copy
      (hmode : access_mode ty = .By_copy) :
      deref_loc ge ty m b ofs .Full E0 (.Vptr b ofs)
  | deref_loc_bitfield (sz sg pos width v)
      (hload : load_bitfield ty sz sg pos width m (.Vptr b ofs) v) :
      deref_loc ge ty m b ofs (.Bits sz sg pos width) E0 v

inductive assign_loc (ge : genv) (ty : Ctypes.type)
    (m : Mem) (b : Block) (ofs : Ptrofs) :
    bitfield → Val → Trace → Mem → Val → Prop where
  | assign_loc_value (v chunk m')
      (hmode : access_mode ty = .By_value chunk)
      (hvolatile : type_is_volatile ty = false)
      (hstore : Mem.storev chunk m (.Vptr b ofs) v = some m') :
      assign_loc ge ty m b ofs .Full v E0 m' v
  | assign_loc_volatile (v chunk t m')
      (hmode : access_mode ty = .By_value chunk)
      (hvolatile : type_is_volatile ty = true)
      (hstore : VolatileStore ge chunk m b ofs v t m') :
      assign_loc ge ty m b ofs .Full v t m' v
  | assign_loc_copy (b' ofs' bytes m')
      (hmode : access_mode ty = .By_copy)
      (hsrcAlign : alignof_blockcopy ge ty ∣ POfs.unsigned ofs')
      (hdstAlign : alignof_blockcopy ge ty ∣ POfs.unsigned ofs)
      (hseparated : b' ≠ b ∨ POfs.unsigned ofs' = POfs.unsigned ofs ∨
        POfs.unsigned ofs' + sizeof ge ty ≤ POfs.unsigned ofs ∨
        POfs.unsigned ofs + sizeof ge ty ≤ POfs.unsigned ofs')
      (hload : Mem.loadbytes m b' (POfs.unsigned ofs') (sizeof ge ty) =
        some bytes)
      (hstore : Mem.storebytes m b (POfs.unsigned ofs) bytes = some m') :
      assign_loc ge ty m b ofs .Full (.Vptr b' ofs') E0 m' (.Vptr b' ofs')
  | assign_loc_bitfield (sz sg pos width v m' v')
      (hstore : store_bitfield ty sz sg pos width m (.Vptr b ofs) v m' v') :
      assign_loc ge ty m b ofs (.Bits sz sg pos width) v E0 m' v'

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
  | bind_parameters_cons (m id ty params v₁ vl v₁' b m₁ m₂)
      (hget : PTree.get id e = some (b, ty))
      (hassign : assign_loc ge ty m b POfs.zero .Full v₁ E0 m₁ v₁')
      (htail : bind_parameters ge e m₁ params vl m₂) :
      bind_parameters ge e m ((id, ty) :: params) (v₁ :: vl) m₂

def block_of_binding (ge : genv)
    (id_b_ty : Ident × (Block × Ctypes.type)) : Block × Int × Int :=
  (id_b_ty.2.1, 0, sizeof ge id_b_ty.2.2)

def blocks_of_env (ge : genv) (e : env) :
    List (Block × Int × Int) :=
  (PTree.elements e).map (block_of_binding ge)

def select_switch_default : labeled_statements → labeled_statements
  | .LSnil => .LSnil
  | sl@(.LScons none _ _) => sl
  | .LScons (some _) _ sl => select_switch_default sl

def select_switch_case (n : Int) :
    labeled_statements → Option labeled_statements
  | .LSnil => none
  | .LScons none _ sl => select_switch_case n sl
  | sl@(.LScons (some c) _ tail) =>
      if c = n then some sl else select_switch_case n tail

def select_switch (n : Int) (sl : labeled_statements) : labeled_statements :=
  match select_switch_case n sl with
  | some sl' => sl'
  | none => select_switch_default sl

def seq_of_labeled_statement : labeled_statements → statement
  | .LSnil => .Sskip
  | .LScons _ s sl => .Ssequence s (seq_of_labeled_statement sl)

inductive cast_arguments (m : Mem) :
    exprlist → List Ctypes.type → List Val → Prop where
  | cast_args_nil : cast_arguments m .Enil [] []
  | cast_args_cons (v ty el targ₁ targs v₁ vl)
      (hcast : sem_cast v ty targ₁ m = some v₁)
      (htail : cast_arguments m el targs vl) :
      cast_arguments m (.Econs (.Eval v ty) el) (targ₁ :: targs) (v₁ :: vl)

/-! ## Reduction semantics for expressions -/

inductive lred (ge : genv) (e : env) : expr → Mem → expr → Mem → Prop where
  | red_var_local (x ty m b)
      (hget : PTree.get x e = some (b, ty)) :
      lred ge e (.Evar x ty) m (.Eloc b POfs.zero .Full ty) m
  | red_var_global (x ty m b)
      (hlocal : PTree.get x e = none)
      (hsymbol : Genv.find_symbol ge.genv_genv x = some b) :
      lred ge e (.Evar x ty) m (.Eloc b POfs.zero .Full ty) m
  | red_deref (b ofs ty₁ ty m) :
      lred ge e (.Ederef (.Eval (.Vptr b ofs) ty₁) ty) m
        (.Eloc b ofs .Full ty) m
  | red_field_struct (b ofs id co a f ty m delta bf)
      (hcomp : PTree.get id ge.genv_cenv = some co)
      (hoffset : field_offset ge f co.co_members = .ok (delta, bf)) :
      lred ge e (.Efield (.Eval (.Vptr b ofs) (.Tstruct id a)) f ty) m
        (.Eloc b (POfs.add ofs (POfs.repr delta)) bf ty) m
  | red_field_union (b ofs id co a f ty m delta bf)
      (hcomp : PTree.get id ge.genv_cenv = some co)
      (hoffset : union_field_offset ge f co.co_members = .ok (delta, bf)) :
      lred ge e (.Efield (.Eval (.Vptr b ofs) (.Tunion id a)) f ty) m
        (.Eloc b (POfs.add ofs (POfs.repr delta)) bf ty) m

inductive rred [ExternalCalls] (ge : genv) :
    expr → Mem → Trace → expr → Mem → Prop where
  | red_rvalof (b ofs bf ty m t v)
      (hderef : deref_loc ge ty m b ofs bf t v) :
      rred ge (.Evalof (.Eloc b ofs bf ty) ty) m t (.Eval v ty) m
  | red_addrof (b ofs ty₁ ty m) :
      rred ge (.Eaddrof (.Eloc b ofs .Full ty₁) ty) m E0
        (.Eval (.Vptr b ofs) ty) m
  | red_unop (op v₁ ty₁ ty m v)
      (hsem : sem_unary_operation op v₁ ty₁ m = some v) :
      rred ge (.Eunop op (.Eval v₁ ty₁) ty) m E0 (.Eval v ty) m
  | red_binop (op v₁ ty₁ v₂ ty₂ ty m v)
      (hsem : sem_binary_operation ge op v₁ ty₁ v₂ ty₂ m = some v) :
      rred ge (.Ebinop op (.Eval v₁ ty₁) (.Eval v₂ ty₂) ty) m E0
        (.Eval v ty) m
  | red_cast (ty v₁ ty₁ m v)
      (hsem : sem_cast v₁ ty₁ ty m = some v) :
      rred ge (.Ecast (.Eval v₁ ty₁) ty) m E0 (.Eval v ty) m
  | red_seqand_true (v₁ ty₁ r₂ ty m)
      (hbool : bool_val v₁ ty₁ m = some true) :
      rred ge (.Eseqand (.Eval v₁ ty₁) r₂ ty) m E0
        (.Eparen r₂ type_bool ty) m
  | red_seqand_false (v₁ ty₁ r₂ ty m)
      (hbool : bool_val v₁ ty₁ m = some false) :
      rred ge (.Eseqand (.Eval v₁ ty₁) r₂ ty) m E0
        (.Eval (.Vint I32.zero) ty) m
  | red_seqor_true (v₁ ty₁ r₂ ty m)
      (hbool : bool_val v₁ ty₁ m = some true) :
      rred ge (.Eseqor (.Eval v₁ ty₁) r₂ ty) m E0
        (.Eval (.Vint I32.one) ty) m
  | red_seqor_false (v₁ ty₁ r₂ ty m)
      (hbool : bool_val v₁ ty₁ m = some false) :
      rred ge (.Eseqor (.Eval v₁ ty₁) r₂ ty) m E0
        (.Eparen r₂ type_bool ty) m
  | red_condition (v₁ ty₁ r₁ r₂ ty b m)
      (hbool : bool_val v₁ ty₁ m = some b) :
      rred ge (.Econdition (.Eval v₁ ty₁) r₁ r₂ ty) m E0
        (.Eparen (if b then r₁ else r₂) ty ty) m
  | red_sizeof (ty₁ ty m) :
      rred ge (.Esizeof ty₁ ty) m E0
        (.Eval (Vptrofs (POfs.repr (sizeof ge ty₁))) ty) m
  | red_alignof (ty₁ ty m) :
      rred ge (.Ealignof ty₁ ty) m E0
        (.Eval (Vptrofs (POfs.repr (alignof ge ty₁))) ty) m
  | red_assign (b ofs ty₁ bf v₂ ty₂ m v t m' v')
      (hcast : sem_cast v₂ ty₂ ty₁ m = some v)
      (hassign : assign_loc ge ty₁ m b ofs bf v t m' v') :
      rred ge (.Eassign (.Eloc b ofs bf ty₁) (.Eval v₂ ty₂) ty₁) m
        t (.Eval v' ty₁) m'
  | red_assignop (op b ofs ty₁ bf v₂ ty₂ tyres m t v₁)
      (hderef : deref_loc ge ty₁ m b ofs bf t v₁) :
      rred ge
        (.Eassignop op (.Eloc b ofs bf ty₁) (.Eval v₂ ty₂) tyres ty₁) m
        t (.Eassign (.Eloc b ofs bf ty₁)
          (.Ebinop op (.Eval v₁ ty₁) (.Eval v₂ ty₂) tyres) ty₁) m
  | red_postincr (id b ofs ty bf m t v₁ op)
      (hderef : deref_loc ge ty m b ofs bf t v₁)
      (hop : op = match id with | .Incr => .Oadd | .Decr => .Osub) :
      rred ge (.Epostincr id (.Eloc b ofs bf ty) ty) m t
        (.Ecomma
          (.Eassign (.Eloc b ofs bf ty)
            (.Ebinop op (.Eval v₁ ty) (.Eval (.Vint I32.one) type_int32s)
              (incrdecr_type ty)) ty)
          (.Eval v₁ ty) ty) m
  | red_comma (v ty₁ r₂ ty m)
      (htype : typeof r₂ = ty) :
      rred ge (.Ecomma (.Eval v ty₁) r₂ ty) m E0 r₂ m
  | red_paren (v₁ ty₁ ty₂ ty m v)
      (hcast : sem_cast v₁ ty₁ ty₂ m = some v) :
      rred ge (.Eparen (.Eval v₁ ty₁) ty₂ ty) m E0 (.Eval v ty) m
  | red_builtin (ef tyargs el ty m vargs t vres m')
      (hargs : cast_arguments m el tyargs vargs)
      (hext : external_call ef ge vargs m t vres m') :
      rred ge (.Ebuiltin ef tyargs el ty) m t (.Eval vres ty) m'

inductive callred (ge : genv) : expr → Mem → fundef → List Val → Ctypes.type → Prop where
  | red_call (vf tyf m tyargs tyres cconv el ty fd vargs)
      (hfind : Genv.find_funct ge.genv_genv vf = some fd)
      (hargs : cast_arguments m el tyargs vargs)
      (htype : type_of_fundef fd = .Tfunction tyargs tyres cconv)
      (hclass : classify_fun tyf = .fun_case_f tyargs tyres cconv) :
      callred ge (.Ecall (.Eval vf tyf) el ty) m fd vargs ty

inductive kind : Type where
  | LV
  | RV

mutual
  inductive context : kind → kind → (expr → expr) → Prop where
    | ctx_top (k) : context k k (fun x => x)
    | ctx_deref (k C ty) (hctx : context k .RV C) :
        context k .LV (fun x => .Ederef (C x) ty)
    | ctx_field (k C f ty) (hctx : context k .RV C) :
        context k .LV (fun x => .Efield (C x) f ty)
    | ctx_rvalof (k C ty) (hctx : context k .LV C) :
        context k .RV (fun x => .Evalof (C x) ty)
    | ctx_addrof (k C ty) (hctx : context k .LV C) :
        context k .RV (fun x => .Eaddrof (C x) ty)
    | ctx_unop (k C op ty) (hctx : context k .RV C) :
        context k .RV (fun x => .Eunop op (C x) ty)
    | ctx_binop_left (k C op e₂ ty) (hctx : context k .RV C) :
        context k .RV (fun x => .Ebinop op (C x) e₂ ty)
    | ctx_binop_right (k C op e₁ ty) (hctx : context k .RV C) :
        context k .RV (fun x => .Ebinop op e₁ (C x) ty)
    | ctx_cast (k C ty) (hctx : context k .RV C) :
        context k .RV (fun x => .Ecast (C x) ty)
    | ctx_seqand (k C r₂ ty) (hctx : context k .RV C) :
        context k .RV (fun x => .Eseqand (C x) r₂ ty)
    | ctx_seqor (k C r₂ ty) (hctx : context k .RV C) :
        context k .RV (fun x => .Eseqor (C x) r₂ ty)
    | ctx_condition (k C r₂ r₃ ty) (hctx : context k .RV C) :
        context k .RV (fun x => .Econdition (C x) r₂ r₃ ty)
    | ctx_assign_left (k C e₂ ty) (hctx : context k .LV C) :
        context k .RV (fun x => .Eassign (C x) e₂ ty)
    | ctx_assign_right (k C e₁ ty) (hctx : context k .RV C) :
        context k .RV (fun x => .Eassign e₁ (C x) ty)
    | ctx_assignop_left (k C op e₂ tyres ty) (hctx : context k .LV C) :
        context k .RV (fun x => .Eassignop op (C x) e₂ tyres ty)
    | ctx_assignop_right (k C op e₁ tyres ty) (hctx : context k .RV C) :
        context k .RV (fun x => .Eassignop op e₁ (C x) tyres ty)
    | ctx_postincr (k C id ty) (hctx : context k .LV C) :
        context k .RV (fun x => .Epostincr id (C x) ty)
    | ctx_call_left (k C el ty) (hctx : context k .RV C) :
        context k .RV (fun x => .Ecall (C x) el ty)
    | ctx_call_right (k C e₁ ty) (hctx : contextlist k C) :
        context k .RV (fun x => .Ecall e₁ (C x) ty)
    | ctx_builtin (k C ef tyargs ty) (hctx : contextlist k C) :
        context k .RV (fun x => .Ebuiltin ef tyargs (C x) ty)
    | ctx_comma (k C e₂ ty) (hctx : context k .RV C) :
        context k .RV (fun x => .Ecomma (C x) e₂ ty)
    | ctx_paren (k C tycast ty) (hctx : context k .RV C) :
        context k .RV (fun x => .Eparen (C x) tycast ty)

  inductive contextlist : kind → (expr → exprlist) → Prop where
    | ctx_list_head (k C el) (hctx : context k .RV C) :
        contextlist k (fun x => .Econs (C x) el)
    | ctx_list_tail (k C e₁) (hctx : contextlist k C) :
        contextlist k (fun x => .Econs e₁ (C x))
end

inductive imm_safe [ExternalCalls] (ge : genv) (e : env) :
    kind → expr → Mem → Prop where
  | imm_safe_val (v ty m) : imm_safe ge e .RV (.Eval v ty) m
  | imm_safe_loc (b ofs bf ty m) : imm_safe ge e .LV (.Eloc b ofs bf ty) m
  | imm_safe_lred (to C a m a' m')
      (hred : lred ge e a m a' m')
      (hctx : context .LV to C) :
      imm_safe ge e to (C a) m
  | imm_safe_rred (to C a m t a' m')
      (hred : rred ge a m t a' m')
      (hctx : context .RV to C) :
      imm_safe ge e to (C a) m
  | imm_safe_callred (to C a m fd args ty)
      (hred : callred ge a m fd args ty)
      (hctx : context .RV to C) :
      imm_safe ge e to (C a) m

def not_stuck [ExternalCalls] (ge : genv) (e : env) (a : expr) (m : Mem) : Prop :=
  ∀ k C a', context k .RV C → a = C a' → imm_safe ge e k a' m

theorem red_selection [ExternalCalls] (ge : genv)
    (v₁ : Val) (ty₁ : Ctypes.type) (v₂ : Val) (ty₂ : Ctypes.type)
    (v₃ : Val) (ty₃ ty : Ctypes.type) (m : Mem) (b : Bool)
    (v₂' v₃' : Val)
    (hnvoid : ty ≠ .Tvoid)
    (hbool : bool_val v₁ ty₁ m = some b)
    (hcast₂ : sem_cast v₂ ty₂ ty m = some v₂')
    (hcast₃ : sem_cast v₃ ty₃ ty m = some v₃') :
    rred ge (Eselection (.Eval v₁ ty₁) (.Eval v₂ ty₂)
      (.Eval v₃ ty₃) ty) m E0
      (.Eval (if b then v₂' else v₃') ty) m := by
  let t := typ_of_type ty
  let x := inj_type t
  let sg : Signature := ⟨[.Xint, x, x], x, cc_default⟩
  have hlk : lookup_builtin_function "__builtin_sel" sg =
      some (.BI_standard (.BI_select t)) := by
    dsimp [sg, x, t]
    cases ty with
    | Tvoid => contradiction
    | Tint sz si a => cases sz <;> rfl
    | Tlong si a => rfl
    | Tfloat sz a => cases sz <;> rfl
    | Tpointer elem a => simp [typ_of_type, Tptr, lookup_builtin_function,
        lookup_builtin, standard_builtin_table, standard_builtin_sig,
        inj_type, Archi.ptr64]
    | Tarray elem sz a => simp [typ_of_type, Tptr, lookup_builtin_function,
        lookup_builtin, standard_builtin_table, standard_builtin_sig,
        inj_type, Archi.ptr64]
    | Tfunction args res cc => simp [typ_of_type, Tptr, lookup_builtin_function,
        lookup_builtin, standard_builtin_table, standard_builtin_sig,
        inj_type, Archi.ptr64]
    | Tstruct id a => simp [typ_of_type, Tptr, lookup_builtin_function,
        lookup_builtin, standard_builtin_table, standard_builtin_sig,
        inj_type, Archi.ptr64]
    | Tunion id a => simp [typ_of_type, Tptr, lookup_builtin_function,
        lookup_builtin, standard_builtin_table, standard_builtin_sig,
        inj_type, Archi.ptr64]
  let v' := if b then v₂' else v₃'
  have hcasted : val_casted v' ty := by
    dsimp [v']
    cases b
    · exact cast_val_is_casted v₃ ty₃ ty v₃' m hcast₃
    · exact cast_val_is_casted v₂ ty₂ ty v₂' m hcast₂
  have htype : Val.has_type v' t :=
    val_casted_has_type v' ty hcasted hnvoid
  have hnorm : Val.normalize v' t = v' := Val.normalize_idem v' t htype
  have hcbool : sem_cast v₁ ty₁ type_bool m = some (Val.of_bool b) := by
    unfold type_bool
    rw [cast_bool_bool_val, hbool]
  have hargs : cast_arguments m
      (.Econs (.Eval v₁ ty₁)
        (.Econs (.Eval v₂ ty₂) (.Econs (.Eval v₃ ty₃) .Enil)))
      [type_bool, ty, ty] [Val.of_bool b, v₂', v₃'] :=
    .cast_args_cons _ _ _ _ _ _ _ hcbool
      (.cast_args_cons _ _ _ _ _ _ _ hcast₂
        (.cast_args_cons _ _ _ _ _ _ _ hcast₃ .cast_args_nil))
  have hext : external_call (.EF_builtin "__builtin_sel" sg) ge
      [Val.of_bool b, v₂', v₃'] m E0 v' m := by
    change builtin_or_external_sem "__builtin_sel" sg ge
      [Val.of_bool b, v₂', v₃'] m E0 v' m
    rw [builtin_or_external_sem, hlk]
    apply KnownBuiltinSem.intro
    dsimp [builtin_function_sem, standard_builtin_sem, v']
    cases b <;> simp [Val.of_bool, Vtrue, Vfalse, v'] at hnorm ⊢
    all_goals exact hnorm
  simpa [Eselection, sg, x, t, v'] using
    (rred.red_builtin (ge := ge) _ _ _ _ _ _ _ _ _ hargs hext)

theorem ctx_selection_1 (k : kind) (C : expr → expr) (r₂ r₃ : expr)
    (ty : Ctypes.type) (hctx : context k .RV C) :
    context k .RV (fun x => Eselection (C x) r₂ r₃ ty) := by
  apply context.ctx_builtin
  exact .ctx_list_head k C _ hctx

theorem ctx_selection_2 (k : kind) (r₁ : expr) (C : expr → expr)
    (r₃ : expr) (ty : Ctypes.type) (hctx : context k .RV C) :
    context k .RV (fun x => Eselection r₁ (C x) r₃ ty) := by
  apply context.ctx_builtin
  exact .ctx_list_tail k _ r₁ (.ctx_list_head k C _ hctx)

theorem ctx_selection_3 (k : kind) (r₁ r₂ : expr) (C : expr → expr)
    (ty : Ctypes.type) (hctx : context k .RV C) :
    context k .RV (fun x => Eselection r₁ r₂ (C x) ty) := by
  apply context.ctx_builtin
  exact .ctx_list_tail k _ r₁
    (.ctx_list_tail k _ r₂ (.ctx_list_head k C .Enil hctx))

/-! ## Transition semantics -/

inductive cont : Type where
  | Kstop
  | Kdo (k : cont)
  | Kseq (s : statement) (k : cont)
  | Kifthenelse (s₁ s₂ : statement) (k : cont)
  | Kwhile1 (a : expr) (s : statement) (k : cont)
  | Kwhile2 (a : expr) (s : statement) (k : cont)
  | Kdowhile1 (a : expr) (s : statement) (k : cont)
  | Kdowhile2 (a : expr) (s : statement) (k : cont)
  | Kfor2 (a₂ : expr) (a₃ s : statement) (k : cont)
  | Kfor3 (a₂ : expr) (a₃ s : statement) (k : cont)
  | Kfor4 (a₂ : expr) (a₃ s : statement) (k : cont)
  | Kswitch1 (sl : labeled_statements) (k : cont)
  | Kswitch2 (k : cont)
  | Kreturn (k : cont)
  | Kcall (f : function) (e : env) (C : expr → expr)
      (ty : Ctypes.type) (k : cont)

def call_cont : cont → cont
  | .Kstop => .Kstop
  | .Kdo k => k
  | .Kseq _ k
  | .Kifthenelse _ _ k
  | .Kwhile1 _ _ k
  | .Kwhile2 _ _ k
  | .Kdowhile1 _ _ k
  | .Kdowhile2 _ _ k
  | .Kfor2 _ _ _ k
  | .Kfor3 _ _ _ k
  | .Kfor4 _ _ _ k
  | .Kswitch1 _ k
  | .Kswitch2 k
  | .Kreturn k => call_cont k
  | k@(.Kcall ..) => k

def is_call_cont : cont → Prop
  | .Kstop | .Kcall .. => True
  | _ => False

inductive state : Type where
  | State (f : function) (s : statement) (k : cont) (e : env) (m : Mem)
  | ExprState (f : function) (r : expr) (k : cont) (e : env) (m : Mem)
  | Callstate (fd : fundef) (args : List Val) (k : cont) (m : Mem)
  | Returnstate (res : Val) (k : cont) (m : Mem)
  | Stuckstate

mutual
  def find_label (lbl : label) : statement → cont → Option (statement × cont)
    | .Ssequence s₁ s₂, k =>
        match find_label lbl s₁ (.Kseq s₂ k) with
        | some sk => some sk
        | none => find_label lbl s₂ k
    | .Sifthenelse _ s₁ s₂, k =>
        match find_label lbl s₁ k with
        | some sk => some sk
        | none => find_label lbl s₂ k
    | .Swhile a s, k => find_label lbl s (.Kwhile2 a s k)
    | .Sdowhile a s, k => find_label lbl s (.Kdowhile1 a s k)
    | .Sfor a₁ a₂ a₃ s, k =>
        match find_label lbl a₁ (.Kseq (.Sfor .Sskip a₂ a₃ s) k) with
        | some sk => some sk
        | none =>
            match find_label lbl s (.Kfor3 a₂ a₃ s k) with
            | some sk => some sk
            | none => find_label lbl a₃ (.Kfor4 a₂ a₃ s k)
    | .Sswitch _ sl, k => find_label_ls lbl sl (.Kswitch2 k)
    | .Slabel lbl' s, k =>
        if lbl = lbl' then some (s, k) else find_label lbl s k
    | _, _ => none

  def find_label_ls (lbl : label) :
      labeled_statements → cont → Option (statement × cont)
    | .LSnil, _ => none
    | .LScons _ s sl, k =>
        match find_label lbl s (.Kseq (seq_of_labeled_statement sl) k) with
        | some sk => some sk
        | none => find_label_ls lbl sl k
end

inductive estep [ExternalCalls] (ge : genv) : state → Trace → state → Prop where
  | step_lred (C f a k e m a' m')
      (hred : lred ge e a m a' m')
      (hctx : context .LV .RV C) :
      estep ge (.ExprState f (C a) k e m) E0
        (.ExprState f (C a') k e m')
  | step_rred (C f a k e m t a' m')
      (hred : rred ge a m t a' m')
      (hctx : context .RV .RV C) :
      estep ge (.ExprState f (C a) k e m) t
        (.ExprState f (C a') k e m')
  | step_call (C f a k e m fd vargs ty)
      (hred : callred ge a m fd vargs ty)
      (hctx : context .RV .RV C) :
      estep ge (.ExprState f (C a) k e m) E0
        (.Callstate fd vargs (.Kcall f e C ty k) m)
  | step_stuck (C f a k e m K)
      (hctx : context K .RV C)
      (hunsafe : ¬ imm_safe ge e K a m) :
      estep ge (.ExprState f (C a) k e m) E0 .Stuckstate

inductive sstep [ExternalCalls] (ge : genv) : state → Trace → state → Prop where
  | step_do_1 (f x k e m) :
      sstep ge (.State f (.Sdo x) k e m) E0 (.ExprState f x (.Kdo k) e m)
  | step_do_2 (f v ty k e m) :
      sstep ge (.ExprState f (.Eval v ty) (.Kdo k) e m) E0
        (.State f .Sskip k e m)

  | step_seq (f s₁ s₂ k e m) :
      sstep ge (.State f (.Ssequence s₁ s₂) k e m) E0
        (.State f s₁ (.Kseq s₂ k) e m)
  | step_skip_seq (f s k e m) :
      sstep ge (.State f .Sskip (.Kseq s k) e m) E0 (.State f s k e m)
  | step_continue_seq (f s k e m) :
      sstep ge (.State f .Scontinue (.Kseq s k) e m) E0
        (.State f .Scontinue k e m)
  | step_break_seq (f s k e m) :
      sstep ge (.State f .Sbreak (.Kseq s k) e m) E0
        (.State f .Sbreak k e m)

  | step_ifthenelse_1 (f a s₁ s₂ k e m) :
      sstep ge (.State f (.Sifthenelse a s₁ s₂) k e m) E0
        (.ExprState f a (.Kifthenelse s₁ s₂ k) e m)
  | step_ifthenelse_2 (f v ty s₁ s₂ k e m b)
      (hbool : bool_val v ty m = some b) :
      sstep ge (.ExprState f (.Eval v ty) (.Kifthenelse s₁ s₂ k) e m) E0
        (.State f (if b then s₁ else s₂) k e m)

  | step_while (f x s k e m) :
      sstep ge (.State f (.Swhile x s) k e m) E0
        (.ExprState f x (.Kwhile1 x s k) e m)
  | step_while_false (f v ty x s k e m)
      (hbool : bool_val v ty m = some false) :
      sstep ge (.ExprState f (.Eval v ty) (.Kwhile1 x s k) e m) E0
        (.State f .Sskip k e m)
  | step_while_true (f v ty x s k e m)
      (hbool : bool_val v ty m = some true) :
      sstep ge (.ExprState f (.Eval v ty) (.Kwhile1 x s k) e m) E0
        (.State f s (.Kwhile2 x s k) e m)
  | step_skip_or_continue_while (f s₀ x s k e m)
      (hkind : s₀ = .Sskip ∨ s₀ = .Scontinue) :
      sstep ge (.State f s₀ (.Kwhile2 x s k) e m) E0
        (.State f (.Swhile x s) k e m)
  | step_break_while (f x s k e m) :
      sstep ge (.State f .Sbreak (.Kwhile2 x s k) e m) E0
        (.State f .Sskip k e m)

  | step_dowhile (f a s k e m) :
      sstep ge (.State f (.Sdowhile a s) k e m) E0
        (.State f s (.Kdowhile1 a s k) e m)
  | step_skip_or_continue_dowhile (f s₀ x s k e m)
      (hkind : s₀ = .Sskip ∨ s₀ = .Scontinue) :
      sstep ge (.State f s₀ (.Kdowhile1 x s k) e m) E0
        (.ExprState f x (.Kdowhile2 x s k) e m)
  | step_dowhile_false (f v ty x s k e m)
      (hbool : bool_val v ty m = some false) :
      sstep ge (.ExprState f (.Eval v ty) (.Kdowhile2 x s k) e m) E0
        (.State f .Sskip k e m)
  | step_dowhile_true (f v ty x s k e m)
      (hbool : bool_val v ty m = some true) :
      sstep ge (.ExprState f (.Eval v ty) (.Kdowhile2 x s k) e m) E0
        (.State f (.Sdowhile x s) k e m)
  | step_break_dowhile (f a s k e m) :
      sstep ge (.State f .Sbreak (.Kdowhile1 a s k) e m) E0
        (.State f .Sskip k e m)

  | step_for_start (f a₁ a₂ a₃ s k e m)
      (hnskip : a₁ ≠ .Sskip) :
      sstep ge (.State f (.Sfor a₁ a₂ a₃ s) k e m) E0
        (.State f a₁ (.Kseq (.Sfor .Sskip a₂ a₃ s) k) e m)
  | step_for (f a₂ a₃ s k e m) :
      sstep ge (.State f (.Sfor .Sskip a₂ a₃ s) k e m) E0
        (.ExprState f a₂ (.Kfor2 a₂ a₃ s k) e m)
  | step_for_false (f v ty a₂ a₃ s k e m)
      (hbool : bool_val v ty m = some false) :
      sstep ge (.ExprState f (.Eval v ty) (.Kfor2 a₂ a₃ s k) e m) E0
        (.State f .Sskip k e m)
  | step_for_true (f v ty a₂ a₃ s k e m)
      (hbool : bool_val v ty m = some true) :
      sstep ge (.ExprState f (.Eval v ty) (.Kfor2 a₂ a₃ s k) e m) E0
        (.State f s (.Kfor3 a₂ a₃ s k) e m)
  | step_skip_or_continue_for3 (f x a₂ a₃ s k e m)
      (hkind : x = .Sskip ∨ x = .Scontinue) :
      sstep ge (.State f x (.Kfor3 a₂ a₃ s k) e m) E0
        (.State f a₃ (.Kfor4 a₂ a₃ s k) e m)
  | step_break_for3 (f a₂ a₃ s k e m) :
      sstep ge (.State f .Sbreak (.Kfor3 a₂ a₃ s k) e m) E0
        (.State f .Sskip k e m)
  | step_skip_for4 (f a₂ a₃ s k e m) :
      sstep ge (.State f .Sskip (.Kfor4 a₂ a₃ s k) e m) E0
        (.State f (.Sfor .Sskip a₂ a₃ s) k e m)

  | step_return_0 (f k e m m')
      (hfree : Mem.free_list m (blocks_of_env ge e) = some m') :
      sstep ge (.State f (.Sreturn none) k e m) E0
        (.Returnstate .Vundef (call_cont k) m')
  | step_return_1 (f x k e m) :
      sstep ge (.State f (.Sreturn (some x)) k e m) E0
        (.ExprState f x (.Kreturn k) e m)
  | step_return_2 (f v₁ ty k e m v₂ m')
      (hcast : sem_cast v₁ ty f.fn_return m = some v₂)
      (hfree : Mem.free_list m (blocks_of_env ge e) = some m') :
      sstep ge (.ExprState f (.Eval v₁ ty) (.Kreturn k) e m) E0
        (.Returnstate v₂ (call_cont k) m')
  | step_skip_call (f k e m m')
      (hcall : is_call_cont k)
      (hfree : Mem.free_list m (blocks_of_env ge e) = some m') :
      sstep ge (.State f .Sskip k e m) E0 (.Returnstate .Vundef k m')

  | step_switch (f x sl k e m) :
      sstep ge (.State f (.Sswitch x sl) k e m) E0
        (.ExprState f x (.Kswitch1 sl k) e m)
  | step_expr_switch (f ty sl k e m v n)
      (hswitch : sem_switch_arg v ty = some n) :
      sstep ge (.ExprState f (.Eval v ty) (.Kswitch1 sl k) e m) E0
        (.State f (seq_of_labeled_statement (select_switch n sl))
          (.Kswitch2 k) e m)
  | step_skip_break_switch (f x k e m)
      (hkind : x = .Sskip ∨ x = .Sbreak) :
      sstep ge (.State f x (.Kswitch2 k) e m) E0
        (.State f .Sskip k e m)
  | step_continue_switch (f k e m) :
      sstep ge (.State f .Scontinue (.Kswitch2 k) e m) E0
        (.State f .Scontinue k e m)

  | step_label (f lbl s k e m) :
      sstep ge (.State f (.Slabel lbl s) k e m) E0 (.State f s k e m)
  | step_goto (f lbl k e m s' k')
      (hfind : find_label lbl f.fn_body (call_cont k) = some (s', k')) :
      sstep ge (.State f (.Sgoto lbl) k e m) E0 (.State f s' k' e m)

  | step_internal_function (f vargs k m e m₁ m₂)
      (hnorepet : ListNorepet (var_names f.fn_params ++ var_names f.fn_vars))
      (halloc : alloc_variables ge empty_env m
        (f.fn_params ++ f.fn_vars) e m₁)
      (hbind : bind_parameters ge e m₁ f.fn_params vargs m₂) :
      sstep ge (.Callstate (.Internal f) vargs k m) E0
        (.State f f.fn_body k e m₂)
  | step_external_function (ef targs tres cc vargs k m vres t m')
      (hext : external_call ef ge vargs m t vres m') :
      sstep ge (.Callstate (.External ef targs tres cc) vargs k m) t
        (.Returnstate vres k m')
  | step_returnstate (v f e C ty k m) :
      sstep ge (.Returnstate v (.Kcall f e C ty k) m) E0
        (.ExprState f (C (.Eval v ty)) k e m)

def step [ExternalCalls] (ge : genv) (S : state) (t : Trace) (S' : state) : Prop :=
  estep ge S t S' ∨ sstep ge S t S'

/-! ## Whole-program semantics -/

inductive initial_state (p : program) : state → Prop where
  | initial_state_intro (b f m₀)
      (hmem : Genv.init_mem (Ctypes.program_of_program p) = some m₀)
      (hsymbol : Genv.find_symbol (globalenv p).genv_genv p.prog_main = some b)
      (hfun : Genv.find_funct_ptr (globalenv p).genv_genv b = some f)
      (htype : type_of_fundef f =
        .Tfunction [] type_int32s cc_default) :
      initial_state p (.Callstate f [] .Kstop m₀)

inductive final_state : state → Int32 → Prop where
  | final_state_intro (r m) :
      final_state (.Returnstate (.Vint r) .Kstop m) r

def semantics [ExternalCalls] (p : program) : Smallstep.Semantics :=
  { State := state
    Genv := genv
    step := step
    initial_state := initial_state p
    final_state := final_state
    globalenv := globalenv p
    symbolenv := Genv.to_senv (globalenv p).genv_genv }

private theorem deref_loc_trace_length (ge : genv) (ty : Ctypes.type)
    (m : Mem) (b : Block) (ofs : Ptrofs) (bf : bitfield)
    (t : Trace) (v : Val) (h : deref_loc ge ty m b ofs bf t v) :
    t.length ≤ 1 := by
  cases h with
  | deref_loc_volatile _ _ _ _ _ hload => cases hload <;> simp [E0]
  | _ => simp [E0]

private theorem assign_loc_trace_length (ge : genv) (ty : Ctypes.type)
    (m : Mem) (b : Block) (ofs : Ptrofs) (bf : bitfield) (v : Val)
    (t : Trace) (m' : Mem) (v' : Val)
    (h : assign_loc ge ty m b ofs bf v t m' v') : t.length ≤ 1 := by
  cases h with
  | assign_loc_volatile _ _ _ _ _ _ hstore => cases hstore <;> simp [E0]
  | _ => simp [E0]

private theorem rred_trace_length [ExternalCalls] (ge : genv)
    (a : expr) (m : Mem) (t : Trace) (a' : expr) (m' : Mem)
    (h : rred ge a m t a' m') : t.length ≤ 1 := by
  cases h with
  | red_rvalof _ _ _ _ _ _ _ hderef =>
      exact deref_loc_trace_length _ _ _ _ _ _ _ _ hderef
  | red_assign _ _ _ _ _ _ _ _ _ _ _ _ hassign =>
      exact assign_loc_trace_length _ _ _ _ _ _ _ _ _ _ hassign
  | red_assignop _ _ _ _ _ _ _ _ _ _ _ hderef =>
      exact deref_loc_trace_length _ _ _ _ _ _ _ _ hderef
  | red_postincr _ _ _ _ _ _ _ _ _ hderef _ =>
      exact deref_loc_trace_length _ _ _ _ _ _ _ _ hderef
  | red_builtin ef _ _ _ m vargs t vres m' _ hext =>
      exact external_call_trace_length ef ge vargs m t vres m' hext
  | _ => simp [E0]

theorem semantics_single_events [ExternalCalls] (p : program) :
    Smallstep.single_events (semantics p) := by
  intro s t s' hstep
  change step (globalenv p) s t s' at hstep
  rcases hstep with hestep | hsstep
  · cases hestep with
    | step_rred _ _ _ _ _ _ _ _ _ hred _ =>
        exact rred_trace_length _ _ _ _ _ _ hred
    | _ => simp [E0]
  · cases hsstep with
    | step_external_function ef _ _ _ vargs _ m vres t m' hext =>
        exact external_call_trace_length ef (globalenv p) vargs m t vres m' hext
    | _ => simp [E0]

end Csem
end LCC
