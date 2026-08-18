/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/Cstrategy.v`.

  A deterministic, left-to-right evaluation strategy for CompCert C.
-/
import LCC.Cfrontend.Csem

namespace LCC
namespace Cstrategy

open Ctypes Cop Csyntax Csem

/-! ## Definition of the strategy -/

def simple : expr → Bool
  | .Eloc .. | .Evar .. | .Eval .. | .Esizeof .. | .Ealignof .. => true
  | .Ederef r _ | .Efield r _ _ | .Eaddrof r _ | .Eunop _ r _
  | .Ecast r _ => simple r
  | .Evalof l _ => simple l && !type_is_volatile (typeof l)
  | .Ebinop _ r₁ r₂ _ => simple r₁ && simple r₂
  | .Eseqand .. | .Eseqor .. | .Econdition .. | .Eassign ..
  | .Eassignop .. | .Epostincr .. | .Ecomma .. | .Ecall ..
  | .Ebuiltin .. | .Eparen .. => false

def simplelist : exprlist → Bool
  | .Enil => true
  | .Econs r rl => simple r && simplelist rl

mutual
  inductive eval_simple_lvalue (ge : Csem.genv) (e : env) (m : Mem) :
      expr → Block → Ptrofs → bitfield → Prop where
    | esl_loc (b ofs ty bf) :
        eval_simple_lvalue ge e m (.Eloc b ofs bf ty) b ofs bf
    | esl_var_local (x ty b)
        (hget : PTree.get x e = some (b, ty)) :
        eval_simple_lvalue ge e m (.Evar x ty) b POfs.zero .Full
    | esl_var_global (x ty b)
        (hlocal : PTree.get x e = none)
        (hsymbol : Genv.find_symbol ge.genv_genv x = some b) :
        eval_simple_lvalue ge e m (.Evar x ty) b POfs.zero .Full
    | esl_deref (r ty b ofs)
        (hr : eval_simple_rvalue ge e m r (.Vptr b ofs)) :
        eval_simple_lvalue ge e m (.Ederef r ty) b ofs .Full
    | esl_field_struct (r f ty b ofs id co a delta bf)
        (hr : eval_simple_rvalue ge e m r (.Vptr b ofs))
        (htype : typeof r = .Tstruct id a)
        (hcomp : PTree.get id ge.genv_cenv = some co)
        (hoff : field_offset ge f co.co_members = .ok (delta, bf)) :
        eval_simple_lvalue ge e m (.Efield r f ty) b
          (POfs.add ofs (POfs.repr delta)) bf
    | esl_field_union (r f ty b ofs id co a delta bf)
        (hr : eval_simple_rvalue ge e m r (.Vptr b ofs))
        (htype : typeof r = .Tunion id a)
        (hoff : union_field_offset ge f co.co_members = .ok (delta, bf))
        (hcomp : PTree.get id ge.genv_cenv = some co) :
        eval_simple_lvalue ge e m (.Efield r f ty) b
          (POfs.add ofs (POfs.repr delta)) bf

  inductive eval_simple_rvalue (ge : Csem.genv) (e : env) (m : Mem) :
      expr → Val → Prop where
    | esr_val (v ty) : eval_simple_rvalue ge e m (.Eval v ty) v
    | esr_rvalof (b ofs bf l ty v)
        (hl : eval_simple_lvalue ge e m l b ofs bf)
        (htype : ty = typeof l)
        (hvolatile : type_is_volatile ty = false)
        (hderef : deref_loc ge ty m b ofs bf E0 v) :
        eval_simple_rvalue ge e m (.Evalof l ty) v
    | esr_addrof (b ofs l ty)
        (hl : eval_simple_lvalue ge e m l b ofs .Full) :
        eval_simple_rvalue ge e m (.Eaddrof l ty) (.Vptr b ofs)
    | esr_unop (op r₁ ty v₁ v)
        (hr : eval_simple_rvalue ge e m r₁ v₁)
        (hsem : sem_unary_operation op v₁ (typeof r₁) m = some v) :
        eval_simple_rvalue ge e m (.Eunop op r₁ ty) v
    | esr_binop (op r₁ r₂ ty v₁ v₂ v)
        (hr₁ : eval_simple_rvalue ge e m r₁ v₁)
        (hr₂ : eval_simple_rvalue ge e m r₂ v₂)
        (hsem : sem_binary_operation ge op v₁ (typeof r₁)
          v₂ (typeof r₂) m = some v) :
        eval_simple_rvalue ge e m (.Ebinop op r₁ r₂ ty) v
    | esr_cast (ty r₁ v₁ v)
        (hr : eval_simple_rvalue ge e m r₁ v₁)
        (hsem : sem_cast v₁ (typeof r₁) ty m = some v) :
        eval_simple_rvalue ge e m (.Ecast r₁ ty) v
    | esr_sizeof (ty₁ ty) :
        eval_simple_rvalue ge e m (.Esizeof ty₁ ty)
          (Vptrofs (POfs.repr (sizeof ge ty₁)))
    | esr_alignof (ty₁ ty) :
        eval_simple_rvalue ge e m (.Ealignof ty₁ ty)
          (Vptrofs (POfs.repr (alignof ge ty₁)))
end

inductive eval_simple_list (ge : Csem.genv) (e : env) (m : Mem) :
    exprlist → List Ctypes.type → List Val → Prop where
  | esrl_nil : eval_simple_list ge e m .Enil [] []
  | esrl_cons (r rl ty tyl v vl v')
      (hr : eval_simple_rvalue ge e m r v')
      (hcast : sem_cast v' (typeof r) ty m = some v)
      (htail : eval_simple_list ge e m rl tyl vl) :
      eval_simple_list ge e m (.Econs r rl) (ty :: tyl) (v :: vl)

mutual
  inductive leftcontext : kind → kind → (expr → expr) → Prop where
    | lctx_top (k) : leftcontext k k (fun x => x)
    | lctx_deref (k C ty) (hctx : leftcontext k .RV C) :
        leftcontext k .LV (fun x => .Ederef (C x) ty)
    | lctx_field (k C f ty) (hctx : leftcontext k .RV C) :
        leftcontext k .LV (fun x => .Efield (C x) f ty)
    | lctx_rvalof (k C ty) (hctx : leftcontext k .LV C) :
        leftcontext k .RV (fun x => .Evalof (C x) ty)
    | lctx_addrof (k C ty) (hctx : leftcontext k .LV C) :
        leftcontext k .RV (fun x => .Eaddrof (C x) ty)
    | lctx_unop (k C op ty) (hctx : leftcontext k .RV C) :
        leftcontext k .RV (fun x => .Eunop op (C x) ty)
    | lctx_binop_left (k C op e₂ ty) (hctx : leftcontext k .RV C) :
        leftcontext k .RV (fun x => .Ebinop op (C x) e₂ ty)
    | lctx_binop_right (k C op e₁ ty)
        (hsimple : simple e₁ = true) (hctx : leftcontext k .RV C) :
        leftcontext k .RV (fun x => .Ebinop op e₁ (C x) ty)
    | lctx_cast (k C ty) (hctx : leftcontext k .RV C) :
        leftcontext k .RV (fun x => .Ecast (C x) ty)
    | lctx_seqand (k C r₂ ty) (hctx : leftcontext k .RV C) :
        leftcontext k .RV (fun x => .Eseqand (C x) r₂ ty)
    | lctx_seqor (k C r₂ ty) (hctx : leftcontext k .RV C) :
        leftcontext k .RV (fun x => .Eseqor (C x) r₂ ty)
    | lctx_condition (k C r₂ r₃ ty) (hctx : leftcontext k .RV C) :
        leftcontext k .RV (fun x => .Econdition (C x) r₂ r₃ ty)
    | lctx_assign_left (k C e₂ ty) (hctx : leftcontext k .LV C) :
        leftcontext k .RV (fun x => .Eassign (C x) e₂ ty)
    | lctx_assign_right (k C e₁ ty)
        (hsimple : simple e₁ = true) (hctx : leftcontext k .RV C) :
        leftcontext k .RV (fun x => .Eassign e₁ (C x) ty)
    | lctx_assignop_left (k C op e₂ tyres ty)
        (hctx : leftcontext k .LV C) :
        leftcontext k .RV (fun x => .Eassignop op (C x) e₂ tyres ty)
    | lctx_assignop_right (k C op e₁ tyres ty)
        (hsimple : simple e₁ = true) (hctx : leftcontext k .RV C) :
        leftcontext k .RV (fun x => .Eassignop op e₁ (C x) tyres ty)
    | lctx_postincr (k C id ty) (hctx : leftcontext k .LV C) :
        leftcontext k .RV (fun x => .Epostincr id (C x) ty)
    | lctx_call_left (k C el ty) (hctx : leftcontext k .RV C) :
        leftcontext k .RV (fun x => .Ecall (C x) el ty)
    | lctx_call_right (k C e₁ ty)
        (hsimple : simple e₁ = true) (hctx : leftcontextlist k C) :
        leftcontext k .RV (fun x => .Ecall e₁ (C x) ty)
    | lctx_builtin (k C ef tyargs ty) (hctx : leftcontextlist k C) :
        leftcontext k .RV (fun x => .Ebuiltin ef tyargs (C x) ty)
    | lctx_comma (k C e₂ ty) (hctx : leftcontext k .RV C) :
        leftcontext k .RV (fun x => .Ecomma (C x) e₂ ty)
    | lctx_paren (k C tycast ty) (hctx : leftcontext k .RV C) :
        leftcontext k .RV (fun x => .Eparen (C x) tycast ty)

  inductive leftcontextlist : kind → (expr → exprlist) → Prop where
    | lctx_list_head (k C el) (hctx : leftcontext k .RV C) :
        leftcontextlist k (fun x => .Econs (C x) el)
    | lctx_list_tail (k C e₁)
        (hsimple : simple e₁ = true) (hctx : leftcontextlist k C) :
        leftcontextlist k (fun x => .Econs e₁ (C x))
end

theorem leftcontext_context (k₁ k₂ : kind) (C : expr → expr)
    (h : leftcontext k₁ k₂ C) : context k₁ k₂ C := by
  exact @leftcontext.rec k₁
    (fun k C _ => context k₁ k C)
    (fun C _ => contextlist k₁ C)
    (.ctx_top k₁)
    (fun C ty _ ih => .ctx_deref k₁ C ty ih)
    (fun C f ty _ ih => .ctx_field k₁ C f ty ih)
    (fun C ty _ ih => .ctx_rvalof k₁ C ty ih)
    (fun C ty _ ih => .ctx_addrof k₁ C ty ih)
    (fun C op ty _ ih => .ctx_unop k₁ C op ty ih)
    (fun C op e₂ ty _ ih => .ctx_binop_left k₁ C op e₂ ty ih)
    (fun C op e₁ ty _ _ ih => .ctx_binop_right k₁ C op e₁ ty ih)
    (fun C ty _ ih => .ctx_cast k₁ C ty ih)
    (fun C r₂ ty _ ih => .ctx_seqand k₁ C r₂ ty ih)
    (fun C r₂ ty _ ih => .ctx_seqor k₁ C r₂ ty ih)
    (fun C r₂ r₃ ty _ ih => .ctx_condition k₁ C r₂ r₃ ty ih)
    (fun C e₂ ty _ ih => .ctx_assign_left k₁ C e₂ ty ih)
    (fun C e₁ ty _ _ ih => .ctx_assign_right k₁ C e₁ ty ih)
    (fun C op e₂ tyres ty _ ih =>
      .ctx_assignop_left k₁ C op e₂ tyres ty ih)
    (fun C op e₁ tyres ty _ _ ih =>
      .ctx_assignop_right k₁ C op e₁ tyres ty ih)
    (fun C id ty _ ih => .ctx_postincr k₁ C id ty ih)
    (fun C el ty _ ih => .ctx_call_left k₁ C el ty ih)
    (fun C e₁ ty _ _ ih => .ctx_call_right k₁ C e₁ ty ih)
    (fun C ef tyargs ty _ ih => .ctx_builtin k₁ C ef tyargs ty ih)
    (fun C e₂ ty _ ih => .ctx_comma k₁ C e₂ ty ih)
    (fun C tycast ty _ ih => .ctx_paren k₁ C tycast ty ih)
    (fun C el _ ih => .ctx_list_head k₁ C el ih)
    (fun C e₁ _ _ ih => .ctx_list_tail k₁ C e₁ ih)
    k₂ C h

theorem leftcontextlist_contextlist (k : kind) (C : expr → exprlist)
    (h : leftcontextlist k C) : contextlist k C := by
  exact @leftcontextlist.rec k
    (fun k' C _ => context k k' C)
    (fun C _ => contextlist k C)
    (.ctx_top k)
    (fun C ty _ ih => .ctx_deref k C ty ih)
    (fun C f ty _ ih => .ctx_field k C f ty ih)
    (fun C ty _ ih => .ctx_rvalof k C ty ih)
    (fun C ty _ ih => .ctx_addrof k C ty ih)
    (fun C op ty _ ih => .ctx_unop k C op ty ih)
    (fun C op e₂ ty _ ih => .ctx_binop_left k C op e₂ ty ih)
    (fun C op e₁ ty _ _ ih => .ctx_binop_right k C op e₁ ty ih)
    (fun C ty _ ih => .ctx_cast k C ty ih)
    (fun C r₂ ty _ ih => .ctx_seqand k C r₂ ty ih)
    (fun C r₂ ty _ ih => .ctx_seqor k C r₂ ty ih)
    (fun C r₂ r₃ ty _ ih => .ctx_condition k C r₂ r₃ ty ih)
    (fun C e₂ ty _ ih => .ctx_assign_left k C e₂ ty ih)
    (fun C e₁ ty _ _ ih => .ctx_assign_right k C e₁ ty ih)
    (fun C op e₂ tyres ty _ ih =>
      .ctx_assignop_left k C op e₂ tyres ty ih)
    (fun C op e₁ tyres ty _ _ ih =>
      .ctx_assignop_right k C op e₁ tyres ty ih)
    (fun C id ty _ ih => .ctx_postincr k C id ty ih)
    (fun C el ty _ ih => .ctx_call_left k C el ty ih)
    (fun C e₁ ty _ _ ih => .ctx_call_right k C e₁ ty ih)
    (fun C ef tyargs ty _ ih => .ctx_builtin k C ef tyargs ty ih)
    (fun C e₂ ty _ ih => .ctx_comma k C e₂ ty ih)
    (fun C tycast ty _ ih => .ctx_paren k C tycast ty ih)
    (fun C el _ ih => .ctx_list_head k C el ih)
    (fun C e₁ _ _ ih => .ctx_list_tail k C e₁ ih)
    C h

inductive estep [ExternalCalls] (ge : Csem.genv) :
    state → Trace → state → Prop where
  | step_expr (f r k e m v ty)
      (heval : eval_simple_rvalue ge e m r v)
      (hnotval : match r with | .Eval .. => False | _ => True)
      (htype : ty = typeof r) :
      estep ge (.ExprState f r k e m) E0 (.ExprState f (.Eval v ty) k e m)
  | step_rvalof_volatile (f C l ty k e m b ofs bf t v)
      (hctx : leftcontext .RV .RV C)
      (heval : eval_simple_lvalue ge e m l b ofs bf)
      (hderef : deref_loc ge ty m b ofs bf t v)
      (htype : ty = typeof l)
      (hvolatile : type_is_volatile ty = true) :
      estep ge (.ExprState f (C (.Evalof l ty)) k e m) t
        (.ExprState f (C (.Eval v ty)) k e m)
  | step_seqand_true (f C r₁ r₂ ty k e m v)
      (hctx : leftcontext .RV .RV C)
      (heval : eval_simple_rvalue ge e m r₁ v)
      (hbool : bool_val v (typeof r₁) m = some true) :
      estep ge (.ExprState f (C (.Eseqand r₁ r₂ ty)) k e m) E0
        (.ExprState f (C (.Eparen r₂ type_bool ty)) k e m)
  | step_seqand_false (f C r₁ r₂ ty k e m v)
      (hctx : leftcontext .RV .RV C)
      (heval : eval_simple_rvalue ge e m r₁ v)
      (hbool : bool_val v (typeof r₁) m = some false) :
      estep ge (.ExprState f (C (.Eseqand r₁ r₂ ty)) k e m) E0
        (.ExprState f (C (.Eval (.Vint I32.zero) ty)) k e m)
  | step_seqor_true (f C r₁ r₂ ty k e m v)
      (hctx : leftcontext .RV .RV C)
      (heval : eval_simple_rvalue ge e m r₁ v)
      (hbool : bool_val v (typeof r₁) m = some true) :
      estep ge (.ExprState f (C (.Eseqor r₁ r₂ ty)) k e m) E0
        (.ExprState f (C (.Eval (.Vint I32.one) ty)) k e m)
  | step_seqor_false (f C r₁ r₂ ty k e m v)
      (hctx : leftcontext .RV .RV C)
      (heval : eval_simple_rvalue ge e m r₁ v)
      (hbool : bool_val v (typeof r₁) m = some false) :
      estep ge (.ExprState f (C (.Eseqor r₁ r₂ ty)) k e m) E0
        (.ExprState f (C (.Eparen r₂ type_bool ty)) k e m)
  | step_condition (f C r₁ r₂ r₃ ty k e m v b)
      (hctx : leftcontext .RV .RV C)
      (heval : eval_simple_rvalue ge e m r₁ v)
      (hbool : bool_val v (typeof r₁) m = some b) :
      estep ge (.ExprState f (C (.Econdition r₁ r₂ r₃ ty)) k e m) E0
        (.ExprState f (C (.Eparen (if b then r₂ else r₃) ty ty)) k e m)
  | step_assign (f C l r ty k e m b ofs bf v v₁ t m' v')
      (hctx : leftcontext .RV .RV C)
      (hl : eval_simple_lvalue ge e m l b ofs bf)
      (hr : eval_simple_rvalue ge e m r v)
      (hcast : sem_cast v (typeof r) (typeof l) m = some v₁)
      (hassign : assign_loc ge (typeof l) m b ofs bf v₁ t m' v')
      (htype : ty = typeof l) :
      estep ge (.ExprState f (C (.Eassign l r ty)) k e m) t
        (.ExprState f (C (.Eval v' ty)) k e m')
  | step_assignop (f C op l r tyres ty k e m b ofs bf v₁ v₂ v₃ v₄
      t₁ t₂ m' v' t)
      (hctx : leftcontext .RV .RV C)
      (hl : eval_simple_lvalue ge e m l b ofs bf)
      (hderef : deref_loc ge (typeof l) m b ofs bf t₁ v₁)
      (hr : eval_simple_rvalue ge e m r v₂)
      (hbinop : sem_binary_operation ge op v₁ (typeof l) v₂ (typeof r) m =
        some v₃)
      (hcast : sem_cast v₃ tyres (typeof l) m = some v₄)
      (hassign : assign_loc ge (typeof l) m b ofs bf v₄ t₂ m' v')
      (htype : ty = typeof l)
      (htrace : t = t₁ ** t₂) :
      estep ge (.ExprState f (C (.Eassignop op l r tyres ty)) k e m) t
        (.ExprState f (C (.Eval v' ty)) k e m')
  | step_assignop_stuck (f C op l r tyres ty k e m b ofs bf v₁ v₂ t)
      (hctx : leftcontext .RV .RV C)
      (hl : eval_simple_lvalue ge e m l b ofs bf)
      (hderef : deref_loc ge (typeof l) m b ofs bf t v₁)
      (hr : eval_simple_rvalue ge e m r v₂)
      (hstuck : match sem_binary_operation ge op v₁ (typeof l) v₂
          (typeof r) m with
        | none => True
        | some v₃ => match sem_cast v₃ tyres (typeof l) m with
          | none => True
          | some v₄ => ∀ t₂ m' v', ¬ assign_loc ge (typeof l) m b ofs bf
            v₄ t₂ m' v')
      (htype : ty = typeof l) :
      estep ge (.ExprState f (C (.Eassignop op l r tyres ty)) k e m) t
        .Stuckstate
  | step_postincr (f C id l ty k e m b ofs bf v₁ v₂ v₃ t₁ t₂ m' v' t)
      (hctx : leftcontext .RV .RV C)
      (hl : eval_simple_lvalue ge e m l b ofs bf)
      (hderef : deref_loc ge ty m b ofs bf t₁ v₁)
      (hincr : sem_incrdecr ge id v₁ ty m = some v₂)
      (hcast : sem_cast v₂ (incrdecr_type ty) ty m = some v₃)
      (hassign : assign_loc ge ty m b ofs bf v₃ t₂ m' v')
      (htype : ty = typeof l)
      (htrace : t = t₁ ** t₂) :
      estep ge (.ExprState f (C (.Epostincr id l ty)) k e m) t
        (.ExprState f (C (.Eval v₁ ty)) k e m')
  | step_postincr_stuck (f C id l ty k e m b ofs bf v₁ t)
      (hctx : leftcontext .RV .RV C)
      (hl : eval_simple_lvalue ge e m l b ofs bf)
      (hderef : deref_loc ge ty m b ofs bf t v₁)
      (hstuck : match sem_incrdecr ge id v₁ ty m with
        | none => True
        | some v₂ => match sem_cast v₂ (incrdecr_type ty) ty m with
          | none => True
          | some v₃ => ∀ t₂ m' v', ¬ assign_loc ge (typeof l) m b ofs bf
            v₃ t₂ m' v')
      (htype : ty = typeof l) :
      estep ge (.ExprState f (C (.Epostincr id l ty)) k e m) t .Stuckstate
  | step_comma (f C r₁ r₂ ty k e m v)
      (hctx : leftcontext .RV .RV C)
      (heval : eval_simple_rvalue ge e m r₁ v)
      (htype : ty = typeof r₂) :
      estep ge (.ExprState f (C (.Ecomma r₁ r₂ ty)) k e m) E0
        (.ExprState f (C r₂) k e m)
  | step_paren (f C r tycast ty k e m v₁ v)
      (hctx : leftcontext .RV .RV C)
      (heval : eval_simple_rvalue ge e m r v₁)
      (hcast : sem_cast v₁ (typeof r) tycast m = some v) :
      estep ge (.ExprState f (C (.Eparen r tycast ty)) k e m) E0
        (.ExprState f (C (.Eval v ty)) k e m)
  | step_call (f C rf rargs ty k e m targs tres cconv vf vargs fd)
      (hctx : leftcontext .RV .RV C)
      (hclass : classify_fun (typeof rf) = .fun_case_f targs tres cconv)
      (hfn : eval_simple_rvalue ge e m rf vf)
      (hargs : eval_simple_list ge e m rargs targs vargs)
      (hfind : Genv.find_funct ge.genv_genv vf = some fd)
      (htype : type_of_fundef fd = .Tfunction targs tres cconv) :
      estep ge (.ExprState f (C (.Ecall rf rargs ty)) k e m) E0
        (.Callstate fd vargs (.Kcall f e C ty k) m)
  | step_builtin (f C ef tyargs rargs ty k e m vargs t vres m')
      (hctx : leftcontext .RV .RV C)
      (hargs : eval_simple_list ge e m rargs tyargs vargs)
      (hext : external_call ef ge vargs m t vres m') :
      estep ge (.ExprState f (C (.Ebuiltin ef tyargs rargs ty)) k e m) t
        (.ExprState f (C (.Eval vres ty)) k e m')

def step [ExternalCalls] (ge : Csem.genv) (S : state) (t : Trace) (S' : state) : Prop :=
  estep ge S t S' ∨ Csem.sstep ge S t S'

/-! ## Properties of contexts -/

theorem context_compose (k₂ k₃ : kind) (C₂ : expr → expr)
    (h₂ : context k₂ k₃ C₂) (k₁ : kind) (C₁ : expr → expr)
    (h₁ : context k₁ k₂ C₁) :
    context k₁ k₃ (fun x => C₂ (C₁ x)) := by
  exact @context.rec k₂
    (fun k₃ C₂ _ => ∀ k₁ C₁, context k₁ k₂ C₁ →
      context k₁ k₃ (fun x => C₂ (C₁ x)))
    (fun C₂ _ => ∀ k₁ C₁, context k₁ k₂ C₁ →
      contextlist k₁ (fun x => C₂ (C₁ x)))
    (fun k₁ C₁ h₁ => by simpa using h₁)
    (fun C ty _ ih k₁ C₁ h₁ => .ctx_deref k₁ _ ty (ih k₁ C₁ h₁))
    (fun C f ty _ ih k₁ C₁ h₁ => .ctx_field k₁ _ f ty (ih k₁ C₁ h₁))
    (fun C ty _ ih k₁ C₁ h₁ => .ctx_rvalof k₁ _ ty (ih k₁ C₁ h₁))
    (fun C ty _ ih k₁ C₁ h₁ => .ctx_addrof k₁ _ ty (ih k₁ C₁ h₁))
    (fun C op ty _ ih k₁ C₁ h₁ => .ctx_unop k₁ _ op ty (ih k₁ C₁ h₁))
    (fun C op e₂ ty _ ih k₁ C₁ h₁ =>
      .ctx_binop_left k₁ _ op e₂ ty (ih k₁ C₁ h₁))
    (fun C op e₁ ty _ ih k₁ C₁ h₁ =>
      .ctx_binop_right k₁ _ op e₁ ty (ih k₁ C₁ h₁))
    (fun C ty _ ih k₁ C₁ h₁ => .ctx_cast k₁ _ ty (ih k₁ C₁ h₁))
    (fun C r₂ ty _ ih k₁ C₁ h₁ => .ctx_seqand k₁ _ r₂ ty (ih k₁ C₁ h₁))
    (fun C r₂ ty _ ih k₁ C₁ h₁ => .ctx_seqor k₁ _ r₂ ty (ih k₁ C₁ h₁))
    (fun C r₂ r₃ ty _ ih k₁ C₁ h₁ =>
      .ctx_condition k₁ _ r₂ r₃ ty (ih k₁ C₁ h₁))
    (fun C e₂ ty _ ih k₁ C₁ h₁ =>
      .ctx_assign_left k₁ _ e₂ ty (ih k₁ C₁ h₁))
    (fun C e₁ ty _ ih k₁ C₁ h₁ =>
      .ctx_assign_right k₁ _ e₁ ty (ih k₁ C₁ h₁))
    (fun C op e₂ tyres ty _ ih k₁ C₁ h₁ =>
      .ctx_assignop_left k₁ _ op e₂ tyres ty (ih k₁ C₁ h₁))
    (fun C op e₁ tyres ty _ ih k₁ C₁ h₁ =>
      .ctx_assignop_right k₁ _ op e₁ tyres ty (ih k₁ C₁ h₁))
    (fun C id ty _ ih k₁ C₁ h₁ =>
      .ctx_postincr k₁ _ id ty (ih k₁ C₁ h₁))
    (fun C el ty _ ih k₁ C₁ h₁ =>
      .ctx_call_left k₁ _ el ty (ih k₁ C₁ h₁))
    (fun C e₁ ty _ ih k₁ C₁ h₁ =>
      .ctx_call_right k₁ _ e₁ ty (ih k₁ C₁ h₁))
    (fun C ef tyargs ty _ ih k₁ C₁ h₁ =>
      .ctx_builtin k₁ _ ef tyargs ty (ih k₁ C₁ h₁))
    (fun C e₂ ty _ ih k₁ C₁ h₁ =>
      .ctx_comma k₁ _ e₂ ty (ih k₁ C₁ h₁))
    (fun C tycast ty _ ih k₁ C₁ h₁ =>
      .ctx_paren k₁ _ tycast ty (ih k₁ C₁ h₁))
    (fun C el _ ih k₁ C₁ h₁ =>
      .ctx_list_head k₁ _ el (ih k₁ C₁ h₁))
    (fun C e₁ _ ih k₁ C₁ h₁ =>
      .ctx_list_tail k₁ _ e₁ (ih k₁ C₁ h₁))
    k₃ C₂ h₂ k₁ C₁ h₁

theorem contextlist_compose (k₂ : kind) (C₂ : expr → exprlist)
    (h₂ : contextlist k₂ C₂) (k₁ : kind) (C₁ : expr → expr)
    (h₁ : context k₁ k₂ C₁) :
    contextlist k₁ (fun x => C₂ (C₁ x)) := by
  exact @contextlist.rec k₂
    (fun k₃ C₂ _ => ∀ k₁ C₁, context k₁ k₂ C₁ →
      context k₁ k₃ (fun x => C₂ (C₁ x)))
    (fun C₂ _ => ∀ k₁ C₁, context k₁ k₂ C₁ →
      contextlist k₁ (fun x => C₂ (C₁ x)))
    (fun k₁ C₁ h₁ => by simpa using h₁)
    (fun C ty _ ih k₁ C₁ h₁ => .ctx_deref k₁ _ ty (ih k₁ C₁ h₁))
    (fun C f ty _ ih k₁ C₁ h₁ => .ctx_field k₁ _ f ty (ih k₁ C₁ h₁))
    (fun C ty _ ih k₁ C₁ h₁ => .ctx_rvalof k₁ _ ty (ih k₁ C₁ h₁))
    (fun C ty _ ih k₁ C₁ h₁ => .ctx_addrof k₁ _ ty (ih k₁ C₁ h₁))
    (fun C op ty _ ih k₁ C₁ h₁ => .ctx_unop k₁ _ op ty (ih k₁ C₁ h₁))
    (fun C op e₂ ty _ ih k₁ C₁ h₁ =>
      .ctx_binop_left k₁ _ op e₂ ty (ih k₁ C₁ h₁))
    (fun C op e₁ ty _ ih k₁ C₁ h₁ =>
      .ctx_binop_right k₁ _ op e₁ ty (ih k₁ C₁ h₁))
    (fun C ty _ ih k₁ C₁ h₁ => .ctx_cast k₁ _ ty (ih k₁ C₁ h₁))
    (fun C r₂ ty _ ih k₁ C₁ h₁ => .ctx_seqand k₁ _ r₂ ty (ih k₁ C₁ h₁))
    (fun C r₂ ty _ ih k₁ C₁ h₁ => .ctx_seqor k₁ _ r₂ ty (ih k₁ C₁ h₁))
    (fun C r₂ r₃ ty _ ih k₁ C₁ h₁ =>
      .ctx_condition k₁ _ r₂ r₃ ty (ih k₁ C₁ h₁))
    (fun C e₂ ty _ ih k₁ C₁ h₁ =>
      .ctx_assign_left k₁ _ e₂ ty (ih k₁ C₁ h₁))
    (fun C e₁ ty _ ih k₁ C₁ h₁ =>
      .ctx_assign_right k₁ _ e₁ ty (ih k₁ C₁ h₁))
    (fun C op e₂ tyres ty _ ih k₁ C₁ h₁ =>
      .ctx_assignop_left k₁ _ op e₂ tyres ty (ih k₁ C₁ h₁))
    (fun C op e₁ tyres ty _ ih k₁ C₁ h₁ =>
      .ctx_assignop_right k₁ _ op e₁ tyres ty (ih k₁ C₁ h₁))
    (fun C id ty _ ih k₁ C₁ h₁ =>
      .ctx_postincr k₁ _ id ty (ih k₁ C₁ h₁))
    (fun C el ty _ ih k₁ C₁ h₁ =>
      .ctx_call_left k₁ _ el ty (ih k₁ C₁ h₁))
    (fun C e₁ ty _ ih k₁ C₁ h₁ =>
      .ctx_call_right k₁ _ e₁ ty (ih k₁ C₁ h₁))
    (fun C ef tyargs ty _ ih k₁ C₁ h₁ =>
      .ctx_builtin k₁ _ ef tyargs ty (ih k₁ C₁ h₁))
    (fun C e₂ ty _ ih k₁ C₁ h₁ =>
      .ctx_comma k₁ _ e₂ ty (ih k₁ C₁ h₁))
    (fun C tycast ty _ ih k₁ C₁ h₁ =>
      .ctx_paren k₁ _ tycast ty (ih k₁ C₁ h₁))
    (fun C el _ ih k₁ C₁ h₁ =>
      .ctx_list_head k₁ _ el (ih k₁ C₁ h₁))
    (fun C e₁ _ ih k₁ C₁ h₁ =>
      .ctx_list_tail k₁ _ e₁ (ih k₁ C₁ h₁))
    C₂ h₂ k₁ C₁ h₁

/-! ## Safe executions -/

def safe [ExternalCalls] (ge : Csem.genv) (s : state) : Prop :=
  ∀ s', Smallstep.Star Csem.step ge s E0 s' →
    (∃ r, final_state s' r) ∨ (∃ t s'', Csem.step ge s' t s'')

theorem safe_steps [ExternalCalls] (ge : Csem.genv) (s s' : state)
    (hsafe : safe ge s) (hsteps : Smallstep.Star Csem.step ge s E0 s') :
    safe ge s' := by
  intro s'' htail
  apply hsafe s''
  exact Smallstep.star_trans Csem.step hsteps htail rfl

theorem star_safe [ExternalCalls] (ge : Csem.genv) (s₁ s₂ : state)
    (t : Trace) (s₃ : state) (hsafe : safe ge s₁)
    (hsteps : Smallstep.Star Csem.step ge s₁ E0 s₂)
    (htail : safe ge s₂ → Smallstep.Star Csem.step ge s₂ t s₃) :
    Smallstep.Star Csem.step ge s₁ t s₃ := by
  exact Smallstep.star_trans Csem.step hsteps
    (htail (safe_steps ge s₁ s₂ hsafe hsteps)) (E0_left t).symm

theorem plus_safe [ExternalCalls] (ge : Csem.genv) (s₁ s₂ : state)
    (t : Trace) (s₃ : state) (hsafe : safe ge s₁)
    (hsteps : Smallstep.Star Csem.step ge s₁ E0 s₂)
    (htail : safe ge s₂ → Smallstep.Plus Csem.step ge s₂ t s₃) :
    Smallstep.Plus Csem.step ge s₁ t s₃ := by
  exact Smallstep.star_plus_trans Csem.step hsteps
    (htail (safe_steps ge s₁ s₂ hsafe hsteps)) (E0_left t).symm

/-- The two proposition families for which the original Coq development
uses excluded middle.  An execution environment supplies these decisions
explicitly, keeping this module constructive. -/
class StrategyDecisions [ExternalCalls] (ge : Csem.genv) where
  immSafe (e : env) (k : kind) (a : expr) (m : Mem) :
    Decidable (imm_safe ge e k a m)
  assignLoc (ty : Ctypes.type) (m : Mem) (b : Block) (ofs : Ptrofs)
      (bf : bitfield) (v : Val) :
    Decidable (∃ t m' v', assign_loc ge ty m b ofs bf v t m' v')

theorem safe_imm_safe [ExternalCalls] (ge : Csem.genv) [StrategyDecisions ge]
    (f : function) (C : expr → expr) (a : expr) (k : cont) (e : env)
    (m : Mem) (K : kind)
    (hsafe : safe ge (.ExprState f (C a) k e m))
    (hctx : context K .RV C) : imm_safe ge e K a m := by
  cases StrategyDecisions.immSafe (ge := ge) e K a m with
  | isTrue hsafeImm => exact hsafeImm
  | isFalse hunsafe =>
      rcases hsafe .Stuckstate
          (Smallstep.star_one Csem.step
            (Or.inl (.step_stuck C f a k e m K hctx hunsafe))) with
        hfinal | hnext
      · rcases hfinal with ⟨r, hfinal⟩
        cases hfinal
      · rcases hnext with ⟨t, s', hstep⟩
        rcases hstep with hestep | hsstep
        · cases hestep
        · cases hsstep

def expr_kind : expr → kind
  | .Eloc .. | .Evar .. | .Ederef .. | .Efield .. => .LV
  | _ => .RV

theorem lred_kind (ge : Csem.genv) (e : env) (a : expr) (m : Mem)
    (a' : expr) (m' : Mem) (h : lred ge e a m a' m') : expr_kind a = .LV := by
  cases h <;> rfl

theorem rred_kind [ExternalCalls] (ge : Csem.genv) (a : expr) (m : Mem)
    (t : Trace) (a' : expr) (m' : Mem) (h : rred ge a m t a' m') :
    expr_kind a = .RV := by
  cases h <;> rfl

theorem callred_kind (ge : Csem.genv) (a : expr) (m : Mem) (fd : fundef)
    (args : List Val) (ty : Ctypes.type) (h : callred ge a m fd args ty) :
    expr_kind a = .RV := by
  cases h
  rfl

theorem context_kind (a : expr) (fromKind toKind : kind) (C : expr → expr)
    (hctx : context fromKind toKind C) (hkind : expr_kind a = fromKind) :
    expr_kind (C a) = toKind := by
  exact @context.rec fromKind
    (fun toKind C _ => expr_kind a = fromKind → expr_kind (C a) = toKind)
    (fun _ _ => True)
    (fun h => by simpa using h)
    (fun _C _ty _hctx _ih _h => rfl)
    (fun _C _f _ty _hctx _ih _h => rfl)
    (fun _C _ty _hctx _ih _h => rfl)
    (fun _C _ty _hctx _ih _h => rfl)
    (fun _C _op _ty _hctx _ih _h => rfl)
    (fun _C _op _e₂ _ty _hctx _ih _h => rfl)
    (fun _C _op _e₁ _ty _hctx _ih _h => rfl)
    (fun _C _ty _hctx _ih _h => rfl)
    (fun _C _r₂ _ty _hctx _ih _h => rfl)
    (fun _C _r₂ _ty _hctx _ih _h => rfl)
    (fun _C _r₂ _r₃ _ty _hctx _ih _h => rfl)
    (fun _C _e₂ _ty _hctx _ih _h => rfl)
    (fun _C _e₁ _ty _hctx _ih _h => rfl)
    (fun _C _op _e₂ _tyres _ty _hctx _ih _h => rfl)
    (fun _C _op _e₁ _tyres _ty _hctx _ih _h => rfl)
    (fun _C _id _ty _hctx _ih _h => rfl)
    (fun _C _el _ty _hctx _ih _h => rfl)
    (fun _C _e₁ _ty _hctx _ih _h => rfl)
    (fun _C _ef _tyargs _ty _hctx _ih _h => rfl)
    (fun _C _e₂ _ty _hctx _ih _h => rfl)
    (fun _C _tycast _ty _hctx _ih _h => rfl)
    (fun _ _ _ _ => True.intro)
    (fun _ _ _ _ => True.intro)
    toKind C hctx hkind

theorem imm_safe_kind [ExternalCalls] (ge : Csem.genv) (e : env)
    (k : kind) (a : expr) (m : Mem) (h : imm_safe ge e k a m) :
    expr_kind a = k := by
  cases h with
  | imm_safe_val => rfl
  | imm_safe_loc => rfl
  | imm_safe_lred _ C a _ _ _ hred hctx =>
      exact context_kind a .LV _ C hctx (lred_kind ge e _ _ _ _ hred)
  | imm_safe_rred _ C a _ _ _ _ hred hctx =>
      exact context_kind a .RV _ C hctx (rred_kind ge _ _ _ _ _ hred)
  | imm_safe_callred _ C a _ _ _ _ hred hctx =>
      exact context_kind a .RV _ C hctx (callred_kind ge _ _ _ _ _ hred)

theorem safe_expr_kind [ExternalCalls] (ge : Csem.genv) [StrategyDecisions ge]
    (fromKind : kind) (C : expr → expr) (f : function) (a : expr)
    (k : cont) (e : env) (m : Mem) (hctx : context fromKind .RV C)
    (hsafe : safe ge (.ExprState f (C a) k e m)) : expr_kind a = fromKind :=
  imm_safe_kind ge e fromKind a m
    (safe_imm_safe ge f C a k e m fromKind hsafe hctx)

/-! ## Inversion lemmas for safe expressions -/

def exprlist_all_values : exprlist → Prop
  | .Enil => True
  | .Econs (.Eval ..) rl => exprlist_all_values rl
  | .Econs _ _ => False

def invert_expr_prop [ExternalCalls] (ge : Csem.genv) (e : env)
    (a : expr) (m : Mem) : Prop :=
  match a with
  | .Eloc .. => False
  | .Evar x ty => ∃ b, PTree.get x e = some (b, ty) ∨
      (PTree.get x e = none ∧ Genv.find_symbol ge.genv_genv x = some b)
  | .Ederef (.Eval v _) _ => ∃ b ofs, v = .Vptr b ofs
  | .Eaddrof (.Eloc _ _ bf _) _ => bf = .Full
  | .Efield (.Eval v ty₁) f _ => ∃ b ofs, v = .Vptr b ofs ∧
      match ty₁ with
      | .Tstruct id _ => ∃ co delta bf,
          PTree.get id ge.genv_cenv = some co ∧
          field_offset ge f co.co_members = .ok (delta, bf)
      | .Tunion id _ => ∃ co delta bf,
          PTree.get id ge.genv_cenv = some co ∧
          union_field_offset ge f co.co_members = .ok (delta, bf)
      | _ => False
  | .Eval .. => False
  | .Evalof (.Eloc b ofs bf ty') ty =>
      ty' = ty ∧ ∃ t v, deref_loc ge ty m b ofs bf t v
  | .Eunop op (.Eval v₁ ty₁) _ =>
      ∃ v, sem_unary_operation op v₁ ty₁ m = some v
  | .Ebinop op (.Eval v₁ ty₁) (.Eval v₂ ty₂) _ =>
      ∃ v, sem_binary_operation ge op v₁ ty₁ v₂ ty₂ m = some v
  | .Ecast (.Eval v₁ ty₁) ty => ∃ v, sem_cast v₁ ty₁ ty m = some v
  | .Eseqand (.Eval v₁ ty₁) _ _
  | .Eseqor (.Eval v₁ ty₁) _ _
  | .Econdition (.Eval v₁ ty₁) _ _ _ =>
      ∃ b, bool_val v₁ ty₁ m = some b
  | .Eassign (.Eloc b ofs bf ty₁) (.Eval v₂ ty₂) ty =>
      ∃ v m' v' t, ty = ty₁ ∧ sem_cast v₂ ty₂ ty₁ m = some v ∧
        assign_loc ge ty₁ m b ofs bf v t m' v'
  | .Eassignop _ (.Eloc b ofs bf ty₁) (.Eval _ _) _ ty =>
      ∃ t v₁, ty = ty₁ ∧ deref_loc ge ty₁ m b ofs bf t v₁
  | .Epostincr _ (.Eloc b ofs bf ty₁) ty =>
      ∃ t v₁, ty = ty₁ ∧ deref_loc ge ty m b ofs bf t v₁
  | .Ecomma (.Eval ..) r₂ ty => typeof r₂ = ty
  | .Eparen (.Eval v₁ ty₁) ty₂ _ =>
      ∃ v, sem_cast v₁ ty₁ ty₂ m = some v
  | .Ecall (.Eval vf tyf) rargs _ => exprlist_all_values rargs →
      ∃ tyargs tyres cconv fd vl,
        classify_fun tyf = .fun_case_f tyargs tyres cconv ∧
        Genv.find_funct ge.genv_genv vf = some fd ∧
        cast_arguments m rargs tyargs vl ∧
        type_of_fundef fd = .Tfunction tyargs tyres cconv
  | .Ebuiltin ef tyargs rargs _ => exprlist_all_values rargs →
      ∃ vargs t vres m', cast_arguments m rargs tyargs vargs ∧
        external_call ef ge vargs m t vres m'
  | _ => True

theorem lred_invert [ExternalCalls] (ge : Csem.genv) (e : env)
    (l : expr) (m : Mem) (l' : expr) (m' : Mem)
    (h : lred ge e l m l' m') : invert_expr_prop ge e l m := by
  cases h with
  | red_var_local x ty m b hget => exact ⟨b, Or.inl hget⟩
  | red_var_global x ty m b hlocal hsymbol =>
      exact ⟨b, Or.inr ⟨hlocal, hsymbol⟩⟩
  | red_deref b ofs => exact ⟨b, ofs, rfl⟩
  | red_field_struct b ofs id co a f ty m delta bf hcomp hoff =>
      exact ⟨b, ofs, rfl, co, delta, bf, hcomp, hoff⟩
  | red_field_union b ofs id co a f ty m delta bf hcomp hoff =>
      exact ⟨b, ofs, rfl, co, delta, bf, hcomp, hoff⟩

theorem rred_invert [ExternalCalls] (ge : Csem.genv) (e : env)
    (r : expr) (m : Mem) (t : Trace) (r' : expr) (m' : Mem)
    (h : rred ge r m t r' m') : invert_expr_prop ge e r m := by
  cases h with
  | red_rvalof b ofs bf ty m t v hderef => exact ⟨rfl, t, v, hderef⟩
  | red_addrof => rfl
  | red_unop op v₁ ty₁ ty m v hsem => exact ⟨v, hsem⟩
  | red_binop op v₁ ty₁ v₂ ty₂ ty m v hsem => exact ⟨v, hsem⟩
  | red_cast ty v₁ ty₁ m v hsem => exact ⟨v, hsem⟩
  | red_seqand_true _ _ _ _ _ hbool => exact ⟨true, hbool⟩
  | red_seqand_false _ _ _ _ _ hbool => exact ⟨false, hbool⟩
  | red_seqor_true _ _ _ _ _ hbool => exact ⟨true, hbool⟩
  | red_seqor_false _ _ _ _ _ hbool => exact ⟨false, hbool⟩
  | red_condition _ _ _ _ _ b _ hbool => exact ⟨b, hbool⟩
  | red_sizeof => trivial
  | red_alignof => trivial
  | red_assign b ofs ty₁ bf v₂ ty₂ m v t m' v' hcast hassign =>
      exact ⟨v, m', v', t, rfl, hcast, hassign⟩
  | red_assignop _ _ _ _ _ _ _ _ _ t v₁ hderef =>
      exact ⟨t, v₁, rfl, hderef⟩
  | red_postincr _ _ _ ty _ _ t v₁ _ hderef _ =>
      exact ⟨t, v₁, rfl, hderef⟩
  | red_comma _ _ _ _ _ htype => exact htype
  | red_paren _ _ _ _ _ v hcast => exact ⟨v, hcast⟩
  | red_builtin ef tyargs el ty m vargs t vres m' hargs hext =>
      intro _
      exact ⟨vargs, t, vres, m', hargs, hext⟩

theorem callred_invert [ExternalCalls] (ge : Csem.genv) (e : env)
    (r : expr) (fd : fundef) (args : List Val) (ty : Ctypes.type)
    (m : Mem) (h : callred ge r m fd args ty) : invert_expr_prop ge e r m := by
  cases h with
  | red_call vf tyf m tyargs tyres cconv el ty fd vargs hfind hargs htype hclass =>
      intro _
      exact ⟨tyargs, tyres, cconv, fd, args, hclass, hfind, hargs, htype⟩

private theorem invert_expr_context_left [ExternalCalls] (ge : Csem.genv)
    (e : env) (fromKind toKind : kind) (C : expr → expr)
    (hctx : context fromKind toKind C) (a : expr) (m : Mem)
    (ha : invert_expr_prop ge e a m) : invert_expr_prop ge e (C a) m := by
  exact @context.rec fromKind
    (fun _ C _ => ∀ a m, invert_expr_prop ge e a m →
      invert_expr_prop ge e (C a) m)
    (fun C _ => ∀ a m, invert_expr_prop ge e a m →
      ¬ exprlist_all_values (C a))
    (fun a _ ha => ha)
    (fun C _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ e₂ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ e₁ _ _ ih a m ha => by
      dsimp only
      cases e₁ <;> try trivial
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C e₂ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C e₁ _ _ ih a m ha => by
      dsimp only
      cases e₁ <;> try trivial
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ e₂ _ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ e₁ _ _ _ ih a m ha => by
      dsimp only
      cases e₁ <;> try trivial
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C el _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C e₁ _ _ ih a m ha => by
      dsimp only
      cases e₁ with
      | Eval =>
          intro hall
          exact False.elim (ih a m ha hall)
      | _ => trivial)
    (fun C _ _ _ _ ih a m ha => by
      dsimp only
      intro hall
      exact False.elim (ih a m ha hall))
    (fun C e₂ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C rl _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      intro hall
      cases hca : C a <;> rw [hca] at hi hall
      all_goals first | exact hi.elim | exact hall.elim)
    (fun C e₁ _ ih a m ha => by
      dsimp only
      intro hall
      cases e₁ with
      | Eval => exact ih a m ha hall
      | _ => exact False.elim hall)
    toKind C hctx a m ha

private theorem invert_expr_context_list [ExternalCalls] (ge : Csem.genv)
    (e : env) (fromKind : kind) (C : expr → exprlist)
    (hctx : contextlist fromKind C) (a : expr) (m : Mem)
    (ha : invert_expr_prop ge e a m) : ¬ exprlist_all_values (C a) := by
  let callC : expr → expr := fun x =>
    .Ecall (.Eval .Vundef .Tvoid) (C x) .Tvoid
  have hc : context fromKind .RV callC :=
    .ctx_call_right fromKind C (.Eval .Vundef .Tvoid) .Tvoid hctx
  have hp := invert_expr_context_left ge e fromKind .RV callC hc a m ha
  dsimp only [callC, invert_expr_prop] at hp
  intro hall
  obtain ⟨tyargs, tyres, cconv, fd, vl, hclass, _⟩ := hp hall
  simp only [classify_fun] at hclass
  cases hclass

theorem invert_expr_context [ExternalCalls] (ge : Csem.genv) (e : env) :
    (∀ fromKind toKind C, context fromKind toKind C →
      ∀ a m, invert_expr_prop ge e a m →
        invert_expr_prop ge e (C a) m) ∧
    (∀ fromKind C, contextlist fromKind C →
      ∀ a m, invert_expr_prop ge e a m →
        ¬ exprlist_all_values (C a)) := by
  constructor
  · exact fun fromKind toKind C hctx a m ha =>
      invert_expr_context_left ge e fromKind toKind C hctx a m ha
  · exact fun fromKind C hctx a m ha =>
      invert_expr_context_list ge e fromKind C hctx a m ha

private def invert_expr_result [ExternalCalls] (ge : Csem.genv) (e : env)
    (a : expr) (m : Mem) : Prop :=
  match a with
  | .Eloc .. => True
  | .Eval .. => True
  | _ => invert_expr_prop ge e a m

private theorem finish_invert_expr [ExternalCalls] (ge : Csem.genv)
    (e : env) (a : expr) (m : Mem) : invert_expr_prop ge e a m →
      invert_expr_result ge e a m := by
  intro ha
  cases a <;> first | trivial | exact ha

theorem imm_safe_inv [ExternalCalls] (ge : Csem.genv) (e : env)
    (k : kind) (a : expr) (m : Mem) : imm_safe ge e k a m →
      match a with
      | .Eloc .. => True
      | .Eval .. => True
      | _ => invert_expr_prop ge e a m := by
  intro h
  change invert_expr_result ge e a m
  exact @imm_safe.rec _ ge e
    (fun _ a m _ => invert_expr_result ge e a m)
    (fun _ _ _ => True.intro)
    (fun _ _ _ _ _ => True.intro)
    (fun to C a m a' m' hred hctx =>
      finish_invert_expr ge e (C a) m
        (invert_expr_context_left ge e .LV to C hctx a m
          (lred_invert ge e a m a' m' hred)))
    (fun to C a m t a' m' hred hctx =>
      finish_invert_expr ge e (C a) m
        (invert_expr_context_left ge e .RV to C hctx a m
          (rred_invert ge e a m t a' m' hred)))
    (fun to C a m fd args ty hred hctx =>
      finish_invert_expr ge e (C a) m
        (invert_expr_context_left ge e .RV to C hctx a m
          (callred_invert ge e a fd args ty m hred)))
    k a m h

theorem safe_inv [ExternalCalls] (ge : Csem.genv) [StrategyDecisions ge]
    (e : env) (k : kind) (C : expr → expr) (f : function) (a : expr)
    (K : cont) (m : Mem) :
    safe ge (.ExprState f (C a) K e m) → context k .RV C →
      match a with
      | .Eloc .. => True
      | .Eval .. => True
      | _ => invert_expr_prop ge e a m := by
  intro hsafe hctx
  change invert_expr_result ge e a m
  have hi := imm_safe_inv ge e k a m
    (safe_imm_safe ge f C a K e m k hsafe hctx)
  exact hi

/-! ## Evaluation of simple expressions -/

private theorem simple_star_step [ExternalCalls] (ge : Csem.genv)
    (s₁ s₂ s₃ : state)
    (hstar : Smallstep.Star Csem.step ge s₁ E0 s₂)
    (hstep : Csem.step ge s₂ E0 s₃) :
    Smallstep.Star Csem.step ge s₁ E0 s₃ :=
  Smallstep.star_trans Csem.step hstar
    (Smallstep.star_one Csem.step hstep) rfl

mutual
  private theorem eval_simple_rvalue_steps_aux [ExternalCalls]
      (ge : Csem.genv) (e : env) (m : Mem) (a : expr) (v : Val)
      (h : eval_simple_rvalue ge e m a v) (f : function) (k : cont)
      (C : expr → expr) (hC : context .RV .RV C) :
      Smallstep.Star Csem.step ge (.ExprState f (C a) k e m) E0
        (.ExprState f (C (.Eval v (typeof a))) k e m) := by
    cases h with
    | esr_val => exact .refl _
    | esr_rvalof b ofs bf l ty v hl htype hvolatile hderef =>
        subst ty
        let C₁ : expr → expr := fun x => C (.Evalof x (typeof l))
        have hC₁ : context .LV .RV C₁ :=
          context_compose .RV .RV C hC .LV
            (fun x => .Evalof x (typeof l))
            (.ctx_rvalof .LV (fun x => x) (typeof l) (.ctx_top .LV))
        have hs := eval_simple_lvalue_steps_aux ge e m l b ofs bf hl f k C₁ hC₁
        apply simple_star_step ge _ _ _ hs
        exact Or.inl (.step_rred C f
          (.Evalof (.Eloc b ofs bf (typeof l)) (typeof l)) k e m E0
          (.Eval v (typeof l)) m (.red_rvalof b ofs bf (typeof l) m E0 v hderef) hC)
    | esr_addrof b ofs l ty hl =>
        let C₁ : expr → expr := fun x => C (.Eaddrof x ty)
        have hC₁ : context .LV .RV C₁ :=
          context_compose .RV .RV C hC .LV (fun x => .Eaddrof x ty)
            (.ctx_addrof .LV (fun x => x) ty (.ctx_top .LV))
        have hs := eval_simple_lvalue_steps_aux ge e m l b ofs .Full hl f k C₁ hC₁
        apply simple_star_step ge _ _ _ hs
        exact Or.inl (.step_rred C f
          (.Eaddrof (.Eloc b ofs .Full (typeof l)) ty) k e m E0
          (.Eval (.Vptr b ofs) ty) m
          (.red_addrof b ofs (typeof l) ty m) hC)
    | esr_unop op r ty v₁ v hr hsem =>
        let C₁ : expr → expr := fun x => C (.Eunop op x ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .RV .RV C hC .RV (fun x => .Eunop op x ty)
            (.ctx_unop .RV (fun x => x) op ty (.ctx_top .RV))
        have hs := eval_simple_rvalue_steps_aux ge e m r v₁ hr f k C₁ hC₁
        apply simple_star_step ge _ _ _ hs
        exact Or.inl (.step_rred C f
          (.Eunop op (.Eval v₁ (typeof r)) ty) k e m E0 (.Eval v ty) m
          (.red_unop op v₁ (typeof r) ty m v hsem) hC)
    | esr_binop op r₁ r₂ ty v₁ v₂ v hr₁ hr₂ hsem =>
        let C₁ : expr → expr := fun x => C (.Ebinop op x r₂ ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .RV .RV C hC .RV
            (fun x => .Ebinop op x r₂ ty)
            (.ctx_binop_left .RV (fun x => x) op r₂ ty (.ctx_top .RV))
        have hs₁ := eval_simple_rvalue_steps_aux ge e m r₁ v₁ hr₁ f k C₁ hC₁
        let C₂ : expr → expr := fun x =>
          C (.Ebinop op (.Eval v₁ (typeof r₁)) x ty)
        have hC₂ : context .RV .RV C₂ :=
          context_compose .RV .RV C hC .RV
            (fun x => .Ebinop op (.Eval v₁ (typeof r₁)) x ty)
            (.ctx_binop_right .RV (fun x => x) op
              (.Eval v₁ (typeof r₁)) ty (.ctx_top .RV))
        have hs₂ := eval_simple_rvalue_steps_aux ge e m r₂ v₂ hr₂ f k C₂ hC₂
        have hs₃ := Smallstep.star_trans Csem.step hs₁ hs₂ rfl
        apply simple_star_step ge _ _ _ hs₃
        exact Or.inl (.step_rred C f
          (.Ebinop op (.Eval v₁ (typeof r₁))
            (.Eval v₂ (typeof r₂)) ty) k e m E0 (.Eval v ty) m
          (.red_binop op v₁ (typeof r₁) v₂ (typeof r₂) ty m v hsem) hC)
    | esr_cast ty r v₁ v hr hsem =>
        let C₁ : expr → expr := fun x => C (.Ecast x ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .RV .RV C hC .RV (fun x => .Ecast x ty)
            (.ctx_cast .RV (fun x => x) ty (.ctx_top .RV))
        have hs := eval_simple_rvalue_steps_aux ge e m r v₁ hr f k C₁ hC₁
        apply simple_star_step ge _ _ _ hs
        exact Or.inl (.step_rred C f (.Ecast (.Eval v₁ (typeof r)) ty)
          k e m E0 (.Eval v ty) m (.red_cast ty v₁ (typeof r) m v hsem) hC)
    | esr_sizeof ty₁ ty =>
        apply Smallstep.star_one Csem.step
        exact Or.inl (.step_rred C f (.Esizeof ty₁ ty) k e m E0
          (.Eval (Vptrofs (POfs.repr (sizeof ge ty₁))) ty) m
          (.red_sizeof ty₁ ty m) hC)
    | esr_alignof ty₁ ty =>
        apply Smallstep.star_one Csem.step
        exact Or.inl (.step_rred C f (.Ealignof ty₁ ty) k e m E0
          (.Eval (Vptrofs (POfs.repr (alignof ge ty₁))) ty) m
          (.red_alignof ty₁ ty m) hC)

  private theorem eval_simple_lvalue_steps_aux [ExternalCalls]
      (ge : Csem.genv) (e : env) (m : Mem) (a : expr) (b : Block)
      (ofs : Ptrofs) (bf : bitfield)
      (h : eval_simple_lvalue ge e m a b ofs bf) (f : function) (k : cont)
      (C : expr → expr) (hC : context .LV .RV C) :
      Smallstep.Star Csem.step ge (.ExprState f (C a) k e m) E0
        (.ExprState f (C (.Eloc b ofs bf (typeof a))) k e m) := by
    cases h with
    | esl_loc => exact .refl _
    | esl_var_local x ty b hget =>
        apply Smallstep.star_one Csem.step
        exact Or.inl (.step_lred C f (.Evar x ty) k e m
          (.Eloc b POfs.zero .Full ty) m (.red_var_local x ty m b hget) hC)
    | esl_var_global x ty b hlocal hsymbol =>
        apply Smallstep.star_one Csem.step
        exact Or.inl (.step_lred C f (.Evar x ty) k e m
          (.Eloc b POfs.zero .Full ty) m
          (.red_var_global x ty m b hlocal hsymbol) hC)
    | esl_deref r ty b ofs hr =>
        let C₁ : expr → expr := fun x => C (.Ederef x ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .LV .RV C hC .RV (fun x => .Ederef x ty)
            (.ctx_deref .RV (fun x => x) ty (.ctx_top .RV))
        have hs := eval_simple_rvalue_steps_aux ge e m r (.Vptr b ofs) hr f k C₁ hC₁
        apply simple_star_step ge _ _ _ hs
        exact Or.inl (.step_lred C f (.Ederef (.Eval (.Vptr b ofs) (typeof r)) ty)
          k e m (.Eloc b ofs .Full ty) m
          (.red_deref b ofs (typeof r) ty m) hC)
    | esl_field_struct r fld ty b ofs id co attrs delta bf hr htype hcomp hoff =>
        let C₁ : expr → expr := fun x => C (.Efield x fld ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .LV .RV C hC .RV (fun x => .Efield x fld ty)
            (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV))
        have hs := eval_simple_rvalue_steps_aux ge e m r (.Vptr b ofs) hr f k C₁ hC₁
        rw [htype] at hs
        apply simple_star_step ge _ _ _ hs
        exact Or.inl (.step_lred C f
          (.Efield (.Eval (.Vptr b ofs) (.Tstruct id attrs)) fld ty) k e m
          (.Eloc b (POfs.add ofs (POfs.repr delta)) bf ty) m
          (.red_field_struct b ofs id co attrs fld ty m delta bf hcomp hoff) hC)
    | esl_field_union r fld ty b ofs id co attrs delta bf hr htype hoff hcomp =>
        let C₁ : expr → expr := fun x => C (.Efield x fld ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .LV .RV C hC .RV (fun x => .Efield x fld ty)
            (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV))
        have hs := eval_simple_rvalue_steps_aux ge e m r (.Vptr b ofs) hr f k C₁ hC₁
        rw [htype] at hs
        apply simple_star_step ge _ _ _ hs
        exact Or.inl (.step_lred C f
          (.Efield (.Eval (.Vptr b ofs) (.Tunion id attrs)) fld ty) k e m
          (.Eloc b (POfs.add ofs (POfs.repr delta)) bf ty) m
          (.red_field_union b ofs id co attrs fld ty m delta bf hcomp hoff) hC)
end

theorem eval_simple_steps [ExternalCalls] (ge : Csem.genv)
    (f : function) (k : cont) (e : env) (m : Mem) :
    (∀ a v, eval_simple_rvalue ge e m a v → ∀ C, context .RV .RV C →
      Smallstep.Star Csem.step ge (.ExprState f (C a) k e m) E0
        (.ExprState f (C (.Eval v (typeof a))) k e m)) ∧
    (∀ a b ofs bf, eval_simple_lvalue ge e m a b ofs bf →
      ∀ C, context .LV .RV C →
      Smallstep.Star Csem.step ge (.ExprState f (C a) k e m) E0
        (.ExprState f (C (.Eloc b ofs bf (typeof a))) k e m)) := by
  constructor
  · exact fun a v h C hC =>
      eval_simple_rvalue_steps_aux ge e m a v h f k C hC
  · exact fun a b ofs bf h C hC =>
      eval_simple_lvalue_steps_aux ge e m a b ofs bf h f k C hC

theorem eval_simple_rvalue_steps [ExternalCalls] (ge : Csem.genv)
    (f : function) (k : cont) (e : env) (m : Mem)
    (a : expr) (v : Val) (h : eval_simple_rvalue ge e m a v)
    (C : expr → expr) (hC : context .RV .RV C) :
    Smallstep.Star Csem.step ge (.ExprState f (C a) k e m) E0
      (.ExprState f (C (.Eval v (typeof a))) k e m) :=
  (eval_simple_steps ge f k e m).1 a v h C hC

theorem eval_simple_lvalue_steps [ExternalCalls] (ge : Csem.genv)
    (f : function) (k : cont) (e : env) (m : Mem)
    (a : expr) (b : Block) (ofs : Ptrofs) (bf : bitfield)
    (h : eval_simple_lvalue ge e m a b ofs bf)
    (C : expr → expr) (hC : context .LV .RV C) :
    Smallstep.Star Csem.step ge (.ExprState f (C a) k e m) E0
      (.ExprState f (C (.Eloc b ofs bf (typeof a))) k e m) :=
  (eval_simple_steps ge f k e m).2 a b ofs bf h C hC

theorem eval_simple_rvalue_safe [ExternalCalls] (ge : Csem.genv)
    (f : function) (k : cont) (e : env) (m : Mem)
    (C : expr → expr) (a : expr) (v : Val)
    (h : eval_simple_rvalue ge e m a v) (hC : context .RV .RV C)
    (hsafe : safe ge (.ExprState f (C a) k e m)) :
    safe ge (.ExprState f (C (.Eval v (typeof a))) k e m) :=
  safe_steps ge _ _ hsafe
    (eval_simple_rvalue_steps ge f k e m a v h C hC)

theorem eval_simple_lvalue_safe [ExternalCalls] (ge : Csem.genv)
    (f : function) (k : cont) (e : env) (m : Mem)
    (C : expr → expr) (a : expr) (b : Block) (ofs : Ptrofs)
    (bf : bitfield) (h : eval_simple_lvalue ge e m a b ofs bf)
    (hC : context .LV .RV C)
    (hsafe : safe ge (.ExprState f (C a) k e m)) :
    safe ge (.ExprState f (C (.Eloc b ofs bf (typeof a))) k e m) :=
  safe_steps ge _ _ hsafe
    (eval_simple_lvalue_steps ge f k e m a b ofs bf h C hC)

private theorem simple_can_eval_aux [ExternalCalls] (ge : Csem.genv)
    [StrategyDecisions ge] (f : function) (k : cont) (e : env) (m : Mem)
    (a : expr) : ∀ fromKind C,
    simple a = true → context fromKind .RV C →
    safe ge (.ExprState f (C a) k e m) →
    match fromKind with
    | .LV => ∃ b ofs bf, eval_simple_lvalue ge e m a b ofs bf
    | .RV => ∃ v, eval_simple_rvalue ge e m a v := by
  intro fromKind C hs hC hsafe
  have hk := safe_expr_kind ge fromKind C f a k e m hC hsafe
  cases a with
  | Eval v ty =>
      subst fromKind
      exact ⟨v, .esr_val v ty⟩
  | Evar x ty =>
      subst fromKind
      have hp := safe_inv ge e .LV C f (.Evar x ty) k m hsafe hC
      obtain ⟨b, hlocal | hglobal⟩ := hp
      · exact ⟨b, POfs.zero, .Full, .esl_var_local x ty b hlocal⟩
      · exact ⟨b, POfs.zero, .Full,
          .esl_var_global x ty b hglobal.1 hglobal.2⟩
  | Efield l fld ty =>
      subst fromKind
      change simple l = true at hs
      let C₁ : expr → expr := fun x => C (.Efield x fld ty)
      have hC₁ : context .RV .RV C₁ :=
        context_compose .LV .RV C hC .RV (fun x => .Efield x fld ty)
          (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV))
      obtain ⟨v, hv⟩ := simple_can_eval_aux ge f k e m l .RV C₁ hs hC₁ hsafe
      have hsafe₁ := eval_simple_rvalue_safe ge f k e m C₁ l v hv hC₁ hsafe
      have hp := safe_inv ge e .LV C f
        (.Efield (.Eval v (typeof l)) fld ty) k m hsafe₁ hC
      obtain ⟨b, ofs, hvptr, hty⟩ := hp
      subst v
      cases ht : typeof l with
      | Tstruct id attrs =>
          rw [ht] at hty
          obtain ⟨co, delta, bf, hcomp, hoff⟩ := hty
          exact ⟨b, POfs.add ofs (POfs.repr delta), bf,
            .esl_field_struct l fld ty b ofs id co attrs delta bf
              hv ht hcomp hoff⟩
      | Tunion id attrs =>
          rw [ht] at hty
          obtain ⟨co, delta, bf, hcomp, hoff⟩ := hty
          exact ⟨b, POfs.add ofs (POfs.repr delta), bf,
            .esl_field_union l fld ty b ofs id co attrs delta bf
              hv ht hoff hcomp⟩
      | _ =>
          rw [ht] at hty
          exact hty.elim
  | Evalof l ty =>
      subst fromKind
      simp only [simple, Bool.and_eq_true, Bool.not_eq_true'] at hs
      let C₁ : expr → expr := fun x => C (.Evalof x ty)
      have hC₁ : context .LV .RV C₁ :=
        context_compose .RV .RV C hC .LV (fun x => .Evalof x ty)
          (.ctx_rvalof .LV (fun x => x) ty (.ctx_top .LV))
      obtain ⟨b, ofs, bf, hl⟩ :=
        simple_can_eval_aux ge f k e m l .LV C₁ hs.1 hC₁ hsafe
      have hsafe₁ := eval_simple_lvalue_safe ge f k e m C₁ l b ofs bf hl hC₁ hsafe
      have hp := safe_inv ge e .RV C f
        (.Evalof (.Eloc b ofs bf (typeof l)) ty) k m hsafe₁ hC
      dsimp only [invert_expr_prop] at hp
      obtain ⟨hty, t, v, hderef⟩ := hp
      subst ty
      cases hderef with
      | deref_loc_value chunk v hmode hvolatile hload =>
          exact ⟨v, .esr_rvalof b ofs .Full l (typeof l) v hl rfl
            hs.2 (.deref_loc_value chunk v hmode hvolatile hload)⟩
      | deref_loc_volatile chunk t v hmode hvolatile hload =>
          rw [hs.2] at hvolatile
          contradiction
      | deref_loc_reference hmode =>
          exact ⟨.Vptr b ofs, .esr_rvalof b ofs .Full l (typeof l)
            (.Vptr b ofs) hl rfl hs.2 (.deref_loc_reference hmode)⟩
      | deref_loc_copy hmode =>
          exact ⟨.Vptr b ofs, .esr_rvalof b ofs .Full l (typeof l)
            (.Vptr b ofs) hl rfl hs.2 (.deref_loc_copy hmode)⟩
      | deref_loc_bitfield sz sg pos width v hload =>
          exact ⟨v, .esr_rvalof b ofs (.Bits sz sg pos width) l (typeof l) v
            hl rfl hs.2 (.deref_loc_bitfield sz sg pos width v hload)⟩
  | Ederef r ty =>
      subst fromKind
      change simple r = true at hs
      let C₁ : expr → expr := fun x => C (.Ederef x ty)
      have hC₁ : context .RV .RV C₁ :=
        context_compose .LV .RV C hC .RV (fun x => .Ederef x ty)
          (.ctx_deref .RV (fun x => x) ty (.ctx_top .RV))
      obtain ⟨v, hr⟩ := simple_can_eval_aux ge f k e m r .RV C₁ hs hC₁ hsafe
      have hsafe₁ := eval_simple_rvalue_safe ge f k e m C₁ r v hr hC₁ hsafe
      have hp := safe_inv ge e .LV C f (.Ederef (.Eval v (typeof r)) ty)
        k m hsafe₁ hC
      dsimp only [invert_expr_prop] at hp
      obtain ⟨b, ofs, hv⟩ := hp
      subst v
      exact ⟨b, ofs, .Full, .esl_deref r ty b ofs hr⟩
  | Eaddrof l ty =>
      subst fromKind
      change simple l = true at hs
      let C₁ : expr → expr := fun x => C (.Eaddrof x ty)
      have hC₁ : context .LV .RV C₁ :=
        context_compose .RV .RV C hC .LV (fun x => .Eaddrof x ty)
          (.ctx_addrof .LV (fun x => x) ty (.ctx_top .LV))
      obtain ⟨b, ofs, bf, hl⟩ :=
        simple_can_eval_aux ge f k e m l .LV C₁ hs hC₁ hsafe
      have hsafe₁ := eval_simple_lvalue_safe ge f k e m C₁ l b ofs bf hl hC₁ hsafe
      have hp := safe_inv ge e .RV C f
        (.Eaddrof (.Eloc b ofs bf (typeof l)) ty) k m hsafe₁ hC
      dsimp only [invert_expr_prop] at hp
      subst bf
      exact ⟨.Vptr b ofs, .esr_addrof b ofs l ty hl⟩
  | Eunop op r ty =>
      subst fromKind
      change simple r = true at hs
      let C₁ : expr → expr := fun x => C (.Eunop op x ty)
      have hC₁ : context .RV .RV C₁ :=
        context_compose .RV .RV C hC .RV (fun x => .Eunop op x ty)
          (.ctx_unop .RV (fun x => x) op ty (.ctx_top .RV))
      obtain ⟨v₁, hr⟩ := simple_can_eval_aux ge f k e m r .RV C₁ hs hC₁ hsafe
      have hsafe₁ := eval_simple_rvalue_safe ge f k e m C₁ r v₁ hr hC₁ hsafe
      have hp := safe_inv ge e .RV C f (.Eunop op (.Eval v₁ (typeof r)) ty)
        k m hsafe₁ hC
      dsimp only [invert_expr_prop] at hp
      obtain ⟨v, hsem⟩ := hp
      exact ⟨v, .esr_unop op r ty v₁ v hr hsem⟩
  | Ebinop op r₁ r₂ ty =>
      subst fromKind
      simp only [simple, Bool.and_eq_true] at hs
      let C₁ : expr → expr := fun x => C (.Ebinop op x r₂ ty)
      have hC₁ : context .RV .RV C₁ :=
        context_compose .RV .RV C hC .RV
          (fun x => .Ebinop op x r₂ ty)
          (.ctx_binop_left .RV (fun x => x) op r₂ ty (.ctx_top .RV))
      obtain ⟨v₁, hr₁⟩ := simple_can_eval_aux ge f k e m r₁ .RV C₁ hs.1 hC₁ hsafe
      have hsafe₁ := eval_simple_rvalue_safe ge f k e m C₁ r₁ v₁ hr₁ hC₁ hsafe
      let C₂ : expr → expr := fun x => C (.Ebinop op (.Eval v₁ (typeof r₁)) x ty)
      have hC₂ : context .RV .RV C₂ :=
        context_compose .RV .RV C hC .RV
          (fun x => .Ebinop op (.Eval v₁ (typeof r₁)) x ty)
          (.ctx_binop_right .RV (fun x => x) op
            (.Eval v₁ (typeof r₁)) ty (.ctx_top .RV))
      obtain ⟨v₂, hr₂⟩ := simple_can_eval_aux ge f k e m r₂ .RV C₂ hs.2 hC₂ hsafe₁
      have hsafe₂ := eval_simple_rvalue_safe ge f k e m C₂ r₂ v₂ hr₂ hC₂ hsafe₁
      have hp := safe_inv ge e .RV C f
        (.Ebinop op (.Eval v₁ (typeof r₁)) (.Eval v₂ (typeof r₂)) ty)
        k m hsafe₂ hC
      dsimp only [invert_expr_prop] at hp
      obtain ⟨v, hsem⟩ := hp
      exact ⟨v, .esr_binop op r₁ r₂ ty v₁ v₂ v hr₁ hr₂ hsem⟩
  | Ecast r ty =>
      subst fromKind
      change simple r = true at hs
      let C₁ : expr → expr := fun x => C (.Ecast x ty)
      have hC₁ : context .RV .RV C₁ :=
        context_compose .RV .RV C hC .RV (fun x => .Ecast x ty)
          (.ctx_cast .RV (fun x => x) ty (.ctx_top .RV))
      obtain ⟨v₁, hr⟩ := simple_can_eval_aux ge f k e m r .RV C₁ hs hC₁ hsafe
      have hsafe₁ := eval_simple_rvalue_safe ge f k e m C₁ r v₁ hr hC₁ hsafe
      have hp := safe_inv ge e .RV C f (.Ecast (.Eval v₁ (typeof r)) ty)
        k m hsafe₁ hC
      dsimp only [invert_expr_prop] at hp
      obtain ⟨v, hsem⟩ := hp
      exact ⟨v, .esr_cast ty r v₁ v hr hsem⟩
  | Esizeof ty₁ ty =>
      subst fromKind
      exact ⟨Vptrofs (POfs.repr (sizeof ge ty₁)), .esr_sizeof ty₁ ty⟩
  | Ealignof ty₁ ty =>
      subst fromKind
      exact ⟨Vptrofs (POfs.repr (alignof ge ty₁)), .esr_alignof ty₁ ty⟩
  | Eloc b ofs bf ty =>
      subst fromKind
      exact ⟨b, ofs, bf, .esl_loc b ofs ty bf⟩
  | Eseqand _ _ _ =>
      simp only [simple, Bool.false_eq_true] at hs
  | Eseqor _ _ _ =>
      simp only [simple, Bool.false_eq_true] at hs
  | Econdition _ _ _ _ =>
      simp only [simple, Bool.false_eq_true] at hs
  | Eassign _ _ _ =>
      simp only [simple, Bool.false_eq_true] at hs
  | Eassignop _ _ _ _ _ =>
      simp only [simple, Bool.false_eq_true] at hs
  | Epostincr _ _ _ =>
      simp only [simple, Bool.false_eq_true] at hs
  | Ecomma _ _ _ =>
      simp only [simple, Bool.false_eq_true] at hs
  | Ecall _ _ _ =>
      simp only [simple, Bool.false_eq_true] at hs
  | Ebuiltin _ _ _ _ =>
      simp only [simple, Bool.false_eq_true] at hs
  | Eparen _ _ _ =>
      simp only [simple, Bool.false_eq_true] at hs
termination_by a

theorem simple_can_eval [ExternalCalls] (ge : Csem.genv)
    [StrategyDecisions ge] (f : function) (k : cont) (e : env) (m : Mem)
    (a : expr) (fromKind : kind) (C : expr → expr) :
    simple a = true → context fromKind .RV C →
    safe ge (.ExprState f (C a) k e m) →
      match fromKind with
      | .LV => ∃ b ofs bf, eval_simple_lvalue ge e m a b ofs bf
      | .RV => ∃ v, eval_simple_rvalue ge e m a v := by
  intro hs hC hsafe
  exact simple_can_eval_aux ge f k e m a fromKind C hs hC hsafe

theorem simple_can_eval_rval [ExternalCalls] (ge : Csem.genv)
    [StrategyDecisions ge] (f : function) (k : cont) (e : env) (m : Mem)
    (r : expr) (C : expr → expr) (hs : simple r = true)
    (hC : context .RV .RV C)
    (hsafe : safe ge (.ExprState f (C r) k e m)) :
    ∃ v, eval_simple_rvalue ge e m r v ∧
      safe ge (.ExprState f (C (.Eval v (typeof r))) k e m) := by
  obtain ⟨v, hv⟩ := simple_can_eval ge f k e m r .RV C hs hC hsafe
  exact ⟨v, hv, eval_simple_rvalue_safe ge f k e m C r v hv hC hsafe⟩

theorem simple_can_eval_lval [ExternalCalls] (ge : Csem.genv)
    [StrategyDecisions ge] (f : function) (k : cont) (e : env) (m : Mem)
    (l : expr) (C : expr → expr) (hs : simple l = true)
    (hC : context .LV .RV C)
    (hsafe : safe ge (.ExprState f (C l) k e m)) :
    ∃ b ofs bf, eval_simple_lvalue ge e m l b ofs bf ∧
      safe ge (.ExprState f (C (.Eloc b ofs bf (typeof l))) k e m) := by
  obtain ⟨b, ofs, bf, hl⟩ := simple_can_eval ge f k e m l .LV C hs hC hsafe
  exact ⟨b, ofs, bf, hl,
    eval_simple_lvalue_safe ge f k e m C l b ofs bf hl hC hsafe⟩

def rval_list : List Val → exprlist → exprlist
  | v :: vl, .Econs r rl => .Econs (.Eval v (typeof r)) (rval_list vl rl)
  | _, _ => .Enil

inductive eval_simple_list' (ge : Csem.genv) (e : env) (m : Mem) :
    exprlist → List Val → Prop where
  | esrl'_nil : eval_simple_list' ge e m .Enil []
  | esrl'_cons (r rl v vl)
      (hr : eval_simple_rvalue ge e m r v)
      (htail : eval_simple_list' ge e m rl vl) :
      eval_simple_list' ge e m (.Econs r rl) (v :: vl)

theorem eval_simple_list_implies (ge : Csem.genv) (e : env) (m : Mem)
    (rl : exprlist) (tyl : List Ctypes.type) (vl : List Val)
    (h : eval_simple_list ge e m rl tyl vl) :
    ∃ vl', cast_arguments m (rval_list vl' rl) tyl vl ∧
      eval_simple_list' ge e m rl vl' := by
  induction h with
  | esrl_nil => exact ⟨[], .cast_args_nil, .esrl'_nil⟩
  | esrl_cons r rl ty tyl v vl v' hr hcast htail ih =>
      obtain ⟨vl', hargs, hlist⟩ := ih
      exact ⟨v' :: vl', .cast_args_cons v' (typeof r) _ ty tyl v vl
        hcast hargs, .esrl'_cons r rl v' vl' hr hlist⟩

theorem can_eval_simple_list (ge : Csem.genv) (e : env) (m : Mem)
    (rl : exprlist) (vl : List Val) (h : eval_simple_list' ge e m rl vl)
    (tyl : List Ctypes.type) (vl' : List Val)
    (hargs : cast_arguments m (rval_list vl rl) tyl vl') :
    eval_simple_list ge e m rl tyl vl' := by
  induction h generalizing tyl vl' with
  | esrl'_nil =>
      cases hargs
      exact .esrl_nil
  | esrl'_cons r rl v vl hr htail ih =>
      cases hargs with
      | cast_args_cons _ _ _ ty tyl v' vl' hcast hargs' =>
          exact .esrl_cons r rl ty tyl v' vl' v hr hcast (ih _ _ hargs')

def exprlist_app : exprlist → exprlist → exprlist
  | .Enil, rl₂ => rl₂
  | .Econs r rl₁, rl₂ => .Econs r (exprlist_app rl₁ rl₂)

theorem exprlist_app_assoc (rl₂ rl₃ rl₁ : exprlist) :
    exprlist_app (exprlist_app rl₁ rl₂) rl₃ =
      exprlist_app rl₁ (exprlist_app rl₂ rl₃) := by
  cases rl₁ with
  | Enil => rfl
  | Econs r rl =>
      simp only [exprlist_app]
      rw [exprlist_app_assoc rl₂ rl₃ rl]
termination_by rl₁

inductive contextlist' : (exprlist → expr) → Prop where
  | contextlist'_call (r₁ rl₀ ty C)
      (hC : context .RV .RV C) :
      contextlist' (fun rl => C (.Ecall r₁ (exprlist_app rl₀ rl) ty))
  | contextlist'_builtin (ef tyargs rl₀ ty C)
      (hC : context .RV .RV C) :
      contextlist' (fun rl =>
        C (.Ebuiltin ef tyargs (exprlist_app rl₀ rl) ty))

theorem exprlist_app_context (rl₁ rl₂ : exprlist) :
    contextlist .RV (fun x => exprlist_app rl₁ (.Econs x rl₂)) := by
  cases rl₁ with
  | Enil => exact .ctx_list_head .RV (fun x => x) rl₂ (.ctx_top .RV)
  | Econs r rl =>
      exact .ctx_list_tail .RV
        (fun x => exprlist_app rl (.Econs x rl₂)) r
        (exprlist_app_context rl rl₂)
termination_by rl₁

theorem contextlist'_head (rl : exprlist) (C : exprlist → expr)
    (h : contextlist' C) : context .RV .RV (fun x => C (.Econs x rl)) := by
  cases h with
  | contextlist'_call r₁ rl₀ ty C₀ hC =>
      let C₁ : expr → expr := fun x =>
        .Ecall r₁ (exprlist_app rl₀ (.Econs x rl)) ty
      have hC₁ : context .RV .RV C₁ :=
        .ctx_call_right .RV
          (fun x => exprlist_app rl₀ (.Econs x rl)) r₁ ty
          (exprlist_app_context rl₀ rl)
      exact context_compose .RV .RV C₀ hC .RV C₁ hC₁
  | contextlist'_builtin ef tyargs rl₀ ty C₀ hC =>
      let C₁ : expr → expr := fun x =>
        .Ebuiltin ef tyargs (exprlist_app rl₀ (.Econs x rl)) ty
      have hC₁ : context .RV .RV C₁ :=
        .ctx_builtin .RV (fun x => exprlist_app rl₀ (.Econs x rl))
          ef tyargs ty (exprlist_app_context rl₀ rl)
      exact context_compose .RV .RV C₀ hC .RV C₁ hC₁

theorem contextlist'_tail (r₁ : expr) (C : exprlist → expr)
    (h : contextlist' C) : contextlist' (fun x => C (.Econs r₁ x)) := by
  cases h with
  | contextlist'_call r₀ rl₀ ty C₀ hC =>
      let rl' := exprlist_app rl₀ (.Econs r₁ .Enil)
      have heq : (fun x => C₀ (.Ecall r₀
          (exprlist_app rl₀ (.Econs r₁ x)) ty)) =
          (fun x => C₀ (.Ecall r₀ (exprlist_app rl' x) ty)) := by
        funext x
        dsimp only [rl']
        rw [exprlist_app_assoc (.Econs r₁ .Enil) x rl₀]
        simp only [exprlist_app]
      rw [heq]
      exact .contextlist'_call r₀ rl' ty C₀ hC
  | contextlist'_builtin ef tyargs rl₀ ty C₀ hC =>
      let rl' := exprlist_app rl₀ (.Econs r₁ .Enil)
      have heq : (fun x => C₀ (.Ebuiltin ef tyargs
          (exprlist_app rl₀ (.Econs r₁ x)) ty)) =
          (fun x => C₀ (.Ebuiltin ef tyargs (exprlist_app rl' x) ty)) := by
        funext x
        dsimp only [rl']
        rw [exprlist_app_assoc (.Econs r₁ .Enil) x rl₀]
        simp only [exprlist_app]
      rw [heq]
      exact .contextlist'_builtin ef tyargs rl' ty C₀ hC

theorem eval_simple_list_steps [ExternalCalls] (ge : Csem.genv)
    (f : function) (k : cont) (e : env) (m : Mem)
    (rl : exprlist) (vl : List Val) (h : eval_simple_list' ge e m rl vl)
    (C : exprlist → expr) (hC : contextlist' C) :
    Smallstep.Star Csem.step ge (.ExprState f (C rl) k e m) E0
      (.ExprState f (C (rval_list vl rl)) k e m) := by
  induction h generalizing C with
  | esrl'_nil => exact .refl _
  | esrl'_cons r rl v vl hr htail ih =>
      have hs₁ := eval_simple_rvalue_steps ge f k e m r v hr
        (fun x => C (.Econs x rl)) (contextlist'_head rl C hC)
      have hs₂ := ih (fun x => C (.Econs (.Eval v (typeof r)) x))
        (contextlist'_tail (.Eval v (typeof r)) C hC)
      exact Smallstep.star_trans Csem.step hs₁ hs₂ rfl

private theorem simple_list_can_eval_aux [ExternalCalls] (ge : Csem.genv)
    [StrategyDecisions ge] (f : function) (k : cont) (e : env) (m : Mem)
    (rl : exprlist) : ∀ C, simplelist rl = true → contextlist' C →
    safe ge (.ExprState f (C rl) k e m) →
    ∃ vl, eval_simple_list' ge e m rl vl := by
  intro C hs hC hsafe
  cases rl with
  | Enil => exact ⟨[], .esrl'_nil⟩
  | Econs r rl =>
      simp only [simplelist, Bool.and_eq_true] at hs
      obtain ⟨v, hr, hsafe₁⟩ := simple_can_eval_rval ge f k e m r
        (fun x => C (.Econs x rl)) hs.1 (contextlist'_head rl C hC) hsafe
      obtain ⟨vl, htail⟩ := simple_list_can_eval_aux ge f k e m rl
        (fun x => C (.Econs (.Eval v (typeof r)) x)) hs.2
        (contextlist'_tail (.Eval v (typeof r)) C hC) hsafe₁
      exact ⟨v :: vl, .esrl'_cons r rl v vl hr htail⟩
termination_by rl

theorem simple_list_can_eval [ExternalCalls] (ge : Csem.genv)
    [StrategyDecisions ge] (f : function) (k : cont) (e : env) (m : Mem)
    (rl : exprlist) (C : exprlist → expr) (hs : simplelist rl = true)
    (hC : contextlist' C) (hsafe : safe ge (.ExprState f (C rl) k e m)) :
    ∃ vl, eval_simple_list' ge e m rl vl :=
  simple_list_can_eval_aux ge f k e m rl C hs hC hsafe

theorem rval_list_all_values (vl : List Val) (rl : exprlist) :
    exprlist_all_values (rval_list vl rl) := by
  cases vl with
  | nil => trivial
  | cons v vl =>
      cases rl with
      | Enil => trivial
      | Econs r rl => exact rval_list_all_values vl rl
termination_by vl

/-! ## Decomposition -/

def simple_side_effect : expr → Prop
  | .Evalof l _ => simple l = true ∧ type_is_volatile (typeof l) = true
  | .Eseqand r₁ _ _ | .Eseqor r₁ _ _ | .Econdition r₁ _ _ _ =>
      simple r₁ = true
  | .Eassign l r _ | .Eassignop _ l r _ _ =>
      simple l = true ∧ simple r = true
  | .Epostincr _ l _ | .Ecomma l _ _ => simple l = true
  | .Ecall r rl _ => simple r = true ∧ simplelist rl = true
  | .Ebuiltin _ _ rl _ => simplelist rl = true
  | .Eparen r _ _ => simple r = true
  | _ => False

mutual
  private theorem decompose_expr_aux [ExternalCalls] (ge : Csem.genv)
      [StrategyDecisions ge] (f : function) (k : cont) (e : env) (m : Mem)
      (a : expr) : ∀ fromKind C, context fromKind .RV C →
      safe ge (.ExprState f (C a) k e m) →
      simple a = true ∨
        ∃ C' a', a = C' a' ∧ simple_side_effect a' ∧
          leftcontext .RV fromKind C' := by
    intro fromKind C hC hsafe
    have hk := safe_expr_kind ge fromKind C f a k e m hC hsafe
    cases a with
    | Eval =>
        left
        rfl
    | Evar =>
        left
        rfl
    | Efield l fld ty =>
        subst fromKind
        let C₁ : expr → expr := fun x => C (.Efield x fld ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .LV .RV C hC .RV (fun x => .Efield x fld ty)
            (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV))
        rcases decompose_expr_aux ge f k e m l .RV C₁ hC₁ hsafe with
          hl | ⟨C', a', heq, hside, hleft⟩
        · exact Or.inl hl
        · right
          exact ⟨fun x => .Efield (C' x) fld ty, a', by rw [heq],
            hside, .lctx_field .RV C' fld ty hleft⟩
    | Evalof l ty =>
        subst fromKind
        let C₁ : expr → expr := fun x => C (.Evalof x ty)
        have hC₁ : context .LV .RV C₁ :=
          context_compose .RV .RV C hC .LV (fun x => .Evalof x ty)
            (.ctx_rvalof .LV (fun x => x) ty (.ctx_top .LV))
        rcases decompose_expr_aux ge f k e m l .LV C₁ hC₁ hsafe with
          hl | ⟨C', a', heq, hside, hleft⟩
        · cases hv : type_is_volatile (typeof l) with
          | false =>
              left
              simp only [simple, hl, Bool.true_and, hv, Bool.not_false]
          | true =>
              right
              exact ⟨fun x => x, .Evalof l ty, rfl, ⟨hl, hv⟩,
                .lctx_top .RV⟩
        · right
          exact ⟨fun x => .Evalof (C' x) ty, a', by rw [heq], hside,
            .lctx_rvalof .RV C' ty hleft⟩
    | Ederef r ty =>
        subst fromKind
        let C₁ : expr → expr := fun x => C (.Ederef x ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .LV .RV C hC .RV (fun x => .Ederef x ty)
            (.ctx_deref .RV (fun x => x) ty (.ctx_top .RV))
        rcases decompose_expr_aux ge f k e m r .RV C₁ hC₁ hsafe with
          hr | ⟨C', a', heq, hside, hleft⟩
        · exact Or.inl hr
        · right
          exact ⟨fun x => .Ederef (C' x) ty, a', by rw [heq], hside,
            .lctx_deref .RV C' ty hleft⟩
    | Eaddrof l ty =>
        subst fromKind
        let C₁ : expr → expr := fun x => C (.Eaddrof x ty)
        have hC₁ : context .LV .RV C₁ :=
          context_compose .RV .RV C hC .LV (fun x => .Eaddrof x ty)
            (.ctx_addrof .LV (fun x => x) ty (.ctx_top .LV))
        rcases decompose_expr_aux ge f k e m l .LV C₁ hC₁ hsafe with
          hl | ⟨C', a', heq, hside, hleft⟩
        · exact Or.inl hl
        · right
          exact ⟨fun x => .Eaddrof (C' x) ty, a', by rw [heq], hside,
            .lctx_addrof .RV C' ty hleft⟩
    | Eunop op r ty =>
        subst fromKind
        let C₁ : expr → expr := fun x => C (.Eunop op x ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .RV .RV C hC .RV (fun x => .Eunop op x ty)
            (.ctx_unop .RV (fun x => x) op ty (.ctx_top .RV))
        rcases decompose_expr_aux ge f k e m r .RV C₁ hC₁ hsafe with
          hr | ⟨C', a', heq, hside, hleft⟩
        · exact Or.inl hr
        · right
          exact ⟨fun x => .Eunop op (C' x) ty, a', by rw [heq], hside,
            .lctx_unop .RV C' op ty hleft⟩
    | Ebinop op r₁ r₂ ty =>
        subst fromKind
        let C₁ : expr → expr := fun x => C (.Ebinop op x r₂ ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .RV .RV C hC .RV
            (fun x => .Ebinop op x r₂ ty)
            (.ctx_binop_left .RV (fun x => x) op r₂ ty (.ctx_top .RV))
        rcases decompose_expr_aux ge f k e m r₁ .RV C₁ hC₁ hsafe with
          hr₁ | ⟨C', a', heq, hside, hleft⟩
        · let C₂ : expr → expr := fun x => C (.Ebinop op r₁ x ty)
          have hC₂ : context .RV .RV C₂ :=
            context_compose .RV .RV C hC .RV
              (fun x => .Ebinop op r₁ x ty)
              (.ctx_binop_right .RV (fun x => x) op r₁ ty (.ctx_top .RV))
          rcases decompose_expr_aux ge f k e m r₂ .RV C₂ hC₂ hsafe with
            hr₂ | ⟨C', a', heq, hside, hleft⟩
          · exact Or.inl (Bool.and_eq_true_iff.mpr ⟨hr₁, hr₂⟩)
          · right
            exact ⟨fun x => .Ebinop op r₁ (C' x) ty, a', by rw [heq],
              hside, .lctx_binop_right .RV C' op r₁ ty hr₁ hleft⟩
        · right
          exact ⟨fun x => .Ebinop op (C' x) r₂ ty, a', by rw [heq],
            hside, .lctx_binop_left .RV C' op r₂ ty hleft⟩
    | Ecast r ty =>
        subst fromKind
        let C₁ : expr → expr := fun x => C (.Ecast x ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .RV .RV C hC .RV (fun x => .Ecast x ty)
            (.ctx_cast .RV (fun x => x) ty (.ctx_top .RV))
        rcases decompose_expr_aux ge f k e m r .RV C₁ hC₁ hsafe with
          hr | ⟨C', a', heq, hside, hleft⟩
        · exact Or.inl hr
        · right
          exact ⟨fun x => .Ecast (C' x) ty, a', by rw [heq], hside,
            .lctx_cast .RV C' ty hleft⟩
    | Eseqand r₁ r₂ ty =>
        subst fromKind
        let C₁ : expr → expr := fun x => C (.Eseqand x r₂ ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .RV .RV C hC .RV
            (fun x => .Eseqand x r₂ ty)
            (.ctx_seqand .RV (fun x => x) r₂ ty (.ctx_top .RV))
        rcases decompose_expr_aux ge f k e m r₁ .RV C₁ hC₁ hsafe with
          hr | ⟨C', a', heq, hside, hleft⟩
        · right
          exact ⟨fun x => x, .Eseqand r₁ r₂ ty, rfl, hr,
            .lctx_top .RV⟩
        · right
          exact ⟨fun x => .Eseqand (C' x) r₂ ty, a', by rw [heq],
            hside, .lctx_seqand .RV C' r₂ ty hleft⟩
    | Eseqor r₁ r₂ ty =>
        subst fromKind
        let C₁ : expr → expr := fun x => C (.Eseqor x r₂ ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .RV .RV C hC .RV
            (fun x => .Eseqor x r₂ ty)
            (.ctx_seqor .RV (fun x => x) r₂ ty (.ctx_top .RV))
        rcases decompose_expr_aux ge f k e m r₁ .RV C₁ hC₁ hsafe with
          hr | ⟨C', a', heq, hside, hleft⟩
        · right
          exact ⟨fun x => x, .Eseqor r₁ r₂ ty, rfl, hr,
            .lctx_top .RV⟩
        · right
          exact ⟨fun x => .Eseqor (C' x) r₂ ty, a', by rw [heq],
            hside, .lctx_seqor .RV C' r₂ ty hleft⟩
    | Econdition r₁ r₂ r₃ ty =>
        subst fromKind
        let C₁ : expr → expr := fun x => C (.Econdition x r₂ r₃ ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .RV .RV C hC .RV
            (fun x => .Econdition x r₂ r₃ ty)
            (.ctx_condition .RV (fun x => x) r₂ r₃ ty (.ctx_top .RV))
        rcases decompose_expr_aux ge f k e m r₁ .RV C₁ hC₁ hsafe with
          hr | ⟨C', a', heq, hside, hleft⟩
        · right
          exact ⟨fun x => x, .Econdition r₁ r₂ r₃ ty, rfl, hr,
            .lctx_top .RV⟩
        · right
          exact ⟨fun x => .Econdition (C' x) r₂ r₃ ty, a', by rw [heq],
            hside, .lctx_condition .RV C' r₂ r₃ ty hleft⟩
    | Esizeof =>
        left
        rfl
    | Ealignof =>
        left
        rfl
    | Eassign l r ty =>
        subst fromKind
        let C₁ : expr → expr := fun x => C (.Eassign x r ty)
        have hC₁ : context .LV .RV C₁ :=
          context_compose .RV .RV C hC .LV (fun x => .Eassign x r ty)
            (.ctx_assign_left .LV (fun x => x) r ty (.ctx_top .LV))
        rcases decompose_expr_aux ge f k e m l .LV C₁ hC₁ hsafe with
          hl | ⟨C', a', heq, hside, hleft⟩
        · let C₂ : expr → expr := fun x => C (.Eassign l x ty)
          have hC₂ : context .RV .RV C₂ :=
            context_compose .RV .RV C hC .RV (fun x => .Eassign l x ty)
              (.ctx_assign_right .RV (fun x => x) l ty (.ctx_top .RV))
          rcases decompose_expr_aux ge f k e m r .RV C₂ hC₂ hsafe with
            hr | ⟨C', a', heq, hside, hleft⟩
          · right
            exact ⟨fun x => x, .Eassign l r ty, rfl, ⟨hl, hr⟩,
              .lctx_top .RV⟩
          · right
            exact ⟨fun x => .Eassign l (C' x) ty, a', by rw [heq], hside,
              .lctx_assign_right .RV C' l ty hl hleft⟩
        · right
          exact ⟨fun x => .Eassign (C' x) r ty, a', by rw [heq], hside,
            .lctx_assign_left .RV C' r ty hleft⟩
    | Eassignop op l r tyres ty =>
        subst fromKind
        let C₁ : expr → expr := fun x => C (.Eassignop op x r tyres ty)
        have hC₁ : context .LV .RV C₁ :=
          context_compose .RV .RV C hC .LV
            (fun x => .Eassignop op x r tyres ty)
            (.ctx_assignop_left .LV (fun x => x) op r tyres ty (.ctx_top .LV))
        rcases decompose_expr_aux ge f k e m l .LV C₁ hC₁ hsafe with
          hl | ⟨C', a', heq, hside, hleft⟩
        · let C₂ : expr → expr := fun x => C (.Eassignop op l x tyres ty)
          have hC₂ : context .RV .RV C₂ :=
            context_compose .RV .RV C hC .RV
              (fun x => .Eassignop op l x tyres ty)
              (.ctx_assignop_right .RV (fun x => x) op l tyres ty (.ctx_top .RV))
          rcases decompose_expr_aux ge f k e m r .RV C₂ hC₂ hsafe with
            hr | ⟨C', a', heq, hside, hleft⟩
          · right
            exact ⟨fun x => x, .Eassignop op l r tyres ty, rfl, ⟨hl, hr⟩,
              .lctx_top .RV⟩
          · right
            exact ⟨fun x => .Eassignop op l (C' x) tyres ty, a', by rw [heq],
              hside, .lctx_assignop_right .RV C' op l tyres ty hl hleft⟩
        · right
          exact ⟨fun x => .Eassignop op (C' x) r tyres ty, a', by rw [heq],
            hside, .lctx_assignop_left .RV C' op r tyres ty hleft⟩
    | Epostincr id l ty =>
        subst fromKind
        let C₁ : expr → expr := fun x => C (.Epostincr id x ty)
        have hC₁ : context .LV .RV C₁ :=
          context_compose .RV .RV C hC .LV (fun x => .Epostincr id x ty)
            (.ctx_postincr .LV (fun x => x) id ty (.ctx_top .LV))
        rcases decompose_expr_aux ge f k e m l .LV C₁ hC₁ hsafe with
          hl | ⟨C', a', heq, hside, hleft⟩
        · right
          exact ⟨fun x => x, .Epostincr id l ty, rfl, hl, .lctx_top .RV⟩
        · right
          exact ⟨fun x => .Epostincr id (C' x) ty, a', by rw [heq], hside,
            .lctx_postincr .RV C' id ty hleft⟩
    | Ecomma r₁ r₂ ty =>
        subst fromKind
        let C₁ : expr → expr := fun x => C (.Ecomma x r₂ ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .RV .RV C hC .RV (fun x => .Ecomma x r₂ ty)
            (.ctx_comma .RV (fun x => x) r₂ ty (.ctx_top .RV))
        rcases decompose_expr_aux ge f k e m r₁ .RV C₁ hC₁ hsafe with
          hr | ⟨C', a', heq, hside, hleft⟩
        · right
          exact ⟨fun x => x, .Ecomma r₁ r₂ ty, rfl, hr, .lctx_top .RV⟩
        · right
          exact ⟨fun x => .Ecomma (C' x) r₂ ty, a', by rw [heq], hside,
            .lctx_comma .RV C' r₂ ty hleft⟩
    | Ecall r rl ty =>
        subst fromKind
        let C₁ : expr → expr := fun x => C (.Ecall x rl ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .RV .RV C hC .RV (fun x => .Ecall x rl ty)
            (.ctx_call_left .RV (fun x => x) rl ty (.ctx_top .RV))
        rcases decompose_expr_aux ge f k e m r .RV C₁ hC₁ hsafe with
          hr | ⟨C', a', heq, hside, hleft⟩
        · let CL : exprlist → expr := fun x => C (.Ecall r x ty)
          have hCL : contextlist' CL :=
            .contextlist'_call r .Enil ty C hC
          rcases decompose_exprlist_aux ge f k e m rl CL hCL hsafe with
            hrl | ⟨C', a', heq, hside, hleft⟩
          · right
            exact ⟨fun x => x, .Ecall r rl ty, rfl, ⟨hr, hrl⟩,
              .lctx_top .RV⟩
          · right
            exact ⟨fun x => .Ecall r (C' x) ty, a', by rw [heq], hside,
              .lctx_call_right .RV C' r ty hr hleft⟩
        · right
          exact ⟨fun x => .Ecall (C' x) rl ty, a', by rw [heq], hside,
            .lctx_call_left .RV C' rl ty hleft⟩
    | Ebuiltin ef tyargs rl ty =>
        subst fromKind
        let CL : exprlist → expr := fun x => C (.Ebuiltin ef tyargs x ty)
        have hCL : contextlist' CL :=
          .contextlist'_builtin ef tyargs .Enil ty C hC
        rcases decompose_exprlist_aux ge f k e m rl CL hCL hsafe with
          hrl | ⟨C', a', heq, hside, hleft⟩
        · right
          exact ⟨fun x => x, .Ebuiltin ef tyargs rl ty, rfl, hrl,
            .lctx_top .RV⟩
        · right
          exact ⟨fun x => .Ebuiltin ef tyargs (C' x) ty, a', by rw [heq],
            hside, .lctx_builtin .RV C' ef tyargs ty hleft⟩
    | Eloc =>
        left
        rfl
    | Eparen r tycast ty =>
        subst fromKind
        let C₁ : expr → expr := fun x => C (.Eparen x tycast ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .RV .RV C hC .RV
            (fun x => .Eparen x tycast ty)
            (.ctx_paren .RV (fun x => x) tycast ty (.ctx_top .RV))
        rcases decompose_expr_aux ge f k e m r .RV C₁ hC₁ hsafe with
          hr | ⟨C', a', heq, hside, hleft⟩
        · right
          exact ⟨fun x => x, .Eparen r tycast ty, rfl, hr, .lctx_top .RV⟩
        · right
          exact ⟨fun x => .Eparen (C' x) tycast ty, a', by rw [heq], hside,
            .lctx_paren .RV C' tycast ty hleft⟩
  termination_by sizeOf a

  private theorem decompose_exprlist_aux [ExternalCalls] (ge : Csem.genv)
      [StrategyDecisions ge] (f : function) (k : cont) (e : env) (m : Mem)
      (rl : exprlist) : ∀ C, contextlist' C →
      safe ge (.ExprState f (C rl) k e m) →
      simplelist rl = true ∨
        ∃ C' a', rl = C' a' ∧ simple_side_effect a' ∧
          leftcontextlist .RV C' := by
    intro C hC hsafe
    cases rl with
    | Enil =>
        left
        rfl
    | Econs r rl =>
        rcases decompose_expr_aux ge f k e m r .RV
          (fun x => C (.Econs x rl)) (contextlist'_head rl C hC) hsafe with
          hr | ⟨C', a', heq, hside, hleft⟩
        · rcases decompose_exprlist_aux ge f k e m rl
            (fun x => C (.Econs r x)) (contextlist'_tail r C hC) hsafe with
            hrl | ⟨C', a', heq, hside, hleft⟩
          · exact Or.inl (Bool.and_eq_true_iff.mpr ⟨hr, hrl⟩)
          · right
            exact ⟨fun x => .Econs r (C' x), a', by rw [heq], hside,
              .lctx_list_tail .RV C' r hr hleft⟩
        · right
          exact ⟨fun x => .Econs (C' x) rl, a', by rw [heq], hside,
            .lctx_list_head .RV C' rl hleft⟩
  termination_by sizeOf rl
end

theorem decompose_expr [ExternalCalls] (ge : Csem.genv)
    [StrategyDecisions ge] (f : function) (k : cont) (e : env) (m : Mem) :
    (∀ a fromKind C, context fromKind .RV C →
      safe ge (.ExprState f (C a) k e m) →
      simple a = true ∨ ∃ C' a', a = C' a' ∧ simple_side_effect a' ∧
        leftcontext .RV fromKind C') ∧
    (∀ rl C, contextlist' C → safe ge (.ExprState f (C rl) k e m) →
      simplelist rl = true ∨ ∃ C' a', rl = C' a' ∧
        simple_side_effect a' ∧ leftcontextlist .RV C') := by
  constructor
  · exact fun a fromKind C hC hsafe =>
      decompose_expr_aux ge f k e m a fromKind C hC hsafe
  · exact fun rl C hC hsafe =>
      decompose_exprlist_aux ge f k e m rl C hC hsafe

theorem decompose_topexpr [ExternalCalls] (ge : Csem.genv)
    [StrategyDecisions ge] (f : function) (k : cont) (e : env) (m : Mem)
    (a : expr) (hsafe : safe ge (.ExprState f a k e m)) :
    simple a = true ∨ ∃ C a', a = C a' ∧ simple_side_effect a' ∧
      leftcontext .RV .RV C :=
  (decompose_expr ge f k e m).1 a .RV (fun x => x) (.ctx_top .RV) hsafe

/-! ## Simulation for expressions -/

private def strategy_incr_op : incr_or_decr → binary_operation
  | .Incr => .Oadd
  | .Decr => .Osub

private theorem sem_incrdecr_eq (ge : Csem.genv) (id : incr_or_decr)
    (v : Val) (ty : Ctypes.type) (m : Mem) :
    sem_binary_operation ge (strategy_incr_op id) v ty (.Vint I32.one)
      type_int32s m = sem_incrdecr ge id v ty m := by
  cases id <;> rfl

theorem estep_simulation [ExternalCalls] (ge : Csem.genv)
    (S : state) (t : Trace) (S' : state) (h : estep ge S t S') :
    Smallstep.Plus Csem.step ge S t S' := by
  cases h with
  | step_expr f r k e m v ty heval hnotval htype =>
      subst ty
      have hs := eval_simple_rvalue_steps ge f k e m r v heval
        (fun x => x) (.ctx_top .RV)
      rcases Smallstep.star_inv Csem.step hs with hzero | hplus
      · rcases hzero with ⟨hstate, _⟩
        cases r <;> try { cases hstate }
        exact hnotval.elim
      · exact hplus
  | step_rvalof_volatile f C l ty k e m b ofs bf t v hctx heval hderef htype hvolatile =>
      subst ty
      have hOuter := leftcontext_context .RV .RV C hctx
      let C₁ : expr → expr := fun x => C (.Evalof x (typeof l))
      have hC₁ : context .LV .RV C₁ :=
        context_compose .RV .RV C hOuter .LV
          (fun x => .Evalof x (typeof l))
          (.ctx_rvalof .LV (fun x => x) (typeof l) (.ctx_top .LV))
      have hs := eval_simple_lvalue_steps ge f k e m l b ofs bf heval C₁ hC₁
      apply Smallstep.plus_right Csem.step hs
      · exact Or.inl (.step_rred C f
          (.Evalof (.Eloc b ofs bf (typeof l)) (typeof l)) k e m t
          (.Eval v (typeof l)) m (.red_rvalof b ofs bf (typeof l) m t v hderef)
          hOuter)
      · exact (E0_left t).symm
  | step_seqand_true f C r₁ r₂ ty k e m v hctx heval hbool =>
      have hOuter := leftcontext_context .RV .RV C hctx
      let C₁ : expr → expr := fun x => C (.Eseqand x r₂ ty)
      have hC₁ : context .RV .RV C₁ :=
        context_compose .RV .RV C hOuter .RV
          (fun x => .Eseqand x r₂ ty)
          (.ctx_seqand .RV (fun x => x) r₂ ty (.ctx_top .RV))
      have hs := eval_simple_rvalue_steps ge f k e m r₁ v heval C₁ hC₁
      apply Smallstep.plus_right Csem.step hs
      · exact Or.inl (.step_rred C f
          (.Eseqand (.Eval v (typeof r₁)) r₂ ty) k e m E0
          (.Eparen r₂ type_bool ty) m
          (.red_seqand_true v (typeof r₁) r₂ ty m hbool) hOuter)
      · rfl
  | step_seqand_false f C r₁ r₂ ty k e m v hctx heval hbool =>
      have hOuter := leftcontext_context .RV .RV C hctx
      let C₁ : expr → expr := fun x => C (.Eseqand x r₂ ty)
      have hC₁ : context .RV .RV C₁ :=
        context_compose .RV .RV C hOuter .RV
          (fun x => .Eseqand x r₂ ty)
          (.ctx_seqand .RV (fun x => x) r₂ ty (.ctx_top .RV))
      have hs := eval_simple_rvalue_steps ge f k e m r₁ v heval C₁ hC₁
      apply Smallstep.plus_right Csem.step hs
      · exact Or.inl (.step_rred C f
          (.Eseqand (.Eval v (typeof r₁)) r₂ ty) k e m E0
          (.Eval (.Vint I32.zero) ty) m
          (.red_seqand_false v (typeof r₁) r₂ ty m hbool) hOuter)
      · rfl
  | step_seqor_true f C r₁ r₂ ty k e m v hctx heval hbool =>
      have hOuter := leftcontext_context .RV .RV C hctx
      let C₁ : expr → expr := fun x => C (.Eseqor x r₂ ty)
      have hC₁ : context .RV .RV C₁ :=
        context_compose .RV .RV C hOuter .RV
          (fun x => .Eseqor x r₂ ty)
          (.ctx_seqor .RV (fun x => x) r₂ ty (.ctx_top .RV))
      have hs := eval_simple_rvalue_steps ge f k e m r₁ v heval C₁ hC₁
      apply Smallstep.plus_right Csem.step hs
      · exact Or.inl (.step_rred C f
          (.Eseqor (.Eval v (typeof r₁)) r₂ ty) k e m E0
          (.Eval (.Vint I32.one) ty) m
          (.red_seqor_true v (typeof r₁) r₂ ty m hbool) hOuter)
      · rfl
  | step_seqor_false f C r₁ r₂ ty k e m v hctx heval hbool =>
      have hOuter := leftcontext_context .RV .RV C hctx
      let C₁ : expr → expr := fun x => C (.Eseqor x r₂ ty)
      have hC₁ : context .RV .RV C₁ :=
        context_compose .RV .RV C hOuter .RV
          (fun x => .Eseqor x r₂ ty)
          (.ctx_seqor .RV (fun x => x) r₂ ty (.ctx_top .RV))
      have hs := eval_simple_rvalue_steps ge f k e m r₁ v heval C₁ hC₁
      apply Smallstep.plus_right Csem.step hs
      · exact Or.inl (.step_rred C f
          (.Eseqor (.Eval v (typeof r₁)) r₂ ty) k e m E0
          (.Eparen r₂ type_bool ty) m
          (.red_seqor_false v (typeof r₁) r₂ ty m hbool) hOuter)
      · rfl
  | step_condition f C r₁ r₂ r₃ ty k e m v b hctx heval hbool =>
      have hOuter := leftcontext_context .RV .RV C hctx
      let C₁ : expr → expr := fun x => C (.Econdition x r₂ r₃ ty)
      have hC₁ : context .RV .RV C₁ :=
        context_compose .RV .RV C hOuter .RV
          (fun x => .Econdition x r₂ r₃ ty)
          (.ctx_condition .RV (fun x => x) r₂ r₃ ty (.ctx_top .RV))
      have hs := eval_simple_rvalue_steps ge f k e m r₁ v heval C₁ hC₁
      apply Smallstep.plus_right Csem.step hs
      · exact Or.inl (.step_rred C f
          (.Econdition (.Eval v (typeof r₁)) r₂ r₃ ty) k e m E0
          (.Eparen (if b then r₂ else r₃) ty ty) m
          (.red_condition v (typeof r₁) r₂ r₃ ty b m hbool) hOuter)
      · rfl
  | step_assign f C l r ty k e m b ofs bf v v₁ t m' v' hctx hl hr hcast hassign htype =>
      subst ty
      have hOuter := leftcontext_context .RV .RV C hctx
      let C₁ : expr → expr := fun x => C (.Eassign x r (typeof l))
      have hC₁ : context .LV .RV C₁ :=
        context_compose .RV .RV C hOuter .LV
          (fun x => .Eassign x r (typeof l))
          (.ctx_assign_left .LV (fun x => x) r (typeof l) (.ctx_top .LV))
      have hs₁ := eval_simple_lvalue_steps ge f k e m l b ofs bf hl C₁ hC₁
      let C₂ : expr → expr := fun x =>
        C (.Eassign (.Eloc b ofs bf (typeof l)) x (typeof l))
      have hC₂ : context .RV .RV C₂ :=
        context_compose .RV .RV C hOuter .RV
          (fun x => .Eassign (.Eloc b ofs bf (typeof l)) x (typeof l))
          (.ctx_assign_right .RV (fun x => x)
            (.Eloc b ofs bf (typeof l)) (typeof l) (.ctx_top .RV))
      have hs₂ := eval_simple_rvalue_steps ge f k e m r v hr C₂ hC₂
      have hs := Smallstep.star_trans Csem.step hs₁ hs₂ rfl
      apply Smallstep.plus_right Csem.step hs
      · exact Or.inl (.step_rred C f
          (.Eassign (.Eloc b ofs bf (typeof l)) (.Eval v (typeof r)) (typeof l))
          k e m t (.Eval v' (typeof l)) m'
          (.red_assign b ofs (typeof l) bf v (typeof r) m v₁ t m' v'
            hcast hassign) hOuter)
      · exact (E0_left t).symm
  | step_assignop f C op l r tyres ty k e m b ofs bf v₁ v₂ v₃ v₄ t₁ t₂ m' v' t hctx hl hderef hr hbinop hcast hassign htype htrace =>
      subst ty
      have hOuter := leftcontext_context .RV .RV C hctx
      let C₁ : expr → expr := fun x =>
        C (.Eassignop op x r tyres (typeof l))
      have hC₁ : context .LV .RV C₁ :=
        context_compose .RV .RV C hOuter .LV
          (fun x => .Eassignop op x r tyres (typeof l))
          (.ctx_assignop_left .LV (fun x => x) op r tyres (typeof l)
            (.ctx_top .LV))
      have hs₁ := eval_simple_lvalue_steps ge f k e m l b ofs bf hl C₁ hC₁
      let C₂ : expr → expr := fun x =>
        C (.Eassignop op (.Eloc b ofs bf (typeof l)) x tyres (typeof l))
      have hC₂ : context .RV .RV C₂ :=
        context_compose .RV .RV C hOuter .RV
          (fun x => .Eassignop op (.Eloc b ofs bf (typeof l)) x tyres (typeof l))
          (.ctx_assignop_right .RV (fun x => x) op
            (.Eloc b ofs bf (typeof l)) tyres (typeof l) (.ctx_top .RV))
      have hs₂ := eval_simple_rvalue_steps ge f k e m r v₂ hr C₂ hC₂
      have hs₀ := Smallstep.star_trans Csem.step hs₁ hs₂ rfl
      have hstep₁ : Csem.step ge
          (.ExprState f (C (.Eassignop op (.Eloc b ofs bf (typeof l))
            (.Eval v₂ (typeof r)) tyres (typeof l))) k e m) t₁
          (.ExprState f (C (.Eassign (.Eloc b ofs bf (typeof l))
            (.Ebinop op (.Eval v₁ (typeof l)) (.Eval v₂ (typeof r)) tyres)
            (typeof l))) k e m) :=
        Or.inl (.step_rred C f _ k e m t₁ _ m
          (.red_assignop op b ofs (typeof l) bf v₂ (typeof r) tyres m t₁ v₁
            hderef) hOuter)
      have hs₃ := Smallstep.star_right Csem.step hs₀ hstep₁
        (E0_left t₁).symm
      let C₃ : expr → expr := fun x => C
        (.Eassign (.Eloc b ofs bf (typeof l)) x (typeof l))
      have hC₃ : context .RV .RV C₃ :=
        context_compose .RV .RV C hOuter .RV
          (fun x => .Eassign (.Eloc b ofs bf (typeof l)) x (typeof l))
          (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf (typeof l))
            (typeof l) (.ctx_top .RV))
      have hstep₂ : Csem.step ge _ E0 _ := Or.inl (.step_rred C₃ f _ k e m E0 _ m
        (.red_binop op v₁ (typeof l) v₂ (typeof r) tyres m v₃ hbinop) hC₃)
      have hs₄ := Smallstep.star_right Csem.step hs₃ hstep₂
        (E0_right t₁).symm
      apply Smallstep.plus_right Csem.step hs₄
      · exact Or.inl (.step_rred C f _ k e m t₂ _ m'
          (.red_assign b ofs (typeof l) bf v₃ tyres m v₄ t₂ m' v'
            hcast hassign) hOuter)
      · exact htrace
  | step_assignop_stuck f C op l r tyres ty k e m b ofs bf v₁ v₂ t hctx hl hderef hr hstuck htype =>
      subst ty
      have hOuter := leftcontext_context .RV .RV C hctx
      let C₁ : expr → expr := fun x => C (.Eassignop op x r tyres (typeof l))
      have hC₁ : context .LV .RV C₁ :=
        context_compose .RV .RV C hOuter .LV
          (fun x => .Eassignop op x r tyres (typeof l))
          (.ctx_assignop_left .LV (fun x => x) op r tyres (typeof l) (.ctx_top .LV))
      have hs₁ := eval_simple_lvalue_steps ge f k e m l b ofs bf hl C₁ hC₁
      let C₂ : expr → expr := fun x => C
        (.Eassignop op (.Eloc b ofs bf (typeof l)) x tyres (typeof l))
      have hC₂ : context .RV .RV C₂ :=
        context_compose .RV .RV C hOuter .RV
          (fun x => .Eassignop op (.Eloc b ofs bf (typeof l)) x tyres (typeof l))
          (.ctx_assignop_right .RV (fun x => x) op (.Eloc b ofs bf (typeof l))
            tyres (typeof l) (.ctx_top .RV))
      have hs₂ := eval_simple_rvalue_steps ge f k e m r v₂ hr C₂ hC₂
      have hs₀ := Smallstep.star_trans Csem.step hs₁ hs₂ rfl
      have hstep₁ : Csem.step ge _ t _ := Or.inl (.step_rred C f _ k e m t _ m
        (.red_assignop op b ofs (typeof l) bf v₂ (typeof r) tyres m t v₁ hderef)
        hOuter)
      have hs₃ := Smallstep.star_right Csem.step hs₀ hstep₁ (E0_left t).symm
      cases hb : sem_binary_operation ge op v₁ (typeof l) v₂ (typeof r) m with
      | none =>
          let C₃ : expr → expr := fun x => C
            (.Eassign (.Eloc b ofs bf (typeof l)) x (typeof l))
          have hC₃ : context .RV .RV C₃ :=
            context_compose .RV .RV C hOuter .RV
              (fun x => .Eassign (.Eloc b ofs bf (typeof l)) x (typeof l))
              (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf (typeof l))
                (typeof l) (.ctx_top .RV))
          have hbad : ¬ imm_safe ge e .RV
              (.Ebinop op (.Eval v₁ (typeof l)) (.Eval v₂ (typeof r)) tyres) m := by
            intro hi
            have hp := imm_safe_inv ge e .RV _ m hi
            dsimp only [invert_expr_prop] at hp
            obtain ⟨v, hv⟩ := hp
            rw [hb] at hv
            contradiction
          have hfinal : Csem.step ge _ E0 .Stuckstate :=
            Or.inl (.step_stuck C₃ f _ k e m .RV hC₃ hbad)
          exact Smallstep.plus_right Csem.step hs₃ hfinal (E0_right t).symm
      | some v₃ =>
          let C₃ : expr → expr := fun x => C
            (.Eassign (.Eloc b ofs bf (typeof l)) x (typeof l))
          have hC₃ : context .RV .RV C₃ :=
            context_compose .RV .RV C hOuter .RV
              (fun x => .Eassign (.Eloc b ofs bf (typeof l)) x (typeof l))
              (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf (typeof l))
                (typeof l) (.ctx_top .RV))
          have hstep₂ : Csem.step ge _ E0 _ := Or.inl (.step_rred C₃ f _ k e m E0 _ m
            (.red_binop op v₁ (typeof l) v₂ (typeof r) tyres m v₃ hb) hC₃)
          have hs₄ := Smallstep.star_right Csem.step hs₃ hstep₂
            (E0_right t).symm
          cases hc : sem_cast v₃ tyres (typeof l) m with
          | none =>
              have hbad : ¬ imm_safe ge e .RV
                  (.Eassign (.Eloc b ofs bf (typeof l)) (.Eval v₃ tyres)
                    (typeof l)) m := by
                intro hi
                have hp := imm_safe_inv ge e .RV _ m hi
                dsimp only [invert_expr_prop] at hp
                obtain ⟨v, m', v', t', _, hv, _⟩ := hp
                rw [hc] at hv
                contradiction
              have hfinal : Csem.step ge _ E0 .Stuckstate :=
                Or.inl (.step_stuck C f _ k e m .RV hOuter hbad)
              exact Smallstep.plus_right Csem.step hs₄ hfinal (E0_right t).symm
          | some v₄ =>
              have hno : ∀ t₂ m' v',
                  ¬ assign_loc ge (typeof l) m b ofs bf v₄ t₂ m' v' := by
                simpa only [hb, hc] using hstuck
              have hbad : ¬ imm_safe ge e .RV
                  (.Eassign (.Eloc b ofs bf (typeof l)) (.Eval v₃ tyres)
                    (typeof l)) m := by
                intro hi
                have hp := imm_safe_inv ge e .RV _ m hi
                dsimp only [invert_expr_prop] at hp
                obtain ⟨v, m', v', t', _, hv, ha⟩ := hp
                rw [hc] at hv
                cases hv
                exact hno t' m' v' ha
              have hfinal : Csem.step ge _ E0 .Stuckstate :=
                Or.inl (.step_stuck C f _ k e m .RV hOuter hbad)
              exact Smallstep.plus_right Csem.step hs₄ hfinal (E0_right t).symm
  | step_postincr f C id l ty k e m b ofs bf v₁ v₂ v₃ t₁ t₂ m' v' t hctx hl hderef hincr hcast hassign htype htrace =>
      subst ty
      have hOuter := leftcontext_context .RV .RV C hctx
      let C₁ : expr → expr := fun x => C (.Epostincr id x (typeof l))
      have hC₁ : context .LV .RV C₁ :=
        context_compose .RV .RV C hOuter .LV
          (fun x => .Epostincr id x (typeof l))
          (.ctx_postincr .LV (fun x => x) id (typeof l) (.ctx_top .LV))
      have hs₀ := eval_simple_lvalue_steps ge f k e m l b ofs bf hl C₁ hC₁
      let op : binary_operation := strategy_incr_op id
      have hstep₁ : Csem.step ge _ t₁ _ := Or.inl (.step_rred C f _ k e m t₁ _ m
        (.red_postincr id b ofs (typeof l) bf m t₁ v₁ op hderef
          (by unfold op; cases id <;> rfl)) hOuter)
      have hs₁ := Smallstep.star_right Csem.step hs₀ hstep₁ (E0_left t₁).symm
      let C₂ : expr → expr := fun x => C (.Ecomma
        (.Eassign (.Eloc b ofs bf (typeof l)) x (typeof l))
        (.Eval v₁ (typeof l)) (typeof l))
      have hC₂ : context .RV .RV C₂ := by
        apply context_compose .RV .RV C hOuter .RV
          (fun x => .Ecomma (.Eassign (.Eloc b ofs bf (typeof l)) x (typeof l))
            (.Eval v₁ (typeof l)) (typeof l))
        apply context.ctx_comma .RV _ (.Eval v₁ (typeof l)) (typeof l)
        exact .ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf (typeof l))
          (typeof l) (.ctx_top .RV)
      have hbin : sem_binary_operation ge op v₁ (typeof l)
          (.Vint I32.one) type_int32s m = some v₂ := by
        unfold op
        rw [sem_incrdecr_eq]
        exact hincr
      have hstep₂ : Csem.step ge _ E0 _ := Or.inl (.step_rred C₂ f _ k e m E0 _ m
        (.red_binop op v₁ (typeof l) (.Vint I32.one) type_int32s
          (incrdecr_type (typeof l)) m v₂ hbin) hC₂)
      have hs₂ := Smallstep.star_right Csem.step hs₁ hstep₂
        (E0_right t₁).symm
      let C₃ : expr → expr := fun x => C
        (.Ecomma x (.Eval v₁ (typeof l)) (typeof l))
      have hC₃ : context .RV .RV C₃ :=
        context_compose .RV .RV C hOuter .RV
          (fun x => .Ecomma x (.Eval v₁ (typeof l)) (typeof l))
          (.ctx_comma .RV (fun x => x) (.Eval v₁ (typeof l))
            (typeof l) (.ctx_top .RV))
      have hstep₃ : Csem.step ge _ t₂ _ := Or.inl (.step_rred C₃ f _ k e m t₂ _ m'
        (.red_assign b ofs (typeof l) bf v₂ (incrdecr_type (typeof l)) m
          v₃ t₂ m' v' hcast hassign) hC₃)
      have hs₃ := Smallstep.star_right Csem.step hs₂ hstep₃ rfl
      have hfinal : Csem.step ge _ E0 _ := Or.inl (.step_rred C f _ k e m' E0 _ m'
        (.red_comma v' (typeof l) (.Eval v₁ (typeof l)) (typeof l) m' rfl)
        hOuter)
      apply Smallstep.plus_right Csem.step hs₃ hfinal
      exact htrace.trans (E0_right (t₁ ** t₂)).symm
  | step_postincr_stuck f C id l ty k e m b ofs bf v₁ t hctx hl hderef hstuck htype =>
      subst ty
      have hOuter := leftcontext_context .RV .RV C hctx
      let C₁ : expr → expr := fun x => C (.Epostincr id x (typeof l))
      have hC₁ : context .LV .RV C₁ :=
        context_compose .RV .RV C hOuter .LV
          (fun x => .Epostincr id x (typeof l))
          (.ctx_postincr .LV (fun x => x) id (typeof l) (.ctx_top .LV))
      have hs₀ := eval_simple_lvalue_steps ge f k e m l b ofs bf hl C₁ hC₁
      let op : binary_operation := strategy_incr_op id
      have hstep₁ : Csem.step ge _ t _ := Or.inl (.step_rred C f _ k e m t _ m
        (.red_postincr id b ofs (typeof l) bf m t v₁ op hderef
          (by unfold op; cases id <;> rfl)) hOuter)
      have hs₁ := Smallstep.star_right Csem.step hs₀ hstep₁ (E0_left t).symm
      cases hi : sem_incrdecr ge id v₁ (typeof l) m with
      | none =>
          let C₂ : expr → expr := fun x => C (.Ecomma
            (.Eassign (.Eloc b ofs bf (typeof l)) x (typeof l))
            (.Eval v₁ (typeof l)) (typeof l))
          have hC₂ : context .RV .RV C₂ := by
            apply context_compose .RV .RV C hOuter .RV _
            apply context.ctx_comma .RV _ (.Eval v₁ (typeof l)) (typeof l)
            exact .ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf (typeof l))
              (typeof l) (.ctx_top .RV)
          have hbad : ¬ imm_safe ge e .RV
              (.Ebinop op (.Eval v₁ (typeof l))
                (.Eval (.Vint I32.one) type_int32s) (incrdecr_type (typeof l))) m := by
            intro hs
            have hp := imm_safe_inv ge e .RV _ m hs
            dsimp only [invert_expr_prop] at hp
            obtain ⟨v, hv⟩ := hp
            rw [sem_incrdecr_eq, hi] at hv
            contradiction
          have hfinal : Csem.step ge _ E0 .Stuckstate :=
            Or.inl (.step_stuck C₂ f _ k e m .RV hC₂ hbad)
          exact Smallstep.plus_right Csem.step hs₁ hfinal (E0_right t).symm
      | some v₂ =>
          let C₂ : expr → expr := fun x => C (.Ecomma
            (.Eassign (.Eloc b ofs bf (typeof l)) x (typeof l))
            (.Eval v₁ (typeof l)) (typeof l))
          have hC₂ : context .RV .RV C₂ := by
            apply context_compose .RV .RV C hOuter .RV _
            apply context.ctx_comma .RV _ (.Eval v₁ (typeof l)) (typeof l)
            exact .ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf (typeof l))
              (typeof l) (.ctx_top .RV)
          have hbin : sem_binary_operation ge op v₁ (typeof l)
              (.Vint I32.one) type_int32s m = some v₂ := by
            unfold op
            rw [sem_incrdecr_eq]
            exact hi
          have hstep₂ : Csem.step ge _ E0 _ := Or.inl (.step_rred C₂ f _ k e m E0 _ m
            (.red_binop op v₁ (typeof l) (.Vint I32.one) type_int32s
              (incrdecr_type (typeof l)) m v₂ hbin) hC₂)
          have hs₂ := Smallstep.star_right Csem.step hs₁ hstep₂ (E0_right t).symm
          let C₃ : expr → expr := fun x => C
            (.Ecomma x (.Eval v₁ (typeof l)) (typeof l))
          have hC₃ : context .RV .RV C₃ :=
            context_compose .RV .RV C hOuter .RV
              (fun x => .Ecomma x (.Eval v₁ (typeof l)) (typeof l))
              (context.ctx_comma .RV (fun x => x) (.Eval v₁ (typeof l))
                (typeof l) (.ctx_top .RV))
          cases hc : sem_cast v₂ (incrdecr_type (typeof l)) (typeof l) m with
          | none =>
              have hbad : ¬ imm_safe ge e .RV
                  (.Eassign (.Eloc b ofs bf (typeof l))
                    (.Eval v₂ (incrdecr_type (typeof l))) (typeof l)) m := by
                intro hs
                have hp := imm_safe_inv ge e .RV _ m hs
                dsimp only [invert_expr_prop] at hp
                obtain ⟨v, m', v', t', _, hv, _⟩ := hp
                rw [hc] at hv
                contradiction
              have hfinal : Csem.step ge _ E0 .Stuckstate :=
                Or.inl (.step_stuck C₃ f _ k e m .RV hC₃ hbad)
              exact Smallstep.plus_right Csem.step hs₂ hfinal (E0_right t).symm
          | some v₃ =>
              have hno : ∀ t₂ m' v',
                  ¬ assign_loc ge (typeof l) m b ofs bf v₃ t₂ m' v' := by
                simpa only [hi, hc] using hstuck
              have hbad : ¬ imm_safe ge e .RV
                  (.Eassign (.Eloc b ofs bf (typeof l))
                    (.Eval v₂ (incrdecr_type (typeof l))) (typeof l)) m := by
                intro hs
                have hp := imm_safe_inv ge e .RV _ m hs
                dsimp only [invert_expr_prop] at hp
                obtain ⟨v, m', v', t', _, hv, ha⟩ := hp
                rw [hc] at hv
                cases hv
                exact hno t' m' v' ha
              have hfinal : Csem.step ge _ E0 .Stuckstate :=
                Or.inl (.step_stuck C₃ f _ k e m .RV hC₃ hbad)
              exact Smallstep.plus_right Csem.step hs₂ hfinal (E0_right t).symm
  | step_comma f C r₁ r₂ ty k e m v hctx heval htype =>
      subst ty
      have hOuter := leftcontext_context .RV .RV C hctx
      let C₁ : expr → expr := fun x => C (.Ecomma x r₂ (typeof r₂))
      have hC₁ : context .RV .RV C₁ :=
        context_compose .RV .RV C hOuter .RV
          (fun x => .Ecomma x r₂ (typeof r₂))
          (.ctx_comma .RV (fun x => x) r₂ (typeof r₂) (.ctx_top .RV))
      have hs := eval_simple_rvalue_steps ge f k e m r₁ v heval C₁ hC₁
      apply Smallstep.plus_right Csem.step hs
      · exact Or.inl (.step_rred C f _ k e m E0 r₂ m
          (.red_comma v (typeof r₁) r₂ (typeof r₂) m rfl) hOuter)
      · rfl
  | step_paren f C r tycast ty k e m v₁ v hctx heval hcast =>
      have hOuter := leftcontext_context .RV .RV C hctx
      let C₁ : expr → expr := fun x => C (.Eparen x tycast ty)
      have hC₁ : context .RV .RV C₁ :=
        context_compose .RV .RV C hOuter .RV (fun x => .Eparen x tycast ty)
          (.ctx_paren .RV (fun x => x) tycast ty (.ctx_top .RV))
      have hs := eval_simple_rvalue_steps ge f k e m r v₁ heval C₁ hC₁
      apply Smallstep.plus_right Csem.step hs
      · exact Or.inl (.step_rred C f _ k e m E0 (.Eval v ty) m
          (.red_paren v₁ (typeof r) tycast ty m v hcast) hOuter)
      · rfl
  | step_call f C rf rargs ty k e m targs tres cconv vf vargs fd hctx hclass hfn hargs hfind htype =>
      have hOuter := leftcontext_context .RV .RV C hctx
      obtain ⟨vl', hcastargs, hlist⟩ := eval_simple_list_implies ge e m rargs targs vargs hargs
      let C₁ : expr → expr := fun x => C (.Ecall x rargs ty)
      have hC₁ : context .RV .RV C₁ :=
        context_compose .RV .RV C hOuter .RV (fun x => .Ecall x rargs ty)
          (.ctx_call_left .RV (fun x => x) rargs ty (.ctx_top .RV))
      have hs₁ := eval_simple_rvalue_steps ge f k e m rf vf hfn C₁ hC₁
      let CL : exprlist → expr := fun x => C (.Ecall (.Eval vf (typeof rf)) x ty)
      have hCL : contextlist' CL := .contextlist'_call (.Eval vf (typeof rf))
        .Enil ty C hOuter
      have hs₂ := eval_simple_list_steps ge f k e m rargs vl' hlist CL hCL
      have hs := Smallstep.star_trans Csem.step hs₁ hs₂ rfl
      apply Smallstep.plus_right Csem.step hs
      · exact Or.inl (.step_call C f _ k e m fd vargs ty
          (.red_call vf (typeof rf) m targs tres cconv (rval_list vl' rargs)
            ty fd vargs hfind hcastargs htype hclass) hOuter)
      · rfl
  | step_builtin f C ef tyargs rargs ty k e m vargs t vres m' hctx hargs hext =>
      have hOuter := leftcontext_context .RV .RV C hctx
      obtain ⟨vl', hcastargs, hlist⟩ := eval_simple_list_implies ge e m rargs tyargs vargs hargs
      let CL : exprlist → expr := fun x => C (.Ebuiltin ef tyargs x ty)
      have hCL : contextlist' CL := .contextlist'_builtin ef tyargs .Enil ty C hOuter
      have hs := eval_simple_list_steps ge f k e m rargs vl' hlist CL hCL
      apply Smallstep.plus_right Csem.step hs
      · exact Or.inl (.step_rred C f _ k e m t (.Eval vres ty) m'
          (.red_builtin ef tyargs (rval_list vl' rargs) ty m vargs t vres m'
            hcastargs hext) hOuter)
      · exact (E0_left t).symm

theorem can_estep [ExternalCalls] (ge : Csem.genv) [StrategyDecisions ge]
    (f : function) (a : expr) (k : cont) (e : env) (m : Mem) :
    safe ge (.ExprState f a k e m) →
    (match a with | .Eval .. => False | _ => True) →
    ∃ t S, estep ge (.ExprState f a k e m) t S := by
  intro hsafe hnotval
  rcases decompose_topexpr ge f k e m a hsafe with
    hsimple | ⟨C, a', heq, hside, hleft⟩
  · obtain ⟨v, heval⟩ := simple_can_eval ge f k e m a .RV
      (fun x => x) hsimple (.ctx_top .RV) hsafe
    cases a <;> first
      | exact hnotval.elim
      | exact ⟨E0, _, .step_expr f _ k e m v _ heval True.intro rfl⟩
  · subst a
    have hOuter := leftcontext_context .RV .RV C hleft
    cases a' with
    | Eval => exact hside.elim
    | Evar => exact hside.elim
    | Efield => exact hside.elim
    | Evalof l ty =>
        dsimp only [simple_side_effect] at hside
        let C₁ : expr → expr := fun x => C (.Evalof x ty)
        have hC₁ : context .LV .RV C₁ :=
          context_compose .RV .RV C hOuter .LV (fun x => .Evalof x ty)
            (.ctx_rvalof .LV (fun x => x) ty (.ctx_top .LV))
        obtain ⟨b, ofs, bf, hl, hsafe₁⟩ :=
          simple_can_eval_lval ge f k e m l C₁ hside.1 hC₁ hsafe
        have hp := safe_inv ge e .RV C f
          (.Evalof (.Eloc b ofs bf (typeof l)) ty) k m hsafe₁ hOuter
        dsimp only [invert_expr_prop] at hp
        obtain ⟨hty, t, v, hderef⟩ := hp
        subst ty
        exact ⟨t, .ExprState f (C (.Eval v (typeof l))) k e m,
          .step_rvalof_volatile f C l (typeof l) k e m b ofs bf t v
            hleft hl hderef rfl hside.2⟩
    | Ederef => exact hside.elim
    | Eaddrof => exact hside.elim
    | Eunop => exact hside.elim
    | Ebinop => exact hside.elim
    | Ecast => exact hside.elim
    | Eseqand r₁ r₂ ty =>
        dsimp only [simple_side_effect] at hside
        let C₁ : expr → expr := fun x => C (.Eseqand x r₂ ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .RV .RV C hOuter .RV
            (fun x => .Eseqand x r₂ ty)
            (.ctx_seqand .RV (fun x => x) r₂ ty (.ctx_top .RV))
        obtain ⟨v, hr, hsafe₁⟩ :=
          simple_can_eval_rval ge f k e m r₁ C₁ hside hC₁ hsafe
        have hp := safe_inv ge e .RV C f
          (.Eseqand (.Eval v (typeof r₁)) r₂ ty) k m hsafe₁ hOuter
        dsimp only [invert_expr_prop] at hp
        obtain ⟨b, hbool⟩ := hp
        cases b with
        | false => exact ⟨E0, .ExprState f (C (.Eval (.Vint I32.zero) ty)) k e m,
            .step_seqand_false f C r₁ r₂ ty k e m v hleft hr hbool⟩
        | true => exact ⟨E0, .ExprState f (C (.Eparen r₂ type_bool ty)) k e m,
            .step_seqand_true f C r₁ r₂ ty k e m v hleft hr hbool⟩
    | Eseqor r₁ r₂ ty =>
        dsimp only [simple_side_effect] at hside
        let C₁ : expr → expr := fun x => C (.Eseqor x r₂ ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .RV .RV C hOuter .RV
            (fun x => .Eseqor x r₂ ty)
            (.ctx_seqor .RV (fun x => x) r₂ ty (.ctx_top .RV))
        obtain ⟨v, hr, hsafe₁⟩ :=
          simple_can_eval_rval ge f k e m r₁ C₁ hside hC₁ hsafe
        have hp := safe_inv ge e .RV C f
          (.Eseqor (.Eval v (typeof r₁)) r₂ ty) k m hsafe₁ hOuter
        dsimp only [invert_expr_prop] at hp
        obtain ⟨b, hbool⟩ := hp
        cases b with
        | false => exact ⟨E0, .ExprState f (C (.Eparen r₂ type_bool ty)) k e m,
            .step_seqor_false f C r₁ r₂ ty k e m v hleft hr hbool⟩
        | true => exact ⟨E0, .ExprState f (C (.Eval (.Vint I32.one) ty)) k e m,
            .step_seqor_true f C r₁ r₂ ty k e m v hleft hr hbool⟩
    | Econdition r₁ r₂ r₃ ty =>
        dsimp only [simple_side_effect] at hside
        let C₁ : expr → expr := fun x => C (.Econdition x r₂ r₃ ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .RV .RV C hOuter .RV
            (fun x => .Econdition x r₂ r₃ ty)
            (.ctx_condition .RV (fun x => x) r₂ r₃ ty (.ctx_top .RV))
        obtain ⟨v, hr, hsafe₁⟩ :=
          simple_can_eval_rval ge f k e m r₁ C₁ hside hC₁ hsafe
        have hp := safe_inv ge e .RV C f
          (.Econdition (.Eval v (typeof r₁)) r₂ r₃ ty) k m hsafe₁ hOuter
        dsimp only [invert_expr_prop] at hp
        obtain ⟨b, hbool⟩ := hp
        exact ⟨E0, .ExprState f
          (C (.Eparen (if b then r₂ else r₃) ty ty)) k e m,
          .step_condition f C r₁ r₂ r₃ ty k e m v b hleft hr hbool⟩
    | Esizeof => exact hside.elim
    | Ealignof => exact hside.elim
    | Eassign l r ty =>
        dsimp only [simple_side_effect] at hside
        let C₁ : expr → expr := fun x => C (.Eassign x r ty)
        have hC₁ : context .LV .RV C₁ :=
          context_compose .RV .RV C hOuter .LV (fun x => .Eassign x r ty)
            (.ctx_assign_left .LV (fun x => x) r ty (.ctx_top .LV))
        obtain ⟨b, ofs, bf, hl, hsafe₁⟩ :=
          simple_can_eval_lval ge f k e m l C₁ hside.1 hC₁ hsafe
        let C₂ : expr → expr := fun x => C
          (.Eassign (.Eloc b ofs bf (typeof l)) x ty)
        have hC₂ : context .RV .RV C₂ :=
          context_compose .RV .RV C hOuter .RV
            (fun x => .Eassign (.Eloc b ofs bf (typeof l)) x ty)
            (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf (typeof l))
              ty (.ctx_top .RV))
        obtain ⟨v, hr, hsafe₂⟩ :=
          simple_can_eval_rval ge f k e m r C₂ hside.2 hC₂ hsafe₁
        have hp := safe_inv ge e .RV C f
          (.Eassign (.Eloc b ofs bf (typeof l)) (.Eval v (typeof r)) ty)
          k m hsafe₂ hOuter
        dsimp only [invert_expr_prop] at hp
        obtain ⟨v₁, m', v', t, hty, hcast, hassign⟩ := hp
        subst ty
        exact ⟨t, .ExprState f (C (.Eval v' (typeof l))) k e m',
          .step_assign f C l r (typeof l) k e m b ofs bf v v₁ t m' v'
            hleft hl hr hcast hassign rfl⟩
    | Eassignop op l r tyres ty =>
        dsimp only [simple_side_effect] at hside
        let C₁ : expr → expr := fun x => C (.Eassignop op x r tyres ty)
        have hC₁ : context .LV .RV C₁ :=
          context_compose .RV .RV C hOuter .LV
            (fun x => .Eassignop op x r tyres ty)
            (.ctx_assignop_left .LV (fun x => x) op r tyres ty (.ctx_top .LV))
        obtain ⟨b, ofs, bf, hl, hsafe₁⟩ :=
          simple_can_eval_lval ge f k e m l C₁ hside.1 hC₁ hsafe
        let C₂ : expr → expr := fun x => C
          (.Eassignop op (.Eloc b ofs bf (typeof l)) x tyres ty)
        have hC₂ : context .RV .RV C₂ :=
          context_compose .RV .RV C hOuter .RV
            (fun x => .Eassignop op (.Eloc b ofs bf (typeof l)) x tyres ty)
            (.ctx_assignop_right .RV (fun x => x) op (.Eloc b ofs bf (typeof l))
              tyres ty (.ctx_top .RV))
        obtain ⟨v₂, hr, hsafe₂⟩ :=
          simple_can_eval_rval ge f k e m r C₂ hside.2 hC₂ hsafe₁
        have hp := safe_inv ge e .RV C f
          (.Eassignop op (.Eloc b ofs bf (typeof l))
            (.Eval v₂ (typeof r)) tyres ty) k m hsafe₂ hOuter
        dsimp only [invert_expr_prop] at hp
        obtain ⟨t₁, v₁, hty, hderef⟩ := hp
        subst ty
        cases hb : sem_binary_operation ge op v₁ (typeof l) v₂ (typeof r) m with
        | none =>
            exact ⟨t₁, .Stuckstate,
              .step_assignop_stuck f C op l r tyres (typeof l) k e m b ofs bf
                v₁ v₂ t₁ hleft hl hderef hr (by simp only [hb]) rfl⟩
        | some v₃ =>
            cases hc : sem_cast v₃ tyres (typeof l) m with
            | none =>
                exact ⟨t₁, .Stuckstate,
                  .step_assignop_stuck f C op l r tyres (typeof l) k e m b ofs bf
                    v₁ v₂ t₁ hleft hl hderef hr
                    (by simp only [hb, hc]) rfl⟩
            | some v₄ =>
                cases StrategyDecisions.assignLoc (ge := ge)
                    (typeof l) m b ofs bf v₄ with
                | isTrue hex =>
                    obtain ⟨t₂, m', v', hassign⟩ := hex
                    exact ⟨t₁ ** t₂, .ExprState f
                      (C (.Eval v' (typeof l))) k e m',
                      .step_assignop f C op l r tyres (typeof l) k e m b ofs bf
                        v₁ v₂ v₃ v₄ t₁ t₂ m' v' (t₁ ** t₂)
                        hleft hl hderef hr hb hc hassign rfl rfl⟩
                | isFalse hn =>
                    have hno : ∀ t₂ m' v',
                        ¬ assign_loc ge (typeof l) m b ofs bf v₄ t₂ m' v' := by
                      intro t₂ m' v' ha
                      exact hn ⟨t₂, m', v', ha⟩
                    exact ⟨t₁, .Stuckstate,
                      .step_assignop_stuck f C op l r tyres (typeof l) k e m
                        b ofs bf v₁ v₂ t₁ hleft hl hderef hr
                        (by simp only [hb, hc]; exact hno) rfl⟩
    | Epostincr id l ty =>
        dsimp only [simple_side_effect] at hside
        let C₁ : expr → expr := fun x => C (.Epostincr id x ty)
        have hC₁ : context .LV .RV C₁ :=
          context_compose .RV .RV C hOuter .LV (fun x => .Epostincr id x ty)
            (.ctx_postincr .LV (fun x => x) id ty (.ctx_top .LV))
        obtain ⟨b, ofs, bf, hl, hsafe₁⟩ :=
          simple_can_eval_lval ge f k e m l C₁ hside hC₁ hsafe
        have hp := safe_inv ge e .RV C f
          (.Epostincr id (.Eloc b ofs bf (typeof l)) ty) k m hsafe₁ hOuter
        dsimp only [invert_expr_prop] at hp
        obtain ⟨t₁, v₁, hty, hderef⟩ := hp
        subst ty
        cases hi : sem_incrdecr ge id v₁ (typeof l) m with
        | none =>
            exact ⟨t₁, .Stuckstate,
              .step_postincr_stuck f C id l (typeof l) k e m b ofs bf v₁ t₁
                hleft hl hderef (by simp only [hi]) rfl⟩
        | some v₂ =>
            cases hc : sem_cast v₂ (incrdecr_type (typeof l)) (typeof l) m with
            | none =>
                exact ⟨t₁, .Stuckstate,
                  .step_postincr_stuck f C id l (typeof l) k e m b ofs bf v₁ t₁
                    hleft hl hderef (by simp only [hi, hc]) rfl⟩
            | some v₃ =>
                cases StrategyDecisions.assignLoc (ge := ge)
                    (typeof l) m b ofs bf v₃ with
                | isTrue hex =>
                    obtain ⟨t₂, m', v', hassign⟩ := hex
                    exact ⟨t₁ ** t₂, .ExprState f
                      (C (.Eval v₁ (typeof l))) k e m',
                      .step_postincr f C id l (typeof l) k e m b ofs bf
                        v₁ v₂ v₃ t₁ t₂ m' v' (t₁ ** t₂)
                        hleft hl hderef hi hc hassign rfl rfl⟩
                | isFalse hn =>
                    have hno : ∀ t₂ m' v',
                        ¬ assign_loc ge (typeof l) m b ofs bf v₃ t₂ m' v' := by
                      intro t₂ m' v' ha
                      exact hn ⟨t₂, m', v', ha⟩
                    exact ⟨t₁, .Stuckstate,
                      .step_postincr_stuck f C id l (typeof l) k e m b ofs bf
                        v₁ t₁ hleft hl hderef
                        (by simp only [hi, hc]; exact hno) rfl⟩
    | Ecomma r₁ r₂ ty =>
        dsimp only [simple_side_effect] at hside
        let C₁ : expr → expr := fun x => C (.Ecomma x r₂ ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .RV .RV C hOuter .RV (fun x => .Ecomma x r₂ ty)
            (.ctx_comma .RV (fun x => x) r₂ ty (.ctx_top .RV))
        obtain ⟨v, hr, hsafe₁⟩ :=
          simple_can_eval_rval ge f k e m r₁ C₁ hside hC₁ hsafe
        have hp := safe_inv ge e .RV C f
          (.Ecomma (.Eval v (typeof r₁)) r₂ ty) k m hsafe₁ hOuter
        dsimp only [invert_expr_prop] at hp
        exact ⟨E0, .ExprState f (C r₂) k e m,
          .step_comma f C r₁ r₂ ty k e m v hleft hr hp.symm⟩
    | Ecall r rl ty =>
        dsimp only [simple_side_effect] at hside
        let C₁ : expr → expr := fun x => C (.Ecall x rl ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .RV .RV C hOuter .RV (fun x => .Ecall x rl ty)
            (.ctx_call_left .RV (fun x => x) rl ty (.ctx_top .RV))
        obtain ⟨vf, hr, hsafe₁⟩ :=
          simple_can_eval_rval ge f k e m r C₁ hside.1 hC₁ hsafe
        let CL : exprlist → expr := fun x => C (.Ecall (.Eval vf (typeof r)) x ty)
        have hCL : contextlist' CL := .contextlist'_call (.Eval vf (typeof r))
          .Enil ty C hOuter
        obtain ⟨vl, hlist⟩ := simple_list_can_eval ge f k e m rl CL
          hside.2 hCL hsafe₁
        have hsafe₂ := safe_steps ge _ _ hsafe₁
          (eval_simple_list_steps ge f k e m rl vl hlist CL hCL)
        have hp := safe_inv ge e .RV C f
          (.Ecall (.Eval vf (typeof r)) (rval_list vl rl) ty)
          k m hsafe₂ hOuter
        dsimp only [invert_expr_prop] at hp
        obtain ⟨tyargs, tyres, cconv, fd, vargs, hclass, hfind, hargs, htype⟩ :=
          hp (rval_list_all_values vl rl)
        have hevalargs := can_eval_simple_list ge e m rl vl hlist tyargs vargs hargs
        exact ⟨E0, .Callstate fd vargs (.Kcall f e C ty k) m,
          .step_call f C r rl ty k e m tyargs tyres cconv vf vargs fd
            hleft hclass hr hevalargs hfind htype⟩
    | Ebuiltin ef tyargs rl ty =>
        dsimp only [simple_side_effect] at hside
        let CL : exprlist → expr := fun x => C (.Ebuiltin ef tyargs x ty)
        have hCL : contextlist' CL :=
          .contextlist'_builtin ef tyargs .Enil ty C hOuter
        obtain ⟨vl, hlist⟩ := simple_list_can_eval ge f k e m rl CL
          hside hCL hsafe
        have hsafe₁ := safe_steps ge _ _ hsafe
          (eval_simple_list_steps ge f k e m rl vl hlist CL hCL)
        have hp := safe_inv ge e .RV C f
          (.Ebuiltin ef tyargs (rval_list vl rl) ty) k m hsafe₁ hOuter
        dsimp only [invert_expr_prop] at hp
        obtain ⟨vargs, t, vres, m', hargs, hext⟩ :=
          hp (rval_list_all_values vl rl)
        have hevalargs := can_eval_simple_list ge e m rl vl hlist tyargs vargs hargs
        exact ⟨t, .ExprState f (C (.Eval vres ty)) k e m',
          .step_builtin f C ef tyargs rl ty k e m vargs t vres m'
            hleft hevalargs hext⟩
    | Eloc => exact hside.elim
    | Eparen r tycast ty =>
        dsimp only [simple_side_effect] at hside
        let C₁ : expr → expr := fun x => C (.Eparen x tycast ty)
        have hC₁ : context .RV .RV C₁ :=
          context_compose .RV .RV C hOuter .RV
            (fun x => .Eparen x tycast ty)
            (.ctx_paren .RV (fun x => x) tycast ty (.ctx_top .RV))
        obtain ⟨v₁, hr, hsafe₁⟩ :=
          simple_can_eval_rval ge f k e m r C₁ hside hC₁ hsafe
        have hp := safe_inv ge e .RV C f
          (.Eparen (.Eval v₁ (typeof r)) tycast ty) k m hsafe₁ hOuter
        dsimp only [invert_expr_prop] at hp
        obtain ⟨v, hcast⟩ := hp
        exact ⟨E0, .ExprState f (C (.Eval v ty)) k e m,
          .step_paren f C r tycast ty k e m v₁ v hleft hr hcast⟩

theorem step_simulation [ExternalCalls] (ge : Csem.genv)
    (S₁ : state) (t : Trace) (S₂ : state) (h : step ge S₁ t S₂) :
    Smallstep.Plus Csem.step ge S₁ t S₂ := by
  cases h with
  | inl he => exact estep_simulation ge S₁ t S₂ he
  | inr hs => exact Smallstep.plus_one Csem.step (Or.inr hs)

private theorem invert_expr_not_value [ExternalCalls] (ge : Csem.genv)
    (e : env) (a : expr) (m : Mem) : invert_expr_prop ge e a m →
    match a with | .Eval .. => False | _ => True := by
  intro h
  cases a <;> first | exact h.elim | trivial

theorem progress [ExternalCalls] (ge : Csem.genv) [StrategyDecisions ge]
    (S : state) (hsafe : safe ge S) :
    (∃ r, final_state S r) ∨ ∃ t S', step ge S t S' := by
  rcases hsafe S (.refl S) with hfinal | ⟨t, S', hstep⟩
  · exact Or.inl hfinal
  · cases hstep with
    | inr hs => exact Or.inr ⟨t, S', Or.inr hs⟩
    | inl he =>
        cases he with
        | step_lred C f a k e m a' m' hred hctx =>
            have hinv := invert_expr_context_left ge e .LV .RV C hctx a m
              (lred_invert ge e a m a' m' hred)
            have hnv := invert_expr_not_value ge e (C a) m hinv
            obtain ⟨t', S'', hs⟩ := can_estep ge f (C a) k e m hsafe hnv
            exact Or.inr ⟨t', S'', Or.inl hs⟩
        | step_rred C f a k e m t a' m' hred hctx =>
            have hinv := invert_expr_context_left ge e .RV .RV C hctx a m
              (rred_invert ge e a m t a' m' hred)
            have hnv := invert_expr_not_value ge e (C a) m hinv
            obtain ⟨t', S'', hs⟩ := can_estep ge f (C a) k e m hsafe hnv
            exact Or.inr ⟨t', S'', Or.inl hs⟩
        | step_call C f a k e m fd vargs ty hred hctx =>
            have hinv := invert_expr_context_left ge e .RV .RV C hctx a m
              (callred_invert ge e a fd vargs ty m hred)
            have hnv := invert_expr_not_value ge e (C a) m hinv
            obtain ⟨t', S'', hs⟩ := can_estep ge f (C a) k e m hsafe hnv
            exact Or.inr ⟨t', S'', Or.inl hs⟩
        | step_stuck C f a k e m K hctx hunsafe =>
            have hsafe' := safe_steps ge _ _ hsafe
              (Smallstep.star_one Csem.step (Or.inl
                (.step_stuck C f a k e m K hctx hunsafe)))
            rcases hsafe' .Stuckstate (.refl state.Stuckstate) with
              ⟨r, hfin⟩ | ⟨t', S'', hs⟩
            · cases hfin
            · cases hs with
              | inl he => cases he
              | inr hs => cases hs

def semantics [ExternalCalls] (p : program) : Smallstep.Semantics :=
  let ge := Csem.globalenv p
  { State := state
    Genv := Csem.genv
    step := step
    initial_state := Csem.initial_state p
    final_state := Csem.final_state
    globalenv := ge
    symbolenv := Genv.to_senv ge.genv_genv }

/-! ## Receptiveness -/

/-- A transition trace may begin with one event supplied by the outside
world; every event after that first event is an output event. -/
def well_behaved_traces (L : Smallstep.Semantics) : Prop :=
  ∀ s t s', Smallstep.Semantics.Step L s t s' →
    match t with
    | [] => True
    | _ :: tail => output_trace tail

/-- The stronger receptiveness property used for semantics whose individual
transitions may contain an input event followed by output events. -/
structure strongly_receptive (L : Smallstep.Semantics) : Prop where
  ssr_receptive : ∀ s ev₁ t₁ s₁ ev₂,
    Smallstep.Semantics.Step L s (ev₁ :: t₁) s₁ →
    MatchTraces L.symbolenv [ev₁] [ev₂] →
    ∃ s₂ t₂, Smallstep.Semantics.Step L s (ev₂ :: t₂) s₂
  ssr_well_behaved : well_behaved_traces L

private theorem deref_loc_trace (ge : Csem.genv) (ty : Ctypes.type)
    (m : Mem) (b : Block) (ofs : Ptrofs) (bf : bitfield)
    (t : Trace) (v : Val) (h : deref_loc ge ty m b ofs bf t v) :
    match t with
    | [] => True
    | [_] => True
    | _ => False := by
  cases h with
  | deref_loc_volatile _ _ _ _ _ hload => cases hload <;> simp [E0]
  | _ => simp [E0]

private theorem deref_loc_receptive (ge : Csem.genv) (ty : Ctypes.type)
    (m : Mem) (b : Block) (ofs : Ptrofs) (bf : bitfield)
    (ev₁ : Event) (t₁ : Trace) (v : Val) (ev₂ : Event)
    (hderef : deref_loc ge ty m b ofs bf (ev₁ :: t₁) v)
    (hmatch : MatchTraces ge [ev₁] [ev₂]) :
    t₁ = [] ∧ ∃ v', deref_loc ge ty m b ofs bf [ev₂] v' := by
  have htail : t₁ = [] := by
    have ht := deref_loc_trace ge ty m b ofs bf (ev₁ :: t₁) v hderef
    cases t₁ with
    | nil => rfl
    | cons _ tail => cases tail <;> simp_all
  subst t₁
  cases hderef with
  | deref_loc_volatile chunk _ _ hmode hvolatile hload =>
      obtain ⟨v', hload'⟩ := volatile_load_receptive hload hmatch
      exact ⟨rfl, v', .deref_loc_volatile chunk [ev₂] v'
        hmode hvolatile hload'⟩

private theorem assign_loc_trace (ge : Csem.genv) (ty : Ctypes.type)
    (m : Mem) (b : Block) (ofs : Ptrofs) (bf : bitfield) (t : Trace)
    (v : Val) (m' : Mem) (v' : Val)
    (h : assign_loc ge ty m b ofs bf v t m' v') :
    match t with
    | [] => True
    | [ev] => output_event ev
    | _ => False := by
  cases h with
  | assign_loc_volatile _ _ _ _ _ _ hstore =>
      cases hstore <;> simp [E0, output_event]
  | _ => simp [E0]

private theorem assign_loc_receptive (ge : Csem.genv) (ty : Ctypes.type)
    (m : Mem) (b : Block) (ofs : Ptrofs) (bf : bitfield)
    (ev₁ : Event) (t₁ : Trace) (v : Val) (m' : Mem) (v' : Val)
    (ev₂ : Event)
    (hassign : assign_loc ge ty m b ofs bf v (ev₁ :: t₁) m' v')
    (hmatch : MatchTraces ge [ev₁] [ev₂]) :
    ev₁ :: t₁ = [ev₂] := by
  have htail : t₁ = [] := by
    have ht := assign_loc_trace ge ty m b ofs bf (ev₁ :: t₁)
      v m' v' hassign
    cases t₁ with
    | nil => rfl
    | cons _ tail => cases tail <;> simp_all
  subst t₁
  have hout : output_trace [ev₁] := by
    simpa [output_trace] using
      assign_loc_trace ge ty m b ofs bf [ev₁] v m' v' hassign
  exact match_traces_output_determ hmatch hout

private theorem semantics_well_behaved [ExternalCalls] (p : program) :
    well_behaved_traces (semantics p) := by
  intro s t s' hstep
  change step (Csem.globalenv p) s t s' at hstep
  rcases hstep with hestep | hsstep
  · cases hestep with
    | step_rvalof_volatile _ _ _ _ _ _ _ _ _ _ t _ _ _ hderef _ _ =>
        have ht := deref_loc_trace _ _ _ _ _ _ t _ hderef
        cases t with
        | nil => trivial
        | cons _ tail => cases tail <;> simp_all [output_trace]
    | step_assign f C l r ty k e m b ofs bf v v₁ t m' v'
        hctx hl hr hcast hassign htype =>
        have ht := assign_loc_trace _ _ _ _ _ _ t _ _ _ hassign
        cases t with
        | nil => trivial
        | cons _ tail => cases tail <;> simp_all [output_trace]
    | step_assignop f C op l r tyres ty k e m b ofs bf v₁ v₂ v₃ v₄
        t₁ t₂ m' v' t hctx hl hderef hr hbinop hcast hassign htype htrace =>
        subst t
        have hd := deref_loc_trace _ _ _ _ _ _ t₁ _ hderef
        have ha := assign_loc_trace _ _ _ _ _ _ t₂ _ _ _ hassign
        cases t₁ with
        | nil =>
            cases t₂ with
            | nil => trivial
            | cons _ tail => cases tail <;> simp_all [Eapp, output_trace]
        | cons _ tail₁ =>
            cases tail₁ with
            | nil =>
                cases t₂ with
                | nil => simp [Eapp, output_trace]
                | cons _ tail₂ => cases tail₂ <;> simp_all [Eapp, output_trace]
            | cons _ _ => simp_all
    | step_assignop_stuck f C op l r tyres ty k e m b ofs bf v₁ v₂ t
        hctx hl hderef hr hstuck htype =>
        have ht := deref_loc_trace _ _ _ _ _ _ t _ hderef
        cases t with
        | nil => trivial
        | cons _ tail => cases tail <;> simp_all [output_trace]
    | step_postincr f C id l ty k e m b ofs bf v₁ v₂ v₃ t₁ t₂ m' v' t
        hctx hl hderef hincr hcast hassign htype htrace =>
        subst t
        have hd := deref_loc_trace _ _ _ _ _ _ t₁ _ hderef
        have ha := assign_loc_trace _ _ _ _ _ _ t₂ _ _ _ hassign
        cases t₁ with
        | nil =>
            cases t₂ with
            | nil => trivial
            | cons _ tail => cases tail <;> simp_all [Eapp, output_trace]
        | cons _ tail₁ =>
            cases tail₁ with
            | nil =>
                cases t₂ with
                | nil => simp [Eapp, output_trace]
                | cons _ tail₂ => cases tail₂ <;> simp_all [Eapp, output_trace]
            | cons _ _ => simp_all
    | step_postincr_stuck f C id l ty k e m b ofs bf v₁ t
        hctx hl hderef hstuck htype =>
        have ht := deref_loc_trace _ _ _ _ _ _ t _ hderef
        cases t with
        | nil => trivial
        | cons _ tail => cases tail <;> simp_all [output_trace]
    | step_builtin _ _ ef _ _ _ _ _ m vargs t vres m' _ _ hext =>
        have hlen := external_call_trace_length ef _ vargs m t vres m' hext
        cases t with
        | nil => trivial
        | cons _ tail =>
            cases tail with
            | nil => simp [output_trace]
            | cons _ _ => simp_all
    | _ => simp [E0]
  · cases hsstep with
    | step_external_function ef _ _ _ vargs _ m vres t m' hext =>
        have hlen := external_call_trace_length ef _ vargs m t vres m' hext
        cases t with
        | nil => trivial
        | cons _ tail =>
            cases tail with
            | nil => simp [output_trace]
            | cons _ _ => simp_all
    | _ => simp [E0]

theorem semantics_strongly_receptive [ExternalCalls] (p : program)
    [StrategyDecisions (Csem.globalenv p)] :
    strongly_receptive (semantics p) := by
  constructor
  · intro s ev₁ t₁ s₁ ev₂ hstep hmatch
    change step (Csem.globalenv p) s (ev₁ :: t₁) s₁ at hstep
    change ∃ s₂ t₂, step (Csem.globalenv p) s (ev₂ :: t₂) s₂
    rcases hstep with hestep | hsstep
    · cases hestep with
      | step_rvalof_volatile f C l ty k e m b ofs bf _ v
          hctx heval hderef htype hvolatile =>
          obtain ⟨htail, v', hderef'⟩ := deref_loc_receptive
            (Csem.globalenv p) ty m b ofs bf ev₁ t₁ v ev₂ hderef hmatch
          subst t₁
          exact ⟨.ExprState f (C (.Eval v' ty)) k e m, [], Or.inl
            (.step_rvalof_volatile f C l ty k e m b ofs bf [ev₂] v'
              hctx heval hderef' htype hvolatile)⟩
      | step_assign f C l r ty k e m b ofs bf v v₁ _ m' v'
          hctx hl hr hcast hassign htype =>
          have heq := assign_loc_receptive (Csem.globalenv p) (typeof l)
            m b ofs bf ev₁ t₁ v₁ m' v' ev₂ hassign hmatch
          rw [heq] at hassign
          exact ⟨.ExprState f (C (.Eval v' ty)) k e m', [], Or.inl
            (.step_assign f C l r ty k e m b ofs bf v v₁ [ev₂] m' v'
              hctx hl hr hcast hassign htype)⟩
      | step_assignop f C op l r tyres ty k e m b ofs bf v₁ v₂ v₃ v₄
          td ta m' v' _ hctx hl hderef hr hbinop hcast hassign htype htrace =>
          cases td with
          | nil =>
              simp only [Eapp, List.nil_append] at htrace
              rw [← htrace] at hassign
              have heq := assign_loc_receptive (Csem.globalenv p) (typeof l)
                m b ofs bf ev₁ t₁ v₄ m' v' ev₂ hassign hmatch
              rw [heq] at hassign
              exact ⟨.ExprState f (C (.Eval v' ty)) k e m', [], Or.inl
                (.step_assignop f C op l r tyres ty k e m b ofs bf
                  v₁ v₂ v₃ v₄ E0 [ev₂] m' v' [ev₂]
                  hctx hl hderef hr hbinop hcast hassign htype rfl)⟩
          | cons ev₀ tail =>
              have hdshape := deref_loc_trace (Csem.globalenv p) (typeof l)
                m b ofs bf (ev₀ :: tail) v₁ hderef
              cases tail with
              | cons ev rest => cases rest <;> simp_all
              | nil =>
                  have hparts : ev₁ = ev₀ ∧ t₁ = ta := List.cons.inj htrace
                  rw [← hparts.1] at hderef
                  obtain ⟨_, v₁', hderef'⟩ := deref_loc_receptive
                    (Csem.globalenv p) (typeof l) m b ofs bf ev₁ [] v₁ ev₂
                    hderef hmatch
                  cases hb : sem_binary_operation (Csem.globalenv p) op v₁'
                      (typeof l) v₂ (typeof r) m with
                  | none =>
                      exact ⟨.Stuckstate, [], Or.inl
                        (.step_assignop_stuck f C op l r tyres ty k e m b ofs bf
                          v₁' v₂ [ev₂] hctx hl hderef' hr
                          (by simp only [hb]) htype)⟩
                  | some v₃' =>
                      cases hc : sem_cast v₃' tyres (typeof l) m with
                      | none =>
                          exact ⟨.Stuckstate, [], Or.inl
                            (.step_assignop_stuck f C op l r tyres ty k e m
                              b ofs bf v₁' v₂ [ev₂] hctx hl hderef' hr
                              (by simp only [hb, hc]) htype)⟩
                      | some v₄' =>
                          cases StrategyDecisions.assignLoc
                              (ge := Csem.globalenv p) (typeof l) m b ofs bf v₄' with
                          | isTrue hex =>
                              obtain ⟨ta', m'', vr', hassign'⟩ := hex
                              exact ⟨.ExprState f (C (.Eval vr' ty)) k e m'', ta',
                                Or.inl (.step_assignop f C op l r tyres ty k e m
                                  b ofs bf v₁' v₂ v₃' v₄' [ev₂] ta'
                                  m'' vr' (ev₂ :: ta') hctx hl hderef' hr hb hc
                                  hassign' htype rfl)⟩
                          | isFalse hn =>
                              have hno : ∀ ta' m'' vr', ¬ assign_loc
                                  (Csem.globalenv p) (typeof l) m b ofs bf v₄'
                                    ta' m'' vr' := by
                                intro ta' m'' vr' ha
                                exact hn ⟨ta', m'', vr', ha⟩
                              exact ⟨.Stuckstate, [], Or.inl
                                (.step_assignop_stuck f C op l r tyres ty k e m
                                  b ofs bf v₁' v₂ [ev₂] hctx hl hderef' hr
                                  (by simp only [hb, hc]; exact hno) htype)⟩
      | step_assignop_stuck f C op l r tyres ty k e m b ofs bf v₁ v₂ _
          hctx hl hderef hr hstuck htype =>
          obtain ⟨htail, v₁', hderef'⟩ := deref_loc_receptive
            (Csem.globalenv p) (typeof l) m b ofs bf ev₁ t₁ v₁ ev₂
              hderef hmatch
          subst t₁
          cases hb : sem_binary_operation (Csem.globalenv p) op v₁'
              (typeof l) v₂ (typeof r) m with
          | none =>
              exact ⟨.Stuckstate, [], Or.inl
                (.step_assignop_stuck f C op l r tyres ty k e m b ofs bf
                  v₁' v₂ [ev₂] hctx hl hderef' hr (by simp only [hb]) htype)⟩
          | some v₃' =>
              cases hc : sem_cast v₃' tyres (typeof l) m with
              | none =>
                  exact ⟨.Stuckstate, [], Or.inl
                    (.step_assignop_stuck f C op l r tyres ty k e m b ofs bf
                      v₁' v₂ [ev₂] hctx hl hderef' hr
                      (by simp only [hb, hc]) htype)⟩
              | some v₄' =>
                  cases StrategyDecisions.assignLoc (ge := Csem.globalenv p)
                      (typeof l) m b ofs bf v₄' with
                  | isTrue hex =>
                      obtain ⟨ta, m', vr', hassign⟩ := hex
                      exact ⟨.ExprState f (C (.Eval vr' ty)) k e m', ta,
                        Or.inl (.step_assignop f C op l r tyres ty k e m b ofs bf
                          v₁' v₂ v₃' v₄' [ev₂] ta m' vr' (ev₂ :: ta)
                          hctx hl hderef' hr hb hc hassign htype rfl)⟩
                  | isFalse hn =>
                      have hno : ∀ ta m' vr', ¬ assign_loc (Csem.globalenv p)
                          (typeof l) m b ofs bf v₄' ta m' vr' := by
                        intro ta m' vr' ha
                        exact hn ⟨ta, m', vr', ha⟩
                      exact ⟨.Stuckstate, [], Or.inl
                        (.step_assignop_stuck f C op l r tyres ty k e m b ofs bf
                          v₁' v₂ [ev₂] hctx hl hderef' hr
                          (by simp only [hb, hc]; exact hno) htype)⟩
      | step_postincr f C id l ty k e m b ofs bf v₁ v₂ v₃ td ta m' v' _
          hctx hl hderef hincr hcast hassign htype htrace =>
          cases td with
          | nil =>
              simp only [Eapp, List.nil_append] at htrace
              rw [← htrace] at hassign
              have heq := assign_loc_receptive (Csem.globalenv p) ty
                m b ofs bf ev₁ t₁ v₃ m' v' ev₂ hassign hmatch
              rw [heq] at hassign
              exact ⟨.ExprState f (C (.Eval v₁ ty)) k e m', [], Or.inl
                (.step_postincr f C id l ty k e m b ofs bf v₁ v₂ v₃ E0
                  [ev₂] m' v' [ev₂] hctx hl hderef hincr hcast hassign
                  htype rfl)⟩
          | cons ev₀ tail =>
              have hdshape := deref_loc_trace (Csem.globalenv p) ty
                m b ofs bf (ev₀ :: tail) v₁ hderef
              cases tail with
              | cons ev rest => cases rest <;> simp_all
              | nil =>
                  have hparts : ev₁ = ev₀ ∧ t₁ = ta := List.cons.inj htrace
                  rw [← hparts.1] at hderef
                  obtain ⟨_, v₁', hderef'⟩ := deref_loc_receptive
                    (Csem.globalenv p) ty m b ofs bf ev₁ [] v₁ ev₂ hderef hmatch
                  cases hi : sem_incrdecr (Csem.globalenv p) id v₁' ty m with
                  | none =>
                      exact ⟨.Stuckstate, [], Or.inl
                        (.step_postincr_stuck f C id l ty k e m b ofs bf v₁'
                          [ev₂] hctx hl hderef' (by simp only [hi]) htype)⟩
                  | some v₂' =>
                      cases hc : sem_cast v₂' (incrdecr_type ty) ty m with
                      | none =>
                          exact ⟨.Stuckstate, [], Or.inl
                            (.step_postincr_stuck f C id l ty k e m b ofs bf v₁'
                              [ev₂] hctx hl hderef' (by simp only [hi, hc]) htype)⟩
                      | some v₃' =>
                          cases StrategyDecisions.assignLoc (ge := Csem.globalenv p)
                              (typeof l) m b ofs bf v₃' with
                          | isTrue hex =>
                              obtain ⟨ta', m'', vr', hassign'⟩ := hex
                              have hassign'' : assign_loc (Csem.globalenv p) ty m b ofs bf
                                  v₃' ta' m'' vr' := by simpa only [htype] using hassign'
                              exact ⟨.ExprState f (C (.Eval v₁' ty)) k e m'', ta',
                                Or.inl (.step_postincr f C id l ty k e m b ofs bf
                                  v₁' v₂' v₃' [ev₂] ta' m'' vr' (ev₂ :: ta')
                                  hctx hl hderef' hi hc hassign'' htype rfl)⟩
                          | isFalse hn =>
                              have hno : ∀ ta' m'' vr', ¬ assign_loc
                                  (Csem.globalenv p) (typeof l) m b ofs bf v₃'
                                    ta' m'' vr' := by
                                intro ta' m'' vr' ha
                                exact hn ⟨ta', m'', vr', ha⟩
                              exact ⟨.Stuckstate, [], Or.inl
                                (.step_postincr_stuck f C id l ty k e m b ofs bf v₁'
                                  [ev₂] hctx hl hderef'
                                  (by simp only [hi, hc]; exact hno) htype)⟩
      | step_postincr_stuck f C id l ty k e m b ofs bf v₁ _
          hctx hl hderef hstuck htype =>
          obtain ⟨htail, v₁', hderef'⟩ := deref_loc_receptive
            (Csem.globalenv p) ty m b ofs bf ev₁ t₁ v₁ ev₂ hderef hmatch
          subst t₁
          cases hi : sem_incrdecr (Csem.globalenv p) id v₁' ty m with
          | none =>
              exact ⟨.Stuckstate, [], Or.inl
                (.step_postincr_stuck f C id l ty k e m b ofs bf v₁' [ev₂]
                  hctx hl hderef' (by simp only [hi]) htype)⟩
          | some v₂' =>
              cases hc : sem_cast v₂' (incrdecr_type ty) ty m with
              | none =>
                  exact ⟨.Stuckstate, [], Or.inl
                    (.step_postincr_stuck f C id l ty k e m b ofs bf v₁' [ev₂]
                      hctx hl hderef' (by simp only [hi, hc]) htype)⟩
              | some v₃' =>
                  cases StrategyDecisions.assignLoc (ge := Csem.globalenv p)
                      (typeof l) m b ofs bf v₃' with
                  | isTrue hex =>
                      obtain ⟨ta, m', vr', hassign'⟩ := hex
                      have hassign : assign_loc (Csem.globalenv p) ty m b ofs bf
                          v₃' ta m' vr' := by simpa only [htype] using hassign'
                      exact ⟨.ExprState f (C (.Eval v₁' ty)) k e m', ta,
                        Or.inl (.step_postincr f C id l ty k e m b ofs bf
                          v₁' v₂' v₃' [ev₂] ta m' vr' (ev₂ :: ta)
                          hctx hl hderef' hi hc hassign htype rfl)⟩
                  | isFalse hn =>
                      have hno : ∀ ta m' vr', ¬ assign_loc (Csem.globalenv p)
                          (typeof l) m b ofs bf v₃' ta m' vr' := by
                        intro ta m' vr' ha
                        exact hn ⟨ta, m', vr', ha⟩
                      exact ⟨.Stuckstate, [], Or.inl
                        (.step_postincr_stuck f C id l ty k e m b ofs bf v₁'
                          [ev₂] hctx hl hderef'
                          (by simp only [hi, hc]; exact hno) htype)⟩
      | step_builtin f C ef tyargs rargs ty k e m vargs _ vres m'
          hctx hargs hext =>
          have hlen := external_call_trace_length ef _ vargs m
            (ev₁ :: t₁) vres m' hext
          have htail : t₁ = [] := by
            cases t₁ with
            | nil => rfl
            | cons _ tail => cases tail <;> simp_all
          subst t₁
          obtain ⟨vres', m'', hext'⟩ := external_call_receptive ef _ vargs m
            [ev₁] vres m' [ev₂] hext hmatch
          exact ⟨.ExprState f (C (.Eval vres' ty)) k e m'', [], Or.inl
            (.step_builtin f C ef tyargs rargs ty k e m vargs [ev₂] vres' m''
              hctx hargs hext')⟩
    · cases hsstep with
      | step_external_function ef targs tres cc vargs k m vres _ m' hext =>
          have hlen := external_call_trace_length ef _ vargs m
            (ev₁ :: t₁) vres m' hext
          have htail : t₁ = [] := by
            cases t₁ with
            | nil => rfl
            | cons _ tail => cases tail <;> simp_all
          subst t₁
          obtain ⟨vres', m'', hext'⟩ := external_call_receptive ef _ vargs m
            [ev₁] vres m' [ev₂] hext hmatch
          exact ⟨.Returnstate vres' k m'', [], Or.inr
            (.step_external_function ef targs tres cc vargs k m vres'
              [ev₂] m'' hext')⟩
  · exact semantics_well_behaved p

theorem strategy_simulation [ExternalCalls] (p : program)
    [StrategyDecisions (Csem.globalenv p)] :
    Smallstep.BackwardSimulation (Csem.semantics p) (semantics p) := by
  apply Smallstep.backward_simulation_plus
    (L₁ := Csem.semantics p) (L₂ := semantics p)
    (fun _ => rfl) (fun s₁ s₂ => s₁ = s₂)
  · intro s₁ hinit
    exact ⟨s₁, hinit⟩
  · intro s₁ s₂ hinit₁ hinit₂
    exact ⟨s₂, hinit₂, rfl⟩
  · intro s₁ s₂ r hmatch hfinal
    subst s₂
    exact hfinal
  · intro s₁ s₂ hmatch hsafe
    subst s₂
    apply progress (Csem.globalenv p) s₁
    exact hsafe
  · intro s₂ t s₂' hstep s₁ hmatch hsafe
    subst s₁
    exact ⟨s₂', step_simulation (Csem.globalenv p) s₂ t s₂' hstep, rfl⟩

/-! ## Big-step semantics -/

inductive outcome : Type where
  | Out_break
  | Out_continue
  | Out_normal
  | Out_return (result : Option (Val × Ctypes.type))
  deriving DecidableEq

inductive out_normal_or_continue : outcome → Prop where
  | Out_normal_or_continue_N : out_normal_or_continue .Out_normal
  | Out_normal_or_continue_C : out_normal_or_continue .Out_continue

inductive out_break_or_return : outcome → outcome → Prop where
  | Out_break_or_return_B : out_break_or_return .Out_break .Out_normal
  | Out_break_or_return_R (result) :
      out_break_or_return (.Out_return result) (.Out_return result)

def outcome_switch : outcome → outcome
  | .Out_break => .Out_normal
  | other => other

def outcome_result_value (out : outcome) (ty : Ctypes.type)
    (value : Val) (m : Mem) : Prop :=
  match out, ty with
  | .Out_normal, .Tvoid => value = .Vundef
  | .Out_return none, .Tvoid => value = .Vundef
  | .Out_return (some (source, sourceTy)), resultTy =>
      resultTy ≠ .Tvoid ∧ sem_cast source sourceTy resultTy m = some value
  | _, _ => False

mutual
  inductive eval_expression [ExternalCalls] (ge : Csem.genv) :
      env → Mem → expr → Trace → Mem → Val → Prop where
    | eval_expression_intro (e m a t m' a' v)
        (hexpr : eval_expr ge e m .RV a t m' a')
        (hsimple : eval_simple_rvalue ge e m' a' v) :
        eval_expression ge e m a t m' v

  inductive eval_expr [ExternalCalls] (ge : Csem.genv) :
      env → Mem → kind → expr → Trace → Mem → expr → Prop where
    | eval_val (e m v ty) :
        eval_expr ge e m .RV (.Eval v ty) E0 m (.Eval v ty)
    | eval_var (e m x ty) :
        eval_expr ge e m .LV (.Evar x ty) E0 m (.Evar x ty)
    | eval_field (e m a t m' a' f ty)
        (ha : eval_expr ge e m .RV a t m' a') :
        eval_expr ge e m .LV (.Efield a f ty) t m' (.Efield a' f ty)
    | eval_valof (e m a t m' a' ty)
        (hvolatile : type_is_volatile (typeof a) = false)
        (ha : eval_expr ge e m .LV a t m' a') :
        eval_expr ge e m .RV (.Evalof a ty) t m' (.Evalof a' ty)
    | eval_valof_volatile (e m a t₁ m' a' ty b ofs bf t₂ v)
        (hvolatile : type_is_volatile (typeof a) = true)
        (ha : eval_expr ge e m .LV a t₁ m' a')
        (hl : eval_simple_lvalue ge e m' a' b ofs bf)
        (hderef : deref_loc ge (typeof a) m' b ofs bf t₂ v)
        (htype : ty = typeof a) :
        eval_expr ge e m .RV (.Evalof a ty) (t₁ ** t₂) m' (.Eval v ty)
    | eval_deref (e m a t m' a' ty)
        (ha : eval_expr ge e m .RV a t m' a') :
        eval_expr ge e m .LV (.Ederef a ty) t m' (.Ederef a' ty)
    | eval_addrof (e m a t m' a' ty)
        (ha : eval_expr ge e m .LV a t m' a') :
        eval_expr ge e m .RV (.Eaddrof a ty) t m' (.Eaddrof a' ty)
    | eval_unop (e m a t m' a' op ty)
        (ha : eval_expr ge e m .RV a t m' a') :
        eval_expr ge e m .RV (.Eunop op a ty) t m' (.Eunop op a' ty)
    | eval_binop (e m a₁ t₁ m' a₁' a₂ t₂ m'' a₂' op ty)
        (hleft : eval_expr ge e m .RV a₁ t₁ m' a₁')
        (hright : eval_expr ge e m' .RV a₂ t₂ m'' a₂') :
        eval_expr ge e m .RV (.Ebinop op a₁ a₂ ty) (t₁ ** t₂) m''
          (.Ebinop op a₁' a₂' ty)
    | eval_cast (e m a t m' a' ty)
        (ha : eval_expr ge e m .RV a t m' a') :
        eval_expr ge e m .RV (.Ecast a ty) t m' (.Ecast a' ty)
    | eval_seqand_true (e m a₁ a₂ ty t₁ m' a₁' v₁ t₂ m'' a₂' v₂ v)
        (hleft : eval_expr ge e m .RV a₁ t₁ m' a₁')
        (hleftSimple : eval_simple_rvalue ge e m' a₁' v₁)
        (hbool : bool_val v₁ (typeof a₁) m' = some true)
        (hright : eval_expr ge e m' .RV a₂ t₂ m'' a₂')
        (hrightSimple : eval_simple_rvalue ge e m'' a₂' v₂)
        (hcast : sem_cast v₂ (typeof a₂) type_bool m'' = some v) :
        eval_expr ge e m .RV (.Eseqand a₁ a₂ ty) (t₁ ** t₂) m''
          (.Eval v ty)
    | eval_seqand_false (e m a₁ a₂ ty t₁ m' a₁' v₁)
        (hleft : eval_expr ge e m .RV a₁ t₁ m' a₁')
        (hsimple : eval_simple_rvalue ge e m' a₁' v₁)
        (hbool : bool_val v₁ (typeof a₁) m' = some false) :
        eval_expr ge e m .RV (.Eseqand a₁ a₂ ty) t₁ m'
          (.Eval (.Vint I32.zero) ty)
    | eval_seqor_false (e m a₁ a₂ ty t₁ m' a₁' v₁ t₂ m'' a₂' v₂ v)
        (hleft : eval_expr ge e m .RV a₁ t₁ m' a₁')
        (hleftSimple : eval_simple_rvalue ge e m' a₁' v₁)
        (hbool : bool_val v₁ (typeof a₁) m' = some false)
        (hright : eval_expr ge e m' .RV a₂ t₂ m'' a₂')
        (hrightSimple : eval_simple_rvalue ge e m'' a₂' v₂)
        (hcast : sem_cast v₂ (typeof a₂) type_bool m'' = some v) :
        eval_expr ge e m .RV (.Eseqor a₁ a₂ ty) (t₁ ** t₂) m''
          (.Eval v ty)
    | eval_seqor_true (e m a₁ a₂ ty t₁ m' a₁' v₁)
        (hleft : eval_expr ge e m .RV a₁ t₁ m' a₁')
        (hsimple : eval_simple_rvalue ge e m' a₁' v₁)
        (hbool : bool_val v₁ (typeof a₁) m' = some true) :
        eval_expr ge e m .RV (.Eseqor a₁ a₂ ty) t₁ m'
          (.Eval (.Vint I32.one) ty)
    | eval_condition (e m a₁ a₂ a₃ ty t₁ m' a₁' v₁ t₂ m'' a' v' b v)
        (hcond : eval_expr ge e m .RV a₁ t₁ m' a₁')
        (hcondSimple : eval_simple_rvalue ge e m' a₁' v₁)
        (hbool : bool_val v₁ (typeof a₁) m' = some b)
        (hbranch : eval_expr ge e m' .RV (if b then a₂ else a₃) t₂ m'' a')
        (hbranchSimple : eval_simple_rvalue ge e m'' a' v')
        (hcast : sem_cast v' (typeof (if b then a₂ else a₃)) ty m'' = some v) :
        eval_expr ge e m .RV (.Econdition a₁ a₂ a₃ ty) (t₁ ** t₂) m''
          (.Eval v ty)
    | eval_sizeof (e m ty' ty) :
        eval_expr ge e m .RV (.Esizeof ty' ty) E0 m (.Esizeof ty' ty)
    | eval_alignof (e m ty' ty) :
        eval_expr ge e m .RV (.Ealignof ty' ty) E0 m (.Ealignof ty' ty)
    | eval_assign (e m l r ty t₁ m₁ l' t₂ m₂ r' b ofs bf v v₁ v' t₃ m₃)
        (hleft : eval_expr ge e m .LV l t₁ m₁ l')
        (hright : eval_expr ge e m₁ .RV r t₂ m₂ r')
        (hleftSimple : eval_simple_lvalue ge e m₂ l' b ofs bf)
        (hrightSimple : eval_simple_rvalue ge e m₂ r' v)
        (hcast : sem_cast v (typeof r) (typeof l) m₂ = some v₁)
        (hassign : assign_loc ge (typeof l) m₂ b ofs bf v₁ t₃ m₃ v')
        (htype : ty = typeof l) :
        eval_expr ge e m .RV (.Eassign l r ty) (t₁ ** t₂ ** t₃) m₃
          (.Eval v' ty)
    | eval_assignop (e m op l r tyres ty t₁ m₁ l' t₂ m₂ r' b ofs bf
        v₁ v₂ v₃ v₄ v' t₃ t₄ m₃)
        (hleft : eval_expr ge e m .LV l t₁ m₁ l')
        (hright : eval_expr ge e m₁ .RV r t₂ m₂ r')
        (hleftSimple : eval_simple_lvalue ge e m₂ l' b ofs bf)
        (hderef : deref_loc ge (typeof l) m₂ b ofs bf t₃ v₁)
        (hrightSimple : eval_simple_rvalue ge e m₂ r' v₂)
        (hbinop : sem_binary_operation ge op v₁ (typeof l) v₂
          (typeof r) m₂ = some v₃)
        (hcast : sem_cast v₃ tyres (typeof l) m₂ = some v₄)
        (hassign : assign_loc ge (typeof l) m₂ b ofs bf v₄ t₄ m₃ v')
        (htype : ty = typeof l) :
        eval_expr ge e m .RV (.Eassignop op l r tyres ty)
          (t₁ ** t₂ ** t₃ ** t₄) m₃ (.Eval v' ty)
    | eval_postincr (e m id l ty t₁ m₁ l' b ofs bf v₁ v₂ v₃ v' m₂ t₂ t₃)
        (hleft : eval_expr ge e m .LV l t₁ m₁ l')
        (hleftSimple : eval_simple_lvalue ge e m₁ l' b ofs bf)
        (hderef : deref_loc ge ty m₁ b ofs bf t₂ v₁)
        (hincr : sem_incrdecr ge id v₁ ty m₁ = some v₂)
        (hcast : sem_cast v₂ (incrdecr_type ty) ty m₁ = some v₃)
        (hassign : assign_loc ge ty m₁ b ofs bf v₃ t₃ m₂ v')
        (htype : ty = typeof l) :
        eval_expr ge e m .RV (.Epostincr id l ty) (t₁ ** t₂ ** t₃) m₂
          (.Eval v₁ ty)
    | eval_comma (e m r₁ r₂ ty t₁ m₁ r₁' v₁ t₂ m₂ r₂')
        (hleft : eval_expr ge e m .RV r₁ t₁ m₁ r₁')
        (hleftSimple : eval_simple_rvalue ge e m₁ r₁' v₁)
        (hright : eval_expr ge e m₁ .RV r₂ t₂ m₂ r₂')
        (htype : ty = typeof r₂) :
        eval_expr ge e m .RV (.Ecomma r₁ r₂ ty) (t₁ ** t₂) m₂ r₂'
    | eval_call (e m rf rargs ty t₁ m₁ rf' t₂ m₂ rargs' vf vargs
        targs tres cconv fd t₃ m₃ vres)
        (hfn : eval_expr ge e m .RV rf t₁ m₁ rf')
        (hargs : eval_exprlist ge e m₁ rargs t₂ m₂ rargs')
        (hfnSimple : eval_simple_rvalue ge e m₂ rf' vf)
        (hargsSimple : eval_simple_list ge e m₂ rargs' targs vargs)
        (hclass : classify_fun (typeof rf) = .fun_case_f targs tres cconv)
        (hfind : Genv.find_funct ge.genv_genv vf = some fd)
        (htype : type_of_fundef fd = .Tfunction targs tres cconv)
        (hcall : eval_funcall ge m₂ fd vargs t₃ m₃ vres) :
        eval_expr ge e m .RV (.Ecall rf rargs ty) (t₁ ** t₂ ** t₃) m₃
          (.Eval vres ty)

  inductive eval_exprlist [ExternalCalls] (ge : Csem.genv) :
      env → Mem → exprlist → Trace → Mem → exprlist → Prop where
    | eval_nil (e m) : eval_exprlist ge e m .Enil E0 m .Enil
    | eval_cons (e m a₁ al t₁ m₁ a₁' t₂ m₂ al')
        (hhead : eval_expr ge e m .RV a₁ t₁ m₁ a₁')
        (htail : eval_exprlist ge e m₁ al t₂ m₂ al') :
        eval_exprlist ge e m (.Econs a₁ al) (t₁ ** t₂) m₂
          (.Econs a₁' al')

  inductive exec_stmt [ExternalCalls] (ge : Csem.genv) :
      env → Mem → statement → Trace → Mem → outcome → Prop where
    | exec_Sskip (e m) : exec_stmt ge e m .Sskip E0 m .Out_normal
    | exec_Sdo (e m a t m' v)
        (heval : eval_expression ge e m a t m' v) :
        exec_stmt ge e m (.Sdo a) t m' .Out_normal
    | exec_Sseq_1 (e m s₁ s₂ t₁ m₁ t₂ m₂ out)
        (hfirst : exec_stmt ge e m s₁ t₁ m₁ .Out_normal)
        (hsecond : exec_stmt ge e m₁ s₂ t₂ m₂ out) :
        exec_stmt ge e m (.Ssequence s₁ s₂) (t₁ ** t₂) m₂ out
    | exec_Sseq_2 (e m s₁ s₂ t₁ m₁ out)
        (hfirst : exec_stmt ge e m s₁ t₁ m₁ out)
        (hstop : out ≠ .Out_normal) :
        exec_stmt ge e m (.Ssequence s₁ s₂) t₁ m₁ out
    | exec_Sifthenelse (e m a s₁ s₂ t₁ m₁ v₁ t₂ m₂ b out)
        (htest : eval_expression ge e m a t₁ m₁ v₁)
        (hbool : bool_val v₁ (typeof a) m₁ = some b)
        (hbranch : exec_stmt ge e m₁ (if b then s₁ else s₂) t₂ m₂ out) :
        exec_stmt ge e m (.Sifthenelse a s₁ s₂) (t₁ ** t₂) m₂ out
    | exec_Sreturn_none (e m) :
        exec_stmt ge e m (.Sreturn none) E0 m (.Out_return none)
    | exec_Sreturn_some (e m a t m' v)
        (heval : eval_expression ge e m a t m' v) :
        exec_stmt ge e m (.Sreturn (some a)) t m'
          (.Out_return (some (v, typeof a)))
    | exec_Sbreak (e m) : exec_stmt ge e m .Sbreak E0 m .Out_break
    | exec_Scontinue (e m) : exec_stmt ge e m .Scontinue E0 m .Out_continue
    | exec_Swhile_false (e m a s t m' v)
        (htest : eval_expression ge e m a t m' v)
        (hbool : bool_val v (typeof a) m' = some false) :
        exec_stmt ge e m (.Swhile a s) t m' .Out_normal
    | exec_Swhile_stop (e m a s t₁ m₁ v t₂ m₂ out' out)
        (htest : eval_expression ge e m a t₁ m₁ v)
        (hbool : bool_val v (typeof a) m₁ = some true)
        (hbody : exec_stmt ge e m₁ s t₂ m₂ out')
        (hout : out_break_or_return out' out) :
        exec_stmt ge e m (.Swhile a s) (t₁ ** t₂) m₂ out
    | exec_Swhile_loop (e m a s t₁ m₁ v t₂ m₂ out₁ t₃ m₃ out)
        (htest : eval_expression ge e m a t₁ m₁ v)
        (hbool : bool_val v (typeof a) m₁ = some true)
        (hbody : exec_stmt ge e m₁ s t₂ m₂ out₁)
        (hcontinue : out_normal_or_continue out₁)
        (hloop : exec_stmt ge e m₂ (.Swhile a s) t₃ m₃ out) :
        exec_stmt ge e m (.Swhile a s) (t₁ ** t₂ ** t₃) m₃ out
    | exec_Sdowhile_false (e m s a t₁ m₁ out₁ t₂ m₂ v)
        (hbody : exec_stmt ge e m s t₁ m₁ out₁)
        (hcontinue : out_normal_or_continue out₁)
        (htest : eval_expression ge e m₁ a t₂ m₂ v)
        (hbool : bool_val v (typeof a) m₂ = some false) :
        exec_stmt ge e m (.Sdowhile a s) (t₁ ** t₂) m₂ .Out_normal
    | exec_Sdowhile_stop (e m s a t m₁ out₁ out)
        (hbody : exec_stmt ge e m s t m₁ out₁)
        (hout : out_break_or_return out₁ out) :
        exec_stmt ge e m (.Sdowhile a s) t m₁ out
    | exec_Sdowhile_loop (e m s a t₁ m₁ out₁ t₂ m₂ v t₃ m₃ out)
        (hbody : exec_stmt ge e m s t₁ m₁ out₁)
        (hcontinue : out_normal_or_continue out₁)
        (htest : eval_expression ge e m₁ a t₂ m₂ v)
        (hbool : bool_val v (typeof a) m₂ = some true)
        (hloop : exec_stmt ge e m₂ (.Sdowhile a s) t₃ m₃ out) :
        exec_stmt ge e m (.Sdowhile a s) (t₁ ** t₂ ** t₃) m₃ out
    | exec_Sfor_start (e m s a₁ a₂ a₃ out m₁ m₂ t₁ t₂)
        (hinit : exec_stmt ge e m a₁ t₁ m₁ .Out_normal)
        (hloop : exec_stmt ge e m₁ (.Sfor .Sskip a₂ a₃ s) t₂ m₂ out) :
        exec_stmt ge e m (.Sfor a₁ a₂ a₃ s) (t₁ ** t₂) m₂ out
    | exec_Sfor_false (e m s a₂ a₃ t m' v)
        (htest : eval_expression ge e m a₂ t m' v)
        (hbool : bool_val v (typeof a₂) m' = some false) :
        exec_stmt ge e m (.Sfor .Sskip a₂ a₃ s) t m' .Out_normal
    | exec_Sfor_stop (e m s a₂ a₃ t₁ m₁ v t₂ m₂ out₁ out)
        (htest : eval_expression ge e m a₂ t₁ m₁ v)
        (hbool : bool_val v (typeof a₂) m₁ = some true)
        (hbody : exec_stmt ge e m₁ s t₂ m₂ out₁)
        (hout : out_break_or_return out₁ out) :
        exec_stmt ge e m (.Sfor .Sskip a₂ a₃ s) (t₁ ** t₂) m₂ out
    | exec_Sfor_loop (e m s a₂ a₃ t₁ m₁ v t₂ m₂ out₁ t₃ m₃ t₄ m₄ out)
        (htest : eval_expression ge e m a₂ t₁ m₁ v)
        (hbool : bool_val v (typeof a₂) m₁ = some true)
        (hbody : exec_stmt ge e m₁ s t₂ m₂ out₁)
        (hcontinue : out_normal_or_continue out₁)
        (hnext : exec_stmt ge e m₂ a₃ t₃ m₃ .Out_normal)
        (hloop : exec_stmt ge e m₃ (.Sfor .Sskip a₂ a₃ s) t₄ m₄ out) :
        exec_stmt ge e m (.Sfor .Sskip a₂ a₃ s)
          (t₁ ** t₂ ** t₃ ** t₄) m₄ out
    | exec_Sswitch (e m a sl t₁ m₁ v n t₂ m₂ out)
        (hexpr : eval_expression ge e m a t₁ m₁ v)
        (harg : sem_switch_arg v (typeof a) = some n)
        (hbody : exec_stmt ge e m₁
          (seq_of_labeled_statement (select_switch n sl)) t₂ m₂ out) :
        exec_stmt ge e m (.Sswitch a sl) (t₁ ** t₂) m₂
          (outcome_switch out)

  inductive eval_funcall [ExternalCalls] (ge : Csem.genv) :
      Mem → fundef → List Val → Trace → Mem → Val → Prop where
    | eval_funcall_internal (m f vargs t e m₁ m₂ m₃ out vres m₄)
        (hnorepet : ListNorepet (var_names f.fn_params ++ var_names f.fn_vars))
        (halloc : alloc_variables ge empty_env m (f.fn_params ++ f.fn_vars) e m₁)
        (hbind : bind_parameters ge e m₁ f.fn_params vargs m₂)
        (hbody : exec_stmt ge e m₂ f.fn_body t m₃ out)
        (hresult : outcome_result_value out f.fn_return vres m₃)
        (hfree : Mem.free_list m₃ (blocks_of_env ge e) = some m₄) :
        eval_funcall ge m (.Internal f) vargs t m₄ vres
    | eval_funcall_external (m ef targs tres cconv vargs t vres m')
        (hext : external_call ef ge vargs m t vres m') :
        eval_funcall ge m (.External ef targs tres cconv) vargs t m' vres
end

mutual
  coinductive evalinf_expr [ExternalCalls] (_ge : Csem.genv) :
      env → Mem → kind → expr → TraceInf → Prop where
    | evalinf_field (e m a T f ty)
        (ha : evalinf_expr _ge e m .RV a T) :
        evalinf_expr _ge e m .LV (.Efield a f ty) T
    | evalinf_valof (e m a T ty)
        (ha : evalinf_expr _ge e m .LV a T) :
        evalinf_expr _ge e m .RV (.Evalof a ty) T
    | evalinf_deref (e m a T ty)
        (ha : evalinf_expr _ge e m .RV a T) :
        evalinf_expr _ge e m .LV (.Ederef a ty) T
    | evalinf_addrof (e m a T ty)
        (ha : evalinf_expr _ge e m .LV a T) :
        evalinf_expr _ge e m .RV (.Eaddrof a ty) T
    | evalinf_unop (e m a T op ty)
        (ha : evalinf_expr _ge e m .RV a T) :
        evalinf_expr _ge e m .RV (.Eunop op a ty) T
    | evalinf_binop_left (e m a₁ T a₂ op ty)
        (hleft : evalinf_expr _ge e m .RV a₁ T) :
        evalinf_expr _ge e m .RV (.Ebinop op a₁ a₂ ty) T
    | evalinf_binop_right (e m a₁ t₁ m' a₁' a₂ T op ty)
        (hleft : eval_expr _ge e m .RV a₁ t₁ m' a₁')
        (hright : evalinf_expr _ge e m' .RV a₂ T) :
        evalinf_expr _ge e m .RV (.Ebinop op a₁ a₂ ty) (t₁ *** T)
    | evalinf_cast (e m a T ty)
        (ha : evalinf_expr _ge e m .RV a T) :
        evalinf_expr _ge e m .RV (.Ecast a ty) T
    | evalinf_seqand (e m a₁ a₂ ty T)
        (hleft : evalinf_expr _ge e m .RV a₁ T) :
        evalinf_expr _ge e m .RV (.Eseqand a₁ a₂ ty) T
    | evalinf_seqand_2 (e m a₁ a₂ ty t₁ m' a₁' v₁ T)
        (hleft : eval_expr _ge e m .RV a₁ t₁ m' a₁')
        (hsimple : eval_simple_rvalue _ge e m' a₁' v₁)
        (hbool : bool_val v₁ (typeof a₁) m' = some true)
        (hright : evalinf_expr _ge e m' .RV a₂ T) :
        evalinf_expr _ge e m .RV (.Eseqand a₁ a₂ ty) (t₁ *** T)
    | evalinf_seqor (e m a₁ a₂ ty T)
        (hleft : evalinf_expr _ge e m .RV a₁ T) :
        evalinf_expr _ge e m .RV (.Eseqor a₁ a₂ ty) T
    | evalinf_seqor_2 (e m a₁ a₂ ty t₁ m' a₁' v₁ T)
        (hleft : eval_expr _ge e m .RV a₁ t₁ m' a₁')
        (hsimple : eval_simple_rvalue _ge e m' a₁' v₁)
        (hbool : bool_val v₁ (typeof a₁) m' = some false)
        (hright : evalinf_expr _ge e m' .RV a₂ T) :
        evalinf_expr _ge e m .RV (.Eseqor a₁ a₂ ty) (t₁ *** T)
    | evalinf_condition (e m a₁ a₂ a₃ ty T)
        (hcond : evalinf_expr _ge e m .RV a₁ T) :
        evalinf_expr _ge e m .RV (.Econdition a₁ a₂ a₃ ty) T
    | evalinf_condition_2 (e m a₁ a₂ a₃ ty t₁ m' a₁' v₁ T b)
        (hcond : eval_expr _ge e m .RV a₁ t₁ m' a₁')
        (hsimple : eval_simple_rvalue _ge e m' a₁' v₁)
        (hbool : bool_val v₁ (typeof a₁) m' = some b)
        (hbranch : evalinf_expr _ge e m' .RV (if b then a₂ else a₃) T) :
        evalinf_expr _ge e m .RV (.Econdition a₁ a₂ a₃ ty) (t₁ *** T)
    | evalinf_assign_left (e m a₁ T a₂ ty)
        (hleft : evalinf_expr _ge e m .LV a₁ T) :
        evalinf_expr _ge e m .RV (.Eassign a₁ a₂ ty) T
    | evalinf_assign_right (e m a₁ t₁ m' a₁' a₂ T ty)
        (hleft : eval_expr _ge e m .LV a₁ t₁ m' a₁')
        (hright : evalinf_expr _ge e m' .RV a₂ T) :
        evalinf_expr _ge e m .RV (.Eassign a₁ a₂ ty) (t₁ *** T)
    | evalinf_assignop_left (e m a₁ T a₂ op tyres ty)
        (hleft : evalinf_expr _ge e m .LV a₁ T) :
        evalinf_expr _ge e m .RV (.Eassignop op a₁ a₂ tyres ty) T
    | evalinf_assignop_right (e m a₁ t₁ m' a₁' a₂ T op tyres ty)
        (hleft : eval_expr _ge e m .LV a₁ t₁ m' a₁')
        (hright : evalinf_expr _ge e m' .RV a₂ T) :
        evalinf_expr _ge e m .RV (.Eassignop op a₁ a₂ tyres ty) (t₁ *** T)
    | evalinf_postincr (e m a T id ty)
        (ha : evalinf_expr _ge e m .LV a T) :
        evalinf_expr _ge e m .RV (.Epostincr id a ty) T
    | evalinf_comma_left (e m a₁ T a₂ ty)
        (hleft : evalinf_expr _ge e m .RV a₁ T) :
        evalinf_expr _ge e m .RV (.Ecomma a₁ a₂ ty) T
    | evalinf_comma_right (e m a₁ t₁ m₁ a₁' v₁ a₂ T ty)
        (hleft : eval_expr _ge e m .RV a₁ t₁ m₁ a₁')
        (hsimple : eval_simple_rvalue _ge e m₁ a₁' v₁)
        (htype : ty = typeof a₂)
        (hright : evalinf_expr _ge e m₁ .RV a₂ T) :
        evalinf_expr _ge e m .RV (.Ecomma a₁ a₂ ty) (t₁ *** T)
    | evalinf_call_left (e m fn T args ty)
        (hfn : evalinf_expr _ge e m .RV fn T) :
        evalinf_expr _ge e m .RV (.Ecall fn args ty) T
    | evalinf_call_right (e m fn t₁ m₁ fn' args T ty)
        (hfn : eval_expr _ge e m .RV fn t₁ m₁ fn')
        (hargs : evalinf_exprlist _ge e m₁ args T) :
        evalinf_expr _ge e m .RV (.Ecall fn args ty) (t₁ *** T)
    | evalinf_call (e m fn args ty t₁ m₁ fn' t₂ m₂ args' vf vargs
        targs tres cconv fd T)
        (hfn : eval_expr _ge e m .RV fn t₁ m₁ fn')
        (hargs : eval_exprlist _ge e m₁ args t₂ m₂ args')
        (hfnSimple : eval_simple_rvalue _ge e m₂ fn' vf)
        (hargsSimple : eval_simple_list _ge e m₂ args' targs vargs)
        (hclass : classify_fun (typeof fn) = .fun_case_f targs tres cconv)
        (hfind : Genv.find_funct _ge.genv_genv vf = some fd)
        (htype : type_of_fundef fd = .Tfunction targs tres cconv)
        (hcall : evalinf_funcall _ge m₂ fd vargs T) :
        evalinf_expr _ge e m .RV (.Ecall fn args ty) (t₁ *** (t₂ *** T))

  coinductive evalinf_exprlist [ExternalCalls] (_ge : Csem.genv) :
      env → Mem → exprlist → TraceInf → Prop where
    | evalinf_cons_left (e m a₁ al T)
        (hhead : evalinf_expr _ge e m .RV a₁ T) :
        evalinf_exprlist _ge e m (.Econs a₁ al) T
    | evalinf_cons_right (e m a₁ al t₁ m₁ a₁' T)
        (hhead : eval_expr _ge e m .RV a₁ t₁ m₁ a₁')
        (htail : evalinf_exprlist _ge e m₁ al T) :
        evalinf_exprlist _ge e m (.Econs a₁ al) (t₁ *** T)

  coinductive execinf_stmt [ExternalCalls] (_ge : Csem.genv) :
      env → Mem → statement → TraceInf → Prop where
    | execinf_Sdo (e m a T)
        (hexpr : evalinf_expr _ge e m .RV a T) :
        execinf_stmt _ge e m (.Sdo a) T
    | execinf_Sseq_1 (e m s₁ s₂ T)
        (hfirst : execinf_stmt _ge e m s₁ T) :
        execinf_stmt _ge e m (.Ssequence s₁ s₂) T
    | execinf_Sseq_2 (e m s₁ s₂ t₁ m₁ T)
        (hfirst : exec_stmt _ge e m s₁ t₁ m₁ .Out_normal)
        (hsecond : execinf_stmt _ge e m₁ s₂ T) :
        execinf_stmt _ge e m (.Ssequence s₁ s₂) (t₁ *** T)
    | execinf_Sifthenelse_test (e m a s₁ s₂ T)
        (htest : evalinf_expr _ge e m .RV a T) :
        execinf_stmt _ge e m (.Sifthenelse a s₁ s₂) T
    | execinf_Sifthenelse (e m a s₁ s₂ t₁ m₁ v₁ T b)
        (htest : eval_expression _ge e m a t₁ m₁ v₁)
        (hbool : bool_val v₁ (typeof a) m₁ = some b)
        (hbranch : execinf_stmt _ge e m₁ (if b then s₁ else s₂) T) :
        execinf_stmt _ge e m (.Sifthenelse a s₁ s₂) (t₁ *** T)
    | execinf_Sreturn_some (e m a T)
        (hexpr : evalinf_expr _ge e m .RV a T) :
        execinf_stmt _ge e m (.Sreturn (some a)) T
    | execinf_Swhile_test (e m a s T)
        (htest : evalinf_expr _ge e m .RV a T) :
        execinf_stmt _ge e m (.Swhile a s) T
    | execinf_Swhile_body (e m a s t₁ m₁ v T)
        (htest : eval_expression _ge e m a t₁ m₁ v)
        (hbool : bool_val v (typeof a) m₁ = some true)
        (hbody : execinf_stmt _ge e m₁ s T) :
        execinf_stmt _ge e m (.Swhile a s) (t₁ *** T)
    | execinf_Swhile_loop (e m a s t₁ m₁ v t₂ m₂ out₁ T)
        (htest : eval_expression _ge e m a t₁ m₁ v)
        (hbool : bool_val v (typeof a) m₁ = some true)
        (hbody : exec_stmt _ge e m₁ s t₂ m₂ out₁)
        (hcontinue : out_normal_or_continue out₁)
        (hloop : execinf_stmt _ge e m₂ (.Swhile a s) T) :
        execinf_stmt _ge e m (.Swhile a s) (t₁ *** (t₂ *** T))
    | execinf_Sdowhile_body (e m s a T)
        (hbody : execinf_stmt _ge e m s T) :
        execinf_stmt _ge e m (.Sdowhile a s) T
    | execinf_Sdowhile_test (e m s a t₁ m₁ out₁ T)
        (hbody : exec_stmt _ge e m s t₁ m₁ out₁)
        (hcontinue : out_normal_or_continue out₁)
        (htest : evalinf_expr _ge e m₁ .RV a T) :
        execinf_stmt _ge e m (.Sdowhile a s) (t₁ *** T)
    | execinf_Sdowhile_loop (e m s a t₁ m₁ out₁ t₂ m₂ v T)
        (hbody : exec_stmt _ge e m s t₁ m₁ out₁)
        (hcontinue : out_normal_or_continue out₁)
        (htest : eval_expression _ge e m₁ a t₂ m₂ v)
        (hbool : bool_val v (typeof a) m₂ = some true)
        (hloop : execinf_stmt _ge e m₂ (.Sdowhile a s) T) :
        execinf_stmt _ge e m (.Sdowhile a s) (t₁ *** (t₂ *** T))
    | execinf_Sfor_start_1 (e m s a₁ a₂ a₃ T)
        (hstart : execinf_stmt _ge e m a₁ T) :
        execinf_stmt _ge e m (.Sfor a₁ a₂ a₃ s) T
    | execinf_Sfor_start_2 (e m s a₁ a₂ a₃ m₁ t₁ T)
        (hstart : exec_stmt _ge e m a₁ t₁ m₁ .Out_normal)
        (hnonskip : a₁ ≠ .Sskip)
        (hloop : execinf_stmt _ge e m₁ (.Sfor .Sskip a₂ a₃ s) T) :
        execinf_stmt _ge e m (.Sfor a₁ a₂ a₃ s) (t₁ *** T)
    | execinf_Sfor_test (e m s a₂ a₃ T)
        (htest : evalinf_expr _ge e m .RV a₂ T) :
        execinf_stmt _ge e m (.Sfor .Sskip a₂ a₃ s) T
    | execinf_Sfor_body (e m s a₂ a₃ t₁ m₁ v T)
        (htest : eval_expression _ge e m a₂ t₁ m₁ v)
        (hbool : bool_val v (typeof a₂) m₁ = some true)
        (hbody : execinf_stmt _ge e m₁ s T) :
        execinf_stmt _ge e m (.Sfor .Sskip a₂ a₃ s) (t₁ *** T)
    | execinf_Sfor_next (e m s a₂ a₃ t₁ m₁ v t₂ m₂ out₁ T)
        (htest : eval_expression _ge e m a₂ t₁ m₁ v)
        (hbool : bool_val v (typeof a₂) m₁ = some true)
        (hbody : exec_stmt _ge e m₁ s t₂ m₂ out₁)
        (hcontinue : out_normal_or_continue out₁)
        (hnext : execinf_stmt _ge e m₂ a₃ T) :
        execinf_stmt _ge e m (.Sfor .Sskip a₂ a₃ s)
          (t₁ *** (t₂ *** T))
    | execinf_Sfor_loop (e m s a₂ a₃ t₁ m₁ v t₂ m₂ out₁ t₃ m₃ T)
        (htest : eval_expression _ge e m a₂ t₁ m₁ v)
        (hbool : bool_val v (typeof a₂) m₁ = some true)
        (hbody : exec_stmt _ge e m₁ s t₂ m₂ out₁)
        (hcontinue : out_normal_or_continue out₁)
        (hnext : exec_stmt _ge e m₂ a₃ t₃ m₃ .Out_normal)
        (hloop : execinf_stmt _ge e m₃ (.Sfor .Sskip a₂ a₃ s) T) :
        execinf_stmt _ge e m (.Sfor .Sskip a₂ a₃ s)
          (t₁ *** (t₂ *** (t₃ *** T)))
    | execinf_Sswitch_expr (e m a sl T)
        (hexpr : evalinf_expr _ge e m .RV a T) :
        execinf_stmt _ge e m (.Sswitch a sl) T
    | execinf_Sswitch_body (e m a sl t₁ m₁ v n T)
        (hexpr : eval_expression _ge e m a t₁ m₁ v)
        (harg : sem_switch_arg v (typeof a) = some n)
        (hbody : execinf_stmt _ge e m₁
          (seq_of_labeled_statement (select_switch n sl)) T) :
        execinf_stmt _ge e m (.Sswitch a sl) (t₁ *** T)

  coinductive evalinf_funcall [ExternalCalls] (_ge : Csem.genv) :
      Mem → fundef → List Val → TraceInf → Prop where
    | evalinf_funcall_internal (m f vargs T e m₁ m₂)
        (hnorepet : ListNorepet (var_names f.fn_params ++ var_names f.fn_vars))
        (halloc : alloc_variables _ge empty_env m
          (f.fn_params ++ f.fn_vars) e m₁)
        (hbind : bind_parameters _ge e m₁ f.fn_params vargs m₂)
        (hbody : execinf_stmt _ge e m₂ f.fn_body T) :
        evalinf_funcall _ge m (.Internal f) vargs T
end

inductive outcome_state_match (e : env) (m : Mem) (f : function) (k : cont) :
    outcome → state → Prop where
  | osm_normal :
      outcome_state_match e m f k .Out_normal (.State f .Sskip k e m)
  | osm_break :
      outcome_state_match e m f k .Out_break (.State f .Sbreak k e m)
  | osm_continue :
      outcome_state_match e m f k .Out_continue (.State f .Scontinue k e m)
  | osm_return_none (k') (hcont : call_cont k' = call_cont k) :
      outcome_state_match e m f k (.Out_return none)
        (.State f (.Sreturn none) k' e m)
  | osm_return_some (v ty k') (hcont : call_cont k' = call_cont k) :
      outcome_state_match e m f k (.Out_return (some (v, ty)))
        (.ExprState f (.Eval v ty) (.Kreturn k') e m)

theorem is_call_cont_call_cont (k : cont) (hcall : is_call_cont k) :
    call_cont k = k := by
  cases k <;> simp_all [is_call_cont, call_cont]

theorem leftcontext_compose (k₂ k₃ : kind) (C₂ : expr → expr)
    (h₂ : leftcontext k₂ k₃ C₂) (k₁ : kind) (C₁ : expr → expr)
    (h₁ : leftcontext k₁ k₂ C₁) :
    leftcontext k₁ k₃ (fun x => C₂ (C₁ x)) := by
  exact @leftcontext.rec k₂
    (fun k₃ C₂ _ => ∀ k₁ C₁, leftcontext k₁ k₂ C₁ →
      leftcontext k₁ k₃ (fun x => C₂ (C₁ x)))
    (fun C₂ _ => ∀ k₁ C₁, leftcontext k₁ k₂ C₁ →
      leftcontextlist k₁ (fun x => C₂ (C₁ x)))
    (fun _ _ h₁ => by simpa using h₁)
    (fun _ ty _ ih k₁ C₁ h₁ => .lctx_deref k₁ _ ty (ih k₁ C₁ h₁))
    (fun _ f ty _ ih k₁ C₁ h₁ => .lctx_field k₁ _ f ty (ih k₁ C₁ h₁))
    (fun _ ty _ ih k₁ C₁ h₁ => .lctx_rvalof k₁ _ ty (ih k₁ C₁ h₁))
    (fun _ ty _ ih k₁ C₁ h₁ => .lctx_addrof k₁ _ ty (ih k₁ C₁ h₁))
    (fun _ op ty _ ih k₁ C₁ h₁ => .lctx_unop k₁ _ op ty (ih k₁ C₁ h₁))
    (fun _ op e₂ ty _ ih k₁ C₁ h₁ =>
      .lctx_binop_left k₁ _ op e₂ ty (ih k₁ C₁ h₁))
    (fun _ op e₁ ty hs _ ih k₁ C₁ h₁ =>
      .lctx_binop_right k₁ _ op e₁ ty hs (ih k₁ C₁ h₁))
    (fun _ ty _ ih k₁ C₁ h₁ => .lctx_cast k₁ _ ty (ih k₁ C₁ h₁))
    (fun _ r₂ ty _ ih k₁ C₁ h₁ => .lctx_seqand k₁ _ r₂ ty (ih k₁ C₁ h₁))
    (fun _ r₂ ty _ ih k₁ C₁ h₁ => .lctx_seqor k₁ _ r₂ ty (ih k₁ C₁ h₁))
    (fun _ r₂ r₃ ty _ ih k₁ C₁ h₁ =>
      .lctx_condition k₁ _ r₂ r₃ ty (ih k₁ C₁ h₁))
    (fun _ e₂ ty _ ih k₁ C₁ h₁ =>
      .lctx_assign_left k₁ _ e₂ ty (ih k₁ C₁ h₁))
    (fun _ e₁ ty hs _ ih k₁ C₁ h₁ =>
      .lctx_assign_right k₁ _ e₁ ty hs (ih k₁ C₁ h₁))
    (fun _ op e₂ tyres ty _ ih k₁ C₁ h₁ =>
      .lctx_assignop_left k₁ _ op e₂ tyres ty (ih k₁ C₁ h₁))
    (fun _ op e₁ tyres ty hs _ ih k₁ C₁ h₁ =>
      .lctx_assignop_right k₁ _ op e₁ tyres ty hs (ih k₁ C₁ h₁))
    (fun _ id ty _ ih k₁ C₁ h₁ =>
      .lctx_postincr k₁ _ id ty (ih k₁ C₁ h₁))
    (fun _ el ty _ ih k₁ C₁ h₁ =>
      .lctx_call_left k₁ _ el ty (ih k₁ C₁ h₁))
    (fun _ e₁ ty hs _ ih k₁ C₁ h₁ =>
      .lctx_call_right k₁ _ e₁ ty hs (ih k₁ C₁ h₁))
    (fun _ ef tyargs ty _ ih k₁ C₁ h₁ =>
      .lctx_builtin k₁ _ ef tyargs ty (ih k₁ C₁ h₁))
    (fun _ e₂ ty _ ih k₁ C₁ h₁ =>
      .lctx_comma k₁ _ e₂ ty (ih k₁ C₁ h₁))
    (fun _ tycast ty _ ih k₁ C₁ h₁ =>
      .lctx_paren k₁ _ tycast ty (ih k₁ C₁ h₁))
    (fun _ el _ ih k₁ C₁ h₁ =>
      .lctx_list_head k₁ _ el (ih k₁ C₁ h₁))
    (fun _ e₁ hs _ ih k₁ C₁ h₁ =>
      .lctx_list_tail k₁ _ e₁ hs (ih k₁ C₁ h₁))
    k₃ C₂ h₂ k₁ C₁ h₁

theorem leftcontextlist_compose (k₂ : kind) (C₂ : expr → exprlist)
    (h₂ : leftcontextlist k₂ C₂) (k₁ : kind) (C₁ : expr → expr)
    (h₁ : leftcontext k₁ k₂ C₁) :
    leftcontextlist k₁ (fun x => C₂ (C₁ x)) := by
  exact @leftcontextlist.rec k₂
    (fun k₃ C₂ _ => ∀ k₁ C₁, leftcontext k₁ k₂ C₁ →
      leftcontext k₁ k₃ (fun x => C₂ (C₁ x)))
    (fun C₂ _ => ∀ k₁ C₁, leftcontext k₁ k₂ C₁ →
      leftcontextlist k₁ (fun x => C₂ (C₁ x)))
    (fun _ _ h₁ => by simpa using h₁)
    (fun _ ty _ ih k₁ C₁ h₁ => .lctx_deref k₁ _ ty (ih k₁ C₁ h₁))
    (fun _ f ty _ ih k₁ C₁ h₁ => .lctx_field k₁ _ f ty (ih k₁ C₁ h₁))
    (fun _ ty _ ih k₁ C₁ h₁ => .lctx_rvalof k₁ _ ty (ih k₁ C₁ h₁))
    (fun _ ty _ ih k₁ C₁ h₁ => .lctx_addrof k₁ _ ty (ih k₁ C₁ h₁))
    (fun _ op ty _ ih k₁ C₁ h₁ => .lctx_unop k₁ _ op ty (ih k₁ C₁ h₁))
    (fun _ op e₂ ty _ ih k₁ C₁ h₁ =>
      .lctx_binop_left k₁ _ op e₂ ty (ih k₁ C₁ h₁))
    (fun _ op e₁ ty hs _ ih k₁ C₁ h₁ =>
      .lctx_binop_right k₁ _ op e₁ ty hs (ih k₁ C₁ h₁))
    (fun _ ty _ ih k₁ C₁ h₁ => .lctx_cast k₁ _ ty (ih k₁ C₁ h₁))
    (fun _ r₂ ty _ ih k₁ C₁ h₁ => .lctx_seqand k₁ _ r₂ ty (ih k₁ C₁ h₁))
    (fun _ r₂ ty _ ih k₁ C₁ h₁ => .lctx_seqor k₁ _ r₂ ty (ih k₁ C₁ h₁))
    (fun _ r₂ r₃ ty _ ih k₁ C₁ h₁ =>
      .lctx_condition k₁ _ r₂ r₃ ty (ih k₁ C₁ h₁))
    (fun _ e₂ ty _ ih k₁ C₁ h₁ =>
      .lctx_assign_left k₁ _ e₂ ty (ih k₁ C₁ h₁))
    (fun _ e₁ ty hs _ ih k₁ C₁ h₁ =>
      .lctx_assign_right k₁ _ e₁ ty hs (ih k₁ C₁ h₁))
    (fun _ op e₂ tyres ty _ ih k₁ C₁ h₁ =>
      .lctx_assignop_left k₁ _ op e₂ tyres ty (ih k₁ C₁ h₁))
    (fun _ op e₁ tyres ty hs _ ih k₁ C₁ h₁ =>
      .lctx_assignop_right k₁ _ op e₁ tyres ty hs (ih k₁ C₁ h₁))
    (fun _ id ty _ ih k₁ C₁ h₁ =>
      .lctx_postincr k₁ _ id ty (ih k₁ C₁ h₁))
    (fun _ el ty _ ih k₁ C₁ h₁ =>
      .lctx_call_left k₁ _ el ty (ih k₁ C₁ h₁))
    (fun _ e₁ ty hs _ ih k₁ C₁ h₁ =>
      .lctx_call_right k₁ _ e₁ ty hs (ih k₁ C₁ h₁))
    (fun _ ef tyargs ty _ ih k₁ C₁ h₁ =>
      .lctx_builtin k₁ _ ef tyargs ty (ih k₁ C₁ h₁))
    (fun _ e₂ ty _ ih k₁ C₁ h₁ =>
      .lctx_comma k₁ _ e₂ ty (ih k₁ C₁ h₁))
    (fun _ tycast ty _ ih k₁ C₁ h₁ =>
      .lctx_paren k₁ _ tycast ty (ih k₁ C₁ h₁))
    (fun _ el _ ih k₁ C₁ h₁ =>
      .lctx_list_head k₁ _ el (ih k₁ C₁ h₁))
    (fun _ e₁ hs _ ih k₁ C₁ h₁ =>
      .lctx_list_tail k₁ _ e₁ hs (ih k₁ C₁ h₁))
    C₂ h₂ k₁ C₁ h₁

theorem exprlist_app_leftcontext (rl₁ rl₂ : exprlist)
    (hsimple : simplelist rl₁ = true) :
    leftcontextlist .RV (fun x => exprlist_app rl₁ (.Econs x rl₂)) := by
  cases rl₁ with
  | Enil => exact .lctx_list_head .RV (fun x => x) rl₂ (.lctx_top .RV)
  | Econs r rl =>
      obtain ⟨hr, hrl⟩ := Bool.and_eq_true_iff.mp hsimple
      exact .lctx_list_tail .RV _ r hr (exprlist_app_leftcontext rl rl₂ hrl)
termination_by rl₁

theorem exprlist_app_simple (rl₁ rl₂ : exprlist) :
    simplelist (exprlist_app rl₁ rl₂) =
      (simplelist rl₁ && simplelist rl₂) := by
  cases rl₁ with
  | Enil => rfl
  | Econs r rl =>
      simp only [exprlist_app, simplelist, exprlist_app_simple rl rl₂,
        Bool.and_assoc]
termination_by rl₁

private theorem star_left_E0 [ExternalCalls] (ge : Csem.genv)
    {s₁ s₂ s₃ : Csem.state} {t : Trace}
    (hstep : Cstrategy.step ge s₁ E0 s₂)
    (hstar : Smallstep.Star Cstrategy.step ge s₂ t s₃) :
    Smallstep.Star Cstrategy.step ge s₁ t s₃ :=
  Smallstep.star_trans Cstrategy.step
    (Smallstep.star_one Cstrategy.step hstep) hstar (E0_left t).symm

private theorem star_right_E0 [ExternalCalls] (ge : Csem.genv)
    {s₁ s₂ s₃ : Csem.state} {t : Trace}
    (hstar : Smallstep.Star Cstrategy.step ge s₁ t s₂)
    (hstep : Cstrategy.step ge s₂ E0 s₃) :
    Smallstep.Star Cstrategy.step ge s₁ t s₃ :=
  Smallstep.star_right Cstrategy.step hstar hstep (E0_right t).symm

private theorem eval_expr_to_steps_core [ExternalCalls]
    (ge : Csem.genv) {e : env} {m : Mem} {K : kind} {a : expr}
    {t : Trace} {m' : Mem} {a' : expr}
    (heval : eval_expr ge e m K a t m' a')
    (C : expr → expr) (f : function) (k : cont)
    (hctx : leftcontext K .RV C) :
    simple a' = true ∧ typeof a' = typeof a ∧
      Smallstep.Star Cstrategy.step ge (.ExprState f (C a) k e m) t
        (.ExprState f (C a') k e m') := by
  revert hctx C f k
  apply eval_expr.rec
    (motive_1 := fun e m a t m' v _ => ∀ f k,
      Smallstep.Star Cstrategy.step ge (.ExprState f a k e m) t
        (.ExprState f (.Eval v (typeof a)) k e m'))
    (motive_2 := fun e m K a t m' a' _ => ∀ C f k,
      leftcontext K .RV C → simple a' = true ∧ typeof a' = typeof a ∧
        Smallstep.Star Cstrategy.step ge (.ExprState f (C a) k e m) t
          (.ExprState f (C a') k e m'))
    (motive_3 := fun e m al t m' al' _ =>
      ∀ a₁ al₂ ty C f k, leftcontext .RV .RV C → simple a₁ = true →
        simplelist al₂ = true → simplelist al' = true ∧
        Smallstep.Star Cstrategy.step ge
          (.ExprState f (C (.Ecall a₁ (exprlist_app al₂ al) ty)) k e m) t
          (.ExprState f (C (.Ecall a₁ (exprlist_app al₂ al') ty)) k e m'))
    (motive_4 := fun e m s t m' out _ => ∀ f k,
      ∃ S, Smallstep.Star Cstrategy.step ge (.State f s k e m) t S ∧
        outcome_state_match e m' f k out S)
    (motive_5 := fun m fd args t m' res _ => ∀ k, is_call_cont k →
      Smallstep.Star Cstrategy.step ge (.Callstate fd args k m) t
        (.Returnstate res k m'))
    (t := heval)
  case eval_expression_intro =>
        intro e m a t m' a' v hexpr hsimple ihexpr f k
        obtain ⟨_, htype, hsteps⟩ := ihexpr (fun x => x) f k
          (.lctx_top .RV)
        cases a' with
        | Eval v' ty =>
            cases hsimple
            simp only [typeof] at htype
            subst ty
            exact hsteps
        | _ =>
            apply Smallstep.star_right Cstrategy.step hsteps
            · exact Or.inl (.step_expr f _ k e m' v (typeof a)
                hsimple True.intro htype.symm)
            · exact (E0_right t).symm
  case eval_val =>
        intro e m v ty C f k hctx
        exact ⟨rfl, rfl, .refl _⟩
  case eval_var =>
        intro e m x ty C f k hctx
        exact ⟨rfl, rfl, .refl _⟩
  case eval_field =>
        intro e m a t m' a' field ty ha iha C f k hctx
        have hinner : leftcontext .RV .LV (fun x => .Efield x field ty) :=
          .lctx_field .RV (fun x => x) field ty (.lctx_top .RV)
        obtain ⟨hsimple, htype, hsteps⟩ := iha
          (fun x => C (.Efield x field ty)) f k
          (leftcontext_compose .LV .RV C hctx .RV _ hinner)
        exact ⟨hsimple, rfl, hsteps⟩
  case eval_valof =>
        intro e m a t m' a' ty hvolatile ha iha C f k hctx
        have hinner : leftcontext .LV .RV (fun x => .Evalof x ty) :=
          .lctx_rvalof .LV (fun x => x) ty (.lctx_top .LV)
        obtain ⟨hsimple, htype, hsteps⟩ := iha
          (fun x => C (.Evalof x ty)) f k
          (leftcontext_compose .RV .RV C hctx .LV _ hinner)
        refine ⟨?_, rfl, hsteps⟩
        simp only [simple, hsimple, htype, hvolatile, Bool.not_false,
          Bool.and_true]
  case eval_valof_volatile =>
        intro e m a t₁ m' a' ty b ofs bf t₂ v hvolatile ha hl hderef htype
          iha C f k hctx
        have hinner : leftcontext .LV .RV (fun x => .Evalof x ty) :=
          .lctx_rvalof .LV (fun x => x) ty (.lctx_top .LV)
        obtain ⟨_, haType, hsteps⟩ := iha
          (fun x => C (.Evalof x ty)) f k
          (leftcontext_compose .RV .RV C hctx .LV _ hinner)
        refine ⟨rfl, rfl, Smallstep.star_right Cstrategy.step hsteps ?_ rfl⟩
        exact Or.inl (.step_rvalof_volatile f C a' ty k e m' b ofs bf t₂ v
          hctx hl (by simpa [htype] using hderef) (htype.trans haType.symm)
          (by simpa [htype] using hvolatile))
  case eval_deref =>
        intro e m a t m' a' ty ha iha C f k hctx
        have hinner : leftcontext .RV .LV (fun x => .Ederef x ty) :=
          .lctx_deref .RV (fun x => x) ty (.lctx_top .RV)
        obtain ⟨hsimple, _, hsteps⟩ := iha
          (fun x => C (.Ederef x ty)) f k
          (leftcontext_compose .LV .RV C hctx .RV _ hinner)
        exact ⟨hsimple, rfl, hsteps⟩
  case eval_addrof =>
        intro e m a t m' a' ty ha iha C f k hctx
        have hinner : leftcontext .LV .RV (fun x => .Eaddrof x ty) :=
          .lctx_addrof .LV (fun x => x) ty (.lctx_top .LV)
        obtain ⟨hsimple, _, hsteps⟩ := iha
          (fun x => C (.Eaddrof x ty)) f k
          (leftcontext_compose .RV .RV C hctx .LV _ hinner)
        exact ⟨hsimple, rfl, hsteps⟩
  case eval_unop =>
        intro e m a t m' a' op ty ha iha C f k hctx
        have hinner : leftcontext .RV .RV (fun x => .Eunop op x ty) :=
          .lctx_unop .RV (fun x => x) op ty (.lctx_top .RV)
        obtain ⟨hsimple, _, hsteps⟩ := iha
          (fun x => C (.Eunop op x ty)) f k
          (leftcontext_compose .RV .RV C hctx .RV _ hinner)
        exact ⟨hsimple, rfl, hsteps⟩
  case eval_binop =>
        intro e m a₁ t₁ m₁ a₁' a₂ t₂ m₂ a₂' op ty hleft hright
          ihleft ihr C f k hctx
        have hleftCtx : leftcontext .RV .RV
            (fun x => .Ebinop op x a₂ ty) :=
          .lctx_binop_left .RV (fun x => x) op a₂ ty (.lctx_top .RV)
        obtain ⟨hsimple₁, _, hsteps₁⟩ := ihleft
          (fun x => C (.Ebinop op x a₂ ty)) f k
          (leftcontext_compose .RV .RV C hctx .RV _ hleftCtx)
        have hrightCtx : leftcontext .RV .RV
            (fun x => .Ebinop op a₁' x ty) :=
          .lctx_binop_right .RV (fun x => x) op a₁' ty hsimple₁
            (.lctx_top .RV)
        obtain ⟨hsimple₂, _, hsteps₂⟩ := ihr
          (fun x => C (.Ebinop op a₁' x ty)) f k
          (leftcontext_compose .RV .RV C hctx .RV _ hrightCtx)
        exact ⟨by simp [simple, hsimple₁, hsimple₂], rfl,
          Smallstep.star_trans Cstrategy.step hsteps₁ hsteps₂ rfl⟩
  case eval_cast =>
        intro e m a t m' a' ty ha iha C f k hctx
        have hinner : leftcontext .RV .RV (fun x => .Ecast x ty) :=
          .lctx_cast .RV (fun x => x) ty (.lctx_top .RV)
        obtain ⟨hsimple, _, hsteps⟩ := iha
          (fun x => C (.Ecast x ty)) f k
          (leftcontext_compose .RV .RV C hctx .RV _ hinner)
        exact ⟨hsimple, rfl, hsteps⟩
  case eval_seqand_true =>
        intro e m a₁ a₂ ty t₁ m₁ a₁' v₁ t₂ m₂ a₂' v₂ v hleft
          hleftSimple hbool hright hrightSimple hcast ihleft ihr C f k hctx
        have hleftCtx : leftcontext .RV .RV
            (fun x => .Eseqand x a₂ ty) :=
          .lctx_seqand .RV (fun x => x) a₂ ty (.lctx_top .RV)
        obtain ⟨_, hleftType, hsteps₁⟩ := ihleft
          (fun x => C (.Eseqand x a₂ ty)) f k
          (leftcontext_compose .RV .RV C hctx .RV _ hleftCtx)
        have hselect : Cstrategy.step ge
            (.ExprState f (C (.Eseqand a₁' a₂ ty)) k e m₁) E0
            (.ExprState f (C (.Eparen a₂ type_bool ty)) k e m₁) :=
          Or.inl (.step_seqand_true f C a₁' a₂ ty k e m₁ v₁
            hctx hleftSimple (by simpa [hleftType] using hbool))
        have hbranchCtx : leftcontext .RV .RV
            (fun x => .Eparen x type_bool ty) :=
          .lctx_paren .RV (fun x => x) type_bool ty (.lctx_top .RV)
        obtain ⟨_, hbranchType, hsteps₂⟩ := ihr
          (fun x => C (.Eparen x type_bool ty)) f k
          (leftcontext_compose .RV .RV C hctx .RV _ hbranchCtx)
        have hpref := Smallstep.star_trans Cstrategy.step
          (star_right_E0 ge hsteps₁ hselect) hsteps₂ rfl
        refine ⟨rfl, rfl, star_right_E0 ge hpref ?_⟩
        exact Or.inl (.step_paren f C a₂' type_bool ty k e m₂ v₂ v
          hctx hrightSimple (by simpa [hbranchType] using hcast))
  case eval_seqand_false =>
        intro e m a₁ a₂ ty t₁ m₁ a₁' v₁ hleft hsimple hbool ihleft C f k
          hctx
        have hleftCtx : leftcontext .RV .RV
            (fun x => .Eseqand x a₂ ty) :=
          .lctx_seqand .RV (fun x => x) a₂ ty (.lctx_top .RV)
        obtain ⟨_, hleftType, hsteps⟩ := ihleft
          (fun x => C (.Eseqand x a₂ ty)) f k
          (leftcontext_compose .RV .RV C hctx .RV _ hleftCtx)
        refine ⟨rfl, rfl, star_right_E0 ge hsteps ?_⟩
        exact Or.inl (.step_seqand_false f C a₁' a₂ ty k e m₁ v₁
          hctx hsimple (by simpa [hleftType] using hbool))
  case eval_seqor_false =>
        intro e m a₁ a₂ ty t₁ m₁ a₁' v₁ t₂ m₂ a₂' v₂ v hleft
          hleftSimple hbool hright hrightSimple hcast ihleft ihr C f k hctx
        have hleftCtx : leftcontext .RV .RV
            (fun x => .Eseqor x a₂ ty) :=
          .lctx_seqor .RV (fun x => x) a₂ ty (.lctx_top .RV)
        obtain ⟨_, hleftType, hsteps₁⟩ := ihleft
          (fun x => C (.Eseqor x a₂ ty)) f k
          (leftcontext_compose .RV .RV C hctx .RV _ hleftCtx)
        have hselect : Cstrategy.step ge
            (.ExprState f (C (.Eseqor a₁' a₂ ty)) k e m₁) E0
            (.ExprState f (C (.Eparen a₂ type_bool ty)) k e m₁) :=
          Or.inl (.step_seqor_false f C a₁' a₂ ty k e m₁ v₁
            hctx hleftSimple (by simpa [hleftType] using hbool))
        have hbranchCtx : leftcontext .RV .RV
            (fun x => .Eparen x type_bool ty) :=
          .lctx_paren .RV (fun x => x) type_bool ty (.lctx_top .RV)
        obtain ⟨_, hbranchType, hsteps₂⟩ := ihr
          (fun x => C (.Eparen x type_bool ty)) f k
          (leftcontext_compose .RV .RV C hctx .RV _ hbranchCtx)
        have hpref := Smallstep.star_trans Cstrategy.step
          (star_right_E0 ge hsteps₁ hselect) hsteps₂ rfl
        refine ⟨rfl, rfl, star_right_E0 ge hpref ?_⟩
        exact Or.inl (.step_paren f C a₂' type_bool ty k e m₂ v₂ v
          hctx hrightSimple (by simpa [hbranchType] using hcast))
  case eval_seqor_true =>
        intro e m a₁ a₂ ty t₁ m₁ a₁' v₁ hleft hsimple hbool ihleft C f k
          hctx
        have hleftCtx : leftcontext .RV .RV
            (fun x => .Eseqor x a₂ ty) :=
          .lctx_seqor .RV (fun x => x) a₂ ty (.lctx_top .RV)
        obtain ⟨_, hleftType, hsteps⟩ := ihleft
          (fun x => C (.Eseqor x a₂ ty)) f k
          (leftcontext_compose .RV .RV C hctx .RV _ hleftCtx)
        refine ⟨rfl, rfl, star_right_E0 ge hsteps ?_⟩
        exact Or.inl (.step_seqor_true f C a₁' a₂ ty k e m₁ v₁
          hctx hsimple (by simpa [hleftType] using hbool))
  case eval_condition =>
        intro e m a₁ a₂ a₃ ty t₁ m₁ a₁' v₁ t₂ m₂ a' v' b v hcond
          hcondSimple hbool hbranch hbranchSimple hcast ihcond ihbranch C f k hctx
        have hcondCtx : leftcontext .RV .RV
            (fun x => .Econdition x a₂ a₃ ty) :=
          .lctx_condition .RV (fun x => x) a₂ a₃ ty (.lctx_top .RV)
        obtain ⟨_, hcondType, hsteps₁⟩ := ihcond
          (fun x => C (.Econdition x a₂ a₃ ty)) f k
          (leftcontext_compose .RV .RV C hctx .RV _ hcondCtx)
        have hselect : Cstrategy.step ge
            (.ExprState f (C (.Econdition a₁' a₂ a₃ ty)) k e m₁) E0
            (.ExprState f (C (.Eparen (if b then a₂ else a₃) ty ty)) k e m₁) :=
          Or.inl (.step_condition f C a₁' a₂ a₃ ty k e m₁ v₁ b
            hctx hcondSimple (by simpa [hcondType] using hbool))
        have hbranchCtx : leftcontext .RV .RV (fun x => .Eparen x ty ty) :=
          .lctx_paren .RV (fun x => x) ty ty (.lctx_top .RV)
        obtain ⟨_, hbranchType, hsteps₂⟩ := ihbranch
          (fun x => C (.Eparen x ty ty)) f k
          (leftcontext_compose .RV .RV C hctx .RV _ hbranchCtx)
        have hpref := Smallstep.star_trans Cstrategy.step
          (star_right_E0 ge hsteps₁ hselect) hsteps₂ rfl
        refine ⟨rfl, rfl, star_right_E0 ge hpref ?_⟩
        exact Or.inl (.step_paren f C a' ty ty k e m₂ v' v hctx
          hbranchSimple (by simpa [hbranchType] using hcast))
  case eval_sizeof =>
        intro e m ty' ty C f k hctx
        exact ⟨rfl, rfl, .refl _⟩
  case eval_alignof =>
        intro e m ty' ty C f k hctx
        exact ⟨rfl, rfl, .refl _⟩
  case eval_assign =>
        intro e m l r ty t₁ m₁ l' t₂ m₂ r' b ofs bf v v₁ v' t₃ m₃ hleft
          hright hleftSimple hrightSimple hcast hassign htype ihleft ihr C f k hctx
        have hleftCtx : leftcontext .LV .RV (fun x => .Eassign x r ty) :=
          .lctx_assign_left .LV (fun x => x) r ty (.lctx_top .LV)
        obtain ⟨hsimpleL, htypeL, hsteps₁⟩ := ihleft
          (fun x => C (.Eassign x r ty)) f k
          (leftcontext_compose .RV .RV C hctx .LV _ hleftCtx)
        have hrightCtx : leftcontext .RV .RV (fun x => .Eassign l' x ty) :=
          .lctx_assign_right .RV (fun x => x) l' ty hsimpleL (.lctx_top .RV)
        obtain ⟨_, htypeR, hsteps₂⟩ := ihr
          (fun x => C (.Eassign l' x ty)) f k
          (leftcontext_compose .RV .RV C hctx .RV _ hrightCtx)
        have hpref := Smallstep.star_trans Cstrategy.step hsteps₁ hsteps₂ rfl
        refine ⟨rfl, rfl, Smallstep.star_right Cstrategy.step
          (t₂ := t₃) (t := t₁ ** t₂ ** t₃) hpref ?_ ?_⟩
        · exact Or.inl (.step_assign f C l' r' ty k e m₂ b ofs bf v v₁ t₃ m₃ v'
              hctx hleftSimple hrightSimple
              (by simpa [htypeL, htypeR] using hcast)
              (by simpa [htypeL] using hassign)
              (by simpa [htypeL] using htype))
        · exact (Eapp_assoc t₁ t₂ t₃).symm
  case eval_assignop =>
        intro e m op l r tyres ty t₁ m₁ l' t₂ m₂ r' b ofs bf v₁ v₂ v₃ v₄ v' t₃ t₄
          m₃ hleft hright hleftSimple hderef hrightSimple hbinop hcast hassign htype
          ihleft ihr C f k hctx
        have hleftCtx : leftcontext .LV .RV
            (fun x => .Eassignop op x r tyres ty) :=
          .lctx_assignop_left .LV (fun x => x) op r tyres ty (.lctx_top .LV)
        obtain ⟨hsimpleL, htypeL, hsteps₁⟩ := ihleft
          (fun x => C (.Eassignop op x r tyres ty)) f k
          (leftcontext_compose .RV .RV C hctx .LV _ hleftCtx)
        have hrightCtx : leftcontext .RV .RV
            (fun x => .Eassignop op l' x tyres ty) :=
          .lctx_assignop_right .RV (fun x => x) op l' tyres ty hsimpleL
            (.lctx_top .RV)
        obtain ⟨_, htypeR, hsteps₂⟩ := ihr
          (fun x => C (.Eassignop op l' x tyres ty)) f k
          (leftcontext_compose .RV .RV C hctx .RV _ hrightCtx)
        have hpref := Smallstep.star_trans Cstrategy.step hsteps₁ hsteps₂ rfl
        refine ⟨rfl, rfl, Smallstep.star_right Cstrategy.step
          (t₂ := t₃ ** t₄) (t := t₁ ** t₂ ** t₃ ** t₄) hpref ?_ ?_⟩
        · exact Or.inl (.step_assignop f C op l' r' tyres ty k e m₂ b ofs bf
              v₁ v₂ v₃ v₄ t₃ t₄ m₃ v' (t₃ ** t₄)
              hctx hleftSimple (by simpa [htypeL] using hderef)
              hrightSimple (by simpa [htypeL, htypeR] using hbinop)
              (by simpa [htypeL] using hcast)
              (by simpa [htypeL] using hassign)
              (by simpa [htypeL] using htype) rfl)
        · simp only [Eapp_assoc]
  case eval_postincr =>
        intro e m id l ty t₁ m₁ l' b ofs bf v₁ v₂ v₃ v' m₂ t₂ t₃ hleft
          hleftSimple hderef hincr hcast hassign htype ihleft C f k hctx
        have hleftCtx : leftcontext .LV .RV (fun x => .Epostincr id x ty) :=
          .lctx_postincr .LV (fun x => x) id ty (.lctx_top .LV)
        obtain ⟨_, htypeL, hsteps⟩ := ihleft
          (fun x => C (.Epostincr id x ty)) f k
          (leftcontext_compose .RV .RV C hctx .LV _ hleftCtx)
        refine ⟨rfl, rfl, Smallstep.star_right Cstrategy.step
          (t₂ := t₂ ** t₃) (t := t₁ ** t₂ ** t₃) hsteps ?_ ?_⟩
        · exact Or.inl (.step_postincr f C id l' ty k e m₁ b ofs bf
              v₁ v₂ v₃ t₂ t₃ m₂ v' (t₂ ** t₃) hctx hleftSimple
              hderef hincr hcast hassign (by simpa [htypeL] using htype) rfl)
        · rfl
  case eval_comma =>
        intro e m r₁ r₂ ty t₁ m₁ r₁' v₁ t₂ m₂ r₂' hleft hleftSimple hright
          htype ihleft ihr C f k hctx
        have hleftCtx : leftcontext .RV .RV (fun x => .Ecomma x r₂ ty) :=
          .lctx_comma .RV (fun x => x) r₂ ty (.lctx_top .RV)
        obtain ⟨_, _, hsteps₁⟩ := ihleft
          (fun x => C (.Ecomma x r₂ ty)) f k
          (leftcontext_compose .RV .RV C hctx .RV _ hleftCtx)
        have hcomma : Cstrategy.step ge
            (.ExprState f (C (.Ecomma r₁' r₂ ty)) k e m₁) E0
            (.ExprState f (C r₂) k e m₁) :=
          Or.inl (.step_comma f C r₁' r₂ ty k e m₁ v₁
            hctx hleftSimple htype)
        obtain ⟨hsimple, htypeR, hsteps₂⟩ := ihr
          C f k hctx
        exact ⟨hsimple, htypeR.trans htype.symm,
          Smallstep.star_trans Cstrategy.step
            (star_right_E0 ge hsteps₁ hcomma) hsteps₂ rfl⟩
  case eval_call =>
        intro e m rf rargs ty t₁ m₁ rf' t₂ m₂ rargs' vf vargs targs tres cconv fd t₃
          m₃ vres hfn hargs hfnSimple hargsSimple hclass hfind htype hcall ihfn ihargs
          ihcall C f k hctx
        have hfnCtx : leftcontext .RV .RV (fun x => .Ecall x rargs ty) :=
          .lctx_call_left .RV (fun x => x) rargs ty (.lctx_top .RV)
        obtain ⟨hsimpleFn, htypeFn, hsteps₁⟩ := ihfn
          (fun x => C (.Ecall x rargs ty)) f k
          (leftcontext_compose .RV .RV C hctx .RV _ hfnCtx)
        obtain ⟨_, hsteps₂⟩ := ihargs rf' .Enil ty C f k
          hctx hsimpleFn rfl
        have henter : Cstrategy.step ge
            (.ExprState f (C (.Ecall rf' rargs' ty)) k e m₂) E0
            (.Callstate fd vargs (.Kcall f e C ty k) m₂) :=
          Or.inl (.step_call f C rf' rargs' ty k e m₂ targs tres cconv vf
            vargs fd hctx (by simpa [htypeFn] using hclass) hfnSimple hargsSimple
            hfind htype)
        have hbody := ihcall (.Kcall f e C ty k)
          (by simp [is_call_cont])
        have hreturn : Cstrategy.step ge
            (.Returnstate vres (.Kcall f e C ty k) m₃) E0
            (.ExprState f (C (.Eval vres ty)) k e m₃) :=
          Or.inr (.step_returnstate vres f e C ty k m₃)
        have h₁₂ := Smallstep.star_trans Cstrategy.step hsteps₁ hsteps₂ rfl
        have h₁₂e := star_right_E0 ge h₁₂ henter
        have h₁₂₃ := Smallstep.star_trans Cstrategy.step
          (t := t₁ ** t₂ ** t₃) h₁₂e hbody
          (Eapp_assoc t₁ t₂ t₃).symm
        exact ⟨rfl, rfl, star_right_E0 ge h₁₂₃ hreturn⟩

  case eval_nil =>
        intro e m a₁ al₂ ty C f k hctx ha₁ hal₂
        exact ⟨rfl, .refl _⟩
  case eval_cons =>
        intro e m head tail t₁ m₁ head' t₂ m₂ tail' hhead htail ihhead ihtail a₁ al₂
          ty C f k hctx ha₁ hal₂
        have hlistCtx : leftcontextlist .RV
            (fun x => exprlist_app al₂ (.Econs x tail)) :=
          exprlist_app_leftcontext al₂ tail hal₂
        have hheadCtx : leftcontext .RV .RV
            (fun x => .Ecall a₁ (exprlist_app al₂ (.Econs x tail)) ty) :=
          .lctx_call_right .RV _ a₁ ty ha₁ hlistCtx
        obtain ⟨hsimpleHead, _, hsteps₁⟩ := ihhead
          (fun x => C (.Ecall a₁ (exprlist_app al₂ (.Econs x tail)) ty)) f k
          (leftcontext_compose .RV .RV C hctx .RV _ hheadCtx)
        let pref := exprlist_app al₂ (.Econs head' .Enil)
        have hpref : simplelist pref = true := by
          dsimp only [pref]
          rw [exprlist_app_simple]
          simp only [hal₂, simplelist, hsimpleHead, Bool.and_true]
        obtain ⟨hsimpleTail, hsteps₂⟩ := ihtail
          a₁ pref ty C f k hctx ha₁ hpref
        refine ⟨by simp [simplelist, hsimpleHead, hsimpleTail], ?_⟩
        have heqStart : exprlist_app al₂ (.Econs head' tail) =
            exprlist_app pref tail := by
          dsimp only [pref]
          rw [exprlist_app_assoc]
          rfl
        have heqEnd : exprlist_app al₂ (.Econs head' tail') =
            exprlist_app pref tail' := by
          dsimp only [pref]
          rw [exprlist_app_assoc]
          rfl
        rw [heqStart] at hsteps₁
        rw [← heqEnd] at hsteps₂
        exact Smallstep.star_trans Cstrategy.step hsteps₁ hsteps₂ rfl

  case exec_Sskip =>
        intro e m f k
        exact ⟨.State f .Sskip k e m, .refl _, .osm_normal⟩
  case exec_Sdo =>
        intro e m a t m' v heval iheval f k
        have hstart : Cstrategy.step ge
            (.State f (.Sdo a) k e m) E0 (.ExprState f a (.Kdo k) e m) :=
          Or.inr (.step_do_1 f a k e m)
        have hsteps := iheval f (.Kdo k)
        have hfinish : Cstrategy.step ge
            (.ExprState f (.Eval v (typeof a)) (.Kdo k) e m') E0
            (.State f .Sskip k e m') :=
          Or.inr (.step_do_2 f v (typeof a) k e m')
        exact ⟨.State f .Sskip k e m',
          star_right_E0 ge (star_left_E0 ge hstart hsteps) hfinish,
          .osm_normal⟩
  case exec_Sseq_1 =>
        intro e m s₁ s₂ t₁ m₁ t₂ m₂ out hfirst hsecond ihfirst ihsecond f k
        obtain ⟨S₁, hsteps₁, hmatch₁⟩ := ihfirst f
          (.Kseq s₂ k)
        cases hmatch₁
        obtain ⟨S₂, hsteps₂, hmatch₂⟩ := ihsecond f k
        have hstart : Cstrategy.step ge
            (.State f (.Ssequence s₁ s₂) k e m) E0
            (.State f s₁ (.Kseq s₂ k) e m) :=
          Or.inr (.step_seq f s₁ s₂ k e m)
        have hnext : Cstrategy.step ge
            (.State f .Sskip (.Kseq s₂ k) e m₁) E0
            (.State f s₂ k e m₁) :=
          Or.inr (.step_skip_seq f s₂ k e m₁)
        exact ⟨S₂, star_left_E0 ge hstart
          (Smallstep.star_trans Cstrategy.step
            (star_right_E0 ge hsteps₁ hnext) hsteps₂ rfl), hmatch₂⟩
  case exec_Sseq_2 =>
        intro e m s₁ s₂ t m' out hfirst hstop ihfirst f k
        obtain ⟨S₁, hsteps, hmatch⟩ := ihfirst f
          (.Kseq s₂ k)
        have hstart : Cstrategy.step ge
            (.State f (.Ssequence s₁ s₂) k e m) E0
            (.State f s₁ (.Kseq s₂ k) e m) :=
          Or.inr (.step_seq f s₁ s₂ k e m)
        have hpref := star_left_E0 ge hstart hsteps
        cases hmatch with
        | osm_normal => exact (hstop rfl).elim
        | osm_break =>
            exact ⟨.State f .Sbreak k e m',
              star_right_E0 ge hpref (Or.inr (.step_break_seq f s₂ k e m')),
              .osm_break⟩
        | osm_continue =>
            exact ⟨.State f .Scontinue k e m',
              star_right_E0 ge hpref (Or.inr (.step_continue_seq f s₂ k e m')),
              .osm_continue⟩
        | osm_return_none k' hcont =>
            exact ⟨_, hpref, .osm_return_none k'
              (by simpa [call_cont] using hcont)⟩
        | osm_return_some value ty k' hcont =>
            exact ⟨_, hpref, .osm_return_some value ty k'
              (by simpa [call_cont] using hcont)⟩
  case exec_Sifthenelse =>
        intro e m a s₁ s₂ t₁ m₁ v₁ t₂ m₂ b out htest hbool hbranch ihtest ihbranch f k
        have hstart : Cstrategy.step ge
            (.State f (.Sifthenelse a s₁ s₂) k e m) E0
            (.ExprState f a (.Kifthenelse s₁ s₂ k) e m) :=
          Or.inr (.step_ifthenelse_1 f a s₁ s₂ k e m)
        have htestSteps := ihtest f
          (.Kifthenelse s₁ s₂ k)
        have hselect : Cstrategy.step ge
            (.ExprState f (.Eval v₁ (typeof a))
              (.Kifthenelse s₁ s₂ k) e m₁) E0
            (.State f (if b then s₁ else s₂) k e m₁) :=
          Or.inr (.step_ifthenelse_2 f v₁ (typeof a) s₁ s₂ k e m₁ b hbool)
        obtain ⟨S, hbranchSteps, hmatch⟩ := ihbranch f k
        exact ⟨S, Smallstep.star_trans Cstrategy.step
          (star_right_E0 ge (star_left_E0 ge hstart htestSteps) hselect)
          hbranchSteps rfl, hmatch⟩
  case exec_Sreturn_none =>
        intro e m f k
        exact ⟨.State f (.Sreturn none) k e m, .refl _,
          .osm_return_none k rfl⟩
  case exec_Sreturn_some =>
        intro e m a t m' v heval iheval f k
        have hstart : Cstrategy.step ge
            (.State f (.Sreturn (some a)) k e m) E0
            (.ExprState f a (.Kreturn k) e m) :=
          Or.inr (.step_return_1 f a k e m)
        have hsteps := iheval f (.Kreturn k)
        exact ⟨.ExprState f (.Eval v (typeof a)) (.Kreturn k) e m',
          star_left_E0 ge hstart hsteps, .osm_return_some v (typeof a) k rfl⟩
  case exec_Sbreak =>
        intro e m f k
        exact ⟨.State f .Sbreak k e m, .refl _, .osm_break⟩
  case exec_Scontinue =>
        intro e m f k
        exact ⟨.State f .Scontinue k e m, .refl _, .osm_continue⟩
  case exec_Swhile_false =>
        intro e m a body t m' v htest hbool ihtest f k
        have hstart : Cstrategy.step ge
            (.State f (.Swhile a body) k e m) E0
            (.ExprState f a (.Kwhile1 a body k) e m) :=
          Or.inr (.step_while f a body k e m)
        have htestSteps := ihtest f
          (.Kwhile1 a body k)
        have hstop : Cstrategy.step ge
            (.ExprState f (.Eval v (typeof a)) (.Kwhile1 a body k) e m') E0
            (.State f .Sskip k e m') :=
          Or.inr (.step_while_false f v (typeof a) a body k e m' hbool)
        exact ⟨.State f .Sskip k e m',
          star_right_E0 ge (star_left_E0 ge hstart htestSteps) hstop,
          .osm_normal⟩
  case exec_Swhile_stop =>
        intro e m a body t₁ m₁ v t₂ m₂ out' out htest hbool hbody hout ihtest ihbody f k
        have hstart : Cstrategy.step ge
            (.State f (.Swhile a body) k e m) E0
            (.ExprState f a (.Kwhile1 a body k) e m) :=
          Or.inr (.step_while f a body k e m)
        have htestSteps := ihtest f
          (.Kwhile1 a body k)
        have htrue : Cstrategy.step ge
            (.ExprState f (.Eval v (typeof a)) (.Kwhile1 a body k) e m₁) E0
            (.State f body (.Kwhile2 a body k) e m₁) :=
          Or.inr (.step_while_true f v (typeof a) a body k e m₁ hbool)
        obtain ⟨S, hbodySteps, hmatch⟩ := ihbody f
          (.Kwhile2 a body k)
        have hpref := Smallstep.star_trans Cstrategy.step
          (star_right_E0 ge (star_left_E0 ge hstart htestSteps) htrue)
          hbodySteps rfl
        cases hout with
        | Out_break_or_return_B =>
            cases hmatch
            exact ⟨.State f .Sskip k e m₂,
              star_right_E0 ge hpref (Or.inr (.step_break_while f a body k e m₂)),
              .osm_normal⟩
        | Out_break_or_return_R result =>
            cases hmatch with
            | osm_return_none k' hcont =>
                exact ⟨_, hpref, .osm_return_none k'
                  (by simpa [call_cont] using hcont)⟩
            | osm_return_some value ty k' hcont =>
                exact ⟨_, hpref, .osm_return_some value ty k'
                  (by simpa [call_cont] using hcont)⟩
  case exec_Swhile_loop =>
        intro e m a body t₁ m₁ v t₂ m₂ out₁ t₃ m₃ out htest hbool hbody hcontinue hloop
          ihtest ihbody ihloop f k
        have hstart : Cstrategy.step ge
            (.State f (.Swhile a body) k e m) E0
            (.ExprState f a (.Kwhile1 a body k) e m) :=
          Or.inr (.step_while f a body k e m)
        have htestSteps := ihtest f
          (.Kwhile1 a body k)
        have htrue : Cstrategy.step ge
            (.ExprState f (.Eval v (typeof a)) (.Kwhile1 a body k) e m₁) E0
            (.State f body (.Kwhile2 a body k) e m₁) :=
          Or.inr (.step_while_true f v (typeof a) a body k e m₁ hbool)
        obtain ⟨S₁, hbodySteps, hbodyMatch⟩ := ihbody f
          (.Kwhile2 a body k)
        have hrepeat : Cstrategy.step ge S₁ E0
            (.State f (.Swhile a body) k e m₂) := by
          cases hcontinue <;> cases hbodyMatch
          · exact Or.inr (.step_skip_or_continue_while f .Sskip a body k e m₂
              (Or.inl rfl))
          · exact Or.inr (.step_skip_or_continue_while f .Scontinue a body k e m₂
              (Or.inr rfl))
        obtain ⟨S₂, hloopSteps, hmatch⟩ := ihloop f k
        have hpref := Smallstep.star_trans Cstrategy.step
          (star_right_E0 ge (star_left_E0 ge hstart htestSteps) htrue)
          (star_right_E0 ge hbodySteps hrepeat) rfl
        exact ⟨S₂, Smallstep.star_trans Cstrategy.step
          (t := t₁ ** t₂ ** t₃) hpref hloopSteps
          (Eapp_assoc t₁ t₂ t₃).symm, hmatch⟩
  case exec_Sdowhile_false =>
        intro e m body a t₁ m₁ out₁ t₂ m₂ v hbody hcontinue htest hbool ihbody ihtest f k
        have hstart : Cstrategy.step ge
            (.State f (.Sdowhile a body) k e m) E0
            (.State f body (.Kdowhile1 a body k) e m) :=
          Or.inr (.step_dowhile f a body k e m)
        obtain ⟨S₁, hbodySteps, hbodyMatch⟩ := ihbody f
          (.Kdowhile1 a body k)
        have hnext : Cstrategy.step ge S₁ E0
            (.ExprState f a (.Kdowhile2 a body k) e m₁) := by
          cases hcontinue <;> cases hbodyMatch
          · exact Or.inr (.step_skip_or_continue_dowhile f .Sskip a body k e m₁
              (Or.inl rfl))
          · exact Or.inr (.step_skip_or_continue_dowhile f .Scontinue a body k e m₁
              (Or.inr rfl))
        have htestSteps := ihtest f
          (.Kdowhile2 a body k)
        have hstop : Cstrategy.step ge
            (.ExprState f (.Eval v (typeof a)) (.Kdowhile2 a body k) e m₂) E0
            (.State f .Sskip k e m₂) :=
          Or.inr (.step_dowhile_false f v (typeof a) a body k e m₂ hbool)
        exact ⟨.State f .Sskip k e m₂,
          star_right_E0 ge (Smallstep.star_trans Cstrategy.step
            (star_left_E0 ge hstart (star_right_E0 ge hbodySteps hnext))
            htestSteps rfl) hstop, .osm_normal⟩
  case exec_Sdowhile_stop =>
        intro e m body a t m' out₁ out hbody hout ihbody f k
        have hstart : Cstrategy.step ge
            (.State f (.Sdowhile a body) k e m) E0
            (.State f body (.Kdowhile1 a body k) e m) :=
          Or.inr (.step_dowhile f a body k e m)
        obtain ⟨S, hbodySteps, hmatch⟩ := ihbody f
          (.Kdowhile1 a body k)
        have hpref := star_left_E0 ge hstart hbodySteps
        cases hout with
        | Out_break_or_return_B =>
            cases hmatch
            exact ⟨.State f .Sskip k e m',
              star_right_E0 ge hpref (Or.inr (.step_break_dowhile f a body k e m')),
              .osm_normal⟩
        | Out_break_or_return_R result =>
            cases hmatch with
            | osm_return_none k' hcont =>
                exact ⟨_, hpref, .osm_return_none k'
                  (by simpa [call_cont] using hcont)⟩
            | osm_return_some value ty k' hcont =>
                exact ⟨_, hpref, .osm_return_some value ty k'
                  (by simpa [call_cont] using hcont)⟩
  case exec_Sdowhile_loop =>
        intro e m body a t₁ m₁ out₁ t₂ m₂ v t₃ m₃ out hbody hcontinue htest hbool hloop
          ihbody ihtest ihloop f k
        have hstart : Cstrategy.step ge
            (.State f (.Sdowhile a body) k e m) E0
            (.State f body (.Kdowhile1 a body k) e m) :=
          Or.inr (.step_dowhile f a body k e m)
        obtain ⟨S₁, hbodySteps, hbodyMatch⟩ := ihbody f
          (.Kdowhile1 a body k)
        have hnext : Cstrategy.step ge S₁ E0
            (.ExprState f a (.Kdowhile2 a body k) e m₁) := by
          cases hcontinue <;> cases hbodyMatch
          · exact Or.inr (.step_skip_or_continue_dowhile f .Sskip a body k e m₁
              (Or.inl rfl))
          · exact Or.inr (.step_skip_or_continue_dowhile f .Scontinue a body k e m₁
              (Or.inr rfl))
        have htestSteps := ihtest f
          (.Kdowhile2 a body k)
        have hrepeat : Cstrategy.step ge
            (.ExprState f (.Eval v (typeof a)) (.Kdowhile2 a body k) e m₂) E0
            (.State f (.Sdowhile a body) k e m₂) :=
          Or.inr (.step_dowhile_true f v (typeof a) a body k e m₂ hbool)
        obtain ⟨S₂, hloopSteps, hmatch⟩ := ihloop f k
        have hpref₁ := star_left_E0 ge hstart (star_right_E0 ge hbodySteps hnext)
        have hpref₂ := Smallstep.star_trans Cstrategy.step hpref₁
          (star_right_E0 ge htestSteps hrepeat) rfl
        exact ⟨S₂, Smallstep.star_trans Cstrategy.step
          (t := t₁ ** t₂ ** t₃) hpref₂ hloopSteps
          (Eapp_assoc t₁ t₂ t₃).symm, hmatch⟩
  case exec_Sfor_start =>
        intro e m body init test next out m₁ m₂ t₁ t₂ hinit hloop ihinit ihloop f k
        by_cases hskip : init = .Sskip
        · subst init
          cases hinit
          exact ihloop f k
        · obtain ⟨S₁, hinitSteps, hinitMatch⟩ := ihinit f
            (.Kseq (.Sfor .Sskip test next body) k)
          cases hinitMatch
          obtain ⟨S₂, hloopSteps, hmatch⟩ := ihloop f k
          have hstart : Cstrategy.step ge
              (.State f (.Sfor init test next body) k e m) E0
              (.State f init (.Kseq (.Sfor .Sskip test next body) k) e m) :=
            Or.inr (.step_for_start f init test next body k e m hskip)
          have hnext : Cstrategy.step ge
              (.State f .Sskip (.Kseq (.Sfor .Sskip test next body) k) e m₁) E0
              (.State f (.Sfor .Sskip test next body) k e m₁) :=
            Or.inr (.step_skip_seq f (.Sfor .Sskip test next body) k e m₁)
          exact ⟨S₂, star_left_E0 ge hstart
            (Smallstep.star_trans Cstrategy.step
              (star_right_E0 ge hinitSteps hnext) hloopSteps rfl), hmatch⟩
  case exec_Sfor_false =>
        intro e m body test next t m' v htest hbool ihtest f k
        have hstart : Cstrategy.step ge
            (.State f (.Sfor .Sskip test next body) k e m) E0
            (.ExprState f test (.Kfor2 test next body k) e m) :=
          Or.inr (.step_for f test next body k e m)
        have htestSteps := ihtest f
          (.Kfor2 test next body k)
        have hstop : Cstrategy.step ge
            (.ExprState f (.Eval v (typeof test)) (.Kfor2 test next body k) e m') E0
            (.State f .Sskip k e m') :=
          Or.inr (.step_for_false f v (typeof test) test next body k e m' hbool)
        exact ⟨.State f .Sskip k e m',
          star_right_E0 ge (star_left_E0 ge hstart htestSteps) hstop,
          .osm_normal⟩
  case exec_Sfor_stop =>
        intro e m body test next t₁ m₁ v t₂ m₂ out₁ out htest hbool hbody hout ihtest ihbody f k
        have hstart : Cstrategy.step ge
            (.State f (.Sfor .Sskip test next body) k e m) E0
            (.ExprState f test (.Kfor2 test next body k) e m) :=
          Or.inr (.step_for f test next body k e m)
        have htestSteps := ihtest f
          (.Kfor2 test next body k)
        have htrue : Cstrategy.step ge
            (.ExprState f (.Eval v (typeof test)) (.Kfor2 test next body k) e m₁) E0
            (.State f body (.Kfor3 test next body k) e m₁) :=
          Or.inr (.step_for_true f v (typeof test) test next body k e m₁ hbool)
        obtain ⟨S, hbodySteps, hmatch⟩ := ihbody f
          (.Kfor3 test next body k)
        have hpref := Smallstep.star_trans Cstrategy.step
          (star_right_E0 ge (star_left_E0 ge hstart htestSteps) htrue)
          hbodySteps rfl
        cases hout with
        | Out_break_or_return_B =>
            cases hmatch
            exact ⟨.State f .Sskip k e m₂,
              star_right_E0 ge hpref (Or.inr (.step_break_for3 f test next body k e m₂)),
              .osm_normal⟩
        | Out_break_or_return_R result =>
            cases hmatch with
            | osm_return_none k' hcont =>
                exact ⟨_, hpref, .osm_return_none k'
                  (by simpa [call_cont] using hcont)⟩
            | osm_return_some value ty k' hcont =>
                exact ⟨_, hpref, .osm_return_some value ty k'
                  (by simpa [call_cont] using hcont)⟩
  case exec_Sfor_loop =>
        intro e m body test next t₁ m₁ v t₂ m₂ out₁ t₃ m₃ t₄ m₄ out htest hbool hbody
          hcontinue hnext hloop ihtest ihbody ihnext ihloop f k
        have hstart : Cstrategy.step ge
            (.State f (.Sfor .Sskip test next body) k e m) E0
            (.ExprState f test (.Kfor2 test next body k) e m) :=
          Or.inr (.step_for f test next body k e m)
        have htestSteps := ihtest f
          (.Kfor2 test next body k)
        have htrue : Cstrategy.step ge
            (.ExprState f (.Eval v (typeof test)) (.Kfor2 test next body k) e m₁) E0
            (.State f body (.Kfor3 test next body k) e m₁) :=
          Or.inr (.step_for_true f v (typeof test) test next body k e m₁ hbool)
        obtain ⟨S₁, hbodySteps, hbodyMatch⟩ := ihbody f
          (.Kfor3 test next body k)
        have htoNext : Cstrategy.step ge S₁ E0
            (.State f next (.Kfor4 test next body k) e m₂) := by
          cases hcontinue <;> cases hbodyMatch
          · exact Or.inr (.step_skip_or_continue_for3 f .Sskip test next body k e m₂
              (Or.inl rfl))
          · exact Or.inr (.step_skip_or_continue_for3 f .Scontinue test next body k e m₂
              (Or.inr rfl))
        obtain ⟨S₂, hnextSteps, hnextMatch⟩ := ihnext f
          (.Kfor4 test next body k)
        cases hnextMatch
        have hrepeat : Cstrategy.step ge
            (.State f .Sskip (.Kfor4 test next body k) e m₃) E0
            (.State f (.Sfor .Sskip test next body) k e m₃) :=
          Or.inr (.step_skip_for4 f test next body k e m₃)
        obtain ⟨S₃, hloopSteps, hmatch⟩ := ihloop f k
        have hpref₁ := Smallstep.star_trans Cstrategy.step
          (star_right_E0 ge (star_left_E0 ge hstart htestSteps) htrue)
          (star_right_E0 ge hbodySteps htoNext) rfl
        have hpref₂ := Smallstep.star_trans Cstrategy.step
          (t := t₁ ** t₂ ** t₃) hpref₁
          (star_right_E0 ge hnextSteps hrepeat) (Eapp_assoc t₁ t₂ t₃).symm
        exact ⟨S₃, Smallstep.star_trans Cstrategy.step
          (t := t₁ ** t₂ ** t₃ ** t₄) hpref₂ hloopSteps
          (by simp only [Eapp_assoc]), hmatch⟩
  case exec_Sswitch =>
        intro e m a sl t₁ m₁ v n t₂ m₂ out hexpr harg hbody ihexpr ihbody f k
        have hstart : Cstrategy.step ge
            (.State f (.Sswitch a sl) k e m) E0
            (.ExprState f a (.Kswitch1 sl k) e m) :=
          Or.inr (.step_switch f a sl k e m)
        have hexprSteps := ihexpr f
          (.Kswitch1 sl k)
        have hselect : Cstrategy.step ge
            (.ExprState f (.Eval v (typeof a)) (.Kswitch1 sl k) e m₁) E0
            (.State f (seq_of_labeled_statement (select_switch n sl))
              (.Kswitch2 k) e m₁) :=
          Or.inr (.step_expr_switch f (typeof a) sl k e m₁ v n harg)
        obtain ⟨S, hbodySteps, hmatch⟩ := ihbody f
          (.Kswitch2 k)
        have hpref := Smallstep.star_trans Cstrategy.step
          (star_right_E0 ge (star_left_E0 ge hstart hexprSteps) hselect)
          hbodySteps rfl
        cases hmatch with
        | osm_normal =>
            exact ⟨.State f .Sskip k e m₂,
              star_right_E0 ge hpref
                (Or.inr (.step_skip_break_switch f .Sskip k e m₂ (Or.inl rfl))),
              .osm_normal⟩
        | osm_break =>
            exact ⟨.State f .Sskip k e m₂,
              star_right_E0 ge hpref
                (Or.inr (.step_skip_break_switch f .Sbreak k e m₂ (Or.inr rfl))),
              .osm_normal⟩
        | osm_continue =>
            exact ⟨.State f .Scontinue k e m₂,
              star_right_E0 ge hpref (Or.inr (.step_continue_switch f k e m₂)),
              .osm_continue⟩
        | osm_return_none k' hcont =>
            exact ⟨_, hpref, .osm_return_none k'
              (by simpa [call_cont] using hcont)⟩
        | osm_return_some value ty k' hcont =>
            exact ⟨_, hpref, .osm_return_some value ty k'
              (by simpa [call_cont] using hcont)⟩

  case eval_funcall_internal =>
        intro m fn args t e m₁ m₂ m₃ out res m' hnorepet halloc hbind hbody hresult hfree ihbody k hcall
        obtain ⟨S, hbodySteps, hmatch⟩ := ihbody fn k
        have henter : Cstrategy.step ge
            (.Callstate (.Internal fn) args k m) E0
            (.State fn fn.fn_body k e m₂) :=
          Or.inr (.step_internal_function fn args k m e m₁ m₂
            hnorepet halloc hbind)
        have hfinish : Smallstep.Star Cstrategy.step ge S E0
            (.Returnstate res k m') := by
          cases hmatch with
          | osm_normal =>
              cases hty : fn.fn_return <;>
                simp [outcome_result_value, hty] at hresult
              subst res
              exact Smallstep.star_one Cstrategy.step
                (Or.inr (.step_skip_call fn k e m₃ m' hcall hfree))
          | osm_break => simp [outcome_result_value] at hresult
          | osm_continue => simp [outcome_result_value] at hresult
          | osm_return_none k' hcont =>
              cases hty : fn.fn_return <;>
                simp [outcome_result_value, hty] at hresult
              subst res
              have hk : call_cont k' = k :=
                hcont.trans (is_call_cont_call_cont k hcall)
              rw [← hk]
              exact Smallstep.star_one Cstrategy.step
                (Or.inr (.step_return_0 fn k' e m₃ m' hfree))
          | osm_return_some value ty k' hcont =>
              rcases hresult with ⟨_, hcast⟩
              have hk : call_cont k' = k :=
                hcont.trans (is_call_cont_call_cont k hcall)
              rw [← hk]
              exact Smallstep.star_one Cstrategy.step
                (Or.inr (.step_return_2 fn value ty k' e m₃ res m'
                  hcast hfree))
        exact star_left_E0 ge henter
          (Smallstep.star_trans Cstrategy.step hbodySteps hfinish
            (E0_right t).symm)
  case eval_funcall_external =>
        intro m ef targs tres cconv args t res m' hext k hcall
        exact Smallstep.star_one Cstrategy.step
          (Or.inr (.step_external_function ef targs tres cconv args k m res t m'
            hext))

private theorem eval_expression_to_steps_core [ExternalCalls]
    (ge : Csem.genv) {e : env} {m : Mem} {a : expr} {t : Trace}
    {m' : Mem} {v : Val} (heval : eval_expression ge e m a t m' v)
    (f : function) (k : cont) :
    Smallstep.Star Cstrategy.step ge (.ExprState f a k e m) t
      (.ExprState f (.Eval v (typeof a)) k e m') := by
  cases heval with
  | eval_expression_intro e m a t m' a' v hexpr hsimple =>
      obtain ⟨_, htype, hsteps⟩ := eval_expr_to_steps_core ge hexpr
        (fun x => x) f k (.lctx_top .RV)
      cases a' with
      | Eval v' ty =>
          cases hsimple
          simp only [typeof] at htype
          subst ty
          exact hsteps
      | _ =>
          apply Smallstep.star_right Cstrategy.step hsteps
          · exact Or.inl (.step_expr f _ k e m' v (typeof a)
              hsimple True.intro htype.symm)
          · exact (E0_right t).symm

private theorem eval_exprlist_to_steps_core [ExternalCalls]
    (ge : Csem.genv) {e : env} {m : Mem} {al : exprlist} {t : Trace}
    {m' : Mem} {al' : exprlist}
    (heval : eval_exprlist ge e m al t m' al')
    (a₁ : expr) (al₂ : exprlist) (ty : Ctypes.type) (C : expr → expr)
    (f : function) (k : cont) (hctx : leftcontext .RV .RV C)
    (ha₁ : simple a₁ = true) (hal₂ : simplelist al₂ = true) :
    simplelist al' = true ∧
      Smallstep.Star Cstrategy.step ge
        (.ExprState f (C (.Ecall a₁ (exprlist_app al₂ al) ty)) k e m) t
        (.ExprState f (C (.Ecall a₁ (exprlist_app al₂ al') ty)) k e m') := by
  revert a₁ al₂ ty C f k hctx ha₁ hal₂
  apply eval_exprlist.rec
    (motive_1 := fun _ _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ _ _ => True)
    (motive_3 := fun e m al t m' al' _ =>
      ∀ a₁ al₂ ty C f k, leftcontext .RV .RV C → simple a₁ = true →
        simplelist al₂ = true → simplelist al' = true ∧
          Smallstep.Star Cstrategy.step ge
            (.ExprState f (C (.Ecall a₁ (exprlist_app al₂ al) ty)) k e m) t
            (.ExprState f (C (.Ecall a₁ (exprlist_app al₂ al') ty)) k e m'))
    (motive_4 := fun _ _ _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ _ _ => True)
    (t := heval)
  case eval_nil =>
    intro e m a₁ al₂ ty C f k hctx ha₁ hal₂
    exact ⟨rfl, .refl _⟩
  case eval_cons =>
      intro e m head tail t₁ m₁ head' t₂ m₂ tail' hhead htail ihhead ihtail
        a₁ al₂ ty C f k hctx ha₁ hal₂
      have hlistCtx : leftcontextlist .RV
          (fun x => exprlist_app al₂ (.Econs x tail)) :=
        exprlist_app_leftcontext al₂ tail hal₂
      have hheadCtx : leftcontext .RV .RV
          (fun x => .Ecall a₁ (exprlist_app al₂ (.Econs x tail)) ty) :=
        .lctx_call_right .RV _ a₁ ty ha₁ hlistCtx
      obtain ⟨hsimpleHead, _, hsteps₁⟩ := eval_expr_to_steps_core ge hhead
        (fun x => C (.Ecall a₁ (exprlist_app al₂ (.Econs x tail)) ty)) f k
        (leftcontext_compose .RV .RV C hctx .RV _ hheadCtx)
      let pref := exprlist_app al₂ (.Econs head' .Enil)
      have hpref : simplelist pref = true := by
        dsimp only [pref]
        rw [exprlist_app_simple]
        simp only [hal₂, simplelist, hsimpleHead, Bool.and_true]
      obtain ⟨hsimpleTail, hsteps₂⟩ := ihtail a₁ pref ty C f k hctx ha₁ hpref
      refine ⟨by simp [simplelist, hsimpleHead, hsimpleTail], ?_⟩
      have heqStart : exprlist_app al₂ (.Econs head' tail) =
          exprlist_app pref tail := by
        dsimp only [pref]
        rw [exprlist_app_assoc]
        rfl
      have heqEnd : exprlist_app al₂ (.Econs head' tail') =
          exprlist_app pref tail' := by
        dsimp only [pref]
        rw [exprlist_app_assoc]
        rfl
      rw [heqStart] at hsteps₁
      rw [← heqEnd] at hsteps₂
      exact Smallstep.star_trans Cstrategy.step hsteps₁ hsteps₂ rfl
  all_goals intros <;> trivial


private theorem exec_stmt_to_steps_core [ExternalCalls]
    (ge : Csem.genv) {e : env} {m : Mem} {s : statement} {t : Trace}
    {m' : Mem} {out : outcome} (hexec : exec_stmt ge e m s t m' out)
    (f : function) (k : cont) :
    ∃ S, Smallstep.Star Cstrategy.step ge (.State f s k e m) t S ∧
      outcome_state_match e m' f k out S := by
  revert f k
  apply exec_stmt.rec
    (motive_1 := fun _ _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ => True)
    (motive_4 := fun e m s t m' out _ => ∀ f k,
      ∃ S, Smallstep.Star Cstrategy.step ge (.State f s k e m) t S ∧
        outcome_state_match e m' f k out S)
    (motive_5 := fun _ _ _ _ _ _ _ => True)
    (t := hexec)
  case exec_Sskip =>
        intro e m f k
        exact ⟨.State f .Sskip k e m, .refl _, .osm_normal⟩
  case exec_Sdo =>
        intro e m a t m' v heval iheval f k
        have hstart : Cstrategy.step ge
            (.State f (.Sdo a) k e m) E0 (.ExprState f a (.Kdo k) e m) :=
          Or.inr (.step_do_1 f a k e m)
        have hsteps := eval_expression_to_steps_core ge heval f (.Kdo k)
        have hfinish : Cstrategy.step ge
            (.ExprState f (.Eval v (typeof a)) (.Kdo k) e m') E0
            (.State f .Sskip k e m') :=
          Or.inr (.step_do_2 f v (typeof a) k e m')
        exact ⟨.State f .Sskip k e m',
          star_right_E0 ge (star_left_E0 ge hstart hsteps) hfinish,
          .osm_normal⟩
  case exec_Sseq_1 =>
        intro e m s₁ s₂ t₁ m₁ t₂ m₂ out hfirst hsecond ihfirst ihsecond f k
        obtain ⟨S₁, hsteps₁, hmatch₁⟩ := ihfirst f
          (.Kseq s₂ k)
        cases hmatch₁
        obtain ⟨S₂, hsteps₂, hmatch₂⟩ := ihsecond f k
        have hstart : Cstrategy.step ge
            (.State f (.Ssequence s₁ s₂) k e m) E0
            (.State f s₁ (.Kseq s₂ k) e m) :=
          Or.inr (.step_seq f s₁ s₂ k e m)
        have hnext : Cstrategy.step ge
            (.State f .Sskip (.Kseq s₂ k) e m₁) E0
            (.State f s₂ k e m₁) :=
          Or.inr (.step_skip_seq f s₂ k e m₁)
        exact ⟨S₂, star_left_E0 ge hstart
          (Smallstep.star_trans Cstrategy.step
            (star_right_E0 ge hsteps₁ hnext) hsteps₂ rfl), hmatch₂⟩
  case exec_Sseq_2 =>
        intro e m s₁ s₂ t m' out hfirst hstop ihfirst f k
        obtain ⟨S₁, hsteps, hmatch⟩ := ihfirst f
          (.Kseq s₂ k)
        have hstart : Cstrategy.step ge
            (.State f (.Ssequence s₁ s₂) k e m) E0
            (.State f s₁ (.Kseq s₂ k) e m) :=
          Or.inr (.step_seq f s₁ s₂ k e m)
        have hpref := star_left_E0 ge hstart hsteps
        cases hmatch with
        | osm_normal => exact (hstop rfl).elim
        | osm_break =>
            exact ⟨.State f .Sbreak k e m',
              star_right_E0 ge hpref (Or.inr (.step_break_seq f s₂ k e m')),
              .osm_break⟩
        | osm_continue =>
            exact ⟨.State f .Scontinue k e m',
              star_right_E0 ge hpref (Or.inr (.step_continue_seq f s₂ k e m')),
              .osm_continue⟩
        | osm_return_none k' hcont =>
            exact ⟨_, hpref, .osm_return_none k'
              (by simpa [call_cont] using hcont)⟩
        | osm_return_some value ty k' hcont =>
            exact ⟨_, hpref, .osm_return_some value ty k'
              (by simpa [call_cont] using hcont)⟩
  case exec_Sifthenelse =>
        intro e m a s₁ s₂ t₁ m₁ v₁ t₂ m₂ b out htest hbool hbranch ihtest ihbranch f k
        have hstart : Cstrategy.step ge
            (.State f (.Sifthenelse a s₁ s₂) k e m) E0
            (.ExprState f a (.Kifthenelse s₁ s₂ k) e m) :=
          Or.inr (.step_ifthenelse_1 f a s₁ s₂ k e m)
        have htestSteps := eval_expression_to_steps_core ge htest f
          (.Kifthenelse s₁ s₂ k)
        have hselect : Cstrategy.step ge
            (.ExprState f (.Eval v₁ (typeof a))
              (.Kifthenelse s₁ s₂ k) e m₁) E0
            (.State f (if b then s₁ else s₂) k e m₁) :=
          Or.inr (.step_ifthenelse_2 f v₁ (typeof a) s₁ s₂ k e m₁ b hbool)
        obtain ⟨S, hbranchSteps, hmatch⟩ := ihbranch f k
        exact ⟨S, Smallstep.star_trans Cstrategy.step
          (star_right_E0 ge (star_left_E0 ge hstart htestSteps) hselect)
          hbranchSteps rfl, hmatch⟩
  case exec_Sreturn_none =>
        intro e m f k
        exact ⟨.State f (.Sreturn none) k e m, .refl _,
          .osm_return_none k rfl⟩
  case exec_Sreturn_some =>
        intro e m a t m' v heval iheval f k
        have hstart : Cstrategy.step ge
            (.State f (.Sreturn (some a)) k e m) E0
            (.ExprState f a (.Kreturn k) e m) :=
          Or.inr (.step_return_1 f a k e m)
        have hsteps := eval_expression_to_steps_core ge heval f (.Kreturn k)
        exact ⟨.ExprState f (.Eval v (typeof a)) (.Kreturn k) e m',
          star_left_E0 ge hstart hsteps, .osm_return_some v (typeof a) k rfl⟩
  case exec_Sbreak =>
        intro e m f k
        exact ⟨.State f .Sbreak k e m, .refl _, .osm_break⟩
  case exec_Scontinue =>
        intro e m f k
        exact ⟨.State f .Scontinue k e m, .refl _, .osm_continue⟩
  case exec_Swhile_false =>
        intro e m a body t m' v htest hbool ihtest f k
        have hstart : Cstrategy.step ge
            (.State f (.Swhile a body) k e m) E0
            (.ExprState f a (.Kwhile1 a body k) e m) :=
          Or.inr (.step_while f a body k e m)
        have htestSteps := eval_expression_to_steps_core ge htest f
          (.Kwhile1 a body k)
        have hstop : Cstrategy.step ge
            (.ExprState f (.Eval v (typeof a)) (.Kwhile1 a body k) e m') E0
            (.State f .Sskip k e m') :=
          Or.inr (.step_while_false f v (typeof a) a body k e m' hbool)
        exact ⟨.State f .Sskip k e m',
          star_right_E0 ge (star_left_E0 ge hstart htestSteps) hstop,
          .osm_normal⟩
  case exec_Swhile_stop =>
        intro e m a body t₁ m₁ v t₂ m₂ out' out htest hbool hbody hout ihtest ihbody f k
        have hstart : Cstrategy.step ge
            (.State f (.Swhile a body) k e m) E0
            (.ExprState f a (.Kwhile1 a body k) e m) :=
          Or.inr (.step_while f a body k e m)
        have htestSteps := eval_expression_to_steps_core ge htest f
          (.Kwhile1 a body k)
        have htrue : Cstrategy.step ge
            (.ExprState f (.Eval v (typeof a)) (.Kwhile1 a body k) e m₁) E0
            (.State f body (.Kwhile2 a body k) e m₁) :=
          Or.inr (.step_while_true f v (typeof a) a body k e m₁ hbool)
        obtain ⟨S, hbodySteps, hmatch⟩ := ihbody f
          (.Kwhile2 a body k)
        have hpref := Smallstep.star_trans Cstrategy.step
          (star_right_E0 ge (star_left_E0 ge hstart htestSteps) htrue)
          hbodySteps rfl
        cases hout with
        | Out_break_or_return_B =>
            cases hmatch
            exact ⟨.State f .Sskip k e m₂,
              star_right_E0 ge hpref (Or.inr (.step_break_while f a body k e m₂)),
              .osm_normal⟩
        | Out_break_or_return_R result =>
            cases hmatch with
            | osm_return_none k' hcont =>
                exact ⟨_, hpref, .osm_return_none k'
                  (by simpa [call_cont] using hcont)⟩
            | osm_return_some value ty k' hcont =>
                exact ⟨_, hpref, .osm_return_some value ty k'
                  (by simpa [call_cont] using hcont)⟩
  case exec_Swhile_loop =>
        intro e m a body t₁ m₁ v t₂ m₂ out₁ t₃ m₃ out htest hbool hbody hcontinue hloop
          ihtest ihbody ihloop f k
        have hstart : Cstrategy.step ge
            (.State f (.Swhile a body) k e m) E0
            (.ExprState f a (.Kwhile1 a body k) e m) :=
          Or.inr (.step_while f a body k e m)
        have htestSteps := eval_expression_to_steps_core ge htest f
          (.Kwhile1 a body k)
        have htrue : Cstrategy.step ge
            (.ExprState f (.Eval v (typeof a)) (.Kwhile1 a body k) e m₁) E0
            (.State f body (.Kwhile2 a body k) e m₁) :=
          Or.inr (.step_while_true f v (typeof a) a body k e m₁ hbool)
        obtain ⟨S₁, hbodySteps, hbodyMatch⟩ := ihbody f
          (.Kwhile2 a body k)
        have hrepeat : Cstrategy.step ge S₁ E0
            (.State f (.Swhile a body) k e m₂) := by
          cases hcontinue <;> cases hbodyMatch
          · exact Or.inr (.step_skip_or_continue_while f .Sskip a body k e m₂
              (Or.inl rfl))
          · exact Or.inr (.step_skip_or_continue_while f .Scontinue a body k e m₂
              (Or.inr rfl))
        obtain ⟨S₂, hloopSteps, hmatch⟩ := ihloop f k
        have hpref := Smallstep.star_trans Cstrategy.step
          (star_right_E0 ge (star_left_E0 ge hstart htestSteps) htrue)
          (star_right_E0 ge hbodySteps hrepeat) rfl
        exact ⟨S₂, Smallstep.star_trans Cstrategy.step
          (t := t₁ ** t₂ ** t₃) hpref hloopSteps
          (Eapp_assoc t₁ t₂ t₃).symm, hmatch⟩
  case exec_Sdowhile_false =>
        intro e m body a t₁ m₁ out₁ t₂ m₂ v hbody hcontinue htest hbool ihbody ihtest f k
        have hstart : Cstrategy.step ge
            (.State f (.Sdowhile a body) k e m) E0
            (.State f body (.Kdowhile1 a body k) e m) :=
          Or.inr (.step_dowhile f a body k e m)
        obtain ⟨S₁, hbodySteps, hbodyMatch⟩ := ihbody f
          (.Kdowhile1 a body k)
        have hnext : Cstrategy.step ge S₁ E0
            (.ExprState f a (.Kdowhile2 a body k) e m₁) := by
          cases hcontinue <;> cases hbodyMatch
          · exact Or.inr (.step_skip_or_continue_dowhile f .Sskip a body k e m₁
              (Or.inl rfl))
          · exact Or.inr (.step_skip_or_continue_dowhile f .Scontinue a body k e m₁
              (Or.inr rfl))
        have htestSteps := eval_expression_to_steps_core ge htest f
          (.Kdowhile2 a body k)
        have hstop : Cstrategy.step ge
            (.ExprState f (.Eval v (typeof a)) (.Kdowhile2 a body k) e m₂) E0
            (.State f .Sskip k e m₂) :=
          Or.inr (.step_dowhile_false f v (typeof a) a body k e m₂ hbool)
        exact ⟨.State f .Sskip k e m₂,
          star_right_E0 ge (Smallstep.star_trans Cstrategy.step
            (star_left_E0 ge hstart (star_right_E0 ge hbodySteps hnext))
            htestSteps rfl) hstop, .osm_normal⟩
  case exec_Sdowhile_stop =>
        intro e m body a t m' out₁ out hbody hout ihbody f k
        have hstart : Cstrategy.step ge
            (.State f (.Sdowhile a body) k e m) E0
            (.State f body (.Kdowhile1 a body k) e m) :=
          Or.inr (.step_dowhile f a body k e m)
        obtain ⟨S, hbodySteps, hmatch⟩ := ihbody f
          (.Kdowhile1 a body k)
        have hpref := star_left_E0 ge hstart hbodySteps
        cases hout with
        | Out_break_or_return_B =>
            cases hmatch
            exact ⟨.State f .Sskip k e m',
              star_right_E0 ge hpref (Or.inr (.step_break_dowhile f a body k e m')),
              .osm_normal⟩
        | Out_break_or_return_R result =>
            cases hmatch with
            | osm_return_none k' hcont =>
                exact ⟨_, hpref, .osm_return_none k'
                  (by simpa [call_cont] using hcont)⟩
            | osm_return_some value ty k' hcont =>
                exact ⟨_, hpref, .osm_return_some value ty k'
                  (by simpa [call_cont] using hcont)⟩
  case exec_Sdowhile_loop =>
        intro e m body a t₁ m₁ out₁ t₂ m₂ v t₃ m₃ out hbody hcontinue htest hbool hloop
          ihbody ihtest ihloop f k
        have hstart : Cstrategy.step ge
            (.State f (.Sdowhile a body) k e m) E0
            (.State f body (.Kdowhile1 a body k) e m) :=
          Or.inr (.step_dowhile f a body k e m)
        obtain ⟨S₁, hbodySteps, hbodyMatch⟩ := ihbody f
          (.Kdowhile1 a body k)
        have hnext : Cstrategy.step ge S₁ E0
            (.ExprState f a (.Kdowhile2 a body k) e m₁) := by
          cases hcontinue <;> cases hbodyMatch
          · exact Or.inr (.step_skip_or_continue_dowhile f .Sskip a body k e m₁
              (Or.inl rfl))
          · exact Or.inr (.step_skip_or_continue_dowhile f .Scontinue a body k e m₁
              (Or.inr rfl))
        have htestSteps := eval_expression_to_steps_core ge htest f
          (.Kdowhile2 a body k)
        have hrepeat : Cstrategy.step ge
            (.ExprState f (.Eval v (typeof a)) (.Kdowhile2 a body k) e m₂) E0
            (.State f (.Sdowhile a body) k e m₂) :=
          Or.inr (.step_dowhile_true f v (typeof a) a body k e m₂ hbool)
        obtain ⟨S₂, hloopSteps, hmatch⟩ := ihloop f k
        have hpref₁ := star_left_E0 ge hstart (star_right_E0 ge hbodySteps hnext)
        have hpref₂ := Smallstep.star_trans Cstrategy.step hpref₁
          (star_right_E0 ge htestSteps hrepeat) rfl
        exact ⟨S₂, Smallstep.star_trans Cstrategy.step
          (t := t₁ ** t₂ ** t₃) hpref₂ hloopSteps
          (Eapp_assoc t₁ t₂ t₃).symm, hmatch⟩
  case exec_Sfor_start =>
        intro e m body init test next out m₁ m₂ t₁ t₂ hinit hloop ihinit ihloop f k
        by_cases hskip : init = .Sskip
        · subst init
          cases hinit
          exact ihloop f k
        · obtain ⟨S₁, hinitSteps, hinitMatch⟩ := ihinit f
            (.Kseq (.Sfor .Sskip test next body) k)
          cases hinitMatch
          obtain ⟨S₂, hloopSteps, hmatch⟩ := ihloop f k
          have hstart : Cstrategy.step ge
              (.State f (.Sfor init test next body) k e m) E0
              (.State f init (.Kseq (.Sfor .Sskip test next body) k) e m) :=
            Or.inr (.step_for_start f init test next body k e m hskip)
          have hnext : Cstrategy.step ge
              (.State f .Sskip (.Kseq (.Sfor .Sskip test next body) k) e m₁) E0
              (.State f (.Sfor .Sskip test next body) k e m₁) :=
            Or.inr (.step_skip_seq f (.Sfor .Sskip test next body) k e m₁)
          exact ⟨S₂, star_left_E0 ge hstart
            (Smallstep.star_trans Cstrategy.step
              (star_right_E0 ge hinitSteps hnext) hloopSteps rfl), hmatch⟩
  case exec_Sfor_false =>
        intro e m body test next t m' v htest hbool ihtest f k
        have hstart : Cstrategy.step ge
            (.State f (.Sfor .Sskip test next body) k e m) E0
            (.ExprState f test (.Kfor2 test next body k) e m) :=
          Or.inr (.step_for f test next body k e m)
        have htestSteps := eval_expression_to_steps_core ge htest f
          (.Kfor2 test next body k)
        have hstop : Cstrategy.step ge
            (.ExprState f (.Eval v (typeof test)) (.Kfor2 test next body k) e m') E0
            (.State f .Sskip k e m') :=
          Or.inr (.step_for_false f v (typeof test) test next body k e m' hbool)
        exact ⟨.State f .Sskip k e m',
          star_right_E0 ge (star_left_E0 ge hstart htestSteps) hstop,
          .osm_normal⟩
  case exec_Sfor_stop =>
        intro e m body test next t₁ m₁ v t₂ m₂ out₁ out htest hbool hbody hout ihtest ihbody f k
        have hstart : Cstrategy.step ge
            (.State f (.Sfor .Sskip test next body) k e m) E0
            (.ExprState f test (.Kfor2 test next body k) e m) :=
          Or.inr (.step_for f test next body k e m)
        have htestSteps := eval_expression_to_steps_core ge htest f
          (.Kfor2 test next body k)
        have htrue : Cstrategy.step ge
            (.ExprState f (.Eval v (typeof test)) (.Kfor2 test next body k) e m₁) E0
            (.State f body (.Kfor3 test next body k) e m₁) :=
          Or.inr (.step_for_true f v (typeof test) test next body k e m₁ hbool)
        obtain ⟨S, hbodySteps, hmatch⟩ := ihbody f
          (.Kfor3 test next body k)
        have hpref := Smallstep.star_trans Cstrategy.step
          (star_right_E0 ge (star_left_E0 ge hstart htestSteps) htrue)
          hbodySteps rfl
        cases hout with
        | Out_break_or_return_B =>
            cases hmatch
            exact ⟨.State f .Sskip k e m₂,
              star_right_E0 ge hpref (Or.inr (.step_break_for3 f test next body k e m₂)),
              .osm_normal⟩
        | Out_break_or_return_R result =>
            cases hmatch with
            | osm_return_none k' hcont =>
                exact ⟨_, hpref, .osm_return_none k'
                  (by simpa [call_cont] using hcont)⟩
            | osm_return_some value ty k' hcont =>
                exact ⟨_, hpref, .osm_return_some value ty k'
                  (by simpa [call_cont] using hcont)⟩
  case exec_Sfor_loop =>
        intro e m body test next t₁ m₁ v t₂ m₂ out₁ t₃ m₃ t₄ m₄ out htest hbool hbody
          hcontinue hnext hloop ihtest ihbody ihnext ihloop f k
        have hstart : Cstrategy.step ge
            (.State f (.Sfor .Sskip test next body) k e m) E0
            (.ExprState f test (.Kfor2 test next body k) e m) :=
          Or.inr (.step_for f test next body k e m)
        have htestSteps := eval_expression_to_steps_core ge htest f
          (.Kfor2 test next body k)
        have htrue : Cstrategy.step ge
            (.ExprState f (.Eval v (typeof test)) (.Kfor2 test next body k) e m₁) E0
            (.State f body (.Kfor3 test next body k) e m₁) :=
          Or.inr (.step_for_true f v (typeof test) test next body k e m₁ hbool)
        obtain ⟨S₁, hbodySteps, hbodyMatch⟩ := ihbody f
          (.Kfor3 test next body k)
        have htoNext : Cstrategy.step ge S₁ E0
            (.State f next (.Kfor4 test next body k) e m₂) := by
          cases hcontinue <;> cases hbodyMatch
          · exact Or.inr (.step_skip_or_continue_for3 f .Sskip test next body k e m₂
              (Or.inl rfl))
          · exact Or.inr (.step_skip_or_continue_for3 f .Scontinue test next body k e m₂
              (Or.inr rfl))
        obtain ⟨S₂, hnextSteps, hnextMatch⟩ := ihnext f
          (.Kfor4 test next body k)
        cases hnextMatch
        have hrepeat : Cstrategy.step ge
            (.State f .Sskip (.Kfor4 test next body k) e m₃) E0
            (.State f (.Sfor .Sskip test next body) k e m₃) :=
          Or.inr (.step_skip_for4 f test next body k e m₃)
        obtain ⟨S₃, hloopSteps, hmatch⟩ := ihloop f k
        have hpref₁ := Smallstep.star_trans Cstrategy.step
          (star_right_E0 ge (star_left_E0 ge hstart htestSteps) htrue)
          (star_right_E0 ge hbodySteps htoNext) rfl
        have hpref₂ := Smallstep.star_trans Cstrategy.step
          (t := t₁ ** t₂ ** t₃) hpref₁
          (star_right_E0 ge hnextSteps hrepeat) (Eapp_assoc t₁ t₂ t₃).symm
        exact ⟨S₃, Smallstep.star_trans Cstrategy.step
          (t := t₁ ** t₂ ** t₃ ** t₄) hpref₂ hloopSteps
          (by simp only [Eapp_assoc]), hmatch⟩
  case exec_Sswitch =>
        intro e m a sl t₁ m₁ v n t₂ m₂ out hexpr harg hbody ihexpr ihbody f k
        have hstart : Cstrategy.step ge
            (.State f (.Sswitch a sl) k e m) E0
            (.ExprState f a (.Kswitch1 sl k) e m) :=
          Or.inr (.step_switch f a sl k e m)
        have hexprSteps := eval_expression_to_steps_core ge hexpr f
          (.Kswitch1 sl k)
        have hselect : Cstrategy.step ge
            (.ExprState f (.Eval v (typeof a)) (.Kswitch1 sl k) e m₁) E0
            (.State f (seq_of_labeled_statement (select_switch n sl))
              (.Kswitch2 k) e m₁) :=
          Or.inr (.step_expr_switch f (typeof a) sl k e m₁ v n harg)
        obtain ⟨S, hbodySteps, hmatch⟩ := ihbody f
          (.Kswitch2 k)
        have hpref := Smallstep.star_trans Cstrategy.step
          (star_right_E0 ge (star_left_E0 ge hstart hexprSteps) hselect)
          hbodySteps rfl
        cases hmatch with
        | osm_normal =>
            exact ⟨.State f .Sskip k e m₂,
              star_right_E0 ge hpref
                (Or.inr (.step_skip_break_switch f .Sskip k e m₂ (Or.inl rfl))),
              .osm_normal⟩
        | osm_break =>
            exact ⟨.State f .Sskip k e m₂,
              star_right_E0 ge hpref
                (Or.inr (.step_skip_break_switch f .Sbreak k e m₂ (Or.inr rfl))),
              .osm_normal⟩
        | osm_continue =>
            exact ⟨.State f .Scontinue k e m₂,
              star_right_E0 ge hpref (Or.inr (.step_continue_switch f k e m₂)),
              .osm_continue⟩
        | osm_return_none k' hcont =>
            exact ⟨_, hpref, .osm_return_none k'
              (by simpa [call_cont] using hcont)⟩
        | osm_return_some value ty k' hcont =>
            exact ⟨_, hpref, .osm_return_some value ty k'
              (by simpa [call_cont] using hcont)⟩

  all_goals intros <;> trivial


private theorem eval_funcall_to_steps_core [ExternalCalls]
    (ge : Csem.genv) {m : Mem} {fd : fundef} {args : List Val}
    {t : Trace} {m' : Mem} {res : Val}
    (heval : eval_funcall ge m fd args t m' res) (k : cont)
    (hcall : is_call_cont k) :
    Smallstep.Star Cstrategy.step ge (.Callstate fd args k m) t
      (.Returnstate res k m') := by
  revert k
  apply eval_funcall.rec
    (motive_1 := fun _ _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ _ => True)
    (motive_5 := fun m fd args t m' res _ => ∀ k, is_call_cont k →
      Smallstep.Star Cstrategy.step ge (.Callstate fd args k m) t
        (.Returnstate res k m'))
    (t := heval)
  case eval_funcall_internal =>
        intro m fn args t e m₁ m₂ m₃ out res m' hnorepet halloc hbind hbody hresult hfree ihbody k hcall
        obtain ⟨S, hbodySteps, hmatch⟩ := exec_stmt_to_steps_core ge hbody fn k
        have henter : Cstrategy.step ge
            (.Callstate (.Internal fn) args k m) E0
            (.State fn fn.fn_body k e m₂) :=
          Or.inr (.step_internal_function fn args k m e m₁ m₂
            hnorepet halloc hbind)
        have hfinish : Smallstep.Star Cstrategy.step ge S E0
            (.Returnstate res k m') := by
          cases hmatch with
          | osm_normal =>
              cases hty : fn.fn_return <;>
                simp [outcome_result_value, hty] at hresult
              subst res
              exact Smallstep.star_one Cstrategy.step
                (Or.inr (.step_skip_call fn k e m₃ m' hcall hfree))
          | osm_break => simp [outcome_result_value] at hresult
          | osm_continue => simp [outcome_result_value] at hresult
          | osm_return_none k' hcont =>
              cases hty : fn.fn_return <;>
                simp [outcome_result_value, hty] at hresult
              subst res
              have hk : call_cont k' = k :=
                hcont.trans (is_call_cont_call_cont k hcall)
              rw [← hk]
              exact Smallstep.star_one Cstrategy.step
                (Or.inr (.step_return_0 fn k' e m₃ m' hfree))
          | osm_return_some value ty k' hcont =>
              rcases hresult with ⟨_, hcast⟩
              have hk : call_cont k' = k :=
                hcont.trans (is_call_cont_call_cont k hcall)
              rw [← hk]
              exact Smallstep.star_one Cstrategy.step
                (Or.inr (.step_return_2 fn value ty k' e m₃ res m'
                  hcast hfree))
        exact star_left_E0 ge henter
          (Smallstep.star_trans Cstrategy.step hbodySteps hfinish
            (E0_right t).symm)
  case eval_funcall_external =>
        intro m ef targs tres cconv args t res m' hext k hcall
        exact Smallstep.star_one Cstrategy.step
          (Or.inr (.step_external_function ef targs tres cconv args k m res t m'
            hext))

  all_goals intros <;> trivial

theorem bigstep_to_steps [ExternalCalls] (ge : Csem.genv) :
    (∀ e m a t m' v, eval_expression ge e m a t m' v → ∀ f k,
      Smallstep.Star Cstrategy.step ge (.ExprState f a k e m) t
        (.ExprState f (.Eval v (typeof a)) k e m')) ∧
    (∀ e m K a t m' a', eval_expr ge e m K a t m' a' → ∀ C f k,
      leftcontext K .RV C → simple a' = true ∧ typeof a' = typeof a ∧
        Smallstep.Star Cstrategy.step ge (.ExprState f (C a) k e m) t
          (.ExprState f (C a') k e m')) ∧
    (∀ e m al t m' al', eval_exprlist ge e m al t m' al' →
      ∀ a₁ al₂ ty C f k, leftcontext .RV .RV C → simple a₁ = true →
        simplelist al₂ = true → simplelist al' = true ∧
          Smallstep.Star Cstrategy.step ge
            (.ExprState f (C (.Ecall a₁ (exprlist_app al₂ al) ty)) k e m) t
            (.ExprState f (C (.Ecall a₁ (exprlist_app al₂ al') ty)) k e m')) ∧
    (∀ e m s t m' out, exec_stmt ge e m s t m' out → ∀ f k,
      ∃ S, Smallstep.Star Cstrategy.step ge (.State f s k e m) t S ∧
        outcome_state_match e m' f k out S) ∧
    (∀ m fd args t m' res, eval_funcall ge m fd args t m' res → ∀ k,
      is_call_cont k →
        Smallstep.Star Cstrategy.step ge (.Callstate fd args k m) t
          (.Returnstate res k m')) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e m a t m' v heval f k
    exact eval_expression_to_steps_core ge heval f k
  · intro e m K a t m' a' heval C f k hctx
    exact eval_expr_to_steps_core ge heval C f k hctx
  · intro e m al t m' al' heval a₁ al₂ ty C f k hctx ha₁ hal₂
    exact eval_exprlist_to_steps_core ge heval a₁ al₂ ty C f k hctx ha₁ hal₂
  · intro e m s t m' out hexec f k
    exact exec_stmt_to_steps_core ge hexec f k
  · intro m fd args t m' res heval k hcall
    exact eval_funcall_to_steps_core ge heval k hcall

theorem eval_expression_to_steps [ExternalCalls] (ge : Csem.genv)
    (e : env) (m : Mem) (a : expr) (t : Trace) (m' : Mem) (v : Val)
    (heval : eval_expression ge e m a t m' v) (f : function) (k : cont) :
    Smallstep.Star Cstrategy.step ge (.ExprState f a k e m) t
      (.ExprState f (.Eval v (typeof a)) k e m') :=
  (bigstep_to_steps ge).1 e m a t m' v heval f k

theorem eval_expr_to_steps [ExternalCalls] (ge : Csem.genv)
    (e : env) (m : Mem) (K : kind) (a : expr) (t : Trace) (m' : Mem)
    (a' : expr) (heval : eval_expr ge e m K a t m' a')
    (C : expr → expr) (f : function) (k : cont)
    (hctx : leftcontext K .RV C) :
    simple a' = true ∧ typeof a' = typeof a ∧
      Smallstep.Star Cstrategy.step ge (.ExprState f (C a) k e m) t
        (.ExprState f (C a') k e m') :=
  (bigstep_to_steps ge).2.1 e m K a t m' a' heval C f k hctx

theorem eval_exprlist_to_steps [ExternalCalls] (ge : Csem.genv)
    (e : env) (m : Mem) (al : exprlist) (t : Trace) (m' : Mem)
    (al' : exprlist) (heval : eval_exprlist ge e m al t m' al')
    (a₁ : expr) (al₂ : exprlist) (ty : Ctypes.type) (C : expr → expr)
    (f : function) (k : cont) (hctx : leftcontext .RV .RV C)
    (ha₁ : simple a₁ = true) (hal₂ : simplelist al₂ = true) :
    simplelist al' = true ∧
      Smallstep.Star Cstrategy.step ge
        (.ExprState f (C (.Ecall a₁ (exprlist_app al₂ al) ty)) k e m) t
        (.ExprState f (C (.Ecall a₁ (exprlist_app al₂ al') ty)) k e m') :=
  (bigstep_to_steps ge).2.2.1 e m al t m' al' heval
    a₁ al₂ ty C f k hctx ha₁ hal₂

theorem exec_stmt_to_steps [ExternalCalls] (ge : Csem.genv)
    (e : env) (m : Mem) (s : statement) (t : Trace) (m' : Mem)
    (out : outcome) (hexec : exec_stmt ge e m s t m' out)
    (f : function) (k : cont) :
    ∃ S, Smallstep.Star Cstrategy.step ge (.State f s k e m) t S ∧
      outcome_state_match e m' f k out S :=
  (bigstep_to_steps ge).2.2.2.1 e m s t m' out hexec f k

theorem eval_funcall_to_steps [ExternalCalls] (ge : Csem.genv)
    (m : Mem) (fd : fundef) (args : List Val) (t : Trace) (m' : Mem)
    (res : Val) (heval : eval_funcall ge m fd args t m' res)
    (k : cont) (hcall : is_call_cont k) :
    Smallstep.Star Cstrategy.step ge (.Callstate fd args k m) t
      (.Returnstate res k m') :=
  (bigstep_to_steps ge).2.2.2.2 m fd args t m' res heval k hcall

mutual
  def esize : expr → Nat
    | .Eloc .. | .Evar .. | .Esizeof .. | .Ealignof .. => 1
    | .Eval .. => 0
    | .Ederef r _ | .Efield r _ _ | .Evalof r _ | .Eaddrof r _
    | .Eunop _ r _ | .Ecast r _ | .Eseqand r _ _ | .Eseqor r _ _
    | .Econdition r _ _ _ | .Epostincr _ r _ | .Eparen r _ _ =>
        esize r + 1
    | .Ebinop _ r₁ r₂ _ | .Eassign r₁ r₂ _
    | .Eassignop _ r₁ r₂ _ _ | .Ecomma r₁ r₂ _ =>
        esize r₁ + esize r₂ + 1
    | .Ecall r rl _ => esize r + esizelist rl + 1
    | .Ebuiltin _ _ rl _ => esizelist rl + 1

  def esizelist : exprlist → Nat
    | .Enil => 0
    | .Econs r rl => esize r + esizelist rl + 1
end

theorem leftcontext_size (kfrom kto : kind) (C : expr → expr)
    (hctx : leftcontext kfrom kto C) (e₁ e₂ : expr)
    (hlt : esize e₁ < esize e₂) : esize (C e₁) < esize (C e₂) := by
  exact @leftcontext.rec kfrom
    (fun _ C _ => ∀ e₁ e₂, esize e₁ < esize e₂ →
      esize (C e₁) < esize (C e₂))
    (fun C _ => ∀ e₁ e₂, esize e₁ < esize e₂ →
      esizelist (C e₁) < esizelist (C e₂))
    (fun _ _ h => h)
    (fun _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esizelist] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esizelist] at hh ⊢; omega)
    kto C hctx e₁ e₂ hlt

theorem leftcontextlist_size (kfrom : kind) (C : expr → exprlist)
    (hctx : leftcontextlist kfrom C) (e₁ e₂ : expr)
    (hlt : esize e₁ < esize e₂) :
    esizelist (C e₁) < esizelist (C e₂) := by
  exact @leftcontextlist.rec kfrom
    (fun _ C _ => ∀ e₁ e₂, esize e₁ < esize e₂ →
      esize (C e₁) < esize (C e₂))
    (fun C _ => ∀ e₁ e₂, esize e₁ < esize e₂ →
      esizelist (C e₁) < esizelist (C e₂))
    (fun _ _ h => h)
    (fun _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esizelist] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esizelist] at hh ⊢; omega)
    C hctx e₁ e₂ hlt

private inductive evalinf_cfg [ExternalCalls] (ge : Csem.genv) :
    Nat → state → TraceInf → Prop where
  | func (m fd args k T)
      (h : evalinf_funcall ge m fd args T) :
      evalinf_cfg ge 0 (.Callstate fd args k m) T
  | stmt (e m s f k T)
      (h : execinf_stmt ge e m s T) :
      evalinf_cfg ge 0 (.State f s k e m) T
  | expr (e m K a C f k T)
      (h : evalinf_expr ge e m K a T)
      (hctx : leftcontext K .RV C) :
      evalinf_cfg ge (esize a) (.ExprState f (C a) k e m) T
  | exprlist (e m al C f k a₁ al₂ ty T)
      (h : evalinf_exprlist ge e m al T)
      (hctx : leftcontext .RV .RV C)
      (hfirst : simple a₁ = true)
      (hprefix : simplelist al₂ = true) :
      evalinf_cfg ge (esizelist al)
        (.ExprState f (C (.Ecall a₁ (exprlist_app al₂ al) ty)) k e m) T

private theorem outcome_state_match_normal_or_continue
    (e : env) (m : Mem) (f : function) (k : cont)
    {out : outcome} {S : state}
    (hcontinue : out_normal_or_continue out)
    (hmatch : outcome_state_match e m f k out S) :
    ∃ s₀, (s₀ = .Sskip ∨ s₀ = .Scontinue) ∧
      S = .State f s₀ k e m := by
  cases hcontinue with
  | Out_normal_or_continue_N =>
      cases hmatch
      exact ⟨.Sskip, Or.inl rfl, rfl⟩
  | Out_normal_or_continue_C =>
      cases hmatch
      exact ⟨.Scontinue, Or.inr rfl, rfl⟩

theorem evalinf_funcall_steps [ExternalCalls] (ge : Csem.genv)
    (m : Mem) (fd : fundef) (args : List Val) (T : TraceInf) (k : cont)
    (hdiv : evalinf_funcall ge m fd args T) :
    Smallstep.ForeverN Cstrategy.step Nat.lt ge 0 (.Callstate fd args k m) T := by
  let eval_expression_to_steps := Cstrategy.eval_expression_to_steps ge
  let eval_expr_to_steps := Cstrategy.eval_expr_to_steps ge
  let eval_exprlist_to_steps := Cstrategy.eval_exprlist_to_steps ge
  let exec_stmt_to_steps := Cstrategy.exec_stmt_to_steps ge
  apply Smallstep.ForeverN.coinduct Cstrategy.step Nat.lt ge (evalinf_cfg ge)
  · intro n state T hcfg
    cases hcfg with
    | func m fd args k T h =>
        cases h
        case evalinf_funcall_internal f e m₁ m₂ hnorepet halloc hbind hbody =>
          exact Or.inr ⟨.State f f.fn_body k e m₂, E0, 0, T,
            Smallstep.plus_one Cstrategy.step (Or.inr
              (.step_internal_function f args k m e m₁ m₂
                hnorepet halloc hbind)),
            .stmt e m₂ f.fn_body f k T hbody,
            (E0_left_inf T).symm⟩
    | stmt e m s f k T h =>
        cases h
        case execinf_Sdo a hexpr =>
          exact Or.inr ⟨.ExprState f a (.Kdo k) e m, E0, esize a, T,
            Smallstep.plus_one Cstrategy.step
              (Or.inr (.step_do_1 f a k e m)),
            .expr e m .RV a (fun x => x) f (.Kdo k) T hexpr
              (.lctx_top .RV),
            (E0_left_inf T).symm⟩
        case execinf_Sseq_1 s₁ s₂ hfirst =>
          exact Or.inr ⟨.State f s₁ (.Kseq s₂ k) e m, E0, 0, T,
            Smallstep.plus_one Cstrategy.step
              (Or.inr (.step_seq f s₁ s₂ k e m)),
            .stmt e m s₁ f (.Kseq s₂ k) T hfirst,
            (E0_left_inf T).symm⟩
        case execinf_Sseq_2 s₁ s₂ t₁ m₁ T hsecond hfirst =>
          obtain ⟨S, hsteps, hmatch⟩ :=
            exec_stmt_to_steps e m s₁ t₁ m₁ .Out_normal hfirst f
              (.Kseq s₂ k)
          cases hmatch
          have htail := Smallstep.star_right Cstrategy.step hsteps
            (Or.inr (.step_skip_seq f s₂ k e m₁)) (E0_right t₁).symm
          have hplus : Smallstep.Plus Cstrategy.step ge
              (.State f (.Ssequence s₁ s₂) k e m) t₁
              (.State f s₂ k e m₁) :=
            .left (Or.inr (.step_seq f s₁ s₂ k e m)) htail
              (E0_left t₁).symm
          exact Or.inr ⟨.State f s₂ k e m₁, t₁, 0, T, hplus,
            .stmt e m₁ s₂ f k T hsecond, rfl⟩
        case execinf_Sifthenelse_test a s₁ s₂ htest =>
          exact Or.inr ⟨.ExprState f a (.Kifthenelse s₁ s₂ k) e m,
            E0, esize a, T,
            Smallstep.plus_one Cstrategy.step
              (Or.inr (.step_ifthenelse_1 f a s₁ s₂ k e m)),
            .expr e m .RV a (fun x => x) f (.Kifthenelse s₁ s₂ k) T
              htest (.lctx_top .RV),
            (E0_left_inf T).symm⟩
        case execinf_Sifthenelse a s₁ s₂ t₁ m₁ v₁ T b hbool hbranch
            htest =>
          have hsteps := eval_expression_to_steps e m a t₁ m₁ v₁ htest f
            (.Kifthenelse s₁ s₂ k)
          have htail := Smallstep.star_right Cstrategy.step hsteps
            (Or.inr (.step_ifthenelse_2 f v₁ (typeof a) s₁ s₂ k e m₁ b
              hbool)) (E0_right t₁).symm
          have hplus : Smallstep.Plus Cstrategy.step ge
              (.State f (.Sifthenelse a s₁ s₂) k e m) t₁
              (.State f (if b then s₁ else s₂) k e m₁) :=
            .left (Or.inr (.step_ifthenelse_1 f a s₁ s₂ k e m)) htail
              (E0_left t₁).symm
          exact Or.inr ⟨.State f (if b then s₁ else s₂) k e m₁,
            t₁, 0, T, hplus,
            .stmt e m₁ (if b then s₁ else s₂) f k T hbranch, rfl⟩
        case execinf_Sreturn_some a hexpr =>
          exact Or.inr ⟨.ExprState f a (.Kreturn k) e m, E0, esize a, T,
            Smallstep.plus_one Cstrategy.step
              (Or.inr (.step_return_1 f a k e m)),
            .expr e m .RV a (fun x => x) f (.Kreturn k) T hexpr
              (.lctx_top .RV),
            (E0_left_inf T).symm⟩
        case execinf_Swhile_test a body htest =>
          exact Or.inr ⟨.ExprState f a (.Kwhile1 a body k) e m,
            E0, esize a, T,
            Smallstep.plus_one Cstrategy.step
              (Or.inr (.step_while f a body k e m)),
            .expr e m .RV a (fun x => x) f (.Kwhile1 a body k) T htest
              (.lctx_top .RV),
            (E0_left_inf T).symm⟩
        case execinf_Swhile_body a body t₁ m₁ v T hbool hbody htest =>
          have hsteps := eval_expression_to_steps e m a t₁ m₁ v htest f
            (.Kwhile1 a body k)
          have htail := Smallstep.star_right Cstrategy.step hsteps
            (Or.inr (.step_while_true f v (typeof a) a body k e m₁ hbool))
            (E0_right t₁).symm
          have hplus : Smallstep.Plus Cstrategy.step ge
              (.State f (.Swhile a body) k e m) t₁
              (.State f body (.Kwhile2 a body k) e m₁) :=
            .left (Or.inr (.step_while f a body k e m)) htail
              (E0_left t₁).symm
          exact Or.inr ⟨.State f body (.Kwhile2 a body k) e m₁,
            t₁, 0, T, hplus,
            .stmt e m₁ body f (.Kwhile2 a body k) T hbody, rfl⟩
        case execinf_Swhile_loop a body t₁ m₁ v t₂ m₂ out₁ T hbool
            hcontinue hbody hloop htest =>
          have htestSteps := eval_expression_to_steps e m a t₁ m₁ v htest f
            (.Kwhile1 a body k)
          have htestThen := Smallstep.star_right Cstrategy.step htestSteps
            (Or.inr (.step_while_true f v (typeof a) a body k e m₁ hbool))
            (E0_right t₁).symm
          obtain ⟨S, hbodySteps, hmatch⟩ :=
            exec_stmt_to_steps e m₁ body t₂ m₂ out₁ hbody f
              (.Kwhile2 a body k)
          obtain ⟨s₀, hkind, rfl⟩ :=
            outcome_state_match_normal_or_continue e m₂ f
              (.Kwhile2 a body k) hcontinue hmatch
          have hthrough := Smallstep.star_trans Cstrategy.step htestThen hbodySteps
            (t := t₁ ** t₂) rfl
          have htail := Smallstep.star_right Cstrategy.step hthrough
            (Or.inr (.step_skip_or_continue_while f s₀ a body k e m₂ hkind))
            (E0_right (t₁ ** t₂)).symm
          have hplus : Smallstep.Plus Cstrategy.step ge
              (.State f (.Swhile a body) k e m) (t₁ ** t₂)
              (.State f (.Swhile a body) k e m₂) :=
            .left (Or.inr (.step_while f a body k e m)) htail
              (E0_left (t₁ ** t₂)).symm
          exact Or.inr ⟨.State f (.Swhile a body) k e m₂,
            t₁ ** t₂, 0, T, hplus,
            .stmt e m₂ (.Swhile a body) f k T hloop,
            (Eappinf_assoc t₁ t₂ T).symm⟩
        case execinf_Sdowhile_body body a hbody =>
          exact Or.inr ⟨.State f body (.Kdowhile1 a body k) e m,
            E0, 0, T,
            Smallstep.plus_one Cstrategy.step
              (Or.inr (.step_dowhile f a body k e m)),
            .stmt e m body f (.Kdowhile1 a body k) T hbody,
            (E0_left_inf T).symm⟩
        case execinf_Sdowhile_test body a t₁ m₁ out₁ T hcontinue htest
            hbody =>
          obtain ⟨S, hbodySteps, hmatch⟩ :=
            exec_stmt_to_steps e m body t₁ m₁ out₁ hbody f
              (.Kdowhile1 a body k)
          obtain ⟨s₀, hkind, rfl⟩ :=
            outcome_state_match_normal_or_continue e m₁ f
              (.Kdowhile1 a body k) hcontinue hmatch
          have htail := Smallstep.star_right Cstrategy.step hbodySteps
            (Or.inr (.step_skip_or_continue_dowhile f s₀ a body k e m₁
              hkind)) (E0_right t₁).symm
          have hplus : Smallstep.Plus Cstrategy.step ge
              (.State f (.Sdowhile a body) k e m) t₁
              (.ExprState f a (.Kdowhile2 a body k) e m₁) :=
            .left (Or.inr (.step_dowhile f a body k e m)) htail
              (E0_left t₁).symm
          exact Or.inr ⟨.ExprState f a (.Kdowhile2 a body k) e m₁,
            t₁, esize a, T, hplus,
            .expr e m₁ .RV a (fun x => x) f (.Kdowhile2 a body k) T
              htest (.lctx_top .RV),
            rfl⟩
        case execinf_Sdowhile_loop body a t₁ m₁ out₁ t₂ m₂ v T hcontinue
            hbool htest hloop hbody =>
          obtain ⟨S, hbodySteps, hmatch⟩ :=
            exec_stmt_to_steps e m body t₁ m₁ out₁ hbody f
              (.Kdowhile1 a body k)
          obtain ⟨s₀, hkind, rfl⟩ :=
            outcome_state_match_normal_or_continue e m₁ f
              (.Kdowhile1 a body k) hcontinue hmatch
          have hbodyThen := Smallstep.star_right Cstrategy.step hbodySteps
            (Or.inr (.step_skip_or_continue_dowhile f s₀ a body k e m₁
              hkind)) (E0_right t₁).symm
          have htestSteps := eval_expression_to_steps e m₁ a t₂ m₂ v htest f
            (.Kdowhile2 a body k)
          have hthrough := Smallstep.star_trans Cstrategy.step hbodyThen htestSteps
            (t := t₁ ** t₂) rfl
          have htail := Smallstep.star_right Cstrategy.step hthrough
            (Or.inr (.step_dowhile_true f v (typeof a) a body k e m₂ hbool))
            (E0_right (t₁ ** t₂)).symm
          have hplus : Smallstep.Plus Cstrategy.step ge
              (.State f (.Sdowhile a body) k e m) (t₁ ** t₂)
              (.State f (.Sdowhile a body) k e m₂) :=
            .left (Or.inr (.step_dowhile f a body k e m)) htail
              (E0_left (t₁ ** t₂)).symm
          exact Or.inr ⟨.State f (.Sdowhile a body) k e m₂,
            t₁ ** t₂, 0, T, hplus,
            .stmt e m₂ (.Sdowhile a body) f k T hloop,
            (Eappinf_assoc t₁ t₂ T).symm⟩
        case execinf_Sfor_start_1 body a₁ a₂ a₃ hstart =>
          have hnskip : a₁ ≠ .Sskip := by
            intro heq
            subst a₁
            cases hstart
          exact Or.inr ⟨.State f a₁ (.Kseq (.Sfor .Sskip a₂ a₃ body) k)
              e m, E0, 0, T,
            Smallstep.plus_one Cstrategy.step
              (Or.inr (.step_for_start f a₁ a₂ a₃ body k e m hnskip)),
            .stmt e m a₁ f (.Kseq (.Sfor .Sskip a₂ a₃ body) k) T hstart,
            (E0_left_inf T).symm⟩
        case execinf_Sfor_start_2 body a₁ a₂ a₃ m₁ t₁ T hnonskip hloop
            hstart =>
          obtain ⟨S, hstartSteps, hmatch⟩ :=
            exec_stmt_to_steps e m a₁ t₁ m₁ .Out_normal hstart f
              (.Kseq (.Sfor .Sskip a₂ a₃ body) k)
          cases hmatch
          have htail := Smallstep.star_right Cstrategy.step hstartSteps
            (Or.inr (.step_skip_seq f (.Sfor .Sskip a₂ a₃ body) k e m₁))
            (E0_right t₁).symm
          have hplus : Smallstep.Plus Cstrategy.step ge
              (.State f (.Sfor a₁ a₂ a₃ body) k e m) t₁
              (.State f (.Sfor .Sskip a₂ a₃ body) k e m₁) :=
            .left (Or.inr
              (.step_for_start f a₁ a₂ a₃ body k e m hnonskip)) htail
              (E0_left t₁).symm
          exact Or.inr ⟨.State f (.Sfor .Sskip a₂ a₃ body) k e m₁,
            t₁, 0, T, hplus,
            .stmt e m₁ (.Sfor .Sskip a₂ a₃ body) f k T hloop, rfl⟩
        case execinf_Sfor_test body a₂ a₃ htest =>
          exact Or.inr ⟨.ExprState f a₂ (.Kfor2 a₂ a₃ body k) e m,
            E0, esize a₂, T,
            Smallstep.plus_one Cstrategy.step
              (Or.inr (.step_for f a₂ a₃ body k e m)),
            .expr e m .RV a₂ (fun x => x) f (.Kfor2 a₂ a₃ body k) T
              htest (.lctx_top .RV),
            (E0_left_inf T).symm⟩
        case execinf_Sfor_body body a₂ a₃ t₁ m₁ v T hbool hbody htest =>
          have htestSteps := eval_expression_to_steps e m a₂ t₁ m₁ v htest f
            (.Kfor2 a₂ a₃ body k)
          have htail := Smallstep.star_right Cstrategy.step htestSteps
            (Or.inr (.step_for_true f v (typeof a₂) a₂ a₃ body k e m₁
              hbool)) (E0_right t₁).symm
          have hplus : Smallstep.Plus Cstrategy.step ge
              (.State f (.Sfor .Sskip a₂ a₃ body) k e m) t₁
              (.State f body (.Kfor3 a₂ a₃ body k) e m₁) :=
            .left (Or.inr (.step_for f a₂ a₃ body k e m)) htail
              (E0_left t₁).symm
          exact Or.inr ⟨.State f body (.Kfor3 a₂ a₃ body k) e m₁,
            t₁, 0, T, hplus,
            .stmt e m₁ body f (.Kfor3 a₂ a₃ body k) T hbody, rfl⟩
        case execinf_Sfor_next body a₂ a₃ t₁ m₁ v t₂ m₂ out₁ T hbool
            hcontinue hbody hnext htest =>
          have htestSteps := eval_expression_to_steps e m a₂ t₁ m₁ v htest f
            (.Kfor2 a₂ a₃ body k)
          have htestThen := Smallstep.star_right Cstrategy.step htestSteps
            (Or.inr (.step_for_true f v (typeof a₂) a₂ a₃ body k e m₁
              hbool)) (E0_right t₁).symm
          obtain ⟨S, hbodySteps, hmatch⟩ :=
            exec_stmt_to_steps e m₁ body t₂ m₂ out₁ hbody f
              (.Kfor3 a₂ a₃ body k)
          obtain ⟨s₀, hkind, rfl⟩ :=
            outcome_state_match_normal_or_continue e m₂ f
              (.Kfor3 a₂ a₃ body k) hcontinue hmatch
          have hthrough := Smallstep.star_trans Cstrategy.step htestThen hbodySteps
            (t := t₁ ** t₂) rfl
          have htail := Smallstep.star_right Cstrategy.step hthrough
            (Or.inr (.step_skip_or_continue_for3 f s₀ a₂ a₃ body k e m₂
              hkind)) (E0_right (t₁ ** t₂)).symm
          have hplus : Smallstep.Plus Cstrategy.step ge
              (.State f (.Sfor .Sskip a₂ a₃ body) k e m) (t₁ ** t₂)
              (.State f a₃ (.Kfor4 a₂ a₃ body k) e m₂) :=
            .left (Or.inr (.step_for f a₂ a₃ body k e m)) htail
              (E0_left (t₁ ** t₂)).symm
          exact Or.inr ⟨.State f a₃ (.Kfor4 a₂ a₃ body k) e m₂,
            t₁ ** t₂, 0, T, hplus,
            .stmt e m₂ a₃ f (.Kfor4 a₂ a₃ body k) T hnext,
            (Eappinf_assoc t₁ t₂ T).symm⟩
        case execinf_Sfor_loop body a₂ a₃ t₁ m₁ v t₂ m₂ out₁ t₃ m₃ T
            hbool hcontinue hbody hnext hloop htest =>
          have htestSteps := eval_expression_to_steps e m a₂ t₁ m₁ v htest f
            (.Kfor2 a₂ a₃ body k)
          have htestThen := Smallstep.star_right Cstrategy.step htestSteps
            (Or.inr (.step_for_true f v (typeof a₂) a₂ a₃ body k e m₁
              hbool)) (E0_right t₁).symm
          obtain ⟨S₁, hbodySteps, hbodyMatch⟩ :=
            exec_stmt_to_steps e m₁ body t₂ m₂ out₁ hbody f
              (.Kfor3 a₂ a₃ body k)
          obtain ⟨s₀, hkind, rfl⟩ :=
            outcome_state_match_normal_or_continue e m₂ f
              (.Kfor3 a₂ a₃ body k) hcontinue hbodyMatch
          have hbodyThrough := Smallstep.star_trans Cstrategy.step htestThen
            hbodySteps (t := t₁ ** t₂) rfl
          have hbodyThen := Smallstep.star_right Cstrategy.step hbodyThrough
            (Or.inr (.step_skip_or_continue_for3 f s₀ a₂ a₃ body k e m₂
              hkind)) (E0_right (t₁ ** t₂)).symm
          obtain ⟨S₂, hnextSteps, hnextMatch⟩ :=
            exec_stmt_to_steps e m₂ a₃ t₃ m₃ .Out_normal hnext f
              (.Kfor4 a₂ a₃ body k)
          cases hnextMatch
          have hthrough := Smallstep.star_trans Cstrategy.step hbodyThen
            hnextSteps (t := (t₁ ** t₂) ** t₃) rfl
          have htail := Smallstep.star_right Cstrategy.step hthrough
            (Or.inr (.step_skip_for4 f a₂ a₃ body k e m₃))
            (E0_right ((t₁ ** t₂) ** t₃)).symm
          have hplus : Smallstep.Plus Cstrategy.step ge
              (.State f (.Sfor .Sskip a₂ a₃ body) k e m)
              ((t₁ ** t₂) ** t₃)
              (.State f (.Sfor .Sskip a₂ a₃ body) k e m₃) :=
            .left (Or.inr (.step_for f a₂ a₃ body k e m)) htail
              (E0_left ((t₁ ** t₂) ** t₃)).symm
          have htrace : t₁ *** (t₂ *** (t₃ *** T)) =
              ((t₁ ** t₂) ** t₃) *** T := by
            calc
              t₁ *** (t₂ *** (t₃ *** T)) =
                  (t₁ ** t₂) *** (t₃ *** T) :=
                (Eappinf_assoc t₁ t₂ (t₃ *** T)).symm
              _ = ((t₁ ** t₂) ** t₃) *** T :=
                (Eappinf_assoc (t₁ ** t₂) t₃ T).symm
          exact Or.inr ⟨.State f (.Sfor .Sskip a₂ a₃ body) k e m₃,
            (t₁ ** t₂) ** t₃, 0, T, hplus,
            .stmt e m₃ (.Sfor .Sskip a₂ a₃ body) f k T hloop,
            htrace⟩
        case execinf_Sswitch_expr a sl hexpr =>
          exact Or.inr ⟨.ExprState f a (.Kswitch1 sl k) e m,
            E0, esize a, T,
            Smallstep.plus_one Cstrategy.step
              (Or.inr (.step_switch f a sl k e m)),
            .expr e m .RV a (fun x => x) f (.Kswitch1 sl k) T hexpr
              (.lctx_top .RV),
            (E0_left_inf T).symm⟩
        case execinf_Sswitch_body a sl t₁ m₁ v n T harg hbody hexpr =>
          have hexprSteps := eval_expression_to_steps e m a t₁ m₁ v hexpr f
            (.Kswitch1 sl k)
          have htail := Smallstep.star_right Cstrategy.step hexprSteps
            (Or.inr (.step_expr_switch f (typeof a) sl k e m₁ v n harg))
            (E0_right t₁).symm
          have hplus : Smallstep.Plus Cstrategy.step ge
              (.State f (.Sswitch a sl) k e m) t₁
              (.State f (seq_of_labeled_statement (select_switch n sl))
                (.Kswitch2 k) e m₁) :=
            .left (Or.inr (.step_switch f a sl k e m)) htail
              (E0_left t₁).symm
          exact Or.inr ⟨.State f
              (seq_of_labeled_statement (select_switch n sl))
              (.Kswitch2 k) e m₁,
            t₁, 0, T, hplus,
            .stmt e m₁ (seq_of_labeled_statement (select_switch n sl)) f
              (.Kswitch2 k) T hbody,
            rfl⟩
    | expr e m K a C f k T h hctx =>
        cases h
        case evalinf_field a field ty ha =>
          have hsize : esize a < esize (.Efield a field ty) := by
            simp only [esize]
            omega
          exact Or.inl ⟨.ExprState f (C (.Efield a field ty)) k e m,
            E0, esize a, T, .refl _, hsize,
            .expr e m .RV a (fun x => C (.Efield x field ty)) f k T ha
              (leftcontext_compose .LV .RV C hctx .RV
                (fun x => .Efield x field ty)
                (.lctx_field .RV (fun x => x) field ty (.lctx_top .RV))),
            (E0_left_inf T).symm⟩
        case evalinf_valof a ty ha =>
          have hsize : esize a < esize (.Evalof a ty) := by
            simp only [esize]
            omega
          exact Or.inl ⟨.ExprState f (C (.Evalof a ty)) k e m,
            E0, esize a, T, .refl _, hsize,
            .expr e m .LV a (fun x => C (.Evalof x ty)) f k T ha
              (leftcontext_compose .RV .RV C hctx .LV
                (fun x => .Evalof x ty)
                (.lctx_rvalof .LV (fun x => x) ty (.lctx_top .LV))),
            (E0_left_inf T).symm⟩
        case evalinf_deref a ty ha =>
          have hsize : esize a < esize (.Ederef a ty) := by
            simp only [esize]
            omega
          exact Or.inl ⟨.ExprState f (C (.Ederef a ty)) k e m,
            E0, esize a, T, .refl _, hsize,
            .expr e m .RV a (fun x => C (.Ederef x ty)) f k T ha
              (leftcontext_compose .LV .RV C hctx .RV
                (fun x => .Ederef x ty)
                (.lctx_deref .RV (fun x => x) ty (.lctx_top .RV))),
            (E0_left_inf T).symm⟩
        case evalinf_addrof a ty ha =>
          have hsize : esize a < esize (.Eaddrof a ty) := by
            simp only [esize]
            omega
          exact Or.inl ⟨.ExprState f (C (.Eaddrof a ty)) k e m,
            E0, esize a, T, .refl _, hsize,
            .expr e m .LV a (fun x => C (.Eaddrof x ty)) f k T ha
              (leftcontext_compose .RV .RV C hctx .LV
                (fun x => .Eaddrof x ty)
                (.lctx_addrof .LV (fun x => x) ty (.lctx_top .LV))),
            (E0_left_inf T).symm⟩
        case evalinf_unop a op ty ha =>
          have hsize : esize a < esize (.Eunop op a ty) := by
            simp only [esize]
            omega
          exact Or.inl ⟨.ExprState f (C (.Eunop op a ty)) k e m,
            E0, esize a, T, .refl _, hsize,
            .expr e m .RV a (fun x => C (.Eunop op x ty)) f k T ha
              (leftcontext_compose .RV .RV C hctx .RV
                (fun x => .Eunop op x ty)
                (.lctx_unop .RV (fun x => x) op ty (.lctx_top .RV))),
            (E0_left_inf T).symm⟩
        case evalinf_binop_left a₁ a₂ op ty hleft =>
          have hsize : esize a₁ < esize (.Ebinop op a₁ a₂ ty) := by
            simp only [esize]
            omega
          exact Or.inl ⟨.ExprState f (C (.Ebinop op a₁ a₂ ty)) k e m,
            E0, esize a₁, T, .refl _, hsize,
            .expr e m .RV a₁ (fun x => C (.Ebinop op x a₂ ty)) f k T hleft
              (leftcontext_compose .RV .RV C hctx .RV
                (fun x => .Ebinop op x a₂ ty)
                (.lctx_binop_left .RV (fun x => x) op a₂ ty (.lctx_top .RV))),
            (E0_left_inf T).symm⟩
        case evalinf_binop_right a₁ t₁ m' a₁' a₂ T op ty hright hleft =>
          have hleftctx : leftcontext .RV .RV
              (fun x => C (.Ebinop op x a₂ ty)) :=
            leftcontext_compose .RV .RV C hctx .RV
              (fun x => .Ebinop op x a₂ ty)
              (.lctx_binop_left .RV (fun x => x) op a₂ ty
                (.lctx_top .RV))
          obtain ⟨hsimple, _, hsteps⟩ :=
            eval_expr_to_steps e m .RV a₁ t₁ m' a₁' hleft
              (fun x => C (.Ebinop op x a₂ ty)) f k hleftctx
          have hrightctx : leftcontext .RV .RV
              (fun x => C (.Ebinop op a₁' x ty)) :=
            leftcontext_compose .RV .RV C hctx .RV
              (fun x => .Ebinop op a₁' x ty)
              (.lctx_binop_right .RV (fun x => x) op a₁' ty hsimple
                (.lctx_top .RV))
          have hsize : esize a₂ < esize (.Ebinop op a₁ a₂ ty) := by
            simp only [esize]
            omega
          exact Or.inl ⟨.ExprState f (C (.Ebinop op a₁' a₂ ty)) k e m',
            t₁, esize a₂, T, hsteps, hsize,
            .expr e m' .RV a₂ (fun x => C (.Ebinop op a₁' x ty)) f k T
              hright hrightctx,
            rfl⟩
        case evalinf_cast a ty ha =>
          have hsize : esize a < esize (.Ecast a ty) := by
            simp only [esize]
            omega
          exact Or.inl ⟨.ExprState f (C (.Ecast a ty)) k e m,
            E0, esize a, T, .refl _, hsize,
            .expr e m .RV a (fun x => C (.Ecast x ty)) f k T ha
              (leftcontext_compose .RV .RV C hctx .RV (fun x => .Ecast x ty)
                (.lctx_cast .RV (fun x => x) ty (.lctx_top .RV))),
            (E0_left_inf T).symm⟩
        case evalinf_seqand a₁ a₂ ty hleft =>
          have hsize : esize a₁ < esize (.Eseqand a₁ a₂ ty) := by
            simp only [esize]
            omega
          exact Or.inl ⟨.ExprState f (C (.Eseqand a₁ a₂ ty)) k e m,
            E0, esize a₁, T, .refl _, hsize,
            .expr e m .RV a₁ (fun x => C (.Eseqand x a₂ ty)) f k T hleft
              (leftcontext_compose .RV .RV C hctx .RV
                (fun x => .Eseqand x a₂ ty)
                (.lctx_seqand .RV (fun x => x) a₂ ty (.lctx_top .RV))),
            (E0_left_inf T).symm⟩
        case evalinf_seqand_2 a₁ a₂ ty t₁ m' a₁' v₁ T hbool hsimple hright
            hleft =>
          have hleftctx : leftcontext .RV .RV
              (fun x => C (.Eseqand x a₂ ty)) :=
            leftcontext_compose .RV .RV C hctx .RV
              (fun x => .Eseqand x a₂ ty)
              (.lctx_seqand .RV (fun x => x) a₂ ty (.lctx_top .RV))
          obtain ⟨_, htypeof, hsteps⟩ :=
            eval_expr_to_steps e m .RV a₁ t₁ m' a₁' hleft
              (fun x => C (.Eseqand x a₂ ty)) f k hleftctx
          have hbool' : bool_val v₁ (typeof a₁') m' = some true := by
            simpa only [htypeof] using hbool
          have hrightctx : leftcontext .RV .RV
              (fun x => C (.Eparen x type_bool ty)) :=
            leftcontext_compose .RV .RV C hctx .RV
              (fun x => .Eparen x type_bool ty)
              (.lctx_paren .RV (fun x => x) type_bool ty (.lctx_top .RV))
          have hplus := Smallstep.plus_right Cstrategy.step hsteps
            (Or.inl (.step_seqand_true f C a₁' a₂ ty k e m' v₁ hctx
              hsimple hbool')) (E0_right t₁).symm
          exact Or.inr ⟨.ExprState f (C (.Eparen a₂ type_bool ty)) k e m',
            t₁, esize a₂, T, hplus,
            .expr e m' .RV a₂ (fun x => C (.Eparen x type_bool ty)) f k T
              hright hrightctx,
            rfl⟩
        case evalinf_seqor a₁ a₂ ty hleft =>
          have hsize : esize a₁ < esize (.Eseqor a₁ a₂ ty) := by
            simp only [esize]
            omega
          exact Or.inl ⟨.ExprState f (C (.Eseqor a₁ a₂ ty)) k e m,
            E0, esize a₁, T, .refl _, hsize,
            .expr e m .RV a₁ (fun x => C (.Eseqor x a₂ ty)) f k T hleft
              (leftcontext_compose .RV .RV C hctx .RV
                (fun x => .Eseqor x a₂ ty)
                (.lctx_seqor .RV (fun x => x) a₂ ty (.lctx_top .RV))),
            (E0_left_inf T).symm⟩
        case evalinf_seqor_2 a₁ a₂ ty t₁ m' a₁' v₁ T hbool hsimple hright
            hleft =>
          have hleftctx : leftcontext .RV .RV
              (fun x => C (.Eseqor x a₂ ty)) :=
            leftcontext_compose .RV .RV C hctx .RV
              (fun x => .Eseqor x a₂ ty)
              (.lctx_seqor .RV (fun x => x) a₂ ty (.lctx_top .RV))
          obtain ⟨_, htypeof, hsteps⟩ :=
            eval_expr_to_steps e m .RV a₁ t₁ m' a₁' hleft
              (fun x => C (.Eseqor x a₂ ty)) f k hleftctx
          have hbool' : bool_val v₁ (typeof a₁') m' = some false := by
            simpa only [htypeof] using hbool
          have hrightctx : leftcontext .RV .RV
              (fun x => C (.Eparen x type_bool ty)) :=
            leftcontext_compose .RV .RV C hctx .RV
              (fun x => .Eparen x type_bool ty)
              (.lctx_paren .RV (fun x => x) type_bool ty (.lctx_top .RV))
          have hplus := Smallstep.plus_right Cstrategy.step hsteps
            (Or.inl (.step_seqor_false f C a₁' a₂ ty k e m' v₁ hctx
              hsimple hbool')) (E0_right t₁).symm
          exact Or.inr ⟨.ExprState f (C (.Eparen a₂ type_bool ty)) k e m',
            t₁, esize a₂, T, hplus,
            .expr e m' .RV a₂ (fun x => C (.Eparen x type_bool ty)) f k T
              hright hrightctx,
            rfl⟩
        case evalinf_condition a₁ a₂ a₃ ty hcond =>
          have hsize : esize a₁ < esize (.Econdition a₁ a₂ a₃ ty) := by
            simp only [esize]
            omega
          exact Or.inl ⟨.ExprState f (C (.Econdition a₁ a₂ a₃ ty)) k e m,
            E0, esize a₁, T, .refl _, hsize,
            .expr e m .RV a₁ (fun x => C (.Econdition x a₂ a₃ ty))
              f k T hcond
              (leftcontext_compose .RV .RV C hctx .RV
                (fun x => .Econdition x a₂ a₃ ty)
                (.lctx_condition .RV (fun x => x) a₂ a₃ ty
                  (.lctx_top .RV))),
            (E0_left_inf T).symm⟩
        case evalinf_condition_2 a₁ a₂ a₃ ty t₁ m' a₁' v₁ T b hbool hsimple
            hbranch hcond =>
          have hcondctx : leftcontext .RV .RV
              (fun x => C (.Econdition x a₂ a₃ ty)) :=
            leftcontext_compose .RV .RV C hctx .RV
              (fun x => .Econdition x a₂ a₃ ty)
              (.lctx_condition .RV (fun x => x) a₂ a₃ ty (.lctx_top .RV))
          obtain ⟨_, htypeof, hsteps⟩ :=
            eval_expr_to_steps e m .RV a₁ t₁ m' a₁' hcond
              (fun x => C (.Econdition x a₂ a₃ ty)) f k hcondctx
          have hbool' : bool_val v₁ (typeof a₁') m' = some b := by
            simpa only [htypeof] using hbool
          have hbranchctx : leftcontext .RV .RV
              (fun x => C (.Eparen x ty ty)) :=
            leftcontext_compose .RV .RV C hctx .RV
              (fun x => .Eparen x ty ty)
              (.lctx_paren .RV (fun x => x) ty ty (.lctx_top .RV))
          have hplus := Smallstep.plus_right Cstrategy.step hsteps
            (Or.inl (.step_condition f C a₁' a₂ a₃ ty k e m' v₁ b hctx
              hsimple hbool')) (E0_right t₁).symm
          exact Or.inr ⟨.ExprState f
              (C (.Eparen (if b then a₂ else a₃) ty ty)) k e m',
            t₁, esize (if b then a₂ else a₃), T, hplus,
            .expr e m' .RV (if b then a₂ else a₃)
              (fun x => C (.Eparen x ty ty)) f k T hbranch hbranchctx,
            rfl⟩
        case evalinf_assign_left a₁ a₂ ty hleft =>
          have hsize : esize a₁ < esize (.Eassign a₁ a₂ ty) := by
            simp only [esize]
            omega
          exact Or.inl ⟨.ExprState f (C (.Eassign a₁ a₂ ty)) k e m,
            E0, esize a₁, T, .refl _, hsize,
            .expr e m .LV a₁ (fun x => C (.Eassign x a₂ ty)) f k T hleft
              (leftcontext_compose .RV .RV C hctx .LV
                (fun x => .Eassign x a₂ ty)
                (.lctx_assign_left .LV (fun x => x) a₂ ty (.lctx_top .LV))),
            (E0_left_inf T).symm⟩
        case evalinf_assign_right a₁ t₁ m' a₁' a₂ T ty hright hleft =>
          have hleftctx : leftcontext .LV .RV
              (fun x => C (.Eassign x a₂ ty)) :=
            leftcontext_compose .RV .RV C hctx .LV
              (fun x => .Eassign x a₂ ty)
              (.lctx_assign_left .LV (fun x => x) a₂ ty (.lctx_top .LV))
          obtain ⟨hsimple, _, hsteps⟩ :=
            eval_expr_to_steps e m .LV a₁ t₁ m' a₁' hleft
              (fun x => C (.Eassign x a₂ ty)) f k hleftctx
          have hrightctx : leftcontext .RV .RV
              (fun x => C (.Eassign a₁' x ty)) :=
            leftcontext_compose .RV .RV C hctx .RV
              (fun x => .Eassign a₁' x ty)
              (.lctx_assign_right .RV (fun x => x) a₁' ty hsimple
                (.lctx_top .RV))
          have hsize : esize a₂ < esize (.Eassign a₁ a₂ ty) := by
            simp only [esize]
            omega
          exact Or.inl ⟨.ExprState f (C (.Eassign a₁' a₂ ty)) k e m',
            t₁, esize a₂, T, hsteps, hsize,
            .expr e m' .RV a₂ (fun x => C (.Eassign a₁' x ty)) f k T
              hright hrightctx,
            rfl⟩
        case evalinf_assignop_left a₁ a₂ op tyres ty hleft =>
          have hsize : esize a₁ < esize (.Eassignop op a₁ a₂ tyres ty) := by
            simp only [esize]
            omega
          exact Or.inl ⟨.ExprState f (C (.Eassignop op a₁ a₂ tyres ty)) k e m,
            E0, esize a₁, T, .refl _, hsize,
            .expr e m .LV a₁ (fun x => C (.Eassignop op x a₂ tyres ty))
              f k T hleft
              (leftcontext_compose .RV .RV C hctx .LV
                (fun x => .Eassignop op x a₂ tyres ty)
                (.lctx_assignop_left .LV (fun x => x) op a₂ tyres ty
                  (.lctx_top .LV))),
            (E0_left_inf T).symm⟩
        case evalinf_assignop_right a₁ t₁ m' a₁' a₂ T op tyres ty hright
            hleft =>
          have hleftctx : leftcontext .LV .RV
              (fun x => C (.Eassignop op x a₂ tyres ty)) :=
            leftcontext_compose .RV .RV C hctx .LV
              (fun x => .Eassignop op x a₂ tyres ty)
              (.lctx_assignop_left .LV (fun x => x) op a₂ tyres ty
                (.lctx_top .LV))
          obtain ⟨hsimple, _, hsteps⟩ :=
            eval_expr_to_steps e m .LV a₁ t₁ m' a₁' hleft
              (fun x => C (.Eassignop op x a₂ tyres ty)) f k hleftctx
          have hrightctx : leftcontext .RV .RV
              (fun x => C (.Eassignop op a₁' x tyres ty)) :=
            leftcontext_compose .RV .RV C hctx .RV
              (fun x => .Eassignop op a₁' x tyres ty)
              (.lctx_assignop_right .RV (fun x => x) op a₁' tyres ty
                hsimple (.lctx_top .RV))
          have hsize : esize a₂ < esize (.Eassignop op a₁ a₂ tyres ty) := by
            simp only [esize]
            omega
          exact Or.inl ⟨.ExprState f
              (C (.Eassignop op a₁' a₂ tyres ty)) k e m',
            t₁, esize a₂, T, hsteps, hsize,
            .expr e m' .RV a₂
              (fun x => C (.Eassignop op a₁' x tyres ty)) f k T
              hright hrightctx,
            rfl⟩
        case evalinf_postincr a id ty ha =>
          have hsize : esize a < esize (.Epostincr id a ty) := by
            simp only [esize]
            omega
          exact Or.inl ⟨.ExprState f (C (.Epostincr id a ty)) k e m,
            E0, esize a, T, .refl _, hsize,
            .expr e m .LV a (fun x => C (.Epostincr id x ty)) f k T ha
              (leftcontext_compose .RV .RV C hctx .LV
                (fun x => .Epostincr id x ty)
                (.lctx_postincr .LV (fun x => x) id ty (.lctx_top .LV))),
            (E0_left_inf T).symm⟩
        case evalinf_comma_left a₁ a₂ ty hleft =>
          have hsize : esize a₁ < esize (.Ecomma a₁ a₂ ty) := by
            simp only [esize]
            omega
          exact Or.inl ⟨.ExprState f (C (.Ecomma a₁ a₂ ty)) k e m,
            E0, esize a₁, T, .refl _, hsize,
            .expr e m .RV a₁ (fun x => C (.Ecomma x a₂ ty)) f k T hleft
              (leftcontext_compose .RV .RV C hctx .RV
                (fun x => .Ecomma x a₂ ty)
                (.lctx_comma .RV (fun x => x) a₂ ty (.lctx_top .RV))),
            (E0_left_inf T).symm⟩
        case evalinf_comma_right a₁ t₁ m₁ a₁' v₁ a₂ T ty htype hsimple
            hright hleft =>
          have hleftctx : leftcontext .RV .RV
              (fun x => C (.Ecomma x a₂ ty)) :=
            leftcontext_compose .RV .RV C hctx .RV
              (fun x => .Ecomma x a₂ ty)
              (.lctx_comma .RV (fun x => x) a₂ ty (.lctx_top .RV))
          obtain ⟨_, _, hsteps⟩ :=
            eval_expr_to_steps e m .RV a₁ t₁ m₁ a₁' hleft
              (fun x => C (.Ecomma x a₂ ty)) f k hleftctx
          have hplus := Smallstep.plus_right Cstrategy.step hsteps
            (Or.inl (.step_comma f C a₁' a₂ ty k e m₁ v₁ hctx hsimple htype))
            (E0_right t₁).symm
          exact Or.inr ⟨.ExprState f (C a₂) k e m₁,
            t₁, esize a₂, T, hplus,
            .expr e m₁ .RV a₂ C f k T hright hctx,
            rfl⟩
        case evalinf_call_left fn args ty hfn =>
          have hsize : esize fn < esize (.Ecall fn args ty) := by
            simp only [esize]
            omega
          exact Or.inl ⟨.ExprState f (C (.Ecall fn args ty)) k e m,
            E0, esize fn, T, .refl _, hsize,
            .expr e m .RV fn (fun x => C (.Ecall x args ty)) f k T hfn
              (leftcontext_compose .RV .RV C hctx .RV
                (fun x => .Ecall x args ty)
                (.lctx_call_left .RV (fun x => x) args ty (.lctx_top .RV))),
            (E0_left_inf T).symm⟩
        case evalinf_call_right fn t₁ m₁ fn' args T ty hargs hfn =>
          have hfnctx : leftcontext .RV .RV
              (fun x => C (.Ecall x args ty)) :=
            leftcontext_compose .RV .RV C hctx .RV
              (fun x => .Ecall x args ty)
              (.lctx_call_left .RV (fun x => x) args ty (.lctx_top .RV))
          obtain ⟨hsimple, _, hsteps⟩ :=
            eval_expr_to_steps e m .RV fn t₁ m₁ fn' hfn
              (fun x => C (.Ecall x args ty)) f k hfnctx
          have hsize : esizelist args < esize (.Ecall fn args ty) := by
            simp only [esize]
            omega
          exact Or.inl ⟨.ExprState f (C (.Ecall fn' args ty)) k e m₁,
            t₁, esizelist args, T, hsteps, hsize,
            .exprlist e m₁ args C f k fn' .Enil ty T hargs hctx hsimple rfl,
            rfl⟩
        case evalinf_call fn args ty t₁ m₁ fn' t₂ m₂ args' vf vargs targs
            tres cconv fd T hclass hfind htype hcall hargs hfnSimple
            hargsSimple hfn =>
          have hfnctx : leftcontext .RV .RV
              (fun x => C (.Ecall x args ty)) :=
            leftcontext_compose .RV .RV C hctx .RV
              (fun x => .Ecall x args ty)
              (.lctx_call_left .RV (fun x => x) args ty (.lctx_top .RV))
          obtain ⟨hfnSimple', hfnType, hfnSteps⟩ :=
            eval_expr_to_steps e m .RV fn t₁ m₁ fn' hfn
              (fun x => C (.Ecall x args ty)) f k hfnctx
          obtain ⟨_, hargsSteps⟩ :=
            eval_exprlist_to_steps e m₁ args t₂ m₂ args' hargs fn' .Enil ty
              C f k hctx hfnSimple' rfl
          have hclass' : classify_fun (typeof fn') =
              .fun_case_f targs tres cconv := by
            simpa only [hfnType] using hclass
          have hstar := Smallstep.star_trans Cstrategy.step hfnSteps hargsSteps
            (t := t₁ ** t₂) rfl
          have hplus := Smallstep.plus_right Cstrategy.step hstar
            (Or.inl (.step_call f C fn' args' ty k e m₂ targs tres cconv vf
              vargs fd hctx hclass' hfnSimple hargsSimple hfind htype))
            (E0_right (t₁ ** t₂)).symm
          exact Or.inr ⟨.Callstate fd vargs (.Kcall f e C ty k) m₂,
            t₁ ** t₂, 0, T, hplus,
            .func m₂ fd vargs (.Kcall f e C ty k) T hcall,
            (Eappinf_assoc t₁ t₂ T).symm⟩
    | exprlist e m al C f k a₁ al₂ ty T h hctx hfirst hprefix =>
        cases h
        case evalinf_cons_left a al hhead =>
          have hlistctx : leftcontextlist .RV
              (fun x => exprlist_app al₂ (.Econs x al)) :=
            exprlist_app_leftcontext al₂ al hprefix
          have hchildctx : leftcontext .RV .RV
              (fun x => C (.Ecall a₁
                (exprlist_app al₂ (.Econs x al)) ty)) :=
            leftcontext_compose .RV .RV C hctx .RV
              (fun x => .Ecall a₁ (exprlist_app al₂ (.Econs x al)) ty)
              (.lctx_call_right .RV
                (fun x => exprlist_app al₂ (.Econs x al)) a₁ ty hfirst
                hlistctx)
          have hsize : esize a < esizelist (.Econs a al) := by
            simp only [esizelist]
            omega
          exact Or.inl ⟨.ExprState f
              (C (.Ecall a₁ (exprlist_app al₂ (.Econs a al)) ty)) k e m,
            E0, esize a, T, .refl _, hsize,
            .expr e m .RV a
              (fun x => C (.Ecall a₁
                (exprlist_app al₂ (.Econs x al)) ty)) f k T hhead hchildctx,
            (E0_left_inf T).symm⟩
        case evalinf_cons_right a al t₁ m₁ a' T htail hhead =>
          have hlistctx : leftcontextlist .RV
              (fun x => exprlist_app al₂ (.Econs x al)) :=
            exprlist_app_leftcontext al₂ al hprefix
          have hheadctx : leftcontext .RV .RV
              (fun x => C (.Ecall a₁
                (exprlist_app al₂ (.Econs x al)) ty)) :=
            leftcontext_compose .RV .RV C hctx .RV
              (fun x => .Ecall a₁ (exprlist_app al₂ (.Econs x al)) ty)
              (.lctx_call_right .RV
                (fun x => exprlist_app al₂ (.Econs x al)) a₁ ty hfirst
                hlistctx)
          obtain ⟨hsimple, _, hsteps⟩ :=
            eval_expr_to_steps e m .RV a t₁ m₁ a' hhead
              (fun x => C (.Ecall a₁
                (exprlist_app al₂ (.Econs x al)) ty)) f k hheadctx
          let al₂' := exprlist_app al₂ (.Econs a' .Enil)
          have hprefix' : simplelist al₂' = true := by
            dsimp only [al₂']
            rw [exprlist_app_simple]
            simp only [simplelist, Bool.and_true]
            exact Bool.and_eq_true_iff.mpr ⟨hprefix, hsimple⟩
          have hnext : evalinf_cfg ge (esizelist al)
              (.ExprState f
                (C (.Ecall a₁ (exprlist_app al₂ (.Econs a' al)) ty))
                k e m₁) T := by
            change evalinf_cfg ge (esizelist al)
              (.ExprState f
                (C (.Ecall a₁
                  (exprlist_app al₂
                    (exprlist_app (.Econs a' .Enil) al)) ty))
                k e m₁) T
            rw [← exprlist_app_assoc (.Econs a' .Enil) al al₂]
            exact .exprlist e m₁ al C f k a₁ al₂' ty T htail hctx hfirst
              hprefix'
          have hsize : esizelist al < esizelist (.Econs a al) := by
            simp only [esizelist]
            omega
          exact Or.inl ⟨.ExprState f
              (C (.Ecall a₁ (exprlist_app al₂ (.Econs a' al)) ty)) k e m₁,
            t₁, esizelist al, T, hsteps, hsize, hnext, rfl⟩
  · exact .func m fd args k T hdiv

inductive bigstep_program_terminates [ExternalCalls]
    (p : program) : Trace → Int32 → Prop where
  | bigstep_program_terminates_intro (b f m₀ m₁ t r)
      (hmem : Genv.init_mem (Ctypes.program_of_program p) = some m₀)
      (hsymbol : Genv.find_symbol (Csem.globalenv p).genv_genv p.prog_main = some b)
      (hfun : Genv.find_funct_ptr (Csem.globalenv p).genv_genv b = some f)
      (htype : type_of_fundef f = .Tfunction [] type_int32s cc_default)
      (heval : eval_funcall (Csem.globalenv p) m₀ f [] t m₁ (.Vint r)) :
      bigstep_program_terminates p t r

coinductive bigstep_program_diverges [ExternalCalls]
    (p : program) : TraceInf → Prop where
  | bigstep_program_diverges_intro (b f m₀ T)
      (hmem : Genv.init_mem (Ctypes.program_of_program p) = some m₀)
      (hsymbol : Genv.find_symbol (Csem.globalenv p).genv_genv p.prog_main = some b)
      (hfun : Genv.find_funct_ptr (Csem.globalenv p).genv_genv b = some f)
      (htype : type_of_fundef f = .Tfunction [] type_int32s cc_default)
      (heval : evalinf_funcall (Csem.globalenv p) m₀ f [] T) :
      bigstep_program_diverges p T

structure BigstepSemantics : Type where
  terminates : Trace → Int32 → Prop
  diverges : TraceInf → Prop

def bigstep_semantics [ExternalCalls] (p : program) : BigstepSemantics where
  terminates := bigstep_program_terminates p
  diverges := bigstep_program_diverges p

structure BigstepSound (B : BigstepSemantics)
    (L : Smallstep.Semantics) : Prop where
  terminates_sound : ∀ t result, B.terminates t result →
    ∃ s₁ s₂, L.initial_state s₁ ∧ L.Star s₁ t s₂ ∧
      L.final_state s₂ result
  diverges_sound : ∀ T, B.diverges T →
    ∃ s₁, L.initial_state s₁ ∧ L.Forever s₁ T

theorem bigstep_semantics_sound [ExternalCalls] (p : program) :
    BigstepSound (bigstep_semantics p) (semantics p) := by
  constructor
  · intro t result hterm
    change bigstep_program_terminates p t result at hterm
    cases hterm with
    | bigstep_program_terminates_intro b f m₀ m₁ t result
        hmem hsymbol hfun htype heval =>
        refine ⟨.Callstate f [] .Kstop m₀,
          .Returnstate (.Vint result) .Kstop m₁, ?_, ?_, ?_⟩
        · exact .initial_state_intro b f m₀ hmem hsymbol hfun htype
        · exact eval_funcall_to_steps (Csem.globalenv p) m₀ f [] t m₁
            (.Vint result) heval .Kstop (by trivial)
        · exact .final_state_intro result m₁
  · intro T hdiv
    change bigstep_program_diverges p T at hdiv
    cases hdiv with
    | bigstep_program_diverges_intro b f m₀ T
        hmem hsymbol hfun htype heval =>
        refine ⟨.Callstate f [] .Kstop m₀, ?_, ?_⟩
        · exact .initial_state_intro b f m₀ hmem hsymbol hfun htype
        · exact Smallstep.forever_N_forever Cstrategy.step Nat.lt_wfRel.wf
            (evalinf_funcall_steps (Csem.globalenv p) m₀ f [] T .Kstop heval)

end Cstrategy
end LCC
