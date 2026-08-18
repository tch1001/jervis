/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/Initializersproof.v`.
-/
import LCC.Cfrontend.Initializers
import LCC.Cfrontend.Csem

namespace LCC
namespace Initializersproof

open Ctypes Cop Csyntax Csem Initializers

def simple : Csyntax.expr → Prop
  | .Eloc .. | .Evar .. | .Eval .. | .Esizeof .. | .Ealignof .. => True
  | .Ederef arg _ | .Efield arg _ _ | .Evalof arg _ | .Eaddrof arg _
  | .Eunop _ arg _ | .Ecast arg _ | .Eparen arg _ _ => simple arg
  | .Ebinop _ left right _ | .Eseqand left right _
  | .Eseqor left right _ | .Ecomma left right _ =>
      simple left ∧ simple right
  | .Econdition cond ifso ifnot _ =>
      simple cond ∧ simple ifso ∧ simple ifnot
  | .Eassign .. | .Eassignop .. | .Epostincr .. | .Ecall ..
  | .Ebuiltin .. => False

mutual
  inductive eval_simple_lvalue (ge : Csem.genv) (e : Csem.env)
      (m : Mem) : Csyntax.expr → Block → Ptrofs → bitfield → Prop where
    | esl_loc (block ofs bf ty) :
        eval_simple_lvalue ge e m (.Eloc block ofs bf ty) block ofs bf
    | esl_var_local (id ty block)
        (hget : PTree.get id e = some (block, ty)) :
        eval_simple_lvalue ge e m (.Evar id ty) block POfs.zero .Full
    | esl_var_global (id ty block)
        (hlocal : PTree.get id e = none)
        (hsymbol : Genv.find_symbol ge.genv_genv id = some block) :
        eval_simple_lvalue ge e m (.Evar id ty) block POfs.zero .Full
    | esl_deref (arg ty block ofs)
        (heval : eval_simple_rvalue ge e m arg (.Vptr block ofs)) :
        eval_simple_lvalue ge e m (.Ederef arg ty) block ofs .Full
    | esl_field_struct (record field ty block ofs id co attr delta bf)
        (heval : eval_simple_rvalue ge e m record (.Vptr block ofs))
        (htype : Csyntax.typeof record = .Tstruct id attr)
        (hcomp : PTree.get id ge.genv_cenv = some co)
        (hoffset : field_offset ge field co.co_members = .ok (delta, bf)) :
        eval_simple_lvalue ge e m (.Efield record field ty) block
          (POfs.add ofs (POfs.repr delta)) bf
    | esl_field_union (record field ty block ofs id co attr delta bf)
        (heval : eval_simple_rvalue ge e m record (.Vptr block ofs))
        (htype : Csyntax.typeof record = .Tunion id attr)
        (hcomp : PTree.get id ge.genv_cenv = some co)
        (hoffset : union_field_offset ge field co.co_members = .ok (delta, bf)) :
        eval_simple_lvalue ge e m (.Efield record field ty) block
          (POfs.add ofs (POfs.repr delta)) bf

  inductive eval_simple_rvalue (ge : Csem.genv) (e : Csem.env)
      (m : Mem) : Csyntax.expr → Val → Prop where
    | esr_val (value ty) :
        eval_simple_rvalue ge e m (.Eval value ty) value
    | esr_rvalof (block ofs bf lvalue ty value)
        (hlvalue : eval_simple_lvalue ge e m lvalue block ofs bf)
        (htype : ty = Csyntax.typeof lvalue)
        (hderef : Csem.deref_loc ge ty m block ofs bf E0 value) :
        eval_simple_rvalue ge e m (.Evalof lvalue ty) value
    | esr_addrof (block ofs lvalue ty)
        (hlvalue : eval_simple_lvalue ge e m lvalue block ofs .Full) :
        eval_simple_rvalue ge e m (.Eaddrof lvalue ty) (.Vptr block ofs)
    | esr_unop (op arg ty source result)
        (heval : eval_simple_rvalue ge e m arg source)
        (hsem : sem_unary_operation op source (Csyntax.typeof arg) m = some result) :
        eval_simple_rvalue ge e m (.Eunop op arg ty) result
    | esr_binop (op left right ty leftValue rightValue result)
        (hleft : eval_simple_rvalue ge e m left leftValue)
        (hright : eval_simple_rvalue ge e m right rightValue)
        (hsem : sem_binary_operation ge op leftValue (Csyntax.typeof left)
          rightValue (Csyntax.typeof right) m = some result) :
        eval_simple_rvalue ge e m (.Ebinop op left right ty) result
    | esr_cast (ty arg source result)
        (heval : eval_simple_rvalue ge e m arg source)
        (hcast : sem_cast source (Csyntax.typeof arg) ty m = some result) :
        eval_simple_rvalue ge e m (.Ecast arg ty) result
    | esr_sizeof (sourceTy ty) :
        eval_simple_rvalue ge e m (.Esizeof sourceTy ty)
          (Vptrofs (POfs.repr (sizeof ge sourceTy)))
    | esr_alignof (sourceTy ty) :
        eval_simple_rvalue ge e m (.Ealignof sourceTy ty)
          (Vptrofs (POfs.repr (alignof ge sourceTy)))
    | esr_seqand_true (left right ty leftValue rightValue result)
        (hleft : eval_simple_rvalue ge e m left leftValue)
        (hbool : bool_val leftValue (Csyntax.typeof left) m = some true)
        (hright : eval_simple_rvalue ge e m right rightValue)
        (hcast : sem_cast rightValue (Csyntax.typeof right) type_bool m = some result) :
        eval_simple_rvalue ge e m (.Eseqand left right ty) result
    | esr_seqand_false (left right ty leftValue)
        (hleft : eval_simple_rvalue ge e m left leftValue)
        (hbool : bool_val leftValue (Csyntax.typeof left) m = some false) :
        eval_simple_rvalue ge e m (.Eseqand left right ty) (.Vint I32.zero)
    | esr_seqor_false (left right ty leftValue rightValue result)
        (hleft : eval_simple_rvalue ge e m left leftValue)
        (hbool : bool_val leftValue (Csyntax.typeof left) m = some false)
        (hright : eval_simple_rvalue ge e m right rightValue)
        (hcast : sem_cast rightValue (Csyntax.typeof right) type_bool m = some result) :
        eval_simple_rvalue ge e m (.Eseqor left right ty) result
    | esr_seqor_true (left right ty leftValue)
        (hleft : eval_simple_rvalue ge e m left leftValue)
        (hbool : bool_val leftValue (Csyntax.typeof left) m = some true) :
        eval_simple_rvalue ge e m (.Eseqor left right ty) (.Vint I32.one)
    | esr_condition (cond ifso ifnot ty result condValue branch branchValue)
        (hcond : eval_simple_rvalue ge e m cond condValue)
        (hbool : bool_val condValue (Csyntax.typeof cond) m = some branch)
        (hbranch : eval_simple_rvalue ge e m
          (if branch then ifso else ifnot) branchValue)
        (hcast : sem_cast branchValue
          (Csyntax.typeof (if branch then ifso else ifnot)) ty m = some result) :
        eval_simple_rvalue ge e m (.Econdition cond ifso ifnot ty) result
    | esr_comma (first second ty firstValue result)
        (hfirst : eval_simple_rvalue ge e m first firstValue)
        (hsecond : eval_simple_rvalue ge e m second result) :
        eval_simple_rvalue ge e m (.Ecomma first second ty) result
    | esr_paren (arg castTy ty source result)
        (heval : eval_simple_rvalue ge e m arg source)
        (hcast : sem_cast source (Csyntax.typeof arg) castTy m = some result) :
        eval_simple_rvalue ge e m (.Eparen arg castTy ty) result
end

def compat_eval (ge : Csem.genv) (kind : Csem.kind) (e : Csem.env)
    (source target : Csyntax.expr) (m : Mem) : Prop :=
  Csyntax.typeof source = Csyntax.typeof target ∧
  match kind with
  | .LV => ∀ block ofs bf,
      eval_simple_lvalue ge e m target block ofs bf →
      eval_simple_lvalue ge e m source block ofs bf
  | .RV => ∀ value,
      eval_simple_rvalue ge e m target value →
      eval_simple_rvalue ge e m source value

theorem lred_simple (ge : Csem.genv) (e : Csem.env)
    (l l' : Csyntax.expr) (m m' : Mem)
    (hred : Csem.lred ge e l m l' m') :
    simple l → simple l' := by
  intro hs
  cases hred <;> simp [simple] at hs ⊢

theorem lred_compat (ge : Csem.genv) (e : Csem.env)
    (l l' : Csyntax.expr) (m m' : Mem)
    (hred : Csem.lred ge e l m l' m') :
    m = m' ∧ compat_eval ge .LV e l l' m := by
  cases hred with
  | red_var_local x ty m block hget =>
      refine ⟨rfl, rfl, ?_⟩
      intro block' ofs bf hev
      cases hev
      exact .esl_var_local x ty block hget
  | red_var_global x ty m block hlocal hsymbol =>
      refine ⟨rfl, rfl, ?_⟩
      intro block' ofs bf hev
      cases hev
      exact .esl_var_global x ty block hlocal hsymbol
  | red_deref block ofs ty₁ ty m =>
      refine ⟨rfl, rfl, ?_⟩
      intro block' ofs' bf hev
      cases hev
      exact .esl_deref (.Eval (.Vptr block ofs) ty₁) ty block ofs
        (.esr_val (.Vptr block ofs) ty₁)
  | red_field_struct block ofs id co attr field ty m delta bf hcomp hoffset =>
      refine ⟨rfl, rfl, ?_⟩
      intro block' ofs' bf' hev
      cases hev
      exact .esl_field_struct
        (.Eval (.Vptr block ofs) (.Tstruct id attr)) field ty block ofs
        id co attr delta bf (.esr_val (.Vptr block ofs) (.Tstruct id attr))
        rfl hcomp hoffset
  | red_field_union block ofs id co attr field ty m delta bf hcomp hoffset =>
      refine ⟨rfl, rfl, ?_⟩
      intro block' ofs' bf' hev
      cases hev
      exact .esl_field_union
        (.Eval (.Vptr block ofs) (.Tunion id attr)) field ty block ofs
        id co attr delta bf (.esr_val (.Vptr block ofs) (.Tunion id attr))
        rfl hcomp hoffset

theorem rred_simple [ExternalCalls] (ge : Csem.genv)
    (r r' : Csyntax.expr) (m m' : Mem) (trace : Trace)
    (hred : Csem.rred ge r m trace r' m') :
    simple r → simple r' := by
  intro hs
  cases hred <;> simp_all [simple] <;> split <;> simp_all

theorem rred_compat [ExternalCalls] (ge : Csem.genv) (e : Csem.env)
    (r r' : Csyntax.expr) (m m' : Mem)
    (hred : Csem.rred ge r m E0 r' m') (hsimple : simple r) :
    m = m' ∧ compat_eval ge .RV e r r' m := by
  cases hred with
  | red_rvalof block ofs bf ty m trace value hderef =>
      refine ⟨rfl, rfl, ?_⟩
      intro result heval
      cases heval
      exact .esr_rvalof block ofs bf (.Eloc block ofs bf ty) ty value
        (.esl_loc block ofs bf ty) rfl hderef
  | red_addrof block ofs ty₁ ty m =>
      refine ⟨rfl, rfl, ?_⟩
      intro result heval
      cases heval
      exact .esr_addrof block ofs (.Eloc block ofs .Full ty₁) ty
        (.esl_loc block ofs .Full ty₁)
  | red_unop op value₁ ty₁ ty m value hsem =>
      refine ⟨rfl, rfl, ?_⟩
      intro result heval
      cases heval
      exact .esr_unop op (.Eval value₁ ty₁) ty value₁ value
        (.esr_val value₁ ty₁) hsem
  | red_binop op value₁ ty₁ value₂ ty₂ ty m value hsem =>
      refine ⟨rfl, rfl, ?_⟩
      intro result heval
      cases heval
      exact .esr_binop op (.Eval value₁ ty₁) (.Eval value₂ ty₂) ty
        value₁ value₂ value (.esr_val value₁ ty₁)
        (.esr_val value₂ ty₂) hsem
  | red_cast ty value₁ ty₁ m value hsem =>
      refine ⟨rfl, rfl, ?_⟩
      intro result heval
      cases heval
      exact .esr_cast ty (.Eval value₁ ty₁) value₁ value
        (.esr_val value₁ ty₁) hsem
  | red_seqand_true value₁ ty₁ right ty m hbool =>
      refine ⟨rfl, rfl, ?_⟩
      intro result heval
      cases heval with
      | esr_paren _ _ _ source result hright hcast =>
          exact .esr_seqand_true (.Eval value₁ ty₁) right ty
            value₁ source result (.esr_val value₁ ty₁) hbool
            hright hcast
  | red_seqand_false value₁ ty₁ right ty m hbool =>
      refine ⟨rfl, rfl, ?_⟩
      intro result heval
      cases heval
      exact .esr_seqand_false (.Eval value₁ ty₁) right ty value₁
        (.esr_val value₁ ty₁) hbool
  | red_seqor_true value₁ ty₁ right ty m hbool =>
      refine ⟨rfl, rfl, ?_⟩
      intro result heval
      cases heval
      exact .esr_seqor_true (.Eval value₁ ty₁) right ty value₁
        (.esr_val value₁ ty₁) hbool
  | red_seqor_false value₁ ty₁ right ty m hbool =>
      refine ⟨rfl, rfl, ?_⟩
      intro result heval
      cases heval with
      | esr_paren _ _ _ source result hright hcast =>
          exact .esr_seqor_false (.Eval value₁ ty₁) right ty
            value₁ source result (.esr_val value₁ ty₁) hbool
            hright hcast
  | red_condition value₁ ty₁ ifso ifnot ty branch m hbool =>
      refine ⟨rfl, rfl, ?_⟩
      intro result heval
      cases heval with
      | esr_paren _ _ _ source result hbranch hcast =>
          exact .esr_condition (.Eval value₁ ty₁) ifso ifnot ty
            result value₁ branch source (.esr_val value₁ ty₁)
            hbool hbranch hcast
  | red_sizeof sourceTy ty m =>
      refine ⟨rfl, rfl, ?_⟩
      intro result heval
      cases heval
      exact .esr_sizeof sourceTy ty
  | red_alignof sourceTy ty m =>
      refine ⟨rfl, rfl, ?_⟩
      intro result heval
      cases heval
      exact .esr_alignof sourceTy ty
  | red_assign => simp [simple] at hsimple
  | red_assignop => simp [simple] at hsimple
  | red_postincr => simp [simple] at hsimple
  | red_comma value ty₁ right ty m htype =>
      refine ⟨rfl, htype.symm, ?_⟩
      intro result heval
      exact .esr_comma (.Eval value ty₁) _ ty value result
        (.esr_val value ty₁) heval
  | red_paren value₁ ty₁ castTy ty m value hcast =>
      refine ⟨rfl, rfl, ?_⟩
      intro result heval
      cases heval
      exact .esr_paren (.Eval value₁ ty₁) castTy ty value₁ value
        (.esr_val value₁ ty₁) hcast
  | red_builtin => simp [simple] at hsimple

theorem compat_eval_context (ge : Csem.genv) (e : Csem.env)
    (source target : Csyntax.expr) (m : Mem)
    (sourceKind targetKind : Csem.kind) (C : Csyntax.expr → Csyntax.expr)
    (hctx : Csem.context sourceKind targetKind C)
    (hcompat : compat_eval ge sourceKind e source target m) :
    compat_eval ge targetKind e (C source) (C target) m := by
  induction hctx using Csem.context.rec (motive_2 := fun _ _ => True) with
  | ctx_top => simpa using hcompat
  | ctx_deref C ty inner ih =>
      rcases ih with ⟨htype, heval⟩
      refine ⟨rfl, ?_⟩
      intro block ofs bf htarget
      cases htarget with
      | esl_deref arg _ block ofs harg =>
          exact .esl_deref (C source) ty block ofs (heval _ harg)
  | ctx_field C field ty inner ih =>
      rcases ih with ⟨htype, heval⟩
      refine ⟨rfl, ?_⟩
      intro block ofs bf htarget
      cases htarget with
      | esl_field_struct _ _ _ block ofs id co attr delta bf hrecord hrecordTy
          hcomp hoffset =>
          exact .esl_field_struct (C source) field ty block ofs id co attr
            delta bf (heval _ hrecord) (htype.trans hrecordTy) hcomp hoffset
      | esl_field_union _ _ _ block ofs id co attr delta bf hrecord hrecordTy
          hcomp hoffset =>
          exact .esl_field_union (C source) field ty block ofs id co attr
            delta bf (heval _ hrecord) (htype.trans hrecordTy) hcomp hoffset
  | ctx_rvalof C ty inner ih =>
      rcases ih with ⟨htype, heval⟩
      refine ⟨rfl, ?_⟩
      intro value htarget
      cases htarget with
      | esr_rvalof block ofs bf _ _ value hlvalue hvalueTy hderef =>
          exact .esr_rvalof block ofs bf (C source) ty value
            (heval block ofs bf hlvalue) (hvalueTy.trans htype.symm) hderef
  | ctx_addrof C ty inner ih =>
      rcases ih with ⟨_, heval⟩
      refine ⟨rfl, ?_⟩
      intro value htarget
      cases htarget with
      | esr_addrof block ofs _ _ hlvalue =>
          exact .esr_addrof block ofs (C source) ty
            (heval block ofs .Full hlvalue)
  | ctx_unop C op ty inner ih =>
      rcases ih with ⟨htype, heval⟩
      refine ⟨rfl, ?_⟩
      intro value htarget
      cases htarget with
      | esr_unop _ _ _ sourceValue value harg hsem =>
          exact .esr_unop op (C source) ty sourceValue value
            (heval sourceValue harg) (by simpa [htype] using hsem)
  | ctx_binop_left C op right ty inner ih =>
      rcases ih with ⟨htype, heval⟩
      refine ⟨rfl, ?_⟩
      intro value htarget
      cases htarget with
      | esr_binop _ _ _ _ leftValue rightValue value hleft hright hsem =>
          exact .esr_binop op (C source) right ty leftValue rightValue value
            (heval leftValue hleft) hright (by simpa [htype] using hsem)
  | ctx_binop_right C op left ty inner ih =>
      rcases ih with ⟨htype, heval⟩
      refine ⟨rfl, ?_⟩
      intro value htarget
      cases htarget with
      | esr_binop _ _ _ _ leftValue rightValue value hleft hright hsem =>
          exact .esr_binop op left (C source) ty leftValue rightValue value
            hleft (heval rightValue hright) (by simpa [htype] using hsem)
  | ctx_cast C ty inner ih =>
      rcases ih with ⟨htype, heval⟩
      refine ⟨rfl, ?_⟩
      intro value htarget
      cases htarget with
      | esr_cast _ _ sourceValue value harg hcast =>
          exact .esr_cast ty (C source) sourceValue value
            (heval sourceValue harg) (by simpa [htype] using hcast)
  | ctx_seqand C right ty inner ih =>
      rcases ih with ⟨htype, heval⟩
      refine ⟨rfl, ?_⟩
      intro value htarget
      cases htarget with
      | esr_seqand_true _ _ _ leftValue rightValue result hleft hbool hright hcast =>
          exact .esr_seqand_true (C source) right ty leftValue rightValue value
            (heval leftValue hleft) (by simpa [htype] using hbool) hright hcast
      | esr_seqand_false _ _ _ leftValue hleft hbool =>
          exact .esr_seqand_false (C source) right ty leftValue
            (heval leftValue hleft) (by simpa [htype] using hbool)
  | ctx_seqor C right ty inner ih =>
      rcases ih with ⟨htype, heval⟩
      refine ⟨rfl, ?_⟩
      intro value htarget
      cases htarget with
      | esr_seqor_false _ _ _ leftValue rightValue result hleft hbool hright hcast =>
          exact .esr_seqor_false (C source) right ty leftValue rightValue value
            (heval leftValue hleft) (by simpa [htype] using hbool) hright hcast
      | esr_seqor_true _ _ _ leftValue hleft hbool =>
          exact .esr_seqor_true (C source) right ty leftValue
            (heval leftValue hleft) (by simpa [htype] using hbool)
  | ctx_condition C ifso ifnot ty inner ih =>
      rcases ih with ⟨htype, heval⟩
      refine ⟨rfl, ?_⟩
      intro value htarget
      cases htarget with
      | esr_condition _ _ _ _ result condValue branch branchValue hcond hbool
          hbranch hcast =>
          exact .esr_condition (C source) ifso ifnot ty value condValue branch
            branchValue (heval condValue hcond) (by simpa [htype] using hbool)
            hbranch hcast
  | ctx_assign_left =>
      refine ⟨rfl, ?_⟩
      intro value htarget
      cases htarget
  | ctx_assign_right =>
      refine ⟨rfl, ?_⟩
      intro value htarget
      cases htarget
  | ctx_assignop_left =>
      refine ⟨rfl, ?_⟩
      intro value htarget
      cases htarget
  | ctx_assignop_right =>
      refine ⟨rfl, ?_⟩
      intro value htarget
      cases htarget
  | ctx_postincr =>
      refine ⟨rfl, ?_⟩
      intro value htarget
      cases htarget
  | ctx_call_left =>
      refine ⟨rfl, ?_⟩
      intro value htarget
      cases htarget
  | ctx_call_right =>
      refine ⟨rfl, ?_⟩
      intro value htarget
      cases htarget
  | ctx_builtin =>
      refine ⟨rfl, ?_⟩
      intro value htarget
      cases htarget
  | ctx_comma C right ty inner ih =>
      rcases ih with ⟨_, heval⟩
      refine ⟨rfl, ?_⟩
      intro value htarget
      cases htarget with
      | esr_comma _ _ _ firstValue value hfirst hright =>
          exact .esr_comma (C source) right ty firstValue value
            (heval firstValue hfirst) hright
  | ctx_paren C castTy ty inner ih =>
      rcases ih with ⟨htype, heval⟩
      refine ⟨rfl, ?_⟩
      intro value htarget
      cases htarget with
      | esr_paren _ _ _ sourceValue value harg hcast =>
          exact .esr_paren (C source) castTy ty sourceValue value
            (heval sourceValue harg) (by simpa [htype] using hcast)
  | ctx_list_head => trivial
  | ctx_list_tail => trivial

theorem simple_context_1 (source : Csyntax.expr)
    (sourceKind targetKind : Csem.kind) (C : Csyntax.expr → Csyntax.expr)
    (hctx : Csem.context sourceKind targetKind C) :
    simple (C source) → simple source := by
  induction hctx using Csem.context.rec (motive_2 := fun _ _ => True) <;>
    simp_all [simple]

theorem simple_context_2 (source target : Csyntax.expr)
    (htarget : simple target) (sourceKind targetKind : Csem.kind)
    (C : Csyntax.expr → Csyntax.expr)
    (hctx : Csem.context sourceKind targetKind C) :
    simple (C source) → simple (C target) := by
  induction hctx using Csem.context.rec (motive_2 := fun _ _ => True) <;>
    simp_all [simple]

theorem compat_eval_steps_aux [ExternalCalls] (ge : Csem.genv)
    (function : Csyntax.function) (source : Csyntax.expr) (e : Csem.env)
    (m : Mem) (target : Csyntax.expr) (m' : Mem) (s₂ : Csem.state)
    (hsimple : simple source)
    (htail : Smallstep.Star Csem.step ge s₂ E0
      (.ExprState function target .Kstop e m'))
    (hstep : Csem.estep ge
      (.ExprState function source .Kstop e m) E0 s₂) :
    ∃ middle,
      s₂ = .ExprState function middle .Kstop e m ∧
      compat_eval ge .RV e source middle m ∧ simple middle := by
  cases hstep with
  | step_lred C function arg k e m arg' m' hred hctx =>
      have harg : simple arg := simple_context_1 arg .LV .RV C hctx hsimple
      rcases lred_compat ge e arg arg' m m' hred with ⟨hmem, hcompat⟩
      subst m'
      refine ⟨C arg', rfl, compat_eval_context ge e arg arg' m .LV .RV C
        hctx hcompat, ?_⟩
      exact simple_context_2 arg arg' (lred_simple ge e arg arg' m m hred harg)
        .LV .RV C hctx hsimple
  | step_rred C function arg k e m trace arg' m' hred hctx =>
      have harg : simple arg := simple_context_1 arg .RV .RV C hctx hsimple
      rcases rred_compat ge e arg arg' m m' hred harg with ⟨hmem, hcompat⟩
      subst m'
      refine ⟨C arg', rfl, compat_eval_context ge e arg arg' m .RV .RV C
        hctx hcompat, ?_⟩
      exact simple_context_2 arg arg' (rred_simple ge arg arg' m m E0 hred harg)
        .RV .RV C hctx hsimple
  | step_call C function arg k e m fd args ty hcall hctx =>
      have harg : simple arg := simple_context_1 arg .RV .RV C hctx hsimple
      cases hcall
      simp [simple] at harg
  | step_stuck C function arg k e m kind hctx hunsafe =>
      cases htail with
      | step hfirst _ _ =>
          rcases hfirst with hfirst | hfirst
          · cases hfirst
          · cases hfirst

theorem compat_eval_steps [ExternalCalls] (ge : Csem.genv)
    (function : Csyntax.function) (source : Csyntax.expr) (e : Csem.env)
    (m : Mem) (target : Csyntax.expr) (m' : Mem)
    (hstar : Smallstep.Star Csem.step ge
      (.ExprState function source .Kstop e m) E0
      (.ExprState function target .Kstop e m'))
    (hsimple : simple source) :
    m' = m ∧ compat_eval ge .RV e source target m := by
  let P : Csem.state → Csem.state → Prop := fun s₁ s₃ =>
    Smallstep.Star Csem.step ge s₁ E0 s₃ ∧
    ∀ (function : Csyntax.function) (source : Csyntax.expr)
      (e : Csem.env) (m : Mem) (target : Csyntax.expr) (m' : Mem),
      s₁ = .ExprState function source .Kstop e m →
      s₃ = .ExprState function target .Kstop e m' →
      simple source → m' = m ∧ compat_eval ge .RV e source target m
  have hproperty : P (.ExprState function source .Kstop e m)
      (.ExprState function target .Kstop e m') :=
    Smallstep.star_E0_ind Csem.step P
      (fun state => by
        refine ⟨Smallstep.Star.refl state, ?_⟩
        intro function source e m target m' hsource htarget hsimple
        subst state
        cases htarget
        exact ⟨rfl, rfl, fun _ heval => heval⟩)
      (fun s₁ s₂ s₃ hfirst htailProperty => by
        rcases htailProperty with ⟨htail, hinduction⟩
        refine ⟨Smallstep.Star.step hfirst htail rfl, ?_⟩
        intro function source e m target m' hsource htarget hsimple
        subst s₁
        subst s₃
        rcases hfirst with hfirst | hfirst
        · rcases compat_eval_steps_aux ge function source e m target m' s₂
            hsimple htail hfirst with ⟨middle, hs₂, hcompat₁, hmiddle⟩
          subst s₂
          rcases hinduction function middle e m target m' rfl rfl hmiddle with
            ⟨hmem, hcompat₂⟩
          refine ⟨hmem, ?_⟩
          rcases hcompat₁ with ⟨htype₁, heval₁⟩
          rcases hcompat₂ with ⟨htype₂, heval₂⟩
          exact ⟨htype₁.trans htype₂, fun value hvalue =>
            heval₁ value (heval₂ value hvalue)⟩
        · cases hfirst)
      hstar
  exact hproperty.2 function source e m target m' rfl rfl hsimple

theorem eval_simple_steps [ExternalCalls] (ge : Csem.genv)
    (function : Csyntax.function) (source : Csyntax.expr) (e : Csem.env)
    (m : Mem) (value : Val) (ty : Ctypes.type) (m' : Mem)
    (hstar : Smallstep.Star Csem.step ge
      (.ExprState function source .Kstop e m) E0
      (.ExprState function (.Eval value ty) .Kstop e m'))
    (hsimple : simple source) :
    m' = m ∧ ty = Csyntax.typeof source ∧
      eval_simple_rvalue ge e m source value := by
  rcases compat_eval_steps ge function source e m (.Eval value ty) m'
    hstar hsimple with ⟨hmem, htype, heval⟩
  exact ⟨hmem, htype.symm, heval value (.esr_val value ty)⟩

def inj (ge : Csem.genv) : Val.Meminj := fun block =>
  match Genv.find_symbol ge.genv_genv block with
  | some target => some (target, 0)
  | none => none

theorem mem_empty_not_valid_pointer (block : Block) (ofs : Int) :
    Mem.valid_pointer Mem.empty block ofs = false := by
  apply Bool.eq_false_iff.mpr
  intro hvalid
  exact Mem.perm_empty block ofs .Cur .Nonempty
    ((Mem.valid_pointer_nonempty_perm Mem.empty block ofs).mp hvalid)

theorem mem_empty_not_weak_valid_pointer (block : Block) (ofs : Int) :
    Mem.weak_valid_pointer Mem.empty block ofs = false := by
  simp [Mem.weak_valid_pointer, mem_empty_not_valid_pointer]

theorem sem_cast_match (ge : Csem.genv)
    (value₁ : Val) (ty₁ ty₂ : Ctypes.type) (m : Mem)
    (value₂ value₁' value₂' : Val)
    (hsem : sem_cast value₁ ty₁ ty₂ m = some value₂)
    (hcast : Initializers.do_cast value₁' ty₁ ty₂ = .ok value₂')
    (hinject : Val.inject (inj ge) value₁' value₁) :
    Val.inject (inj ge) value₂' value₂ := by
  unfold Initializers.do_cast at hcast
  cases heq : sem_cast value₁' ty₁ ty₂ Mem.empty with
  | none => simp [heq] at hcast
  | some result =>
      simp [heq] at hcast
      subst value₂'
      obtain ⟨target, htarget, hinjectTarget⟩ := sem_cast_inj
        (inj ge) Mem.empty m
        (by
          intro block₁ ofs block₂ delta hmap hvalid
          simp [mem_empty_not_weak_valid_pointer] at hvalid)
        value₁' ty₁ ty₂ result value₁ heq hinject
      rw [hsem] at htarget
      cases htarget
      exact hinjectTarget

theorem bool_val_match (ge : Csem.genv)
    (value : Val) (ty : Ctypes.type) (result : Bool)
    (target : Val) (m : Mem)
    (hbool : bool_val value ty Mem.empty = some result)
    (hinject : Val.inject (inj ge) value target) :
    bool_val target ty m = some result := by
  exact bool_val_inj (inj ge) Mem.empty m
    (by
      intro block₁ ofs block₂ delta hmap hvalid
      simp [mem_empty_not_weak_valid_pointer] at hvalid)
    value ty result target hbool hinject

theorem add_offset_match (ge : Csem.genv) (value : Val)
    (block : Block) (ofs : Ptrofs) (delta : Int)
    (hinject : Val.inject (inj ge) value (.Vptr block ofs)) :
    Val.inject (inj ge)
      (if Archi.ptr64 then
        Val.addl value (.Vlong (I64.repr delta))
      else
        Val.add value (.Vint (I32.repr delta)))
      (.Vptr block (POfs.add ofs (POfs.repr delta))) := by
  cases hinject with
  | inject_ptr sourceBlock sourceOfs targetBlock targetOfs displacement hmap hoffset =>
      simp only [Archi.ptr64, if_true, Val.addl, POfs.of_int64_eq]
      refine .inject_ptr sourceBlock
        (POfs.add sourceOfs (POfs.repr delta)) block
        (POfs.add ofs (POfs.repr delta)) displacement hmap ?_
      rw [hoffset, POfs.add_assoc, POfs.add_assoc]
      congr 1
      exact POfs.add_commut (POfs.repr displacement) (POfs.repr delta)
  | val_inject_undef =>
      simp only [Archi.ptr64, if_true, Val.addl]
      exact .val_inject_undef _

mutual
  theorem constval_rvalue (ge : Csem.genv) {m : Mem}
      {expression : Csyntax.expr} {value : Val}
      (heval : eval_simple_rvalue ge Csem.empty_env m expression value)
      (result : Val)
      (hconst : Initializers.constval ge.genv_cenv expression = .ok result) :
      Val.inject (inj ge) result value := by
    cases heval with
    | esr_val value ty =>
        cases value with
        | Vundef => simp [Initializers.constval] at hconst
        | Vint number =>
            simp [Initializers.constval] at hconst
            subst result
            exact .inject_int _
        | Vlong number =>
            simp [Initializers.constval] at hconst
            subst result
            exact .inject_long _
        | Vfloat number =>
            simp [Initializers.constval] at hconst
            subst result
            exact .inject_float _
        | Vsingle number =>
            simp [Initializers.constval] at hconst
            subst result
            exact .inject_single _
        | Vptr block ofs => simp [Initializers.constval] at hconst
    | esr_rvalof block ofs bf lvalue ty value hlvalue htype hderef =>
        cases hderef with
        | deref_loc_value chunk loaded hmode hvolatile hload =>
            simp [Initializers.constval, hmode] at hconst
        | deref_loc_volatile chunk trace loaded hmode hvolatile hload =>
            simp [Initializers.constval, hmode] at hconst
        | deref_loc_reference hmode =>
            have hlvalueConst : Initializers.constval ge.genv_cenv lvalue =
                .ok result := by
              simpa [Initializers.constval, hmode] using hconst
            exact (constval_lvalue ge hlvalue result hlvalueConst).2
        | deref_loc_copy hmode =>
            have hlvalueConst : Initializers.constval ge.genv_cenv lvalue =
                .ok result := by
              simpa [Initializers.constval, hmode] using hconst
            exact (constval_lvalue ge hlvalue result hlvalueConst).2
        | deref_loc_bitfield sz sg pos width loaded hload =>
            have hlvalueConst : Initializers.constval ge.genv_cenv lvalue =
                .ok result := by
              cases hmode : access_mode ty <;>
                simp [Initializers.constval, hmode] at hconst ⊢ <;> assumption
            have hfull := (constval_lvalue ge hlvalue result hlvalueConst).1
            contradiction
    | esr_addrof block ofs lvalue ty hlvalue =>
        exact (constval_lvalue ge hlvalue result hconst).2
    | esr_unop op arg ty source target harg hsem =>
        simp only [Initializers.constval] at hconst
        cases hargConst : Initializers.constval ge.genv_cenv arg with
        | error err => simp [hargConst] at hconst
        | ok source' =>
            simp only [hargConst] at hconst
            cases hsemConst : sem_unary_operation op source'
                (Csyntax.typeof arg) Mem.empty with
            | none => simp [hsemConst] at hconst
            | some target' =>
                simp [hsemConst] at hconst
                subst result
                obtain ⟨target'', htarget'', hinject⟩ :=
                  sem_unary_operation_inj (inj ge) Mem.empty m
                    (by
                      intro block₁ ofs block₂ delta hmap hvalid
                      simp [mem_empty_not_weak_valid_pointer] at hvalid)
                    op source' (Csyntax.typeof arg) target' source
                    hsemConst (constval_rvalue ge harg source' hargConst)
                rw [hsem] at htarget''
                cases htarget''
                exact hinject
    | esr_binop op left right ty leftValue rightValue target hleft hright hsem =>
        simp only [Initializers.constval] at hconst
        cases hleftConst : Initializers.constval ge.genv_cenv left with
        | error err => simp [hleftConst] at hconst
        | ok leftValue' =>
            simp only [hleftConst] at hconst
            cases hrightConst : Initializers.constval ge.genv_cenv right with
            | error err => simp [hrightConst] at hconst
            | ok rightValue' =>
                simp only [hrightConst] at hconst
                cases hsemConst : sem_binary_operation ge.genv_cenv op
                    leftValue' (Csyntax.typeof left) rightValue'
                    (Csyntax.typeof right) Mem.empty with
                | none => simp [hsemConst] at hconst
                | some target' =>
                    simp [hsemConst] at hconst
                    subst result
                    obtain ⟨target'', htarget'', hinject⟩ :=
                      sem_binary_operation_inj (inj ge) Mem.empty m
                        (by
                          intro block₁ ofs block₂ delta hmap hvalid
                          simp [mem_empty_not_valid_pointer] at hvalid)
                        (by
                          intro block₁ ofs block₂ delta hmap hvalid
                          simp [mem_empty_not_weak_valid_pointer] at hvalid)
                        (by
                          intro block₁ ofs block₂ delta hmap hvalid
                          simp [mem_empty_not_weak_valid_pointer] at hvalid)
                        (by
                          intro block₁ ofs₁ block₂ ofs₂ block₁' delta₁ block₂'
                            delta₂ hne hvalid₁ hvalid₂ hmap₁ hmap₂
                          simp [mem_empty_not_valid_pointer] at hvalid₁)
                        ge.genv_cenv op leftValue' (Csyntax.typeof left)
                        rightValue' (Csyntax.typeof right) target' leftValue rightValue
                        hsemConst (constval_rvalue ge hleft leftValue' hleftConst)
                        (constval_rvalue ge hright rightValue' hrightConst)
                    rw [hsem] at htarget''
                    cases htarget''
                    exact hinject
    | esr_cast ty arg source target harg hcast =>
        simp only [Initializers.constval] at hconst
        cases hargConst : Initializers.constval ge.genv_cenv arg with
        | error err => simp [hargConst] at hconst
        | ok source' =>
            simp only [hargConst] at hconst
            exact sem_cast_match ge source (Csyntax.typeof arg) ty m value
              source' result hcast hconst
              (constval_rvalue ge harg source' hargConst)
    | esr_sizeof sourceTy ty =>
        simp [Initializers.constval] at hconst
        subst result
        exact Val.inject_ptrofs (inj ge) _
    | esr_alignof sourceTy ty =>
        simp [Initializers.constval] at hconst
        subst result
        exact Val.inject_ptrofs (inj ge) _
    | esr_seqand_true left right ty leftValue rightValue target hleft hbool
        hright hcast =>
        simp only [Initializers.constval] at hconst
        cases hleftConst : Initializers.constval ge.genv_cenv left with
        | error err => simp [hleftConst] at hconst
        | ok leftValue' =>
            simp only [hleftConst] at hconst
            cases hrightConst : Initializers.constval ge.genv_cenv right with
            | error err => simp [hrightConst] at hconst
            | ok rightValue' =>
                simp only [hrightConst] at hconst
                cases hboolConst : bool_val leftValue' (Csyntax.typeof left)
                    Mem.empty with
                | none => simp [hboolConst] at hconst
                | some branch =>
                    have hboolTarget := bool_val_match ge leftValue'
                      (Csyntax.typeof left) branch leftValue m hboolConst
                      (constval_rvalue ge hleft leftValue' hleftConst)
                    cases branch
                    · simp [hboolConst] at hconst
                      simp [hbool] at hboolTarget
                    · simp [hboolConst] at hconst
                      exact sem_cast_match ge rightValue (Csyntax.typeof right)
                        type_bool m value rightValue' result hcast hconst
                        (constval_rvalue ge hright rightValue' hrightConst)
    | esr_seqand_false left right ty leftValue hleft hbool =>
        simp only [Initializers.constval] at hconst
        cases hleftConst : Initializers.constval ge.genv_cenv left with
        | error err => simp [hleftConst] at hconst
        | ok leftValue' =>
            simp only [hleftConst] at hconst
            cases hrightConst : Initializers.constval ge.genv_cenv right with
            | error err => simp [hrightConst] at hconst
            | ok rightValue' =>
                simp only [hrightConst] at hconst
                cases hboolConst : bool_val leftValue' (Csyntax.typeof left)
                    Mem.empty with
                | none => simp [hboolConst] at hconst
                | some branch =>
                    have hboolTarget := bool_val_match ge leftValue'
                      (Csyntax.typeof left) branch leftValue m hboolConst
                      (constval_rvalue ge hleft leftValue' hleftConst)
                    cases branch
                    · simp [hboolConst] at hconst
                      subst result
                      exact .inject_int _
                    · simp [hbool] at hboolTarget
    | esr_seqor_false left right ty leftValue rightValue target hleft hbool
        hright hcast =>
        simp only [Initializers.constval] at hconst
        cases hleftConst : Initializers.constval ge.genv_cenv left with
        | error err => simp [hleftConst] at hconst
        | ok leftValue' =>
            simp only [hleftConst] at hconst
            cases hrightConst : Initializers.constval ge.genv_cenv right with
            | error err => simp [hrightConst] at hconst
            | ok rightValue' =>
                simp only [hrightConst] at hconst
                cases hboolConst : bool_val leftValue' (Csyntax.typeof left)
                    Mem.empty with
                | none => simp [hboolConst] at hconst
                | some branch =>
                    have hboolTarget := bool_val_match ge leftValue'
                      (Csyntax.typeof left) branch leftValue m hboolConst
                      (constval_rvalue ge hleft leftValue' hleftConst)
                    cases branch
                    · simp [hboolConst] at hconst
                      exact sem_cast_match ge rightValue (Csyntax.typeof right)
                        type_bool m value rightValue' result hcast hconst
                        (constval_rvalue ge hright rightValue' hrightConst)
                    · simp [hbool] at hboolTarget
    | esr_seqor_true left right ty leftValue hleft hbool =>
        simp only [Initializers.constval] at hconst
        cases hleftConst : Initializers.constval ge.genv_cenv left with
        | error err => simp [hleftConst] at hconst
        | ok leftValue' =>
            simp only [hleftConst] at hconst
            cases hrightConst : Initializers.constval ge.genv_cenv right with
            | error err => simp [hrightConst] at hconst
            | ok rightValue' =>
                simp only [hrightConst] at hconst
                cases hboolConst : bool_val leftValue' (Csyntax.typeof left)
                    Mem.empty with
                | none => simp [hboolConst] at hconst
                | some branch =>
                    have hboolTarget := bool_val_match ge leftValue'
                      (Csyntax.typeof left) branch leftValue m hboolConst
                      (constval_rvalue ge hleft leftValue' hleftConst)
                    cases branch
                    · simp [hbool] at hboolTarget
                    · simp [hboolConst] at hconst
                      subst result
                      exact .inject_int _
    | esr_condition cond ifso ifnot ty target condValue branch branchValue
        hcond hbool hbranch hcast =>
        simp only [Initializers.constval] at hconst
        cases hcondConst : Initializers.constval ge.genv_cenv cond with
        | error err => simp [hcondConst] at hconst
        | ok condValue' =>
            simp only [hcondConst] at hconst
            cases hifsoConst : Initializers.constval ge.genv_cenv ifso with
            | error err => simp [hifsoConst] at hconst
            | ok ifsoValue' =>
                simp only [hifsoConst] at hconst
                cases hifnotConst : Initializers.constval ge.genv_cenv ifnot with
                | error err => simp [hifnotConst] at hconst
                | ok ifnotValue' =>
                    simp only [hifnotConst] at hconst
                    cases hboolConst : bool_val condValue'
                        (Csyntax.typeof cond) Mem.empty with
                    | none => simp [hboolConst] at hconst
                    | some branch' =>
                        have hboolTarget := bool_val_match ge condValue'
                          (Csyntax.typeof cond) branch' condValue m hboolConst
                          (constval_rvalue ge hcond condValue' hcondConst)
                        have hbranchEq : branch' = branch := by
                          rw [hbool] at hboolTarget
                          exact Option.some.inj hboolTarget.symm
                        subst branch'
                        cases branch
                        · simp [hboolConst] at hconst
                          exact sem_cast_match ge branchValue
                            (Csyntax.typeof ifnot) ty m value ifnotValue' result
                            hcast hconst
                            (constval_rvalue ge hbranch ifnotValue' hifnotConst)
                        · simp [hboolConst] at hconst
                          exact sem_cast_match ge branchValue
                            (Csyntax.typeof ifso) ty m value ifsoValue' result
                            hcast hconst
                            (constval_rvalue ge hbranch ifsoValue' hifsoConst)
    | esr_comma first second ty firstValue target hfirst hsecond =>
        simp only [Initializers.constval] at hconst
        cases hfirstConst : Initializers.constval ge.genv_cenv first with
        | error err => simp [hfirstConst] at hconst
        | ok firstValue' =>
            simp only [hfirstConst] at hconst
            exact constval_rvalue ge hsecond result hconst
    | esr_paren arg castTy ty source target harg hcast =>
        simp only [Initializers.constval] at hconst
        cases hargConst : Initializers.constval ge.genv_cenv arg with
        | error err => simp [hargConst] at hconst
        | ok source' =>
            simp only [hargConst] at hconst
            exact sem_cast_match ge source (Csyntax.typeof arg) castTy m value
              source' result hcast hconst
              (constval_rvalue ge harg source' hargConst)

  theorem constval_lvalue (ge : Csem.genv) {m : Mem}
      {expression : Csyntax.expr} {block : Block} {ofs : Ptrofs}
      {bf : Ctypes.bitfield}
      (heval : eval_simple_lvalue ge Csem.empty_env m expression block ofs bf)
      (result : Val)
      (hconst : Initializers.constval ge.genv_cenv expression = .ok result) :
      bf = .Full ∧ Val.inject (inj ge) result (.Vptr block ofs) := by
    cases heval with
    | esl_loc => simp [Initializers.constval] at hconst
    | esl_var_local id ty block hget =>
        simp [Csem.empty_env, PTree.gempty] at hget
    | esl_var_global id ty block hlocal hsymbol =>
        simp [Initializers.constval] at hconst
        subst result
        refine ⟨rfl, .inject_ptr id POfs.zero block POfs.zero 0 ?_ ?_⟩
        · simp [inj, hsymbol]
        · rfl
    | esl_deref arg ty block ofs harg =>
        exact ⟨rfl, constval_rvalue ge harg result hconst⟩
    | esl_field_struct record field ty block ofs id co attr delta bf hrecord
        htype hcomp hoffset =>
        cases bf with
        | Full =>
            simp only [Initializers.constval, htype, Initializers.lookup_composite,
              hcomp] at hconst
            simp only [Res.bind_def, Res.bind] at hconst
            rw [hoffset] at hconst
            simp only [Archi.ptr64, if_true] at hconst
            cases hrecordConst : Initializers.constval ge.genv_cenv record with
            | error err => simp [hrecordConst] at hconst
            | ok recordValue =>
                simp [hrecordConst] at hconst
                subst result
                exact ⟨rfl, add_offset_match ge recordValue block ofs delta
                  (constval_rvalue ge hrecord recordValue hrecordConst)⟩
        | Bits sz sg pos width =>
            simp only [Initializers.constval, htype, Initializers.lookup_composite,
              hcomp] at hconst
            simp only [Res.bind_def, Res.bind] at hconst
            rw [hoffset] at hconst
            cases hrecordConst : Initializers.constval ge.genv_cenv record <;>
              simp [hrecordConst] at hconst
    | esl_field_union record field ty block ofs id co attr delta bf hrecord
        htype hcomp hoffset =>
        cases bf with
        | Full =>
            simp only [Initializers.constval, htype, Initializers.lookup_composite,
              hcomp] at hconst
            simp only [Res.bind_def, Res.bind] at hconst
            rw [hoffset] at hconst
            simp only [Archi.ptr64, if_true] at hconst
            cases hrecordConst : Initializers.constval ge.genv_cenv record with
            | error err => simp [hrecordConst] at hconst
            | ok recordValue =>
                simp [hrecordConst] at hconst
                subst result
                exact ⟨rfl, add_offset_match ge recordValue block ofs delta
                  (constval_rvalue ge hrecord recordValue hrecordConst)⟩
        | Bits sz sg pos width =>
            simp only [Initializers.constval, htype, Initializers.lookup_composite,
              hcomp] at hconst
            simp only [Res.bind_def, Res.bind] at hconst
            rw [hoffset] at hconst
            cases hrecordConst : Initializers.constval ge.genv_cenv record <;>
              simp [hrecordConst] at hconst
end

theorem constval_simple (ge : Csem.genv) (expression : Csyntax.expr)
    (result : Val)
    (hconst : Initializers.constval ge.genv_cenv expression = .ok result) :
    simple expression := by
  induction expression using Csyntax.expr.rec
      (motive_2 := fun _ => True) generalizing result with
  | Eval => simp [simple]
  | Evar => simp [simple]
  | Efield record field ty ih =>
      simp only [simple]
      cases htype : Csyntax.typeof record with
      | Tstruct id attr =>
          simp only [Initializers.constval, htype] at hconst
          obtain ⟨co, hco, hrest⟩ := Res.bind_inversion hconst
          obtain ⟨offset, hoffset, hrest⟩ := Res.bind_inversion hrest
          obtain ⟨value, hvalue, hrest⟩ := Res.bind_inversion hrest
          exact ih value hvalue
      | Tunion id attr =>
          simp only [Initializers.constval, htype] at hconst
          obtain ⟨co, hco, hrest⟩ := Res.bind_inversion hconst
          obtain ⟨offset, hoffset, hrest⟩ := Res.bind_inversion hrest
          obtain ⟨value, hvalue, hrest⟩ := Res.bind_inversion hrest
          exact ih value hvalue
      | _ => simp [Initializers.constval, htype] at hconst
  | Evalof lvalue ty ih =>
      simp only [simple]
      cases hmode : access_mode ty <;>
        simp [Initializers.constval, hmode] at hconst
      all_goals exact ih result hconst
  | Ederef arg ty ih =>
      exact ih result (by simpa [Initializers.constval] using hconst)
  | Eaddrof arg ty ih =>
      exact ih result (by simpa [Initializers.constval] using hconst)
  | Eunop op arg ty ih =>
      simp only [simple, Initializers.constval] at hconst ⊢
      obtain ⟨value, hvalue, hrest⟩ := Res.bind_inversion hconst
      exact ih value hvalue
  | Ebinop op left right ty ihLeft ihRight =>
      simp only [simple, Initializers.constval] at hconst ⊢
      obtain ⟨leftValue, hleft, hrest⟩ := Res.bind_inversion hconst
      obtain ⟨rightValue, hright, hrest⟩ := Res.bind_inversion hrest
      exact ⟨ihLeft leftValue hleft, ihRight rightValue hright⟩
  | Ecast arg ty ih =>
      simp only [simple, Initializers.constval] at hconst ⊢
      obtain ⟨value, hvalue, hrest⟩ := Res.bind_inversion hconst
      exact ih value hvalue
  | Eseqand left right ty ihLeft ihRight =>
      simp only [simple, Initializers.constval] at hconst ⊢
      obtain ⟨leftValue, hleft, hrest⟩ := Res.bind_inversion hconst
      obtain ⟨rightValue, hright, hrest⟩ := Res.bind_inversion hrest
      exact ⟨ihLeft leftValue hleft, ihRight rightValue hright⟩
  | Eseqor left right ty ihLeft ihRight =>
      simp only [simple, Initializers.constval] at hconst ⊢
      obtain ⟨leftValue, hleft, hrest⟩ := Res.bind_inversion hconst
      obtain ⟨rightValue, hright, hrest⟩ := Res.bind_inversion hrest
      exact ⟨ihLeft leftValue hleft, ihRight rightValue hright⟩
  | Econdition cond ifso ifnot ty ihCond ihIfso ihIfnot =>
      simp only [simple, Initializers.constval] at hconst ⊢
      obtain ⟨condValue, hcond, hrest⟩ := Res.bind_inversion hconst
      obtain ⟨ifsoValue, hifso, hrest⟩ := Res.bind_inversion hrest
      obtain ⟨ifnotValue, hifnot, hrest⟩ := Res.bind_inversion hrest
      exact ⟨ihCond condValue hcond, ihIfso ifsoValue hifso,
        ihIfnot ifnotValue hifnot⟩
  | Esizeof => simp [simple]
  | Ealignof => simp [simple]
  | Eassign => simp [Initializers.constval] at hconst
  | Eassignop => simp [Initializers.constval] at hconst
  | Epostincr => simp [Initializers.constval] at hconst
  | Ecomma first second ty ihFirst ihSecond =>
      simp only [simple, Initializers.constval] at hconst ⊢
      obtain ⟨firstValue, hfirst, hsecond⟩ := Res.bind_inversion hconst
      exact ⟨ihFirst firstValue hfirst, ihSecond result hsecond⟩
  | Ecall => simp [Initializers.constval] at hconst
  | Ebuiltin => simp [Initializers.constval] at hconst
  | Eloc => simp [Initializers.constval] at hconst
  | Eparen arg castTy ty ih =>
      simp only [simple, Initializers.constval] at hconst ⊢
      obtain ⟨value, hvalue, hrest⟩ := Res.bind_inversion hconst
      exact ih value hvalue
  | Enil => trivial
  | Econs => trivial

theorem constval_steps [ExternalCalls] (ge : Csem.genv)
    (function : Csyntax.function) (expression : Csyntax.expr) (m : Mem)
    (constant runtime : Val) (ty : Ctypes.type) (m' : Mem)
    (hstar : Smallstep.Star Csem.step ge
      (.ExprState function expression .Kstop Csem.empty_env m) E0
      (.ExprState function (.Eval runtime ty) .Kstop Csem.empty_env m'))
    (hconst : Initializers.constval ge.genv_cenv expression = .ok constant) :
    m' = m ∧ ty = Csyntax.typeof expression ∧
      Val.inject (inj ge) constant runtime := by
  rcases eval_simple_steps ge function expression Csem.empty_env m runtime ty m'
    hstar (constval_simple ge expression constant hconst) with
    ⟨hmem, htype, heval⟩
  exact ⟨hmem, htype, constval_rvalue ge heval constant hconst⟩

theorem boidl_app (ge : Csem.genv) (il₂ il₁ : List InitData) :
    Genv.bytes_of_init_data_list ge.genv_genv (il₁ ++ il₂) =
      Genv.bytes_of_init_data_list ge.genv_genv il₁ ++
        Genv.bytes_of_init_data_list ge.genv_genv il₂ := by
  induction il₁ with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.cons_append, Genv.bytes_of_init_data_list, ih,
        List.append_assoc]

theorem boidl_rev_cons (ge : Csem.genv) (item : InitData)
    (items : List InitData) :
    Genv.bytes_of_init_data_list ge.genv_genv
        (items.reverse ++ [item]) =
      Genv.bytes_of_init_data_list ge.genv_genv items.reverse ++
        Genv.bytes_of_init_data ge.genv_genv item := by
  rw [boidl_app]
  simp [Genv.bytes_of_init_data_list]

private theorem boidl_reverse_cons (ge : Csem.genv) (item : InitData)
    (items : List InitData) :
    Genv.bytes_of_init_data_list ge.genv_genv (item :: items).reverse =
      Genv.bytes_of_init_data_list ge.genv_genv items.reverse ++
        Genv.bytes_of_init_data ge.genv_genv item := by
  simpa [List.reverse_cons] using boidl_rev_cons ge item items

def byte_of_int (number : Int32) : Byte :=
  BitVec.ofInt 8 (I32.unsigned number)

theorem byte_of_int_of_byte (byte : Byte) :
    byte_of_int (Initializers.int_of_byte byte) = byte := by
  apply BitVec.eq_of_toNat_eq
  simp [byte_of_int, Initializers.int_of_byte, I32.repr, I32.unsigned]
  have hlt := byte.isLt
  omega

theorem inj_bytes_1 (number : Int) :
    inj_bytes (encode_int 1 number) = [.Byte (BitVec.ofInt 8 number)] := by
  simp [encode_int, rev_if_be, Archi.big_endian, bytes_of_int, inj_bytes]

theorem inj_bytes_byte (byte : Byte) :
    inj_bytes (encode_int 1
      (I32.unsigned (Initializers.int_of_byte byte))) = [.Byte byte] := by
  rw [inj_bytes_1]
  congr 2
  exact byte_of_int_of_byte byte

theorem boidl_init_ints8 (ge : Csem.genv) (items : List Int32) :
    Genv.bytes_of_init_data_list ge.genv_genv
        (items.map InitData.Init_int8) =
      inj_bytes (items.map byte_of_int) := by
  induction items with
  | nil => rfl
  | cons item items ih =>
      simp only [List.map_cons, Genv.bytes_of_init_data_list,
        Genv.bytes_of_init_data]
      rw [inj_bytes_1, ih]
      rfl

theorem boidl_init_bytes (ge : Csem.genv) (items : List Byte) :
    Genv.bytes_of_init_data_list ge.genv_genv
        (items.map Initializers.Init_byte) = inj_bytes items := by
  induction items with
  | nil => rfl
  | cons item items ih =>
      simp only [List.map_cons, Genv.bytes_of_init_data_list,
        Initializers.Init_byte, Genv.bytes_of_init_data]
      rw [inj_bytes_byte, ih]
      rfl

theorem boidl_ints8 (ge : Csem.genv) (item : Int32) (count : Nat) :
    Genv.bytes_of_init_data_list ge.genv_genv
        (List.replicate count (.Init_int8 item)) =
      List.replicate count (.Byte (byte_of_int item)) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp only [List.replicate_succ, Genv.bytes_of_init_data_list,
        Genv.bytes_of_init_data]
      rw [inj_bytes_1, ih]
      rfl

theorem add_rev_bytes_spec (bytes : List Byte) (items : List InitData) :
    Initializers.add_rev_bytes bytes items =
      bytes.reverse.map Initializers.Init_byte ++ items := by
  induction bytes generalizing items with
  | nil => rfl
  | cons byte bytes ih =>
      simp only [Initializers.add_rev_bytes, List.reverse_cons, List.map_append,
        List.map_cons, List.map_nil, List.singleton_append,
        List.append_assoc, ih]

theorem add_rev_bytes_spec' (bytes : List Byte) (items : List InitData) :
    (Initializers.add_rev_bytes bytes items).reverse =
      items.reverse ++ bytes.map Initializers.Init_byte := by
  rw [add_rev_bytes_spec, List.reverse_append, List.map_reverse,
    List.reverse_reverse]

theorem add_zeros_spec (count : Int) (items : List InitData)
    (_hnonnegative : 0 ≤ count) :
    Initializers.add_zeros count items =
      List.replicate count.toNat (.Init_int8 I32.zero) ++ items := rfl

theorem decompose_spec (items : List InitData) (depth : Int)
    (bytes : List Byte) (rest : List InitData)
    (hdecompose : Initializers.decompose items depth = .ok (bytes, rest)) :
    ∃ numbers : List Int32,
      items = numbers.map InitData.Init_int8 ++ rest ∧
      bytes = numbers.reverse.map byte_of_int ∧
      numbers.length = depth.toNat := by
  have hrec : ∀ (items : List InitData) (accu : List Byte) (depth : Int)
      (bytes : List Byte) (rest : List InitData),
      Initializers.decompose_rec accu items depth = .ok (bytes, rest) →
      ∃ numbers : List Int32,
        items = numbers.map InitData.Init_int8 ++ rest ∧
        bytes = numbers.reverse.map byte_of_int ++ accu ∧
        numbers.length = depth.toNat := by
    intro items
    induction items with
    | nil =>
        intro accu depth bytes rest hresult
        by_cases hnonpositive : depth ≤ 0
        · rw [Initializers.decompose_rec.eq_def] at hresult
          dsimp only at hresult
          rw [if_pos hnonpositive] at hresult
          cases hresult
          refine ⟨[], rfl, ?_, ?_⟩
          · rfl
          · exact (Int.toNat_eq_zero.mpr hnonpositive).symm
        · rw [Initializers.decompose_rec.eq_def] at hresult
          dsimp only at hresult
          rw [if_neg hnonpositive] at hresult
          contradiction
    | cons item items ih =>
        intro accu depth bytes rest hresult
        by_cases hnonpositive : depth ≤ 0
        · rw [Initializers.decompose_rec.eq_def] at hresult
          dsimp only at hresult
          rw [if_pos hnonpositive] at hresult
          cases hresult
          refine ⟨[], rfl, ?_, ?_⟩
          · rfl
          · exact (Int.toNat_eq_zero.mpr hnonpositive).symm
        · rw [Initializers.decompose_rec.eq_def] at hresult
          dsimp only at hresult
          rw [if_neg hnonpositive] at hresult
          cases item with
          | Init_int8 number =>
              obtain ⟨numbers, hitems, hbytes, hlength⟩ :=
                ih (byte_of_int number :: accu) (depth - 1) bytes rest hresult
              refine ⟨number :: numbers, ?_, ?_, ?_⟩
              · simp only [List.map_cons, List.cons_append]
                rw [hitems]
              · rw [List.reverse_cons, List.map_append, hbytes]
                simp [List.append_assoc]
              · simp only [List.length_cons, hlength]
                have hdepth : 0 < depth := by omega
                have hsub : (depth - 1).toNat + 1 = depth.toNat := by
                  omega
                exact hsub
          | Init_int16 _ => simp at hresult
          | Init_int32 _ => simp at hresult
          | Init_int64 _ => simp at hresult
          | Init_float32 _ => simp at hresult
          | Init_float64 _ => simp at hresult
          | Init_space _ => simp at hresult
          | Init_addrof _ _ => simp at hresult
  obtain ⟨numbers, hitems, hbytes, hlength⟩ :=
    hrec items [] depth bytes rest hdecompose
  exact ⟨numbers, hitems, by simpa using hbytes, hlength⟩

theorem list_repeat_app {A : Type} (item : A) (count₂ count₁ : Nat) :
    List.replicate count₁ item ++ List.replicate count₂ item =
      List.replicate (count₁ + count₂) item := by
  induction count₁ with
  | zero => simp
  | succ count ih =>
      rw [List.replicate_succ, List.cons_append, ih]
      have hadd : count + 1 + count₂ = count + count₂ + 1 := by omega
      rw [hadd, List.replicate_succ]

theorem list_rev_repeat {A : Type} (item : A) (count : Nat) :
    (List.replicate count item).reverse = List.replicate count item :=
  List.reverse_replicate

private theorem max_zero_toNat (number : Int) :
    (max 0 number).toNat = number.toNat := by
  by_cases hnonnegative : 0 ≤ number
  · rw [Int.max_eq_right hnonnegative]
  · have hnonpositive : number ≤ 0 := by omega
    rw [Int.max_eq_left hnonpositive, Int.toNat_eq_zero.mpr hnonpositive]
    rfl

theorem normalize_boidl (ge : Csem.genv) (items : List InitData)
    (depth : Int) (result : List InitData)
    (hnormalize : Initializers.normalize items depth = .ok result) :
    Genv.bytes_of_init_data_list ge.genv_genv result.reverse =
      Genv.bytes_of_init_data_list ge.genv_genv items.reverse := by
  induction items generalizing depth result with
  | nil =>
      rw [Initializers.normalize.eq_def] at hnormalize
      dsimp only at hnormalize
      by_cases hdepth : depth ≤ 0
      · rw [if_pos hdepth] at hnormalize
        cases hnormalize
        rfl
      · rw [if_neg hdepth] at hnormalize
        contradiction
  | cons item items ih =>
      rw [Initializers.normalize.eq_def] at hnormalize
      dsimp only at hnormalize
      by_cases hdepth : depth ≤ 0
      · rw [if_pos hdepth] at hnormalize
        cases hnormalize
        rfl
      · rw [if_neg hdepth] at hnormalize
        cases item with
        | Init_int8 number =>
            obtain ⟨tail, htail, hresult⟩ := Res.bind_inversion hnormalize
            cases hresult
            rw [boidl_reverse_cons, boidl_reverse_cons,
              ih (depth - 1) tail htail]
        | Init_int16 number =>
            obtain ⟨tail, htail, hresult⟩ := Res.bind_inversion hnormalize
            cases hresult
            rw [add_rev_bytes_spec', boidl_app, boidl_init_bytes,
              ih (depth - 2) tail htail, boidl_reverse_cons]
            rfl
        | Init_int32 number =>
            obtain ⟨tail, htail, hresult⟩ := Res.bind_inversion hnormalize
            cases hresult
            rw [add_rev_bytes_spec', boidl_app, boidl_init_bytes,
              ih (depth - 4) tail htail, boidl_reverse_cons]
            rfl
        | Init_int64 number =>
            obtain ⟨tail, htail, hresult⟩ := Res.bind_inversion hnormalize
            cases hresult
            rw [add_rev_bytes_spec', boidl_app, boidl_init_bytes,
              ih (depth - 8) tail htail, boidl_reverse_cons]
            rfl
        | Init_float32 number =>
            obtain ⟨tail, htail, hresult⟩ := Res.bind_inversion hnormalize
            cases hresult
            rw [add_rev_bytes_spec', boidl_app, boidl_init_bytes,
              ih (depth - 4) tail htail, boidl_reverse_cons]
            rfl
        | Init_float64 number =>
            obtain ⟨tail, htail, hresult⟩ := Res.bind_inversion hnormalize
            cases hresult
            rw [add_rev_bytes_spec', boidl_app, boidl_init_bytes,
              ih (depth - 8) tail htail, boidl_reverse_cons]
            rfl
        | Init_addrof id ofs =>
            simp at hnormalize
        | Init_space count =>
            let normalizedCount := max 0 count
            change (if normalizedCount ≤ depth then
                (do
                  let tail ← Initializers.normalize items
                    (depth - normalizedCount)
                  .ok (Initializers.add_zeros normalizedCount tail))
              else
                .ok (Initializers.add_zeros depth
                  (.Init_space (normalizedCount - depth) :: items))) =
              .ok result at hnormalize
            have hnormalized : 0 ≤ normalizedCount := by
              exact Int.le_max_left 0 count
            have hcount : normalizedCount.toNat = count.toNat := by
              exact max_zero_toNat count
            by_cases hfits : normalizedCount ≤ depth
            · rw [if_pos hfits] at hnormalize
              obtain ⟨tail, htail, hresult⟩ :=
                Res.bind_inversion hnormalize
              cases hresult
              rw [add_zeros_spec normalizedCount tail hnormalized,
                List.reverse_append, boidl_app, list_rev_repeat,
                boidl_ints8, ih (depth - normalizedCount) tail htail,
                boidl_reverse_cons]
              simp only [Genv.bytes_of_init_data]
              have hzero : byte_of_int I32.zero = 0#8 := by rfl
              rw [hzero, hcount]
            · rw [if_neg hfits] at hnormalize
              cases hnormalize
              have hdepthNonnegative : 0 ≤ depth := by omega
              have hremaining : 0 ≤ normalizedCount - depth := by omega
              have hlength : (normalizedCount - depth).toNat + depth.toNat =
                  count.toNat := by
                rw [← hcount]
                omega
              rw [add_zeros_spec depth
                (.Init_space (normalizedCount - depth) :: items)
                hdepthNonnegative, List.reverse_append, boidl_app,
                list_rev_repeat, boidl_ints8, boidl_reverse_cons,
                boidl_reverse_cons]
              simp only [Genv.bytes_of_init_data, List.append_assoc]
              have hzero : byte_of_int I32.zero = 0#8 := by rfl
              rw [hzero]
              congr 1
              rw [list_repeat_app, hlength]

theorem trisection_boidl (ge : Csem.genv) (items : List InitData)
    (depth size : Int) (bytes₁ bytes₂ : List Byte) (rest : List InitData)
    (htrisection : Initializers.trisection items depth size =
      .ok (bytes₁, bytes₂, rest)) :
    Genv.bytes_of_init_data_list ge.genv_genv items.reverse =
        Genv.bytes_of_init_data_list ge.genv_genv rest.reverse ++
          inj_bytes bytes₂ ++ inj_bytes bytes₁ ∧
      bytes₁.length = depth.toNat ∧ bytes₂.length = size.toNat := by
  unfold Initializers.trisection at htrisection
  obtain ⟨normalized, hnormalize, htrisection⟩ :=
    Res.bind_inversion htrisection
  obtain ⟨⟨first, middle⟩, hfirst, htrisection⟩ :=
    Res.bind_inversion htrisection
  obtain ⟨⟨second, remainder⟩, hsecond, hresult⟩ :=
    Res.bind_inversion htrisection
  obtain ⟨numbers₁, hnormalized, hbytes₁, hlength₁⟩ :=
    decompose_spec normalized depth first middle hfirst
  obtain ⟨numbers₂, hmiddle, hbytes₂, hlength₂⟩ :=
    decompose_spec middle size second remainder hsecond
  cases hresult
  constructor
  · rw [← normalize_boidl ge items (depth + size) normalized hnormalize,
      hnormalized, hmiddle, List.reverse_append, List.reverse_append,
      boidl_app, boidl_app, ← List.map_reverse, ← List.map_reverse,
      boidl_init_ints8, boidl_init_ints8, ← hbytes₁, ← hbytes₂,
      List.append_assoc]
  · constructor
    · rw [hbytes₁, List.length_map,
        List.length_reverse, hlength₁]
    · rw [hbytes₂, List.length_map,
        List.length_reverse, hlength₂]

theorem store_init_data_loadbytes (ge : Csem.genv) {m m' : Mem}
    {b : Block} {p : Int} {i : InitData}
    (hstore : Genv.store_init_data ge.genv_genv m b p i = some m')
    (hnotspace : match i with | .Init_space _ => False | _ => True) :
    Mem.loadbytes m' b p (init_data_size i) =
      some (Genv.bytes_of_init_data ge.genv_genv i) := by
  cases i with
  | Init_int8 n =>
      simpa [Genv.store_init_data, init_data_size,
        Genv.bytes_of_init_data, encode_val, size_chunk, Vzero] using
        (Mem.loadbytes_store_same .Mint8unsigned m b p (.Vint n) m' hstore)
  | Init_int16 n =>
      simpa [Genv.store_init_data, init_data_size,
        Genv.bytes_of_init_data, encode_val, size_chunk] using
        (Mem.loadbytes_store_same .Mint16unsigned m b p (.Vint n) m' hstore)
  | Init_int32 n =>
      simpa [Genv.store_init_data, init_data_size,
        Genv.bytes_of_init_data, encode_val, size_chunk] using
        (Mem.loadbytes_store_same .Mint32 m b p (.Vint n) m' hstore)
  | Init_int64 n =>
      simpa [Genv.store_init_data, init_data_size,
        Genv.bytes_of_init_data, encode_val, size_chunk] using
        (Mem.loadbytes_store_same .Mint64 m b p (.Vlong n) m' hstore)
  | Init_float32 n =>
      simpa [Genv.store_init_data, init_data_size,
        Genv.bytes_of_init_data, encode_val, size_chunk] using
        (Mem.loadbytes_store_same .Mfloat32 m b p (.Vsingle n) m' hstore)
  | Init_float64 n =>
      simpa [Genv.store_init_data, init_data_size,
        Genv.bytes_of_init_data, encode_val, size_chunk] using
        (Mem.loadbytes_store_same .Mfloat64 m b p (.Vfloat n) m' hstore)
  | Init_space _ => exact False.elim hnotspace
  | Init_addrof id ofs =>
      simp only [Genv.store_init_data] at hstore
      cases hfind : Genv.find_symbol ge.genv_genv id with
      | none => simp [hfind] at hstore
      | some b' =>
          simp only [hfind] at hstore
          simpa [Genv.bytes_of_init_data, hfind, Mptr, Archi.ptr64,
            encode_val] using
            (Mem.loadbytes_store_same Mptr m b p (.Vptr b' ofs) m' hstore)

def idvalid (ge : Csem.genv) : InitData → Prop
  | .Init_addrof symbol _ =>
      ∃ b, Genv.find_symbol ge.genv_genv symbol = some b
  | _ => True

def idlvalid (ge : Csem.genv) : Int → List InitData → Prop
  | _, [] => True
  | pos, item :: items =>
      Genv.init_data_alignment item ∣ pos ∧ idvalid ge item ∧
        idlvalid ge (pos + init_data_size item) items

theorem idlvalid_app (ge : Csem.genv) (items₂ items₁ : List InitData)
    (pos : Int) :
    idlvalid ge pos (items₁ ++ items₂) ↔
      idlvalid ge pos items₁ ∧
        idlvalid ge (pos + init_data_list_size items₁) items₂ := by
  induction items₁ generalizing pos with
  | nil => simp [idlvalid, init_data_list_size]
  | cons item items ih =>
      simp only [List.cons_append, idlvalid, init_data_list_size]
      rw [ih]
      constructor
      · rintro ⟨halign, hvalid, hitems, htail⟩
        exact ⟨⟨halign, hvalid, hitems⟩, by
          simpa [Int.add_assoc] using htail⟩
      · rintro ⟨⟨halign, hvalid, hitems⟩, htail⟩
        exact ⟨halign, hvalid, hitems, by
          simpa [Int.add_assoc] using htail⟩

private theorem init_bytes_valid (ge : Csem.genv) (bytes : List Byte)
    (pos : Int) : idlvalid ge pos (bytes.map Initializers.Init_byte) := by
  induction bytes generalizing pos with
  | nil => trivial
  | cons byte bytes ih =>
      simp only [List.map_cons, idlvalid]
      refine ⟨?_, ?_, ih (pos + init_data_size (Initializers.Init_byte byte))⟩
      · exact Int.one_dvd pos
      · trivial

theorem add_rev_bytes_valid (ge : Csem.genv) (items : List InitData)
    (bytes : List Byte) (hvalid : idlvalid ge 0 items.reverse) :
    idlvalid ge 0 (Initializers.add_rev_bytes bytes items).reverse := by
  rw [add_rev_bytes_spec', idlvalid_app]
  exact ⟨hvalid, init_bytes_valid ge bytes
    (0 + init_data_list_size items.reverse)⟩

private theorem init_zeros_valid (ge : Csem.genv) (count : Nat) (pos : Int) :
    idlvalid ge pos (List.replicate count (.Init_int8 I32.zero)) := by
  induction count generalizing pos with
  | zero => trivial
  | succ count ih =>
      simp only [List.replicate_succ, idlvalid]
      exact ⟨Int.one_dvd pos, trivial,
        ih (pos + init_data_size (.Init_int8 I32.zero))⟩

theorem add_zeros_valid (ge : Csem.genv) (items : List InitData)
    (count : Int) (hcount : 0 ≤ count)
    (hvalid : idlvalid ge 0 items.reverse) :
    idlvalid ge 0 (Initializers.add_zeros count items).reverse := by
  rw [add_zeros_spec count items hcount, List.reverse_append,
    List.reverse_replicate, idlvalid_app]
  exact ⟨hvalid, init_zeros_valid ge count.toNat
    (0 + init_data_list_size items.reverse)⟩

private theorem idlvalid_reverse_cons_tail (ge : Csem.genv)
    (item : InitData) (items : List InitData)
    (hvalid : idlvalid ge 0 (item :: items).reverse) :
    idlvalid ge 0 items.reverse := by
  rw [List.reverse_cons, idlvalid_app] at hvalid
  exact hvalid.1

private theorem idlvalid_reverse_cons_int8 (ge : Csem.genv)
    (number : Int32) (items : List InitData)
    (hvalid : idlvalid ge 0 items.reverse) :
    idlvalid ge 0 (.Init_int8 number :: items).reverse := by
  rw [List.reverse_cons, idlvalid_app]
  refine ⟨hvalid, ?_⟩
  simp [idlvalid, idvalid, Genv.init_data_alignment]

private theorem idlvalid_reverse_cons_space (ge : Csem.genv)
    (count : Int) (items : List InitData)
    (hvalid : idlvalid ge 0 items.reverse) :
    idlvalid ge 0 (.Init_space count :: items).reverse := by
  rw [List.reverse_cons, idlvalid_app]
  refine ⟨hvalid, ?_⟩
  simp [idlvalid, idvalid, Genv.init_data_alignment]

theorem normalize_valid (ge : Csem.genv) (items : List InitData)
    (depth : Int) (result : List InitData)
    (hnormalize : Initializers.normalize items depth = .ok result)
    (hvalid : idlvalid ge 0 items.reverse) :
    idlvalid ge 0 result.reverse := by
  induction items generalizing depth result with
  | nil =>
      rw [Initializers.normalize.eq_def] at hnormalize
      dsimp only at hnormalize
      by_cases hdepth : depth ≤ 0
      · rw [if_pos hdepth] at hnormalize
        cases hnormalize
        exact hvalid
      · rw [if_neg hdepth] at hnormalize
        contradiction
  | cons item items ih =>
      have htailValid := idlvalid_reverse_cons_tail ge item items hvalid
      rw [Initializers.normalize.eq_def] at hnormalize
      dsimp only at hnormalize
      by_cases hdepth : depth ≤ 0
      · rw [if_pos hdepth] at hnormalize
        cases hnormalize
        exact hvalid
      · rw [if_neg hdepth] at hnormalize
        cases item with
        | Init_int8 number =>
            obtain ⟨tail, htail, hresult⟩ := Res.bind_inversion hnormalize
            cases hresult
            exact idlvalid_reverse_cons_int8 ge number tail
              (ih (depth - 1) tail htail htailValid)
        | Init_int16 number =>
            obtain ⟨tail, htail, hresult⟩ := Res.bind_inversion hnormalize
            cases hresult
            exact add_rev_bytes_valid ge tail
              (encode_int 2 (I32.unsigned number))
              (ih (depth - 2) tail htail htailValid)
        | Init_int32 number =>
            obtain ⟨tail, htail, hresult⟩ := Res.bind_inversion hnormalize
            cases hresult
            exact add_rev_bytes_valid ge tail
              (encode_int 4 (I32.unsigned number))
              (ih (depth - 4) tail htail htailValid)
        | Init_int64 number =>
            obtain ⟨tail, htail, hresult⟩ := Res.bind_inversion hnormalize
            cases hresult
            exact add_rev_bytes_valid ge tail
              (encode_int 8 (I64.unsigned number))
              (ih (depth - 8) tail htail htailValid)
        | Init_float32 number =>
            obtain ⟨tail, htail, hresult⟩ := Res.bind_inversion hnormalize
            cases hresult
            exact add_rev_bytes_valid ge tail
              (encode_int 4 (I32.unsigned number.to_bits))
              (ih (depth - 4) tail htail htailValid)
        | Init_float64 number =>
            obtain ⟨tail, htail, hresult⟩ := Res.bind_inversion hnormalize
            cases hresult
            exact add_rev_bytes_valid ge tail
              (encode_int 8 (I64.unsigned number.to_bits))
              (ih (depth - 8) tail htail htailValid)
        | Init_addrof _ _ => simp at hnormalize
        | Init_space count =>
            let normalizedCount := max 0 count
            change (if normalizedCount ≤ depth then
                (do
                  let tail ← Initializers.normalize items
                    (depth - normalizedCount)
                  .ok (Initializers.add_zeros normalizedCount tail))
              else
                .ok (Initializers.add_zeros depth
                  (.Init_space (normalizedCount - depth) :: items))) =
              .ok result at hnormalize
            have hnormalized : 0 ≤ normalizedCount := Int.le_max_left 0 count
            by_cases hfits : normalizedCount ≤ depth
            · rw [if_pos hfits] at hnormalize
              obtain ⟨tail, htail, hresult⟩ :=
                Res.bind_inversion hnormalize
              cases hresult
              exact add_zeros_valid ge tail normalizedCount hnormalized
                (ih (depth - normalizedCount) tail htail htailValid)
            · rw [if_neg hfits] at hnormalize
              cases hnormalize
              have hdepthNonnegative : 0 ≤ depth := by omega
              apply add_zeros_valid ge
                (.Init_space (normalizedCount - depth) :: items) depth
                hdepthNonnegative
              exact idlvalid_reverse_cons_space ge
                (normalizedCount - depth) items htailValid

theorem trisection_valid (ge : Csem.genv) (items : List InitData)
    (depth size : Int) (bytes₁ bytes₂ : List Byte) (rest : List InitData)
    (htrisection : Initializers.trisection items depth size =
      .ok (bytes₁, bytes₂, rest))
    (hvalid : idlvalid ge 0 items.reverse) :
    idlvalid ge 0 rest.reverse := by
  unfold Initializers.trisection at htrisection
  obtain ⟨normalized, hnormalize, htrisection⟩ :=
    Res.bind_inversion htrisection
  obtain ⟨⟨first, middle⟩, hfirst, htrisection⟩ :=
    Res.bind_inversion htrisection
  obtain ⟨⟨second, remainder⟩, hsecond, hresult⟩ :=
    Res.bind_inversion htrisection
  obtain ⟨numbers₁, hnormalized, _, _⟩ :=
    decompose_spec normalized depth first middle hfirst
  obtain ⟨numbers₂, hmiddle, _, _⟩ :=
    decompose_spec middle size second remainder hsecond
  have hnormalizedValid :=
    normalize_valid ge items (depth + size) normalized hnormalize hvalid
  cases hresult
  rw [hnormalized, hmiddle, List.reverse_append, List.reverse_append,
    idlvalid_app, idlvalid_app] at hnormalizedValid
  exact hnormalizedValid.1.1

theorem init_data_size_boid (ge : Csem.genv) (item : InitData) :
    init_data_size item =
      Int.ofNat (Genv.bytes_of_init_data ge.genv_genv item).length := by
  rw [Genv.bytes_of_init_data_length]
  exact (Int.toNat_of_nonneg (init_data_size_pos item)).symm

theorem init_data_list_size_boidl (ge : Csem.genv)
    (items : List InitData) :
    init_data_list_size items =
      Int.ofNat (Genv.bytes_of_init_data_list ge.genv_genv items).length := by
  rw [Genv.bytes_of_init_data_list_length]
  exact (Int.toNat_of_nonneg (init_data_list_size_pos items)).symm

theorem init_data_list_size_app (items₁ items₂ : List InitData) :
    init_data_list_size (items₁ ++ items₂) =
      init_data_list_size items₁ + init_data_list_size items₂ := by
  induction items₁ with
  | nil => simp [init_data_list_size]
  | cons item items ih =>
      simp only [List.cons_append, init_data_list_size]
      omega

def reads_as_zeros (m : Mem) (b : Block) (lo hi : Int) : Prop :=
  ∀ pos, lo ≤ pos ∧ pos < hi →
    Mem.loadbytes m b pos 1 = some [.Byte 0#8]

theorem reads_as_zeros_mono {m : Mem} {b : Block}
    {from₁ from₂ to₁ to₂ : Int}
    (hzeros : reads_as_zeros m b from₁ to₁)
    (hfrom : from₁ ≤ from₂) (hto : to₂ ≤ to₁) :
    reads_as_zeros m b from₂ to₂ := by
  intro pos hpos
  apply hzeros pos
  omega

theorem reads_as_zeros_unchanged (P : Block → Int → Prop)
    {m m' : Mem} {b : Block} {lo hi : Int}
    (hzeros : reads_as_zeros m b lo hi)
    (hunchanged : Mem.unchanged_on P m m')
    (hprotected : ∀ pos, lo ≤ pos ∧ pos < hi → P b pos) :
    reads_as_zeros m' b lo hi := by
  intro pos hpos
  have hload := hzeros pos hpos
  have hrange := Mem.loadbytes_range_perm m b pos 1 [.Byte 0#8] hload
  have hread : Mem.perm m b pos .Cur .Readable := hrange pos (by omega)
  have hvalid := Mem.perm_valid_block m b pos .Cur .Readable hread
  rw [Mem.loadbytes_unchanged_on_1 hunchanged hvalid]
  · exact hload
  · intro offset hlower hupper
    apply hprotected offset
    omega

theorem reads_as_zeros_loadbytes {m : Mem} {b : Block} {lo hi : Int}
    (hzeros : reads_as_zeros m b lo hi) (len pos : Int)
    (hfrom : lo ≤ pos) (hto : pos + len ≤ hi) (hlen : 0 ≤ len) :
    Mem.loadbytes m b pos len =
      some (List.replicate len.toNat (.Byte 0#8)) := by
  have aux : ∀ (count : Nat) (offset : Int), lo ≤ offset →
      offset + (count : Int) ≤ hi →
      Mem.loadbytes m b offset (count : Int) =
        some (List.replicate count (.Byte 0#8)) := by
    intro count
    induction count with
    | zero =>
        intro offset _ _
        simpa using Mem.loadbytes_empty m b offset 0 (by omega)
    | succ count ih =>
        intro offset hoffset hbound
        have hfirst : Mem.loadbytes m b offset 1 = some [.Byte 0#8] := by
          apply hzeros offset
          exact ⟨hoffset, by omega⟩
        have hrest : Mem.loadbytes m b (offset + 1) (count : Int) =
            some (List.replicate count (.Byte 0#8)) := by
          apply ih (offset + 1)
          · omega
          · push_cast at hbound ⊢
            omega
        have hconcat := Mem.loadbytes_concat m b offset 1 (count : Int)
          [.Byte 0#8] (List.replicate count (.Byte 0#8))
          hfirst hrest (by omega) (by omega)
        have hadd : (1 : Int) + (count : Int) = (count : Int) + 1 := by omega
        rw [hadd] at hconcat
        simpa [List.replicate_succ] using hconcat
  have hcast : (len.toNat : Int) = len := Int.toNat_of_nonneg hlen
  rw [← hcast] at hto ⊢
  exact aux len.toNat pos hfrom hto

theorem reads_as_zeros_equiv (m : Mem) (b : Block) (lo hi : Int) :
    reads_as_zeros m b lo hi ↔
      Genv.readbytes_as_zero m b lo (hi - lo) := by
  constructor
  · intro hzeros pos count hpos hbound
    apply reads_as_zeros_loadbytes hzeros (count : Int) pos hpos
    · push_cast at hbound ⊢
      omega
    · omega
  · intro hzero pos hpos
    have hload := hzero pos 1 hpos.1 (by omega)
    simpa using hload

structure match_state (ge : Csem.genv) (s : Initializers.state)
    (m : Mem) (b : Block) : Prop where
  match_range : 0 ≤ s.curr ∧ s.curr ≤ s.total_size
  match_contents :
    Mem.loadbytes m b 0 s.curr =
      some (Genv.bytes_of_init_data_list ge.genv_genv s.init.reverse)
  match_valid : idlvalid ge 0 s.init.reverse
  match_uninitialized : reads_as_zeros m b s.curr s.total_size

theorem match_size (ge : Csem.genv) (s : Initializers.state)
    (m : Mem) (b : Block) (hmatch : match_state ge s m b) :
    init_data_list_size s.init.reverse = s.curr := by
  rw [init_data_list_size_boidl]
  rw [Mem.loadbytes_length m b 0 s.curr _ hmatch.match_contents]
  exact Int.toNat_of_nonneg hmatch.match_range.1

theorem curr_pad_to (s : Initializers.state) (pos : Int) :
    s.curr ≤ (Initializers.pad_to s pos).curr ∧
      pos ≤ (Initializers.pad_to s pos).curr := by
  unfold Initializers.pad_to
  split <;> simp_all <;> omega

theorem total_size_pad_to (s : Initializers.state) (pos : Int) :
    (Initializers.pad_to s pos).total_size = s.total_size := by
  unfold Initializers.pad_to
  split <;> rfl

theorem pad_to_correct (ge : Csem.genv) (pos : Int)
    (s : Initializers.state) (m : Mem) (b : Block)
    (hmatch : match_state ge s m b) (hpos : pos ≤ s.total_size) :
    match_state ge (Initializers.pad_to s pos) m b := by
  by_cases hbefore : pos ≤ s.curr
  · simpa [Initializers.pad_to, hbefore] using hmatch
  · have hcurr : s.curr < pos := by omega
    have hgap : 0 ≤ pos - s.curr := by omega
    have hzeros : Mem.loadbytes m b s.curr (pos - s.curr) =
        some (List.replicate (pos - s.curr).toNat (.Byte 0#8)) := by
      apply reads_as_zeros_loadbytes hmatch.match_uninitialized
      · omega
      · omega
      · exact hgap
    have hzeros' : Mem.loadbytes m b (0 + s.curr) (pos - s.curr) =
        some (List.replicate (pos - s.curr).toNat (.Byte 0#8)) := by
      simpa using hzeros
    have hcontents := Mem.loadbytes_concat m b 0 s.curr (pos - s.curr)
      (Genv.bytes_of_init_data_list ge.genv_genv s.init.reverse)
      (List.replicate (pos - s.curr).toNat (.Byte 0#8))
      hmatch.match_contents hzeros' hmatch.match_range.1 hgap
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Initializers.pad_to, if_neg hbefore]
      have hcurrNonnegative := hmatch.match_range.1
      exact ⟨by omega, hpos⟩
    · simp only [Initializers.pad_to, if_neg hbefore]
      rw [boidl_reverse_cons]
      simp only [Genv.bytes_of_init_data]
      simpa [show s.curr + (pos - s.curr) = pos by omega] using hcontents
    · simp only [Initializers.pad_to, if_neg hbefore]
      exact idlvalid_reverse_cons_space ge (pos - s.curr) s.init
        hmatch.match_valid
    · simp only [Initializers.pad_to, if_neg hbefore]
      exact reads_as_zeros_mono hmatch.match_uninitialized
        (by omega) (by omega)

private theorem list_append_injective_right {A : Type}
    {left₁ right₁ left₂ right₂ : List A}
    (heq : left₁ ++ right₁ = left₂ ++ right₂)
    (hlength : right₁.length = right₂.length) :
    left₁ = left₂ ∧ right₁ = right₂ := by
  have htotal := congrArg List.length heq
  simp only [List.length_append] at htotal
  have hleft : left₁.length = left₂.length := by omega
  exact List.append_inj heq hleft

theorem trisection_correct (ge : Csem.genv) (s : Initializers.state)
    (m : Mem) (b : Block) (pos size : Int)
    (bytes₁ bytes₂ : List Byte) (rest : List InitData)
    (hmatch : match_state ge s m b)
    (htrisection : Initializers.trisection s.init
      (s.curr - (pos + size)) size = .ok (bytes₁, bytes₂, rest))
    (hpos : 0 ≤ pos) (hbound : pos + size ≤ s.curr)
    (hsize : 0 ≤ size) :
    Mem.loadbytes m b 0 pos =
        some (Genv.bytes_of_init_data_list ge.genv_genv rest.reverse) ∧
      Mem.loadbytes m b pos size = some (inj_bytes bytes₂) ∧
      Mem.loadbytes m b (pos + size) (s.curr - (pos + size)) =
        some (inj_bytes bytes₁) := by
  let depth := s.curr - (pos + size)
  have hdepth : 0 ≤ depth := by simp only [depth]; omega
  obtain ⟨hbytes, hlength₁, hlength₂⟩ :=
    trisection_boidl ge s.init depth size bytes₁ bytes₂ rest
      (by simpa only [depth] using htrisection)
  have hcurr : s.curr = (pos + size) + depth := by
    simp only [depth]
    omega
  have hall : Mem.loadbytes m b 0 ((pos + size) + depth) =
      some (Genv.bytes_of_init_data_list ge.genv_genv s.init.reverse) := by
    rw [← hcurr]
    exact hmatch.match_contents
  obtain ⟨front, suffix, hfront, hsuffix, hallBytes⟩ :=
    Mem.loadbytes_split m b 0 (pos + size) depth _ hall
      (by omega) hdepth
  have hsuffix' : Mem.loadbytes m b (pos + size) depth = some suffix := by
    simpa using hsuffix
  obtain ⟨initialPart, middle, hinitial, hmiddle, hfrontBytes⟩ :=
    Mem.loadbytes_split m b 0 pos size front hfront hpos hsize
  have hmiddle' : Mem.loadbytes m b pos size = some middle := by
    simpa using hmiddle
  have heq₁ :
      (Genv.bytes_of_init_data_list ge.genv_genv rest.reverse ++
          inj_bytes bytes₂) ++ inj_bytes bytes₁ =
        front ++ suffix := by
    rw [← hbytes, hallBytes]
  have hsuffixLength := Mem.loadbytes_length m b (pos + size) depth
    suffix hsuffix'
  have hinj₁Length : (inj_bytes bytes₁).length = suffix.length := by
    rw [length_inj_bytes, hlength₁, hsuffixLength]
  obtain ⟨hfrontEq, hsuffixEq⟩ :=
    list_append_injective_right heq₁ hinj₁Length
  have heq₂ :
      Genv.bytes_of_init_data_list ge.genv_genv rest.reverse ++
          inj_bytes bytes₂ = initialPart ++ middle := by
    rw [hfrontEq, hfrontBytes]
  have hmiddleLength := Mem.loadbytes_length m b pos size middle hmiddle'
  have hinj₂Length : (inj_bytes bytes₂).length = middle.length := by
    rw [length_inj_bytes, hlength₂, hmiddleLength]
  obtain ⟨hinitialEq, hmiddleEq⟩ :=
    list_append_injective_right heq₂ hinj₂Length
  refine ⟨?_, ?_, ?_⟩
  · rw [hinitialEq]
    exact hinitial
  · rw [hmiddleEq]
    exact hmiddle'
  · rw [hsuffixEq]
    simpa only [depth] using hsuffix'

theorem decode_int_zero_ext (count : Int) (bytes : List Byte)
    (hcount : 0 ≤ count ∧ count ≤ 4)
    (hlength : count = Int.ofNat bytes.length) :
    I32.zero_ext (count * 8).toNat (I32.repr (decode_int bytes)) =
      I32.repr (decode_int bytes) := by
  have hrange : 0 ≤ decode_int bytes ∧
      decode_int bytes < (2 : Int) ^ (bytes.length * 8) := by
    unfold decode_int
    simpa [rev_if_be_length] using int_of_bytes_range (rev_if_be bytes)
  have hexponent : (count * 8).toNat = bytes.length * 8 := by
    subst count
    rw [Int.toNat_mul] <;> simp
  have hpowNat : (2 : Nat) ^ (bytes.length * 8) ≤ (2 : Nat) ^ 32 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : (2 : Int) ^ (bytes.length * 8) ≤ I32.modulus := by
    have hcast : ((2 : Nat) ^ (bytes.length * 8) : Int) ≤
        ((2 : Nat) ^ 32 : Int) := Int.ofNat_le.mpr hpowNat
    simpa [Int.natCast_pow, I32.modulus] using hcast
  have hunsigned : I32.unsigned (I32.repr (decode_int bytes)) =
      decode_int bytes := by
    apply I32.unsigned_repr
    · exact hrange.1
    · have hmodulus : decode_int bytes < I32.modulus := by omega
      change decode_int bytes < 4294967296 at hmodulus
      change decode_int bytes ≤ 4294967295
      omega
  calc
    I32.zero_ext (count * 8).toNat (I32.repr (decode_int bytes)) =
        I32.repr (I32.unsigned
          (I32.zero_ext (count * 8).toNat
            (I32.repr (decode_int bytes)))) :=
      (I32.repr_unsigned _).symm
    _ = I32.repr (I32.unsigned (I32.repr (decode_int bytes))) := by
      congr 1
      rw [I32.zero_ext_mod, hunsigned, hexponent,
        Int.emod_eq_of_lt hrange.1 hrange.2]
    _ = I32.repr (decode_int bytes) := by rw [hunsigned]

theorem load_int_correct (ge : Csem.genv) (s : Initializers.state)
    (m : Mem) (b : Block) (pos : Int) (isz : intsize)
    (result : Int32) (value : Val) (hmatch : match_state ge s m b)
    (hloadInt : Initializers.load_int s pos isz = .ok result)
    (hload : Mem.load (chunk_for_carrier isz) m b pos = some value) :
    value = .Vint result := by
  let chunk := chunk_for_carrier isz
  let size := size_chunk chunk
  have hsize : 0 < size := size_chunk_pos chunk
  have hvalid := Mem.load_valid_access m chunk b pos value
    (by simpa only [chunk] using hload)
  have hpos : 0 ≤ pos := by
    by_cases hnonnegative : 0 ≤ pos
    · exact hnonnegative
    · simp [Initializers.load_int, hnonnegative,
        Res.assertionFailed] at hloadInt
  have hbound : pos + size ≤ s.total_size := by
    by_cases hinsize : pos + size ≤ s.total_size
    · exact hinsize
    · have houtside :
          ¬ pos + size_chunk (chunk_for_carrier isz) ≤ s.total_size := by
        simpa only [size, chunk] using hinsize
      simp [Initializers.load_int, hpos, houtside,
        Res.assertionFailed] at hloadInt
  unfold Initializers.load_int at hloadInt
  dsimp only at hloadInt
  have hposDecide : decide (0 ≤ pos) = true := by simp [hpos]
  have hboundDecide : decide (pos + size ≤ s.total_size) = true := by
    simp [hbound]
  simp only [chunk, size, hposDecide, hboundDecide, Bool.true_and,
    Bool.not_true, Bool.false_eq_true, if_false] at hloadInt
  let padded := Initializers.pad_to s (pos + size)
  obtain ⟨⟨bytes₁, bytes₂, rest⟩, htrisection, hresult⟩ :=
    Res.bind_inversion hloadInt
  have hresultEq : result = I32.repr (decode_int bytes₂) := by
    injection hresult with heq
    simpa using heq.symm
  have hpadded : match_state ge padded m b :=
    pad_to_correct ge (pos + size) s m b hmatch hbound
  have hpaddedBound : pos + size ≤ padded.curr :=
    (curr_pad_to s (pos + size)).2
  obtain ⟨_, hbytes, _⟩ := trisection_correct ge padded m b pos size
    bytes₁ bytes₂ rest hpadded (by simpa only [padded] using htrisection)
    hpos hpaddedBound (by omega)
  have hbytesLength := Mem.loadbytes_length m b pos size
    (inj_bytes bytes₂) hbytes
  rw [length_inj_bytes] at hbytesLength
  have hdecoded := Mem.loadbytes_load chunk m b pos (inj_bytes bytes₂)
    (by simpa only [size] using hbytes) hvalid.2
  have hvalue : value = decode_val chunk (inj_bytes bytes₂) := by
    rw [hload] at hdecoded
    exact Option.some.inj hdecoded
  cases isz with
  | I8 =>
      have hlen : bytes₂.length = 1 := by
        simpa [size, chunk, chunk_for_carrier, size_chunk] using hbytesLength
      have hzero : I32.zero_ext 8 (I32.repr (decode_int bytes₂)) =
          I32.repr (decode_int bytes₂) := by
        simpa using decode_int_zero_ext 1 bytes₂ (by omega)
          (by rw [hlen]; rfl)
      have hvalue' : value =
          .Vint (I32.zero_ext 8 (I32.repr (decode_int bytes₂))) := by
        simpa [chunk, chunk_for_carrier, decode_val, proj_inj_bytes] using hvalue
      rw [hzero] at hvalue'
      simpa only [hresultEq] using hvalue'
  | I16 =>
      have hlen : bytes₂.length = 2 := by
        simpa [size, chunk, chunk_for_carrier, size_chunk] using hbytesLength
      have hzero : I32.zero_ext 16 (I32.repr (decode_int bytes₂)) =
          I32.repr (decode_int bytes₂) := by
        simpa using decode_int_zero_ext 2 bytes₂ (by omega)
          (by rw [hlen]; rfl)
      have hvalue' : value =
          .Vint (I32.zero_ext 16 (I32.repr (decode_int bytes₂))) := by
        simpa [chunk, chunk_for_carrier, decode_val, proj_inj_bytes] using hvalue
      rw [hzero] at hvalue'
      simpa only [hresultEq] using hvalue'
  | I32 =>
      have hvalue' : value = .Vint (I32.repr (decode_int bytes₂)) := by
        simpa [chunk, chunk_for_carrier, decode_val, proj_inj_bytes] using hvalue
      simpa only [hresultEq] using hvalue'
  | IBool =>
      have hlen : bytes₂.length = 1 := by
        simpa [size, chunk, chunk_for_carrier, size_chunk] using hbytesLength
      have hzero : I32.zero_ext 8 (I32.repr (decode_int bytes₂)) =
          I32.repr (decode_int bytes₂) := by
        simpa using decode_int_zero_ext 1 bytes₂ (by omega)
          (by rw [hlen]; rfl)
      have hvalue' : value =
          .Vint (I32.zero_ext 8 (I32.repr (decode_int bytes₂))) := by
        simpa [chunk, chunk_for_carrier, decode_val, proj_inj_bytes] using hvalue
      rw [hzero] at hvalue'
      simpa only [hresultEq] using hvalue'

theorem loadbytes_concat_3 (m : Mem) (b : Block)
    (ofs₁ len₁ : Int) (bytes₁ : List Memval)
    (ofs₂ len₂ : Int) (bytes₂ : List Memval)
    (ofs₃ len₃ : Int) (bytes₃ : List Memval) (len : Int)
    (hload₁ : Mem.loadbytes m b ofs₁ len₁ = some bytes₁)
    (hload₂ : Mem.loadbytes m b ofs₂ len₂ = some bytes₂)
    (hload₃ : Mem.loadbytes m b ofs₃ len₃ = some bytes₃)
    (hofs₂ : ofs₂ = ofs₁ + len₁)
    (hofs₃ : ofs₃ = ofs₂ + len₂)
    (hlen₁ : 0 ≤ len₁) (hlen₂ : 0 ≤ len₂)
    (hlen₃ : 0 ≤ len₃) (htotal : len = len₁ + len₂ + len₃) :
    Mem.loadbytes m b ofs₁ len =
      some (bytes₁ ++ bytes₂ ++ bytes₃) := by
  have hload₂' : Mem.loadbytes m b (ofs₁ + len₁) len₂ =
      some bytes₂ := by simpa only [hofs₂] using hload₂
  have hload₃' : Mem.loadbytes m b ((ofs₁ + len₁) + len₂) len₃ =
      some bytes₃ := by simpa only [hofs₂, hofs₃] using hload₃
  have htail := Mem.loadbytes_concat m b (ofs₁ + len₁) len₂ len₃
    bytes₂ bytes₃ hload₂' hload₃' hlen₂ hlen₃
  have hall := Mem.loadbytes_concat m b ofs₁ len₁ (len₂ + len₃)
    bytes₁ (bytes₂ ++ bytes₃) hload₁ htail hlen₁ (by omega)
  simpa only [htotal, Int.add_assoc, List.append_assoc] using hall

private theorem loadbytes_unchanged_forward {P : Block → Int → Prop}
    {m m' : Mem} {b : Block} {ofs len : Int} {bytes : List Memval}
    (hload : Mem.loadbytes m b ofs len = some bytes)
    (hunchanged : Mem.unchanged_on P m m')
    (hprotected : ∀ pos, ofs ≤ pos → pos < ofs + len → P b pos) :
    Mem.loadbytes m' b ofs len = some bytes := by
  by_cases hlen : len ≤ 0
  · have hempty := Mem.loadbytes_empty m b ofs len hlen
    rw [hempty] at hload
    cases hload
    exact Mem.loadbytes_empty m' b ofs len hlen
  · have hrange := Mem.loadbytes_range_perm m b ofs len bytes hload
    have hread : Mem.perm m b ofs .Cur .Readable := hrange ofs (by omega)
    have hvalid := Mem.perm_valid_block m b ofs .Cur .Readable hread
    rw [Mem.loadbytes_unchanged_on_1 hunchanged hvalid hprotected]
    exact hload

theorem store_data_correct (ge : Csem.genv) (s : Initializers.state)
    (m : Mem) (b : Block) (pos : Int) (item : InitData)
    (result : Initializers.state) (m' : Mem)
    (hmatch : match_state ge s m b)
    (hstoreData : Initializers.store_data s pos item = .ok result)
    (hstore : Genv.store_init_data ge.genv_genv m b pos item = some m')
    (hnotspace : match item with | .Init_space _ => False | _ => True) :
    match_state ge result m' b := by
  let size := init_data_size item
  have hsize : 0 ≤ size := init_data_size_pos item
  have haligned : Genv.init_data_alignment item ∣ pos :=
    Genv.store_init_data_aligned ge.genv_genv hstore
  have hstoredBytes : Mem.loadbytes m' b pos size =
      some (Genv.bytes_of_init_data ge.genv_genv item) := by
    simpa only [size] using store_init_data_loadbytes ge hstore (by
      cases item <;> simp_all)
  have hdataValid : idvalid ge item := by
    cases item with
    | Init_addrof id ofs =>
        simp only [idvalid]
        simp only [Genv.store_init_data] at hstore
        cases hfind : Genv.find_symbol ge.genv_genv id with
        | none => simp [hfind] at hstore
        | some block => exact ⟨block, rfl⟩
    | _ => trivial
  have hpos : 0 ≤ pos := by
    by_cases hnonnegative : 0 ≤ pos
    · exact hnonnegative
    · simp [Initializers.store_data, hnonnegative,
        Res.assertionFailed] at hstoreData
  have hbound : pos + size ≤ s.total_size := by
    by_cases hinsize : pos + size ≤ s.total_size
    · exact hinsize
    · have houtside : ¬ pos + init_data_size item ≤ s.total_size := by
        simpa only [size] using hinsize
      simp [Initializers.store_data, hpos, houtside,
        Res.assertionFailed] at hstoreData
  let safeRegion : Block → Int → Prop :=
    fun _ offset => ¬ (pos ≤ offset ∧ offset < pos + size)
  have hunchanged : Mem.unchanged_on safeRegion m m' := by
    apply Genv.store_init_data_unchanged ge.genv_genv safeRegion hstore
    intro offset hlower hupper houtside
    apply houtside
    exact ⟨hlower, by simpa only [size] using hupper⟩
  unfold Initializers.store_data at hstoreData
  dsimp only at hstoreData
  have hposDecide : decide (0 ≤ pos) = true := by simp [hpos]
  have hboundDecide : decide (pos + size ≤ s.total_size) = true := by
    simp [hbound]
  simp only [size, hposDecide, hboundDecide, Bool.true_and,
    Bool.not_true, Bool.false_eq_true, if_false] at hstoreData
  by_cases hbefore : s.curr ≤ pos
  · rw [if_pos hbefore] at hstoreData
    cases hstoreData
    let previous := if s.curr < pos then
      .Init_space (pos - s.curr) :: s.init else s.init
    change match_state ge
      { init := item :: previous, curr := pos + size,
        total_size := s.total_size } m' b
    have hpreviousBytes :
        Genv.bytes_of_init_data_list ge.genv_genv previous.reverse =
          Genv.bytes_of_init_data_list ge.genv_genv s.init.reverse ++
            List.replicate (pos - s.curr).toNat (.Byte 0#8) := by
      unfold previous
      by_cases hstrict : s.curr < pos
      · rw [if_pos hstrict, boidl_reverse_cons]
        rfl
      · rw [if_neg hstrict]
        have hnonpositive : pos - s.curr ≤ 0 := by omega
        rw [Int.toNat_of_nonpos hnonpositive]
        simp
    have hpreviousValid : idlvalid ge 0 previous.reverse := by
      unfold previous
      by_cases hstrict : s.curr < pos
      · rw [if_pos hstrict]
        exact idlvalid_reverse_cons_space ge (pos - s.curr) s.init
          hmatch.match_valid
      · rw [if_neg hstrict]
        exact hmatch.match_valid
    have hpreviousSize : init_data_list_size previous.reverse = pos := by
      unfold previous
      by_cases hstrict : s.curr < pos
      · rw [if_pos hstrict, List.reverse_cons, init_data_list_size_app,
          match_size ge s m b hmatch]
        simp only [init_data_list_size, init_data_size]
        rw [Int.max_eq_left (by omega : 0 ≤ pos - s.curr)]
        omega
      · rw [if_neg hstrict, match_size ge s m b hmatch]
        omega
    have hprefix : Mem.loadbytes m' b 0 s.curr =
        some (Genv.bytes_of_init_data_list ge.genv_genv s.init.reverse) := by
      apply loadbytes_unchanged_forward hmatch.match_contents hunchanged
      intro offset hlower hupper
      simp only [safeRegion]
      intro hinside
      omega
    have hgapOld : Mem.loadbytes m b s.curr (pos - s.curr) =
        some (List.replicate (pos - s.curr).toNat (.Byte 0#8)) := by
      apply reads_as_zeros_loadbytes hmatch.match_uninitialized
      · omega
      · omega
      · omega
    have hgap : Mem.loadbytes m' b s.curr (pos - s.curr) =
        some (List.replicate (pos - s.curr).toNat (.Byte 0#8)) := by
      apply loadbytes_unchanged_forward hgapOld hunchanged
      intro offset hlower hupper
      simp only [safeRegion]
      intro hinside
      omega
    have hcontents := loadbytes_concat_3 m' b
      0 s.curr (Genv.bytes_of_init_data_list ge.genv_genv s.init.reverse)
      s.curr (pos - s.curr)
        (List.replicate (pos - s.curr).toNat (.Byte 0#8))
      pos size (Genv.bytes_of_init_data ge.genv_genv item)
      (pos + size) hprefix hgap hstoredBytes (by omega) (by omega)
      hmatch.match_range.1 (by omega) hsize (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 0 ≤ pos + size ∧ pos + size ≤ s.total_size
      exact ⟨by omega, hbound⟩
    · rw [boidl_reverse_cons, hpreviousBytes]
      exact hcontents
    · rw [List.reverse_cons, idlvalid_app]
      refine ⟨hpreviousValid, ?_⟩
      rw [hpreviousSize]
      exact ⟨by simpa using haligned, hdataValid, trivial⟩
    · change reads_as_zeros m' b (pos + size) s.total_size
      apply reads_as_zeros_unchanged safeRegion
        (reads_as_zeros_mono hmatch.match_uninitialized (by omega) (by omega))
        hunchanged
      intro offset hoffset
      simp only [safeRegion]
      intro hinside
      omega
  · rw [if_neg hbefore] at hstoreData
    let padded := Initializers.pad_to s (pos + size)
    obtain ⟨⟨bytes₁, bytes₂, rest⟩, htrisection, hresult⟩ :=
      Res.bind_inversion hstoreData
    cases hresult
    change match_state ge
      { init := Initializers.add_rev_bytes bytes₁ (item :: rest),
        curr := padded.curr, total_size := padded.total_size } m' b
    have hpadded : match_state ge padded m b :=
      pad_to_correct ge (pos + size) s m b hmatch hbound
    have hpaddedBound : pos + size ≤ padded.curr :=
      (curr_pad_to s (pos + size)).2
    obtain ⟨hprefixOld, _, hsuffixOld⟩ :=
      trisection_correct ge padded m b pos size bytes₁ bytes₂ rest
        hpadded (by simpa only [padded] using htrisection)
        hpos hpaddedBound hsize
    have hprefix : Mem.loadbytes m' b 0 pos =
        some (Genv.bytes_of_init_data_list ge.genv_genv rest.reverse) := by
      apply loadbytes_unchanged_forward hprefixOld hunchanged
      intro offset hlower hupper
      simp only [safeRegion]
      intro hinside
      omega
    have hsuffix : Mem.loadbytes m' b (pos + size)
        (padded.curr - (pos + size)) = some (inj_bytes bytes₁) := by
      apply loadbytes_unchanged_forward hsuffixOld hunchanged
      intro offset hlower hupper
      simp only [safeRegion]
      intro hinside
      omega
    have hcontents := loadbytes_concat_3 m' b
      0 pos (Genv.bytes_of_init_data_list ge.genv_genv rest.reverse)
      pos size (Genv.bytes_of_init_data ge.genv_genv item)
      (pos + size) (padded.curr - (pos + size)) (inj_bytes bytes₁)
      padded.curr hprefix hstoredBytes hsuffix (by omega) (by omega)
      hpos hsize (by omega) (by omega)
    have hrestValid : idlvalid ge 0 rest.reverse :=
      trisection_valid ge padded.init (padded.curr - (pos + size)) size
        bytes₁ bytes₂ rest (by simpa only [padded] using htrisection)
        hpadded.match_valid
    have hrestSize : init_data_list_size rest.reverse = pos := by
      rw [init_data_list_size_boidl]
      rw [Mem.loadbytes_length m b 0 pos _ hprefixOld]
      exact Int.toNat_of_nonneg hpos
    have hitemValid : idlvalid ge 0 (item :: rest).reverse := by
      rw [List.reverse_cons, idlvalid_app]
      refine ⟨hrestValid, ?_⟩
      rw [hrestSize]
      exact ⟨by simpa using haligned, hdataValid, trivial⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hpadded.match_range
    · rw [add_rev_bytes_spec', boidl_app, boidl_reverse_cons,
        boidl_init_bytes]
      exact hcontents
    · exact add_rev_bytes_valid ge (item :: rest) bytes₁ hitemValid
    · apply reads_as_zeros_unchanged safeRegion hpadded.match_uninitialized
        hunchanged
      intro offset hoffset
      simp only [safeRegion]
      intro hinside
      have hpaddedStart := hpaddedBound
      omega

theorem store_int_correct (ge : Csem.genv) (s : Initializers.state)
    (m : Mem) (b : Block) (pos : Int) (isz : intsize) (n : Int32)
    (result : Initializers.state) (m' : Mem)
    (hmatch : match_state ge s m b)
    (hstoreInt : Initializers.store_int s pos isz n = .ok result)
    (hstore : Mem.store (chunk_for_carrier isz) m b pos (.Vint n) = some m') :
    match_state ge result m' b := by
  cases isz <;>
    exact store_data_correct ge s m b pos
      (Initializers.init_data_for_carrier _ n) result m'
      hmatch hstoreInt hstore trivial

private theorem idlvalid_aligned (ge : Csem.genv) :
    ∀ (pos : Int) (items : List InitData),
      idlvalid ge pos items → Genv.init_data_list_aligned pos items
  | _, [], _ => trivial
  | pos, item :: items, hvalid =>
      ⟨hvalid.1,
        idlvalid_aligned ge (pos + init_data_size item) items hvalid.2.2⟩

private theorem idlvalid_resolves (ge : Csem.genv) :
    ∀ (pos : Int) (items : List InitData), idlvalid ge pos items →
      ∀ id ofs, InitData.Init_addrof id ofs ∈ items →
        ∃ b, Genv.find_symbol ge.genv_genv id = some b
  | _, [], _, _, _, hmem => nomatch hmem
  | pos, item :: items, hvalid, id, ofs, hmem => by
      cases hmem with
      | head _ =>
          exact hvalid.2.1
      | tail _ htail =>
          exact idlvalid_resolves ge (pos + init_data_size item) items
            hvalid.2.2 id ofs htail

theorem init_data_list_of_state_correct (ge : Csem.genv)
    (s : Initializers.state) (m : Mem) (b : Block)
    (items : List InitData) (b' : Block) (m₁ : Mem)
    (hmatch : match_state ge s m b)
    (hresult : Initializers.init_data_list_of_state s = .ok items)
    (hrange : Mem.range_perm m₁ b' 0 s.total_size .Cur .Writable)
    (hzeros : reads_as_zeros m₁ b' 0 s.total_size) :
    ∃ m₂,
      Genv.store_init_data_list ge.genv_genv b' m₁ 0 items = some m₂ ∧
      Mem.loadbytes m₂ b' 0 (init_data_list_size items) =
        Mem.loadbytes m b 0 s.total_size := by
  unfold Initializers.init_data_list_of_state at hresult
  by_cases hcurrBound : s.curr ≤ s.total_size
  · simp only [if_pos hcurrBound] at hresult
    cases hresult
    let padded := Initializers.pad_to s s.total_size
    have hpadded : match_state ge padded m b :=
      pad_to_correct ge s.total_size s m b hmatch (by omega)
    have hcurr : padded.curr = s.total_size := by
      unfold padded Initializers.pad_to
      split
      · change s.curr = s.total_size
        omega
      · rfl
    have hsize : init_data_list_size padded.init.reverse = s.total_size := by
      rw [match_size ge padded m b hpadded, hcurr]
    have haligned : Genv.init_data_list_aligned 0 padded.init.reverse :=
      idlvalid_aligned ge 0 padded.init.reverse hpadded.match_valid
    have hresolve : ∀ id ofs,
        InitData.Init_addrof id ofs ∈ padded.init.reverse →
          ∃ block, Genv.find_symbol ge.genv_genv id = some block :=
      idlvalid_resolves ge 0 padded.init.reverse hpadded.match_valid
    have hrange' : Mem.range_perm m₁ b' 0
        (0 + init_data_list_size padded.init.reverse) .Cur .Writable := by
      simpa only [Int.zero_add, hsize] using hrange
    obtain ⟨m₂, hstore⟩ := Genv.store_init_data_list_exists
      ge.genv_genv hrange' haligned hresolve
    refine ⟨m₂, hstore, ?_⟩
    have hzeroRange : Genv.readbytes_as_zero m₁ b' 0
        (init_data_list_size padded.init.reverse) := by
      have hz := (reads_as_zeros_equiv m₁ b' 0 s.total_size).1 hzeros
      simpa only [hsize, Int.sub_zero] using hz
    have hnew := Genv.store_init_data_list_loadbytes ge.genv_genv
      hstore hzeroRange
    have hold := hpadded.match_contents
    rw [hcurr] at hold
    exact hnew.trans hold.symm
  · simp [hcurrBound, Res.assertionFailed] at hresult

private theorem total_size_pad_to_local (s : Initializers.state) (pos : Int) :
    (Initializers.pad_to s pos).total_size = s.total_size := by
  unfold Initializers.pad_to
  split <;> rfl

theorem total_size_store_data {s s' : Initializers.state}
    {pos : Int} {i : InitData}
    (hstore : Initializers.store_data s pos i = .ok s') :
    s'.total_size = s.total_size := by
  simp only [Initializers.store_data] at hstore
  split at hstore
  · contradiction
  · split at hstore
    · cases hstore
      rfl
    · cases htri : Initializers.trisection
          (Initializers.pad_to s (pos + init_data_size i)).init
          ((Initializers.pad_to s (pos + init_data_size i)).curr -
            (pos + init_data_size i)) (init_data_size i) with
      | error msg => simp [htri] at hstore
      | ok result =>
          simp [htri] at hstore
          cases hstore
          exact total_size_pad_to_local s (pos + init_data_size i)

theorem total_size_transl_init_bitfield (ce : composite_env)
    {s s' : Initializers.state} {ty : Ctypes.type} {sz : intsize}
    {p w : Int} {i : Initializers.initializer} {pos : Int}
    (htransl : Initializers.transl_init_bitfield ce s ty sz p w i pos =
      .ok s') :
    s'.total_size = s.total_size := by
  cases i with
  | Init_single a =>
      rw [Initializers.transl_init_bitfield] at htransl
      cases hcast : Initializers.constval_cast ce a ty with
      | error msg =>
          rw [hcast] at htransl
          contradiction
      | ok v =>
          rw [hcast] at htransl
          cases v with
          | Vundef => contradiction
          | Vint n =>
              cases hload : Initializers.load_int s pos sz with
              | error msg =>
                  rw [hload] at htransl
                  contradiction
              | ok c =>
                  rw [hload] at htransl
                  exact total_size_store_data htransl
          | Vlong n => contradiction
          | Vfloat f => contradiction
          | Vsingle f => contradiction
          | Vptr b ofs => contradiction
  | Init_array il =>
      simp only [Initializers.transl_init_bitfield] at htransl
      contradiction
  | Init_struct il =>
      simp only [Initializers.transl_init_bitfield] at htransl
      contradiction
  | Init_union field i =>
      simp only [Initializers.transl_init_bitfield] at htransl
      contradiction

private theorem total_size_transl_init_mutual (ce : composite_env) :
    (∀ (s : Initializers.state) (ty : Ctypes.type)
        (i : Initializers.initializer) (pos : Int),
      ∀ s', Initializers.transl_init_rec ce s ty i pos = .ok s' →
        s'.total_size = s.total_size) ∧
    (∀ (s : Initializers.state) (ms : members)
        (il : Initializers.initializer_list) (base pos : Int),
      ∀ s', Initializers.transl_init_struct ce s ms il base pos = .ok s' →
        s'.total_size = s.total_size) ∧
    (∀ (s : Initializers.state) (ms : members)
        (i : Initializers.initializer) (il : Initializers.initializer_list)
        (base pos : Int),
      ∀ s', Initializers.transl_init_struct_members ce s ms i il base pos =
          .ok s' → s'.total_size = s.total_size) ∧
    ∀ (s : Initializers.state) (ty : Ctypes.type)
        (il : Initializers.initializer_list) (pos : Int),
      ∀ s', Initializers.transl_init_array ce s ty il pos = .ok s' →
        s'.total_size = s.total_size := by
  apply Initializers.transl_init_rec.mutual_induct ce
  · intro s ty pos a s' htransl
    rw [Initializers.transl_init_rec.eq_def] at htransl
    obtain ⟨data, _hdata, hstore⟩ := Res.bind_inversion htransl
    exact total_size_store_data hstore
  · intro s pos il tyelt nelt attr hbound ih s' htransl
    rw [Initializers.transl_init_rec.eq_def] at htransl
    simp only [hbound, if_pos] at htransl
    exact ih s' htransl
  · intro s pos il tyelt nelt attr hbound s' htransl
    rw [Initializers.transl_init_rec.eq_def] at htransl
    simp only [hbound] at htransl
    contradiction
  · intro s pos il id attr ih s' htransl
    rw [Initializers.transl_init_rec.eq_def] at htransl
    obtain ⟨co, _hco, hrest⟩ := Res.bind_inversion htransl
    cases hsu : co.co_su with
    | Struct =>
        simp only [hsu] at hrest
        exact ih co s' hrest
    | Union =>
        simp only [hsu] at hrest
        contradiction
  · intro s pos field init id attr ih s' htransl
    rw [Initializers.transl_init_rec.eq_def] at htransl
    obtain ⟨co, _hco, hrest⟩ := Res.bind_inversion htransl
    cases hsu : co.co_su with
    | Struct =>
        simp only [hsu] at hrest
        contradiction
    | Union =>
        simp only [hsu] at hrest
        obtain ⟨fieldTy, _hfieldTy, hrest⟩ := Res.bind_inversion hrest
        obtain ⟨layoutResult, _hlayout, hrest⟩ := Res.bind_inversion hrest
        rcases layoutResult with ⟨delta, layout⟩
        cases layout with
        | Full =>
            simp only at hrest
            exact ih fieldTy delta s' hrest
        | Bits sz sg p w =>
            simp only at hrest
            exact total_size_transl_init_bitfield ce hrest
  · intro s ty i pos hsingle harray hstruct hunion s' htransl
    cases i with
    | Init_single a => exact (hsingle a rfl).elim
    | Init_array il =>
        cases ty with
        | Tarray tyelt nelt attr =>
            exact (harray il tyelt nelt attr rfl rfl).elim
        | _ =>
            rw [Initializers.transl_init_rec.eq_def] at htransl
            contradiction
    | Init_struct il =>
        cases ty with
        | Tstruct id attr => exact (hstruct il id attr rfl rfl).elim
        | _ =>
            rw [Initializers.transl_init_rec.eq_def] at htransl
            contradiction
    | Init_union field init =>
        cases ty with
        | Tunion id attr => exact (hunion field init id attr rfl rfl).elim
        | _ =>
            rw [Initializers.transl_init_rec.eq_def] at htransl
            contradiction
  · intro s ms base pos s' htransl
    rw [Initializers.transl_init_struct.eq_def] at htransl
    simp only at htransl
    cases htransl
    rfl
  · intro s ms base pos init il ih s' htransl
    rw [Initializers.transl_init_struct.eq_def] at htransl
    simp only at htransl
    exact ih s' htransl
  · intro s init il base pos s' htransl
    rw [Initializers.transl_init_struct_members.eq_def] at htransl
    contradiction
  · intro s init il base pos member ms hskip ih s' htransl
    rw [Initializers.transl_init_struct_members.eq_def] at htransl
    simp only [hskip, if_pos] at htransl
    exact ih s' htransl
  · intro s init il base pos member ms hnot ihstruct ihrec s' htransl
    rw [Initializers.transl_init_struct_members.eq_def] at htransl
    simp only [hnot] at htransl
    obtain ⟨layoutResult, _hlayout, hrest⟩ := Res.bind_inversion htransl
    rcases layoutResult with ⟨delta, layout⟩
    cases layout with
    | Full =>
        simp only at hrest
        obtain ⟨s₁, hinit, htail⟩ := Res.bind_inversion hrest
        calc
          s'.total_size = s₁.total_size := ihstruct s₁ s' htail
          _ = s.total_size := ihrec delta s₁ hinit
    | Bits sz sg p w =>
        simp only at hrest
        obtain ⟨s₁, hinit, htail⟩ := Res.bind_inversion hrest
        calc
          s'.total_size = s₁.total_size := ihstruct s₁ s' htail
          _ = s.total_size := total_size_transl_init_bitfield ce hinit
  · intro s ty pos s' htransl
    rw [Initializers.transl_init_array.eq_def] at htransl
    simp only at htransl
    cases htransl
    rfl
  · intro s ty pos init il ihrec iharray s' htransl
    rw [Initializers.transl_init_array.eq_def] at htransl
    simp only at htransl
    obtain ⟨s₁, hinit, htail⟩ := Res.bind_inversion htransl
    calc
      s'.total_size = s₁.total_size := iharray s₁ s' htail
      _ = s.total_size := ihrec s₁ hinit

theorem total_size_transl_init_rec (ce : composite_env)
    {s s' : Initializers.state} {ty : Ctypes.type}
    {i : Initializers.initializer} {pos : Int}
    (htransl : Initializers.transl_init_rec ce s ty i pos = .ok s') :
    s'.total_size = s.total_size :=
  (total_size_transl_init_mutual ce).1 s ty i pos s' htransl

theorem total_size_transl_init_array (ce : composite_env)
    {s s' : Initializers.state} {tyelt : Ctypes.type}
    {il : Initializers.initializer_list} {pos : Int}
    (htransl : Initializers.transl_init_array ce s tyelt il pos = .ok s') :
    s'.total_size = s.total_size :=
  (total_size_transl_init_mutual ce).2.2.2 s tyelt il pos s' htransl

theorem total_size_transl_init_struct (ce : composite_env)
    {s s' : Initializers.state} {ms : members}
    {il : Initializers.initializer_list} {base pos : Int}
    (htransl : Initializers.transl_init_struct ce s ms il base pos = .ok s') :
    s'.total_size = s.total_size :=
  (total_size_transl_init_mutual ce).2.1 s ms il base pos s' htransl

inductive exec_assign : Mem → Block → Int → bitfield → Ctypes.type →
    Val → Mem → Prop where
  | exec_assign_full (m : Mem) (b : Block) (ofs : Int)
      (ty : Ctypes.type) (v : Val) (m' : Mem) (chunk : MemoryChunk)
      (hmode : access_mode ty = .By_value chunk)
      (hstore : Mem.store chunk m b ofs v = some m') :
      exec_assign m b ofs .Full ty v m'
  | exec_assign_bits (m : Mem) (b : Block) (ofs : Int)
      (sz : intsize) (sg sg₁ : signedness) (attr : Ctypes.attr)
      (pos width : Int) (ty : Ctypes.type) (n : Int32) (m' : Mem) (c : Int32)
      (hvolatile : type_is_volatile ty = false)
      (hpos : 0 ≤ pos) (hwidth : 0 < width)
      (hfit : pos + width ≤ bitsize_intsize sz)
      (hsg : sg₁ = if width < bitsize_intsize sz then .Signed else sg)
      (hload : Mem.load (chunk_for_carrier sz) m b ofs = some (.Vint c))
      (hstore : Mem.store (chunk_for_carrier sz) m b ofs
        (.Vint (Initializers.bitfield_insert
          (first_bit sz pos width) width c n)) = some m') :
      exec_assign m b ofs (.Bits sz sg pos width)
        (.Tint sz sg₁ attr) (.Vint n) m'

def dummy_function : Csyntax.function :=
  { fn_return := .Tvoid
    fn_callconv := cc_default
    fn_params := []
    fn_vars := []
    fn_body := .Sskip }

def initialized_fields_of_struct (ge : Csem.genv) :
    members → Int → Res (List (Int × bitfield × Ctypes.type))
  | [], _ => .ok []
  | member :: rest, pos => do
      let next := next_field ge.genv_cenv pos member
      if Initializers.member_not_initialized member then
        initialized_fields_of_struct ge rest next
      else
        let (offset, bf) ← layout_field ge.genv_cenv pos member
        let fields ← initialized_fields_of_struct ge rest next
        .ok ((offset, bf, type_member member) :: fields)

section InitializerSoundness

private theorem store_int_carrier_of_access_mode (sz : intsize)
    (sg : signedness) (attr : Ctypes.attr) (chunk : MemoryChunk)
    (m : Mem) (b : Block) (ofs : Int) (n : Int32) (m' : Mem)
    (hmode : access_mode (.Tint sz sg attr) = .By_value chunk)
    (hstore : Mem.store chunk m b ofs (.Vint n) = some m') :
    Mem.store (chunk_for_carrier sz) m b ofs (.Vint n) = some m' := by
  cases sz <;> cases sg
  all_goals simp only [access_mode] at hmode
  all_goals cases hmode
  · simpa only [chunk_for_carrier, Mem.store_signed_unsigned_8] using hstore
  · simpa only [chunk_for_carrier] using hstore
  · simpa only [chunk_for_carrier, Mem.store_signed_unsigned_16] using hstore
  · simpa only [chunk_for_carrier] using hstore
  · simpa only [chunk_for_carrier] using hstore
  · simpa only [chunk_for_carrier] using hstore
  · simpa only [chunk_for_carrier, Mem.store_bool_unsigned_8] using hstore
  · simpa only [chunk_for_carrier, Mem.store_bool_unsigned_8] using hstore

private theorem store_init_data_addrof_of_inject (ge : Csem.genv)
    (m : Mem) (b : Block) (ofs : Int) (source : Block)
    (sourceOfs : Ptrofs) (target : Val) (m' : Mem)
    (hinject : Val.inject (inj ge) (.Vptr source sourceOfs) target)
    (hstore : Mem.store Mptr m b ofs target = some m') :
    Genv.store_init_data ge.genv_genv m b ofs
      (.Init_addrof source sourceOfs) = some m' := by
  cases hinject
  rename_i targetBlock targetOfs delta hmap hoffset
  unfold inj at hmap
  unfold Genv.store_init_data
  cases hsymbol : Genv.find_symbol ge.genv_genv source with
  | none => simp [hsymbol] at hmap
  | some resolved =>
      change (Genv.find_symbol ge.genv_genv source).bind
        (fun block => Mem.store Mptr m b ofs (.Vptr block sourceOfs)) = some m'
      rw [hsymbol]
      simp [hsymbol] at hmap
      obtain ⟨rfl, rfl⟩ := hmap
      change targetOfs = POfs.add sourceOfs POfs.zero at hoffset
      rw [POfs.add_zero] at hoffset
      subst targetOfs
      exact hstore

variable [ExternalCalls]

theorem transl_init_single_sound (ge : Csem.genv)
    (ty : Ctypes.type) (a : Csyntax.expr) (data : InitData)
    (function : Csyntax.function) (m : Mem) (v₁ : Val)
    (ty₁ : Ctypes.type) (m' : Mem) (v : Val) (b : Block)
    (ofs : Int) (m'' : Mem)
    (htransl : Initializers.transl_init_single ge.genv_cenv ty a = .ok data)
    (hsteps : Smallstep.Star Csem.step ge
      (.ExprState function a .Kstop Csem.empty_env m) E0
      (.ExprState function (.Eval v₁ ty₁) .Kstop Csem.empty_env m'))
    (hcast : sem_cast v₁ ty₁ ty m' = some v)
    (hassign : exec_assign m' b ofs .Full ty v m'') :
    Genv.store_init_data ge.genv_genv m b ofs data = some m'' ∧
      (match data with | .Init_space _ => False | _ => True) := by
  unfold Initializers.transl_init_single at htransl
  obtain ⟨casted, hconstCast, hdata⟩ := Res.bind_inversion htransl
  unfold Initializers.constval_cast at hconstCast
  obtain ⟨constant, hconstant, hdoCast⟩ := Res.bind_inversion hconstCast
  obtain ⟨hmem, htype, hinject⟩ :=
    constval_steps ge function a m constant v₁ ty₁ m' hsteps hconstant
  subst m'
  subst ty₁
  have hinjectCasted : Val.inject (inj ge) casted v :=
    sem_cast_match ge v₁ (Csyntax.typeof a) ty m v
      constant casted hcast hdoCast hinject
  cases hassign
  rename_i chunk hmode hstore
  cases casted with
  | Vundef => simp [Initializers.transl_init_single_data] at hdata
  | Vint n =>
      cases ty with
      | Tint sz sg attr =>
          cases sz <;> simp [Initializers.transl_init_single_data] at hdata
          all_goals cases hdata
          all_goals cases hinjectCasted
          all_goals refine ⟨?_, trivial⟩
          all_goals
            simpa only [Genv.store_init_data, chunk_for_carrier] using
              (store_int_carrier_of_access_mode _ _ _ chunk
                m b ofs _ m'' hmode hstore)
      | Tpointer element attr =>
          simp [Initializers.transl_init_single_data, Archi.ptr64] at hdata
          cases hdata
      | _ => simp [Initializers.transl_init_single_data] at hdata
  | Vlong n =>
      cases ty with
      | Tlong sg attr =>
          simp [Initializers.transl_init_single_data] at hdata
          cases hdata
          cases hinjectCasted
          simp only [access_mode] at hmode
          cases hmode
          exact ⟨hstore, trivial⟩
      | Tpointer element attr =>
          simp [Initializers.transl_init_single_data, Archi.ptr64] at hdata
          cases hdata
          cases hinjectCasted
          simp [access_mode, Mptr, Archi.ptr64] at hmode
          subst chunk
          exact ⟨hstore, trivial⟩
      | _ => simp [Initializers.transl_init_single_data] at hdata
  | Vfloat number =>
      cases ty with
      | Tfloat size attr =>
          cases size with
          | F32 => simp [Initializers.transl_init_single_data] at hdata
          | F64 =>
              simp [Initializers.transl_init_single_data] at hdata
              cases hdata
              cases hinjectCasted
              simp only [access_mode] at hmode
              cases hmode
              exact ⟨hstore, trivial⟩
      | _ => simp [Initializers.transl_init_single_data] at hdata
  | Vsingle number =>
      cases ty with
      | Tfloat size attr =>
          cases size with
          | F32 =>
              simp [Initializers.transl_init_single_data] at hdata
              cases hdata
              cases hinjectCasted
              simp only [access_mode] at hmode
              cases hmode
              exact ⟨hstore, trivial⟩
          | F64 => simp [Initializers.transl_init_single_data] at hdata
      | _ => simp [Initializers.transl_init_single_data] at hdata
  | Vptr source sourceOfs =>
      cases ty with
      | Tint sz sg attr =>
          cases sz <;>
            simp [Initializers.transl_init_single_data, Archi.ptr64] at hdata
          all_goals cases hdata
      | Tlong sg attr =>
          simp [Initializers.transl_init_single_data, Archi.ptr64] at hdata
          cases hdata
          simp only [access_mode] at hmode
          cases hmode
          exact ⟨store_init_data_addrof_of_inject ge m b ofs source
            sourceOfs v m'' hinjectCasted hstore, trivial⟩
      | Tpointer element attr =>
          simp [Initializers.transl_init_single_data] at hdata
          cases hdata
          simp only [access_mode] at hmode
          cases hmode
          exact ⟨store_init_data_addrof_of_inject ge m b ofs source
            sourceOfs v m'' hinjectCasted hstore, trivial⟩
      | _ => simp [Initializers.transl_init_single_data] at hdata

mutual
  inductive exec_init (ge : Csem.genv) : Mem → Block → Int → bitfield →
      Ctypes.type → Initializers.initializer → Mem → Prop where
    | exec_init_single_ (m : Mem) (b : Block) (ofs : Int)
        (bf : bitfield) (ty : Ctypes.type) (a : Csyntax.expr)
        (v₁ : Val) (ty₁ : Ctypes.type) (m' : Mem) (v : Val) (m'' : Mem)
        (hsteps : Smallstep.Star Csem.step ge
          (.ExprState dummy_function a .Kstop Csem.empty_env m) E0
          (.ExprState dummy_function (.Eval v₁ ty₁) .Kstop Csem.empty_env m'))
        (hcast : sem_cast v₁ ty₁ ty m' = some v)
        (hassign : exec_assign m' b ofs bf ty v m'') :
        exec_init ge m b ofs bf ty (.Init_single a) m''
    | exec_init_array_ (m : Mem) (b : Block) (ofs : Int)
        (ty : Ctypes.type) (size : Int) (attr : Ctypes.attr)
        (items : Initializers.initializer_list) (m' : Mem)
        (hitems : exec_init_array ge m b ofs ty size items m') :
        exec_init ge m b ofs .Full (.Tarray ty size attr)
          (.Init_array items) m'
    | exec_init_struct_ (m : Mem) (b : Block) (ofs : Int)
        (id : Ident) (attr : Ctypes.attr) (items : Initializers.initializer_list)
        (co : composite) (fields : List (Int × bitfield × Ctypes.type))
        (m' : Mem)
        (hfind : PTree.get id ge.genv_cenv = some co)
        (hkind : co.co_su = .Struct)
        (hfields : initialized_fields_of_struct ge co.co_members 0 = .ok fields)
        (hitems : exec_init_struct ge m b ofs fields items m') :
        exec_init ge m b ofs .Full (.Tstruct id attr)
          (.Init_struct items) m'
    | exec_init_union_ (m : Mem) (b : Block) (ofs : Int)
        (id : Ident) (attr : Ctypes.attr) (field : Ident)
        (init : Initializers.initializer) (co : composite)
        (ty : Ctypes.type) (pos : Int) (bf : bitfield) (m' : Mem)
        (hfind : PTree.get id ge.genv_cenv = some co)
        (hkind : co.co_su = .Union)
        (htype : field_type field co.co_members = .ok ty)
        (hoffset : union_field_offset ge.genv_cenv field co.co_members =
          .ok (pos, bf))
        (hinit : exec_init ge m b (ofs + pos) bf ty init m') :
        exec_init ge m b ofs .Full (.Tunion id attr)
          (.Init_union field init) m'

  inductive exec_init_array (ge : Csem.genv) : Mem → Block → Int →
      Ctypes.type → Int → Initializers.initializer_list → Mem → Prop where
    | exec_init_array_nil (m : Mem) (b : Block) (ofs : Int)
        (ty : Ctypes.type) (size : Int) (hsize : 0 ≤ size) :
        exec_init_array ge m b ofs ty size .Init_nil m
    | exec_init_array_cons (m : Mem) (b : Block) (ofs : Int)
        (ty : Ctypes.type) (size : Int) (init : Initializers.initializer)
        (items : Initializers.initializer_list) (m' m'' : Mem)
        (hinit : exec_init ge m b ofs .Full ty init m')
        (hitems : exec_init_array ge m' b
          (ofs + sizeof ge.genv_cenv ty) ty (size - 1) items m'') :
        exec_init_array ge m b ofs ty size (.Init_cons init items) m''

  inductive exec_init_struct (ge : Csem.genv) : Mem → Block → Int →
      List (Int × bitfield × Ctypes.type) →
      Initializers.initializer_list → Mem → Prop where
    | exec_init_struct_nil (m : Mem) (b : Block) (ofs : Int) :
        exec_init_struct ge m b ofs [] .Init_nil m
    | exec_init_struct_cons (m : Mem) (b : Block) (ofs pos : Int)
        (bf : bitfield) (ty : Ctypes.type)
        (fields : List (Int × bitfield × Ctypes.type))
        (init : Initializers.initializer) (items : Initializers.initializer_list)
        (m' m'' : Mem)
        (hinit : exec_init ge m b (ofs + pos) bf ty init m')
        (hitems : exec_init_struct ge m' b ofs fields items m'') :
        exec_init_struct ge m b ofs ((pos, bf, ty) :: fields)
          (.Init_cons init items) m''
end

theorem exec_init_array_length (ge : Csem.genv) {m m' : Mem} {b : Block}
    {ofs : Int} {ty : Ctypes.type} {size : Int}
    {items : Initializers.initializer_list}
    (hexec : exec_init_array ge m b ofs ty size items m') : 0 ≤ size :=
  match hexec with
  | .exec_init_array_nil _ _ _ _ _ hsize => hsize
  | .exec_init_array_cons _ _ _ _ size _ _ _ _ _ hitems => by
      have htail := exec_init_array_length ge hitems
      omega
termination_by sizeOf items

private def ExecInitSound (ge : Csem.genv) (m : Mem) (b : Block)
    (ofs : Int) (bf : bitfield) (ty : Ctypes.type)
    (init : Initializers.initializer) (m' : Mem) : Prop :=
  ∀ s s', match_state ge s m b →
    (match bf with
      | .Full => Initializers.transl_init_rec ge.genv_cenv s ty init ofs
      | .Bits sz _ pos width => Initializers.transl_init_bitfield
          ge.genv_cenv s ty sz pos width init ofs) = .ok s' →
    match_state ge s' m' b

private def ExecInitArraySound (ge : Csem.genv) (m : Mem) (b : Block)
    (ofs : Int) (ty : Ctypes.type) (_size : Int)
    (items : Initializers.initializer_list) (m' : Mem) : Prop :=
  ∀ s s', match_state ge s m b →
    Initializers.transl_init_array ge.genv_cenv s ty items ofs = .ok s' →
    match_state ge s' m' b

private def ExecInitStructSound (ge : Csem.genv) (m : Mem) (b : Block)
    (ofs : Int) (fields : List (Int × bitfield × Ctypes.type))
    (items : Initializers.initializer_list) (m' : Mem) : Prop :=
  ∀ s s' members fieldPos, match_state ge s m b →
    initialized_fields_of_struct ge members fieldPos = .ok fields →
    Initializers.transl_init_struct ge.genv_cenv s members items
      ofs fieldPos = .ok s' →
    match_state ge s' m' b

private structure ExecInitSoundCases (ge : Csem.genv) where
  single : ∀ (m : Mem) (b : Block) (ofs : Int) (bf : bitfield)
      (ty : Ctypes.type) (a : Csyntax.expr) (v₁ : Val) (ty₁ : Ctypes.type)
      (m₁ : Mem) (v : Val) (m₂ : Mem),
    Smallstep.Star Csem.step ge
      (.ExprState dummy_function a .Kstop Csem.empty_env m) E0
      (.ExprState dummy_function (.Eval v₁ ty₁) .Kstop Csem.empty_env m₁) →
    sem_cast v₁ ty₁ ty m₁ = some v →
    exec_assign m₁ b ofs bf ty v m₂ →
    ExecInitSound ge m b ofs bf ty (.Init_single a) m₂
  array : ∀ (m : Mem) (b : Block) (ofs : Int) (ty : Ctypes.type)
      (size : Int) (attr : Ctypes.attr)
      (items : Initializers.initializer_list) (m' : Mem),
    exec_init_array ge m b ofs ty size items m' →
    ExecInitArraySound ge m b ofs ty size items m' →
    ExecInitSound ge m b ofs .Full (.Tarray ty size attr)
      (.Init_array items) m'
  struct : ∀ (m : Mem) (b : Block) (ofs : Int) (id : Ident)
      (attr : Ctypes.attr) (items : Initializers.initializer_list)
      (co : composite) (fields : List (Int × bitfield × Ctypes.type))
      (m' : Mem),
    PTree.get id ge.genv_cenv = some co → co.co_su = .Struct →
    initialized_fields_of_struct ge co.co_members 0 = .ok fields →
    exec_init_struct ge m b ofs fields items m' →
    ExecInitStructSound ge m b ofs fields items m' →
    ExecInitSound ge m b ofs .Full (.Tstruct id attr)
      (.Init_struct items) m'
  union : ∀ (m : Mem) (b : Block) (ofs : Int) (id : Ident)
      (attr : Ctypes.attr) (field : Ident) (init : Initializers.initializer)
      (co : composite) (ty : Ctypes.type) (pos : Int) (bf : bitfield)
      (m' : Mem),
    PTree.get id ge.genv_cenv = some co → co.co_su = .Union →
    field_type field co.co_members = .ok ty →
    union_field_offset ge.genv_cenv field co.co_members = .ok (pos, bf) →
    exec_init ge m b (ofs + pos) bf ty init m' →
    ExecInitSound ge m b (ofs + pos) bf ty init m' →
    ExecInitSound ge m b ofs .Full (.Tunion id attr)
      (.Init_union field init) m'
  arrayNil : ∀ (m : Mem) (b : Block) (ofs : Int) (ty : Ctypes.type)
      (size : Int), 0 ≤ size →
    ExecInitArraySound ge m b ofs ty size .Init_nil m
  arrayCons : ∀ (m : Mem) (b : Block) (ofs : Int) (ty : Ctypes.type)
      (size : Int) (init : Initializers.initializer)
      (items : Initializers.initializer_list) (m₁ m₂ : Mem),
    exec_init ge m b ofs .Full ty init m₁ →
    exec_init_array ge m₁ b (ofs + sizeof ge.genv_cenv ty)
      ty (size - 1) items m₂ →
    ExecInitSound ge m b ofs .Full ty init m₁ →
    ExecInitArraySound ge m₁ b (ofs + sizeof ge.genv_cenv ty)
      ty (size - 1) items m₂ →
    ExecInitArraySound ge m b ofs ty size (.Init_cons init items) m₂
  structNil : ∀ (m : Mem) (b : Block) (ofs : Int),
    ExecInitStructSound ge m b ofs [] .Init_nil m
  structCons : ∀ (m : Mem) (b : Block) (ofs pos : Int)
      (bf : bitfield) (ty : Ctypes.type)
      (fields : List (Int × bitfield × Ctypes.type))
      (init : Initializers.initializer)
      (items : Initializers.initializer_list) (m₁ m₂ : Mem),
    exec_init ge m b (ofs + pos) bf ty init m₁ →
    exec_init_struct ge m₁ b ofs fields items m₂ →
    ExecInitSound ge m b (ofs + pos) bf ty init m₁ →
    ExecInitStructSound ge m₁ b ofs fields items m₂ →
    ExecInitStructSound ge m b ofs ((pos, bf, ty) :: fields)
      (.Init_cons init items) m₂

private theorem execInitSoundCases (ge : Csem.genv) : ExecInitSoundCases ge where
  single := by
    intro m b ofs bf ty a v₁ ty₁ m₁ v m₂ hsteps hcast hassign
    intro s s' hmatch htransl
    cases bf with
    | Full =>
        rw [Initializers.transl_init_rec.eq_def] at htransl
        obtain ⟨data, hsingle, hstoreData⟩ := Res.bind_inversion htransl
        obtain ⟨hstore, _hnotspace⟩ := transl_init_single_sound ge
          ty a data dummy_function m v₁ ty₁ m₁ v b ofs m₂
          hsingle hsteps hcast hassign
        exact store_data_correct ge s m b ofs data s' m₂
          hmatch hstoreData hstore (by cases data <;> simp_all)
    | Bits sz sg pos width =>
        change Initializers.transl_init_bitfield ge.genv_cenv s ty
          sz pos width (.Init_single a) ofs = .ok s' at htransl
        rw [Initializers.transl_init_bitfield.eq_def] at htransl
        obtain ⟨casted, hconstCast, hrest⟩ := Res.bind_inversion htransl
        cases casted with
        | Vint n =>
            obtain ⟨loaded, hloadState, hstoreState⟩ :=
              Res.bind_inversion hrest
            unfold Initializers.constval_cast at hconstCast
            obtain ⟨constant, hconstant, hdoCast⟩ :=
              Res.bind_inversion hconstCast
            obtain ⟨_hmem, _htype, hinject⟩ := constval_steps ge
              dummy_function a m constant v₁ ty₁ m₁ hsteps hconstant
            subst m₁
            subst ty₁
            have hinjectCasted := sem_cast_match ge v₁
              (Csyntax.typeof a) ty m v constant (.Vint n)
              hcast hdoCast hinject
            cases hassign
            rename_i sg₁ attr tyActual nStored c hvolatile hload hpos
              hwidth hsg hfit hstore
            cases hinjectCasted
            have hloaded := load_int_correct ge s m b ofs sz loaded
              (.Vint c) hmatch hloadState hload
            cases hloaded
            exact store_int_correct ge s m b ofs sz
              (Initializers.bitfield_insert (first_bit sz pos width)
                width loaded n) s' m₂ hmatch hstoreState hstore
        | _ => simp at hrest
  array := by
    intro m b ofs ty size attr items m' hitems hitemsSound
    intro s s' hmatch htransl
    rw [Initializers.transl_init_rec.eq_def] at htransl
    change (if Initializers.length_initializer_list items ≤ max 0 size then
      Initializers.transl_init_array ge.genv_cenv s ty items ofs
    else Res.assertionFailed) = .ok s' at htransl
    split at htransl
    · exact hitemsSound s s' hmatch htransl
    · contradiction
  struct := by
    intro m b ofs id attr items co fields m' hfind hkind hfields
      hitems hitemsSound
    intro s s' hmatch htransl
    rw [Initializers.transl_init_rec.eq_def] at htransl
    simp [Initializers.lookup_composite, hfind, hkind] at htransl
    exact hitemsSound s s' co.co_members 0 hmatch hfields htransl
  union := by
    intro m b ofs id attr field init co ty pos bf m' hfind hkind htype
      hoffset hinit hinitSound
    intro s s' hmatch htransl
    rw [Initializers.transl_init_rec.eq_def] at htransl
    simp [Initializers.lookup_composite, hfind, hkind, htype,
      hoffset] at htransl
    exact hinitSound s s' hmatch htransl
  arrayNil := by
    intro m b ofs ty size hsize s s' hmatch htransl
    rw [Initializers.transl_init_array.eq_def] at htransl
    cases htransl
    exact hmatch
  arrayCons := by
    intro m b ofs ty size init items m₁ m₂ hinit hitems
      hinitSound hitemsSound
    intro s s' hmatch htransl
    rw [Initializers.transl_init_array.eq_def] at htransl
    obtain ⟨middle, hhead, htail⟩ := Res.bind_inversion htransl
    exact hitemsSound middle s' (hinitSound s middle hmatch hhead) htail
  structNil := by
    intro m b ofs s s' members fieldPos hmatch hfields htransl
    rw [Initializers.transl_init_struct.eq_def] at htransl
    cases htransl
    exact hmatch
  structCons := by
    intro m b ofs pos bf ty fields init items m₁ m₂ hinit hitems
      hinitSound hitemsSound
    intro s s' members fieldPos hmatch hfields htransl
    rw [Initializers.transl_init_struct.eq_def] at htransl
    change Initializers.transl_init_struct_members ge.genv_cenv s
      members init items ofs fieldPos = .ok s' at htransl
    induction members generalizing fieldPos with
    | nil => simp [initialized_fields_of_struct] at hfields
    | cons member rest ih =>
        by_cases hskip : Initializers.member_not_initialized member = true
        · simp [initialized_fields_of_struct, hskip] at hfields
          rw [Initializers.transl_init_struct_members.eq_def] at htransl
          simp only [hskip, if_pos] at htransl
          exact ih (next_field ge.genv_cenv fieldPos member)
            hfields htransl
        · have hskipFalse :
            Initializers.member_not_initialized member = false :=
            Bool.eq_false_iff.mpr hskip
          simp [initialized_fields_of_struct, hskipFalse] at hfields
          obtain ⟨layoutResult, hlayout, hfieldTail⟩ :=
            Res.bind_inversion hfields
          rcases layoutResult with ⟨delta, layout⟩
          obtain ⟨tailFields, htailFields, hresult⟩ :=
            Res.bind_inversion hfieldTail
          cases hresult
          rw [Initializers.transl_init_struct_members.eq_def] at htransl
          simp only [hskipFalse, Bool.false_eq_true, if_false] at htransl
          cases layout with
          | Full =>
              rw [hlayout] at htransl
              simp only [Res.bind_def, Res.bind] at htransl
              obtain ⟨middle, hhead, htail⟩ := Res.bind_inversion htransl
              exact hitemsSound middle s' rest
                (next_field ge.genv_cenv fieldPos member)
                (hinitSound s middle hmatch hhead) htailFields htail
          | Bits sz sg bitPos width =>
              rw [hlayout] at htransl
              simp only [Res.bind_def, Res.bind] at htransl
              obtain ⟨middle, hhead, htail⟩ := Res.bind_inversion htransl
              exact hitemsSound middle s' rest
                (next_field ge.genv_cenv fieldPos member)
                (hinitSound s middle hmatch hhead) htailFields htail

private theorem transl_init_exec_sound_aux (ge : Csem.genv)
    {m m' : Mem} {b : Block} {ofs : Int} {bf : bitfield}
    {ty : Ctypes.type} {init : Initializers.initializer}
    (hexec : exec_init ge m b ofs bf ty init m') :
    ExecInitSound ge m b ofs bf ty init m' := by
  let soundCases := execInitSoundCases ge
  exact exec_init.rec
    (motive_1 := fun m b ofs bf ty init m' _ =>
      ExecInitSound ge m b ofs bf ty init m')
    (motive_2 := fun m b ofs ty size items m' _ =>
      ExecInitArraySound ge m b ofs ty size items m')
    (motive_3 := fun m b ofs fields items m' _ =>
      ExecInitStructSound ge m b ofs fields items m')
    soundCases.single soundCases.array soundCases.struct soundCases.union
    soundCases.arrayNil soundCases.arrayCons soundCases.structNil
    soundCases.structCons hexec

private theorem transl_init_array_exec_sound_aux (ge : Csem.genv)
    {m m' : Mem} {b : Block} {ofs : Int} {ty : Ctypes.type}
    {size : Int} {items : Initializers.initializer_list}
    (hexec : exec_init_array ge m b ofs ty size items m') :
    ExecInitArraySound ge m b ofs ty size items m' := by
  let soundCases := execInitSoundCases ge
  exact exec_init_array.rec
    (motive_1 := fun m b ofs bf ty init m' _ =>
      ExecInitSound ge m b ofs bf ty init m')
    (motive_2 := fun m b ofs ty size items m' _ =>
      ExecInitArraySound ge m b ofs ty size items m')
    (motive_3 := fun m b ofs fields items m' _ =>
      ExecInitStructSound ge m b ofs fields items m')
    soundCases.single soundCases.array soundCases.struct soundCases.union
    soundCases.arrayNil soundCases.arrayCons soundCases.structNil
    soundCases.structCons hexec

private theorem transl_init_struct_exec_sound_aux (ge : Csem.genv)
    {m m' : Mem} {b : Block} {ofs : Int}
    {fields : List (Int × bitfield × Ctypes.type)}
    {items : Initializers.initializer_list}
    (hexec : exec_init_struct ge m b ofs fields items m') :
    ExecInitStructSound ge m b ofs fields items m' := by
  let soundCases := execInitSoundCases ge
  exact exec_init_struct.rec
    (motive_1 := fun m b ofs bf ty init m' _ =>
      ExecInitSound ge m b ofs bf ty init m')
    (motive_2 := fun m b ofs ty size items m' _ =>
      ExecInitArraySound ge m b ofs ty size items m')
    (motive_3 := fun m b ofs fields items m' _ =>
      ExecInitStructSound ge m b ofs fields items m')
    soundCases.single soundCases.array soundCases.struct soundCases.union
    soundCases.arrayNil soundCases.arrayCons soundCases.structNil
    soundCases.structCons hexec

theorem transl_init_rec_sound (ge : Csem.genv) :
    (∀ m b ofs bf ty init m', exec_init ge m b ofs bf ty init m' →
      ∀ s s', match_state ge s m b →
        (match bf with
          | .Full => Initializers.transl_init_rec ge.genv_cenv s ty init ofs
          | .Bits sz _ pos width => Initializers.transl_init_bitfield
              ge.genv_cenv s ty sz pos width init ofs) = .ok s' →
        match_state ge s' m' b) ∧
    (∀ m b ofs ty size items m',
      exec_init_array ge m b ofs ty size items m' →
      ∀ s s', match_state ge s m b →
        Initializers.transl_init_array ge.genv_cenv s ty items ofs = .ok s' →
        match_state ge s' m' b) ∧
    (∀ m b ofs fields items m', exec_init_struct ge m b ofs fields items m' →
      ∀ s s' members fieldPos, match_state ge s m b →
        initialized_fields_of_struct ge members fieldPos = .ok fields →
        Initializers.transl_init_struct ge.genv_cenv s members items
          ofs fieldPos = .ok s' →
        match_state ge s' m' b) := by
  exact ⟨fun _ _ _ _ _ _ _ h => transl_init_exec_sound_aux ge h,
    fun _ _ _ _ _ _ _ h => transl_init_array_exec_sound_aux ge h,
    fun _ _ _ _ _ _ h => transl_init_struct_exec_sound_aux ge h⟩

end InitializerSoundness

theorem transl_init_sound [ExternalCalls] (p : Csyntax.program)
    (m : Mem) (b : Block) (ty : Ctypes.type)
    (init : Initializers.initializer) (m₁ : Mem) (data : List InitData)
    (hrange : Mem.range_perm m b 0 (sizeof p.prog_comp_env ty)
      .Cur .Writable)
    (hzeros : reads_as_zeros m b 0 (sizeof p.prog_comp_env ty))
    (hexec : exec_init (Csem.globalenv p) m b 0 .Full ty init m₁)
    (htransl : Initializers.transl_init p.prog_comp_env ty init = .ok data) :
    ∃ m₂,
      Genv.store_init_data_list (Csem.globalenv p).genv_genv b m 0 data =
        some m₂ ∧
      Mem.loadbytes m₂ b 0 (init_data_list_size data) =
        Mem.loadbytes m₁ b 0 (sizeof p.prog_comp_env ty) := by
  let ge := Csem.globalenv p
  let size := sizeof p.prog_comp_env ty
  unfold Initializers.transl_init at htransl
  obtain ⟨finalState, hrec, hdata⟩ := Res.bind_inversion htransl
  have hinitial : match_state ge (Initializers.initial_state size) m b := by
    refine
      { match_range := ⟨by simp [Initializers.initial_state], ?_⟩
        match_contents := ?_
        match_valid := ?_
        match_uninitialized := ?_ }
    · exact sizeof_pos p.prog_comp_env ty
    · simpa [Initializers.initial_state, Genv.bytes_of_init_data_list, ge] using
        (Mem.loadbytes_empty m b 0 0 (by omega))
    · simp [Initializers.initial_state, idlvalid]
    · simpa [Initializers.initial_state, size] using hzeros
  have hfinal : match_state ge finalState m₁ b := by
    exact (transl_init_rec_sound ge).1 m b 0 .Full ty init m₁ hexec
      (Initializers.initial_state size) finalState hinitial hrec
  have hsize : finalState.total_size = size := by
    have h := total_size_transl_init_rec p.prog_comp_env hrec
    simpa [Initializers.initial_state] using h
  have hrange' : Mem.range_perm m b 0 finalState.total_size
      .Cur .Writable := by
    simpa [hsize, size] using hrange
  have hzeros' : reads_as_zeros m b 0 finalState.total_size := by
    simpa [hsize, size] using hzeros
  obtain ⟨m₂, hstore, hload⟩ := init_data_list_of_state_correct ge
    finalState m₁ b data b m hfinal hdata hrange' hzeros'
  refine ⟨m₂, hstore, ?_⟩
  simpa [hsize, size] using hload

end Initializersproof
end LCC
