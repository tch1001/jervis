/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/ClightBigstep.v`.
-/
import LCC.Cfrontend.Clight

namespace LCC
namespace ClightBigstep

open Ctypes Cop Clight

abbrev FunctionEntry :=
  Clight.genv → Clight.function → List Val → Mem →
    Clight.env → Clight.temp_env → Mem → Prop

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
  inductive exec_stmt [ExternalCalls] (function_entry : FunctionEntry)
      (ge : Clight.genv) :
      Clight.env → Clight.temp_env → Mem → Clight.statement → Trace →
        Clight.temp_env → Mem → outcome → Prop where
    | exec_Sskip (e le m) :
        exec_stmt function_entry ge e le m .Sskip E0 le m .Out_normal
    | exec_Sassign (e le m left right block ofs bf v₂ v m')
        (hlvalue : eval_lvalue ge e le m left block ofs bf)
        (hrvalue : eval_expr ge e le m right v₂)
        (hcast : sem_cast v₂ (typeof right) (typeof left) m = some v)
        (hassign : assign_loc ge (typeof left) m block ofs bf v m') :
        exec_stmt function_entry ge e le m (.Sassign left right)
          E0 le m' .Out_normal
    | exec_Sset (e le m id arg value)
        (heval : eval_expr ge e le m arg value) :
        exec_stmt function_entry ge e le m (.Sset id arg)
          E0 (PTree.set id value le) m .Out_normal
    | exec_Scall (e le m dst fn args argTys resultTy cc vf vargs fd t m' result)
        (hclass : classify_fun (typeof fn) = .fun_case_f argTys resultTy cc)
        (hfn : eval_expr ge e le m fn vf)
        (hargs : eval_exprlist ge e le m args argTys vargs)
        (hfind : Genv.find_funct ge.genv_genv vf = some fd)
        (htype : type_of_fundef fd = .Tfunction argTys resultTy cc)
        (hcall : eval_funcall function_entry ge m fd vargs t m' result) :
        exec_stmt function_entry ge e le m (.Scall dst fn args)
          t (set_opttemp dst result le) m' .Out_normal
    | exec_Sbuiltin (e le m dst ef args argTys vargs t m' result)
        (hargs : eval_exprlist ge e le m args argTys vargs)
        (hext : external_call ef (Genv.to_senv ge.genv_genv)
          vargs m t result m') :
        exec_stmt function_entry ge e le m (.Sbuiltin dst ef argTys args)
          t (set_opttemp dst result le) m' .Out_normal
    | exec_Sseq_1 (e le m first second t₁ le₁ m₁ t₂ le₂ m₂ out)
        (hfirst : exec_stmt function_entry ge e le m first t₁ le₁ m₁ .Out_normal)
        (hsecond : exec_stmt function_entry ge e le₁ m₁ second t₂ le₂ m₂ out) :
        exec_stmt function_entry ge e le m (.Ssequence first second)
          (t₁ ** t₂) le₂ m₂ out
    | exec_Sseq_2 (e le m first second t le' m' out)
        (hfirst : exec_stmt function_entry ge e le m first t le' m' out)
        (hstop : out ≠ .Out_normal) :
        exec_stmt function_entry ge e le m (.Ssequence first second)
          t le' m' out
    | exec_Sifthenelse (e le m cond ifso ifnot value branch t le' m' out)
        (heval : eval_expr ge e le m cond value)
        (hbool : bool_val value (typeof cond) m = some branch)
        (hexec : exec_stmt function_entry ge e le m
          (if branch then ifso else ifnot) t le' m' out) :
        exec_stmt function_entry ge e le m (.Sifthenelse cond ifso ifnot)
          t le' m' out
    | exec_Sreturn_none (e le m) :
        exec_stmt function_entry ge e le m (.Sreturn none)
          E0 le m (.Out_return none)
    | exec_Sreturn_some (e le m arg value)
        (heval : eval_expr ge e le m arg value) :
        exec_stmt function_entry ge e le m (.Sreturn (some arg))
          E0 le m (.Out_return (some (value, typeof arg)))
    | exec_Sbreak (e le m) :
        exec_stmt function_entry ge e le m .Sbreak E0 le m .Out_break
    | exec_Scontinue (e le m) :
        exec_stmt function_entry ge e le m .Scontinue E0 le m .Out_continue
    | exec_Sloop_stop1 (e le m body iter t le' m' out' out)
        (hbody : exec_stmt function_entry ge e le m body t le' m' out')
        (hout : out_break_or_return out' out) :
        exec_stmt function_entry ge e le m (.Sloop body iter) t le' m' out
    | exec_Sloop_stop2
        (e le m body iter t₁ le₁ m₁ out₁ t₂ le₂ m₂ out₂ out)
        (hbody : exec_stmt function_entry ge e le m body t₁ le₁ m₁ out₁)
        (hbodyOut : out_normal_or_continue out₁)
        (hiter : exec_stmt function_entry ge e le₁ m₁ iter t₂ le₂ m₂ out₂)
        (hiterOut : out_break_or_return out₂ out) :
        exec_stmt function_entry ge e le m (.Sloop body iter)
          (t₁ ** t₂) le₂ m₂ out
    | exec_Sloop_loop
        (e le m body iter t₁ le₁ m₁ out₁ t₂ le₂ m₂ t₃ le₃ m₃ out)
        (hbody : exec_stmt function_entry ge e le m body t₁ le₁ m₁ out₁)
        (hbodyOut : out_normal_or_continue out₁)
        (hiter : exec_stmt function_entry ge e le₁ m₁ iter t₂ le₂ m₂ .Out_normal)
        (hloop : exec_stmt function_entry ge e le₂ m₂ (.Sloop body iter)
          t₃ le₃ m₃ out) :
        exec_stmt function_entry ge e le m (.Sloop body iter)
          (t₁ ** t₂ ** t₃) le₃ m₃ out
    | exec_Sswitch (e le m arg t value key cases le' m' out)
        (heval : eval_expr ge e le m arg value)
        (harg : sem_switch_arg value (typeof arg) = some key)
        (hexec : exec_stmt function_entry ge e le m
          (seq_of_labeled_statement (select_switch key cases)) t le' m' out) :
        exec_stmt function_entry ge e le m (.Sswitch arg cases)
          t le' m' (outcome_switch out)

  inductive eval_funcall [ExternalCalls] (function_entry : FunctionEntry)
      (ge : Clight.genv) :
      Mem → Clight.fundef → List Val → Trace → Mem → Val → Prop where
    | eval_funcall_internal
        (m f args t e le₁ le₂ m₁ m₂ out result m₃)
        (hentry : function_entry ge f args m e le₁ m₁)
        (hbody : exec_stmt function_entry ge e le₁ m₁ f.fn_body
          t le₂ m₂ out)
        (hresult : outcome_result_value out f.fn_return result m₂)
        (hfree : Mem.free_list m₂ (blocks_of_env ge e) = some m₃) :
        eval_funcall function_entry ge m (.Internal f) args t m₃ result
    | eval_funcall_external
        (m ef argTys resultTy cc args t result m')
        (hext : external_call ef (Genv.to_senv ge.genv_genv)
          args m t result m') :
        eval_funcall function_entry ge m (.External ef argTys resultTy cc)
          args t m' result
end

mutual
  coinductive execinf_stmt [ExternalCalls] (_function_entry : FunctionEntry)
      (_ge : Clight.genv) :
      Clight.env → Clight.temp_env → Mem → Clight.statement →
        TraceInf → Prop where
    | execinf_Scall (e le m dst fn args vf argTys resultTy cc vargs fd T)
        (hclass : classify_fun (typeof fn) = .fun_case_f argTys resultTy cc)
        (hfn : eval_expr _ge e le m fn vf)
        (hargs : eval_exprlist _ge e le m args argTys vargs)
        (hfind : Genv.find_funct _ge.genv_genv vf = some fd)
        (htype : type_of_fundef fd = .Tfunction argTys resultTy cc)
        (hcall : evalinf_funcall _function_entry _ge m fd vargs T) :
        execinf_stmt _function_entry _ge e le m (.Scall dst fn args) T
    | execinf_Sseq_1 (e le m first second T)
        (hfirst : execinf_stmt _function_entry _ge e le m first T) :
        execinf_stmt _function_entry _ge e le m (.Ssequence first second) T
    | execinf_Sseq_2 (e le m first second t le' m' T)
        (hfirst : exec_stmt _function_entry _ge e le m first t le' m' .Out_normal)
        (hsecond : execinf_stmt _function_entry _ge e le' m' second T) :
        execinf_stmt _function_entry _ge e le m (.Ssequence first second) (t *** T)
    | execinf_Sifthenelse (e le m cond ifso ifnot value branch T)
        (heval : eval_expr _ge e le m cond value)
        (hbool : bool_val value (typeof cond) m = some branch)
        (hexec : execinf_stmt _function_entry _ge e le m
          (if branch then ifso else ifnot) T) :
        execinf_stmt _function_entry _ge e le m (.Sifthenelse cond ifso ifnot) T
    | execinf_Sloop_body1 (e le m body iter T)
        (hbody : execinf_stmt _function_entry _ge e le m body T) :
        execinf_stmt _function_entry _ge e le m (.Sloop body iter) T
    | execinf_Sloop_body2 (e le m body iter t le' m' out T)
        (hbody : exec_stmt _function_entry _ge e le m body t le' m' out)
        (hout : out_normal_or_continue out)
        (hiter : execinf_stmt _function_entry _ge e le' m' iter T) :
        execinf_stmt _function_entry _ge e le m (.Sloop body iter) (t *** T)
    | execinf_Sloop_loop
        (e le m body iter t₁ le₁ m₁ out t₂ le₂ m₂ T)
        (hbody : exec_stmt _function_entry _ge e le m body t₁ le₁ m₁ out)
        (hout : out_normal_or_continue out)
        (hiter : exec_stmt _function_entry _ge e le₁ m₁ iter t₂ le₂ m₂ .Out_normal)
        (hloop : execinf_stmt _function_entry _ge e le₂ m₂ (.Sloop body iter) T) :
        execinf_stmt _function_entry _ge e le m (.Sloop body iter)
          (t₁ *** (t₂ *** T))
    | execinf_Sswitch (e le m arg T value key cases)
        (heval : eval_expr _ge e le m arg value)
        (harg : sem_switch_arg value (typeof arg) = some key)
        (hexec : execinf_stmt _function_entry _ge e le m
          (seq_of_labeled_statement (select_switch key cases)) T) :
        execinf_stmt _function_entry _ge e le m (.Sswitch arg cases) T

  coinductive evalinf_funcall [ExternalCalls] (_function_entry : FunctionEntry)
      (_ge : Clight.genv) : Mem → Clight.fundef → List Val → TraceInf → Prop where
    | evalinf_funcall_internal (m f args T e m₁ le)
        (hentry : _function_entry _ge f args m e le m₁)
        (hbody : execinf_stmt _function_entry _ge e le m₁ f.fn_body T) :
        evalinf_funcall _function_entry _ge m (.Internal f) args T
end

inductive bigstep_program_terminates [ExternalCalls]
    (function_entry : FunctionEntry) (p : Clight.program) : Trace → Int32 → Prop where
  | bigstep_program_terminates_intro (block fd m₀ m₁ t result)
      (hmem : Genv.init_mem (Ctypes.program_of_program p) = some m₀)
      (hsymbol : Genv.find_symbol (globalenv p).genv_genv p.prog_main = some block)
      (hfun : Genv.find_funct_ptr (globalenv p).genv_genv block = some fd)
      (htype : type_of_fundef fd = .Tfunction [] type_int32s cc_default)
      (heval : eval_funcall function_entry (globalenv p) m₀ fd [] t m₁ (.Vint result)) :
      bigstep_program_terminates function_entry p t result

coinductive bigstep_program_diverges [ExternalCalls]
    (function_entry : FunctionEntry) (p : Clight.program) : TraceInf → Prop where
  | bigstep_program_diverges_intro (block fd m₀ T)
      (hmem : Genv.init_mem (Ctypes.program_of_program p) = some m₀)
      (hsymbol : Genv.find_symbol (globalenv p).genv_genv p.prog_main = some block)
      (hfun : Genv.find_funct_ptr (globalenv p).genv_genv block = some fd)
      (htype : type_of_fundef fd = .Tfunction [] type_int32s cc_default)
      (heval : evalinf_funcall function_entry (globalenv p) m₀ fd [] T) :
      bigstep_program_diverges function_entry p T

structure BigstepSemantics : Type where
  terminates : Trace → Int32 → Prop
  diverges : TraceInf → Prop

def bigstep_semantics [ExternalCalls] (function_entry : FunctionEntry)
    (p : Clight.program) : BigstepSemantics where
  terminates := bigstep_program_terminates function_entry p
  diverges := bigstep_program_diverges function_entry p

structure BigstepSound (B : BigstepSemantics)
    (L : Smallstep.Semantics) : Prop where
  terminates_sound : ∀ t result, B.terminates t result →
    ∃ s₁ s₂, L.initial_state s₁ ∧ L.Star s₁ t s₂ ∧
      L.final_state s₂ result
  diverges_sound : ∀ T, B.diverges T →
    ∃ s₁, L.initial_state s₁ ∧ L.Forever s₁ T

inductive outcome_state_match (ge : Clight.genv) (e : Clight.env)
    (le : Clight.temp_env) (m : Mem) (f : Clight.function)
    (k : Clight.cont) : outcome → Clight.state → Prop where
  | osm_normal :
      outcome_state_match ge e le m f k .Out_normal
        (.State f .Sskip k e le m)
  | osm_break :
      outcome_state_match ge e le m f k .Out_break
        (.State f .Sbreak k e le m)
  | osm_continue :
      outcome_state_match ge e le m f k .Out_continue
        (.State f .Scontinue k e le m)
  | osm_return_none (k' : Clight.cont)
      (hcont : call_cont k' = call_cont k) :
      outcome_state_match ge e le m f k (.Out_return none)
        (.State f (.Sreturn none) k' e le m)
  | osm_return_some (arg : Clight.expr) (value : Val) (k' : Clight.cont)
      (hcont : call_cont k' = call_cont k)
      (heval : eval_expr ge e le m arg value) :
      outcome_state_match ge e le m f k
        (.Out_return (some (value, typeof arg)))
        (.State f (.Sreturn (some arg)) k' e le m)

theorem is_call_cont_call_cont (k : Clight.cont) (h : is_call_cont k) :
    call_cont k = k := by
  cases k <;> simp_all [is_call_cont, call_cont]

def step_fe [ExternalCalls] (function_entry : FunctionEntry)
    (ge : Clight.genv) := Clight.step ge (function_entry ge)

def semantics_fe [ExternalCalls] (function_entry : FunctionEntry)
    (p : Clight.program) : Smallstep.Semantics :=
  let ge := globalenv p
  Smallstep.Semantics.ofGenv (fun _ => step_fe function_entry ge)
    (initial_state p) final_state ge.genv_genv

private theorem exec_stmt_steps_core [ExternalCalls]
    {function_entry : FunctionEntry} {ge : Clight.genv}
    {e : Clight.env} {le : Clight.temp_env} {m : Mem}
    {stmt : Clight.statement} {t : Trace} {le' : Clight.temp_env}
    {m' : Mem} {out : outcome}
    (h : exec_stmt function_entry ge e le m stmt t le' m' out) :
    ∀ f k, ∃ state,
      Smallstep.Star (step_fe function_entry) ge
        (.State f stmt k e le m) t state ∧
      outcome_state_match ge e le' m' f k out state := by
  induction h using (exec_stmt.rec
    (motive_2 := fun m fd args t m' result _ =>
      ∀ k, is_call_cont k →
        Smallstep.Star (step_fe function_entry) ge
          (.Callstate fd args k m) t (.Returnstate result k m'))) with
  | exec_Sskip e le m =>
      intro f k
      exact ⟨.State f .Sskip k e le m, .refl _, .osm_normal⟩
  | exec_Sassign e le m left right block ofs bf v₂ v m'
      hlvalue hrvalue hcast hassign =>
      intro f k
      exact ⟨.State f .Sskip k e le m',
        Smallstep.star_one (step_fe function_entry)
          (.step_assign f left right k e le m block ofs bf v₂ v m'
            hlvalue hrvalue hcast hassign),
        .osm_normal⟩
  | exec_Sset e le m id arg value heval =>
      intro f k
      exact ⟨.State f .Sskip k e (PTree.set id value le) m,
        Smallstep.star_one (step_fe function_entry)
          (.step_set f id arg k e le m value heval),
        .osm_normal⟩
  | exec_Scall e le m dst fn args argTys resultTy cc vf vargs fd t m'
      result hclass hfn hargs hfind htype hcall ihcall =>
      intro f k
      have henter : Smallstep.Star (step_fe function_entry) ge
          (.State f (.Scall dst fn args) k e le m) E0
          (.Callstate fd vargs (.Kcall dst f e le k) m) :=
        Smallstep.star_one (step_fe function_entry)
          (.step_call f dst fn args k e le m argTys resultTy cc vf vargs fd
            hclass hfn hargs hfind htype)
      have hbody := ihcall (.Kcall dst f e le k) (by trivial)
      have hreturn : Smallstep.Star (step_fe function_entry) ge
          (.Returnstate result (.Kcall dst f e le k) m') E0
          (.State f .Sskip k e (set_opttemp dst result le) m') :=
        Smallstep.star_one (step_fe function_entry)
          (.step_returnstate result dst f e le k m')
      refine ⟨.State f .Sskip k e (set_opttemp dst result le) m', ?_, .osm_normal⟩
      exact Smallstep.star_trans (step_fe function_entry) (t := t) henter
        (Smallstep.star_trans (step_fe function_entry) (t := t)
          hbody hreturn (E0_right t).symm) (E0_left t).symm
  | exec_Sbuiltin e le m dst ef args argTys vargs t m' result hargs hext =>
      intro f k
      exact ⟨.State f .Sskip k e (set_opttemp dst result le) m',
        Smallstep.star_one (step_fe function_entry)
          (.step_builtin f dst ef argTys args k e le m vargs t result m'
            hargs hext),
        .osm_normal⟩
  | exec_Sseq_1 e le m first second t₁ le₁ m₁ t₂ le₂ m₂ out
      hfirst hsecond ihfirst ihsecond =>
      intro f k
      obtain ⟨state₁, hsteps₁, hmatch₁⟩ := ihfirst f (.Kseq second k)
      cases hmatch₁
      obtain ⟨state₂, hsteps₂, hmatch₂⟩ := ihsecond f k
      have hstart := Smallstep.star_one (step_fe function_entry)
        (.step_seq (ge := ge) f first second k e le m)
      have hskip := Smallstep.star_one (step_fe function_entry)
        (.step_skip_seq (ge := ge) f second k e le₁ m₁)
      refine ⟨state₂, ?_, hmatch₂⟩
      have htail := Smallstep.star_trans (step_fe function_entry) (t := t₂)
        hskip hsteps₂ (E0_left t₂).symm
      have hboth := Smallstep.star_trans (step_fe function_entry)
        (t := t₁ ** t₂) hsteps₁ htail rfl
      exact Smallstep.star_trans (step_fe function_entry)
        (t := t₁ ** t₂) hstart hboth (E0_left (t₁ ** t₂)).symm
  | exec_Sseq_2 e le m first second t le' m' out hfirst hstop ihfirst =>
      intro f k
      obtain ⟨state₁, hsteps, hmatch⟩ := ihfirst f (.Kseq second k)
      have hstart := Smallstep.star_one (step_fe function_entry)
        (.step_seq (ge := ge) f first second k e le m)
      have hpref := Smallstep.star_trans (step_fe function_entry) (t := t)
        hstart hsteps (E0_left t).symm
      cases hmatch with
      | osm_normal => exact False.elim (hstop rfl)
      | osm_break =>
          refine ⟨.State f .Sbreak k e le' m', ?_, .osm_break⟩
          exact Smallstep.star_trans (step_fe function_entry) (t := t) hpref
            (Smallstep.star_one (step_fe function_entry)
              (.step_break_seq f second k e le' m')) (E0_right t).symm
      | osm_continue =>
          refine ⟨.State f .Scontinue k e le' m', ?_, .osm_continue⟩
          exact Smallstep.star_trans (step_fe function_entry) (t := t) hpref
            (Smallstep.star_one (step_fe function_entry)
              (.step_continue_seq f second k e le' m')) (E0_right t).symm
      | osm_return_none k' hcont =>
          exact ⟨_, hpref, .osm_return_none k' (by simpa [call_cont] using hcont)⟩
      | osm_return_some arg value k' hcont heval =>
          exact ⟨_, hpref, .osm_return_some arg value k'
            (by simpa [call_cont] using hcont) heval⟩
  | exec_Sifthenelse e le m cond ifso ifnot value branch t le' m' out
      heval hbool hexec ihexec =>
      intro f k
      obtain ⟨state, hsteps, hmatch⟩ := ihexec f k
      have hbranch := Smallstep.star_one (step_fe function_entry)
        (.step_ifthenelse f cond ifso ifnot k e le m value branch heval hbool)
      exact ⟨state,
        Smallstep.star_trans (step_fe function_entry) (t := t)
          hbranch hsteps (E0_left t).symm,
        hmatch⟩
  | exec_Sreturn_none e le m =>
      intro f k
      exact ⟨.State f (.Sreturn none) k e le m, .refl _,
        .osm_return_none k rfl⟩
  | exec_Sreturn_some e le m arg value heval =>
      intro f k
      exact ⟨.State f (.Sreturn (some arg)) k e le m, .refl _,
        .osm_return_some arg value k rfl heval⟩
  | exec_Sbreak e le m =>
      intro f k
      exact ⟨.State f .Sbreak k e le m, .refl _, .osm_break⟩
  | exec_Scontinue e le m =>
      intro f k
      exact ⟨.State f .Scontinue k e le m, .refl _, .osm_continue⟩
  | exec_Sloop_stop1 e le m body iter t le' m' out' out
      hbody hout ihbody =>
      intro f k
      obtain ⟨state₁, hsteps, hmatch⟩ := ihbody f (.Kloop1 body iter k)
      have hstart := Smallstep.star_one (step_fe function_entry)
        (.step_loop (ge := ge) f body iter k e le m)
      have hpref := Smallstep.star_trans (step_fe function_entry) (t := t)
        hstart hsteps (E0_left t).symm
      cases hout with
      | Out_break_or_return_B =>
          cases hmatch
          refine ⟨.State f .Sskip k e le' m', ?_, .osm_normal⟩
          exact Smallstep.star_trans (step_fe function_entry) (t := t) hpref
            (Smallstep.star_one (step_fe function_entry)
              (.step_break_loop1 f body iter k e le' m')) (E0_right t).symm
      | Out_break_or_return_R result =>
          cases hmatch with
          | osm_return_none k' hcont =>
              exact ⟨_, hpref, .osm_return_none k'
                (by simpa [call_cont] using hcont)⟩
          | osm_return_some arg value k' hcont heval =>
              exact ⟨_, hpref, .osm_return_some arg value k'
                (by simpa [call_cont] using hcont) heval⟩
  | exec_Sloop_stop2 e le m body iter t₁ le₁ m₁ out₁ t₂ le₂ m₂
      out₂ out hbody hbodyOut hiter hiterOut ihbody ihiter =>
      intro f k
      obtain ⟨state₁, hsteps₁, hmatch₁⟩ :=
        ihbody f (.Kloop1 body iter k)
      obtain ⟨state₂, hsteps₂, hmatch₂⟩ :=
        ihiter f (.Kloop2 body iter k)
      have hstart := Smallstep.star_one (step_fe function_entry)
        (.step_loop (ge := ge) f body iter k e le m)
      have htoIter : Smallstep.Star (step_fe function_entry) ge
          (.State f (.Sloop body iter) k e le m) t₁
          (.State f iter (.Kloop2 body iter k) e le₁ m₁) := by
        cases hbodyOut with
        | Out_normal_or_continue_N =>
          cases hmatch₁
          have hnext := Smallstep.star_one (step_fe function_entry)
            (.step_skip_or_continue_loop1 (ge := ge) f body iter k e le₁ m₁
              .Sskip (Or.inl rfl))
          exact Smallstep.star_trans (step_fe function_entry) (t := t₁)
            hstart
            (Smallstep.star_trans (step_fe function_entry) (t := t₁)
              hsteps₁ hnext (E0_right t₁).symm)
            (E0_left t₁).symm
        | Out_normal_or_continue_C =>
          cases hmatch₁
          have hnext := Smallstep.star_one (step_fe function_entry)
            (.step_skip_or_continue_loop1 (ge := ge) f body iter k e le₁ m₁
              .Scontinue (Or.inr rfl))
          exact Smallstep.star_trans (step_fe function_entry) (t := t₁)
            hstart
            (Smallstep.star_trans (step_fe function_entry) (t := t₁)
              hsteps₁ hnext (E0_right t₁).symm)
            (E0_left t₁).symm
      have hpref : Smallstep.Star (step_fe function_entry) ge
          (.State f (.Sloop body iter) k e le m) (t₁ ** t₂) state₂ :=
        Smallstep.star_trans (step_fe function_entry) htoIter hsteps₂ rfl
      cases hiterOut with
      | Out_break_or_return_B =>
          cases hmatch₂
          refine ⟨.State f .Sskip k e le₂ m₂, ?_, .osm_normal⟩
          exact Smallstep.star_trans (step_fe function_entry) (t := t₁ ** t₂)
            hpref
            (Smallstep.star_one (step_fe function_entry)
              (.step_break_loop2 f body iter k e le₂ m₂))
            (E0_right (t₁ ** t₂)).symm
      | Out_break_or_return_R result =>
          cases hmatch₂ with
          | osm_return_none k' hcont =>
              exact ⟨_, hpref, .osm_return_none k'
                (by simpa [call_cont] using hcont)⟩
          | osm_return_some arg value k' hcont heval =>
              exact ⟨_, hpref, .osm_return_some arg value k'
                (by simpa [call_cont] using hcont) heval⟩
  | exec_Sloop_loop e le m body iter t₁ le₁ m₁ out₁ t₂ le₂ m₂
      t₃ le₃ m₃ out hbody hbodyOut hiter hloop ihbody ihiter ihloop =>
      intro f k
      obtain ⟨state₁, hsteps₁, hmatch₁⟩ :=
        ihbody f (.Kloop1 body iter k)
      obtain ⟨state₂, hsteps₂, hmatch₂⟩ :=
        ihiter f (.Kloop2 body iter k)
      obtain ⟨state₃, hsteps₃, hmatch₃⟩ := ihloop f k
      cases hmatch₂
      have hstart := Smallstep.star_one (step_fe function_entry)
        (.step_loop (ge := ge) f body iter k e le m)
      have hbodyNext : Smallstep.Star (step_fe function_entry) ge
          state₁ E0 (.State f iter (.Kloop2 body iter k) e le₁ m₁) := by
        cases hbodyOut <;> cases hmatch₁
        all_goals
          exact Smallstep.star_one (step_fe function_entry)
            (.step_skip_or_continue_loop1 f body iter k e le₁ m₁ _
              (by first | exact Or.inl rfl | exact Or.inr rfl))
      have hiterNext := Smallstep.star_one (step_fe function_entry)
        (.step_skip_loop2 (ge := ge) f body iter k e le₂ m₂)
      refine ⟨state₃, ?_, hmatch₃⟩
      have h₁ := Smallstep.star_trans (step_fe function_entry) (t := t₁)
        hsteps₁ hbodyNext (E0_right t₁).symm
      have h₂ := Smallstep.star_trans (step_fe function_entry) (t := t₁ ** t₂)
        h₁ hsteps₂ rfl
      have h₃ := Smallstep.star_trans (step_fe function_entry) (t := t₁ ** t₂)
        h₂ hiterNext (E0_right (t₁ ** t₂)).symm
      have h₄ := Smallstep.star_trans (step_fe function_entry)
        (t := t₁ ** t₂ ** t₃) h₃ hsteps₃
          (Eapp_assoc t₁ t₂ t₃).symm
      exact Smallstep.star_trans (step_fe function_entry)
        (t := t₁ ** t₂ ** t₃) hstart h₄
        (E0_left (t₁ ** t₂ ** t₃)).symm
  | exec_Sswitch e le m arg t value key cases le' m' out
      heval harg hexec ihexec =>
      intro f k
      obtain ⟨state₁, hsteps, hmatch⟩ := ihexec f (.Kswitch k)
      have hstart := Smallstep.star_one (step_fe function_entry)
        (.step_switch f arg cases k e le m value key heval harg)
      have hpref := Smallstep.star_trans (step_fe function_entry) (t := t)
        hstart hsteps (E0_left t).symm
      cases hmatch with
      | osm_normal =>
          refine ⟨.State f .Sskip k e le' m', ?_, .osm_normal⟩
          exact Smallstep.star_trans (step_fe function_entry) (t := t) hpref
            (Smallstep.star_one (step_fe function_entry)
              (.step_skip_break_switch f .Sskip k e le' m' (Or.inl rfl)))
            (E0_right t).symm
      | osm_break =>
          refine ⟨.State f .Sskip k e le' m', ?_, .osm_normal⟩
          exact Smallstep.star_trans (step_fe function_entry) (t := t) hpref
            (Smallstep.star_one (step_fe function_entry)
              (.step_skip_break_switch f .Sbreak k e le' m' (Or.inr rfl)))
            (E0_right t).symm
      | osm_continue =>
          refine ⟨.State f .Scontinue k e le' m', ?_, .osm_continue⟩
          exact Smallstep.star_trans (step_fe function_entry) (t := t) hpref
            (Smallstep.star_one (step_fe function_entry)
              (.step_continue_switch f k e le' m')) (E0_right t).symm
      | osm_return_none k' hcont =>
          exact ⟨_, hpref, .osm_return_none k'
            (by simpa [call_cont] using hcont)⟩
      | osm_return_some arg value k' hcont heval =>
          exact ⟨_, hpref, .osm_return_some arg value k'
            (by simpa [call_cont] using hcont) heval⟩
  | eval_funcall_internal m f args t e le₁ le₂ m₁ m₂ out result m₃
      hentry hbody hresult hfree ihbody k hcall =>
      obtain ⟨state, hsteps, hmatch⟩ := ihbody f k
      have henter := Smallstep.star_one (step_fe function_entry)
        (.step_internal_function f args k m e le₁ m₁ hentry)
      have hfinish : Smallstep.Star (step_fe function_entry) ge state E0
          (.Returnstate result k m₃) := by
        cases hmatch with
        | osm_normal =>
            cases hty : f.fn_return <;>
              simp [outcome_result_value, hty] at hresult
            subst result
            exact Smallstep.star_one (step_fe function_entry)
              (.step_skip_call f k e le₂ m₂ m₃ hcall hfree)
        | osm_break => simp [outcome_result_value] at hresult
        | osm_continue => simp [outcome_result_value] at hresult
        | osm_return_none k' hcont =>
            cases hty : f.fn_return <;>
              simp [outcome_result_value, hty] at hresult
            subst result
            have hk : call_cont k' = k :=
              hcont.trans (is_call_cont_call_cont k hcall)
            rw [← hk]
            exact Smallstep.star_one (step_fe function_entry)
              (.step_return_0 f k' e le₂ m₂ m₃ hfree)
        | osm_return_some arg value k' hcont heval =>
            rcases hresult with ⟨_, hcast⟩
            have hk : call_cont k' = k :=
              hcont.trans (is_call_cont_call_cont k hcall)
            rw [← hk]
            exact Smallstep.star_one (step_fe function_entry)
              (.step_return_1 f arg k' e le₂ m₂ value result m₃
                heval hcast hfree)
      exact Smallstep.star_trans (step_fe function_entry) (t := t) henter
        (Smallstep.star_trans (step_fe function_entry) (t := t)
          hsteps hfinish (E0_right t).symm) (E0_left t).symm
  | eval_funcall_external m ef argTys resultTy cc args t result m' hext k _ =>
      exact Smallstep.star_one (step_fe function_entry)
        (.step_external_function ef argTys resultTy cc args k m result t m' hext)

private theorem eval_funcall_steps_core [ExternalCalls]
    {function_entry : FunctionEntry} {ge : Clight.genv}
    {m : Mem} {fd : Clight.fundef} {args : List Val} {t : Trace}
    {m' : Mem} {result : Val}
    (h : eval_funcall function_entry ge m fd args t m' result) :
    ∀ k, is_call_cont k →
      Smallstep.Star (step_fe function_entry) ge
        (.Callstate fd args k m) t (.Returnstate result k m') := by
  cases h with
  | eval_funcall_internal m f args t e le₁ le₂ m₁ m₂ out result m₃
      hentry hbody hresult hfree =>
      intro k hcall
      obtain ⟨state, hsteps, hmatch⟩ := exec_stmt_steps_core hbody f k
      have henter := Smallstep.star_one (step_fe function_entry)
        (.step_internal_function f args k m e le₁ m₁ hentry)
      have hfinish : Smallstep.Star (step_fe function_entry) ge state E0
          (.Returnstate result k m') := by
        cases hmatch with
        | osm_normal =>
            cases hty : f.fn_return <;>
              simp [outcome_result_value, hty] at hresult
            subst result
            exact Smallstep.star_one (step_fe function_entry)
              (.step_skip_call f k e le₂ m₂ m' hcall hfree)
        | osm_break => simp [outcome_result_value] at hresult
        | osm_continue => simp [outcome_result_value] at hresult
        | osm_return_none k' hcont =>
            cases hty : f.fn_return <;>
              simp [outcome_result_value, hty] at hresult
            subst result
            have hk : call_cont k' = k :=
              hcont.trans (is_call_cont_call_cont k hcall)
            rw [← hk]
            exact Smallstep.star_one (step_fe function_entry)
              (.step_return_0 f k' e le₂ m₂ m' hfree)
        | osm_return_some arg value k' hcont heval =>
            rcases hresult with ⟨_, hcast⟩
            have hk : call_cont k' = k :=
              hcont.trans (is_call_cont_call_cont k hcall)
            rw [← hk]
            exact Smallstep.star_one (step_fe function_entry)
              (.step_return_1 f arg k' e le₂ m₂ value result m'
                heval hcast hfree)
      exact Smallstep.star_trans (step_fe function_entry) (t := t) henter
        (Smallstep.star_trans (step_fe function_entry) (t := t)
          hsteps hfinish (E0_right t).symm) (E0_left t).symm
  | eval_funcall_external m ef argTys resultTy cc args t result m' hext =>
      intro k _
      exact Smallstep.star_one (step_fe function_entry)
        (.step_external_function ef argTys resultTy cc args k m result t m' hext)

theorem exec_stmt_eval_funcall_steps [ExternalCalls]
    (function_entry : FunctionEntry) (ge : Clight.genv) :
    (∀ e le m stmt t le' m' out,
      exec_stmt function_entry ge e le m stmt t le' m' out →
      ∀ f k, ∃ state,
        Smallstep.Star (step_fe function_entry) ge
          (.State f stmt k e le m) t state ∧
        outcome_state_match ge e le' m' f k out state) ∧
    (∀ m fd args t m' result,
      eval_funcall function_entry ge m fd args t m' result →
      ∀ k, is_call_cont k →
        Smallstep.Star (step_fe function_entry) ge
          (.Callstate fd args k m) t (.Returnstate result k m')) := by
  constructor
  · intro e le m stmt t le' m' out h
    exact exec_stmt_steps_core h
  · intro m fd args t m' result h
    exact eval_funcall_steps_core h

theorem exec_stmt_steps [ExternalCalls]
    {function_entry : FunctionEntry} {ge : Clight.genv}
    {e : Clight.env} {le : Clight.temp_env} {m : Mem}
    {stmt : Clight.statement} {t : Trace} {le' : Clight.temp_env}
    {m' : Mem} {out : outcome}
    (h : exec_stmt function_entry ge e le m stmt t le' m' out) :
    ∀ f k, ∃ state,
      Smallstep.Star (step_fe function_entry) ge
        (.State f stmt k e le m) t state ∧
      outcome_state_match ge e le' m' f k out state :=
  exec_stmt_steps_core h

theorem eval_funcall_steps [ExternalCalls]
    {function_entry : FunctionEntry} {ge : Clight.genv}
    {m : Mem} {fd : Clight.fundef} {args : List Val} {t : Trace}
    {m' : Mem} {result : Val}
    (h : eval_funcall function_entry ge m fd args t m' result) :
    ∀ k, is_call_cont k →
      Smallstep.Star (step_fe function_entry) ge
        (.Callstate fd args k m) t (.Returnstate result k m') :=
  eval_funcall_steps_core h

def order (_ _ : Unit) : Prop := False

private theorem evalinf_funcall_forever_plus [ExternalCalls]
    {function_entry : FunctionEntry} {ge : Clight.genv}
    {m : Mem} {fd : Clight.fundef} {args : List Val} {T : TraceInf}
    (k : Clight.cont) (h : evalinf_funcall function_entry ge m fd args T) :
    Smallstep.ForeverPlus (step_fe function_entry) ge
      (.Callstate fd args k m) T := by
  let pred : Clight.state → TraceInf → Prop := fun state T =>
    (∃ m fd args k, state = .Callstate fd args k m ∧
      evalinf_funcall function_entry ge m fd args T) ∨
    (∃ f e le m stmt k, state = .State f stmt k e le m ∧
      execinf_stmt function_entry ge e le m stmt T)
  apply Smallstep.ForeverPlus.coinduct (step_fe function_entry) ge pred
  · intro state T hpred
    rcases hpred with
      ⟨m, fd, args, k, rfl, hfun⟩ |
      ⟨f, e, le, m, stmt, k, rfl, hstmt⟩
    · cases hfun with
      | evalinf_funcall_internal m f args T e m₁ le hentry hbody =>
          refine ⟨.State f f.fn_body k e le m₁, E0, T,
            Smallstep.plus_one (step_fe function_entry) ?_, ?_, ?_⟩
          · exact .step_internal_function f args k m e le m₁ hentry
          · exact Or.inr ⟨f, e, le, m₁, f.fn_body, k, rfl, hbody⟩
          · exact (E0_left_inf T).symm
    · cases hstmt with
      | execinf_Scall e le m dst fn args vf argTys resultTy cc vargs fd T
          hclass hfn hargs hfind htype hcall =>
          refine ⟨.Callstate fd vargs (.Kcall dst f e le k) m,
            E0, T, Smallstep.plus_one (step_fe function_entry) ?_, ?_, ?_⟩
          · exact .step_call f dst fn args k e le m argTys resultTy cc
              vf vargs fd hclass hfn hargs hfind htype
          · exact Or.inl ⟨m, fd, vargs, .Kcall dst f e le k, rfl, hcall⟩
          · exact (E0_left_inf T).symm
      | execinf_Sseq_1 e le m first second T hfirst =>
          refine ⟨.State f first (.Kseq second k) e le m,
            E0, T, Smallstep.plus_one (step_fe function_entry) ?_, ?_, ?_⟩
          · exact .step_seq f first second k e le m
          · exact Or.inr ⟨f, e, le, m, first, .Kseq second k, rfl, hfirst⟩
          · exact (E0_left_inf T).symm
      | execinf_Sseq_2 e le m first second t le' m' T hfirst hsecond =>
          obtain ⟨state₁, hsteps, hmatch⟩ :=
            exec_stmt_steps hfirst f (.Kseq second k)
          cases hmatch
          have hprefix : Smallstep.Star (step_fe function_entry) ge
              (.State f (.Ssequence first second) k e le m) t
              (.State f .Sskip (.Kseq second k) e le' m') :=
            Smallstep.star_trans (step_fe function_entry) (t := t)
              (Smallstep.star_one (step_fe function_entry)
                (.step_seq f first second k e le m))
              hsteps (E0_left t).symm
          have hplus : Smallstep.Plus (step_fe function_entry) ge
              (.State f (.Ssequence first second) k e le m) t
              (.State f second k e le' m') :=
            Smallstep.plus_right (step_fe function_entry) hprefix
              (.step_skip_seq f second k e le' m') (E0_right t).symm
          exact ⟨.State f second k e le' m', t, T, hplus,
            Or.inr ⟨f, e, le', m', second, k, rfl, hsecond⟩, rfl⟩
      | execinf_Sifthenelse e le m cond ifso ifnot value branch T
          heval hbool hexec =>
          refine ⟨.State f (if branch then ifso else ifnot) k e le m,
            E0, T, Smallstep.plus_one (step_fe function_entry) ?_, ?_, ?_⟩
          · exact .step_ifthenelse f cond ifso ifnot k e le m value branch
              heval hbool
          · exact Or.inr ⟨f, e, le, m, if branch then ifso else ifnot,
              k, rfl, hexec⟩
          · exact (E0_left_inf T).symm
      | execinf_Sloop_body1 e le m body iter T hbody =>
          refine ⟨.State f body (.Kloop1 body iter k) e le m,
            E0, T, Smallstep.plus_one (step_fe function_entry) ?_, ?_, ?_⟩
          · exact .step_loop f body iter k e le m
          · exact Or.inr ⟨f, e, le, m, body, .Kloop1 body iter k,
              rfl, hbody⟩
          · exact (E0_left_inf T).symm
      | execinf_Sloop_body2 e le m body iter t le' m' out T
          hbody hout hiter =>
          obtain ⟨state₁, hsteps, hmatch⟩ :=
            exec_stmt_steps hbody f (.Kloop1 body iter k)
          have hstart := Smallstep.star_one (step_fe function_entry)
            (.step_loop (ge := ge) f body iter k e le m)
          have htoIter : Smallstep.Plus (step_fe function_entry) ge
              (.State f (.Sloop body iter) k e le m) t
              (.State f iter (.Kloop2 body iter k) e le' m') := by
            cases hout with
            | Out_normal_or_continue_N =>
                cases hmatch
                have hprefix := Smallstep.star_trans (step_fe function_entry)
                  (t := t) hstart hsteps (E0_left t).symm
                exact Smallstep.plus_right (step_fe function_entry) hprefix
                  (.step_skip_or_continue_loop1 f body iter k e le' m'
                    .Sskip (Or.inl rfl)) (E0_right t).symm
            | Out_normal_or_continue_C =>
                cases hmatch
                have hprefix := Smallstep.star_trans (step_fe function_entry)
                  (t := t) hstart hsteps (E0_left t).symm
                exact Smallstep.plus_right (step_fe function_entry) hprefix
                  (.step_skip_or_continue_loop1 f body iter k e le' m'
                    .Scontinue (Or.inr rfl)) (E0_right t).symm
          exact ⟨.State f iter (.Kloop2 body iter k) e le' m',
            t, T, htoIter,
            Or.inr ⟨f, e, le', m', iter, .Kloop2 body iter k, rfl, hiter⟩,
            rfl⟩
      | execinf_Sloop_loop e le m body iter t₁ le₁ m₁ out t₂ le₂ m₂ T
          hbody hout hiter hloop =>
          obtain ⟨state₁, hsteps₁, hmatch₁⟩ :=
            exec_stmt_steps hbody f (.Kloop1 body iter k)
          obtain ⟨_, hsteps₂, hmatch₂⟩ :=
            exec_stmt_steps hiter f (.Kloop2 body iter k)
          cases hmatch₂
          have hbodyNext : Smallstep.Star (step_fe function_entry) ge state₁ E0
              (.State f iter (.Kloop2 body iter k) e le₁ m₁) := by
            cases hout with
            | Out_normal_or_continue_N =>
                cases hmatch₁
                exact Smallstep.star_one (step_fe function_entry)
                  (.step_skip_or_continue_loop1 f body iter k e le₁ m₁
                    .Sskip (Or.inl rfl))
            | Out_normal_or_continue_C =>
                cases hmatch₁
                exact Smallstep.star_one (step_fe function_entry)
                  (.step_skip_or_continue_loop1 f body iter k e le₁ m₁
                    .Scontinue (Or.inr rfl))
          have hiterNext := Smallstep.star_one (step_fe function_entry)
            (.step_skip_loop2 (ge := ge) f body iter k e le₂ m₂)
          have hplus : Smallstep.Plus (step_fe function_entry) ge
              (.State f (.Sloop body iter) k e le m) (t₁ ** t₂)
              (.State f (.Sloop body iter) k e le₂ m₂) :=
            .left (.step_loop f body iter k e le m)
              (Smallstep.star_trans (step_fe function_entry)
                (t := t₁ ** t₂) hsteps₁
                (Smallstep.star_trans (step_fe function_entry)
                  (t := t₂) hbodyNext
                  (Smallstep.star_trans (step_fe function_entry) (t := t₂)
                    hsteps₂ hiterNext (E0_right t₂).symm)
                  (E0_left t₂).symm) rfl)
              (E0_left (t₁ ** t₂)).symm
          exact ⟨.State f (.Sloop body iter) k e le₂ m₂,
            t₁ ** t₂, T, hplus,
            Or.inr ⟨f, e, le₂, m₂, .Sloop body iter, k, rfl, hloop⟩,
            (Eappinf_assoc t₁ t₂ T).symm⟩
      | execinf_Sswitch e le m arg T value key cases heval harg hexec =>
          refine ⟨.State f (seq_of_labeled_statement (select_switch key cases))
              (.Kswitch k) e le m,
            E0, T, Smallstep.plus_one (step_fe function_entry) ?_, ?_, ?_⟩
          · exact .step_switch f arg cases k e le m value key heval harg
          · exact Or.inr ⟨f, e, le, m,
              seq_of_labeled_statement (select_switch key cases),
              .Kswitch k, rfl, hexec⟩
          · exact (E0_left_inf T).symm
  · exact Or.inl ⟨m, fd, args, k, rfl, h⟩

private theorem evalinf_funcall_forever_plain [ExternalCalls]
    {function_entry : FunctionEntry} {ge : Clight.genv}
    {m : Mem} {fd : Clight.fundef} {args : List Val} {T : TraceInf}
    (h : evalinf_funcall function_entry ge m fd args T) (k : Clight.cont) :
    Smallstep.Forever (step_fe function_entry) ge
      (.Callstate fd args k m) T :=
  Smallstep.forever_plus_forever (step_fe function_entry)
    (evalinf_funcall_forever_plus k h)

private theorem forever_plus_forever_N {G S : Type}
    (step : G → S → Trace → S → Prop) (ge : G)
    {state : S} {T : TraceInf}
    (h : Smallstep.ForeverPlus step ge state T) :
    Smallstep.ForeverN step order ge () state T := by
  apply Smallstep.ForeverN.coinduct step order ge
    (fun _ state T => Smallstep.ForeverPlus step ge state T)
  · intro _ state T hplus
    cases hplus with
    | intro hsegment hnext htrace =>
        exact Or.inr ⟨_, _, (), _, hsegment, hnext, htrace⟩
  · exact h

theorem evalinf_funcall_forever [ExternalCalls]
    {function_entry : FunctionEntry} {ge : Clight.genv}
    {m : Mem} {fd : Clight.fundef} {args : List Val} {T : TraceInf}
    (k : Clight.cont) (h : evalinf_funcall function_entry ge m fd args T) :
    Smallstep.ForeverN (step_fe function_entry) order ge ()
      (.Callstate fd args k m) T :=
  forever_plus_forever_N (step_fe function_entry) ge
    (evalinf_funcall_forever_plus k h)

private theorem star_to_semantics_fe [ExternalCalls]
    {function_entry : FunctionEntry} {ge : Clight.genv}
    {state₁ state₂ : Clight.state} {t : Trace}
    (h : Smallstep.Star (step_fe function_entry) ge state₁ t state₂) :
    Smallstep.Star (fun _ => step_fe function_entry ge) ge.genv_genv
      state₁ t state₂ := by
  induction h with
  | refl => exact .refl _
  | step hstep htail htrace ih => exact .step hstep ih htrace

private theorem forever_to_semantics_fe [ExternalCalls]
    {function_entry : FunctionEntry} {ge : Clight.genv}
    {state : Clight.state} {T : TraceInf}
    (h : Smallstep.Forever (step_fe function_entry) ge state T) :
    Smallstep.Forever (fun _ => step_fe function_entry ge) ge.genv_genv
      state T := by
  apply Smallstep.Forever.coinduct
    (fun _ => step_fe function_entry ge) ge.genv_genv
    (Smallstep.Forever (step_fe function_entry) ge)
  · intro state T hforever
    cases hforever with
    | intro hstep hnext => exact ⟨_, _, _, hstep, hnext, rfl⟩
  · exact h

theorem bigstep_semantics_sound [ExternalCalls]
    (function_entry : FunctionEntry) (p : Clight.program) :
    BigstepSound (bigstep_semantics function_entry p)
      (semantics_fe function_entry p) := by
  constructor
  · intro t result hterm
    change bigstep_program_terminates function_entry p t result at hterm
    change ∃ state₁ state₂ : Clight.state,
      initial_state p state₁ ∧
      Smallstep.Star (fun _ => step_fe function_entry (globalenv p))
        (globalenv p).genv_genv
        state₁ t state₂ ∧
      final_state state₂ result
    cases hterm with
    | bigstep_program_terminates_intro block fd m₀ m₁ t result
        hmem hsymbol hfun htype heval =>
        refine ⟨.Callstate fd [] .Kstop m₀,
          .Returnstate (.Vint result) .Kstop m₁, ?_, ?_, ?_⟩
        · exact .initial_state_intro block fd m₀ hmem hsymbol hfun htype
        · exact star_to_semantics_fe
            (eval_funcall_steps heval .Kstop (by trivial))
        · exact .final_state_intro result m₁
  · intro T hdiv
    change bigstep_program_diverges function_entry p T at hdiv
    change ∃ state₁ : Clight.state,
      initial_state p state₁ ∧
      Smallstep.Forever (fun _ => step_fe function_entry (globalenv p))
        (globalenv p).genv_genv state₁ T
    cases hdiv with
    | bigstep_program_diverges_intro block fd m₀ T
        hmem hsymbol hfun htype heval =>
        refine ⟨.Callstate fd [] .Kstop m₀, ?_, ?_⟩
        · exact .initial_state_intro block fd m₀ hmem hsymbol hfun htype
        · exact forever_to_semantics_fe
            (evalinf_funcall_forever_plain heval .Kstop)

namespace Clight1

abbrev exec_stmt [ExternalCalls] :=
  ClightBigstep.exec_stmt Clight.function_entry1
abbrev eval_funcall [ExternalCalls] :=
  ClightBigstep.eval_funcall Clight.function_entry1
abbrev bigstep_program_terminates [ExternalCalls] :=
  ClightBigstep.bigstep_program_terminates Clight.function_entry1
abbrev execinf_stmt [ExternalCalls] :=
  ClightBigstep.execinf_stmt Clight.function_entry1
abbrev evalinf_funcall [ExternalCalls] :=
  ClightBigstep.evalinf_funcall Clight.function_entry1
abbrev bigstep_program_diverges [ExternalCalls] :=
  ClightBigstep.bigstep_program_diverges Clight.function_entry1
def bigstep_semantics [ExternalCalls] (p : Clight.program) : BigstepSemantics :=
  ClightBigstep.bigstep_semantics Clight.function_entry1 p

theorem bigstep_semantics_sound [ExternalCalls] (p : Clight.program) :
    BigstepSound (bigstep_semantics p) (Clight.semantics1 p) :=
  ClightBigstep.bigstep_semantics_sound Clight.function_entry1 p

end Clight1

namespace Clight2

abbrev exec_stmt [ExternalCalls] :=
  ClightBigstep.exec_stmt Clight.function_entry2
abbrev eval_funcall [ExternalCalls] :=
  ClightBigstep.eval_funcall Clight.function_entry2
abbrev bigstep_program_terminates [ExternalCalls] :=
  ClightBigstep.bigstep_program_terminates Clight.function_entry2
abbrev execinf_stmt [ExternalCalls] :=
  ClightBigstep.execinf_stmt Clight.function_entry2
abbrev evalinf_funcall [ExternalCalls] :=
  ClightBigstep.evalinf_funcall Clight.function_entry2
abbrev bigstep_program_diverges [ExternalCalls] :=
  ClightBigstep.bigstep_program_diverges Clight.function_entry2
def bigstep_semantics [ExternalCalls] (p : Clight.program) : BigstepSemantics :=
  ClightBigstep.bigstep_semantics Clight.function_entry2 p

theorem bigstep_semantics_sound [ExternalCalls] (p : Clight.program) :
    BigstepSound (bigstep_semantics p) (Clight.semantics2 p) :=
  ClightBigstep.bigstep_semantics_sound Clight.function_entry2 p

end Clight2

end ClightBigstep
end LCC
