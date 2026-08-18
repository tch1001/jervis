/-
  LCC — Lean C Compiler
  Port of CompCert `common/Determinism.v`.
-/
import LCC.Common.Behaviors

namespace LCC

open Smallstep

/-! ## Deterministic external worlds -/

/-- A completed external-world interaction, used to index the continuation
    of an extensional deterministic world. -/
inductive WorldAction : Type where
  | syscall (name : String) (args : List Eventval) (result : Eventval)
  | vload (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs) (result : Eventval)
  | vstore (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs) (value : Eventval)

/-- `Determinism.world`.  CompCert presents worlds as a coinductive type.
    Lean's coinductive declarations are proposition-valued, so a world is
    represented extensionally by deterministic response functions indexed by
    the finite history already performed. -/
structure World : Type where
  io : List WorldAction → String → List Eventval → Option Eventval
  vload : List WorldAction → MemoryChunk → Ident → Ptrofs → Option Eventval
  vstore : List WorldAction → MemoryChunk → Ident → Ptrofs → Eventval →
    Option Unit
  history : List WorldAction

private def World.after (w : World) (action : WorldAction) : World where
  io := w.io
  vload := w.vload
  vstore := w.vstore
  history := action :: w.history

/-- `Determinism.nextworld_io`. -/
def nextworld_io (w : World) (evname : String) (evargs : List Eventval) :
    Option (Eventval × World) :=
  match w.io w.history evname evargs with
  | none => none
  | some res => some (res, w.after (.syscall evname evargs res))

/-- `Determinism.nextworld_vload`. -/
def nextworld_vload (w : World) (chunk : MemoryChunk) (id : Ident)
    (ofs : Ptrofs) : Option (Eventval × World) :=
  match w.vload w.history chunk id ofs with
  | none => none
  | some res => some (res, w.after (.vload chunk id ofs res))

/-- `Determinism.nextworld_vstore`. -/
def nextworld_vstore (w : World) (chunk : MemoryChunk) (id : Ident)
    (ofs : Ptrofs) (v : Eventval) : Option World :=
  match w.vstore w.history chunk id ofs v with
  | none => none
  | some _ => some (w.after (.vstore chunk id ofs v))

/-- `Determinism.possible_event`. -/
inductive PossibleEvent : World → Event → World → Prop where
  | possible_event_syscall (w₁ : World) (evname : String)
      (evargs : List Eventval) (evres : Eventval) (w₂ : World) :
      nextworld_io w₁ evname evargs = some (evres, w₂) →
      PossibleEvent w₁ (.Event_syscall evname evargs evres) w₂
  | possible_event_vload (w₁ : World) (chunk : MemoryChunk) (id : Ident)
      (ofs : Ptrofs) (evres : Eventval) (w₂ : World) :
      nextworld_vload w₁ chunk id ofs = some (evres, w₂) →
      PossibleEvent w₁ (.Event_vload chunk id ofs evres) w₂
  | possible_event_vstore (w₁ : World) (chunk : MemoryChunk) (id : Ident)
      (ofs : Ptrofs) (evarg : Eventval) (w₂ : World) :
      nextworld_vstore w₁ chunk id ofs evarg = some w₂ →
      PossibleEvent w₁ (.Event_vstore chunk id ofs evarg) w₂
  | possible_event_annot (w₁ : World) (text : String) (args : List Eventval) :
      PossibleEvent w₁ (.Event_annot text args) w₁

/-- `Determinism.possible_trace`. -/
inductive PossibleTrace : World → Trace → World → Prop where
  | possible_trace_nil (w : World) : PossibleTrace w E0 w
  | possible_trace_cons {w₁ w₂ w₃ : World} {ev : Event} {t : Trace} :
      PossibleEvent w₁ ev w₂ → PossibleTrace w₂ t w₃ →
      PossibleTrace w₁ (ev :: t) w₃

/-- `Determinism.possible_trace_app`. -/
theorem possible_trace_app {w₀ w₁ w₂ : World} {t₁ t₂ : Trace}
    (h₁ : PossibleTrace w₀ t₁ w₁) (h₂ : PossibleTrace w₁ t₂ w₂) :
    PossibleTrace w₀ (t₁ ** t₂) w₂ := by
  induction h₁ with
  | possible_trace_nil => exact h₂
  | possible_trace_cons hev _ ih =>
    exact .possible_trace_cons hev (ih h₂)

/-- `Determinism.possible_trace_app_inv`. -/
theorem possible_trace_app_inv {w₀ w₂ : World} {t₁ t₂ : Trace}
    (h : PossibleTrace w₀ (t₁ ** t₂) w₂) :
    ∃ w₁, PossibleTrace w₀ t₁ w₁ ∧ PossibleTrace w₁ t₂ w₂ := by
  induction t₁ generalizing w₀ with
  | nil => exact ⟨w₀, .possible_trace_nil w₀, h⟩
  | cons ev t ih =>
    cases h with
    | possible_trace_cons hev htail =>
      rcases ih htail with ⟨w₁, hleft, hright⟩
      exact ⟨w₁, .possible_trace_cons hev hleft, hright⟩

/-- A fixed world has at most one successor for a fixed event. -/
theorem possible_event_deterministic {w w₁ w₂ : World} {ev : Event}
    (h₁ : PossibleEvent w ev w₁) (h₂ : PossibleEvent w ev w₂) :
    w₁ = w₂ := by
  cases h₁ <;> cases h₂
  · rename_i hio₁ hio₂
    exact congrArg Prod.snd (Option.some.inj (hio₁.symm.trans hio₂))
  · rename_i hv₁ hv₂
    exact congrArg Prod.snd (Option.some.inj (hv₁.symm.trans hv₂))
  · rename_i hs₁ hs₂
    exact Option.some.inj (hs₁.symm.trans hs₂)
  · rfl

/-- `Determinism.match_possible_traces`. -/
theorem match_possible_traces {ge : Senv.T} {t₁ t₂ : Trace}
    {w₀ w₁ w₂ : World} (hm : MatchTraces ge t₁ t₂)
    (hp₁ : PossibleTrace w₀ t₁ w₁)
    (hp₂ : PossibleTrace w₀ t₂ w₂) :
    t₁ = t₂ ∧ w₁ = w₂ := by
  cases hm with
  | match_traces_E0 =>
    cases hp₁
    cases hp₂
    exact ⟨rfl, rfl⟩
  | match_traces_syscall name args res₁ res₂ _ _ _ =>
    cases hp₁ with
    | possible_trace_cons hev₁ htail₁ =>
      cases hp₂ with
      | possible_trace_cons hev₂ htail₂ =>
        cases hev₁ with
        | possible_event_syscall _ _ _ _ hio₁ =>
          cases hev₂ with
          | possible_event_syscall _ _ _ _ hio₂ =>
            have hpairs := Option.some.inj (hio₁.symm.trans hio₂)
            cases hpairs
            cases htail₁
            cases htail₂
            exact ⟨rfl, rfl⟩
  | match_traces_vload chunk id ofs res₁ res₂ _ _ _ =>
    cases hp₁ with
    | possible_trace_cons hev₁ htail₁ =>
      cases hp₂ with
      | possible_trace_cons hev₂ htail₂ =>
        cases hev₁ with
        | possible_event_vload _ _ _ _ _ hv₁ =>
          cases hev₂ with
          | possible_event_vload _ _ _ _ _ hv₂ =>
            have hpairs := Option.some.inj (hv₁.symm.trans hv₂)
            cases hpairs
            cases htail₁
            cases htail₂
            exact ⟨rfl, rfl⟩
  | match_traces_vstore chunk id ofs arg =>
    cases hp₁ with
    | possible_trace_cons hev₁ htail₁ =>
      cases hp₂ with
      | possible_trace_cons hev₂ htail₂ =>
        cases hev₁ with
        | possible_event_vstore _ _ _ _ _ hs₁ =>
          cases hev₂ with
          | possible_event_vstore _ _ _ _ _ hs₂ =>
            have hw := Option.some.inj (hs₁.symm.trans hs₂)
            cases hw
            cases htail₁
            cases htail₂
            exact ⟨rfl, rfl⟩
  | match_traces_annot text args =>
    cases hp₁ with
    | possible_trace_cons hev₁ htail₁ =>
      cases hp₂ with
      | possible_trace_cons hev₂ htail₂ =>
        cases hev₁
        cases hev₂
        cases htail₁
        cases htail₂
        exact ⟨rfl, rfl⟩

/-- `Determinism.possible_traceinf`. -/
coinductive PossibleTraceInf : World → TraceInf → Prop where
  | possible_traceinf_cons {w₁ w₂ : World} {ev : Event} {T : TraceInf} :
      PossibleEvent w₁ ev w₂ → PossibleTraceInf w₂ T →
      PossibleTraceInf w₁ (Econsinf ev T)

/-- `Determinism.possible_traceinf_app`. -/
theorem possible_traceinf_app {w₀ w₁ : World} {t : Trace} {T : TraceInf}
    (htrace : PossibleTrace w₀ t w₁) (hinf : PossibleTraceInf w₁ T) :
    PossibleTraceInf w₀ (t *** T) := by
  induction htrace with
  | possible_trace_nil => exact hinf
  | possible_trace_cons hev _ ih =>
    exact .possible_traceinf_cons hev (ih hinf)

/-- Expose the first world transition of an event-consed infinite trace. -/
theorem possible_traceinf_cons_inv {w₀ : World} {ev : Event} {T : TraceInf}
    (h : PossibleTraceInf w₀ (Econsinf ev T)) :
    ∃ w₁, PossibleEvent w₀ ev w₁ ∧ PossibleTraceInf w₁ T := by
  generalize heq : Econsinf ev T = U at h
  cases h with
  | @possible_traceinf_cons _ w₂ ev' T' hev htail =>
    have heqev : ev = ev' := congrFun heq 0
    have heqtail : T = T' := by
      funext n
      exact congrFun heq (n + 1)
    subst ev
    subst T
    exact ⟨_, hev, htail⟩

/-- `Determinism.possible_traceinf_app_inv`. -/
theorem possible_traceinf_app_inv {w₀ : World} {t : Trace} {T : TraceInf}
    (h : PossibleTraceInf w₀ (t *** T)) :
    ∃ w₁, PossibleTrace w₀ t w₁ ∧ PossibleTraceInf w₁ T := by
  induction t generalizing w₀ with
  | nil => exact ⟨w₀, .possible_trace_nil w₀, h⟩
  | cons ev t ih =>
    rcases possible_traceinf_cons_inv h with ⟨w', hev, htail⟩
    rcases ih htail with ⟨w₁, hleft, hright⟩
    exact ⟨w₁, .possible_trace_cons hev hleft, hright⟩

/-- `Determinism.possible_behavior`. -/
def possible_behavior (w : World) : ProgramBehavior → Prop
  | .Terminates t _ | .Diverges t | .GoesWrong t => ∃ w', PossibleTrace w t w'
  | .Reacts T => PossibleTraceInf w T

/-- `Determinism.possible_traceinf'`: possibility presented in nonempty
    finite chunks. -/
coinductive PossibleTraceInf' : World → TraceInf → Prop where
  | possible_traceinf'_app {w₁ w₂ : World} {t : Trace} {T : TraceInf} :
      PossibleTrace w₁ t w₂ → t ≠ E0 → PossibleTraceInf' w₂ T →
      PossibleTraceInf' w₁ (t *** T)

/-- `Determinism.possible_traceinf'_traceinf`. -/
theorem possible_traceinf'_traceinf {w : World} {T : TraceInf}
    (h : PossibleTraceInf' w T) : PossibleTraceInf w T := by
  apply PossibleTraceInf.coinduct
    (fun w T => PossibleTraceInf' w T)
  · intro w T hchunk
    cases hchunk with
    | possible_traceinf'_app htrace hne htail =>
      rename_i w' t T'
      cases t with
      | nil => exact False.elim (hne rfl)
      | cons ev t =>
        cases htrace with
        | possible_trace_cons hev hrest =>
          refine ⟨_, ev, t *** T', hev, ?_, rfl⟩
          cases t with
          | nil =>
            cases hrest
            exact htail
          | cons ev' t' =>
            exact .possible_traceinf'_app hrest (by simp [E0]) htail
  · exact h

/-! ## Deterministic semantics -/

/-- `Determinism.sem_deterministic`. -/
structure SemDeterministic (L : Semantics) : Prop where
  det_step : ∀ s₀ t₁ s₁ t₂ s₂,
    L.Step s₀ t₁ s₁ → L.Step s₀ t₂ s₂ → s₁ = s₂ ∧ t₁ = t₂
  det_initial_state : ∀ s₁ s₂,
    L.initial_state s₁ → L.initial_state s₂ → s₁ = s₂
  det_final_state : ∀ s r₁ r₂,
    L.final_state s r₁ → L.final_state s r₂ → r₁ = r₂
  det_final_nostep : ∀ s r,
    L.final_state s r → Smallstep.nostep L.step L.globalenv s

section DeterministicSemantics

variable {L : Semantics} (DET : SemDeterministic L)

include DET

/-- `Determinism.star_step_diamond`. -/
theorem star_step_diamond {s₀ s₁ s₂ : L.State} {t₁ t₂ : Trace}
    (h₁ : L.Star s₀ t₁ s₁) (h₂ : L.Star s₀ t₂ s₂) :
    ∃ t, (L.Star s₁ t s₂ ∧ t₂ = t₁ ** t) ∨
      (L.Star s₂ t s₁ ∧ t₁ = t₂ ** t) := by
  induction h₁ generalizing t₂ s₂ with
  | refl => exact ⟨t₂, Or.inl ⟨h₂, rfl⟩⟩
  | @step s₀ s₀' s₁ ta tb tall hs htail ht ih =>
    subst tall
    cases h₂ with
    | refl =>
      exact ⟨ta ** tb, Or.inr ⟨.step hs htail rfl, rfl⟩⟩
    | @step _ s₀'' s₂ tc td tall' hs' htail' ht' =>
      subst t₂
      rcases DET.det_step s₀ ta s₀' tc s₀'' hs hs' with ⟨hstate, htrace⟩
      subst s₀''
      subst tc
      rcases ih htail' with ⟨t, hleft | hright⟩
      · refine ⟨t, Or.inl ⟨hleft.1, ?_⟩⟩
        rw [hleft.2]
        exact (Eapp_assoc ta tb t).symm
      · refine ⟨t, Or.inr ⟨hright.1, ?_⟩⟩
        rw [hright.2]
        exact (Eapp_assoc ta td t).symm

/-- `Determinism.star_step_triangle`. -/
theorem star_step_triangle {s₀ s₁ s₂ : L.State} {t₁ t₂ : Trace}
    (h₁ : L.Star s₀ t₁ s₁) (h₂ : L.Star s₀ t₂ s₂)
    (hnostep : Smallstep.nostep L.step L.globalenv s₂) :
    ∃ t, L.Star s₁ t s₂ ∧ t₂ = t₁ ** t := by
  rcases star_step_diamond DET h₁ h₂ with ⟨t, hforward | hback⟩
  · exact ⟨t, hforward⟩
  · rcases hback with ⟨hrun, heq⟩
    cases hrun with
    | refl =>
      refine ⟨E0, .refl _, ?_⟩
      simpa using heq.symm
    | step hs _ _ => exact False.elim (hnostep _ _ hs)

/-- `Determinism.steps_deterministic`. -/
theorem steps_deterministic {s₀ s₁ s₂ : L.State} {t₁ t₂ : Trace}
    (h₁ : L.Star s₀ t₁ s₁) (h₂ : L.Star s₀ t₂ s₂)
    (hn₁ : Smallstep.nostep L.step L.globalenv s₁)
    (hn₂ : Smallstep.nostep L.step L.globalenv s₂) :
    t₁ = t₂ ∧ s₁ = s₂ := by
  rcases star_step_triangle DET h₁ h₂ hn₂ with ⟨t, htail, heq⟩
  cases htail with
  | refl => exact ⟨by simpa using heq.symm, rfl⟩
  | step hs _ _ => exact False.elim (hn₁ _ _ hs)

/-- `Determinism.terminates_not_goes_wrong`. -/
theorem terminates_not_goes_wrong {s s₁ s₂ : L.State} {t₁ t₂ : Trace}
    {r : Int32} (hstar₁ : L.Star s t₁ s₁) (hfinal : L.final_state s₁ r)
    (hstar₂ : L.Star s t₂ s₂)
    (hnostep₂ : Smallstep.nostep L.step L.globalenv s₂)
    (hnotfinal₂ : ∀ r, ¬L.final_state s₂ r) : False := by
  have heq := steps_deterministic DET hstar₁ hstar₂
    (DET.det_final_nostep s₁ r hfinal) hnostep₂
  rw [heq.2] at hfinal
  exact hnotfinal₂ r hfinal

omit DET

private theorem forever_silent_step_inv {s : L.State}
    (h : L.ForeverSilent s) :
    ∃ s', L.Step s E0 s' ∧ L.ForeverSilent s' := by
  change Smallstep.ForeverSilent L.step L.globalenv s at h
  cases h with
  | intro hs htail => exact ⟨_, hs, htail⟩

private theorem forever_reactive_step_inv {s : L.State} {T : TraceInf}
    (h : L.ForeverReactive s T) :
    ∃ s' t T', L.Star s t s' ∧ t ≠ E0 ∧ L.ForeverReactive s' T' ∧
      T = t *** T' := by
  change Smallstep.ForeverReactive L.step L.globalenv s T at h
  cases h with
  | intro hstar hne htail => exact ⟨_, _, _, hstar, hne, htail, rfl⟩

include DET

/-- `Determinism.star_forever_silent_inv`. -/
theorem star_forever_silent_inv {s s' : L.State} {t : Trace}
    (hstar : L.Star s t s') (hforever : L.ForeverSilent s) :
    t = E0 ∧ L.ForeverSilent s' := by
  induction hstar with
  | refl => exact ⟨rfl, hforever⟩
  | @step s s₁ s' t₁ t₂ tall hs htail ht ih =>
    rcases forever_silent_step_inv hforever with ⟨s₁', hs', hforever'⟩
    rcases DET.det_step s t₁ s₁ E0 s₁' hs hs' with ⟨hstate, htrace⟩
    subst s₁'
    subst t₁
    rcases ih hforever' with ⟨ht₂, htailforever⟩
    subst t₂
    exact ⟨by simpa using ht, htailforever⟩

/-- `Determinism.star_final_not_forever_silent`. -/
theorem star_final_not_forever_silent {s s' : L.State} {t : Trace}
    (hstar : L.Star s t s') (hnostep : Smallstep.nostep L.step L.globalenv s')
    (hforever : L.ForeverSilent s) : False := by
  have htail := (star_forever_silent_inv DET hstar hforever).2
  rcases forever_silent_step_inv htail with ⟨s'', hs, _⟩
  exact hnostep E0 s'' hs

/-- `Determinism.star2_final_not_forever_silent`. -/
theorem star2_final_not_forever_silent {s s₁ s₂ : L.State}
    {t₁ t₂ : Trace} (hstar₁ : L.Star s t₁ s₁)
    (hnostep₁ : Smallstep.nostep L.step L.globalenv s₁)
    (hstar₂ : L.Star s t₂ s₂) (hforever₂ : L.ForeverSilent s₂) :
    False := by
  rcases star_step_triangle DET hstar₂ hstar₁ hnostep₁ with
    ⟨t, htail, _⟩
  exact star_final_not_forever_silent DET htail hnostep₁ hforever₂

/-- `Determinism.forever_silent_reactive_exclusive`. -/
theorem forever_silent_reactive_exclusive {s : L.State} {T : TraceInf}
    (hsilent : L.ForeverSilent s) (hreact : L.ForeverReactive s T) : False := by
  rcases forever_reactive_step_inv hreact with
    ⟨s', t, T', hstar, hne, _, _⟩
  exact hne (star_forever_silent_inv DET hstar hsilent).1

/-- `Determinism.star_forever_reactive_inv`. -/
theorem star_forever_reactive_inv {s s' : L.State} {t : Trace}
    (hstar : L.Star s t s') {T : TraceInf} (hreact : L.ForeverReactive s T) :
    ∃ T', L.ForeverReactive s' T' ∧ T = t *** T' := by
  induction hstar generalizing T with
  | refl => exact ⟨T, hreact, rfl⟩
  | @step s s₁ s' t₁ t₂ tall hs htail ht ih =>
    rcases forever_reactive_step_inv hreact with
      ⟨sx, tc, Tc, hchunk, hne, hreactTail, hT⟩
    rcases Smallstep.star_inv L.step hchunk with ⟨_, htzero⟩ | hplus
    · exact False.elim (hne htzero)
    · cases hplus with
      | left hs' hrest htc =>
        rcases DET.det_step s t₁ s₁ _ _ hs hs' with ⟨hstate, htrace⟩
        subst hstate
        have hreact₁ : L.ForeverReactive s₁ (_ *** Tc) :=
          Smallstep.star_forever_reactive L.step hrest hreactTail
        rcases ih hreact₁ with ⟨T', hreact', htailEq⟩
        refine ⟨T', hreact', ?_⟩
        calc
          T = tc *** Tc := hT
          _ = (_ ** _) *** Tc := by rw [htc]
          _ = _ *** (_ *** Tc) := Eappinf_assoc _ _ _
          _ = t₁ *** (t₂ *** T') := by rw [← htrace, htailEq]
          _ = (t₁ ** t₂) *** T' := (Eappinf_assoc _ _ _).symm
          _ = tall *** T' := by rw [ht]

/-- `Determinism.star_final_not_forever_reactive`. -/
theorem star_final_not_forever_reactive {s s' : L.State} {t : Trace}
    (hstar : L.Star s t s') (hnostep : Smallstep.nostep L.step L.globalenv s')
    {T : TraceInf} (hreact : L.ForeverReactive s T) : False := by
  rcases star_forever_reactive_inv DET hstar hreact with ⟨T', hreact', _⟩
  rcases forever_reactive_step_inv hreact' with
    ⟨s'', t', T'', hchunk, hne, _, _⟩
  cases hchunk with
  | refl => exact hne rfl
  | step hs _ _ => exact hnostep _ _ hs

/-- `Determinism.forever_silent_reactive_exclusive2`. -/
theorem forever_silent_reactive_exclusive2 {s s' : L.State} {t : Trace}
    {T : TraceInf} (hstar : L.Star s t s') (hsilent : L.ForeverSilent s')
    (hreact : L.ForeverReactive s T) : False := by
  rcases star_forever_reactive_inv DET hstar hreact with ⟨T', hreact', _⟩
  exact forever_silent_reactive_exclusive DET hsilent hreact'

/-- `Determinism.forever_reactive_inv2`: align two nonempty finite prefixes
    of reactive executions from the same state. -/
theorem forever_reactive_inv2 {s s₁ s₂ : L.State} {t₁ t₂ : Trace}
    {T₁ T₂ : TraceInf} (hstar₁ : L.Star s t₁ s₁)
    (hstar₂ : L.Star s t₂ s₂) (hne₁ : t₁ ≠ E0) (hne₂ : t₂ ≠ E0)
    (hreact₁ : L.ForeverReactive s₁ T₁)
    (hreact₂ : L.ForeverReactive s₂ T₂) :
    ∃ s' t T₁' T₂', t ≠ E0 ∧
      L.ForeverReactive s' T₁' ∧ L.ForeverReactive s' T₂' ∧
      t₁ *** T₁ = t *** T₁' ∧ t₂ *** T₂ = t *** T₂' := by
  induction hstar₁ generalizing t₂ s₂ T₁ T₂ with
  | refl => exact False.elim (hne₁ rfl)
  | @step s sx s₁ ta tb tall hs htail ht ih =>
    cases hstar₂ with
    | refl => exact False.elim (hne₂ rfl)
    | @step _ sy s₂ tc td tall₂ hs₂ htail₂ ht₂ =>
      rcases DET.det_step s ta sx tc sy hs hs₂ with ⟨hstate, htrace⟩
      subst sy
      subst tc
      cases ta with
      | nil =>
        have hne₁' : tb ≠ E0 := by
          intro hz
          apply hne₁
          rw [ht, hz]
          rfl
        have hne₂' : td ≠ E0 := by
          intro hz
          apply hne₂
          rw [ht₂, hz]
          rfl
        rcases ih htail₂ hne₁' hne₂' hreact₁ hreact₂ with
          ⟨s', t, T₁', T₂', hne, hr₁, hr₂, heq₁, heq₂⟩
        refine ⟨s', t, T₁', T₂', hne, hr₁, hr₂, ?_, ?_⟩
        · simpa [Eapp, E0, ht] using heq₁
        · simpa [Eapp, E0, ht₂] using heq₂
      | cons ev tr =>
        refine ⟨sx, ev :: tr, tb *** T₁, td *** T₂, ?_, ?_, ?_, ?_, ?_⟩
        · simp [E0]
        · exact Smallstep.star_forever_reactive L.step htail hreact₁
        · exact Smallstep.star_forever_reactive L.step htail₂ hreact₂
        · calc
            tall *** T₁ = ((ev :: tr) ** tb) *** T₁ := by rw [ht]
            _ = (ev :: tr) *** (tb *** T₁) := Eappinf_assoc _ _ _
        · calc
            t₂ *** T₂ = ((ev :: tr) ** td) *** T₂ := by rw [ht₂]
            _ = (ev :: tr) *** (td *** T₂) := Eappinf_assoc _ _ _

omit DET

private theorem Eappinf_apply_det (t : Trace) (T : TraceInf) (n : Nat) :
    (t *** T) n =
      if h : n < t.length then t.get ⟨n, h⟩ else T (n - t.length) := by
  induction t generalizing n with
  | nil => simp [Eappinf]
  | cons ev t ih =>
    cases n with
    | zero => simp [Eappinf, Econsinf]
    | succ n => simpa [Eappinf, Econsinf] using ih n

/-- Equality of extensional infinite traces from a bisimulation that exposes
    matching nonempty finite chunks. -/
private theorem traceinf_eq_of_chunk_bisim (R : TraceInf → TraceInf → Prop)
    (hstep : ∀ {T₁ T₂}, R T₁ T₂ →
      ∃ t T₁' T₂', t ≠ E0 ∧ R T₁' T₂' ∧
        T₁ = t *** T₁' ∧ T₂ = t *** T₂')
    {T₁ T₂ : TraceInf} (hrel : R T₁ T₂) : T₁ = T₂ := by
  have pointwise : ∀ n {T₁ T₂ : TraceInf}, R T₁ T₂ → T₁ n = T₂ n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro T₁ T₂ hrel
      rcases hstep hrel with ⟨t, T₁', T₂', hne, hrel', heq₁, heq₂⟩
      rw [heq₁, heq₂, Eappinf_apply_det, Eappinf_apply_det]
      by_cases hn : n < t.length
      · simp [hn]
      · simp only [hn, ↓reduceDIte]
        have hpos : 0 < t.length := by
          cases t with
          | nil => exact False.elim (hne rfl)
          | cons ev t => simp
        have hle : t.length ≤ n := Nat.le_of_not_gt hn
        exact ih (n - t.length)
          (Nat.sub_lt (Nat.lt_of_lt_of_le hpos hle) hpos) hrel'
  funext n
  exact pointwise n hrel

include DET

/-- `Determinism.forever_reactive_determ'`. -/
theorem forever_reactive_determ' {s : L.State} {T₁ T₂ : TraceInf}
    (hreact₁ : L.ForeverReactive s T₁) (hreact₂ : L.ForeverReactive s T₂) :
    TraceInfSim' T₁ T₂ := by
  let R : TraceInf → TraceInf → Prop := fun T₁ T₂ =>
    ∃ s, L.ForeverReactive s T₁ ∧ L.ForeverReactive s T₂
  apply traceinf_eq_of_chunk_bisim R
  · intro U₁ U₂ hrel
    rcases hrel with ⟨s, hr₁, hr₂⟩
    rcases forever_reactive_step_inv hr₁ with
      ⟨s₁, t₁, U₁', hs₁, hn₁, hr₁', heq₁⟩
    rcases forever_reactive_step_inv hr₂ with
      ⟨s₂, t₂, U₂', hs₂, hn₂, hr₂', heq₂⟩
    rcases forever_reactive_inv2 DET hs₁ hs₂ hn₁ hn₂ hr₁' hr₂' with
      ⟨s', t, V₁, V₂, hne, hv₁, hv₂, happ₁, happ₂⟩
    exact ⟨t, V₁, V₂, hne, ⟨s', hv₁, hv₂⟩,
      heq₁.trans happ₁, heq₂.trans happ₂⟩
  · exact ⟨s, hreact₁, hreact₂⟩

/-- `Determinism.forever_reactive_determ`. -/
theorem forever_reactive_determ {s : L.State} {T₁ T₂ : TraceInf}
    (hreact₁ : L.ForeverReactive s T₁) (hreact₂ : L.ForeverReactive s T₂) :
    TraceInfSim T₁ T₂ :=
  traceinf_sim'_sim (forever_reactive_determ' DET hreact₁ hreact₂)

/-! ## Determinism for program executions -/

/-- `Determinism.same_behaviors`. -/
def same_behaviors : ProgramBehavior → ProgramBehavior → Prop
  | .Terminates t₁ r₁, .Terminates t₂ r₂ => t₁ = t₂ ∧ r₁ = r₂
  | .Diverges t₁, .Diverges t₂ => t₁ = t₂
  | .Reacts T₁, .Reacts T₂ => TraceInfSim T₁ T₂
  | .GoesWrong t₁, .GoesWrong t₂ => t₁ = t₂
  | _, _ => False

/-- `Determinism.state_behaves_deterministic`. -/
theorem state_behaves_deterministic {s : L.State} {beh₁ beh₂ : ProgramBehavior}
    (hbeh₁ : StateBehaves L s beh₁) (hbeh₂ : StateBehaves L s beh₂) :
    same_behaviors beh₁ beh₂ := by
  cases hbeh₁ with
  | state_terminates t₁ s₁ r₁ hs₁ hf₁ =>
    cases hbeh₂ with
    | state_terminates t₂ s₂ r₂ hs₂ hf₂ =>
      change t₁ = t₂ ∧ r₁ = r₂
      have heq := steps_deterministic DET hs₁ hs₂
        (DET.det_final_nostep s₁ r₁ hf₁)
        (DET.det_final_nostep s₂ r₂ hf₂)
      refine ⟨heq.1, ?_⟩
      rw [heq.2] at hf₁
      exact DET.det_final_state s₂ r₁ r₂ hf₁ hf₂
    | state_diverges t₂ s₂ hs₂ hsilent₂ =>
      exact star2_final_not_forever_silent DET hs₁
        (DET.det_final_nostep s₁ r₁ hf₁) hs₂ hsilent₂
    | state_reacts T₂ hreact₂ =>
      exact star_final_not_forever_reactive DET hs₁
        (DET.det_final_nostep s₁ r₁ hf₁) hreact₂
    | state_goes_wrong t₂ s₂ hs₂ hn₂ hnf₂ =>
      exact terminates_not_goes_wrong DET hs₁ hf₁ hs₂ hn₂ hnf₂
  | state_diverges t₁ s₁ hs₁ hsilent₁ =>
    cases hbeh₂ with
    | state_terminates t₂ s₂ r₂ hs₂ hf₂ =>
      exact star2_final_not_forever_silent DET hs₂
        (DET.det_final_nostep s₂ r₂ hf₂) hs₁ hsilent₁
    | state_diverges t₂ s₂ hs₂ hsilent₂ =>
      change t₁ = t₂
      rcases star_step_diamond DET hs₁ hs₂ with ⟨t, hforward | hback⟩
      · have ht := (star_forever_silent_inv DET hforward.1 hsilent₁).1
        rw [hforward.2, ht]
        simp
      · have ht := (star_forever_silent_inv DET hback.1 hsilent₂).1
        rw [hback.2, ht]
        simp
    | state_reacts T₂ hreact₂ =>
      exact forever_silent_reactive_exclusive2 DET hs₁ hsilent₁ hreact₂
    | state_goes_wrong t₂ s₂ hs₂ hn₂ _ =>
      exact star2_final_not_forever_silent DET hs₂ hn₂ hs₁ hsilent₁
  | state_reacts T₁ hreact₁ =>
    cases hbeh₂ with
    | state_terminates t₂ s₂ r₂ hs₂ hf₂ =>
      exact star_final_not_forever_reactive DET hs₂
        (DET.det_final_nostep s₂ r₂ hf₂) hreact₁
    | state_diverges t₂ s₂ hs₂ hsilent₂ =>
      exact forever_silent_reactive_exclusive2 DET hs₂ hsilent₂ hreact₁
    | state_reacts T₂ hreact₂ =>
      exact forever_reactive_determ DET hreact₁ hreact₂
    | state_goes_wrong t₂ s₂ hs₂ hn₂ _ =>
      exact star_final_not_forever_reactive DET hs₂ hn₂ hreact₁
  | state_goes_wrong t₁ s₁ hs₁ hn₁ hnf₁ =>
    cases hbeh₂ with
    | state_terminates t₂ s₂ r₂ hs₂ hf₂ =>
      exact terminates_not_goes_wrong DET hs₂ hf₂ hs₁ hn₁ hnf₁
    | state_diverges t₂ s₂ hs₂ hsilent₂ =>
      exact star2_final_not_forever_silent DET hs₁ hn₁ hs₂ hsilent₂
    | state_reacts T₂ hreact₂ =>
      exact star_final_not_forever_reactive DET hs₁ hn₁ hreact₂
    | state_goes_wrong t₂ s₂ hs₂ hn₂ _ =>
      exact (steps_deterministic DET hs₁ hs₂ hn₁ hn₂).1

/-- `Determinism.program_behaves_deterministic`. -/
theorem program_behaves_deterministic {beh₁ beh₂ : ProgramBehavior}
    (hbeh₁ : ProgramBehaves L beh₁) (hbeh₂ : ProgramBehaves L beh₂) :
    same_behaviors beh₁ beh₂ := by
  cases hbeh₁ with
  | program_runs s₁ beh₁ hi₁ hb₁ =>
    cases hbeh₂ with
    | program_runs s₂ beh₂ hi₂ hb₂ =>
      have heq := DET.det_initial_state s₁ s₂ hi₁ hi₂
      subst s₂
      exact state_behaves_deterministic DET hb₁ hb₂
    | program_goes_initially_wrong hnone₂ => exact False.elim (hnone₂ s₁ hi₁)
  | program_goes_initially_wrong hnone₁ =>
    cases hbeh₂ with
    | program_runs s₂ beh₂ hi₂ hb₂ => exact False.elim (hnone₁ s₂ hi₂)
    | program_goes_initially_wrong _ => rfl

end DeterministicSemantics

/-! ## Integrating an external world in a semantics -/

/-- `Determinism.world_sem`. -/
def world_sem (L : Semantics) (initialWorld : World) : Semantics where
  State := L.State × World
  Genv := L.Genv
  step := fun ge s t s' =>
    L.step ge s.1 t s'.1 ∧ PossibleTrace s.2 t s'.2
  initial_state := fun s => L.initial_state s.1 ∧ s.2 = initialWorld
  final_state := fun s r => L.final_state s.1 r
  globalenv := L.globalenv
  symbolenv := L.symbolenv

/-- `Determinism.world_sem_deterministic`. -/
theorem world_sem_deterministic (L : Semantics) (initialWorld : World)
    (D : Determinate L) : SemDeterministic (world_sem L initialWorld) := by
  constructor
  · intro s₀ t₁ s₁ t₂ s₂ hstep₁ hstep₂
    change L.Step s₀.1 t₁ s₁.1 ∧ PossibleTrace s₀.2 t₁ s₁.2 at hstep₁
    change L.Step s₀.1 t₂ s₂.1 ∧ PossibleTrace s₀.2 t₂ s₂.2 at hstep₂
    have hd := D.sd_determ _ _ _ _ _ hstep₁.1 hstep₂.1
    have hp := match_possible_traces hd.1 hstep₁.2 hstep₂.2
    refine ⟨?_, hp.1⟩
    apply Prod.ext
    · exact hd.2 hp.1
    · exact hp.2
  · intro s₁ s₂ hi₁ hi₂
    change L.initial_state s₁.1 ∧ s₁.2 = initialWorld at hi₁
    change L.initial_state s₂.1 ∧ s₂.2 = initialWorld at hi₂
    apply Prod.ext
    · exact D.sd_initial_determ _ _ hi₁.1 hi₂.1
    · exact hi₁.2.trans hi₂.2.symm
  · intro s r₁ r₂ hf₁ hf₂
    exact D.sd_final_determ s.1 r₁ r₂ hf₁ hf₂
  · intro s r hf t s' hstep
    exact D.sd_final_nostep s.1 r hf t s'.1 hstep.1

end LCC
