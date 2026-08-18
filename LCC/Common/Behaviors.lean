/-
  LCC — Lean C Compiler
  Port of CompCert `common/Behaviors.v`.
-/
import LCC.Common.Smallstep

namespace LCC

open Smallstep

/-! ## Behaviors for program executions -/

/-- `Behaviors.program_behavior`: the four observable whole-program
    outcomes. -/
inductive ProgramBehavior : Type where
  | Terminates (t : Trace) (r : Int32)
  | Diverges (t : Trace)
  | Reacts (T : TraceInf)
  | GoesWrong (t : Trace)

open ProgramBehavior

/-- `Behaviors.not_wrong`. -/
def not_wrong : ProgramBehavior → Prop
  | .Terminates _ _ | .Diverges _ | .Reacts _ => True
  | .GoesWrong _ => False

/-- `Behaviors.behavior_app`: prepend a finite trace to a behavior. -/
def behavior_app (t : Trace) : ProgramBehavior → ProgramBehavior
  | .Terminates t₁ r => .Terminates (t ** t₁) r
  | .Diverges t₁ => .Diverges (t ** t₁)
  | .Reacts T => .Reacts (t *** T)
  | .GoesWrong t₁ => .GoesWrong (t ** t₁)

/-- `Behaviors.behavior_app_assoc`. -/
theorem behavior_app_assoc (t₁ t₂ : Trace) (beh : ProgramBehavior) :
    behavior_app (t₁ ** t₂) beh = behavior_app t₁ (behavior_app t₂ beh) := by
  cases beh <;> simp [behavior_app, Eapp_assoc, Eappinf_assoc]

/-- `Behaviors.behavior_app_E0`. -/
@[simp] theorem behavior_app_E0 (beh : ProgramBehavior) :
    behavior_app E0 beh = beh := by
  cases beh <;> simp [behavior_app]

/-- `Behaviors.behavior_prefix`. -/
def behavior_prefix (t : Trace) (beh : ProgramBehavior) : Prop :=
  ∃ beh', beh = behavior_app t beh'

/-- `Behaviors.behavior_improves`: target behavior may improve a source
    behavior that goes wrong after a common prefix. -/
def behavior_improves (beh₁ beh₂ : ProgramBehavior) : Prop :=
  beh₁ = beh₂ ∨ ∃ t, beh₁ = .GoesWrong t ∧ behavior_prefix t beh₂

/-- `Behaviors.behavior_improves_refl`. -/
theorem behavior_improves_refl (beh : ProgramBehavior) :
    behavior_improves beh beh := Or.inl rfl

/-- `Behaviors.behavior_improves_trans`. -/
theorem behavior_improves_trans {beh₁ beh₂ beh₃ : ProgramBehavior}
    (h₁₂ : behavior_improves beh₁ beh₂)
    (h₂₃ : behavior_improves beh₂ beh₃) :
    behavior_improves beh₁ beh₃ := by
  rcases h₁₂ with h₁₂ | ⟨t₁, hwrong₁, beh₂', happ₂⟩
  · subst beh₂
    exact h₂₃
  rcases h₂₃ with h₂₃ | ⟨t₂, hwrong₂, beh₃', happ₃⟩
  · subst beh₃
    exact Or.inr ⟨t₁, hwrong₁, beh₂', happ₂⟩
  subst beh₁
  rw [happ₂] at hwrong₂
  cases beh₂' with
  | Terminates t r => simp [behavior_app] at hwrong₂
  | Diverges t => simp [behavior_app] at hwrong₂
  | Reacts T => simp [behavior_app] at hwrong₂
  | GoesWrong t =>
    simp only [behavior_app, ProgramBehavior.GoesWrong.injEq] at hwrong₂
    subst t₂
    right
    refine ⟨t₁, rfl, behavior_app t beh₃', ?_⟩
    rw [happ₃, behavior_app_assoc]

/-- `Behaviors.behavior_improves_bot`. -/
theorem behavior_improves_bot (beh : ProgramBehavior) :
    behavior_improves (.GoesWrong E0) beh := by
  right
  exact ⟨E0, rfl, beh, by simp⟩

/-- `Behaviors.behavior_improves_app`. -/
theorem behavior_improves_app (t : Trace) {beh₁ beh₂ : ProgramBehavior}
    (h : behavior_improves beh₁ beh₂) :
    behavior_improves (behavior_app t beh₁) (behavior_app t beh₂) := by
  rcases h with h | ⟨t', hwrong, beh', happ⟩
  · exact Or.inl (congrArg (behavior_app t) h)
  · subst beh₁
    right
    refine ⟨t ** t', rfl, beh', ?_⟩
    rw [happ, behavior_app_assoc]

/-! ## Associating behaviors with semantics -/

/-- `Behaviors.state_behaves`. -/
inductive StateBehaves (L : Semantics) (s : L.State) : ProgramBehavior → Prop where
  | state_terminates (t : Trace) (s' : L.State) (r : Int32) :
      L.Star s t s' → L.final_state s' r →
      StateBehaves L s (.Terminates t r)
  | state_diverges (t : Trace) (s' : L.State) :
      L.Star s t s' → L.ForeverSilent s' →
      StateBehaves L s (.Diverges t)
  | state_reacts (T : TraceInf) :
      L.ForeverReactive s T → StateBehaves L s (.Reacts T)
  | state_goes_wrong (t : Trace) (s' : L.State) :
      L.Star s t s' → Smallstep.nostep L.step L.globalenv s' →
      (∀ r, ¬L.final_state s' r) → StateBehaves L s (.GoesWrong t)

/-- `Behaviors.program_behaves`. -/
inductive ProgramBehaves (L : Semantics) : ProgramBehavior → Prop where
  | program_runs (s : L.State) (beh : ProgramBehavior) :
      L.initial_state s → StateBehaves L s beh → ProgramBehaves L beh
  | program_goes_initially_wrong :
      (∀ s, ¬L.initial_state s) → ProgramBehaves L (.GoesWrong E0)

/-- `Behaviors.state_behaves_app`: prepend a finite execution to the
    behavior of its destination state. -/
theorem state_behaves_app (L : Semantics) {s₁ s₂ : L.State} {t : Trace}
    {beh : ProgramBehavior} (hstar : L.Star s₁ t s₂)
    (hbeh : StateBehaves L s₂ beh) :
    StateBehaves L s₁ (behavior_app t beh) := by
  cases hbeh with
  | state_terminates t' s' r htail hfinal =>
    exact .state_terminates (t ** t') s' r
      (Smallstep.star_trans L.step hstar htail rfl) hfinal
  | state_diverges t' s' htail hforever =>
    exact .state_diverges (t ** t') s'
      (Smallstep.star_trans L.step hstar htail rfl) hforever
  | state_reacts T hreact =>
    exact .state_reacts (t *** T)
      (Smallstep.star_forever_reactive L.step hstar hreact)
  | state_goes_wrong t' s' htail hnostep hnotfinal =>
    exact .state_goes_wrong (t ** t') s'
      (Smallstep.star_trans L.step hstar htail rfl) hnostep hnotfinal

/-! ## Existence of behaviors -/

section BehaviorExistence

variable (L : Semantics)

/-! ### Constructing a reactive infinite trace -/

section TraceInfReacts

variable (s₀ : L.State)
variable (reacts : ∀ s₁ t₁, L.Star s₀ t₁ s₁ →
  ∃ s₂ t₂, L.Star s₁ t₂ s₂ ∧ t₂ ≠ E0)

/-- `Behaviors.reacts'`: classical description of the next nonempty
    reactive fragment. -/
noncomputable def reacts' {s₁ : L.State} {t₁ : Trace}
    (hstar : L.Star s₀ t₁ s₁) :
    Σ s₂, {t₂ : Trace // L.Star s₁ t₂ s₂ ∧ t₂ ≠ E0} := by
  let s₂ := Classical.choose (reacts s₁ t₁ hstar)
  let hs₂ := Classical.choose_spec (reacts s₁ t₁ hstar)
  let t₂ := Classical.choose hs₂
  exact ⟨s₂, t₂, Classical.choose_spec hs₂⟩

private structure ReactiveNode where
  state : L.State
  trace : Trace
  reachable : L.Star s₀ trace state

private noncomputable def reactiveNext
    (node : ReactiveNode L s₀) : ReactiveNode L s₀ :=
  let next := reacts' L s₀ reacts node.reachable
  { state := next.1
    trace := node.trace ** next.2.1
    reachable := Smallstep.star_trans L.step node.reachable next.2.2.1 rfl }

private noncomputable def reactiveNodes {s₁ : L.State} {t₁ : Trace}
    (hstar : L.Star s₀ t₁ s₁) : Nat → ReactiveNode L s₀
  | 0 => ⟨s₁, t₁, hstar⟩
  | n + 1 => reactiveNext L s₀ reacts (reactiveNodes hstar n)

private noncomputable def reactiveChunks {s₁ : L.State} {t₁ : Trace}
    (hstar : L.Star s₀ t₁ s₁) (n : Nat) : Trace :=
  (reacts' L s₀ reacts (reactiveNodes L s₀ reacts hstar n).reachable).2.1

private theorem reactiveChunks_star {s₁ : L.State} {t₁ : Trace}
    (hstar : L.Star s₀ t₁ s₁) (n : Nat) :
    L.Star (reactiveNodes L s₀ reacts hstar n).state
      (reactiveChunks L s₀ reacts hstar n)
      (reactiveNodes L s₀ reacts hstar (n + 1)).state := by
  simp only [reactiveNodes, reactiveNext, reactiveChunks]
  exact (reacts' L s₀ reacts
    (reactiveNodes L s₀ reacts hstar n).reachable).2.2.1

private theorem reactiveChunks_ne {s₁ : L.State} {t₁ : Trace}
    (hstar : L.Star s₀ t₁ s₁) (n : Nat) :
    reactiveChunks L s₀ reacts hstar n ≠ E0 :=
  (reacts' L s₀ reacts
    (reactiveNodes L s₀ reacts hstar n).reachable).2.2.2

/-- Flatten an infinite sequence of nonempty finite traces.  Recursion is
    well-founded because every skipped chunk consumes at least one event. -/
private noncomputable def flattenChunks (chunks : Nat → Trace)
    (hne : ∀ n, chunks n ≠ E0) (n k : Nat) : Event :=
  if h : k < (chunks n).length then
    (chunks n).get ⟨k, h⟩
  else
    flattenChunks chunks hne (n + 1) (k - (chunks n).length)
termination_by k
decreasing_by
  have hpos : 0 < (chunks n).length := by
    cases hc : chunks n with
    | nil => exact False.elim (hne n (by simp [E0, hc]))
    | cons ev t => simp
  have hle : (chunks n).length ≤ k := Nat.le_of_not_gt h
  exact Nat.sub_lt (Nat.lt_of_lt_of_le hpos hle) hpos

private theorem Eappinf_apply (t : Trace) (T : TraceInf) (k : Nat) :
    (t *** T) k =
      if h : k < t.length then t.get ⟨k, h⟩ else T (k - t.length) := by
  induction t generalizing k with
  | nil => simp [Eappinf]
  | cons ev t ih =>
    cases k with
    | zero => simp [Eappinf, Econsinf]
    | succ k => simpa [Eappinf, Econsinf] using ih k

private theorem flattenChunks_eq (chunks : Nat → Trace)
    (hne : ∀ n, chunks n ≠ E0) (n : Nat) :
    flattenChunks chunks hne n =
      chunks n *** flattenChunks chunks hne (n + 1) := by
  funext k
  rw [Eappinf_apply]
  rw [flattenChunks]

/-- `Behaviors.build_traceinf'`.  This is the extensional-stream analogue
    of CompCert's guarded cofixpoint over `traceinf'`. -/
noncomputable def build_traceinf' {s₁ : L.State} {t₁ : Trace}
    (hstar : L.Star s₀ t₁ s₁) : TraceInf :=
  let chunks := reactiveChunks L s₀ reacts hstar
  flattenChunks chunks (reactiveChunks_ne L s₀ reacts hstar) 0

/-- `Behaviors.reacts_forever_reactive_rec`. -/
theorem reacts_forever_reactive_rec {s₁ : L.State} {t₁ : Trace}
    (hstar : L.Star s₀ t₁ s₁) :
    L.ForeverReactive s₁ (build_traceinf' L s₀ reacts hstar) := by
  let nodes := reactiveNodes L s₀ reacts hstar
  let chunks := reactiveChunks L s₀ reacts hstar
  let hne := reactiveChunks_ne L s₀ reacts hstar
  apply Smallstep.ForeverReactive.coinduct L.step L.globalenv
    (fun s T => ∃ n, s = (nodes n).state ∧ T = flattenChunks chunks hne n)
  · intro s T hpred
    rcases hpred with ⟨n, rfl, rfl⟩
    refine ⟨(nodes (n + 1)).state, chunks n,
      flattenChunks chunks hne (n + 1), ?_, ?_, ?_, ?_⟩
    · exact reactiveChunks_star L s₀ reacts hstar n
    · exact hne n
    · exact ⟨n + 1, rfl, rfl⟩
    · exact flattenChunks_eq chunks hne n
  · exact ⟨0, rfl, rfl⟩

include reacts in
/-- `Behaviors.reacts_forever_reactive`. -/
theorem reacts_forever_reactive :
    ∃ T, L.ForeverReactive s₀ T := by
  let hstar : L.Star s₀ E0 s₀ := .refl s₀
  exact ⟨build_traceinf' L s₀ reacts hstar,
    reacts_forever_reactive_rec L s₀ reacts hstar⟩

end TraceInfReacts

/-- `Behaviors.diverges_forever_silent`. -/
theorem diverges_forever_silent (s₀ : L.State)
    (hprogress : ∀ s₁ t₁, L.Star s₀ t₁ s₁ →
      ∃ s₂, L.step L.globalenv s₁ E0 s₂) :
    L.ForeverSilent s₀ := by
  apply Smallstep.ForeverSilent.coinduct L.step L.globalenv
    (fun s => ∃ t, L.Star s₀ t s)
  · intro s hreach
    rcases hreach with ⟨t, hstar⟩
    rcases hprogress s t hstar with ⟨s', hstep⟩
    refine ⟨s', hstep, t, ?_⟩
    exact Smallstep.star_right L.step hstar hstep (E0_right t).symm
  · exact ⟨E0, .refl s₀⟩

/-- `Behaviors.state_behaves_exists`: every state has at least one behavior.
    As in CompCert, this result uses classical excluded middle and choice. -/
theorem state_behaves_exists (s₀ : L.State) :
    ∃ beh, StateBehaves L s₀ beh := by
  classical
  by_cases hprogress : ∀ s₁ t₁, L.Star s₀ t₁ s₁ →
      ∃ s₂ t₂, L.step L.globalenv s₁ t₂ s₂
  · by_cases hsilent : ∃ s₁ t₁, L.Star s₀ t₁ s₁ ∧
        (∀ s₂ t₂, L.Star s₁ t₂ s₂ →
          ∃ s₃, L.step L.globalenv s₂ E0 s₃)
    · rcases hsilent with ⟨s₁, t₁, hstar, hsilent⟩
      exact ⟨.Diverges t₁, .state_diverges t₁ s₁ hstar
        (diverges_forever_silent L s₁ hsilent)⟩
    · have hreacts : ∀ s₁ t₁, L.Star s₀ t₁ s₁ →
          ∃ s₂ t₂, L.Star s₁ t₂ s₂ ∧ t₂ ≠ E0 := by
        intro s₁ t₁ hstar₁
        have hnot_silent : ¬(∀ s₂ t₂, L.Star s₁ t₂ s₂ →
            ∃ s₃, L.step L.globalenv s₂ E0 s₃) := by
          intro hall
          exact hsilent ⟨s₁, t₁, hstar₁, hall⟩
        have hex : ∃ s₂ t₂, L.Star s₁ t₂ s₂ ∧
            ¬∃ s₃, L.step L.globalenv s₂ E0 s₃ := by
          apply Classical.byContradiction
          intro hn
          apply hnot_silent
          intro s₂ t₂ hstar₂
          apply Classical.byContradiction
          intro hnstep
          exact hn ⟨s₂, t₂, hstar₂, hnstep⟩
        rcases hex with ⟨s₂, t₂, hstar₂, hno_silent⟩
        have hreach₂ : L.Star s₀ (t₁ ** t₂) s₂ :=
          Smallstep.star_trans L.step hstar₁ hstar₂ rfl
        rcases hprogress s₂ (t₁ ** t₂) hreach₂ with ⟨s₃, t₃, hstep₃⟩
        have ht₃ : t₃ ≠ E0 := by
          intro heq
          subst t₃
          exact hno_silent ⟨s₃, hstep₃⟩
        refine ⟨s₃, t₂ ** t₃,
          Smallstep.star_right L.step hstar₂ hstep₃ rfl, ?_⟩
        intro heq
        exact ht₃ (Eapp_E0_inv heq).2
      rcases reacts_forever_reactive L s₀ hreacts with ⟨T, hforever⟩
      exact ⟨.Reacts T, .state_reacts T hforever⟩
  · have hex : ∃ s₁ t₁, L.Star s₀ t₁ s₁ ∧
        ¬∃ s₂ t₂, L.step L.globalenv s₁ t₂ s₂ := by
      apply Classical.byContradiction
      intro hn
      apply hprogress
      intro s₁ t₁ hstar
      apply Classical.byContradiction
      intro hnstep
      exact hn ⟨s₁, t₁, hstar, hnstep⟩
    rcases hex with ⟨s₁, t₁, hstar, hnostep⟩
    by_cases hfinal : ∃ r, L.final_state s₁ r
    · rcases hfinal with ⟨r, hr⟩
      exact ⟨.Terminates t₁ r, .state_terminates t₁ s₁ r hstar hr⟩
    · refine ⟨.GoesWrong t₁, .state_goes_wrong t₁ s₁ hstar ?_ ?_⟩
      · intro t s' hstep
        exact hnostep ⟨s', t, hstep⟩
      · intro r hr
        exact hfinal ⟨r, hr⟩

/-- `Behaviors.program_behaves_exists`: every semantics admits a
    whole-program behavior, including the initially-stuck case. -/
theorem program_behaves_exists : ∃ beh, ProgramBehaves L beh := by
  classical
  by_cases hinit : ∃ s, L.initial_state s
  · rcases hinit with ⟨s₀, hs₀⟩
    rcases state_behaves_exists L s₀ with ⟨beh, hbeh⟩
    exact ⟨beh, .program_runs s₀ beh hs₀ hbeh⟩
  · refine ⟨.GoesWrong E0, .program_goes_initially_wrong ?_⟩
    intro s hs
    exact hinit ⟨s, hs⟩

end BehaviorExistence

/-! ## Forward simulations and program behaviors -/

section ForwardSimulations

variable {L₁ L₂ : Semantics} {Index : Type}
variable {order : Index → Index → Prop}
variable {match_states : Index → L₁.State → L₂.State → Prop}

/-- `Behaviors.forward_simulation_state_behaves`. -/
theorem forward_simulation_state_behaves
    (P : FSimProperties L₁ L₂ Index order match_states)
    {i : Index} {s₁ : L₁.State} {s₂ : L₂.State}
    {beh₁ : ProgramBehavior} (hmatch : match_states i s₁ s₂)
    (hbeh : StateBehaves L₁ s₁ beh₁) :
    ∃ beh₂, StateBehaves L₂ s₂ beh₂ ∧
      behavior_improves beh₁ beh₂ := by
  cases hbeh with
  | state_terminates t s₁' r hstar hfinal =>
    rcases Smallstep.simulation_star P hstar hmatch with
      ⟨i', s₂', hstar₂, hmatch'⟩
    refine ⟨.Terminates t r, ?_, behavior_improves_refl _⟩
    exact .state_terminates t s₂' r hstar₂
      (P.fsim_match_final_states i' _ _ r hmatch' hfinal)
  | state_diverges t s₁' hstar hforever =>
    rcases Smallstep.simulation_star P hstar hmatch with
      ⟨i', s₂', hstar₂, hmatch'⟩
    refine ⟨.Diverges t, ?_, behavior_improves_refl _⟩
    exact .state_diverges t s₂' hstar₂
      (Smallstep.simulation_forever_silent P hforever hmatch')
  | state_reacts T hforever =>
    refine ⟨.Reacts T, ?_, behavior_improves_refl _⟩
    exact .state_reacts T
      (Smallstep.simulation_forever_reactive P hforever hmatch)
  | state_goes_wrong t s₁' hstar _ _ =>
    rcases Smallstep.simulation_star P hstar hmatch with
      ⟨_, s₂', hstar₂, _⟩
    rcases state_behaves_exists L₂ s₂' with ⟨beh', hbeh'⟩
    refine ⟨behavior_app t beh', state_behaves_app L₂ hstar₂ hbeh', ?_⟩
    simpa [behavior_app] using
      (behavior_improves_app t (behavior_improves_bot beh'))

end ForwardSimulations

/-- `Behaviors.forward_simulation_behavior_improves`. -/
theorem forward_simulation_behavior_improves {L₁ L₂ : Semantics}
    (hsim : ForwardSimulation L₁ L₂) {beh₁ : ProgramBehavior}
    (hbeh₁ : ProgramBehaves L₁ beh₁) :
    ∃ beh₂, ProgramBehaves L₂ beh₂ ∧ behavior_improves beh₁ beh₂ := by
  classical
  rcases hsim with ⟨Index, order, match_states, P⟩
  cases hbeh₁ with
  | program_runs s₁ beh₁ hinit₁ hstate₁ =>
    rcases P.fsim_match_initial_states s₁ hinit₁ with
      ⟨i, s₂, hinit₂, hmatch⟩
    rcases forward_simulation_state_behaves P hmatch hstate₁ with
      ⟨beh₂, hstate₂, himproves⟩
    exact ⟨beh₂, .program_runs s₂ beh₂ hinit₂ hstate₂, himproves⟩
  | program_goes_initially_wrong _ =>
    by_cases hinit₂ : ∃ s₂, L₂.initial_state s₂
    · rcases hinit₂ with ⟨s₂, hs₂⟩
      rcases state_behaves_exists L₂ s₂ with ⟨beh₂, hstate₂⟩
      exact ⟨beh₂, .program_runs s₂ beh₂ hs₂ hstate₂,
        behavior_improves_bot beh₂⟩
    · refine ⟨.GoesWrong E0, .program_goes_initially_wrong ?_,
        behavior_improves_refl _⟩
      intro s₂ hs₂
      exact hinit₂ ⟨s₂, hs₂⟩

/-- `Behaviors.forward_simulation_same_safe_behavior`. -/
theorem forward_simulation_same_safe_behavior {L₁ L₂ : Semantics}
    (hsim : ForwardSimulation L₁ L₂) {beh : ProgramBehavior}
    (hbeh : ProgramBehaves L₁ beh) (hsafe : not_wrong beh) :
    ProgramBehaves L₂ beh := by
  rcases forward_simulation_behavior_improves hsim hbeh with
    ⟨beh', hbeh', himproves⟩
  rcases himproves with heq | ⟨t, hwrong, _⟩
  · cases heq
    exact hbeh'
  · rw [hwrong] at hsafe
    simp [not_wrong] at hsafe

end LCC
