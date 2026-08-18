/-
  LCC — Lean C Compiler
  Port of CompCert `lib/Parmov.v`: compilation of parallel moves into
  sequences of elementary moves.

  The development is generic in the register and value types.  Coq's
  explicit decidable-equality argument is represented by `[DecidableEq reg]`.
-/
import LCC.Lib.Coqlib

namespace LCC

set_option linter.unusedSectionVars false
namespace Parmov

universe u v w

variable {reg : Type u} [DecidableEq reg]

/-- `Parmov.is_temp`. -/
def is_temp (temp : reg → reg) (r : reg) : Prop :=
  ∃ s, r = temp s

/-- `Parmov.moves`: source/destination pairs. -/
abbrev moves (reg : Type u) := List (reg × reg)

/-- `Parmov.srcs`. -/
def srcs (m : moves reg) : List reg := m.map Prod.fst

/-- `Parmov.dests`. -/
def dests (m : moves reg) : List reg := m.map Prod.snd

variable {val : Type v}

/-- `Parmov.env`. -/
abbrev env (reg : Type u) (val : Type v) := reg → val

/-- `Parmov.env_ext`. -/
theorem env_ext {e₁ e₂ : env reg val} (h : ∀ r, e₁ r = e₂ r) : e₁ = e₂ :=
  funext h

/-- `Parmov.update`. -/
def update (r : reg) (v : val) (e : env reg val) : env reg val :=
  fun r' => if r' = r then v else e r'

/-- `Parmov.update_s`. -/
@[simp] theorem update_s (r : reg) (v : val) (e : env reg val) :
    update r v e r = v := by
  simp [update]

/-- `Parmov.update_o`. -/
theorem update_o (r : reg) (v : val) (e : env reg val) (r' : reg)
    (h : r' ≠ r) : update r v e r' = e r' := by
  simp [update, h]

/-- `Parmov.update_ident`. -/
theorem update_ident (r : reg) (e : env reg val) : update r (e r) e = e := by
  funext r'
  by_cases h : r' = r
  · subst r'; simp
  · exact update_o r (e r) e r' h

/-- `Parmov.update_commut`. -/
theorem update_commut (r₁ : reg) (v₁ : val) (r₂ : reg) (v₂ : val)
    (e : env reg val) (hne : r₁ ≠ r₂) :
    update r₁ v₁ (update r₂ v₂ e) =
      update r₂ v₂ (update r₁ v₁ e) := by
  funext r
  by_cases h₁ : r = r₁
  · subst r₁
    simp [update, hne]
  · by_cases h₂ : r = r₂
    · subst r₂
      simp [update, h₁]
    · simp [update, h₁, h₂]

/-- `Parmov.update_twice`. -/
theorem update_twice (r : reg) (v : val) (e : env reg val) :
    update r v (update r v e) = update r v e := by
  funext r'
  by_cases h : r' = r <;> simp [update, h]

/-- Parallel interpretation of a move list (`Parmov.exec_par`). -/
def exec_par : moves reg → env reg val → env reg val
  | [], e => e
  | (s, d) :: m, e => update d (e s) (exec_par m e)

/-- Forward sequential interpretation (`Parmov.exec_seq`). -/
def exec_seq : moves reg → env reg val → env reg val
  | [], e => e
  | (s, d) :: m, e => exec_seq m (update d (e s) e)

/-- Reverse sequential interpretation (`Parmov.exec_seq_rev`). -/
def exec_seq_rev : moves reg → env reg val → env reg val
  | [], e => e
  | (s, d) :: m, e =>
      let e' := exec_seq_rev m e
      update d (e' s) e'

/-! ## The nondeterministic transition system -/

/-- `Parmov.state`. -/
inductive state (reg : Type u) : Type u where
  | State (mu sigma tau : moves reg)
deriving Repr

/-- `Parmov.no_read`. -/
def no_read (mu : moves reg) (d : reg) : Prop := d ∉ srcs mu

/-- Rideau–Serpette's nondeterministic rewrite relation (`transition`). -/
inductive transition (temp : reg → reg) : state reg → state reg → Prop where
  | tr_nop (mu₁ : moves reg) (r : reg) (mu₂ sigma tau : moves reg) :
      transition temp (.State (mu₁ ++ (r, r) :: mu₂) sigma tau)
        (.State (mu₁ ++ mu₂) sigma tau)
  | tr_start (mu₁ : moves reg) (s d : reg) (mu₂ tau : moves reg) :
      transition temp (.State (mu₁ ++ (s, d) :: mu₂) [] tau)
        (.State (mu₁ ++ mu₂) [(s, d)] tau)
  | tr_push (mu₁ : moves reg) (d r : reg) (mu₂ : moves reg)
      (s : reg) (sigma tau : moves reg) :
      transition temp (.State (mu₁ ++ (d, r) :: mu₂) ((s, d) :: sigma) tau)
        (.State (mu₁ ++ mu₂) ((d, r) :: (s, d) :: sigma) tau)
  | tr_loop (mu sigma : moves reg) (s d : reg) (tau : moves reg) :
      transition temp (.State mu (sigma ++ [(s, d)]) tau)
        (.State mu (sigma ++ [(temp s, d)]) ((s, temp s) :: tau))
  | tr_pop (mu : moves reg) (s₀ d₀ s₁ d₁ : reg)
      (sigma tau : moves reg) (hnr : no_read mu d₁) (hne : d₁ ≠ s₀) :
      transition temp (.State mu ((s₁, d₁) :: sigma ++ [(s₀, d₀)]) tau)
        (.State mu (sigma ++ [(s₀, d₀)]) ((s₁, d₁) :: tau))
  | tr_last (mu : moves reg) (s d : reg) (tau : moves reg)
      (hnr : no_read mu d) :
      transition temp (.State mu [(s, d)] tau)
        (.State mu [] ((s, d) :: tau))

/-- Reflexive-transitive closure used for `Parmov.transitions`. -/
inductive ReflTrans {A : Type u} (R : A → A → Prop) : A → A → Prop where
  | refl (x : A) : ReflTrans R x x
  | step {x y : A} : R x y → ReflTrans R x y
  | trans {x y z : A} : ReflTrans R x y → ReflTrans R y z → ReflTrans R x z

/-- `Parmov.transitions`. -/
abbrev transitions (temp : reg → reg) := ReflTrans (transition temp)

/-! ## Well-formed states -/

/-- `Parmov.is_mill`. -/
def is_mill (m : moves reg) : Prop := ListNorepet (dests m)

/-- `Parmov.is_not_temp`. -/
def is_not_temp (temp : reg → reg) (r : reg) : Prop :=
  ∀ d, r ≠ temp d

/-- `Parmov.move_no_temp`. -/
def move_no_temp (temp : reg → reg) (m : moves reg) : Prop :=
  ∀ s d, (s, d) ∈ m → is_not_temp temp s ∧ is_not_temp temp d

/-- `Parmov.temp_last`. -/
def temp_last (temp : reg → reg) (m : moves reg) : Prop :=
  match m.reverse with
  | [] => True
  | (_, d) :: m' => is_not_temp temp d ∧ move_no_temp temp m'

/-- `Parmov.is_first_dest`. -/
def is_first_dest (m : moves reg) (d : reg) : Prop :=
  match m with
  | [] => True
  | (_, d₀) :: _ => d = d₀

/-- `Parmov.is_path`. -/
inductive is_path : moves reg → Prop where
  | is_path_nil : is_path []
  | is_path_cons (s d : reg) (m : moves reg)
      (hfirst : is_first_dest m s) (hpath : is_path m) :
      is_path ((s, d) :: m)

/-- `Parmov.state_wf`. -/
inductive state_wf (temp : reg → reg) : state reg → Prop where
  | state_wf_intro (mu sigma tau : moves reg)
      (hmill : is_mill (mu ++ sigma))
      (hnotemp : move_no_temp temp mu)
      (htemp : temp_last temp sigma)
      (hpath : is_path sigma) :
      state_wf temp (.State mu sigma tau)

/-! ### Sources, destinations, and mills -/

@[simp] theorem dests_append (m₁ m₂ : moves reg) :
    dests (m₁ ++ m₂) = dests m₁ ++ dests m₂ := by
  simp [dests]

@[simp] theorem dests_decomp (m₁ : moves reg) (s d : reg) (m₂ : moves reg) :
    dests (m₁ ++ (s, d) :: m₂) = dests m₁ ++ d :: dests m₂ := by
  simp [dests]

@[simp] theorem srcs_append (m₁ m₂ : moves reg) :
    srcs (m₁ ++ m₂) = srcs m₁ ++ srcs m₂ := by
  simp [srcs]

@[simp] theorem srcs_decomp (m₁ : moves reg) (s d : reg) (m₂ : moves reg) :
    srcs (m₁ ++ (s, d) :: m₂) = srcs m₁ ++ s :: srcs m₂ := by
  simp [srcs]

/-- `Parmov.srcs_dests_combine` (`List.combine` is Lean's `List.zip`). -/
theorem srcs_dests_combine (sl dl : List reg) (hlen : sl.length = dl.length) :
    srcs (List.zip sl dl) = sl ∧ dests (List.zip sl dl) = dl := by
  induction sl generalizing dl with
  | nil =>
      cases dl <;> simp_all [srcs, dests]
  | cons s sl ih =>
      cases dl with
      | nil => simp at hlen
      | cons d dl =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simpa [srcs, dests] using ih dl hlen

/-- `Parmov.dests_disjoint`. -/
def dests_disjoint (m₁ m₂ : moves reg) : Prop :=
  ListDisjoint (dests m₁) (dests m₂)

theorem dests_disjoint_sym (m₁ m₂ : moves reg) :
    dests_disjoint m₁ m₂ ↔ dests_disjoint m₂ m₁ := by
  constructor <;> exact ListDisjoint.symm

theorem dests_disjoint_cons_left (m₁ : moves reg) (s d : reg) (m₂ : moves reg) :
    dests_disjoint ((s, d) :: m₁) m₂ ↔
      dests_disjoint m₁ m₂ ∧ d ∉ dests m₂ := by
  constructor
  · intro h
    exact ⟨ListDisjoint.cons_left h,
      ListDisjoint.notin h (by simp [dests])⟩
  · rintro ⟨h, hd⟩
    exact ListDisjoint.cons_l h hd

theorem dests_disjoint_cons_right (m₁ : moves reg) (s d : reg) (m₂ : moves reg) :
    dests_disjoint m₁ ((s, d) :: m₂) ↔
      dests_disjoint m₁ m₂ ∧ d ∉ dests m₁ := by
  rw [dests_disjoint_sym, dests_disjoint_cons_left, dests_disjoint_sym]

theorem dests_disjoint_append_left (m₁ m₂ m₃ : moves reg) :
    dests_disjoint (m₁ ++ m₂) m₃ ↔
      dests_disjoint m₁ m₃ ∧ dests_disjoint m₂ m₃ := by
  simp only [dests_disjoint, dests_append]
  constructor
  · intro h
    exact ⟨fun x y hx hy => h x y (List.mem_append.mpr (Or.inl hx)) hy,
      fun x y hx hy => h x y (List.mem_append.mpr (Or.inr hx)) hy⟩
  · rintro ⟨h₁, h₂⟩ x y hx hy
    rcases List.mem_append.mp hx with hx | hx
    · exact h₁ x y hx hy
    · exact h₂ x y hx hy

theorem dests_disjoint_append_right (m₁ m₂ m₃ : moves reg) :
    dests_disjoint m₁ (m₂ ++ m₃) ↔
      dests_disjoint m₁ m₂ ∧ dests_disjoint m₁ m₃ := by
  rw [dests_disjoint_sym, dests_disjoint_append_left]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨(dests_disjoint_sym _ _).mp h₁, (dests_disjoint_sym _ _).mp h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨(dests_disjoint_sym _ _).mp h₁, (dests_disjoint_sym _ _).mp h₂⟩

theorem is_mill_cons (s d : reg) (m : moves reg) :
    is_mill ((s, d) :: m) ↔ is_mill m ∧ d ∉ dests m := by
  constructor
  · intro h
    cases h with
    | cons hnot hnr => exact ⟨hnr, hnot⟩
  · rintro ⟨hnr, hnot⟩
    exact .cons hnot hnr

theorem is_mill_append (m₁ m₂ : moves reg) :
    is_mill (m₁ ++ m₂) ↔
      is_mill m₁ ∧ is_mill m₂ ∧ dests_disjoint m₁ m₂ := by
  simp only [is_mill, dests_append, dests_disjoint]
  exact ListNorepet.app

/-- `Parmov.move_no_temp_append`. -/
theorem move_no_temp_append (temp : reg → reg) (m₁ m₂ : moves reg)
    (h₁ : move_no_temp temp m₁) (h₂ : move_no_temp temp m₂) :
    move_no_temp temp (m₁ ++ m₂) := by
  intro s d hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h₁ s d hm
  · exact h₂ s d hm

/-- `Parmov.move_no_temp_rev`. -/
theorem move_no_temp_rev (temp : reg → reg) (m : moves reg)
    (h : move_no_temp temp m.reverse) : move_no_temp temp m := by
  intro s d hm
  exact h s d (List.mem_reverse.mpr hm)

private theorem move_no_temp_singleton (temp : reg → reg) (s d : reg)
    (hs : is_not_temp temp s) (hd : is_not_temp temp d) :
    move_no_temp temp [(s, d)] := by
  intro s' d' hm
  simp only [List.mem_singleton] at hm
  cases hm
  exact ⟨hs, hd⟩

/-- `Parmov.temp_last_change_last_source`. -/
theorem temp_last_change_last_source (temp : reg → reg)
    (s d s' : reg) (sigma : moves reg)
    (h : temp_last temp (sigma ++ [(s, d)])) :
    temp_last temp (sigma ++ [(s', d)]) := by
  simpa [temp_last] using h

/-- `Parmov.temp_last_push`. -/
theorem temp_last_push (temp : reg → reg)
    (s₁ d₁ s₂ d₂ : reg) (sigma : moves reg)
    (h : temp_last temp ((s₂, d₂) :: sigma))
    (hs₁ : is_not_temp temp s₁) (hd₁ : is_not_temp temp d₁) :
    temp_last temp ((s₁, d₁) :: (s₂, d₂) :: sigma) := by
  unfold temp_last at h ⊢
  rw [List.reverse_cons] at h
  rw [List.reverse_cons]
  rw [List.reverse_cons]
  cases hr : List.reverse sigma ++ [(s₂, d₂)] with
  | nil =>
      have : List.reverse sigma ++ [(s₂, d₂)] ≠ [] := by simp
      exact (this hr).elim
  | cons p tl =>
      rw [hr] at h
      change is_not_temp temp p.2 ∧
        move_no_temp temp (tl ++ [(s₁, d₁)])
      change is_not_temp temp p.2 ∧ move_no_temp temp tl at h
      exact ⟨h.1, move_no_temp_append temp tl [(s₁, d₁)] h.2
        (move_no_temp_singleton temp s₁ d₁ hs₁ hd₁)⟩

/-- `Parmov.temp_last_pop`. -/
theorem temp_last_pop (temp : reg → reg)
    (s₁ d₁ : reg) (sigma : moves reg) (s₂ d₂ : reg)
    (h : temp_last temp ((s₁, d₁) :: sigma ++ [(s₂, d₂)])) :
    temp_last temp (sigma ++ [(s₂, d₂)]) := by
  simp only [List.cons_append] at h
  unfold temp_last at h ⊢
  rw [List.reverse_cons] at h
  cases hr : List.reverse (sigma ++ [(s₂, d₂)]) with
  | nil =>
      have : List.reverse (sigma ++ [(s₂, d₂)]) ≠ [] := by simp
      exact (this hr).elim
  | cons p tl =>
      rw [hr] at h
      refine ⟨h.1, ?_⟩
      intro s d hm
      exact h.2 s d (List.mem_append.mpr (Or.inl hm))

/-- `Parmov.is_path_pop`. -/
theorem is_path_pop (s d : reg) (m : moves reg)
    (h : is_path ((s, d) :: m)) : is_path m := by
  cases h
  assumption

/-- `Parmov.is_path_change_last_source`. -/
theorem is_path_change_last_source (s s' d : reg) (sigma : moves reg)
    (h : is_path (sigma ++ [(s, d)])) :
    is_path (sigma ++ [(s', d)]) := by
  induction sigma with
  | nil =>
      exact .is_path_cons s' d [] (by trivial) .is_path_nil
  | cons p sigma ih =>
      rcases p with ⟨s₀, d₀⟩
      cases h with
      | is_path_cons _ _ _ hfirst hpath =>
          refine .is_path_cons s₀ d₀ (sigma ++ [(s', d)]) ?_ (ih hpath)
          cases sigma with
          | nil => simpa [is_first_dest] using hfirst
          | cons p sigma => simpa [is_first_dest] using hfirst

/-- `Parmov.path_sources_dests`. -/
theorem path_sources_dests (s₀ d₀ : reg) (sigma : moves reg)
    (h : is_path (sigma ++ [(s₀, d₀)])) :
    srcs (sigma ++ [(s₀, d₀)]) ⊆
      s₀ :: dests (sigma ++ [(s₀, d₀)]) := by
  induction sigma with
  | nil =>
      intro x hx
      simp [srcs, dests] at hx ⊢
      exact Or.inl hx
  | cons p sigma ih =>
      rcases p with ⟨s, d⟩
      cases h with
      | is_path_cons _ _ _ hfirst hpath =>
          intro x hx
          change x ∈ s :: srcs (sigma ++ [(s₀, d₀)]) at hx
          change x ∈ s₀ :: d :: dests (sigma ++ [(s₀, d₀)])
          rcases List.mem_cons.mp hx with hx | hx
          · subst x
            apply List.mem_cons_of_mem s₀
            apply List.mem_cons_of_mem d
            cases sigma with
            | nil =>
                change s ∈ [d₀]
                simpa [is_first_dest] using hfirst
            | cons p sigma =>
                rcases p with ⟨s₁, d₁⟩
                change s ∈ d₁ :: dests (sigma ++ [(s₀, d₀)])
                exact List.mem_cons.mpr (Or.inl (by
                  simpa [is_first_dest] using hfirst))
          · have hi := ih hpath hx
            rcases List.mem_cons.mp hi with hi | hi
            · exact List.mem_cons.mpr (Or.inl hi)
            · exact List.mem_cons_of_mem s₀ (List.mem_cons_of_mem d hi)

/-- `Parmov.no_read_path`. -/
theorem no_read_path (d₁ : reg) (sigma : moves reg) (s₀ d₀ : reg)
    (hne : d₁ ≠ s₀) (hpath : is_path (sigma ++ [(s₀, d₀)]))
    (hnot : d₁ ∉ dests (sigma ++ [(s₀, d₀)])) :
    no_read (sigma ++ [(s₀, d₀)]) d₁ := by
  intro hsrc
  have hm := path_sources_dests s₀ d₀ sigma hpath hsrc
  rcases List.mem_cons.mp hm with heq | hdest
  · exact hne heq
  · exact hnot hdest

/-- `Parmov.notin_dests_cons`. -/
theorem notin_dests_cons (x s d : reg) (m : moves reg) :
    x ∉ dests ((s, d) :: m) ↔ x ≠ d ∧ x ∉ dests m := by
  simp [dests]

/-- `Parmov.notin_dests_append`. -/
theorem notin_dests_append (d : reg) (m₁ m₂ : moves reg) :
    d ∉ dests (m₁ ++ m₂) ↔ d ∉ dests m₁ ∧ d ∉ dests m₂ := by
  simp

/-! ## Semantics of state transitions -/

/-- `Parmov.statemove`. -/
def statemove (st : state reg) (e : env reg val) : env reg val :=
  match st with
  | .State mu sigma tau => exec_par (mu ++ sigma) (exec_seq_rev tau e)

/-- `Parmov.exec_par_outside`. -/
theorem exec_par_outside (m : moves reg) (e : env reg val) (r : reg)
    (hnot : r ∉ dests m) : exec_par m e r = e r := by
  induction m with
  | nil => rfl
  | cons p m ih =>
      rcases p with ⟨s, d⟩
      simp only [dests, List.map_cons, List.mem_cons, not_or] at hnot
      simp only [exec_par]
      rw [update_o d (e s) (exec_par m e) r hnot.1]
      exact ih hnot.2

/-- `Parmov.exec_par_lift`. -/
theorem exec_par_lift (m₁ : moves reg) (s d : reg) (m₂ : moves reg)
    (e : env reg val) (hnot : d ∉ dests m₁) :
    exec_par (m₁ ++ (s, d) :: m₂) e =
      exec_par ((s, d) :: m₁ ++ m₂) e := by
  induction m₁ with
  | nil => rfl
  | cons p m₁ ih =>
      rcases p with ⟨s₀, d₀⟩
      simp only [dests, List.map_cons, List.mem_cons, not_or] at hnot
      simp only [List.cons_append, exec_par]
      rw [ih hnot.2]
      exact update_commut d₀ _ d _ _ (Ne.symm hnot.1)

/-- `Parmov.exec_par_ident`. -/
theorem exec_par_ident (m₁ : moves reg) (r : reg) (m₂ : moves reg)
    (e : env reg val) (hmill : is_mill (m₁ ++ (r, r) :: m₂)) :
    exec_par (m₁ ++ (r, r) :: m₂) e = exec_par (m₁ ++ m₂) e := by
  have hm := (is_mill_append m₁ ((r, r) :: m₂)).mp hmill
  have hnot₁ : r ∉ dests m₁ :=
    (dests_disjoint_cons_right m₁ r r m₂).mp hm.2.2 |>.2
  have hnot₂ : r ∉ dests m₂ :=
    (is_mill_cons r r m₂).mp hm.2.1 |>.2
  rw [exec_par_lift m₁ r r m₂ e hnot₁]
  change update r (e r) (exec_par (m₁ ++ m₂) e) =
    exec_par (m₁ ++ m₂) e
  have hout : exec_par (m₁ ++ m₂) e r = e r :=
    exec_par_outside _ _ _ (by simpa using ⟨hnot₁, hnot₂⟩)
  rw [← hout, update_ident]

/-- `Parmov.exec_seq_app`. -/
@[simp] theorem exec_seq_app (m₁ m₂ : moves reg) (e : env reg val) :
    exec_seq (m₁ ++ m₂) e = exec_seq m₂ (exec_seq m₁ e) := by
  induction m₁ generalizing e with
  | nil => rfl
  | cons p m₁ ih =>
      rcases p with ⟨s, d⟩
      simp only [List.cons_append, exec_seq]
      exact ih (update d (e s) e)

/-- `Parmov.exec_seq_rev_app`. -/
@[simp] theorem exec_seq_rev_app (m₁ m₂ : moves reg) (e : env reg val) :
    exec_seq_rev (m₁ ++ m₂) e = exec_seq_rev m₁ (exec_seq_rev m₂ e) := by
  induction m₁ with
  | nil => rfl
  | cons p m₁ ih =>
      rcases p with ⟨s, d⟩
      simp only [List.cons_append, exec_seq_rev, ih]

/-- `Parmov.exec_seq_exec_seq_rev`. -/
theorem exec_seq_exec_seq_rev (m : moves reg) (e : env reg val) :
    exec_seq_rev m e = exec_seq m.reverse e := by
  induction m with
  | nil => rfl
  | cons p m ih =>
      rcases p with ⟨s, d⟩
      simp only [exec_seq_rev, List.reverse_cons, exec_seq_app, exec_seq]
      rw [ih]

/-- `Parmov.exec_seq_rev_exec_seq`. -/
theorem exec_seq_rev_exec_seq (m : moves reg) (e : env reg val) :
    exec_seq m e = exec_seq_rev m.reverse e := by
  rw [exec_seq_exec_seq_rev, List.reverse_reverse]

/-- `Parmov.exec_par_update_no_read`. -/
theorem exec_par_update_no_read (s d : reg) (m : moves reg) (e : env reg val)
    (hnr : no_read m d) (hnot : d ∉ dests m) :
    exec_par m (update d (e s) e) = update d (e s) (exec_par m e) := by
  induction m with
  | nil => rfl
  | cons p m ih =>
      rcases p with ⟨s₀, d₀⟩
      simp only [no_read, srcs, List.map_cons, List.mem_cons, not_or] at hnr
      simp only [dests, List.map_cons, List.mem_cons, not_or] at hnot
      simp only [exec_par]
      rw [ih hnr.2 hnot.2]
      have hs : update d (e s) e s₀ = e s₀ :=
        update_o d (e s) e s₀ (Ne.symm hnr.1)
      rw [hs, update_commut d₀ _ d _ _ (Ne.symm hnot.1)]

/-- `Parmov.exec_par_append_eq`. -/
theorem exec_par_append_eq (m₁ m₂ m₃ : moves reg)
    (e₂ e₃ : env reg val) (heq : exec_par m₂ e₂ = exec_par m₃ e₃)
    (hsrc : ∀ r, r ∈ srcs m₁ → e₂ r = e₃ r) :
    exec_par (m₁ ++ m₂) e₂ = exec_par (m₁ ++ m₃) e₃ := by
  induction m₁ with
  | nil => exact heq
  | cons p m₁ ih =>
      rcases p with ⟨s, d⟩
      simp only [List.cons_append, exec_par]
      have hs : e₂ s = e₃ s := hsrc s (by
        change s ∈ s :: srcs m₁
        exact List.mem_cons_self)
      rw [hs]
      congr 1
      apply ih
      intro r hr
      apply hsrc r
      change r ∈ s :: srcs m₁
      exact List.mem_cons_of_mem s hr

/-- `Parmov.exec_par_combine`. -/
theorem exec_par_combine (e : env reg val) (sl dl : List reg)
    (hlen : sl.length = dl.length) (hnr : ListNorepet dl) :
    let e' := exec_par (List.zip sl dl) e
    (dl.map e' = sl.map e) ∧ (∀ l, l ∉ dl → e' l = e l) := by
  induction sl generalizing dl with
  | nil =>
      cases dl <;> simp_all [exec_par]
  | cons s sl ih =>
      cases dl with
      | nil => simp at hlen
      | cons d dl =>
          cases hnr with
          | cons hd hnr =>
              simp only [List.length_cons, Nat.succ.injEq] at hlen
              obtain ⟨hmaps, hout⟩ := ih dl hlen hnr
              change
                (update d (e s) (exec_par (List.zip sl dl) e) d ::
                  dl.map (update d (e s) (exec_par (List.zip sl dl) e))) =
                    e s :: sl.map e ∧
                (∀ l, l ∉ d :: dl →
                  update d (e s) (exec_par (List.zip sl dl) e) l = e l)
              constructor
              · rw [update_s]
                congr 1
                rw [← hmaps]
                apply List.map_congr_left
                intro x hx
                exact update_o d (e s) _ x (fun heq => hd (heq ▸ hx))
              · intro l hl
                have hparts : l ≠ d ∧ l ∉ dl := by simpa using hl
                rw [update_o d (e s) _ l hparts.1]
                exact hout l hparts.2

/-- `Parmov.env_equiv`. -/
def env_equiv (temp : reg → reg) (e₁ e₂ : env reg val) : Prop :=
  ∀ r, is_not_temp temp r → e₁ r = e₂ r

theorem env_equiv_refl (temp : reg → reg) (e : env reg val) :
    env_equiv temp e e := fun _ _ => rfl

theorem env_equiv_refl' (temp : reg → reg) (e₁ e₂ : env reg val)
    (h : e₁ = e₂) : env_equiv temp e₁ e₂ := by
  subst e₂
  exact env_equiv_refl temp e₁

theorem env_equiv_sym (temp : reg → reg) (e₁ e₂ : env reg val)
    (h : env_equiv temp e₁ e₂) : env_equiv temp e₂ e₁ :=
  fun r hr => (h r hr).symm

theorem env_equiv_trans (temp : reg → reg) (e₁ e₂ e₃ : env reg val)
    (h₁ : env_equiv temp e₁ e₂) (h₂ : env_equiv temp e₂ e₃) :
    env_equiv temp e₁ e₃ :=
  fun r hr => (h₁ r hr).trans (h₂ r hr)

/-- `Parmov.exec_par_env_equiv`. -/
theorem exec_par_env_equiv (temp : reg → reg) (m : moves reg)
    (e₁ e₂ : env reg val) (hnt : move_no_temp temp m)
    (heq : env_equiv temp e₁ e₂) :
    env_equiv temp (exec_par m e₁) (exec_par m e₂) := by
  revert e₁ e₂
  induction m with
  | nil =>
      intro e₁ e₂ heq
      exact heq
  | cons p m ih =>
      rcases p with ⟨s, d⟩
      intro e₁ e₂ heq r hr
      simp only [exec_par, update]
      split
      · exact heq s (hnt s d (by simp) |>.1)
      · exact ih
          (fun s' d' hm => hnt s' d' (List.mem_cons_of_mem _ hm))
          e₁ e₂ heq r hr

private theorem listNorepet_remove_middle {A : Type w}
    (l₁ : List A) (a : A) (l₂ : List A)
    (h : ListNorepet (l₁ ++ a :: l₂)) : ListNorepet (l₁ ++ l₂) := by
  induction l₁ with
  | nil =>
      cases h with
      | cons _ htail => exact htail
  | cons b l₁ ih =>
      cases h with
      | cons hnot htail =>
          refine .cons ?_ (ih htail)
          intro hm
          apply hnot
          rcases List.mem_append.mp hm with hm | hm
          · exact List.mem_append.mpr (Or.inl hm)
          · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem a hm))

private theorem listNorepet_iff_nodup {A : Type w} (l : List A) :
    ListNorepet l ↔ l.Nodup := by
  induction l with
  | nil =>
      constructor
      · intro _; exact .nil
      · intro _; exact .nil
  | cons a l ih =>
      constructor
      · intro h
        cases h with
        | cons hnot htail => exact List.nodup_cons.mpr ⟨hnot, ih.mp htail⟩
      · intro h
        obtain ⟨hnot, htail⟩ := List.nodup_cons.mp h
        exact .cons hnot (ih.mpr htail)

private theorem is_mill_perm {m₁ m₂ : moves reg} (hp : m₁.Perm m₂)
    (h : is_mill m₁) : is_mill m₂ := by
  apply (listNorepet_iff_nodup (dests m₂)).mpr
  exact (hp.map Prod.snd).nodup ((listNorepet_iff_nodup (dests m₁)).mp h)

private theorem is_mill_remove_middle (m₁ : moves reg) (s d : reg)
    (m₂ : moves reg) (h : is_mill (m₁ ++ (s, d) :: m₂)) :
    is_mill (m₁ ++ m₂) := by
  have h' : ListNorepet (dests m₁ ++ d :: dests m₂) := by
    simpa [is_mill, dests] using h
  have hr := listNorepet_remove_middle (dests m₁) d (dests m₂) h'
  simpa [is_mill, dests] using hr

private theorem move_no_temp_remove_middle (temp : reg → reg)
    (m₁ : moves reg) (s d : reg) (m₂ : moves reg)
    (h : move_no_temp temp (m₁ ++ (s, d) :: m₂)) :
    move_no_temp temp (m₁ ++ m₂) := by
  intro s' d' hm
  apply h s' d'
  rcases List.mem_append.mp hm with hm | hm
  · exact List.mem_append.mpr (Or.inl hm)
  · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem (s, d) hm))

private theorem perm_move_middle_right (m₁ m₂ m₃ : moves reg)
    (x : reg × reg) :
    List.Perm ((m₁ ++ x :: m₂) ++ m₃)
      ((m₁ ++ m₂) ++ x :: m₃) := by
  have hx : List.Perm (x :: m₂) (m₂ ++ [x]) :=
    (List.perm_append_singleton x m₂).symm
  have hp := List.Perm.append (List.Perm.refl m₁)
    (List.Perm.append hx (List.Perm.refl m₃))
  simpa [List.append_assoc] using hp

/-! ### Preservation of well-formedness -/

/-- `Parmov.transition_preserves_wf`. -/
theorem transition_preserves_wf (temp : reg → reg) {st st' : state reg}
    (htr : transition temp st st') (hwf : state_wf temp st) :
    state_wf temp st' := by
  cases htr with
  | tr_nop mu₁ r mu₂ sigma tau =>
      cases hwf with
      | state_wf_intro _ _ _ hmill hnt htemp hpath =>
          refine .state_wf_intro _ _ _ ?_ ?_ htemp hpath
          · have hr := is_mill_remove_middle mu₁ r r (mu₂ ++ sigma)
              (by simpa [List.append_assoc] using hmill)
            simpa [List.append_assoc] using hr
          · exact move_no_temp_remove_middle temp mu₁ r r mu₂ hnt
  | tr_start mu₁ s d mu₂ tau =>
      cases hwf with
      | state_wf_intro _ _ _ hmill hnt _ _ =>
          have hntMove := hnt s d (List.mem_append.mpr
            (Or.inr (List.mem_cons_self)))
          refine .state_wf_intro _ _ _ ?_ ?_ ?_ ?_
          · apply is_mill_perm (perm_move_middle_right mu₁ mu₂ [] (s, d))
            simpa using hmill
          · exact move_no_temp_remove_middle temp mu₁ s d mu₂ hnt
          · simpa [temp_last, move_no_temp] using hntMove.2
          · exact .is_path_cons s d [] (by trivial) .is_path_nil
  | tr_push mu₁ d r mu₂ s sigma tau =>
      cases hwf with
      | state_wf_intro _ _ _ hmill hnt htemp hpath =>
          have hntMove := hnt d r (List.mem_append.mpr
            (Or.inr (List.mem_cons_self)))
          refine .state_wf_intro _ _ _ ?_ ?_ ?_ ?_
          · exact is_mill_perm
              (perm_move_middle_right mu₁ mu₂ ((s, d) :: sigma) (d, r))
              (by simpa [List.append_assoc] using hmill)
          · exact move_no_temp_remove_middle temp mu₁ d r mu₂ hnt
          · exact temp_last_push temp d r s d sigma htemp hntMove.1 hntMove.2
          · exact .is_path_cons d r ((s, d) :: sigma)
              (by simp [is_first_dest]) hpath
  | tr_loop mu sigma s d tau =>
      cases hwf with
      | state_wf_intro _ _ _ hmill hnt htemp hpath =>
          refine .state_wf_intro _ _ _ ?_ hnt ?_ ?_
          · simpa [is_mill, dests] using hmill
          · exact temp_last_change_last_source temp s d (temp s) sigma htemp
          · exact is_path_change_last_source s (temp s) d sigma hpath
  | tr_pop mu s₀ d₀ s₁ d₁ sigma tau hnr hne =>
      cases hwf with
      | state_wf_intro _ _ _ hmill hnt htemp hpath =>
          refine .state_wf_intro _ _ _ ?_ hnt ?_ ?_
          · apply is_mill_remove_middle mu s₁ d₁ (sigma ++ [(s₀, d₀)])
            simpa [List.append_assoc] using hmill
          · exact temp_last_pop temp s₁ d₁ sigma s₀ d₀ htemp
          · exact is_path_pop s₁ d₁ _ hpath
  | tr_last mu s d tau hnr =>
      cases hwf with
      | state_wf_intro _ _ _ hmill hnt _ _ =>
          refine .state_wf_intro _ _ _ ?_ hnt (by trivial) .is_path_nil
          simpa using is_mill_remove_middle mu s d [] (by simpa using hmill)

/-- `Parmov.transitions_preserve_wf`. -/
theorem transitions_preserve_wf (temp : reg → reg) {st st' : state reg}
    (htrs : transitions temp st st') (hwf : state_wf temp st) :
    state_wf temp st' := by
  induction htrs with
  | refl => exact hwf
  | step h => exact transition_preserves_wf temp h hwf
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hwf)

private theorem is_mill_middle_notin (m₁ : moves reg) (s d : reg)
    (m₂ : moves reg) (h : is_mill (m₁ ++ (s, d) :: m₂)) :
    d ∉ dests (m₁ ++ m₂) := by
  have hs := (is_mill_append m₁ ((s, d) :: m₂)).mp h
  have hleft : d ∉ dests m₁ :=
    ((dests_disjoint_cons_right m₁ s d m₂).mp hs.2.2).2
  have hright : d ∉ dests m₂ := ((is_mill_cons s d m₂).mp hs.2.1).2
  simpa using ⟨hleft, hright⟩

private theorem exec_par_perm {m₁ m₂ : moves reg} (hp : m₁.Perm m₂)
    (e : env reg val) (hmill : is_mill m₁) :
    exec_par m₁ e = exec_par m₂ e := by
  induction hp with
  | nil => rfl
  | cons x hp ih =>
      rcases x with ⟨s, d⟩
      have htail := (is_mill_cons s d _).mp hmill |>.1
      simp only [exec_par]
      rw [ih htail]
  | swap x y l =>
      rcases x with ⟨sx, dx⟩
      rcases y with ⟨sy, dy⟩
      have hdy : dy ≠ dx := by
        have h := (is_mill_cons sy dy ((sx, dx) :: l)).mp hmill |>.2
        have hp : dy ≠ dx ∧ dy ∉ dests l := by simpa [dests] using h
        exact hp.1
      simp only [exec_par]
      exact update_commut dy (e sy) dx (e sx) (exec_par l e) hdy
  | trans hp₁ hp₂ ih₁ ih₂ =>
      exact (ih₁ hmill).trans (ih₂ (is_mill_perm hp₁ hmill))

/-- `Parmov.transition_preserves_semantics`. -/
theorem transition_preserves_semantics (temp : reg → reg)
    {st st' : state reg} (e : env reg val) (htr : transition temp st st')
    (hwf : state_wf temp st) :
    env_equiv temp (statemove st' e) (statemove st e) := by
  cases htr with
  | tr_nop mu₁ r mu₂ sigma tau =>
      cases hwf with
      | state_wf_intro _ _ _ hmill _ _ _ =>
          apply env_equiv_refl' temp
          symm
          simp only [statemove]
          simpa [List.append_assoc] using
            (exec_par_ident mu₁ r (mu₂ ++ sigma) (exec_seq_rev tau e)
              (by simpa [List.append_assoc] using hmill))
  | tr_start mu₁ s d mu₂ tau =>
      cases hwf with
      | state_wf_intro _ _ _ hmill _ _ _ =>
          apply env_equiv_refl' temp
          symm
          exact exec_par_perm (perm_move_middle_right mu₁ mu₂ [] (s, d))
            (exec_seq_rev tau e) (by simpa using hmill)
  | tr_push mu₁ d r mu₂ s sigma tau =>
      cases hwf with
      | state_wf_intro _ _ _ hmill _ _ _ =>
          apply env_equiv_refl' temp
          symm
          exact exec_par_perm
            (perm_move_middle_right mu₁ mu₂ ((s, d) :: sigma) (d, r))
            (exec_seq_rev tau e) (by simpa [List.append_assoc] using hmill)
  | tr_loop mu sigma s d tau =>
      cases hwf with
      | state_wf_intro _ _ _ hmill hnt htemp _ =>
          let e₁ := exec_seq_rev tau e
          let e₂ := update (temp s) (e₁ s) e₁
          have hmill' : is_mill ((mu ++ sigma) ++ [(s, d)]) := by
            simpa [List.append_assoc] using hmill
          have hnot : d ∉ dests (mu ++ sigma) :=
            by simpa using is_mill_middle_notin (mu ++ sigma) s d [] hmill'
          have htemp' : is_not_temp temp d ∧
              move_no_temp temp sigma.reverse := by
            simpa [temp_last] using htemp
          have hntBase : move_no_temp temp (mu ++ sigma) :=
            move_no_temp_append temp mu sigma hnt
              (move_no_temp_rev temp sigma htemp'.2)
          have he₂ : env_equiv temp e₂ e₁ := by
            intro r hr
            exact update_o (temp s) (e₁ s) e₁ r (hr s)
          have hbase : env_equiv temp
              (exec_par (mu ++ sigma) e₂) (exec_par (mu ++ sigma) e₁) :=
            exec_par_env_equiv temp (mu ++ sigma) e₂ e₁ hntBase he₂
          simp only [statemove, exec_seq_rev, ← List.append_assoc]
          change env_equiv temp
            (exec_par ((mu ++ sigma) ++ [(temp s, d)]) e₂)
            (exec_par ((mu ++ sigma) ++ [(s, d)]) e₁)
          rw [exec_par_lift (mu ++ sigma) (temp s) d [] e₂ hnot]
          rw [exec_par_lift (mu ++ sigma) s d [] e₁ hnot]
          intro r hr
          simp only [List.append_nil]
          change update d (e₂ (temp s)) (exec_par (mu ++ sigma) e₂) r =
            update d (e₁ s) (exec_par (mu ++ sigma) e₁) r
          have hsave : e₂ (temp s) = e₁ s := update_s _ _ _
          rw [hsave]
          by_cases hrd : r = d
          · subst r; simp
          · rw [update_o d _ _ r hrd, update_o d _ _ r hrd]
            exact hbase r hr
  | tr_pop mu s₀ d₀ s₁ d₁ sigma tau hnr hne =>
      cases hwf with
      | state_wf_intro _ _ _ hmill _ _ hpath =>
          let e₁ := exec_seq_rev tau e
          let e₂ := update d₁ (e₁ s₁) e₁
          have hmill' : is_mill (mu ++ (s₁, d₁) ::
              (sigma ++ [(s₀, d₀)])) := by
            simpa [List.append_assoc] using hmill
          have hnotAll : d₁ ∉ dests (mu ++ (sigma ++ [(s₀, d₀)])) :=
            is_mill_middle_notin mu s₁ d₁ (sigma ++ [(s₀, d₀)]) hmill'
          have hnotTail : d₁ ∉ dests (sigma ++ [(s₀, d₀)]) := by
            intro hm
            apply hnotAll
            rw [dests_append]
            exact List.mem_append.mpr (Or.inr hm)
          have hpathTail : is_path (sigma ++ [(s₀, d₀)]) :=
            is_path_pop s₁ d₁ _ hpath
          have hnrTail : no_read (sigma ++ [(s₀, d₀)]) d₁ :=
            no_read_path d₁ sigma s₀ d₀ hne hpathTail hnotTail
          apply env_equiv_refl' temp
          simp only [statemove, exec_seq_rev]
          change exec_par (mu ++ (sigma ++ [(s₀, d₀)])) e₂ =
            exec_par (mu ++ ((s₁, d₁) :: sigma ++ [(s₀, d₀)])) e₁
          apply exec_par_append_eq mu (sigma ++ [(s₀, d₀)])
            ((s₁, d₁) :: sigma ++ [(s₀, d₀)]) e₂ e₁
          · exact exec_par_update_no_read s₁ d₁
              (sigma ++ [(s₀, d₀)]) e₁ hnrTail hnotTail
          · intro r hr
            exact update_o d₁ (e₁ s₁) e₁ r (fun heq =>
              hnr (heq ▸ hr))
  | tr_last mu s d tau hnr =>
      cases hwf with
      | state_wf_intro _ _ _ _ _ _ _ =>
          let e₁ := exec_seq_rev tau e
          let e₂ := update d (e₁ s) e₁
          apply env_equiv_refl' temp
          simp only [statemove, exec_seq_rev, List.append_nil]
          change exec_par mu e₂ = exec_par (mu ++ [(s, d)]) e₁
          have heq := exec_par_append_eq mu [] [(s, d)] e₂ e₁
            (by rfl) (by
              intro r hr
              exact update_o d (e₁ s) e₁ r (fun heq => hnr (heq ▸ hr)))
          simpa using heq

/-- `Parmov.transitions_preserve_semantics`. -/
theorem transitions_preserve_semantics (temp : reg → reg)
    {st st' : state reg} (e : env reg val) (htrs : transitions temp st st')
    (hwf : state_wf temp st) :
    env_equiv temp (statemove st' e) (statemove st e) := by
  induction htrs with
  | refl => exact env_equiv_refl temp _
  | step h => exact transition_preserves_semantics temp e h hwf
  | @trans x y z h₁ h₂ ih₁ ih₂ =>
      have hwy := transitions_preserve_wf temp h₁ hwf
      exact env_equiv_trans temp _ _ _ (ih₂ hwy) (ih₁ hwf)

/-- `Parmov.state_wf_start`. -/
theorem state_wf_start (temp : reg → reg) (mu : moves reg)
    (hnt : move_no_temp temp mu) (hmill : is_mill mu) :
    state_wf temp (.State mu [] []) := by
  refine .state_wf_intro mu [] [] (by simpa using hmill) hnt ?_ .is_path_nil
  trivial

/-- `Parmov.transitions_correctness`. -/
theorem transitions_correctness (temp : reg → reg) (mu tau : moves reg)
    (hnt : move_no_temp temp mu) (hmill : is_mill mu)
    (htrs : transitions temp (.State mu [] []) (.State [] [] tau))
    (e : env reg val) :
    env_equiv temp (exec_seq tau.reverse e) (exec_par mu e) := by
  have h := transitions_preserve_semantics temp e htrs
    (state_wf_start temp mu hnt hmill)
  simp only [statemove, List.append_nil, exec_seq_rev] at h
  change env_equiv temp (exec_seq_rev tau e) (exec_par mu e) at h
  rw [exec_seq_exec_seq_rev] at h
  exact h

/-! ## Deterministic transitions and the executable step -/

/-- `Parmov.dtransition`. -/
inductive dtransition (temp : reg → reg) : state reg → state reg → Prop where
  | dtr_nop (r : reg) (mu tau : moves reg) :
      dtransition temp (.State ((r, r) :: mu) [] tau) (.State mu [] tau)
  | dtr_start (s d : reg) (mu tau : moves reg) (hne : s ≠ d) :
      dtransition temp (.State ((s, d) :: mu) [] tau)
        (.State mu [(s, d)] tau)
  | dtr_push (mu₁ : moves reg) (d r : reg) (mu₂ : moves reg)
      (s : reg) (sigma tau : moves reg) (hnr : no_read mu₁ d) :
      dtransition temp (.State (mu₁ ++ (d, r) :: mu₂) ((s, d) :: sigma) tau)
        (.State (mu₁ ++ mu₂) ((d, r) :: (s, d) :: sigma) tau)
  | dtr_loop_pop (mu : moves reg) (s r₀ d : reg) (sigma tau : moves reg)
      (hnr : no_read mu r₀) :
      dtransition temp (.State mu ((s, r₀) :: sigma ++ [(r₀, d)]) tau)
        (.State mu (sigma ++ [(temp r₀, d)])
          ((s, r₀) :: (r₀, temp r₀) :: tau))
  | dtr_pop (mu : moves reg) (s₀ d₀ s₁ d₁ : reg)
      (sigma tau : moves reg) (hnr : no_read mu d₁) (hne : d₁ ≠ s₀) :
      dtransition temp (.State mu ((s₁, d₁) :: sigma ++ [(s₀, d₀)]) tau)
        (.State mu (sigma ++ [(s₀, d₀)]) ((s₁, d₁) :: tau))
  | dtr_last (mu : moves reg) (s d : reg) (tau : moves reg)
      (hnr : no_read mu d) :
      dtransition temp (.State mu [(s, d)] tau) (.State mu [] ((s, d) :: tau))

/-- `Parmov.dtransitions`. -/
abbrev dtransitions (temp : reg → reg) := ReflTrans (dtransition temp)

/-- `Parmov.transition_determ`. -/
theorem transition_determ (temp : reg → reg) {st st' : state reg}
    (htr : dtransition temp st st') (hwf : state_wf temp st) :
    transitions temp st st' := by
  cases htr with
  | dtr_nop r mu tau =>
      exact .step (.tr_nop [] r mu [] tau)
  | dtr_start s d mu tau hne =>
      exact .step (.tr_start [] s d mu tau)
  | dtr_push mu₁ d r mu₂ s sigma tau hnr =>
      exact .step (.tr_push mu₁ d r mu₂ s sigma tau)
  | dtr_loop_pop mu s r₀ d sigma tau hnr =>
      have hrtemp : r₀ ≠ temp r₀ := by
        cases hwf with
        | state_wf_intro _ _ _ _ _ htemp _ =>
            have ht : is_not_temp temp d ∧
                move_no_temp temp (((s, r₀) :: sigma).reverse) := by
              simpa [temp_last, List.cons_append] using htemp
            have hp := ht.2 s r₀ (List.mem_reverse.mpr (by simp))
            exact hp.2 r₀
      apply ReflTrans.trans
      · exact .step (.tr_loop mu ((s, r₀) :: sigma) r₀ d tau)
      · exact .step (.tr_pop mu (temp r₀) d s r₀ sigma
          ((r₀, temp r₀) :: tau) hnr hrtemp)
  | dtr_pop mu s₀ d₀ s₁ d₁ sigma tau hnr hne =>
      exact .step (.tr_pop mu s₀ d₀ s₁ d₁ sigma tau hnr hne)
  | dtr_last mu s d tau hnr =>
      exact .step (.tr_last mu s d tau hnr)

/-- `Parmov.transitions_determ`. -/
theorem transitions_determ (temp : reg → reg) {st st' : state reg}
    (htrs : dtransitions temp st st') (hwf : state_wf temp st) :
    transitions temp st st' := by
  induction htrs with
  | refl => exact .refl _
  | step h => exact transition_determ temp h hwf
  | @trans x y z h₁ h₂ ih₁ ih₂ =>
      have ht₁ := ih₁ hwf
      have hwy := transitions_preserve_wf temp ht₁ hwf
      exact .trans ht₁ (ih₂ hwy)

/-- `Parmov.dtransitions_correctness`. -/
theorem dtransitions_correctness (temp : reg → reg) (mu tau : moves reg)
    (hnt : move_no_temp temp mu) (hmill : is_mill mu)
    (htrs : dtransitions temp (.State mu [] []) (.State [] [] tau))
    (e : env reg val) :
    env_equiv temp (exec_seq tau.reverse e) (exec_par mu e) :=
  transitions_correctness temp mu tau hnt hmill
    (transitions_determ temp htrs (state_wf_start temp mu hnt hmill)) e

/-- `Parmov.split_move`. -/
def split_move (m : moves reg) (r : reg) : Option (moves reg × reg × moves reg) :=
  match m with
  | [] => none
  | (s, d) :: tl =>
      if s = r then some ([], d, tl)
      else
        match split_move tl r with
        | none => none
        | some (before, d', after) => some ((s, d) :: before, d', after)

/-- `Parmov.is_last_source`. -/
def is_last_source (r : reg) : moves reg → Bool
  | [] => false
  | [(s, _)] => decide (s = r)
  | _ :: tl => is_last_source r tl

/-- `Parmov.replace_last_source`. -/
def replace_last_source (r : reg) : moves reg → moves reg
  | [] => []
  | [(_, d)] => [(r, d)]
  | sd :: tl => sd :: replace_last_source r tl

/-- `Parmov.final_state`. -/
def final_state : state reg → Bool
  | .State [] [] _ => true
  | _ => false

/-- One executable deterministic rewrite (`Parmov.parmove_step`). -/
def parmove_step (temp : reg → reg) : state reg → state reg
  | .State [] [] tau => .State [] [] tau
  | .State ((s, d) :: tl) [] tau =>
      if s = d then .State tl [] tau else .State tl [(s, d)] tau
  | .State mu ((s, d) :: b) tau =>
      match split_move mu d with
      | some (mu₁, r, mu₂) =>
          .State (mu₁ ++ mu₂) ((d, r) :: (s, d) :: b) tau
      | none =>
          match b with
          | [] => .State mu [] ((s, d) :: tau)
          | _ :: _ =>
              if is_last_source d b then
                .State mu (replace_last_source (temp d) b)
                  ((s, d) :: (d, temp d) :: tau)
              else .State mu b ((s, d) :: tau)

/-- `Parmov.split_move_charact`. -/
theorem split_move_charact (m : moves reg) (r : reg) :
    match split_move m r with
    | some (before, d, after) =>
        m = before ++ (r, d) :: after ∧ no_read before r
    | none => no_read m r := by
  induction m with
  | nil => simp [split_move, no_read, srcs]
  | cons p m ih =>
      rcases p with ⟨s, d⟩
      simp only [split_move]
      by_cases hsr : s = r
      · subst s
        simp [no_read, srcs]
      · simp only [hsr, ↓reduceIte]
        have hi := ih
        cases hs : split_move m r with
        | none =>
            rw [hs] at hi
            intro hm
            change r ∈ s :: srcs m at hm
            rcases List.mem_cons.mp hm with heq | hm
            · exact hsr heq.symm
            · exact hi hm
        | some result =>
            rcases result with ⟨before, d', after⟩
            rw [hs] at hi
            rcases hi with ⟨rfl, hnr⟩
            refine ⟨rfl, ?_⟩
            intro hm
            change r ∈ s :: srcs before at hm
            rcases List.mem_cons.mp hm with heq | hm
            · exact hsr heq.symm
            · exact hnr hm

private theorem is_last_source_append (r s d : reg) (m : moves reg) :
    is_last_source r (m ++ [(s, d)]) = decide (s = r) := by
  induction m with
  | nil => simp [is_last_source]
  | cons p m ih =>
      rcases p with ⟨s₀, d₀⟩
      cases m with
      | nil => simp [is_last_source]
      | cons p m => simpa [is_last_source] using ih

/-- `Parmov.is_last_source_charact`. -/
theorem is_last_source_charact (r s d : reg) (m : moves reg) :
    if is_last_source r (m ++ [(s, d)]) then s = r else s ≠ r := by
  rw [is_last_source_append]
  by_cases h : s = r <;> simp [h]

/-- `Parmov.replace_last_source_charact`. -/
theorem replace_last_source_charact (s d s' : reg) (m : moves reg) :
    replace_last_source s' (m ++ [(s, d)]) = m ++ [(s', d)] := by
  induction m with
  | nil => simp [replace_last_source]
  | cons p m ih =>
      rcases p with ⟨s₀, d₀⟩
      cases m with
      | nil => simp [replace_last_source]
      | cons p m => simpa [replace_last_source] using ih

private theorem parmove_step_no_source (temp : reg → reg)
    (mu : moves reg) (s d : reg) (b tau : moves reg)
    (hsplit : split_move mu d = none) (hnr : no_read mu d) :
    dtransition temp (.State mu ((s, d) :: b) tau)
      (parmove_step temp (.State mu ((s, d) :: b) tau)) := by
  cases b with
  | nil =>
      simpa [parmove_step, hsplit] using dtransition.dtr_last mu s d tau hnr
  | cons p b =>
      let tail := p :: b
      obtain hnil | ⟨pre, last, htail⟩ := List.eq_nil_or_concat tail
      · simp [tail] at hnil
      · rcases last with ⟨s₀, d₀⟩
        have htail' : tail = pre ++ [(s₀, d₀)] := by simpa using htail
        cases hb : is_last_source d tail with
        | false =>
            have hne : d ≠ s₀ := by
              have hc := is_last_source_charact d s₀ d₀ pre
              rw [← htail', hb] at hc
              exact Ne.symm hc
            have hdt := dtransition.dtr_pop (temp := temp)
              mu s₀ d₀ s d pre tau hnr hne
            simp only [parmove_step, hsplit]
            rw [show is_last_source d (p :: b) = false from hb]
            rw [show (p :: b) = tail from rfl, htail']
            simpa [List.append_assoc] using hdt
        | true =>
            have heq : s₀ = d := by
              have hc := is_last_source_charact d s₀ d₀ pre
              rw [← htail', hb] at hc
              exact hc
            subst s₀
            have hdt := dtransition.dtr_loop_pop (temp := temp)
              mu s d d₀ pre tau hnr
            simp only [parmove_step, hsplit]
            rw [show is_last_source d (p :: b) = true from hb]
            rw [show (p :: b) = tail from rfl, htail',
              replace_last_source_charact]
            simpa [List.append_assoc] using hdt

/-- `Parmov.parmove_step_compatible`. -/
theorem parmove_step_compatible (temp : reg → reg) (st : state reg)
    (hfinal : final_state st = false) :
    dtransition temp st (parmove_step temp st) := by
  cases st with
  | State mu sigma tau =>
      cases mu with
      | nil =>
          cases sigma with
          | nil => simp [final_state] at hfinal
          | cons p b =>
              rcases p with ⟨s, d⟩
              exact parmove_step_no_source temp [] s d b tau rfl (by
                simp [no_read, srcs])
      | cons p mu =>
          rcases p with ⟨s, d⟩
          cases sigma with
          | nil =>
              by_cases heq : s = d
              · subst d
                simpa [parmove_step] using dtransition.dtr_nop s mu tau
              · simpa [parmove_step, heq] using
                  dtransition.dtr_start s d mu tau heq
          | cons p' b =>
              rcases p' with ⟨ss, sd⟩
              have hc := split_move_charact ((s, d) :: mu) sd
              cases hs : split_move ((s, d) :: mu) sd with
              | some result =>
                  rcases result with ⟨before, r, after⟩
                  rw [hs] at hc
                  rcases hc with ⟨hmu, hnr⟩
                  rw [hmu] at hs ⊢
                  simpa [parmove_step, hs] using
                    dtransition.dtr_push before sd r after ss b tau hnr
              | none =>
                  rw [hs] at hc
                  exact parmove_step_no_source temp ((s, d) :: mu)
                    ss sd b tau hs hc

/-- Termination measure for `parmove_aux` (`Parmov.measure`). -/
def measure : state reg → Nat
  | .State mu sigma _ => 2 * mu.length + sigma.length

/-- `Parmov.measure_decreasing_1`. -/
theorem measure_decreasing_1 (temp : reg → reg) {st st' : state reg}
    (htr : dtransition temp st st') : measure st' < measure st := by
  cases htr <;> simp [measure, List.length_append] <;> omega

/-- `Parmov.measure_decreasing_2`. -/
theorem measure_decreasing_2 (temp : reg → reg) (st : state reg)
    (hfinal : final_state st = false) :
    measure (parmove_step temp st) < measure st :=
  measure_decreasing_1 temp (parmove_step_compatible temp st hfinal)

/-- The terminating executable iterator (`Parmov.parmove_aux`). -/
def parmove_aux (temp : reg → reg) (st : state reg) : moves reg :=
  if _h : final_state st = true then
    match st with
    | .State _ _ tau => tau
  else
    parmove_aux temp (parmove_step temp st)
termination_by measure st
decreasing_by
  apply measure_decreasing_2 temp st
  cases hf : final_state st <;> simp_all

/-- `Parmov.parmove_aux_transitions`. -/
theorem parmove_aux_transitions (temp : reg → reg) (st : state reg) :
    dtransitions temp st (.State [] [] (parmove_aux temp st)) := by
  rw [parmove_aux]
  split
  · rename_i hfinal
    cases st with
    | State mu sigma tau =>
        cases mu with
        | nil =>
            cases sigma with
            | nil => exact .refl _
            | cons p sigma => simp [final_state] at hfinal
        | cons p mu => simp [final_state] at hfinal
  · rename_i hfinal
    have hf : final_state st = false := by
      cases h : final_state st <;> simp_all
    exact .trans (.step (parmove_step_compatible temp st hf))
      (parmove_aux_transitions temp (parmove_step temp st))
termination_by measure st
decreasing_by exact measure_decreasing_2 temp st hf

/-- The compiled elementary move sequence (`Parmov.parmove`). -/
def parmove (temp : reg → reg) (mu : moves reg) : moves reg :=
  (parmove_aux temp (.State mu [] [])).reverse

/-- Main semantic correctness theorem (`Parmov.parmove_correctness`). -/
theorem parmove_correctness (temp : reg → reg) (mu : moves reg)
    (hnt : move_no_temp temp mu) (hmill : is_mill mu) (e : env reg val) :
    env_equiv temp (exec_seq (parmove temp mu) e) (exec_par mu e) := by
  unfold parmove
  apply dtransitions_correctness temp mu (parmove_aux temp (.State mu [] []))
    hnt hmill (parmove_aux_transitions temp (.State mu [] [])) e

/-- Two-list presentation of parallel moves (`Parmov.parmove2`). -/
def parmove2 (temp : reg → reg) (sl dl : List reg) : moves reg :=
  parmove temp (List.zip sl dl)

/-- `Parmov.parmove2_correctness`. -/
theorem parmove2_correctness (temp : reg → reg) (sl dl : List reg)
    (hlen : sl.length = dl.length) (hnr : ListNorepet dl)
    (hsrc : ∀ r, r ∈ sl → is_not_temp temp r)
    (hdst : ∀ r, r ∈ dl → is_not_temp temp r)
    (e : env reg val) :
    let e' := exec_seq (parmove2 temp sl dl) e
    dl.map e' = sl.map e ∧
      ∀ r, r ∉ dl → is_not_temp temp r → e' r = e r := by
  obtain ⟨hsrcs, hdests⟩ := srcs_dests_combine sl dl hlen
  have hnt : move_no_temp temp (List.zip sl dl) := by
    intro s d hm
    obtain ⟨hsmem, hdmem⟩ := List.of_mem_zip hm
    exact ⟨hsrc s hsmem, hdst d hdmem⟩
  have hmill : is_mill (List.zip sl dl) := by
    unfold is_mill
    rw [hdests]
    exact hnr
  let e' := exec_seq (parmove2 temp sl dl) e
  let e₁ := exec_par (List.zip sl dl) e
  have hequiv : env_equiv temp e' e₁ := by
    exact parmove_correctness temp (List.zip sl dl) hnt hmill e
  obtain ⟨hmaps, hout⟩ := exec_par_combine e sl dl hlen hnr
  change dl.map e' = sl.map e ∧
    ∀ r, r ∉ dl → is_not_temp temp r → e' r = e r
  change dl.map e₁ = sl.map e at hmaps
  change ∀ r, r ∉ dl → e₁ r = e r at hout
  constructor
  · rw [← hmaps]
    apply List.map_congr_left
    intro r hr
    exact hequiv r (hdst r hr)
  · intro r hr hntR
    exact (hequiv r hntR).trans (hout r hr)

/-! ## Additional syntactic properties -/

/-- The moves from which a generated elementary move may originate
    (`Parmov.wf_move`). -/
inductive wf_move (temp : reg → reg) (initialMove : moves reg) :
    reg → reg → Prop where
  | same (s d : reg) (hmem : (s, d) ∈ initialMove) :
      wf_move temp initialMove s d
  | temp_left (s d : reg) (hmove : wf_move temp initialMove s d) :
      wf_move temp initialMove (temp s) d
  | temp_right (s d : reg) (hmove : wf_move temp initialMove s d) :
      wf_move temp initialMove s (temp s)

/-- Pointwise lifting of `wf_move` to move lists (`Parmov.wf_moves`). -/
def wf_moves (temp : reg → reg) (initialMove m : moves reg) : Prop :=
  ∀ s d, (s, d) ∈ m → wf_move temp initialMove s d

/-- `Parmov.wf_moves_cons`. -/
theorem wf_moves_cons (temp : reg → reg) (initialMove : moves reg)
    (s d : reg) (m : moves reg) :
    wf_moves temp initialMove ((s, d) :: m) ↔
      wf_move temp initialMove s d ∧ wf_moves temp initialMove m := by
  constructor
  · intro h
    constructor
    · exact h s d (by simp)
    · intro s' d' hm
      exact h s' d' (List.mem_cons_of_mem _ hm)
  · rintro ⟨hhd, htl⟩ s' d' hm
    rcases List.mem_cons.mp hm with heq | hm
    · cases heq
      exact hhd
    · exact htl s' d' hm

/-- `Parmov.wf_moves_append`. -/
theorem wf_moves_append (temp : reg → reg) (initialMove m₁ m₂ : moves reg) :
    wf_moves temp initialMove (m₁ ++ m₂) ↔
      wf_moves temp initialMove m₁ ∧ wf_moves temp initialMove m₂ := by
  constructor
  · intro h
    constructor
    · intro s d hm
      exact h s d (List.mem_append.mpr (Or.inl hm))
    · intro s d hm
      exact h s d (List.mem_append.mpr (Or.inr hm))
  · rintro ⟨h₁, h₂⟩ s d hm
    rcases List.mem_append.mp hm with hm | hm
    · exact h₁ s d hm
    · exact h₂ s d hm

/-- Syntactic well-formedness invariant for the deterministic machine
    (`Parmov.wf_state`). -/
inductive wf_state (temp : reg → reg) (initialMove : moves reg) :
    state reg → Prop where
  | intro (mu sigma tau : moves reg)
      (hmu : wf_moves temp initialMove mu)
      (hsigma : wf_moves temp initialMove sigma)
      (htau : wf_moves temp initialMove tau) :
      wf_state temp initialMove (.State mu sigma tau)

/-- `Parmov.dtransition_preserves_wf_state`. -/
theorem dtransition_preserves_wf_state (temp : reg → reg)
    (initialMove : moves reg) {st st' : state reg}
    (htr : dtransition temp st st')
    (hwf : wf_state temp initialMove st) :
    wf_state temp initialMove st' := by
  cases htr with
  | dtr_nop r mu tau =>
      cases hwf with
      | intro _ _ _ hmu hsigma htau =>
          exact .intro mu [] tau
            ((wf_moves_cons temp initialMove r r mu).mp hmu).2
            hsigma htau
  | dtr_start s d mu tau hne =>
      cases hwf with
      | intro _ _ _ hmu hsigma htau =>
          have hc := (wf_moves_cons temp initialMove s d mu).mp hmu
          exact .intro mu [(s, d)] tau hc.2
            ((wf_moves_cons temp initialMove s d []).mpr ⟨hc.1, hsigma⟩)
            htau
  | dtr_push mu₁ d r mu₂ s sigma tau hnr =>
      cases hwf with
      | intro _ _ _ hmu hsigma htau =>
          have hmu' := (wf_moves_append temp initialMove mu₁
            ((d, r) :: mu₂)).mp hmu
          have htail := (wf_moves_cons temp initialMove d r mu₂).mp hmu'.2
          have hsigma' := (wf_moves_cons temp initialMove s d sigma).mp hsigma
          exact .intro (mu₁ ++ mu₂) ((d, r) :: (s, d) :: sigma) tau
            ((wf_moves_append temp initialMove mu₁ mu₂).mpr
              ⟨hmu'.1, htail.2⟩)
            ((wf_moves_cons temp initialMove d r ((s, d) :: sigma)).mpr
              ⟨htail.1,
                (wf_moves_cons temp initialMove s d sigma).mpr hsigma'⟩)
            htau
  | dtr_loop_pop mu s r₀ d sigma tau hnr =>
      cases hwf with
      | intro _ _ _ hmu hsigma htau =>
          have hsCons := (wf_moves_cons temp initialMove s r₀
            (sigma ++ [(r₀, d)])).mp hsigma
          have hsApp := (wf_moves_append temp initialMove sigma
            [(r₀, d)]).mp hsCons.2
          have hlast := (wf_moves_cons temp initialMove r₀ d []).mp hsApp.2
          have hnewLast : wf_move temp initialMove (temp r₀) d :=
            .temp_left r₀ d hlast.1
          have htempMove : wf_move temp initialMove r₀ (temp r₀) :=
            .temp_right r₀ d hlast.1
          exact .intro mu (sigma ++ [(temp r₀, d)])
            ((s, r₀) :: (r₀, temp r₀) :: tau) hmu
            ((wf_moves_append temp initialMove sigma [(temp r₀, d)]).mpr
              ⟨hsApp.1,
                (wf_moves_cons temp initialMove (temp r₀) d []).mpr
                  ⟨hnewLast, (by intro s' d' hm; simp at hm)⟩⟩)
            ((wf_moves_cons temp initialMove s r₀
              ((r₀, temp r₀) :: tau)).mpr
              ⟨hsCons.1,
                (wf_moves_cons temp initialMove r₀ (temp r₀) tau).mpr
                  ⟨htempMove, htau⟩⟩)
  | dtr_pop mu s₀ d₀ s₁ d₁ sigma tau hnr hne =>
      cases hwf with
      | intro _ _ _ hmu hsigma htau =>
          have hsCons := (wf_moves_cons temp initialMove s₁ d₁
            (sigma ++ [(s₀, d₀)])).mp hsigma
          exact .intro mu (sigma ++ [(s₀, d₀)]) ((s₁, d₁) :: tau)
            hmu hsCons.2
            ((wf_moves_cons temp initialMove s₁ d₁ tau).mpr
              ⟨hsCons.1, htau⟩)
  | dtr_last mu s d tau hnr =>
      cases hwf with
      | intro _ _ _ hmu hsigma htau =>
          have hsCons := (wf_moves_cons temp initialMove s d []).mp hsigma
          exact .intro mu [] ((s, d) :: tau) hmu hsCons.2
            ((wf_moves_cons temp initialMove s d tau).mpr ⟨hsCons.1, htau⟩)

/-- `Parmov.dtransitions_preserve_wf_state`. -/
theorem dtransitions_preserve_wf_state (temp : reg → reg)
    (initialMove : moves reg) {st st' : state reg}
    (htrs : dtransitions temp st st')
    (hwf : wf_state temp initialMove st) :
    wf_state temp initialMove st' := by
  induction htrs with
  | refl => exact hwf
  | step h => exact dtransition_preserves_wf_state temp initialMove h hwf
  | trans h₁ h₂ ih₁ ih₂ => exact ih₂ (ih₁ hwf)

/-- Every move generated by `parmove` has one of the three permitted forms
    (`Parmov.parmove_wf_moves`). -/
theorem parmove_wf_moves (temp : reg → reg) (mu : moves reg) :
    wf_moves temp mu (parmove temp mu) := by
  have hstart : wf_state temp mu (.State mu [] []) :=
    .intro mu [] []
      (fun s d hm => .same s d hm)
      (by intro s d hm; simp at hm)
      (by intro s d hm; simp at hm)
  have hfinal := dtransitions_preserve_wf_state temp mu
    (parmove_aux_transitions temp (.State mu [] [])) hstart
  cases hfinal with
  | intro _ _ tau hmu hsigma htau =>
      intro s d hm
      apply htau s d
      exact List.mem_reverse.mp hm

/-- `Parmov.parmove2_wf_moves`. -/
theorem parmove2_wf_moves (temp : reg → reg) (sl dl : List reg) :
    wf_moves temp (List.zip sl dl) (parmove2 temp sl dl) := by
  exact parmove_wf_moves temp (List.zip sl dl)

/-- `Parmov.wf_move_initial_reg_or_temp`. -/
theorem wf_move_initial_reg_or_temp (temp : reg → reg) (mu : moves reg)
    {s d : reg} (hmove : wf_move temp mu s d) :
    (s ∈ srcs mu ∨ is_temp temp s) ∧
      (d ∈ dests mu ∨ is_temp temp d) := by
  induction hmove with
  | same s d hm =>
      constructor
      · left
        exact List.mem_map.mpr ⟨(s, d), hm, rfl⟩
      · left
        exact List.mem_map.mpr ⟨(s, d), hm, rfl⟩
  | temp_left s d hmove ih =>
      exact ⟨Or.inr ⟨s, rfl⟩, ih.2⟩
  | temp_right s d hmove ih =>
      exact ⟨ih.1, Or.inr ⟨s, rfl⟩⟩

/-- `Parmov.parmove_initial_reg_or_temp`. -/
theorem parmove_initial_reg_or_temp (temp : reg → reg) (mu : moves reg)
    {s d : reg} (hm : (s, d) ∈ parmove temp mu) :
    (s ∈ srcs mu ∨ is_temp temp s) ∧
      (d ∈ dests mu ∨ is_temp temp d) :=
  wf_move_initial_reg_or_temp temp mu (parmove_wf_moves temp mu s d hm)

/-- `Parmov.in_srcs`. -/
theorem in_srcs (mu : moves reg) {s : reg} (hm : s ∈ srcs mu) :
    ∃ d, (s, d) ∈ mu := by
  rcases List.mem_map.mp hm with ⟨⟨s', d⟩, hp, hs⟩
  simp only at hs
  subst s'
  exact ⟨d, hp⟩

/-- `Parmov.in_dests`. -/
theorem in_dests (mu : moves reg) {d : reg} (hm : d ∈ dests mu) :
    ∃ s, (s, d) ∈ mu := by
  rcases List.mem_map.mp hm with ⟨⟨s, d'⟩, hp, hd⟩
  simp only at hd
  subst d'
  exact ⟨s, hp⟩

/-- `Parmov.parmove_srcs_initial_reg_or_temp`. -/
theorem parmove_srcs_initial_reg_or_temp (temp : reg → reg)
    (mu : moves reg) {s : reg} (hm : s ∈ srcs (parmove temp mu)) :
    s ∈ srcs mu ∨ is_temp temp s := by
  obtain ⟨d, hp⟩ := in_srcs (parmove temp mu) hm
  exact (parmove_initial_reg_or_temp temp mu hp).1

/-- `Parmov.parmove_dests_initial_reg_or_temp`. -/
theorem parmove_dests_initial_reg_or_temp (temp : reg → reg)
    (mu : moves reg) {d : reg} (hm : d ∈ dests (parmove temp mu)) :
    d ∈ dests mu ∨ is_temp temp d := by
  obtain ⟨s, hp⟩ := in_dests (parmove temp mu) hm
  exact (parmove_initial_reg_or_temp temp mu hp).2

/-! ### Register classes -/

/-- `Parmov.is_class_compatible`. -/
def is_class_compatible {cls : Type w} (regclass : reg → cls)
    (mu : moves reg) : Prop :=
  ∀ s d, (s, d) ∈ mu → regclass s = regclass d

/-- `Parmov.parmove_preserves_register_classes`. -/
theorem parmove_preserves_register_classes {cls : Type w}
    (temp : reg → reg) (regclass : reg → cls)
    (tempPreservesClass : ∀ r, regclass (temp r) = regclass r)
    (mu : moves reg) (hcompat : is_class_compatible regclass mu) :
    is_class_compatible regclass (parmove temp mu) := by
  have hwf : ∀ {s d}, wf_move temp mu s d → regclass s = regclass d := by
    intro s d hm
    induction hm with
    | same s d hmem => exact hcompat s d hmem
    | temp_left s d hm ih => exact (tempPreservesClass s).trans ih
    | temp_right s d hm ih => exact (tempPreservesClass s).symm
  intro s d hm
  exact hwf (parmove_wf_moves temp mu s d hm)

/-! ## Extension to partially overlapping registers -/

/-- Two registers do not partially overlap when they are equal or disjoint
    (`Parmov.no_overlap`). -/
def no_overlap (disjoint : reg → reg → Prop) (r₁ r₂ : reg) : Prop :=
  r₁ = r₂ ∨ disjoint r₁ r₂

/-- `Parmov.no_overlap_sym`. -/
theorem no_overlap_sym (disjoint : reg → reg → Prop)
    (disjointSym : ∀ r₁ r₂, disjoint r₁ r₂ → disjoint r₂ r₁)
    {r₁ r₂ : reg} (h : no_overlap disjoint r₁ r₂) :
    no_overlap disjoint r₂ r₁ := by
  rcases h with heq | hd
  · exact Or.inl heq.symm
  · exact Or.inr (disjointSym r₁ r₂ hd)

/-- Sequential execution with an overlap-aware update operation
    (`Parmov.weak_exec_seq`). -/
def weak_exec_seq (weakUpdate : reg → val → env reg val → env reg val) :
    moves reg → env reg val → env reg val
  | [], e => e
  | (s, d) :: m, e => weak_exec_seq weakUpdate m (weakUpdate d (e s) e)

/-- A register is disjoint from every member of a list
    (`Parmov.disjoint_list`). -/
def disjoint_list (disjoint : reg → reg → Prop)
    (r : reg) (l : List reg) : Prop :=
  ∀ r', r' ∈ l → disjoint r r'

/-- Pairwise disjoint register lists (`Parmov.pairwise_disjoint`). -/
inductive pairwise_disjoint (disjoint : reg → reg → Prop) :
    List reg → Prop where
  | nil : pairwise_disjoint disjoint []
  | cons (r : reg) (l : List reg)
      (hhead : disjoint_list disjoint r l)
      (htail : pairwise_disjoint disjoint l) :
      pairwise_disjoint disjoint (r :: l)

/-- A register is disjoint from all temporaries (`Parmov.disjoint_temps`). -/
def disjoint_temps (disjoint : reg → reg → Prop)
    (temp : reg → reg) (r : reg) : Prop :=
  ∀ t, is_temp temp t → disjoint r t

/-- `Parmov.disjoint_list_notin`. -/
theorem disjoint_list_notin (disjoint : reg → reg → Prop)
    (disjointNotEqual : ∀ r₁ r₂, disjoint r₁ r₂ → r₁ ≠ r₂)
    (r : reg) (l : List reg) (hdis : disjoint_list disjoint r l) :
    r ∉ l := by
  intro hm
  exact disjointNotEqual r r (hdis r hm) rfl

/-- `Parmov.pairwise_disjoint_norepet`. -/
theorem pairwise_disjoint_norepet (disjoint : reg → reg → Prop)
    (disjointNotEqual : ∀ r₁ r₂, disjoint r₁ r₂ → r₁ ≠ r₂)
    {l : List reg} (hpair : pairwise_disjoint disjoint l) :
    ListNorepet l := by
  induction hpair with
  | nil => exact .nil
  | cons r l hhead htail ih =>
      exact .cons (disjoint_list_notin disjoint disjointNotEqual r l hhead) ih

/-- `Parmov.disjoint_temps_not_temp`. -/
theorem disjoint_temps_not_temp (disjoint : reg → reg → Prop)
    (disjointNotEqual : ∀ r₁ r₂, disjoint r₁ r₂ → r₁ ≠ r₂)
    (temp : reg → reg) {r : reg}
    (hdis : disjoint_temps disjoint temp r) : is_not_temp temp r := by
  intro d heq
  exact disjointNotEqual r (temp d) (hdis (temp d) ⟨d, rfl⟩) heq

/-- Pairwise-disjoint destinations form a mill (`Parmov.mu_is_mill`). -/
theorem mu_is_mill (disjoint : reg → reg → Prop)
    (disjointNotEqual : ∀ r₁ r₂, disjoint r₁ r₂ → r₁ ≠ r₂)
    (mu : moves reg) (hpair : pairwise_disjoint disjoint (dests mu)) :
    is_mill mu :=
  pairwise_disjoint_norepet disjoint disjointNotEqual hpair

/-- Disjointness from temporaries implies `move_no_temp`
    (`Parmov.mu_move_no_temp`). -/
theorem mu_move_no_temp (disjoint : reg → reg → Prop)
    (disjointNotEqual : ∀ r₁ r₂, disjoint r₁ r₂ → r₁ ≠ r₂)
    (temp : reg → reg) (mu : moves reg)
    (hsrc : ∀ s, s ∈ srcs mu → disjoint_temps disjoint temp s)
    (hdst : ∀ d, d ∈ dests mu → disjoint_temps disjoint temp d) :
    move_no_temp temp mu := by
  intro s d hm
  constructor
  · apply disjoint_temps_not_temp disjoint disjointNotEqual temp
    apply hsrc s
    exact List.mem_map.mpr ⟨(s, d), hm, rfl⟩
  · apply disjoint_temps_not_temp disjoint disjointNotEqual temp
    apply hdst d
    exact List.mem_map.mpr ⟨(s, d), hm, rfl⟩

/-- Complement of the adherence set of a parallel-move problem
    (`Parmov.no_adherence`). -/
def no_adherence (disjoint : reg → reg → Prop)
    (temp : reg → reg) (mu : moves reg) (r : reg) : Prop :=
  ∀ x, x ∈ dests mu ∨ is_temp temp x → no_overlap disjoint x r

/-- Pairwise disjointness implies pairwise non-overlap
    (`Parmov.no_overlap_pairwise`). -/
theorem no_overlap_pairwise (disjoint : reg → reg → Prop)
    (disjointSym : ∀ r₁ r₂, disjoint r₁ r₂ → disjoint r₂ r₁)
    {r₁ r₂ : reg} {l : List reg}
    (hpair : pairwise_disjoint disjoint l)
    (h₁ : r₁ ∈ l) (h₂ : r₂ ∈ l) :
    no_overlap disjoint r₁ r₂ := by
  induction hpair with
  | nil => simp at h₁
  | cons r l hhead htail ih =>
      rcases List.mem_cons.mp h₁ with h₁ | h₁ <;>
        rcases List.mem_cons.mp h₂ with h₂ | h₂
      · exact Or.inl (h₁.trans h₂.symm)
      · subst r₁
        exact Or.inr (hhead r₂ h₂)
      · subst r₂
        exact Or.inr (disjointSym r r₁ (hhead r₁ h₁))
      · exact ih h₁ h₂

/-- Destinations are outside the adherence set (`Parmov.no_adherence_dst`). -/
theorem no_adherence_dst (disjoint : reg → reg → Prop)
    (disjointSym : ∀ r₁ r₂, disjoint r₁ r₂ → disjoint r₂ r₁)
    (temp : reg → reg) (mu : moves reg)
    (hdstTemp : ∀ d, d ∈ dests mu → disjoint_temps disjoint temp d)
    (hpair : pairwise_disjoint disjoint (dests mu))
    {d : reg} (hd : d ∈ dests mu) :
    no_adherence disjoint temp mu d := by
  intro x hx
  rcases hx with hxd | hxt
  · exact no_overlap_pairwise disjoint disjointSym hpair hxd hd
  · exact Or.inr (disjointSym d x (hdstTemp d hd x hxt))

/-- Sources are outside the adherence set (`Parmov.no_adherence_src`). -/
theorem no_adherence_src (disjoint : reg → reg → Prop)
    (disjointSym : ∀ r₁ r₂, disjoint r₁ r₂ → disjoint r₂ r₁)
    (temp : reg → reg) (mu : moves reg)
    (hsrcTemp : ∀ s, s ∈ srcs mu → disjoint_temps disjoint temp s)
    (hsrcDst : ∀ s d, s ∈ srcs mu → d ∈ dests mu →
      no_overlap disjoint s d)
    {s : reg} (hs : s ∈ srcs mu) :
    no_adherence disjoint temp mu s := by
  intro x hx
  rcases hx with hxd | hxt
  · exact no_overlap_sym disjoint disjointSym (hsrcDst s x hs hxd)
  · exact Or.inr (disjointSym s x (hsrcTemp s hs x hxt))

/-- Temporaries are outside the adherence set (`Parmov.no_adherence_tmp`). -/
theorem no_adherence_tmp (disjoint : reg → reg → Prop)
    (temp : reg → reg) (mu : moves reg)
    (hdstTemp : ∀ d, d ∈ dests mu → disjoint_temps disjoint temp d)
    (htemps : ∀ t₁ t₂, is_temp temp t₁ → is_temp temp t₂ →
      no_overlap disjoint t₁ t₂)
    {t : reg} (ht : is_temp temp t) :
    no_adherence disjoint temp mu t := by
  intro x hx
  rcases hx with hxd | hxt
  · exact Or.inr (hdstTemp x hxd t ht)
  · exact htemps x t hxt ht

/-- Equality of environments away from the adherence set
    (`Parmov.env_match`). -/
def env_match (disjoint : reg → reg → Prop) (temp : reg → reg)
    (mu : moves reg) (e₁ e₂ : env reg val) : Prop :=
  ∀ r, no_adherence disjoint temp mu r → e₁ r = e₂ r

/-- One ordinary update and one overlap-aware update preserve `env_match`
    (`Parmov.weak_update_match`). -/
theorem weak_update_match (disjoint : reg → reg → Prop)
    (disjointSym : ∀ r₁ r₂, disjoint r₁ r₂ → disjoint r₂ r₁)
    (disjointNotEqual : ∀ r₁ r₂, disjoint r₁ r₂ → r₁ ≠ r₂)
    (temp : reg → reg) (mu : moves reg)
    (hsrcTemp : ∀ s, s ∈ srcs mu → disjoint_temps disjoint temp s)
    (hdstTemp : ∀ d, d ∈ dests mu → disjoint_temps disjoint temp d)
    (hsrcDst : ∀ s d, s ∈ srcs mu → d ∈ dests mu →
      no_overlap disjoint s d)
    (htemps : ∀ t₁ t₂, is_temp temp t₁ → is_temp temp t₂ →
      no_overlap disjoint t₁ t₂)
    (weakUpdate : reg → val → env reg val → env reg val)
    (weakUpdateS : ∀ r v e, weakUpdate r v e r = v)
    (weakUpdateD : ∀ r₁ v e r₂,
      disjoint r₁ r₂ → weakUpdate r₁ v e r₂ = e r₂)
    {e₁ e₂ : env reg val} {s d : reg}
    (hs : s ∈ srcs mu ∨ is_temp temp s)
    (hd : d ∈ dests mu ∨ is_temp temp d)
    (hmatch : env_match disjoint temp mu e₁ e₂) :
    env_match disjoint temp mu
      (update d (e₁ s) e₁) (weakUpdate d (e₂ s) e₂) := by
  intro r hr
  have hno : no_overlap disjoint d r := hr d hd
  rcases hno with heq | hdis
  · subst r
    rw [update_s, weakUpdateS]
    apply hmatch s
    rcases hs with hs | ht
    · exact no_adherence_src disjoint disjointSym temp mu hsrcTemp hsrcDst hs
    · exact no_adherence_tmp disjoint temp mu hdstTemp htemps ht
  · rw [update_o d (e₁ s) e₁ r
      (fun heq => disjointNotEqual d r hdis heq.symm)]
    rw [weakUpdateD d (e₂ s) e₂ r hdis]
    exact hmatch r hr

/-- Ordinary and overlap-aware sequential executions preserve `env_match`
    (`Parmov.weak_exec_seq_match`). -/
theorem weak_exec_seq_match (disjoint : reg → reg → Prop)
    (disjointSym : ∀ r₁ r₂, disjoint r₁ r₂ → disjoint r₂ r₁)
    (disjointNotEqual : ∀ r₁ r₂, disjoint r₁ r₂ → r₁ ≠ r₂)
    (temp : reg → reg) (mu : moves reg)
    (hsrcTemp : ∀ s, s ∈ srcs mu → disjoint_temps disjoint temp s)
    (hdstTemp : ∀ d, d ∈ dests mu → disjoint_temps disjoint temp d)
    (hsrcDst : ∀ s d, s ∈ srcs mu → d ∈ dests mu →
      no_overlap disjoint s d)
    (htemps : ∀ t₁ t₂, is_temp temp t₁ → is_temp temp t₂ →
      no_overlap disjoint t₁ t₂)
    (weakUpdate : reg → val → env reg val → env reg val)
    (weakUpdateS : ∀ r v e, weakUpdate r v e r = v)
    (weakUpdateD : ∀ r₁ v e r₂,
      disjoint r₁ r₂ → weakUpdate r₁ v e r₂ = e r₂)
    (m : moves reg) {e₁ e₂ : env reg val}
    (hsrc : ∀ s, s ∈ srcs m → s ∈ srcs mu ∨ is_temp temp s)
    (hdst : ∀ d, d ∈ dests m → d ∈ dests mu ∨ is_temp temp d)
    (hmatch : env_match disjoint temp mu e₁ e₂) :
    env_match disjoint temp mu (exec_seq m e₁)
      (weak_exec_seq weakUpdate m e₂) := by
  induction m generalizing e₁ e₂ with
  | nil => exact hmatch
  | cons p m ih =>
      rcases p with ⟨s, d⟩
      apply ih
      · intro s' hs'
        apply hsrc s'
        change s' ∈ s :: srcs m
        exact List.mem_cons_of_mem s hs'
      · intro d' hd'
        apply hdst d'
        change d' ∈ d :: dests m
        exact List.mem_cons_of_mem d hd'
      · apply weak_update_match disjoint disjointSym disjointNotEqual temp mu
          hsrcTemp hdstTemp hsrcDst htemps weakUpdate weakUpdateS weakUpdateD
        · apply hsrc s
          change s ∈ s :: srcs m
          exact List.mem_cons_self
        · apply hdst d
          change d ∈ d :: dests m
          exact List.mem_cons_self
        · exact hmatch

/-- Overlap-aware correctness of the two-list interface
    (`Parmov.parmove2_correctness_with_overlap`). -/
theorem parmove2_correctness_with_overlap
    (disjoint : reg → reg → Prop)
    (disjointSym : ∀ r₁ r₂, disjoint r₁ r₂ → disjoint r₂ r₁)
    (disjointNotEqual : ∀ r₁ r₂, disjoint r₁ r₂ → r₁ ≠ r₂)
    (temp : reg → reg)
    (weakUpdate : reg → val → env reg val → env reg val)
    (weakUpdateS : ∀ r v e, weakUpdate r v e r = v)
    (weakUpdateD : ∀ r₁ v e r₂,
      disjoint r₁ r₂ → weakUpdate r₁ v e r₂ = e r₂)
    (sl dl : List reg) (hlen : sl.length = dl.length)
    (hsrcTemp : ∀ r, r ∈ sl → disjoint_temps disjoint temp r)
    (hdstTemp : ∀ r, r ∈ dl → disjoint_temps disjoint temp r)
    (hpair : pairwise_disjoint disjoint dl)
    (hsrcDst : ∀ s d, s ∈ sl → d ∈ dl → no_overlap disjoint s d)
    (htemps : ∀ t₁ t₂, is_temp temp t₁ → is_temp temp t₂ →
      no_overlap disjoint t₁ t₂)
    (e : env reg val) :
    let e' := weak_exec_seq weakUpdate (parmove2 temp sl dl) e
    dl.map e' = sl.map e ∧
      ∀ r, disjoint_list disjoint r dl →
        disjoint_temps disjoint temp r → e' r = e r := by
  dsimp only
  have hnr : ListNorepet dl :=
    pairwise_disjoint_norepet disjoint disjointNotEqual hpair
  have hsrcNot : ∀ r, r ∈ sl → is_not_temp temp r := by
    intro r hr
    exact disjoint_temps_not_temp disjoint disjointNotEqual temp (hsrcTemp r hr)
  have hdstNot : ∀ r, r ∈ dl → is_not_temp temp r := by
    intro r hr
    exact disjoint_temps_not_temp disjoint disjointNotEqual temp (hdstTemp r hr)
  obtain ⟨hmap, hout⟩ :=
    parmove2_correctness temp sl dl hlen hnr hsrcNot hdstNot e
  obtain ⟨hsl, hdl⟩ := srcs_dests_combine sl dl hlen
  have hmuSrc : ∀ s, s ∈ srcs (List.zip sl dl) →
      disjoint_temps disjoint temp s := by
    intro s hs
    apply hsrcTemp s
    rwa [hsl] at hs
  have hmuDst : ∀ d, d ∈ dests (List.zip sl dl) →
      disjoint_temps disjoint temp d := by
    intro d hd
    apply hdstTemp d
    rwa [hdl] at hd
  have hmuPair : pairwise_disjoint disjoint (dests (List.zip sl dl)) := by
    rwa [hdl]
  have hmuSrcDst : ∀ s d, s ∈ srcs (List.zip sl dl) →
      d ∈ dests (List.zip sl dl) → no_overlap disjoint s d := by
    intro s d hs hd
    apply hsrcDst s d
    · rwa [hsl] at hs
    · rwa [hdl] at hd
  have houtSrc : ∀ s, s ∈ srcs (parmove2 temp sl dl) →
      s ∈ srcs (List.zip sl dl) ∨ is_temp temp s := by
    intro s hs
    exact parmove_srcs_initial_reg_or_temp temp (List.zip sl dl) hs
  have houtDst : ∀ d, d ∈ dests (parmove2 temp sl dl) →
      d ∈ dests (List.zip sl dl) ∨ is_temp temp d := by
    intro d hd
    exact parmove_dests_initial_reg_or_temp temp (List.zip sl dl) hd
  have hmatch : env_match disjoint temp (List.zip sl dl)
      (exec_seq (parmove2 temp sl dl) e)
      (weak_exec_seq weakUpdate (parmove2 temp sl dl) e) := by
    apply weak_exec_seq_match disjoint disjointSym disjointNotEqual temp
      (List.zip sl dl) hmuSrc hmuDst hmuSrcDst htemps
      weakUpdate weakUpdateS weakUpdateD (parmove2 temp sl dl)
      houtSrc houtDst
    intro r hr
    rfl
  constructor
  · rw [← hmap]
    apply List.map_congr_left
    intro d hd
    apply (hmatch d ?_).symm
    apply no_adherence_dst disjoint disjointSym temp (List.zip sl dl)
      hmuDst hmuPair
    rwa [hdl]
  · intro r hrList hrTemp
    calc
      weak_exec_seq weakUpdate (parmove2 temp sl dl) e r =
          exec_seq (parmove2 temp sl dl) e r := (hmatch r (by
            intro x hx
            rcases hx with hxd | hxt
            · right
              apply disjointSym r x
              apply hrList x
              rwa [hdl] at hxd
            · right
              exact disjointSym r x (hrTemp x hxt))).symm
      _ = e r := hout r
        (disjoint_list_notin disjoint disjointNotEqual r dl hrList)
        (disjoint_temps_not_temp disjoint disjointNotEqual temp hrTemp)

end Parmov
end LCC
