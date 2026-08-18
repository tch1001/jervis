/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Debugvarproof.v`.
-/
import LCC.Backend.Debugvar
import LCC.Common.Linking

namespace LCC
namespace Debugvarproof

open Linear Debugvar

/-! ## Relational characterization of the transformation -/

/-- `Debugvarproof.match_prog`. -/
def match_prog (p tp : Linear.program) : Prop :=
  match_program (fun _ f tf => Debugvar.transf_fundef f = .ok tf) Eq p tp

/-- `Debugvarproof.transf_program_match`. -/
theorem transf_program_match {p tp : Linear.program}
    (h : Debugvar.transf_program p = .ok tp) : match_prog p tp := by
  exact match_transform_partial_program Debugvar.transf_fundef p tp h

/-- `Debugvarproof.match_code`. -/
inductive match_code : Linear.code → Linear.code → Prop where
  | match_code_nil : match_code [] []
  | match_code_cons (i : Linear.Instruction) (before after : Option avail)
      (c c' : Linear.code) : match_code c c' →
      match_code (i :: c)
        (i :: Debugvar.add_delta_ranges before after c')

/-- `Debugvarproof.diff_same`. -/
theorem diff_same : ∀ s : avail, Debugvar.diff s s = [] := by
  intro s
  induction s with
  | nil => simp [Debugvar.diff]
  | cons vi rest ih =>
      rcases vi with ⟨v, i⟩
      have hc : OrderedType.compare v v = .eq := by
        change (if v.toNat < v.toNat then Ordering.lt
          else if v.toNat = v.toNat then Ordering.eq else Ordering.gt) = .eq
        simp
      simp [Debugvar.diff, hc, ih]

/-- `Debugvarproof.delta_state_same`. -/
theorem delta_state_same (s : Option avail) :
    Debugvar.delta_state s s = ([], []) := by
  cases s with
  | none => rfl
  | some state => simp [Debugvar.delta_state, diff_same]

private theorem add_delta_ranges_same (s : Option avail)
    (c : Linear.code) : Debugvar.add_delta_ranges s s c = c := by
  simp [Debugvar.add_delta_ranges, delta_state_same]

/-- `Debugvarproof.transf_code_match`. -/
theorem transf_code_match (lm : labelmap) :
    ∀ (c : Linear.code) (before : Option avail),
      match_code c (Debugvar.transf_code lm before c)
  | [], _ => .match_code_nil
  | .Lgoto lbl₁ :: .Llabel lbl₂ :: rest, before => by
      let after := Debugvar.get_label lbl₂ lm
      have htail := transf_code_match lm rest after
      have hlabel : match_code (.Llabel lbl₂ :: rest)
          (.Llabel lbl₂ :: Debugvar.add_delta_ranges before after
            (Debugvar.transf_code lm after rest)) :=
        .match_code_cons _ before after rest
          (Debugvar.transf_code lm after rest) htail
      have hgoto : match_code (.Lgoto lbl₁ :: .Llabel lbl₂ :: rest)
          (.Lgoto lbl₁ :: Debugvar.add_delta_ranges before before
            (.Llabel lbl₂ :: Debugvar.add_delta_ranges before after
              (Debugvar.transf_code lm after rest))) :=
        .match_code_cons _ before before _ _ hlabel
      simpa [Debugvar.transf_code, after, add_delta_ranges_same] using hgoto
  | i :: rest, before => by
      cases i
      case Lgoto lbl =>
        cases rest with
        | nil =>
            exact .match_code_cons _ before _ [] _ .match_code_nil
        | cons next tail =>
            cases next
            case Llabel lbl₂ =>
              let after := Debugvar.get_label lbl₂ lm
              have htail := transf_code_match lm tail after
              have hlabel : match_code (.Llabel lbl₂ :: tail)
                  (.Llabel lbl₂ :: Debugvar.add_delta_ranges before after
                    (Debugvar.transf_code lm after tail)) :=
                .match_code_cons _ before after tail _ htail
              have hgoto : match_code (.Lgoto lbl :: .Llabel lbl₂ :: tail)
                  (.Lgoto lbl :: Debugvar.add_delta_ranges before before
                    (.Llabel lbl₂ :: Debugvar.add_delta_ranges before after
                      (Debugvar.transf_code lm after tail))) :=
                .match_code_cons _ before before _ _ hlabel
              simpa [Debugvar.transf_code, after,
                add_delta_ranges_same] using hgoto
            all_goals try simp only [Debugvar.transf_code]
            all_goals
              exact .match_code_cons _ before _ _ _
                (transf_code_match lm _ _)
      all_goals try simp only [Debugvar.transf_code]
      all_goals
        exact .match_code_cons _ before _ rest _
          (transf_code_match lm rest _)

/-- `Debugvarproof.match_function`. -/
inductive match_function : Linear.Function → Linear.Function → Prop where
  | match_function_intro (f : Linear.Function) (c : Linear.code) :
      match_code f.fn_code c →
      match_function f ⟨f.fn_sig, f.fn_stacksize, c⟩

/-- `Debugvarproof.transf_function_match`. -/
theorem transf_function_match {f tf : Linear.Function}
    (h : Debugvar.transf_function f = .ok tf) : match_function f tf := by
  simp only [Debugvar.transf_function] at h
  cases ha : Debugvar.ana_function f with
  | none => simp [ha] at h
  | some lm =>
      simp [ha] at h
      cases h
      exact .match_function_intro f _ (transf_code_match lm f.fn_code _)

private theorem match_function_inv {f tf : Linear.Function}
    (h : match_function f tf) :
    ∃ c, tf = ⟨f.fn_sig, f.fn_stacksize, c⟩ ∧ match_code f.fn_code c :=
  by
    cases h with
    | match_function_intro c hcode => exact ⟨c, rfl, hcode⟩

private theorem find_label_fold_start (lbl : Linear.label)
    (born : avail) (c : Linear.code) :
    Linear.find_label lbl (born.foldr Debugvar.add_start_range c) =
      Linear.find_label lbl c := by
  induction born with
  | nil => rfl
  | cons vi rest ih =>
      rcases vi with ⟨v, info⟩
      simp [List.foldr, Debugvar.add_start_range,
        Linear.find_label, Linear.is_label, ih]

private theorem find_label_fold_end (lbl : Linear.label)
    (killed : avail) (c : Linear.code) :
    Linear.find_label lbl (killed.foldr Debugvar.add_end_range c) =
      Linear.find_label lbl c := by
  induction killed with
  | nil => rfl
  | cons vi rest ih =>
      rcases vi with ⟨v, info⟩
      simp [List.foldr, Debugvar.add_end_range,
        Linear.find_label, Linear.is_label, ih]

/-- `Debugvarproof.find_label_add_delta_ranges`. -/
theorem find_label_add_delta_ranges (lbl : Linear.label)
    (c : Linear.code) (before after : Option avail) :
    Linear.find_label lbl (Debugvar.add_delta_ranges before after c) =
      Linear.find_label lbl c := by
  unfold Debugvar.add_delta_ranges
  cases Debugvar.delta_state before after with
  | mk killed born =>
      rw [find_label_fold_end, find_label_fold_start]

/-- `Debugvarproof.find_label_match_rec`. -/
theorem find_label_match_rec (lbl : Linear.label) {c tc : Linear.code}
    (hm : match_code c tc) {c' : Linear.code}
    (hf : Linear.find_label lbl c = some c') :
    ∃ before after tc',
      Linear.find_label lbl tc =
        some (Debugvar.add_delta_ranges before after tc') ∧
      match_code c' tc' := by
  induction hm with
  | match_code_nil => simp [Linear.find_label] at hf
  | match_code_cons i before after c tc hm ih =>
      simp only [Linear.find_label] at hf ⊢
      by_cases hl : Linear.is_label lbl i = true
      · rw [hl] at hf ⊢
        cases hf
        exact ⟨before, after, tc, rfl, hm⟩
      · have hlf : Linear.is_label lbl i = false := by
          cases h : Linear.is_label lbl i <;> simp_all
        rw [hlf] at hf ⊢
        rw [find_label_add_delta_ranges]
        exact ih hf

/-- `Debugvarproof.find_label_match`. -/
theorem find_label_match {f tf : Linear.Function}
    (hm : match_function f tf) {lbl : Linear.label} {c : Linear.code}
    (hf : Linear.find_label lbl f.fn_code = some c) :
    ∃ before after tc,
      Linear.find_label lbl tf.fn_code =
        some (Debugvar.add_delta_ranges before after tc) ∧
      match_code c tc := by
  cases hm with
  | match_function_intro tc hcode =>
      exact find_label_match_rec lbl hcode hf

/-! ## Properties of availability sets -/

/-- `Debugvarproof.avail_above`. -/
def avail_above (v : Ident) (s : avail) : Prop :=
  ∀ v' i', (v', i') ∈ s → Pos.lt v v'

/-- `Debugvarproof.wf_avail`. -/
inductive wf_avail : avail → Prop where
  | wf_avail_nil : wf_avail []
  | wf_avail_cons (v : Ident) (i : debuginfo) (s : avail) :
      avail_above v s → wf_avail s → wf_avail ((v, i) :: s)

private theorem compare_self (v : Ident) :
    OrderedType.compare v v = .eq := by
  change (if v.toNat < v.toNat then Ordering.lt
    else if v.toNat = v.toNat then Ordering.eq else Ordering.gt) = .eq
  simp

/-- `Debugvarproof.set_state_1`. -/
theorem set_state_1 (v : Ident) (i : debuginfo) (s : avail) :
    (v, i) ∈ Debugvar.set_state v i s := by
  induction s with
  | nil => simp [Debugvar.set_state]
  | cons head rest ih =>
      rcases head with ⟨v', i'⟩
      cases hc : OrderedType.compare v v' <;>
        simp [Debugvar.set_state, hc, ih]

/-- `Debugvarproof.set_state_2`. -/
theorem set_state_2 (v : Ident) (i : debuginfo) {v' : Ident}
    {i' : debuginfo} {s : avail} (hne : v' ≠ v)
    (hmem : (v', i') ∈ s) :
    (v', i') ∈ Debugvar.set_state v i s := by
  induction s with
  | nil => cases hmem
  | cons head rest ih =>
      rcases head with ⟨v₁, i₁⟩
      rcases List.mem_cons.mp hmem with hhead | htail
      · cases hhead
        cases hc : OrderedType.compare v v' with
        | eq =>
            have heq := OrderedType.compare_eq hc
            exact (hne heq.symm).elim
        | lt => simp [Debugvar.set_state, hc]
        | gt => simp [Debugvar.set_state, hc]
      · cases hc : OrderedType.compare v v₁ with
        | eq =>
            have heq := OrderedType.compare_eq hc
            subst v₁
            simp [Debugvar.set_state, hc, htail]
        | lt => simp [Debugvar.set_state, hc, htail]
        | gt => simp [Debugvar.set_state, hc, ih htail]

/-- `Debugvarproof.set_state_3`. -/
theorem set_state_3 (v : Ident) (i : debuginfo) {v' : Ident}
    {i' : debuginfo} {s : avail} (hwf : wf_avail s)
    (hmem : (v', i') ∈ Debugvar.set_state v i s) :
    (v' = v ∧ i' = i) ∨ (v' ≠ v ∧ (v', i') ∈ s) := by
  induction hwf with
  | wf_avail_nil =>
      simp [Debugvar.set_state] at hmem
      exact Or.inl ⟨hmem.1, hmem.2⟩
  | wf_avail_cons v₀ i₀ s hab hwf ih =>
      cases hc : OrderedType.compare v v₀ with
      | eq =>
          have heq := OrderedType.compare_eq hc
          subst v₀
          simp only [Debugvar.set_state, hc] at hmem
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead; exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨fun hv => Pos.lt_irrefl v
                (hv ▸ hab v' i' htail), List.mem_cons_of_mem _ htail⟩
      | lt =>
          have hlt : Pos.lt v v₀ := OrderedType.compare_lt hc
          simp only [Debugvar.set_state, hc] at hmem
          rcases List.mem_cons.mp hmem with hnew | hold
          · cases hnew; exact Or.inl ⟨rfl, rfl⟩
          · have horig : (v', i') ∈ (v₀, i₀) :: s := hold
            have hne : v' ≠ v := by
              rcases List.mem_cons.mp hold with hhead | htail
              · cases hhead
                exact fun heq => Pos.lt_irrefl v (heq ▸ hlt)
              · have htailLt := hab v' i' htail
                intro heq
                subst v'
                exact Pos.lt_irrefl v (Pos.lt_trans hlt htailLt)
            exact Or.inr ⟨hne, horig⟩
      | gt =>
          have hgt : Pos.lt v₀ v := OrderedType.compare_gt hc
          simp only [Debugvar.set_state, hc] at hmem
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead
            exact Or.inr ⟨Pos.lt_ne hgt, List.Mem.head _⟩
          · rcases ih htail with hnew | hold
            · exact Or.inl hnew
            · exact Or.inr ⟨hold.1, List.mem_cons_of_mem _ hold.2⟩

/-- `Debugvarproof.wf_set_state`. -/
theorem wf_set_state (v : Ident) (i : debuginfo) {s : avail}
    (hwf : wf_avail s) : wf_avail (Debugvar.set_state v i s) := by
  induction hwf with
  | wf_avail_nil =>
      exact .wf_avail_cons v i [] (by intro _ _ h; cases h) .wf_avail_nil
  | wf_avail_cons v₀ i₀ s hab hwf ih =>
      cases hc : OrderedType.compare v v₀ with
      | eq =>
          have heq := OrderedType.compare_eq hc
          subst v₀
          simpa [Debugvar.set_state, hc] using
            (wf_avail.wf_avail_cons v i s hab hwf)
      | lt =>
          have hlt : Pos.lt v v₀ := OrderedType.compare_lt hc
          rw [Debugvar.set_state]
          rw [hc]
          exact .wf_avail_cons v i ((v₀, i₀) :: s)
            (by
              intro x info hmem
              rcases List.mem_cons.mp hmem with hhead | htail
              · cases hhead; exact hlt
              · exact Pos.lt_trans hlt (hab x info htail))
            (.wf_avail_cons v₀ i₀ s hab hwf)
      | gt =>
          have hgt : Pos.lt v₀ v := OrderedType.compare_gt hc
          rw [Debugvar.set_state]
          rw [hc]
          exact .wf_avail_cons v₀ i₀ (Debugvar.set_state v i s)
            (by
              intro x info hmem
              rcases set_state_3 v i hwf hmem with hnew | hold
              · rw [hnew.1]; exact hgt
              · exact hab x info hold.2)
            ih

/-- `Debugvarproof.remove_state_1`. -/
theorem remove_state_1 (v : Ident) (i : debuginfo) {s : avail}
    (hwf : wf_avail s) : (v, i) ∉ Debugvar.remove_state v s := by
  induction hwf with
  | wf_avail_nil => simp [Debugvar.remove_state]
  | wf_avail_cons v₀ i₀ s hab hwf ih =>
      cases hc : OrderedType.compare v v₀ with
      | eq =>
          have heq := OrderedType.compare_eq hc
          subst v₀
          simp only [Debugvar.remove_state, hc]
          intro hmem
          exact Pos.lt_irrefl v (hab v i hmem)
      | lt =>
          have hlt : Pos.lt v v₀ := OrderedType.compare_lt hc
          simp only [Debugvar.remove_state, hc]
          intro hmem
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead; exact Pos.lt_irrefl v hlt
          · exact Pos.lt_irrefl v (Pos.lt_trans hlt (hab v i htail))
      | gt =>
          have hgt : Pos.lt v₀ v := OrderedType.compare_gt hc
          simp only [Debugvar.remove_state, hc]
          intro hmem
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead; exact Pos.lt_irrefl v hgt
          · exact ih htail

/-- `Debugvarproof.remove_state_2`. -/
theorem remove_state_2 (v : Ident) {v' : Ident} {i' : debuginfo}
    {s : avail} (hne : v' ≠ v) (hmem : (v', i') ∈ s) :
    (v', i') ∈ Debugvar.remove_state v s := by
  induction s with
  | nil => cases hmem
  | cons head rest ih =>
      rcases head with ⟨v₁, i₁⟩
      rcases List.mem_cons.mp hmem with hhead | htail
      · cases hhead
        cases hc : OrderedType.compare v v' with
        | eq => exact (hne (OrderedType.compare_eq hc).symm).elim
        | lt => simp [Debugvar.remove_state, hc]
        | gt => simp [Debugvar.remove_state, hc]
      · cases hc : OrderedType.compare v v₁ with
        | eq =>
            have heq := OrderedType.compare_eq hc
            subst v₁
            simpa [Debugvar.remove_state, hc] using htail
        | lt => simp [Debugvar.remove_state, hc, htail]
        | gt => simp [Debugvar.remove_state, hc, ih htail]

/-- `Debugvarproof.remove_state_3`. -/
theorem remove_state_3 (v : Ident) {v' : Ident} {i' : debuginfo}
    {s : avail} (hwf : wf_avail s)
    (hmem : (v', i') ∈ Debugvar.remove_state v s) :
    v' ≠ v ∧ (v', i') ∈ s := by
  induction hwf with
  | wf_avail_nil => simp [Debugvar.remove_state] at hmem
  | wf_avail_cons v₀ i₀ s hab hwf ih =>
      cases hc : OrderedType.compare v v₀ with
      | eq =>
          have heq := OrderedType.compare_eq hc
          subst v₀
          simp only [Debugvar.remove_state, hc] at hmem
          exact ⟨fun hv => Pos.lt_irrefl v (hv ▸ hab v' i' hmem),
            List.mem_cons_of_mem _ hmem⟩
      | lt =>
          have hlt : Pos.lt v v₀ := OrderedType.compare_lt hc
          simp only [Debugvar.remove_state, hc] at hmem
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead
            exact ⟨fun hv => Pos.lt_irrefl v (hv ▸ hlt), List.Mem.head _⟩
          · refine ⟨?_, List.mem_cons_of_mem _ htail⟩
            intro hv
            subst v'
            exact Pos.lt_irrefl v (Pos.lt_trans hlt (hab v i' htail))
      | gt =>
          have hgt : Pos.lt v₀ v := OrderedType.compare_gt hc
          simp only [Debugvar.remove_state, hc] at hmem
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead
            exact ⟨Pos.lt_ne hgt, List.Mem.head _⟩
          · have h := ih htail
            exact ⟨h.1, List.mem_cons_of_mem _ h.2⟩

/-- `Debugvarproof.wf_remove_state`. -/
theorem wf_remove_state (v : Ident) {s : avail} (hwf : wf_avail s) :
    wf_avail (Debugvar.remove_state v s) := by
  induction hwf with
  | wf_avail_nil => exact .wf_avail_nil
  | wf_avail_cons v₀ i₀ s hab hwf ih =>
      cases hc : OrderedType.compare v v₀ with
      | eq => simpa [Debugvar.remove_state, hc] using hwf
      | lt =>
          simpa [Debugvar.remove_state, hc] using
            (wf_avail.wf_avail_cons v₀ i₀ s hab hwf)
      | gt =>
          rw [Debugvar.remove_state]
          rw [hc]
          exact .wf_avail_cons v₀ i₀ (Debugvar.remove_state v s)
            (by
              intro x info hmem
              exact hab x info (remove_state_3 v hwf hmem).2)
            ih

/-- `Debugvarproof.wf_filter`. -/
theorem wf_filter (pred : Ident × debuginfo → Bool) {s : avail}
    (hwf : wf_avail s) : wf_avail (s.filter pred) := by
  induction hwf with
  | wf_avail_nil => exact .wf_avail_nil
  | wf_avail_cons v i s hab hwf ih =>
      cases hp : pred (v, i) with
      | false => simpa [List.filter, hp] using ih
      | true =>
          simp only [List.filter, hp]
          exact .wf_avail_cons v i (s.filter pred)
            (by
              intro x info hmem
              exact hab x info (List.mem_filter.mp hmem).1)
            ih

/-- `Debugvarproof.join_1`. -/
theorem join_1 (v : Ident) (i : debuginfo) {s₁ : avail}
    (hwf₁ : wf_avail s₁) : ∀ {s₂ : avail}, wf_avail s₂ →
    (v, i) ∈ s₁ → (v, i) ∈ s₂ → (v, i) ∈ Debugvar.join s₁ s₂ := by
  induction hwf₁ with
  | wf_avail_nil => intro s₂ hwf₂ h; cases h
  | wf_avail_cons v₀ i₀ s₁ hab₁ hwf₁ ih₁ =>
      intro s₂ hwf₂
      induction hwf₂ with
      | wf_avail_nil => intro _ h; cases h
      | wf_avail_cons v₁ i₁ s₂ hab₂ hwf₂ ih₂ =>
          intro hmem₁ hmem₂
          rcases List.mem_cons.mp hmem₁ with hhead₁ | htail₁
          · rcases List.mem_cons.mp hmem₂ with hhead₂ | htail₂
            · cases hhead₁
              cases hhead₂
              simp [Debugvar.join, compare_self]
            · cases hhead₁
              have hlt := hab₂ v i htail₂
              cases hc : OrderedType.compare v v₁ with
              | eq =>
                  have heq := OrderedType.compare_eq hc
                  subst v₁
                  exact (Pos.lt_irrefl v hlt).elim
              | lt =>
                  exact (Pos.lt_irrefl v
                    (Pos.lt_trans (OrderedType.compare_lt hc) hlt)).elim
              | gt =>
                  simp only [Debugvar.join, hc]
                  exact ih₂ (List.Mem.head _) htail₂
          · rcases List.mem_cons.mp hmem₂ with hhead₂ | htail₂
            · cases hhead₂
              have hlt := hab₁ v i htail₁
              cases hc : OrderedType.compare v₀ v with
              | eq =>
                  have heq := OrderedType.compare_eq hc
                  subst v₀
                  exact (Pos.lt_irrefl v hlt).elim
              | lt =>
                  simp only [Debugvar.join, hc]
                  exact ih₁ (.wf_avail_cons v i s₂ hab₂ hwf₂)
                    htail₁ (List.Mem.head _)
              | gt =>
                  exact (Pos.lt_irrefl v₀
                    (Pos.lt_trans hlt (OrderedType.compare_gt hc))).elim
            · cases hc : OrderedType.compare v₀ v₁ with
              | eq =>
                  simp only [Debugvar.join, hc]
                  split
                  · exact List.mem_cons_of_mem _ (ih₁ hwf₂ htail₁ htail₂)
                  · exact ih₁ hwf₂ htail₁ htail₂
              | lt =>
                  simp only [Debugvar.join, hc]
                  exact ih₁ (.wf_avail_cons v₁ i₁ s₂ hab₂ hwf₂)
                    htail₁ (List.mem_cons_of_mem _ htail₂)
              | gt =>
                  simp only [Debugvar.join, hc]
                  exact ih₂ (List.mem_cons_of_mem _ htail₁) htail₂

/-- `Debugvarproof.join_2`. -/
theorem join_2 (v : Ident) (i : debuginfo) {s₁ : avail}
    (hwf₁ : wf_avail s₁) : ∀ {s₂ : avail}, wf_avail s₂ →
    (v, i) ∈ Debugvar.join s₁ s₂ → (v, i) ∈ s₁ ∧ (v, i) ∈ s₂ := by
  induction hwf₁ with
  | wf_avail_nil => intro s₂ hwf₂ h; simp [Debugvar.join] at h
  | wf_avail_cons v₀ i₀ s₁ hab₁ hwf₁ ih₁ =>
      intro s₂ hwf₂
      induction hwf₂ with
      | wf_avail_nil => intro h; simp [Debugvar.join] at h
      | wf_avail_cons v₁ i₁ s₂ hab₂ hwf₂ ih₂ =>
          intro hmem
          cases hc : OrderedType.compare v₀ v₁ with
          | eq =>
              have heq := OrderedType.compare_eq hc
              subst v₁
              simp only [Debugvar.join, hc] at hmem
              by_cases hi : i₀ = i₁
              · rw [if_pos hi] at hmem
                subst i₁
                rcases List.mem_cons.mp hmem with hhead | htail
                · cases hhead
                  exact ⟨List.Mem.head _, List.Mem.head _⟩
                · have h := ih₁ hwf₂ htail
                  exact ⟨List.mem_cons_of_mem _ h.1,
                    List.mem_cons_of_mem _ h.2⟩
              · rw [if_neg hi] at hmem
                have h := ih₁ hwf₂ hmem
                exact ⟨List.mem_cons_of_mem _ h.1,
                  List.mem_cons_of_mem _ h.2⟩
          | lt =>
              simp only [Debugvar.join, hc] at hmem
              have h := ih₁ (.wf_avail_cons v₁ i₁ s₂ hab₂ hwf₂) hmem
              exact ⟨List.mem_cons_of_mem _ h.1, h.2⟩
          | gt =>
              simp only [Debugvar.join, hc] at hmem
              have h := ih₂ hmem
              exact ⟨h.1, List.mem_cons_of_mem _ h.2⟩

/-- `Debugvarproof.wf_join`. -/
theorem wf_join {s₁ : avail} (hwf₁ : wf_avail s₁) :
    ∀ {s₂ : avail}, wf_avail s₂ → wf_avail (Debugvar.join s₁ s₂) := by
  induction hwf₁ with
  | wf_avail_nil => intro s₂ hwf₂; simp [Debugvar.join]; exact .wf_avail_nil
  | wf_avail_cons v₀ i₀ s₁ hab₁ hwf₁ ih₁ =>
      intro s₂ hwf₂
      induction hwf₂ with
      | wf_avail_nil => simp [Debugvar.join]; exact .wf_avail_nil
      | wf_avail_cons v₁ i₁ s₂ hab₂ hwf₂ ih₂ =>
          cases hc : OrderedType.compare v₀ v₁ with
          | eq =>
              have heq := OrderedType.compare_eq hc
              subst v₁
              simp only [Debugvar.join, hc]
              by_cases hi : i₀ = i₁
              · rw [if_pos hi]
                subst i₁
                exact .wf_avail_cons v₀ i₀ (Debugvar.join s₁ s₂)
                  (by
                    intro x info hmem
                    exact hab₁ x info (join_2 x info hwf₁ hwf₂ hmem).1)
                  (ih₁ hwf₂)
              · rw [if_neg hi]
                exact ih₁ hwf₂
          | lt =>
              simp only [Debugvar.join, hc]
              exact ih₁ (.wf_avail_cons v₁ i₁ s₂ hab₂ hwf₂)
          | gt =>
              simp only [Debugvar.join, hc]
              exact ih₂

/-! ## Semantic preservation -/

section Preservation

variable [ExternalCalls]
variable (prog tprog : Linear.program)
variable (TRANSF : match_prog prog tprog)
include TRANSF

private abbrev ge := Genv.globalenv prog
private abbrev tge := Genv.globalenv tprog

omit [ExternalCalls] in
/-- `Debugvarproof.symbols_preserved`. -/
theorem symbols_preserved (id : Ident) :
    Genv.find_symbol (tge tprog) id = Genv.find_symbol (ge prog) id :=
  Genv.find_symbol_transf_partial Debugvar.transf_fundef TRANSF id

omit [ExternalCalls] in
/-- `Debugvarproof.senv_preserved`. -/
theorem senv_preserved :
    Senv.equiv (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog)) :=
  Genv.senv_transf_partial Debugvar.transf_fundef TRANSF

omit [ExternalCalls] in
/-- `Debugvarproof.functions_translated`. -/
theorem functions_translated {v : Val} {f : Linear.fundef}
    (h : Genv.find_funct (ge prog) v = some f) :
    ∃ tf, Genv.find_funct (tge tprog) v = some tf ∧
      Debugvar.transf_fundef f = .ok tf :=
  Genv.find_funct_transf_partial Debugvar.transf_fundef TRANSF h

omit [ExternalCalls] in
/-- `Debugvarproof.function_ptr_translated`. -/
theorem function_ptr_translated {b : Block} {f : Linear.fundef}
    (h : Genv.find_funct_ptr (ge prog) b = some f) :
    ∃ tf, Genv.find_funct_ptr (tge tprog) b = some tf ∧
      Debugvar.transf_fundef f = .ok tf :=
  Genv.find_funct_ptr_transf_partial Debugvar.transf_fundef TRANSF h

omit TRANSF [ExternalCalls] in
/-- `Debugvarproof.sig_preserved`. -/
theorem sig_preserved {f tf : Linear.fundef}
    (h : Debugvar.transf_fundef f = .ok tf) :
    Linear.funsig tf = Linear.funsig f := by
  cases f with
  | Internal fn =>
      simp only [Debugvar.transf_fundef, transf_partial_fundef] at h
      cases ht : Debugvar.transf_function fn with
      | error msg => simp [ht] at h
      | ok tfn =>
          simp [ht] at h
          cases h
          have hm := transf_function_match ht
          cases hm
          rfl
  | External ef =>
      simp only [Debugvar.transf_fundef, transf_partial_fundef] at h
      cases h
      rfl

omit [ExternalCalls] in
/-- `Debugvarproof.find_function_translated`. -/
theorem find_function_translated {ros : Sum mreg Ident}
    {ls : Linear.locset} {f : Linear.fundef}
    (h : Linear.find_function (ge prog) ros ls = some f) :
    ∃ tf, Linear.find_function (tge tprog) ros ls = some tf ∧
      Debugvar.transf_fundef f = .ok tf := by
  cases ros with
  | inl r => exact functions_translated prog tprog TRANSF h
  | inr id =>
      simp only [Linear.find_function] at h ⊢
      rw [symbols_preserved prog tprog TRANSF id]
      cases hs : Genv.find_symbol (ge prog) id with
      | none => simp [hs] at h
      | some b =>
          simp only [hs] at h
          exact function_ptr_translated prog tprog TRANSF h

omit TRANSF [ExternalCalls] in
/-- `Debugvarproof.can_eval_safe_arg`. -/
theorem can_eval_safe_arg (senv : Senv.T) (rs : Linear.locset)
    (sp : Val) (m : Mem) (a : BuiltinArg loc)
    (hsafe : SafeBuiltinArg a) :
    ∃ v, EvalBuiltinArg senv rs sp m a v := by
  induction a with
  | BA x => exact ⟨rs x, .eval_BA x⟩
  | BA_int n => exact ⟨.Vint n, .eval_BA_int n⟩
  | BA_long n => exact ⟨.Vlong n, .eval_BA_long n⟩
  | BA_float n => exact ⟨.Vfloat n, .eval_BA_float n⟩
  | BA_single n => exact ⟨.Vsingle n, .eval_BA_single n⟩
  | BA_splitlong hi lo ihhi ihlo =>
      rcases hsafe with ⟨hsafeHi, hsafeLo⟩
      obtain ⟨vhi, hhi⟩ := ihhi hsafeHi
      obtain ⟨vlo, hlo⟩ := ihlo hsafeLo
      exact ⟨Val.longofwords vhi vlo,
        .eval_BA_splitlong hi lo vhi vlo hhi hlo⟩
  | BA_loadstack _ _ | BA_addrstack _ | BA_loadglobal _ _ _
  | BA_addrglobal _ _ | BA_addptr _ _ _ _ =>
      exact False.elim hsafe

omit TRANSF in
private theorem step_start_range (s : List Linear.Stackframe)
    (f : Linear.Function) (sp : Val) (rs : Linear.locset) (m : Mem)
    (vi : Ident × debuginfo) (c : Linear.code) :
    Linear.Step (tge tprog)
      (.State s f sp (Debugvar.add_start_range vi c) rs m) E0
      (.State s f sp c rs m) := by
  rcases vi with ⟨id, info⟩
  rcases info with ⟨arg, hsafe⟩
  obtain ⟨v, heval⟩ := can_eval_safe_arg
    (Genv.to_senv (tge tprog)) rs sp m arg hsafe
  refine .exec_Lbuiltin s f sp rs m
    (.EF_debug (Pos.ofNat 3) id []) [arg] .BR_none c [v]
    E0 Vundef rs m ?_ ?_ ?_
  · exact .cons heval .nil
  · exact ExtcallDebugSem.intro [v] m
  · rfl

omit TRANSF in
private theorem step_end_range (s : List Linear.Stackframe)
    (f : Linear.Function) (sp : Val) (rs : Linear.locset) (m : Mem)
    (vi : Ident × debuginfo) (c : Linear.code) :
    Linear.Step (tge tprog)
      (.State s f sp (Debugvar.add_end_range vi c) rs m) E0
      (.State s f sp c rs m) := by
  rcases vi with ⟨id, info⟩
  refine .exec_Lbuiltin s f sp rs m
    (.EF_debug (Pos.ofNat 4) id []) [] .BR_none c []
    E0 Vundef rs m ?_ ?_ ?_
  · exact .nil
  · exact ExtcallDebugSem.intro [] m
  · rfl

omit TRANSF in
private theorem eval_start_ranges (s : List Linear.Stackframe)
    (f : Linear.Function) (sp : Val) (rs : Linear.locset) (m : Mem) :
    ∀ (born : avail) (c : Linear.code),
      Smallstep.Star Linear.Step (tge tprog)
        (.State s f sp (born.foldr Debugvar.add_start_range c) rs m) E0
        (.State s f sp c rs m) := by
  intro born
  induction born with
  | nil => intro c; exact .refl _
  | cons vi rest ih =>
      intro c
      exact .step (step_start_range tprog s f sp rs m vi _)
        (ih c) rfl

omit TRANSF in
private theorem eval_end_ranges (s : List Linear.Stackframe)
    (f : Linear.Function) (sp : Val) (rs : Linear.locset) (m : Mem) :
    ∀ (killed : avail) (c : Linear.code),
      Smallstep.Star Linear.Step (tge tprog)
        (.State s f sp (killed.foldr Debugvar.add_end_range c) rs m) E0
        (.State s f sp c rs m) := by
  intro killed
  induction killed with
  | nil => intro c; exact .refl _
  | cons vi rest ih =>
      intro c
      exact .step (step_end_range tprog s f sp rs m vi _)
        (ih c) rfl

omit TRANSF in
/-- `Debugvarproof.eval_add_delta_ranges`. -/
theorem eval_add_delta_ranges (s : List Linear.Stackframe)
    (f : Linear.Function) (sp : Val) (c : Linear.code)
    (rs : Linear.locset) (m : Mem) (before after : Option avail) :
    Smallstep.Star Linear.Step (tge tprog)
      (.State s f sp (Debugvar.add_delta_ranges before after c) rs m) E0
      (.State s f sp c rs m) := by
  unfold Debugvar.add_delta_ranges
  cases Debugvar.delta_state before after with
  | mk killed born =>
      exact Smallstep.star_trans Linear.Step
        (eval_end_ranges tprog s f sp rs m killed _)
        (eval_start_ranges tprog s f sp rs m born c) rfl

/-! ### Matching states -/

/-- `Debugvarproof.match_stackframes`. -/
inductive match_stackframes : Linear.Stackframe → Linear.Stackframe → Prop where
  | match_stackframe_intro (f : Linear.Function) (sp : Val)
      (rs : Linear.locset) (c : Linear.code) (tf : Linear.Function)
      (tc : Linear.code) (before after : Option avail) :
      match_function f tf → match_code c tc →
      match_stackframes (.Stackframe f sp rs c)
        (.Stackframe tf sp rs (Debugvar.add_delta_ranges before after tc))

/-- `Debugvarproof.match_states`. -/
inductive match_states : Linear.State → Linear.State → Prop where
  | match_states_instr (s : List Linear.Stackframe) (f : Linear.Function)
      (sp : Val) (c : Linear.code) (rs : Linear.locset) (m : Mem)
      (tf : Linear.Function) (ts : List Linear.Stackframe)
      (tc : Linear.code) :
      ListForall2 match_stackframes s ts →
      match_function f tf → match_code c tc →
      match_states (.State s f sp c rs m) (.State ts tf sp tc rs m)
  | match_states_call (s : List Linear.Stackframe) (f : Linear.fundef)
      (rs : Linear.locset) (m : Mem) (tf : Linear.fundef)
      (ts : List Linear.Stackframe) :
      ListForall2 match_stackframes s ts →
      Debugvar.transf_fundef f = .ok tf →
      match_states (.Callstate s f rs m) (.Callstate ts tf rs m)
  | match_states_return (s : List Linear.Stackframe)
      (rs : Linear.locset) (m : Mem) (ts : List Linear.Stackframe) :
      ListForall2 match_stackframes s ts →
      match_states (.Returnstate s rs m) (.Returnstate ts rs m)

omit TRANSF [ExternalCalls] in
/-- `Debugvarproof.parent_locset_match`. -/
theorem parent_locset_match {s ts : List Linear.Stackframe}
    (h : ListForall2 match_stackframes s ts) :
    Linear.parent_locset ts = Linear.parent_locset s := by
  cases h with
  | nil => rfl
  | cons hframe _ => cases hframe; rfl

omit [ExternalCalls] TRANSF in
private theorem match_stack_cons_inv {frame : Linear.Stackframe}
    {s ts : List Linear.Stackframe}
    (h : ListForall2 match_stackframes (frame :: s) ts) :
    ∃ tframe ts', ts = tframe :: ts' ∧
      match_stackframes frame tframe ∧
      ListForall2 match_stackframes s ts' := by
  cases h with
  | cons hframe htail => exact ⟨_, _, rfl, hframe, htail⟩

omit [ExternalCalls] TRANSF in
private theorem match_stackframe_inv {f : Linear.Function} {sp : Val}
    {rs : Linear.locset} {c : Linear.code} {tframe : Linear.Stackframe}
    (h : match_stackframes (.Stackframe f sp rs c) tframe) :
    ∃ tf tc before after,
      tframe = .Stackframe tf sp rs
        (Debugvar.add_delta_ranges before after tc) ∧
      match_function f tf ∧ match_code c tc :=
  match h with
  | .match_stackframe_intro f sp rs c tf tc before after hfun hcode =>
      ⟨tf, tc, before, after, rfl, hfun, hcode⟩

omit TRANSF in
private theorem plus_step_add_delta
    (ts : List Linear.Stackframe) (tf : Linear.Function) (sp : Val)
    (tc : Linear.code) (rs : Linear.locset) (m : Mem)
    (before after : Option avail) {st : Linear.State} {t : Trace}
    (hstep : Linear.Step (tge tprog) st t
      (.State ts tf sp (Debugvar.add_delta_ranges before after tc) rs m)) :
    Smallstep.Plus Linear.Step (tge tprog) st t
      (.State ts tf sp tc rs m) :=
  .left hstep
    (eval_add_delta_ranges tprog ts tf sp tc rs m before after)
    (E0_right t).symm

/-! ### The simulation diagram -/

/-- `Debugvarproof.transf_step_correct`. -/
theorem transf_step_correct {st₁ st₂ : Linear.State} {t : Trace}
    (hstep : Linear.Step (ge prog) st₁ t st₂)
    {tst₁ : Linear.State} (hmatch : match_states st₁ tst₁) :
    ∃ tst₂, Smallstep.Plus Linear.Step (tge tprog) tst₁ t tst₂ ∧
      match_states st₂ tst₂ := by
  cases hstep with
  | exec_Lgetstack s f sp sl ofs ty dst c rs m rs' hrs =>
      cases hmatch with
      | match_states_instr _ _ _ _ _ _ tf ts _ hstacks hfun hcode =>
          cases hcode with
          | match_code_cons _ before after _ tc htail =>
              refine ⟨.State ts tf sp tc rs' m, ?_,
                .match_states_instr s f sp c rs' m tf ts tc
                  hstacks hfun htail⟩
              apply plus_step_add_delta tprog
              exact .exec_Lgetstack ts tf sp sl ofs ty dst _ rs m rs' hrs
  | exec_Lsetstack s f sp src sl ofs ty c rs m rs' hrs =>
      cases hmatch with
      | match_states_instr _ _ _ _ _ _ tf ts _ hstacks hfun hcode =>
          cases hcode with
          | match_code_cons _ before after _ tc htail =>
              refine ⟨.State ts tf sp tc rs' m, ?_,
                .match_states_instr s f sp c rs' m tf ts tc
                  hstacks hfun htail⟩
              apply plus_step_add_delta tprog
              exact .exec_Lsetstack ts tf sp src sl ofs ty _ rs m rs' hrs
  | exec_Lop s f sp op args res c rs m v rs' heval hrs =>
      cases hmatch with
      | match_states_instr _ _ _ _ _ _ tf ts _ hstacks hfun hcode =>
          cases hcode with
          | match_code_cons _ before after _ tc htail =>
              have heval' : eval_operation (tge tprog) sp op
                  (LTL.reglist rs args) m = some v :=
                (eval_operation_preserved (ge prog) (tge tprog)
                  (symbols_preserved prog tprog TRANSF) sp op
                  (LTL.reglist rs args) m).trans heval
              refine ⟨.State ts tf sp tc rs' m, ?_,
                .match_states_instr s f sp c rs' m tf ts tc
                  hstacks hfun htail⟩
              apply plus_step_add_delta tprog
              exact .exec_Lop ts tf sp op args res _ rs m v rs' heval' hrs
  | exec_Lload s f sp chunk addr args dst c rs m a v rs' haddr hload hrs =>
      cases hmatch with
      | match_states_instr _ _ _ _ _ _ tf ts _ hstacks hfun hcode =>
          cases hcode with
          | match_code_cons _ before after _ tc htail =>
              have haddr' : eval_addressing (tge tprog) sp addr
                  (LTL.reglist rs args) = some a :=
                (eval_addressing_preserved (ge prog) (tge tprog)
                  (symbols_preserved prog tprog TRANSF) sp addr
                  (LTL.reglist rs args)).trans haddr
              refine ⟨.State ts tf sp tc rs' m, ?_,
                .match_states_instr s f sp c rs' m tf ts tc
                  hstacks hfun htail⟩
              apply plus_step_add_delta tprog
              exact .exec_Lload ts tf sp chunk addr args dst _ rs m a v rs'
                haddr' hload hrs
  | exec_Lstore s f sp chunk addr args src c rs m m' a rs' haddr hstore hrs =>
      cases hmatch with
      | match_states_instr _ _ _ _ _ _ tf ts _ hstacks hfun hcode =>
          cases hcode with
          | match_code_cons _ before after _ tc htail =>
              have haddr' : eval_addressing (tge tprog) sp addr
                  (LTL.reglist rs args) = some a :=
                (eval_addressing_preserved (ge prog) (tge tprog)
                  (symbols_preserved prog tprog TRANSF) sp addr
                  (LTL.reglist rs args)).trans haddr
              refine ⟨.State ts tf sp tc rs' m', ?_,
                .match_states_instr s f sp c rs' m' tf ts tc
                  hstacks hfun htail⟩
              apply plus_step_add_delta tprog
              exact .exec_Lstore ts tf sp chunk addr args src _ rs m m' a rs'
                haddr' hstore hrs
  | exec_Lcall s f sp sig ros c rs m fd hfind hsig =>
      cases hmatch with
      | match_states_instr _ _ _ _ _ _ tf ts _ hstacks hfun hcode =>
          cases hcode with
          | match_code_cons _ before after _ tc htail =>
              obtain ⟨tfd, hfind', htrans⟩ :=
                find_function_translated prog tprog TRANSF hfind
              have hsig' : sig = Linear.funsig tfd := by
                rw [sig_preserved htrans]
                exact hsig
              refine ⟨.Callstate
                (.Stackframe tf sp rs
                  (Debugvar.add_delta_ranges before after tc) :: ts)
                tfd rs m, ?_, ?_⟩
              · apply Smallstep.plus_one
                exact .exec_Lcall ts tf sp sig ros
                  (Debugvar.add_delta_ranges before after tc) rs m tfd
                  hfind' hsig'
              · exact .match_states_call
                  (.Stackframe f sp rs c :: s) fd rs m tfd
                  (.Stackframe tf sp rs
                    (Debugvar.add_delta_ranges before after tc) :: ts)
                  (.cons (.match_stackframe_intro f sp rs c tf tc before after
                    hfun htail) hstacks) htrans
  | exec_Ltailcall s f stackBlock sig ros c rs m rs' fd m'
      hrs hfind hsig hfree =>
      cases hmatch with
      | match_states_instr _ _ _ _ _ _ tf ts _ hstacks hfun hcode =>
          cases hcode with
          | match_code_cons _ before after _ tc htail =>
              obtain ⟨tfd, hfind', htrans⟩ :=
                find_function_translated prog tprog TRANSF hfind
              have hparent := parent_locset_match hstacks
              have hsig' : sig = Linear.funsig tfd := by
                rw [sig_preserved htrans]
                exact hsig
              refine ⟨.Callstate ts tfd rs' m', ?_, ?_⟩
              · apply Smallstep.plus_one
                exact .exec_Ltailcall ts tf stackBlock sig ros
                  (Debugvar.add_delta_ranges before after tc) rs m rs' tfd m'
                  (by simpa [hparent] using hrs) hfind' hsig'
                  (by cases hfun; exact hfree)
              · exact .match_states_call s fd rs' m' tfd ts hstacks htrans
  | exec_Lbuiltin s f sp rs m ef args res c vargs t vres rs' m'
      hargs hext hrs =>
      cases hmatch with
      | match_states_instr _ _ _ _ _ _ tf ts _ hstacks hfun hcode =>
          cases hcode with
          | match_code_cons _ before after _ tc htail =>
              have hargs' := eval_builtin_args_preserved
                (symbols_preserved prog tprog TRANSF) hargs
              have hext' := external_call_symbols_preserved ef _ _ _ _ _ _ _
                (senv_preserved prog tprog TRANSF) hext
              refine ⟨.State ts tf sp tc rs' m', ?_,
                .match_states_instr s f sp c rs' m' tf ts tc
                  hstacks hfun htail⟩
              apply plus_step_add_delta tprog
              exact .exec_Lbuiltin ts tf sp rs m ef args res _ vargs t vres
                rs' m' hargs' hext' hrs
  | exec_Llabel s f sp lbl c rs m =>
      cases hmatch with
      | match_states_instr _ _ _ _ _ _ tf ts _ hstacks hfun hcode =>
          cases hcode with
          | match_code_cons _ before after _ tc htail =>
              refine ⟨.State ts tf sp tc rs m, ?_,
                .match_states_instr s f sp c rs m tf ts tc
                  hstacks hfun htail⟩
              apply plus_step_add_delta tprog
              exact .exec_Llabel ts tf sp lbl _ rs m
  | exec_Lgoto s f sp lbl c rs m c' hfind =>
      cases hmatch with
      | match_states_instr _ _ _ _ _ _ tf ts _ hstacks hfun hcode =>
          cases hcode with
          | match_code_cons _ before after _ tc htail =>
              obtain ⟨before', after', tc', hfind', hcode'⟩ :=
                find_label_match hfun hfind
              refine ⟨.State ts tf sp tc' rs m, ?_,
                .match_states_instr s f sp c' rs m tf ts tc'
                  hstacks hfun hcode'⟩
              apply plus_step_add_delta tprog
              exact .exec_Lgoto ts tf sp lbl
                (Debugvar.add_delta_ranges before after tc) rs m _ hfind'
  | exec_Lcond_true s f sp cond args lbl c rs m rs' c'
      heval hrs hfind =>
      cases hmatch with
      | match_states_instr _ _ _ _ _ _ tf ts _ hstacks hfun hcode =>
          cases hcode with
          | match_code_cons _ before after _ tc htail =>
              obtain ⟨before', after', tc', hfind', hcode'⟩ :=
                find_label_match hfun hfind
              refine ⟨.State ts tf sp tc' rs' m, ?_,
                .match_states_instr s f sp c' rs' m tf ts tc'
                  hstacks hfun hcode'⟩
              apply plus_step_add_delta tprog
              exact .exec_Lcond_true ts tf sp cond args lbl
                (Debugvar.add_delta_ranges before after tc) rs m rs' _
                heval hrs hfind'
  | exec_Lcond_false s f sp cond args lbl c rs m rs' heval hrs =>
      cases hmatch with
      | match_states_instr _ _ _ _ _ _ tf ts _ hstacks hfun hcode =>
          cases hcode with
          | match_code_cons _ before after _ tc htail =>
              refine ⟨.State ts tf sp tc rs' m, ?_,
                .match_states_instr s f sp c rs' m tf ts tc
                  hstacks hfun htail⟩
              apply plus_step_add_delta tprog
              exact .exec_Lcond_false ts tf sp cond args lbl _ rs m rs'
                heval hrs
  | exec_Ljumptable s f sp arg table c rs m n lbl c' rs'
      harg hnth hfind hrs =>
      cases hmatch with
      | match_states_instr _ _ _ _ _ _ tf ts _ hstacks hfun hcode =>
          cases hcode with
          | match_code_cons _ before after _ tc htail =>
              obtain ⟨before', after', tc', hfind', hcode'⟩ :=
                find_label_match hfun hfind
              refine ⟨.State ts tf sp tc' rs' m, ?_,
                .match_states_instr s f sp c' rs' m tf ts tc'
                  hstacks hfun hcode'⟩
              apply plus_step_add_delta tprog
              exact .exec_Ljumptable ts tf sp arg table
                (Debugvar.add_delta_ranges before after tc) rs m n lbl _ rs'
                harg hnth hfind' hrs
  | exec_Lreturn s f stackBlock c rs m m' hfree =>
      cases hmatch with
      | match_states_instr _ _ _ _ _ _ tf ts _ hstacks hfun hcode =>
          cases hcode with
          | match_code_cons _ before after _ tc htail =>
              have hparent := parent_locset_match hstacks
              have hstack : tf.fn_stacksize = f.fn_stacksize := by
                cases hfun
                rfl
              have hfree' : Mem.free m stackBlock 0 tf.fn_stacksize = some m' := by
                rw [hstack]
                exact hfree
              refine ⟨.Returnstate ts
                (LTL.return_regs (Linear.parent_locset s) rs) m', ?_, ?_⟩
              · apply Smallstep.plus_one
                simpa [hparent] using
                  (Linear.Step.exec_Lreturn (ge := tge tprog) ts tf stackBlock
                    (Debugvar.add_delta_ranges before after tc) rs m m' hfree')
              · exact .match_states_return s _ m' ts hstacks
  | exec_function_internal s f rs m rs' m' stackBlock halloc hrs =>
      cases hmatch with
      | match_states_call _ _ _ _ tf ts hstacks htrans =>
          cases ht : Debugvar.transf_function f with
          | error msg =>
              simp [Debugvar.transf_fundef, transf_partial_fundef, ht] at htrans
          | ok translated =>
              cases tf with
              | External ef =>
                  simp [Debugvar.transf_fundef, transf_partial_fundef, ht]
                    at htrans
              | Internal target =>
                  have heq : translated = target := by
                    simpa [Debugvar.transf_fundef, transf_partial_fundef, ht]
                      using htrans
                  have htTarget : Debugvar.transf_function f = .ok target := by
                    simpa [heq] using ht
                  have hfun := transf_function_match htTarget
                  obtain ⟨tc, htarget, hcode⟩ := match_function_inv hfun
                  have hstack : target.fn_stacksize = f.fn_stacksize := by
                    simp [htarget]
                  have halloc' :
                      m.alloc 0 target.fn_stacksize = (m', stackBlock) := by
                    simpa [hstack] using halloc
                  refine ⟨.State ts target (.Vptr stackBlock POfs.zero)
                    target.fn_code rs' m', ?_, ?_⟩
                  · apply Smallstep.plus_one
                    exact .exec_function_internal ts target rs m rs' m'
                      stackBlock halloc' hrs
                  · have hcode' : match_code f.fn_code target.fn_code := by
                      simpa [htarget] using hcode
                    exact .match_states_instr s f (.Vptr stackBlock POfs.zero)
                      f.fn_code rs' m' target ts target.fn_code hstacks
                      hfun hcode'
  | exec_function_external s ef args result rs₁ rs₂ m t m'
      hargs hext hrs =>
      cases hmatch with
      | match_states_call _ _ _ _ tf ts hstacks htrans =>
          simp only [Debugvar.transf_fundef, transf_partial_fundef] at htrans
          cases htrans
          have hext' := external_call_symbols_preserved ef _ _ _ _ _ _ _
            (senv_preserved prog tprog TRANSF) hext
          refine ⟨.Returnstate ts rs₂ m', ?_,
            .match_states_return s rs₂ m' ts hstacks⟩
          apply Smallstep.plus_one
          exact .exec_function_external ts ef args result rs₁ rs₂ m t m'
            hargs hext' hrs
  | exec_return s f sp rs₀ c rs m =>
      cases hmatch with
      | match_states_return _ _ _ ts hstacks =>
          obtain ⟨tframe, ts', rfl, hframe, htail⟩ :=
            match_stack_cons_inv hstacks
          obtain ⟨tf, tc, before, after, rfl, hfun, hcode⟩ :=
            match_stackframe_inv hframe
          refine ⟨.State ts' tf sp tc rs m, ?_,
            .match_states_instr s f sp c rs m tf ts' tc
              htail hfun hcode⟩
          apply plus_step_add_delta tprog
          exact .exec_return ts' tf sp rs₀
            (Debugvar.add_delta_ranges before after tc) rs m

omit [ExternalCalls] in
/-- `Debugvarproof.transf_initial_states`. -/
theorem transf_initial_states {st₁ : Linear.State}
    (hinit : Linear.InitialState prog st₁) :
    ∃ st₂, Linear.InitialState tprog st₂ ∧ match_states st₁ st₂ := by
  cases hinit with
  | initial_state_intro b f m₀ hmem hsymbol hfun hsig =>
      obtain ⟨tf, htfun, htrans⟩ :=
        function_ptr_translated prog tprog TRANSF hfun
      refine ⟨Linear.State.Callstate [] tf (Locmap.init .Vundef) m₀,
        ?_, ?_⟩
      · apply Linear.InitialState.initial_state_intro b tf m₀
        · exact Genv.init_mem_transf_partial
            Debugvar.transf_fundef TRANSF hmem
        · rw [match_program_main TRANSF,
            symbols_preserved prog tprog TRANSF]
          exact hsymbol
        · exact htfun
        · rw [sig_preserved htrans]
          exact hsig
      · exact .match_states_call [] f (Locmap.init .Vundef) m₀
          tf [] .nil htrans

omit [ExternalCalls] TRANSF in
/-- `Debugvarproof.transf_final_states`. -/
theorem transf_final_states {st₁ st₂ : Linear.State} {r : Int32}
    (hmatch : match_states st₁ st₂)
    (hfinal : Linear.FinalState st₁ r) : Linear.FinalState st₂ r := by
  cases hfinal
  rename_i rs m hresult
  cases hmatch with
  | match_states_return _ _ _ ts hstacks =>
      cases hstacks
      exact .final_state_intro rs m r hresult

/-- `Debugvarproof.transf_program_correct`. -/
theorem transf_program_correct :
    Smallstep.ForwardSimulation (Linear.semantics prog)
      (Linear.semantics tprog) := by
  apply Smallstep.forward_simulation_plus
    (senv_preserved prog tprog TRANSF).2.1 match_states
    (fun _ h => transf_initial_states prog tprog TRANSF h)
    (fun _ _ _ hm hf => transf_final_states hm hf)
  intro st₁ t st₁' hstep st₂ hmatch
  exact transf_step_correct prog tprog TRANSF hstep hmatch

end Preservation

end Debugvarproof
end LCC
