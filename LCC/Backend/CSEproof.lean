/-
  LCC — Lean C Compiler
  Port of CompCert `backend/CSEproof.v`.
-/
import LCC.Backend.CSE
import LCC.X86.CombineOpproof

namespace LCC
namespace CSEproof

open RTL ValueDomain ValueAnalysis CSEdomain CSE

/-! ## Program matching -/

/-- `CSEproof.match_prog`. -/
def match_prog [CompilerOptions] (prog tprog : RTL.program) : Prop :=
  match_program
    (fun cu f tf =>
      CSE.transf_fundef (prog_defmap cu) (romem_for cu) f = .ok tf)
    Eq prog tprog

/-- `CSEproof.transf_program_match`. -/
theorem transf_program_match [CompilerOptions] {prog tprog : RTL.program}
    (h : CSE.transf_program prog = .ok tprog) :
    match_prog prog tprog := by
  exact match_transform_partial_program_contextual
    (fun cu f tf =>
      CSE.transf_fundef (prog_defmap cu) (romem_for cu) f = .ok tf)
    (CSE.transf_fundef (prog_defmap prog) (romem_for prog)) prog tprog h
    (fun _ _ htf => htf)

/-! ## Soundness of operations over value numberings -/

/-- `CSEproof.wf_equation_incr`. -/
theorem wf_equation_incr {next₁ next₂ : valnum} {e : equation}
    (hwf : wf_equation next₁ e) (hle : Pos.le next₁ next₂) :
    wf_equation next₂ e := by
  cases e with
  | Eq v strict r =>
      exact ⟨Pos.lt_le_trans hwf.1 hle,
        fun x hx => Pos.lt_le_trans (hwf.2 x hx) hle⟩

/-! ## Extensionality with respect to valuations -/

/-- `CSEproof.valu_agree`. -/
def valu_agree (valu₁ valu₂ : valuation) (upto : valnum) : Prop :=
  ∀ v, Pos.lt v upto → valu₂ v = valu₁ v

/-- `CSEproof.valu_agree_refl`. -/
theorem valu_agree_refl (valu : valuation) (upto : valnum) :
    valu_agree valu valu upto := by
  intro _ _
  rfl

section EXTEN

variable (valu₁ : valuation) (upto : valnum) (valu₂ : valuation)
variable (AGREE : valu_agree valu₁ valu₂ upto)
variable (ge : RTL.genv) (sp : Val) (rs : regset) (m : Mem)

include AGREE

/-- `CSEproof.valnums_val_exten`. -/
theorem valnums_val_exten {vl : List valnum}
    (hbound : ∀ v, v ∈ vl → Pos.lt v upto) :
    vl.map valu₂ = vl.map valu₁ := by
  apply List.map_congr_left
  intro v hv
  exact AGREE v (hbound v hv)

/-- `CSEproof.builtin_arg_val_exten`. -/
theorem builtin_arg_val_exten {a : BuiltinArg valnum} {v : Val}
    (heval : EvalBuiltinArg (Genv.to_senv ge) valu₁ sp m a v)
    (hbound : ∀ vn, vn ∈ params_of_builtin_arg a → Pos.lt vn upto) :
    EvalBuiltinArg (Genv.to_senv ge) valu₂ sp m a v := by
  induction heval with
  | eval_BA x =>
      rw [← AGREE x (hbound x (by simp [params_of_builtin_arg]))]
      exact .eval_BA x
  | eval_BA_int n => exact .eval_BA_int n
  | eval_BA_long n => exact .eval_BA_long n
  | eval_BA_float n => exact .eval_BA_float n
  | eval_BA_single n => exact .eval_BA_single n
  | eval_BA_loadstack chunk ofs v hload =>
      exact .eval_BA_loadstack chunk ofs v hload
  | eval_BA_addrstack ofs => exact .eval_BA_addrstack ofs
  | eval_BA_loadglobal chunk id ofs v hload =>
      exact .eval_BA_loadglobal chunk id ofs v hload
  | eval_BA_addrglobal id ofs => exact .eval_BA_addrglobal id ofs
  | eval_BA_splitlong hi lo vhi vlo hhi hlo ihhi ihlo =>
      exact .eval_BA_splitlong hi lo vhi vlo
        (ihhi (fun vn hvn => hbound vn (by
          simp only [params_of_builtin_arg, List.mem_append]
          exact Or.inl hvn)))
        (ihlo (fun vn hvn => hbound vn (by
          simp only [params_of_builtin_arg, List.mem_append]
          exact Or.inr hvn)))
  | eval_BA_addptr a₁ a₂ v₁ v₂ h₁ h₂ ih₁ ih₂ =>
      exact .eval_BA_addptr a₁ a₂ v₁ v₂
        (ih₁ (fun vn hvn => hbound vn (by
          simp only [params_of_builtin_arg, List.mem_append]
          exact Or.inl hvn)))
        (ih₂ (fun vn hvn => hbound vn (by
          simp only [params_of_builtin_arg, List.mem_append]
          exact Or.inr hvn)))

/-- `CSEproof.builtin_args_val_exten`. -/
theorem builtin_args_val_exten {al : List (BuiltinArg valnum)}
    {vl : List Val}
    (heval : EvalBuiltinArgs (Genv.to_senv ge) valu₁ sp m al vl)
    (hbound : ∀ vn, vn ∈ params_of_builtin_args al → Pos.lt vn upto) :
    EvalBuiltinArgs (Genv.to_senv ge) valu₂ sp m al vl := by
  induction heval with
  | nil => exact .nil
  | @cons a al v vl ha ht iht =>
      exact .cons
        (builtin_arg_val_exten valu₁ upto valu₂ AGREE ge sp m ha
          (fun vn hvn => hbound vn (by
            simp only [params_of_builtin_args, List.foldr_cons, List.mem_append]
            exact Or.inl hvn)))
        (iht (fun vn hvn => hbound vn (by
          simp only [params_of_builtin_args, List.foldr_cons, List.mem_append]
          exact Or.inr hvn)))

/-- `CSEproof.rhs_eval_to_exten`. -/
theorem rhs_eval_to_exten {r : rhs} {v : Val}
    (heval : rhs_eval_to valu₁ ge sp m r v)
    (hbound : ∀ vn, vn ∈ valnums_rhs r → Pos.lt vn upto) :
    rhs_eval_to valu₂ ge sp m r v := by
  cases heval with
  | op_eval_to op vl v hop =>
      apply rhs_eval_to.op_eval_to
      rw [valnums_val_exten valu₁ upto valu₂ AGREE]
      · exact hop
      · simpa [valnums_rhs] using hbound
  | load_eval_to chunk addr vl a v p haddr hload =>
      apply rhs_eval_to.load_eval_to
      · rw [valnums_val_exten valu₁ upto valu₂ AGREE]
        · exact haddr
        · simpa [valnums_rhs] using hbound
      · exact hload
  | builtin_eval_to bf args vargs v hargs hsem =>
      exact .builtin_eval_to bf args vargs v
        (builtin_args_val_exten valu₁ upto valu₂ AGREE ge sp m hargs
          (by simpa [valnums_rhs] using hbound))
        hsem

/-- `CSEproof.rhs_valid_exten`. -/
theorem rhs_valid_exten {r : rhs}
    (hvalid : rhs_valid valu₁ ge sp r)
    (hbound : ∀ vn, vn ∈ valnums_rhs r → Pos.lt vn upto) :
    rhs_valid valu₂ ge sp r := by
  cases hvalid with
  | op_valid sp op vl => exact .op_valid sp op vl
  | load_valid sp' chunk addr vl p b ofs bc haddr hmatch hgenv hstack =>
      apply rhs_valid.load_valid
      · rw [valnums_val_exten valu₁ upto valu₂ AGREE]
        · exact haddr
        · simpa [valnums_rhs] using hbound
      · exact hmatch
      · exact hgenv
      · exact hstack
  | builtin_valid sp bf args => exact .builtin_valid sp bf args

/-- `CSEproof.equation_holds_exten`. -/
theorem equation_holds_exten {e : equation}
    (hholds : equation_holds valu₁ ge sp m e)
    (hwf : wf_equation upto e) :
    equation_holds valu₂ ge sp m e := by
  cases hholds with
  | eq_holds_strict l r heval hvalid =>
      apply equation_holds.eq_holds_strict
      · rw [AGREE l hwf.1]
        exact rhs_eval_to_exten valu₁ upto valu₂ AGREE ge sp m heval hwf.2
      · exact rhs_valid_exten valu₁ upto valu₂ AGREE ge sp hvalid hwf.2
  | eq_holds_lessdef l r v heval hless hvalid =>
      apply equation_holds.eq_holds_lessdef l r v
      · exact rhs_eval_to_exten valu₁ upto valu₂ AGREE ge sp m heval hwf.2
      · rw [AGREE l hwf.1]
        exact hless
      · exact rhs_valid_exten valu₁ upto valu₂ AGREE ge sp hvalid hwf.2

/-- `CSEproof.numbering_holds_exten`. -/
theorem numbering_holds_exten {n : numbering}
    (hholds : numbering_holds valu₁ ge sp rs m n)
    (hle : Pos.le n.num_next upto) :
    numbering_holds valu₂ ge sp rs m n := by
  refine ⟨hholds.num_holds_wf, ?_, ?_⟩
  · intro e he
    exact equation_holds_exten valu₁ upto valu₂ AGREE ge sp m
      (hholds.num_holds_eq e he)
      (wf_equation_incr (hholds.num_holds_wf.wf_num_eqs e he) hle)
  · intro r v hr
    rw [AGREE v (Pos.lt_le_trans
      (hholds.num_holds_wf.wf_num_reg r v hr) hle)]
    exact hholds.num_holds_reg r v hr

end EXTEN

/-! ## Introducing value numbers -/

/-- `CSEproof.valnum_reg_holds`. -/
theorem valnum_reg_holds {valu₁ : valuation} {ge : RTL.genv} {sp : Val}
    {rs : regset} {m : Mem} {n n' : numbering} {r : reg} {v : valnum}
    (hholds : numbering_holds valu₁ ge sp rs m n)
    (hvalnum : valnum_reg n r = (n', v)) :
    ∃ valu₂,
      numbering_holds valu₂ ge sp rs m n' ∧
      rs # r = valu₂ v ∧
      valu_agree valu₁ valu₂ n.num_next ∧
      Pos.lt v n'.num_next ∧
      Pos.le n.num_next n'.num_next := by
  unfold valnum_reg at hvalnum
  split at hvalnum
  · rename_i v' hget
    cases hvalnum
    exact ⟨valu₁, hholds, hholds.num_holds_reg r v hget,
      valu_agree_refl valu₁ n.num_next,
      hholds.num_holds_wf.wf_num_reg r v hget,
      Pos.le_refl n.num_next⟩
  · rename_i hget
    cases hvalnum
    let valu₂ : valuation := fun vn =>
      if vn = n.num_next then rs # r else valu₁ vn
    have hagree : valu_agree valu₁ valu₂ n.num_next := by
      intro vn hvn
      simp only [valu₂, if_neg (Pos.lt_ne hvn)]
    refine ⟨valu₂, ?_, ?_, hagree, Pos.lt_succ _, Pos.le_succ _⟩
    · refine ⟨?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro e he
          exact wf_equation_incr
            (hholds.num_holds_wf.wf_num_eqs e he) (Pos.le_succ _)
        · intro r' vn hreg
          rw [PTree.gsspec] at hreg
          split at hreg
          · cases hreg
            exact Pos.lt_succ _
          · exact Pos.lt_trans_succ
              (hholds.num_holds_wf.wf_num_reg r' vn hreg)
        · intro r' vn hmem
          rw [PMap.gsspec] at hmem
          split at hmem
          · rename_i hvn
            subst vn
            simp only [List.mem_singleton] at hmem
            subst r'
            exact PTree.gss r n.num_next n.num_reg
          · rename_i hvn
            have hold := hholds.num_holds_wf.wf_num_val r' vn hmem
            have hne : r' ≠ r := by
              intro hrr
              subst r'
              rw [hget] at hold
              cases hold
            rw [PTree.gso _ _ _ _ hne]
            exact hold
      · intro e he
        exact equation_holds_exten valu₁ n.num_next valu₂ hagree
          ge sp m (hholds.num_holds_eq e he)
          (hholds.num_holds_wf.wf_num_eqs e he)
      · intro r' vn hreg
        rw [PTree.gsspec] at hreg
        split at hreg
        · rename_i hrr
          subst r'
          cases hreg
          simp only [valu₂, if_pos rfl]
        · rename_i hrr
          have hvn := hholds.num_holds_wf.wf_num_reg r' vn hreg
          simp only [valu₂, if_neg (Pos.lt_ne hvn)]
          exact hholds.num_holds_reg r' vn hreg
    · simp only [valu₂, if_pos rfl]

/-- `CSEproof.valnum_regs_holds`. -/
theorem valnum_regs_holds (rl : List reg) {valu₁ : valuation}
    {ge : RTL.genv} {sp : Val} {rs : regset} {m : Mem}
    {n n' : numbering} {vl : List valnum}
    (hholds : numbering_holds valu₁ ge sp rs m n)
    (hvalnums : valnum_regs n rl = (n', vl)) :
    ∃ valu₂,
      numbering_holds valu₂ ge sp rs m n' ∧
      rs ## rl = vl.map valu₂ ∧
      valu_agree valu₁ valu₂ n.num_next ∧
      (∀ v, v ∈ vl → Pos.lt v n'.num_next) ∧
      Pos.le n.num_next n'.num_next := by
  induction rl generalizing valu₁ n n' vl with
  | nil =>
      simp only [valnum_regs] at hvalnums
      cases hvalnums
      exact ⟨valu₁, hholds, rfl, valu_agree_refl _ _,
        (fun _ hv => by cases hv), Pos.le_refl _⟩
  | cons r rl ih =>
      cases hreg : valnum_reg n r with
      | mk n₁ v₁ =>
          cases hregs : valnum_regs n₁ rl with
          | mk n₂ vs =>
              simp only [valnum_regs, hreg, hregs] at hvalnums
              cases hvalnums
              obtain ⟨valu₂, hholds₂, hregval, hagree₂, hv₁, hle₂⟩ :=
                valnum_reg_holds hholds hreg
              obtain ⟨valu₃, hholds₃, hregsval, hagree₃, hvs, hle₃⟩ :=
                ih hholds₂ hregs
              refine ⟨valu₃, hholds₃, ?_, ?_, ?_, ?_⟩
              · simp only [List.map_cons]
                congr 1
                · rw [hagree₃ v₁ hv₁]
                  exact hregval
              · intro x hx
                calc
                  valu₃ x = valu₂ x := hagree₃ x
                    (Pos.lt_le_trans hx hle₂)
                  _ = valu₁ x := hagree₂ x hx
              · intro x hx
                simp only [List.mem_cons] at hx
                cases hx with
                | inl h =>
                    subst x
                    exact Pos.lt_le_trans hv₁ hle₃
                | inr h => exact hvs x h
              · exact Pos.le_trans hle₂ hle₃

/-- `CSEproof.valnum_builtin_arg_holds`. -/
theorem valnum_builtin_arg_holds {ge : RTL.genv} {sp : Val} {rs : regset}
    {m : Mem} {a : BuiltinArg reg} {v : Val}
    (heval : EvalBuiltinArg (Genv.to_senv ge) (fun r => rs # r) sp m a v) :
    ∀ {valu₁ : valuation} {n n' : numbering} {a' : BuiltinArg valnum},
      numbering_holds valu₁ ge sp rs m n →
      valnum_builtin_arg n a = (n', a') →
      ∃ valu₂,
        numbering_holds valu₂ ge sp rs m n' ∧
        EvalBuiltinArg (Genv.to_senv ge) valu₂ sp m a' v ∧
        valu_agree valu₁ valu₂ n.num_next ∧
        (∀ vn, vn ∈ params_of_builtin_arg a' → Pos.lt vn n'.num_next) ∧
        Pos.le n.num_next n'.num_next := by
  induction heval with
  | eval_BA x =>
      intro valu₁ n n' a' hholds hvalnum
      cases hreg : valnum_reg n x with
      | mk n₁ vn =>
          simp only [valnum_builtin_arg, hreg] at hvalnum
          cases hvalnum
          obtain ⟨valu₂, hholds₂, hregval, hagree, hvn, hle⟩ :=
            valnum_reg_holds hholds hreg
          refine ⟨valu₂, hholds₂, ?_, hagree, ?_, hle⟩
          · rw [hregval]
            exact .eval_BA vn
          · intro x hx
            simp only [params_of_builtin_arg, List.mem_singleton] at hx
            subst x
            exact hvn
  | eval_BA_int i =>
      intro valu₁ n n' a' hholds hvalnum
      simp only [valnum_builtin_arg] at hvalnum
      cases hvalnum
      exact ⟨valu₁, hholds, .eval_BA_int i, valu_agree_refl _ _,
        (fun _ h => by simp [params_of_builtin_arg] at h), Pos.le_refl _⟩
  | eval_BA_long i =>
      intro valu₁ n n' a' hholds hvalnum
      simp only [valnum_builtin_arg] at hvalnum
      cases hvalnum
      exact ⟨valu₁, hholds, .eval_BA_long i, valu_agree_refl _ _,
        (fun _ h => by simp [params_of_builtin_arg] at h), Pos.le_refl _⟩
  | eval_BA_float f =>
      intro valu₁ n n' a' hholds hvalnum
      simp only [valnum_builtin_arg] at hvalnum
      cases hvalnum
      exact ⟨valu₁, hholds, .eval_BA_float f, valu_agree_refl _ _,
        (fun _ h => by simp [params_of_builtin_arg] at h), Pos.le_refl _⟩
  | eval_BA_single f =>
      intro valu₁ n n' a' hholds hvalnum
      simp only [valnum_builtin_arg] at hvalnum
      cases hvalnum
      exact ⟨valu₁, hholds, .eval_BA_single f, valu_agree_refl _ _,
        (fun _ h => by simp [params_of_builtin_arg] at h), Pos.le_refl _⟩
  | eval_BA_loadstack chunk ofs v hload =>
      intro valu₁ n n' a' hholds hvalnum
      simp only [valnum_builtin_arg] at hvalnum
      cases hvalnum
      exact ⟨valu₁, hholds, .eval_BA_loadstack chunk ofs v hload,
        valu_agree_refl _ _,
        (fun _ h => by simp [params_of_builtin_arg] at h), Pos.le_refl _⟩
  | eval_BA_addrstack ofs =>
      intro valu₁ n n' a' hholds hvalnum
      simp only [valnum_builtin_arg] at hvalnum
      cases hvalnum
      exact ⟨valu₁, hholds, .eval_BA_addrstack ofs, valu_agree_refl _ _,
        (fun _ h => by simp [params_of_builtin_arg] at h), Pos.le_refl _⟩
  | eval_BA_loadglobal chunk id ofs v hload =>
      intro valu₁ n n' a' hholds hvalnum
      simp only [valnum_builtin_arg] at hvalnum
      cases hvalnum
      exact ⟨valu₁, hholds, .eval_BA_loadglobal chunk id ofs v hload,
        valu_agree_refl _ _,
        (fun _ h => by simp [params_of_builtin_arg] at h), Pos.le_refl _⟩
  | eval_BA_addrglobal id ofs =>
      intro valu₁ n n' a' hholds hvalnum
      simp only [valnum_builtin_arg] at hvalnum
      cases hvalnum
      exact ⟨valu₁, hholds, .eval_BA_addrglobal id ofs,
        valu_agree_refl _ _,
        (fun _ h => by simp [params_of_builtin_arg] at h), Pos.le_refl _⟩
  | eval_BA_splitlong hi lo vhi vlo hhi hlo ihhi ihlo =>
      intro valu₁ n n' a' hholds hvalnum
      cases hfirst : valnum_builtin_arg n hi with
      | mk n₁ hi' =>
          cases hsecond : valnum_builtin_arg n₁ lo with
          | mk n₂ lo' =>
              simp only [valnum_builtin_arg, hfirst, hsecond] at hvalnum
              cases hvalnum
              obtain ⟨valu₂, hholds₂, hhi₂, hagree₂, hboundhi, hle₂⟩ :=
                ihhi hholds hfirst
              obtain ⟨valu₃, hholds₃, hlo₃, hagree₃, hboundlo, hle₃⟩ :=
                ihlo hholds₂ hsecond
              refine ⟨valu₃, hholds₃, ?_, ?_, ?_, Pos.le_trans hle₂ hle₃⟩
              · exact .eval_BA_splitlong hi' lo' vhi vlo
                  (builtin_arg_val_exten valu₂ n₁.num_next valu₃
                    hagree₃ ge sp m hhi₂ hboundhi)
                  hlo₃
              · intro x hx
                calc
                  valu₃ x = valu₂ x := hagree₃ x
                    (Pos.lt_le_trans hx hle₂)
                  _ = valu₁ x := hagree₂ x hx
              · intro x hx
                simp only [params_of_builtin_arg, List.mem_append] at hx
                cases hx with
                | inl h => exact Pos.lt_le_trans (hboundhi x h) hle₃
                | inr h => exact hboundlo x h
  | eval_BA_addptr a₁ a₂ v₁ v₂ h₁ h₂ ih₁ ih₂ =>
      intro valu₁ n n' a' hholds hvalnum
      cases hfirst : valnum_builtin_arg n a₁ with
      | mk n₁ a₁' =>
          cases hsecond : valnum_builtin_arg n₁ a₂ with
          | mk n₂ a₂' =>
              simp only [valnum_builtin_arg, hfirst, hsecond] at hvalnum
              cases hvalnum
              obtain ⟨valu₂, hholds₂, ha₁, hagree₂, hbound₁, hle₂⟩ :=
                ih₁ hholds hfirst
              obtain ⟨valu₃, hholds₃, ha₂, hagree₃, hbound₂, hle₃⟩ :=
                ih₂ hholds₂ hsecond
              refine ⟨valu₃, hholds₃, ?_, ?_, ?_, Pos.le_trans hle₂ hle₃⟩
              · exact .eval_BA_addptr a₁' a₂' v₁ v₂
                  (builtin_arg_val_exten valu₂ n₁.num_next valu₃
                    hagree₃ ge sp m ha₁ hbound₁)
                  ha₂
              · intro x hx
                calc
                  valu₃ x = valu₂ x := hagree₃ x
                    (Pos.lt_le_trans hx hle₂)
                  _ = valu₁ x := hagree₂ x hx
              · intro x hx
                simp only [params_of_builtin_arg, List.mem_append] at hx
                cases hx with
                | inl h => exact Pos.lt_le_trans (hbound₁ x h) hle₃
                | inr h => exact hbound₂ x h

/-- `CSEproof.valnum_builtin_args_holds`. -/
theorem valnum_builtin_args_holds {ge : RTL.genv} {sp : Val} {rs : regset}
    {m : Mem} {al : List (BuiltinArg reg)} {vl : List Val}
    (heval : EvalBuiltinArgs (Genv.to_senv ge) (fun r => rs # r) sp m al vl) :
    ∀ {valu₁ : valuation} {n n' : numbering}
      {al' : List (BuiltinArg valnum)},
      numbering_holds valu₁ ge sp rs m n →
      valnum_builtin_args n al = (n', al') →
      ∃ valu₂,
        numbering_holds valu₂ ge sp rs m n' ∧
        EvalBuiltinArgs (Genv.to_senv ge) valu₂ sp m al' vl ∧
        valu_agree valu₁ valu₂ n.num_next ∧
        (∀ vn, vn ∈ params_of_builtin_args al' → Pos.lt vn n'.num_next) ∧
        Pos.le n.num_next n'.num_next := by
  induction heval with
  | nil =>
      intro valu₁ n n' al' hholds hvalnums
      simp only [valnum_builtin_args] at hvalnums
      cases hvalnums
      exact ⟨valu₁, hholds, .nil, valu_agree_refl _ _,
        (fun _ h => by simp [params_of_builtin_args] at h), Pos.le_refl _⟩
  | @cons a al v vl ha ht iht =>
      intro valu₁ n n' al' hholds hvalnums
      cases hfirst : valnum_builtin_arg n a with
      | mk n₁ a' =>
          cases hsecond : valnum_builtin_args n₁ v with
          | mk n₂ al₂ =>
              simp only [valnum_builtin_args, hfirst, hsecond] at hvalnums
              cases hvalnums
              obtain ⟨valu₂, hholds₂, ha₂, hagree₂, hbounda, hle₂⟩ :=
                valnum_builtin_arg_holds ha hholds hfirst
              obtain ⟨valu₃, hholds₃, hal₃, hagree₃, hboundal, hle₃⟩ :=
                iht hholds₂ hsecond
              refine ⟨valu₃, hholds₃, ?_, ?_, ?_, Pos.le_trans hle₂ hle₃⟩
              · exact .cons
                  (builtin_arg_val_exten valu₂ n₁.num_next valu₃
                    hagree₃ ge sp m ha₂ hbounda)
                  hal₃
              · intro x hx
                calc
                  valu₃ x = valu₂ x := hagree₃ x
                    (Pos.lt_le_trans hx hle₂)
                  _ = valu₁ x := hagree₂ x hx
              · intro x hx
                simp only [params_of_builtin_args, List.foldr_cons,
                  List.mem_append] at hx
                cases hx with
                | inl h => exact Pos.lt_le_trans (hbounda x h) hle₃
                | inr h => exact hboundal x h

/-- `CSEproof.eval_builtin_args_trivial`. -/
theorem eval_builtin_args_trivial (ge : RTL.genv) (sp : Val) (rs : regset)
    (m : Mem) (rl : List reg) :
    EvalBuiltinArgs (Genv.to_senv ge) (fun r => rs # r) sp m
      (rl.map BuiltinArg.BA) (rs ## rl) := by
  induction rl with
  | nil => exact .nil
  | cons r rl ih => exact .cons (.eval_BA r) ih

/-! ## Lookup characterization -/

/-- `CSEproof.find_valnum_rhs_charact`. -/
theorem find_valnum_rhs_charact {rh : rhs} {v : valnum}
    {eqs : List equation} (hfind : find_valnum_rhs rh eqs = some v) :
    ∃ rh', equation.Eq v true rh' ∈ eqs ∧ rhs_compat rh rh' := by
  induction eqs with
  | nil => simp [find_valnum_rhs] at hfind
  | cons eq eqs ih =>
      cases eq with
      | Eq v' strict rh' =>
          simp only [find_valnum_rhs] at hfind
          split at hfind
          · rename_i hcond
            cases hfind
            obtain ⟨hstrict, hcompat⟩ := Bool.and_eq_true_iff.mp hcond
            cases hstrict
            exact ⟨rh', by simp, compat_rhs_sound hcompat⟩
          · obtain ⟨rhs, hin, hcompat⟩ := ih hfind
            exact ⟨rhs, by simp [hin], hcompat⟩

/-- `CSEproof.find_valnum_rhs'_charact`. -/
theorem find_valnum_rhs'_charact {rh : rhs} {v : valnum}
    {eqs : List equation} (hfind : find_valnum_rhs' rh eqs = some v) :
    ∃ strict rh', equation.Eq v strict rh' ∈ eqs ∧ rhs_compat rh rh' := by
  induction eqs with
  | nil => simp [find_valnum_rhs'] at hfind
  | cons eq eqs ih =>
      cases eq with
      | Eq v' strict rh' =>
          simp only [find_valnum_rhs'] at hfind
          split at hfind
          · rename_i hcompat
            cases hfind
            exact ⟨strict, rh', by simp, compat_rhs_sound hcompat⟩
          · obtain ⟨s, rhs, hin, hcompat⟩ := ih hfind
            exact ⟨s, rhs, by simp [hin], hcompat⟩

/-- `CSEproof.find_valnum_num_charact`. -/
theorem find_valnum_num_charact {v : valnum} {r : rhs}
    {eqs : List equation} (hfind : find_valnum_num v eqs = some r) :
    equation.Eq v true r ∈ eqs := by
  induction eqs with
  | nil => simp [find_valnum_num] at hfind
  | cons eq eqs ih =>
      cases eq with
      | Eq v' strict r' =>
          simp only [find_valnum_num] at hfind
          split at hfind
          · rename_i hcond
            obtain ⟨hstrict, hv⟩ := Bool.and_eq_true_iff.mp hcond
            simp only [decide_eq_true_eq] at hv
            cases hstrict
            subst v'
            cases hfind
            simp
          · exact by simp [ih hfind]

/-- `CSEproof.reg_valnum_sound`. -/
theorem reg_valnum_sound {n : numbering} {v : valnum} {r : reg}
    {valu : valuation} {ge : RTL.genv} {sp : Val} {rs : regset} {m : Mem}
    (hreg : reg_valnum n v = some r)
    (hholds : numbering_holds valu ge sp rs m n) :
    rs # r = valu v := by
  unfold reg_valnum at hreg
  cases hvals : PMap.get v n.num_val with
  | nil => simp [hvals] at hreg
  | cons r' rl =>
      simp only [hvals] at hreg
      cases hreg
      exact hholds.num_holds_reg r v
        (hholds.num_holds_wf.wf_num_val r v (by rw [hvals]; simp))

/-- `CSEproof.regs_valnums_sound`. -/
theorem regs_valnums_sound {n : numbering} {valu : valuation}
    {ge : RTL.genv} {sp : Val} {rs : regset} {m : Mem}
    (hholds : numbering_holds valu ge sp rs m n) :
    ∀ {vl : List valnum} {rl : List reg},
      regs_valnums n vl = some rl → rs ## rl = vl.map valu := by
  intro vl
  induction vl with
  | nil =>
      intro rl hregs
      simp only [regs_valnums] at hregs
      cases hregs
      rfl
  | cons v vl ih =>
      intro rl hregs
      cases hreg : reg_valnum n v with
      | none => simp [regs_valnums, hreg] at hregs
      | some r =>
          cases htail : regs_valnums n vl with
          | none => simp [regs_valnums, hreg, htail] at hregs
          | some rl' =>
              simp only [regs_valnums, hreg, htail] at hregs
              cases hregs
              simp only [List.map_cons]
              rw [reg_valnum_sound hreg hholds, ih htail]

/-- `CSEproof.find_rhs_sound`. -/
theorem find_rhs_sound {n : numbering} {rh : rhs} {r : reg}
    {valu : valuation} {ge : RTL.genv} {sp : Val} {rs : regset} {m : Mem}
    (hfind : find_rhs n rh = some r)
    (hholds : numbering_holds valu ge sp rs m n) :
    ∃ v, rhs_eval_to valu ge sp m rh v ∧ Val.lessdef v (rs # r) := by
  unfold find_rhs at hfind
  split at hfind
  · contradiction
  · rename_i vn hvn
    have hreg : reg_valnum n vn = some r := hfind
    obtain ⟨strict, rh', hin, hcompat⟩ := find_valnum_rhs'_charact hvn
    have hregval : rs # r = valu vn := reg_valnum_sound hreg hholds
    have heq := hholds.num_holds_eq (.Eq vn strict rh') hin
    cases heq with
    | eq_holds_strict l rhs heval hvalid =>
        refine ⟨valu vn, rhs_eval_to_compat heval (rhs_compat_sym hcompat), ?_⟩
        rw [hregval]
        exact .lessdef_refl _
    | eq_holds_lessdef l rhs v heval hless hvalid =>
        refine ⟨v, rhs_eval_to_compat heval (rhs_compat_sym hcompat), ?_⟩
        rw [hregval]
        exact hless

/-! ## Updating numberings -/

/-- `CSEproof.forget_reg_charact`. -/
theorem forget_reg_charact {n : numbering} {rd r : reg} {v : valnum}
    (hwf : wf_numbering n)
    (hin : r ∈ PMap.get v (forget_reg n rd)) :
    r ≠ rd ∧ r ∈ PMap.get v n.num_val := by
  unfold forget_reg at hin
  split at hin
  · rename_i hnone
    refine ⟨?_, hin⟩
    intro hrr
    subst r
    have hreg := hwf.wf_num_val rd v hin
    rw [hnone] at hreg
    cases hreg
  · rename_i vd hsome
    rw [PMap.gsspec] at hin
    split at hin
    · rename_i hvd
      subst v
      have hfilter := List.mem_filter.mp hin
      have hne : r ≠ rd := by
        simpa only [decide_eq_true_eq] using hfilter.2
      exact ⟨hne, hfilter.1⟩
    · rename_i hvd
      refine ⟨?_, hin⟩
      intro hrr
      subst r
      have hreg := hwf.wf_num_val rd v hin
      rw [hsome] at hreg
      cases hreg
      exact (hvd rfl).elim

/-- `CSEproof.update_reg_charact`. -/
theorem update_reg_charact {n : numbering} {rd : reg} {vd : valnum}
    {r : reg} {v : valnum} (hwf : wf_numbering n)
    (hin : r ∈ PMap.get v (update_reg n rd vd)) :
    PTree.get r (PTree.set rd vd n.num_reg) = some v := by
  unfold update_reg at hin
  rw [PMap.gsspec] at hin
  split at hin
  · rename_i hvd
    subst v
    simp only [List.mem_cons] at hin
    cases hin with
    | inl hrr =>
        subst r
        exact PTree.gss rd vd n.num_reg
    | inr hin =>
        obtain ⟨hne, hold⟩ := forget_reg_charact hwf hin
        rw [PTree.gso _ _ _ _ hne]
        exact hwf.wf_num_val r vd hold
  · obtain ⟨hne, hold⟩ := forget_reg_charact hwf hin
    rw [PTree.gso _ _ _ _ hne]
    exact hwf.wf_num_val r v hold

/-- `CSEproof.rhs_eval_to_inj`. -/
theorem rhs_eval_to_inj {valu : valuation} {ge : RTL.genv} {sp : Val}
    {m : Mem} {rh : rhs} {v₁ v₂ : Val}
    (h₁ : rhs_eval_to valu ge sp m rh v₁)
    (h₂ : rhs_eval_to valu ge sp m rh v₂) : v₁ = v₂ := by
  cases h₁ with
  | op_eval_to op vl v hop =>
      cases h₂ with
      | op_eval_to _ _ _ hop' => simp_all
  | load_eval_to chunk addr vl a v p haddr hload =>
      cases h₂ with
      | load_eval_to _ _ _ _ _ _ haddr' hload' => simp_all
  | builtin_eval_to bf args vargs₁ v hargs₁ hsem₁ =>
      cases h₂ with
      | builtin_eval_to _ _ vargs₂ _ hargs₂ hsem₂ =>
          have hvargs := eval_builtin_args_determ hargs₁ hargs₂
          subst vargs₂
          exact Option.some.inj (hsem₁.symm.trans hsem₂)

/-- `CSEproof.add_rhs_holds`. -/
theorem add_rhs_holds {valu₁ : valuation} {ge : RTL.genv} {sp : Val}
    {rs rs' : regset} {m : Mem} {n : numbering} {rd : reg} {rh : rhs}
    (hholds : numbering_holds valu₁ ge sp rs m n)
    (hvalid : rhs_valid valu₁ ge sp rh)
    (heval : rhs_eval_to valu₁ ge sp m rh (rs' # rd))
    (hwfrhs : wf_rhs n.num_next rh)
    (hsame : ∀ r, r ≠ rd → rs' # r = rs # r) :
    ∃ valu₂, numbering_holds valu₂ ge sp rs' m (add_rhs n rd rh) := by
  cases hfind : find_valnum_rhs rh n.num_eqs with
  | some vres =>
      obtain ⟨rh', hin, hcompat⟩ := find_valnum_rhs_charact hfind
      have hwfeq := hholds.num_holds_wf.wf_num_eqs (.Eq vres true rh') hin
      have heq := hholds.num_holds_eq (.Eq vres true rh') hin
      have hresult : rs' # rd = valu₁ vres := by
        cases heq with
        | eq_holds_strict _ _ hstored hstoredValid =>
            exact rhs_eval_to_inj heval
              (rhs_eval_to_compat hstored (rhs_compat_sym hcompat))
      simp only [add_rhs, hfind]
      refine ⟨valu₁, ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · exact hholds.num_holds_wf.wf_num_eqs
        · intro r v hreg
          rw [PTree.gsspec] at hreg
          split at hreg
          · cases hreg
            exact hwfeq.1
          · exact hholds.num_holds_wf.wf_num_reg r v hreg
        · intro r v hmem
          exact update_reg_charact hholds.num_holds_wf hmem
      · exact hholds.num_holds_eq
      · intro r v hreg
        rw [PTree.gsspec] at hreg
        split at hreg
        · rename_i hrr
          subst r
          cases hreg
          exact hresult
        · rename_i hrr
          rw [hsame r hrr]
          exact hholds.num_holds_reg r v hreg
  | none =>
      let valu₂ : valuation := fun vn =>
        if vn = n.num_next then rs' # rd else valu₁ vn
      have hagree : valu_agree valu₁ valu₂ n.num_next := by
        intro vn hvn
        simp only [valu₂, if_neg (Pos.lt_ne hvn)]
      simp only [add_rhs, hfind]
      refine ⟨valu₂, ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro e hin
          simp only [List.mem_cons] at hin
          cases hin with
          | inl he =>
              cases he
              exact ⟨Pos.lt_succ _, fun x hx =>
                Pos.lt_trans_succ (hwfrhs x hx)⟩
          | inr he =>
              exact wf_equation_incr
                (hholds.num_holds_wf.wf_num_eqs e he) (Pos.le_succ _)
        · intro r v hreg
          rw [PTree.gsspec] at hreg
          split at hreg
          · cases hreg
            exact Pos.lt_succ _
          · exact Pos.lt_trans_succ
              (hholds.num_holds_wf.wf_num_reg r v hreg)
        · intro r v hmem
          exact update_reg_charact hholds.num_holds_wf hmem
      · intro e hin
        simp only [List.mem_cons] at hin
        cases hin with
        | inl he =>
            cases he
            apply equation_holds.eq_holds_strict
            · simp only [valu₂, if_pos rfl]
              exact rhs_eval_to_exten valu₁ n.num_next valu₂ hagree
                ge sp m heval hwfrhs
            · exact rhs_valid_exten valu₁ n.num_next valu₂ hagree
                ge sp hvalid hwfrhs
        | inr he =>
            exact equation_holds_exten valu₁ n.num_next valu₂ hagree
              ge sp m (hholds.num_holds_eq e he)
              (hholds.num_holds_wf.wf_num_eqs e he)
      · intro r v hreg
        rw [PTree.gsspec] at hreg
        split at hreg
        · rename_i hrr
          subst r
          cases hreg
          simp only [valu₂, if_pos rfl]
        · rename_i hrr
          have hv := hholds.num_holds_wf.wf_num_reg r v hreg
          simp only [valu₂, if_neg (Pos.lt_ne hv)]
          rw [hsame r hrr]
          exact hholds.num_holds_reg r v hreg

/-- `CSEproof.add_op_holds`. -/
theorem add_op_holds {valu₁ : valuation} {ge : RTL.genv} {sp : Val}
    {rs : regset} {m : Mem} {n : numbering} {op : Operation}
    {args : List reg} {v : Val} {dst : reg}
    (hholds : numbering_holds valu₁ ge sp rs m n)
    (heval : eval_operation ge sp op (rs ## args) m = some v) :
    ∃ valu₂,
      numbering_holds valu₂ ge sp (rs # dst <- v) m
        (add_op n dst op args) := by
  cases hmove : is_move_operation op args with
  | some src =>
      obtain ⟨rfl, rfl⟩ := is_move_operation_correct op args src hmove
      simp only [List.map] at heval
      change some (rs # src) = some v at heval
      cases heval
      cases hreg : valnum_reg n src with
      | mk n₁ vsrc =>
          obtain ⟨valu₂, hholds₂, hsrc, hagree, hvsrc, hle⟩ :=
            valnum_reg_holds hholds hreg
          simp only [add_op, hmove, hreg]
          refine ⟨valu₂, ?_⟩
          refine ⟨?_, hholds₂.num_holds_eq, ?_⟩
          · refine ⟨hholds₂.num_holds_wf.wf_num_eqs, ?_, ?_⟩
            · intro r vn hget
              rw [PTree.gsspec] at hget
              split at hget
              · cases hget
                exact hvsrc
              · exact hholds₂.num_holds_wf.wf_num_reg r vn hget
            · intro r vn hin
              exact update_reg_charact hholds₂.num_holds_wf hin
          · intro r vn hget
            rw [PTree.gsspec] at hget
            split at hget
            · rename_i hrd
              subst r
              cases hget
              rw [Regmap.gss]
              exact hsrc
            · rename_i hrd
              rw [Regmap.gso r dst (rs # src) rs hrd]
              exact hholds₂.num_holds_reg r vn hget
  | none =>
      cases hregs : valnum_regs n args with
      | mk n₁ vl =>
          obtain ⟨valu₂, hholds₂, hvals, hagree, hbound, hle⟩ :=
            valnum_regs_holds args hholds hregs
          simp only [add_op, hmove, hregs]
          apply add_rhs_holds hholds₂
          · exact .op_valid sp op vl
          · apply rhs_eval_to.op_eval_to
            rw [← hvals, Regmap.gss]
            exact heval
          · exact hbound
          · intro r hne
            exact Regmap.gso r dst v rs hne

/-- `CSEproof.add_load_holds`. -/
theorem add_load_holds {valu₁ : valuation} {ge : RTL.genv}
    {stack : Block} {rs : regset} {m : Mem} {n : numbering}
    {addr : Addressing} {args : List reg} {ap : aptr} {b : Block}
    {ofs : Ptrofs} {chunk : MemoryChunk} {v : Val} {dst : reg}
    {bc : block_classification}
    (hholds : numbering_holds valu₁ ge (.Vptr stack POfs.zero) rs m n)
    (haddr : eval_addressing ge (.Vptr stack POfs.zero) addr (rs ## args) =
      some (.Vptr b ofs))
    (hload : Mem.loadv chunk m (.Vptr b ofs) = some v)
    (hmatch : pmatch bc b ofs ap) (hgenv : CSEdomain.genv_match bc ge)
    (hstack : bc stack = .BCstack) :
    ∃ valu₂,
      numbering_holds valu₂ ge (.Vptr stack POfs.zero)
        (rs # dst <- v) m (add_load n dst chunk addr args ap) := by
  cases hregs : valnum_regs n args with
  | mk n₁ vl =>
      obtain ⟨valu₂, hholds₂, hvals, hagree, hbound, hle⟩ :=
        valnum_regs_holds args hholds hregs
      simp only [add_load, hregs]
      apply add_rhs_holds hholds₂
      · apply rhs_valid.load_valid stack chunk addr vl ap b ofs bc
        · rw [← hvals]
          exact haddr
        · exact hmatch
        · exact hgenv
        · exact hstack
      · rw [Regmap.gss]
        apply rhs_eval_to.load_eval_to chunk addr vl (.Vptr b ofs) v ap
        · rw [← hvals]
          exact haddr
        · exact hload
      · exact hbound
      · intro r hne
        exact Regmap.gso r dst v rs hne

/-- `CSEproof.add_builtin_holds`. -/
theorem add_builtin_holds {valu₁ : valuation} {ge : RTL.genv} {sp : Val}
    {rs : regset} {m : Mem} {n : numbering} {bf : builtin_function}
    {args : List (BuiltinArg reg)} {res : BuiltinRes reg}
    {vargs : List Val} {vres : Val}
    (hholds : numbering_holds valu₁ ge sp rs m n)
    (hargs : EvalBuiltinArgs (Genv.to_senv ge) (fun r => rs # r)
      sp m args vargs)
    (hsem : builtin_function_sem bf vargs = some vres) :
    ∃ valu₂,
      numbering_holds valu₂ ge sp (regmap_setres res vres rs) m
        (add_builtin n res bf args) := by
  cases res with
  | BR_none => exact ⟨valu₁, hholds⟩
  | BR_splitlong hi lo => exact ⟨valu₁, hholds⟩
  | BR dst =>
      cases hvalnums : valnum_builtin_args n args with
      | mk n₁ args' =>
          obtain ⟨valu₂, hholds₂, hargs₂, hagree, hbound, hle⟩ :=
            valnum_builtin_args_holds hargs hholds hvalnums
          simp only [add_builtin, hvalnums, regmap_setres]
          apply add_rhs_holds hholds₂
          · exact .builtin_valid sp bf args'
          · rw [Regmap.gss]
            exact rhs_eval_to.builtin_eval_to bf args' vargs vres hargs₂ hsem
          · exact hbound
          · intro r hne
            exact Regmap.gso r dst vres rs hne

/-- `CSEproof.set_unknown_holds`. -/
theorem set_unknown_holds {valu : valuation} {ge : RTL.genv} {sp : Val}
    {rs : regset} {m : Mem} {n : numbering} {r : reg} {v : Val}
    (hholds : numbering_holds valu ge sp rs m n) :
    numbering_holds valu ge sp (rs # r <- v) m (set_unknown n r) := by
  refine ⟨?_, hholds.num_holds_eq, ?_⟩
  · refine ⟨hholds.num_holds_wf.wf_num_eqs, ?_, ?_⟩
    · intro r' vn hget
      simp only [set_unknown] at hget
      rw [PTree.grspec] at hget
      split at hget
      · contradiction
      · exact hholds.num_holds_wf.wf_num_reg r' vn hget
    · intro r' vn hin
      simp only [set_unknown] at hin
      obtain ⟨hne, hold⟩ := forget_reg_charact hholds.num_holds_wf hin
      simp only [set_unknown]
      rw [PTree.gro r' r n.num_reg hne]
      exact hholds.num_holds_wf.wf_num_val r' vn hold
  · intro r' vn hget
    simp only [set_unknown] at hget
    rw [PTree.grspec] at hget
    split at hget
    · contradiction
    · rename_i hne
      rw [Regmap.gso r' r v rs hne]
      exact hholds.num_holds_reg r' vn hget

/-- `CSEproof.set_res_unknown_holds`. -/
theorem set_res_unknown_holds {valu : valuation} {ge : RTL.genv} {sp : Val}
    {rs : regset} {m : Mem} {n : numbering} {res : BuiltinRes reg} {v : Val}
    (hholds : numbering_holds valu ge sp rs m n) :
    numbering_holds valu ge sp (regmap_setres res v rs) m
      (set_res_unknown n res) := by
  cases res with
  | BR_none => exact hholds
  | BR_splitlong hi lo => exact hholds
  | BR r => exact set_unknown_holds hholds

/-- `CSEproof.kill_eqs_charact`. -/
theorem kill_eqs_charact {pred : rhs → Bool} {l : valnum} {strict : Bool}
    {r : rhs} {eqs : List equation}
    (hin : equation.Eq l strict r ∈ kill_eqs pred eqs) :
    pred r = false ∧ equation.Eq l strict r ∈ eqs := by
  induction eqs with
  | nil => simp [kill_eqs] at hin
  | cons eq eqs ih =>
      cases eq with
      | Eq l' strict' r' =>
          simp only [kill_eqs] at hin
          split at hin
          · obtain ⟨hpred, hmem⟩ := ih hin
            exact ⟨hpred, by simp [hmem]⟩
          · rename_i hpred
            simp only [List.mem_cons] at hin
            cases hin with
            | inl he =>
                cases he
                exact ⟨Bool.eq_false_iff.mpr hpred, by simp⟩
            | inr he =>
                obtain ⟨hpred', hmem⟩ := ih he
                exact ⟨hpred', by simp [hmem]⟩

/-- `CSEproof.kill_equations_hold`. -/
theorem kill_equations_hold {valu : valuation} {ge : RTL.genv} {sp : Val}
    {rs : regset} {m : Mem} {n : numbering} {pred : rhs → Bool}
    {m' : Mem} (hholds : numbering_holds valu ge sp rs m n)
    (htransport : ∀ r v,
      pred r = false →
      rhs_valid valu ge sp r →
      rhs_eval_to valu ge sp m r v →
      rhs_eval_to valu ge sp m' r v) :
    numbering_holds valu ge sp rs m' (kill_equations pred n) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro e hin
      obtain ⟨_, hold⟩ := kill_eqs_charact hin
      exact hholds.num_holds_wf.wf_num_eqs e hold
    · exact hholds.num_holds_wf.wf_num_reg
    · exact hholds.num_holds_wf.wf_num_val
  · intro eq hin
    cases eq with
    | Eq l strict r =>
        obtain ⟨hpred, hold⟩ := kill_eqs_charact hin
        have heq := hholds.num_holds_eq (.Eq l strict r) hold
        cases heq with
        | eq_holds_strict l r heval hvalid =>
            exact .eq_holds_strict l r
              (htransport r (valu l) hpred hvalid heval) hvalid
        | eq_holds_lessdef l r v heval hless hvalid =>
            exact .eq_holds_lessdef l r v
              (htransport r v hpred hvalid heval) hless hvalid
  · exact hholds.num_holds_reg

/-- `CSEproof.kill_all_loads_hold`. -/
theorem kill_all_loads_hold {valu : valuation} {ge : RTL.genv} {sp : Val}
    {rs : regset} {m : Mem} {n : numbering} {m' : Mem}
    (hholds : numbering_holds valu ge sp rs m n) :
    numbering_holds valu ge sp rs m' (kill_all_loads n) := by
  unfold kill_all_loads
  apply kill_equations_hold hholds
  intro r v hpred hvalid heval
  cases heval with
  | op_eval_to op vl v hop =>
      apply rhs_eval_to.op_eval_to
      rw [← op_depends_on_memory_correct ge sp op (vl.map valu) m m' hpred]
      exact hop
  | load_eval_to chunk addr vl a v p haddr hload =>
      simp [filter_loads] at hpred
  | builtin_eval_to bf args vargs v hargs hsem =>
      exact .builtin_eval_to bf args vargs v
        (builtin_args_depends_on_memory_correct m' hargs hpred) hsem

/-- `CSEproof.kill_loads_after_store_holds`. -/
theorem kill_loads_after_store_holds [CompilerOptions]
    {valu : valuation} {ge : RTL.genv} {stack : Block} {rs : regset}
    {m : Mem} {n : numbering} {addr : Addressing} {args : List reg}
    {a : Val} {chunk : MemoryChunk} {v : Val} {m' : Mem}
    {bc : block_classification} {approx : VA.t} {ae : aenv} {am : amem}
    (hholds : numbering_holds valu ge (.Vptr stack POfs.zero) rs m n)
    (haddr : eval_addressing ge (.Vptr stack POfs.zero) addr (rs ## args) =
      some a)
    (hstore : Mem.storev chunk m a v = some m')
    (hgenv : ValueDomain.genv_match bc ge)
    (hstack : bc stack = .BCstack) (henv : ematch bc rs ae)
    (happrox : approx = .State ae am) :
    numbering_holds valu ge (.Vptr stack POfs.zero) rs m'
      (kill_loads_after_store approx n chunk addr args) := by
  unfold kill_loads_after_store
  apply kill_equations_hold hholds
  intro r result hpred hvalid heval
  cases heval with
  | op_eval_to op vl result hop =>
      apply rhs_eval_to.op_eval_to
      rw [← op_depends_on_memory_correct ge (.Vptr stack POfs.zero) op
        (vl.map valu) m m' hpred]
      exact hop
  | builtin_eval_to bf bargs vargs result hbargs hsem =>
      exact .builtin_eval_to bf bargs vargs result
        (builtin_args_depends_on_memory_correct m' hbargs hpred) hsem
  | load_eval_to chunk' addr' vl loadAddr result p hloadAddr hload =>
      cases hvalid with
      | load_valid stack' _ _ _ _ b' ofs' bc' hvalidAddr hmatch'
          hgenv' hstack' =>
          have haddreq : loadAddr = .Vptr b' ofs' :=
            Option.some.inj (hloadAddr.symm.trans hvalidAddr)
          subst loadAddr
          cases a with
          | Vundef => simp [Mem.storev] at hstore
          | Vint i => simp [Mem.storev] at hstore
          | Vlong i => simp [Mem.storev] at hstore
          | Vfloat f => simp [Mem.storev] at hstore
          | Vsingle f => simp [Mem.storev] at hstore
          | Vptr bstore ofsstore =>
              by_cases hstoreRange :
                  POfs.unsigned ofsstore + size_chunk chunk ≤ I64.modulus
              · have hstoreCore : Mem.store chunk m bstore
                    (POfs.unsigned ofsstore) v = some m' := by
                  simpa [Mem.storev, hstoreRange] using hstore
                have hstoreMatch : pmatch bc bstore ofsstore
                    (aaddressing approx addr args) := by
                  rw [happrox]
                  exact match_aptr_of_aval
                    (ValueAOp.eval_static_addressing_sound bc ge hgenv stack
                      hstack addr (rs ## args) (.Vptr bstore ofsstore)
                      (aregs ae args) haddr (aregs_sound args henv))
                have hdisjoint :
                    pdisjoint p (size_chunk chunk')
                      (aaddressing approx addr args) (size_chunk chunk) = true := by
                  cases hd : pdisjoint p (size_chunk chunk')
                    (aaddressing approx addr args) (size_chunk chunk) with
                  | false => simp [filter_after_store, hd] at hpred
                  | true => rfl
                have hsep := pdisjoint_sound_strong hdisjoint hmatch'
                  hstoreMatch hgenv' hstack' hgenv hstack
                by_cases hloadRange :
                    POfs.unsigned ofs' + size_chunk chunk' ≤ I64.modulus
                · have hloadCore : Mem.load chunk' m b'
                      (POfs.unsigned ofs') = some result := by
                    simpa [Mem.loadv, hloadRange] using hload
                  apply rhs_eval_to.load_eval_to chunk' addr' vl
                    (.Vptr b' ofs') result p hvalidAddr
                  have hother := Mem.load_store_other chunk m bstore
                    (POfs.unsigned ofsstore) v m' hstoreCore chunk' b'
                    (POfs.unsigned ofs') hsep
                  have hloadCore' : Mem.load chunk' m' b'
                      (POfs.unsigned ofs') = some result := by
                    rw [hother]
                    exact hloadCore
                  simpa [Mem.loadv, hloadRange] using hloadCore'
                · simp [Mem.loadv, hloadRange] at hload
              · simp [Mem.storev, hstoreRange] at hstore

/-- `CSEproof.kill_cheap_computations_hold`. -/
theorem kill_cheap_computations_hold {valu : valuation} {ge : RTL.genv}
    {sp : Val} {rs : regset} {m : Mem} {n : numbering}
    (hholds : numbering_holds valu ge sp rs m n) :
    numbering_holds valu ge sp rs m (kill_cheap_computations n) := by
  unfold kill_cheap_computations
  exact kill_equations_hold hholds (fun _ _ _ _ heval => heval)

/-- `CSEproof.store_normalized_range_sound`. -/
theorem store_normalized_range_sound [CompilerOptions]
    {bc : block_classification} {chunk : MemoryChunk} {v : Val}
    (hmatch : vmatch bc v (store_normalized_range chunk)) :
    Val.lessdef (Val.load_result chunk v) v := by
  cases chunk with
  | Mbool =>
      cases hmatch with
      | vmatch_Uns p i n hi =>
          obtain rfl | rfl := is_uns_1 hi
          · exact .lessdef_refl _
          · exact .lessdef_refl _
      | vmatch_Uns_undef p n => exact .lessdef_refl _
  | Mint8signed =>
      cases hmatch with
      | vmatch_Sgn p i n hn hi =>
          simp only [Val.load_result]
          rw [(is_sgn_sign_ext 8 i (by omega)).1 hi]
          exact .lessdef_refl _
      | vmatch_Sgn_undef p n => exact .lessdef_refl _
  | Mint8unsigned =>
      cases hmatch with
      | vmatch_Uns p i n hi =>
          simp only [Val.load_result]
          rw [(is_uns_zero_ext 8 i).1 hi]
          exact .lessdef_refl _
      | vmatch_Uns_undef p n => exact .lessdef_refl _
  | Mint16signed =>
      cases hmatch with
      | vmatch_Sgn p i n hn hi =>
          simp only [Val.load_result]
          rw [(is_sgn_sign_ext 16 i (by omega)).1 hi]
          exact .lessdef_refl _
      | vmatch_Sgn_undef p n => exact .lessdef_refl _
  | Mint16unsigned =>
      cases hmatch with
      | vmatch_Uns p i n hi =>
          simp only [Val.load_result]
          rw [(is_uns_zero_ext 16 i).1 hi]
          exact .lessdef_refl _
      | vmatch_Uns_undef p n => exact .lessdef_refl _
  | Mint32 | Mint64 | Mfloat32 | Mfloat64 | Many32 | Many64 =>
      cases v <;> simp [Val.load_result, Archi.ptr64] <;>
        first | exact .lessdef_refl _ | exact .lessdef_undef _

/-- `CSEproof.add_store_result_hold`. -/
theorem add_store_result_hold [CompilerOptions]
    {valu₁ : valuation} {ge : RTL.genv} {stack : Block} {rs : regset}
    {m' : Mem} {n : numbering} {addr : Addressing} {args : List reg}
    {a : Val} {chunk : MemoryChunk} {m : Mem} {src : reg}
    {bc : block_classification} {ae : aenv} {approx : VA.t} {am : amem}
    (hholds : numbering_holds valu₁ ge (.Vptr stack POfs.zero) rs m' n)
    (haddr : eval_addressing ge (.Vptr stack POfs.zero) addr (rs ## args) =
      some a)
    (hstore : Mem.storev chunk m a (rs # src) = some m')
    (hgenv : ValueDomain.genv_match bc ge)
    (hstack : bc stack = .BCstack) (henv : ematch bc rs ae)
    (happrox : approx = .State ae am) :
    ∃ valu₂,
      numbering_holds valu₂ ge (.Vptr stack POfs.zero) rs m'
        (add_store_result approx n chunk addr args src) := by
  unfold add_store_result
  simp only [avalue, happrox]
  cases hincl : vincl (AE.get src ae) (store_normalized_range chunk) with
  | false =>
      exact ⟨valu₁, hholds⟩
  | true =>
      cases hreg : valnum_reg n src with
      | mk n₁ vsrc =>
          cases hregs : valnum_regs n₁ args with
          | mk n₂ vargs =>
              obtain ⟨valu₂, hholds₂, hsrc, hagree₂, hvsrc, hle₂⟩ :=
                valnum_reg_holds hholds hreg
              obtain ⟨valu₃, hholds₃, hvals, hagree₃, hbound, hle₃⟩ :=
                valnum_regs_holds args hholds₂ hregs
              refine ⟨valu₃, ?_⟩
              refine ⟨?_, ?_, hholds₃.num_holds_reg⟩
              · refine ⟨?_, hholds₃.num_holds_wf.wf_num_reg,
                  hholds₃.num_holds_wf.wf_num_val⟩
                intro e he
                cases he with
                | head =>
                    exact ⟨Pos.lt_le_trans hvsrc hle₃, hbound⟩
                | tail _ he => exact hholds₃.num_holds_wf.wf_num_eqs e he
              · intro eq he
                cases he with
                | head =>
                    apply equation_holds.eq_holds_lessdef vsrc
                      (.Load chunk addr vargs
                        (aaddressing (.State ae am) addr args))
                      (Val.load_result chunk (rs # src))
                    · apply rhs_eval_to.load_eval_to
                      · rw [← hvals]
                        exact haddr
                      · cases a with
                        | Vundef => simp [Mem.storev] at hstore
                        | Vint i => simp [Mem.storev] at hstore
                        | Vlong i => simp [Mem.storev] at hstore
                        | Vfloat f => simp [Mem.storev] at hstore
                        | Vsingle f => simp [Mem.storev] at hstore
                        | Vptr b ofs =>
                            by_cases hrange :
                                POfs.unsigned ofs + size_chunk chunk ≤ I64.modulus
                            · have hstoreCore : Mem.store chunk m b
                                  (POfs.unsigned ofs) (rs # src) = some m' := by
                                simpa [Mem.storev, hrange] using hstore
                              simpa [Mem.loadv, hrange] using
                                Mem.load_store_same chunk m b (POfs.unsigned ofs)
                                  (rs # src) m' hstoreCore
                            · simp [Mem.storev, hrange] at hstore
                    · rw [hagree₃ vsrc hvsrc, ← hsrc]
                      exact store_normalized_range_sound
                        (vmatch_ge (vincl_ge hincl) (henv src))
                    · cases a with
                      | Vundef => simp [Mem.storev] at hstore
                      | Vint i => simp [Mem.storev] at hstore
                      | Vlong i => simp [Mem.storev] at hstore
                      | Vfloat f => simp [Mem.storev] at hstore
                      | Vsingle f => simp [Mem.storev] at hstore
                      | Vptr b ofs =>
                          apply rhs_valid.load_valid stack chunk addr vargs
                            (aaddressing (.State ae am) addr args) b ofs bc
                          · rw [← hvals]
                            exact haddr
                          · exact match_aptr_of_aval
                              (ValueAOp.eval_static_addressing_sound bc ge hgenv
                                stack hstack addr (rs ## args) (.Vptr b ofs)
                                (aregs ae args) haddr (aregs_sound args henv))
                          · exact hgenv
                          · exact hstack
                | tail _ he => exact hholds₃.num_holds_eq eq he

/-- `CSEproof.kill_loads_after_storebytes_holds`. -/
theorem kill_loads_after_storebytes_holds
    {valu : valuation} {ge : RTL.genv} {stack : Block} {rs : regset}
    {m : Mem} {n : numbering} {dst : aptr} {b : Block} {ofs : Ptrofs}
    {bytes : List Memval} {m' : Mem} {bc : block_classification} {sz : Int}
    (hholds : numbering_holds valu ge (.Vptr stack POfs.zero) rs m n)
    (hmatch : pmatch bc b ofs dst)
    (hstore : Mem.storebytes m b (POfs.unsigned ofs) bytes = some m')
    (hgenv : ValueDomain.genv_match bc ge)
    (hstack : bc stack = .BCstack)
    (hlength : bytes.length = sz.toNat) (hsz : 0 ≤ sz) :
    numbering_holds valu ge (.Vptr stack POfs.zero) rs m'
      (kill_loads_after_storebytes n dst sz) := by
  unfold kill_loads_after_storebytes
  apply kill_equations_hold hholds
  intro r result hpred hvalid heval
  cases heval with
  | op_eval_to op vl result hop =>
      apply rhs_eval_to.op_eval_to
      rw [← op_depends_on_memory_correct ge (.Vptr stack POfs.zero) op
        (vl.map valu) m m' hpred]
      exact hop
  | builtin_eval_to bf bargs vargs result hbargs hsem =>
      exact .builtin_eval_to bf bargs vargs result
        (builtin_args_depends_on_memory_correct m' hbargs hpred) hsem
  | load_eval_to chunk addr vl loadAddr result p hloadAddr hload =>
      cases hvalid with
      | load_valid stack' _ _ _ _ b' ofs' bc' hvalidAddr hmatch'
          hgenv' hstack' =>
          have haddreq : loadAddr = .Vptr b' ofs' :=
            Option.some.inj (hloadAddr.symm.trans hvalidAddr)
          subst loadAddr
          have hdisjoint :
              pdisjoint p (size_chunk chunk) dst sz = true := by
            cases hd : pdisjoint p (size_chunk chunk) dst sz with
            | false => simp [filter_after_store, hd] at hpred
            | true => rfl
          have hsep := pdisjoint_sound_strong hdisjoint hmatch' hmatch
            hgenv' hstack' hgenv hstack
          have hlen : (bytes.length : Int) = sz := by
            have hcast := congrArg (fun n : Nat => (n : Int)) hlength
            exact hcast.trans (Int.toNat_of_nonneg hsz)
          have hsep' : b' ≠ b ∨
              POfs.unsigned ofs' + size_chunk chunk ≤ POfs.unsigned ofs ∨
              POfs.unsigned ofs + bytes.length ≤ POfs.unsigned ofs' := by
            simpa only [hlen] using hsep
          by_cases hloadRange :
              POfs.unsigned ofs' + size_chunk chunk ≤ I64.modulus
          · have hloadCore : Mem.load chunk m b' (POfs.unsigned ofs') =
                some result := by
              simpa [Mem.loadv, hloadRange] using hload
            apply rhs_eval_to.load_eval_to chunk addr vl (.Vptr b' ofs')
              result p hvalidAddr
            have hother := Mem.load_storebytes_other m b (POfs.unsigned ofs)
              bytes m' hstore chunk b' (POfs.unsigned ofs') hsep'
            have hloadCore' : Mem.load chunk m' b' (POfs.unsigned ofs') =
                some result := by
              rw [hother]
              exact hloadCore
            simpa [Mem.loadv, hloadRange] using hloadCore'
          · simp [Mem.loadv, hloadRange] at hload

/-- `CSEproof.load_memcpy`. -/
theorem load_memcpy {m : Mem} {b₁ : Block} {ofs₁ sz : Int}
    {bytes : List Memval} {b₂ : Block} {ofs₂ : Int} {m' : Mem}
    {chunk : MemoryChunk} {i : Int} {v : Val}
    (hloadbytes : Mem.loadbytes m b₁ ofs₁ sz = some bytes)
    (hstorebytes : Mem.storebytes m b₂ ofs₂ bytes = some m')
    (hload : Mem.load chunk m b₁ i = some v)
    (hlo : ofs₁ ≤ i) (hhi : i + size_chunk chunk ≤ ofs₁ + sz)
    (halign : align_chunk chunk ∣ ofs₂ - ofs₁) :
    Mem.load chunk m' b₂ (i + (ofs₂ - ofs₁)) = some v := by
  let n₁ := i - ofs₁
  let n₂ := size_chunk chunk
  let n₃ := sz - (n₁ + n₂)
  have hn₁ : 0 ≤ n₁ := by simp only [n₁]; omega
  have hn₂ : 0 ≤ n₂ := by
    simp only [n₂]
    exact Int.le_of_lt (size_chunk_pos chunk)
  have hn₃ : 0 ≤ n₃ := by simp only [n₃, n₂, n₁]; omega
  have hsz : sz = n₁ + (n₂ + n₃) := by
    simp only [n₃, n₂, n₁]
    omega
  have hfull : Mem.loadbytes m b₁ ofs₁ (n₁ + (n₂ + n₃)) =
      some bytes := by rw [← hsz]; exact hloadbytes
  obtain ⟨bytes₁, bytes₂₃, hload₁, hload₂₃, hbytes⟩ :=
    Mem.loadbytes_split m b₁ ofs₁ n₁ (n₂ + n₃) bytes hfull hn₁
      (by omega)
  obtain ⟨bytes₂, bytes₃, hload₂, hload₃, hbytes₂₃⟩ :=
    Mem.loadbytes_split m b₁ (ofs₁ + n₁) n₂ n₃ bytes₂₃
      hload₂₃ hn₂ hn₃
  subst bytes₂₃
  subst bytes
  obtain ⟨bytes₂', hload₂', hvdecode⟩ :=
    Mem.load_loadbytes chunk m b₁ i v hload
  have hofsi : ofs₁ + n₁ = i := by simp only [n₁]; omega
  have hbytes₂eq : bytes₂' = bytes₂ := by
    rw [hofsi] at hload₂
    exact Option.some.inj (hload₂'.symm.trans hload₂)
  subst bytes₂'
  obtain ⟨m₁, hstore₁, hstore₂₃⟩ :=
    Mem.storebytes_split m b₂ ofs₂ bytes₁ (bytes₂ ++ bytes₃) m'
      hstorebytes
  obtain ⟨m₂, hstore₂, hstore₃⟩ :=
    Mem.storebytes_split m₁ b₂ (ofs₂ + bytes₁.length) bytes₂ bytes₃ m'
      hstore₂₃
  have hlen₁ : (bytes₁.length : Int) = n₁ := by
    have hlen := Mem.loadbytes_length m b₁ ofs₁ n₁ bytes₁ hload₁
    have hcast := congrArg (fun n : Nat => (n : Int)) hlen
    exact hcast.trans (Int.toNat_of_nonneg hn₁)
  have hlen₂ : (bytes₂.length : Int) = n₂ := by
    have hlen := Mem.loadbytes_length m b₁ (ofs₁ + n₁) n₂
      bytes₂ hload₂
    have hcast := congrArg (fun n : Nat => (n : Int)) hlen
    exact hcast.trans (Int.toNat_of_nonneg hn₂)
  have hsame := Mem.loadbytes_storebytes_same m₁ b₂
    (ofs₂ + bytes₁.length) bytes₂ m₂ hstore₂
  have hmiddle : Mem.loadbytes m₂ b₂ (ofs₂ + n₁) n₂ =
      some bytes₂ := by
    simpa only [hlen₁, hlen₂] using hsame
  have hother := Mem.loadbytes_storebytes_other m₂ b₂
    (ofs₂ + bytes₁.length + bytes₂.length) bytes₃ m' hstore₃
    b₂ (ofs₂ + n₁) n₂ hn₂
    (Or.inr (Or.inl (by
      rw [hlen₁, hlen₂]
      exact Int.le_refl _)))
  have hmiddle' : Mem.loadbytes m' b₂ (ofs₂ + n₁) n₂ =
      some bytes₂ := by
    rw [hother]
    exact hmiddle
  have halignSource := (Mem.load_valid_access m chunk b₁ i v hload).2
  rw [hvdecode]
  apply Mem.loadbytes_load chunk m' b₂ (i + (ofs₂ - ofs₁)) bytes₂
  · have hoffset : i + (ofs₂ - ofs₁) = ofs₂ + n₁ := by
      simp only [n₁]
      omega
    have hn₂eq : n₂ = size_chunk chunk := rfl
    simpa only [hoffset, hn₂eq] using hmiddle'
  · exact Int.dvd_add halignSource halign

/-- `CSEproof.shift_memcpy_eq_wf`. -/
theorem shift_memcpy_eq_wf {src sz delta : Int} {e e' : equation}
    {next : valnum} (hshift : shift_memcpy_eq src sz delta e = some e')
    (hwf : wf_equation next e) : wf_equation next e' := by
  cases e with
  | Eq lhs strict rh =>
      cases rh with
      | Op op vl => simp [shift_memcpy_eq] at hshift
      | Builtin bf args => simp [shift_memcpy_eq] at hshift
      | Load chunk addr vl p =>
          cases addr <;> simp only [shift_memcpy_eq] at hshift
          all_goals try contradiction
          split at hshift <;> try contradiction
          cases hshift
          exact ⟨hwf.1, by simp [wf_rhs, valnums_rhs]⟩

/-- `CSEproof.shift_memcpy_eq_holds`. -/
theorem shift_memcpy_eq_holds {src dst sz : Int} {e e' : equation}
    {m : Mem} {stack : Block} {bytes : List Memval} {m' : Mem}
    {valu : valuation} {ge : RTL.genv}
    (hshift : shift_memcpy_eq src sz (dst - src) e = some e')
    (hloadbytes : Mem.loadbytes m stack src sz = some bytes)
    (hstorebytes : Mem.storebytes m stack dst bytes = some m')
    (hholds : equation_holds valu ge (.Vptr stack POfs.zero) m e) :
    equation_holds valu ge (.Vptr stack POfs.zero) m' e' := by
  cases e with
  | Eq lhs strict rh =>
      cases rh with
      | Op op vl => simp [shift_memcpy_eq] at hshift
      | Builtin bf args => simp [shift_memcpy_eq] at hshift
      | Load chunk addr vl p =>
          cases addr <;> simp only [shift_memcpy_eq] at hshift
          all_goals try contradiction
          split at hshift <;> try contradiction
          rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨⟨⟨hlo, hhi⟩, hmod⟩, hjlo⟩, hjhi⟩
          cases hshift
          rename_i ofs
          let j : Int := POfs.unsigned ofs + (dst - src)
          have hjlo' : 0 ≤ j := by simpa only [j] using hjlo
          have hjhi' : j + size_chunk chunk ≤ I64.modulus := by
            simpa only [j] using hjhi
          have hjmax : j ≤ POfs.max_unsigned := by
            have hsize := size_chunk_pos chunk
            simp only [POfs.max_unsigned, I64.max_unsigned, I64.modulus] at hjhi' ⊢
            omega
          have hrepr : POfs.unsigned (POfs.repr j) = j := by
            exact I64.unsigned_repr j hjlo' hjmax
          have hloadShift : ∀ x,
              Mem.loadv chunk m (.Vptr stack ofs) = some x →
              Mem.loadv chunk m' (.Vptr stack (POfs.repr j)) = some x := by
            intro x hx
            by_cases horig :
                POfs.unsigned ofs + size_chunk chunk ≤ I64.modulus
            · have hloadCore : Mem.load chunk m stack (POfs.unsigned ofs) =
                  some x := by simpa [Mem.loadv, horig] using hx
              have halign : align_chunk chunk ∣ dst - src :=
                Int.dvd_iff_emod_eq_zero.mpr hmod
              have hcopied := load_memcpy hloadbytes hstorebytes hloadCore
                hlo hhi halign
              have htarget : Mem.load chunk m' stack j = some x := by
                simpa only [j] using hcopied
              simpa [Mem.loadv, hrepr, hjhi'] using htarget
            · simp [Mem.loadv, horig] at hx
          have hnewAddr :
              eval_addressing ge (.Vptr stack POfs.zero)
                (.Ainstack (POfs.repr j)) [] =
                some (.Vptr stack (POfs.repr j)) := by
            simpa [Val.offset_ptr, POfs.add, POfs.zero, I64.add_zero_l] using
              (eval_addressing_Ainstack ge (.Vptr stack POfs.zero)
                (POfs.repr j))
          cases hholds with
          | eq_holds_strict _ _ heval hvalid =>
              cases heval with
              | load_eval_to _ _ _ loadAddr _ _ haddr hload =>
                  have hinv := eval_addressing_Ainstack_inv ge
                    (.Vptr stack POfs.zero) ofs (vl.map valu) loadAddr haddr
                  have haddrEq : loadAddr = .Vptr stack ofs := by
                    calc
                      loadAddr = Val.offset_ptr (.Vptr stack POfs.zero) ofs := hinv.2
                      _ = .Vptr stack ofs := by
                        simp [Val.offset_ptr, POfs.add, POfs.zero, I64.add_zero_l]
                  subst loadAddr
                  cases hvalid with
                  | load_valid _ _ _ _ _ _ _ bc hvalidAddr hmatch hgenv hstack =>
                      apply equation_holds.eq_holds_strict
                      · exact .load_eval_to chunk (.Ainstack (POfs.repr j)) []
                          (.Vptr stack (POfs.repr j)) (valu lhs)
                          (.Stk (POfs.repr j)) hnewAddr (hloadShift _ hload)
                      · exact .load_valid stack chunk (.Ainstack (POfs.repr j)) []
                          (.Stk (POfs.repr j)) stack (POfs.repr j) bc hnewAddr
                          (.pmatch_stk hstack) hgenv hstack

          | eq_holds_lessdef _ _ result heval hless hvalid =>
              cases heval with
              | load_eval_to _ _ _ loadAddr _ _ haddr hload =>
                  have hinv := eval_addressing_Ainstack_inv ge
                    (.Vptr stack POfs.zero) ofs (vl.map valu) loadAddr haddr
                  have haddrEq : loadAddr = .Vptr stack ofs := by
                    calc
                      loadAddr = Val.offset_ptr (.Vptr stack POfs.zero) ofs := hinv.2
                      _ = .Vptr stack ofs := by
                        simp [Val.offset_ptr, POfs.add, POfs.zero, I64.add_zero_l]
                  subst loadAddr
                  cases hvalid with
                  | load_valid _ _ _ _ _ _ _ bc hvalidAddr hmatch hgenv hstack =>
                      apply equation_holds.eq_holds_lessdef lhs
                        (.Load chunk (.Ainstack (POfs.repr j)) []
                          (.Stk (POfs.repr j))) result
                      · exact .load_eval_to chunk (.Ainstack (POfs.repr j)) []
                          (.Vptr stack (POfs.repr j)) result
                          (.Stk (POfs.repr j)) hnewAddr (hloadShift _ hload)
                      · exact hless
                      · exact .load_valid stack chunk (.Ainstack (POfs.repr j)) []
                          (.Stk (POfs.repr j)) stack (POfs.repr j) bc hnewAddr
                          (.pmatch_stk hstack) hgenv hstack

/-- `CSEproof.add_memcpy_eqs_charact`. -/
theorem add_memcpy_eqs_charact {e' : equation} {src sz delta : Int}
    {eqs₂ eqs₁ : List equation}
    (hin : e' ∈ add_memcpy_eqs src sz delta eqs₁ eqs₂) :
    e' ∈ eqs₂ ∨
      ∃ e, e ∈ eqs₁ ∧ shift_memcpy_eq src sz delta e = some e' := by
  induction eqs₁ with
  | nil => exact Or.inl hin
  | cons e eqs ih =>
      cases hshift : shift_memcpy_eq src sz delta e with
      | none =>
          simp only [add_memcpy_eqs, hshift] at hin
          cases ih hin with
          | inl h => exact Or.inl h
          | inr h =>
              obtain ⟨e', hmem, hs⟩ := h
              exact Or.inr ⟨e', by simp [hmem], hs⟩
      | some shifted =>
          simp only [add_memcpy_eqs, hshift, List.mem_cons] at hin
          cases hin with
          | inl he =>
              subst shifted
              exact Or.inr ⟨e, by simp, hshift⟩
          | inr he =>
              cases ih he with
              | inl h => exact Or.inl h
              | inr h =>
                  obtain ⟨e', hmem, hs⟩ := h
                  exact Or.inr ⟨e', by simp [hmem], hs⟩

/-- `CSEproof.add_memcpy_holds`. -/
theorem add_memcpy_holds {m : Mem} {bsrc bdst stack : Block}
    {osrc odst : Ptrofs} {sz : Int} {bytes : List Memval} {m' : Mem}
    {valu : valuation} {ge : RTL.genv} {rs : regset}
    {n₁ n₂ : numbering} {bc : block_classification} {asrc adst : aptr}
    (hload : Mem.loadbytes m bsrc (POfs.unsigned osrc) sz = some bytes)
    (hstore : Mem.storebytes m bdst (POfs.unsigned odst) bytes = some m')
    (hholds₁ : numbering_holds valu ge (.Vptr stack POfs.zero) rs m n₁)
    (hholds₂ : numbering_holds valu ge (.Vptr stack POfs.zero) rs m' n₂)
    (hsrc : pmatch bc bsrc osrc asrc)
    (hdst : pmatch bc bdst odst adst)
    (hstack : bc stack = .BCstack)
    (hle : Pos.le n₁.num_next n₂.num_next) :
    numbering_holds valu ge (.Vptr stack POfs.zero) rs m'
      (add_memcpy n₁ n₂ asrc adst sz) := by
  unfold add_memcpy
  cases asrc <;> try exact hholds₂
  cases adst <;> try exact hholds₂
  rename_i srcOfs dstOfs
  cases hsrc with
  | pmatch_stk hbsrc =>
      have hbsrcEq : bsrc = stack :=
        bc.bc_stack bsrc stack hbsrc hstack
      subst bsrc
      cases hdst with
      | pmatch_stk hbdst =>
          have hbdstEq : bdst = stack :=
            bc.bc_stack bdst stack hbdst hstack
          subst bdst
          refine ⟨?_, ?_, hholds₂.num_holds_reg⟩
          · refine ⟨?_, hholds₂.num_holds_wf.wf_num_reg,
              hholds₂.num_holds_wf.wf_num_val⟩
            intro e hin
            cases add_memcpy_eqs_charact hin with
            | inl hold =>
                exact hholds₂.num_holds_wf.wf_num_eqs e hold
            | inr hnew =>
                obtain ⟨e₀, he₀, hshift⟩ := hnew
                exact wf_equation_incr
                  (shift_memcpy_eq_wf hshift
                    (hholds₁.num_holds_wf.wf_num_eqs e₀ he₀)) hle
          · intro e hin
            cases add_memcpy_eqs_charact hin with
            | inl hold => exact hholds₂.num_holds_eq e hold
            | inr hnew =>
                obtain ⟨e₀, he₀, hshift⟩ := hnew
                exact shift_memcpy_eq_holds hshift hload hstore
                  (hholds₁.num_holds_eq e₀ he₀)

/-- `CSEproof.transfer_builtin_holds`. -/
theorem transfer_builtin_holds [CompilerOptions] [ExternalCalls]
    {ge : RTL.genv} {f : RTL.Function} {pc pc' : node}
    {ef : ExternalFunction} {args : List (BuiltinArg reg)}
    {res : BuiltinRes reg} {rs : regset} {stack : Block} {m : Mem}
    {vargs : List Val} {trace : Trace} {vres : Val} {m' : Mem}
    {valu : valuation} {n : numbering} {dm : defmap}
    {vapprox : PMap.t VA.t} {ae : aenv} {am : amem}
    {bc : block_classification} {rm : romem}
    (hcode : PTree.get pc f.fn_code = some (.Ibuiltin ef args res pc'))
    (hargs : EvalBuiltinArgs (Genv.to_senv ge) (fun r => rs # r)
      (.Vptr stack POfs.zero) m args vargs)
    (hcall : external_call ef (Genv.to_senv ge) vargs m trace vres m')
    (hholds : numbering_holds valu ge (.Vptr stack POfs.zero) rs m n)
    (happrox : PMap.get pc vapprox = .State ae am)
    (henv : ematch bc rs ae) (hrom : romatch bc m rm)
    (hmem : mmatch bc m am) (hgenv : ValueDomain.genv_match bc ge)
    (hstack : bc stack = .BCstack) :
    ∃ valu', numbering_holds valu' ge (.Vptr stack POfs.zero)
      (regmap_setres res vres rs) m' (CSE.transfer f dm vapprox pc n) := by
  have caseEmpty : ∃ valu', numbering_holds valu' ge
      (.Vptr stack POfs.zero) (regmap_setres res vres rs) m'
      empty_numbering :=
    ⟨valu, empty_numbering_holds valu ge (.Vptr stack POfs.zero)
      (regmap_setres res vres rs) m'⟩
  have caseSame : m' = m → ∃ valu', numbering_holds valu' ge
      (.Vptr stack POfs.zero) (regmap_setres res vres rs) m'
      (set_res_unknown n res) := by
    intro heq
    subst m'
    exact ⟨valu, set_res_unknown_holds hholds⟩
  have caseMemory : ∃ valu', numbering_holds valu' ge
      (.Vptr stack POfs.zero) (regmap_setres res vres rs) m'
      (set_res_unknown (kill_all_loads n) res) :=
    ⟨valu, set_res_unknown_holds (kill_all_loads_hold hholds)⟩
  unfold CSE.transfer
  rw [hcode]
  cases ef with
  | EF_external name sig => exact caseEmpty
  | EF_builtin name sig =>
      cases hb : lookup_builtin_function name sig with
      | none =>
          simp only [hb]
          exact caseMemory
      | some bf =>
          simp only [hb]
          have hknown : KnownBuiltinSem bf (Genv.to_senv ge)
              vargs m trace vres m' := by
            simpa [external_call, builtin_or_external_sem, hb] using hcall
          cases hknown with
          | intro _ _ hsem =>
              exact add_builtin_holds hholds hargs hsem
  | EF_runtime name sig => exact caseEmpty
  | EF_vload chunk =>
      apply caseSame
      change VolatileLoadSem chunk (Genv.to_senv ge)
        vargs m trace vres m' at hcall
      cases hcall
      rfl
  | EF_vstore chunk => exact caseMemory
  | EF_malloc => exact caseEmpty
  | EF_free => exact caseEmpty
  | EF_memcpy sz al =>
      cases args with
      | nil => exact caseEmpty
      | cons dst tail =>
          cases tail with
          | nil => exact caseEmpty
          | cons src rest =>
              cases rest with
              | cons extra rest => exact caseEmpty
              | nil =>
                  cases hargs with
                  | cons hdstArg htail =>
                      cases htail with
                      | cons hsrcArg hnil =>
                          cases hnil
                          change ExtcallMemcpySem sz al (Genv.to_senv ge)
                            _ m trace vres m' at hcall
                          cases hcall with
                          | intro bdst odst bsrc osrc _ bytes _ hal hsz halSz
                              hsrcAl hdstAl hsep hload hstore =>
                              have hdstMatch : pmatch bc bdst odst
                                  (aaddr_arg (PMap.get pc vapprox) dst) := by
                                rw [happrox]
                                exact aaddr_arg_sound_1 bc rs ae m rm am ge
                                  stack dst bdst odst henv hrom hmem hgenv
                                  hstack hdstArg
                              have hsrcMatch : pmatch bc bsrc osrc
                                  (aaddr_arg (PMap.get pc vapprox) src) := by
                                rw [happrox]
                                exact aaddr_arg_sound_1 bc rs ae m rm am ge
                                  stack src bsrc osrc henv hrom hmem hgenv
                                  hstack hsrcArg
                              have hkilled :=
                                kill_loads_after_storebytes_holds hholds
                                  hdstMatch hstore hgenv hstack
                                  (Mem.loadbytes_length m bsrc
                                    (POfs.unsigned osrc) sz bytes hload) hsz
                              exact ⟨valu, set_res_unknown_holds
                                (add_memcpy_holds hload hstore hholds hkilled
                                  hsrcMatch hdstMatch hstack
                                  (Pos.le_refl n.num_next))⟩
  | EF_annot kind text targs =>
      apply caseSame
      change ExtcallAnnotSem text targs (Genv.to_senv ge)
        vargs m trace vres m' at hcall
      cases hcall
      rfl
  | EF_annot_val kind text targ =>
      apply caseSame
      change ExtcallAnnotValSem text targ (Genv.to_senv ge)
        vargs m trace vres m' at hcall
      cases hcall
      rfl
  | EF_inline_asm text sig clobbers => exact caseEmpty
  | EF_debug kind text targs =>
      apply caseSame
      change ExtcallDebugSem (Genv.to_senv ge)
        vargs m trace vres m' at hcall
      cases hcall
      rfl

/-! ## Correctness of operator reduction -/

/-- `CSEproof.reduce_rec_sound`. -/
theorem reduce_rec_sound {A V : Type}
    (combine : (valnum → Option rhs) → A → List valnum →
      Option (A × List valnum))
    {ge : RTL.genv} {sp : Val} {rs : regset} {m : Mem}
    (sem : A → List Val → Option V)
    (hcombine : ∀ eqs valu op args op' args',
      (∀ v rh, eqs v = some rh →
        rhs_eval_to valu ge sp m rh (valu v)) →
      combine eqs op args = some (op', args') →
      sem op' (args'.map valu) = sem op (args.map valu))
    {n : numbering} {valu : valuation}
    (hholds : numbering_holds valu ge sp rs m n) :
    ∀ {iterations : Nat} {op : A} {args : List valnum}
      {op' : A} {regs' : List reg} {result : V},
      reduce_rec combine n iterations op args = some (op', regs') →
      sem op (args.map valu) = some result →
      sem op' (rs ## regs') = some result := by
  intro iterations
  induction iterations with
  | zero =>
      intro op args op' regs' result hreduce _
      simp [reduce_rec] at hreduce
  | succ iterations ih =>
      intro op args op' regs' result hreduce heval
      simp only [reduce_rec] at hreduce
      cases hstep : combine
          (fun v => find_valnum_num v n.num_eqs) op args with
      | none => simp [hstep] at hreduce
      | some step =>
          obtain ⟨op₁, args₁⟩ := step
          have heval₁ : sem op₁ (args₁.map valu) = some result := by
            rw [hcombine (fun v => find_valnum_num v n.num_eqs) valu
              op args op₁ args₁ (by
                intro v rh hfind
                have heq := hholds.num_holds_eq (.Eq v true rh)
                  (find_valnum_num_charact hfind)
                cases heq with
                | eq_holds_strict _ _ heval _ => exact heval) hstep]
            exact heval
          cases hrec : reduce_rec combine n iterations op₁ args₁ with
          | some recResult =>
              obtain ⟨op₂, regs₂⟩ := recResult
              simp only [hstep, hrec] at hreduce
              cases hreduce
              exact ih hrec heval₁
          | none =>
              cases hregs : regs_valnums n args₁ with
              | none => simp [hstep, hrec, hregs] at hreduce
              | some regs₁ =>
                  simp only [hstep, hrec, hregs] at hreduce
                  cases hreduce
                  rw [regs_valnums_sound hholds hregs]
                  exact heval₁

/-- `CSEproof.reduce_sound`. -/
theorem reduce_sound {A V : Type}
    (combine : (valnum → Option rhs) → A → List valnum →
      Option (A × List valnum))
    {ge : RTL.genv} {sp : Val} {rs : regset} {m : Mem}
    (sem : A → List Val → Option V)
    (hcombine : ∀ eqs valu op args op' args',
      (∀ v rh, eqs v = some rh →
        rhs_eval_to valu ge sp m rh (valu v)) →
      combine eqs op args = some (op', args') →
      sem op' (args'.map valu) = sem op (args.map valu))
    {n : numbering} {valu : valuation}
    (hholds : numbering_holds valu ge sp rs m n)
    {op op' : A} {regs regs' : List reg} {values : List valnum}
    {result : V}
    (hreduce : reduce combine n op regs values = (op', regs'))
    (hvalues : values.map valu = rs ## regs)
    (heval : sem op (rs ## regs) = some result) :
    sem op' (rs ## regs') = some result := by
  unfold reduce at hreduce
  cases hrec : reduce_rec combine n 4 op values with
  | none =>
      simp only [hrec] at hreduce
      cases hreduce
      exact heval
  | some reduced =>
      obtain ⟨op₁, regs₁⟩ := reduced
      simp only [hrec] at hreduce
      cases hreduce
      apply reduce_rec_sound combine sem hcombine hholds hrec
      rw [hvalues]
      exact heval

/-- `CSEproof.reduce_rec_lessdef_sound`. -/
theorem reduce_rec_lessdef_sound {A : Type}
    (combine : (valnum → Option rhs) → A → List valnum →
      Option (A × List valnum))
    {ge : RTL.genv} {sp : Val} {rs : regset} {m : Mem}
    (sem : A → List Val → Option Val)
    (hcombine : ∀ eqs valu op args op' args' result,
      (∀ v rh, eqs v = some rh →
        rhs_eval_to valu ge sp m rh (valu v)) →
      combine eqs op args = some (op', args') →
      sem op (args.map valu) = some result →
      ∃ result', sem op' (args'.map valu) = some result' ∧
        Val.lessdef result result')
    {n : numbering} {valu : valuation}
    (hholds : numbering_holds valu ge sp rs m n) :
    ∀ {iterations : Nat} {op : A} {args : List valnum}
      {op' : A} {regs' : List reg} {result : Val},
      reduce_rec combine n iterations op args = some (op', regs') →
      sem op (args.map valu) = some result →
      ∃ result', sem op' (rs ## regs') = some result' ∧
        Val.lessdef result result' := by
  intro iterations
  induction iterations with
  | zero =>
      intro op args op' regs' result hreduce _
      simp [reduce_rec] at hreduce
  | succ iterations ih =>
      intro op args op' regs' result hreduce heval
      simp only [reduce_rec] at hreduce
      cases hstep : combine
          (fun v => find_valnum_num v n.num_eqs) op args with
      | none => simp [hstep] at hreduce
      | some step =>
          obtain ⟨op₁, args₁⟩ := step
          obtain ⟨result₁, heval₁, hless₁⟩ :=
            hcombine (fun v => find_valnum_num v n.num_eqs) valu
              op args op₁ args₁ result (by
                intro v rh hfind
                have heq := hholds.num_holds_eq (.Eq v true rh)
                  (find_valnum_num_charact hfind)
                cases heq with
                | eq_holds_strict _ _ heval _ => exact heval)
              hstep heval
          cases hrec : reduce_rec combine n iterations op₁ args₁ with
          | some recResult =>
              obtain ⟨op₂, regs₂⟩ := recResult
              simp only [hstep, hrec] at hreduce
              cases hreduce
              obtain ⟨result₂, heval₂, hless₂⟩ := ih hrec heval₁
              exact ⟨result₂, heval₂,
                Val.lessdef_trans result result₁ result₂ hless₁ hless₂⟩
          | none =>
              cases hregs : regs_valnums n args₁ with
              | none => simp [hstep, hrec, hregs] at hreduce
              | some regs₁ =>
                  simp only [hstep, hrec, hregs] at hreduce
                  cases hreduce
                  exact ⟨result₁, by
                    rw [regs_valnums_sound hholds hregs]
                    exact heval₁, hless₁⟩

/-- `CSEproof.reduce_lessdef_sound`. -/
theorem reduce_lessdef_sound {A : Type}
    (combine : (valnum → Option rhs) → A → List valnum →
      Option (A × List valnum))
    {ge : RTL.genv} {sp : Val} {rs : regset} {m : Mem}
    (sem : A → List Val → Option Val)
    (hcombine : ∀ eqs valu op args op' args' result,
      (∀ v rh, eqs v = some rh →
        rhs_eval_to valu ge sp m rh (valu v)) →
      combine eqs op args = some (op', args') →
      sem op (args.map valu) = some result →
      ∃ result', sem op' (args'.map valu) = some result' ∧
        Val.lessdef result result')
    {n : numbering} {valu : valuation}
    (hholds : numbering_holds valu ge sp rs m n)
    {op op' : A} {regs regs' : List reg} {values : List valnum}
    {result : Val}
    (hreduce : reduce combine n op regs values = (op', regs'))
    (hvalues : values.map valu = rs ## regs)
    (heval : sem op (rs ## regs) = some result) :
    ∃ result', sem op' (rs ## regs') = some result' ∧
      Val.lessdef result result' := by
  unfold reduce at hreduce
  cases hrec : reduce_rec combine n 4 op values with
  | none =>
      simp only [hrec] at hreduce
      cases hreduce
      exact ⟨result, heval, .lessdef_refl result⟩
  | some reduced =>
      obtain ⟨op₁, regs₁⟩ := reduced
      simp only [hrec] at hreduce
      cases hreduce
      apply reduce_rec_lessdef_sound combine sem hcombine hholds hrec
      rw [hvalues]
      exact heval

/-! ## Correctness of the static analysis -/

/-- `CSEproof.analysis_correct_1`. -/
theorem analysis_correct_1 [CompilerOptions]
    {ge : RTL.genv} {sp : Val} {rs : regset} {m : Mem}
    {f : RTL.Function} {dm : defmap} {vapprox : PMap.t VA.t}
    {approx : PMap.t numbering} {pc pc' : node} {instr : Instruction}
    (hanalyze : analyze f dm vapprox = some approx)
    (hcode : PTree.get pc f.fn_code = some instr)
    (hsucc : pc' ∈ successors_instr instr)
    (hbefore : ∃ valu,
      numbering_holds valu ge sp rs m
        (transfer f dm vapprox pc (PMap.get pc approx))) :
    ∃ valu, numbering_holds valu ge sp rs m (PMap.get pc' approx) := by
  obtain ⟨valu, hholds⟩ := hbefore
  refine ⟨valu, ?_⟩
  have hge := BBlockSolver.fixpoint_solution f.fn_code successors_instr
    (transfer f dm vapprox) f.fn_entrypoint approx pc instr pc'
    hanalyze hcode hsucc
  exact hge valu ge sp rs m hholds

/-- `CSEproof.analysis_correct_entry`. -/
theorem analysis_correct_entry [CompilerOptions]
    {ge : RTL.genv} {sp : Val} {rs : regset} {m : Mem}
    {f : RTL.Function} {dm : defmap} {vapprox : PMap.t VA.t}
    {approx : PMap.t numbering}
    (hanalyze : analyze f dm vapprox = some approx) :
    ∃ valu,
      numbering_holds valu ge sp rs m (PMap.get f.fn_entrypoint approx) := by
  have hentry := BBlockSolver.fixpoint_entry f.fn_code successors_instr
    (transfer f dm vapprox) f.fn_entrypoint approx hanalyze
  rw [hentry]
  exact ⟨fun _ => .Vundef, empty_numbering_holds _ ge sp rs m⟩

/-! ## Semantic preservation -/

section Preservation

variable [CompilerOptions]
variable (prog tprog : RTL.program)
variable (TRANSF : match_prog prog tprog)
include TRANSF

private abbrev ge := Genv.globalenv prog
private abbrev tge := Genv.globalenv tprog

/-- `CSEproof.symbols_preserved`. -/
theorem symbols_preserved (id : Ident) :
    Genv.find_symbol (tge tprog) id = Genv.find_symbol (ge prog) id := by
  exact (Genv.globalenvs_match
    (fun cu f tf =>
      CSE.transf_fundef (prog_defmap cu) (romem_for cu) f = .ok tf)
    Eq prog prog tprog TRANSF).mge_symb id

/-- `CSEproof.senv_preserved`. -/
theorem senv_preserved :
    Senv.equiv (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog)) := by
  exact Genv.senv_match
    (fun cu f tf =>
      CSE.transf_fundef (prog_defmap cu) (romem_for cu) f = .ok tf)
    Eq prog prog tprog TRANSF

/-- `CSEproof.functions_translated`. -/
theorem functions_translated {v : Val} {f : RTL.fundef}
    (hfind : Genv.find_funct (ge prog) v = some f) :
    ∃ cu tf, Genv.find_funct (tge tprog) v = some tf ∧
      CSE.transf_fundef (prog_defmap cu) (romem_for cu) f = .ok tf ∧
      linkorder cu prog := by
  exact Genv.find_funct_match
    (fun cu f tf =>
      CSE.transf_fundef (prog_defmap cu) (romem_for cu) f = .ok tf)
    Eq prog TRANSF hfind

/-- `CSEproof.funct_ptr_translated`. -/
theorem funct_ptr_translated {b : Block} {f : RTL.fundef}
    (hfind : Genv.find_funct_ptr (ge prog) b = some f) :
    ∃ cu tf, Genv.find_funct_ptr (tge tprog) b = some tf ∧
      CSE.transf_fundef (prog_defmap cu) (romem_for cu) f = .ok tf ∧
      linkorder cu prog := by
  exact Genv.find_funct_ptr_match
    (fun cu f tf =>
      CSE.transf_fundef (prog_defmap cu) (romem_for cu) f = .ok tf)
    Eq prog TRANSF hfind

omit TRANSF in
/-- `CSEproof.sig_preserved`. -/
theorem sig_preserved {dm : defmap} {rm : romem} {f tf : RTL.fundef}
    (htransf : CSE.transf_fundef dm rm f = .ok tf) :
    RTL.funsig tf = RTL.funsig f := by
  cases f with
  | External ef =>
      simp only [CSE.transf_fundef, transf_partial_fundef] at htransf
      cases htransf
      rfl
  | Internal fn =>
      cases ha : CSE.analyze fn dm (CSE.vanalyze rm fn) with
      | none =>
          simp [CSE.transf_fundef, transf_partial_fundef,
            CSE.transf_function, ha] at htransf
      | some approx =>
          simp [CSE.transf_fundef, transf_partial_fundef,
            CSE.transf_function, ha] at htransf
          subst tf
          rfl

/-- `CSEproof.transf_function'`. -/
def transf_function' (f : RTL.Function) (cu : RTL.program)
    (approxs : PMap.t numbering) : RTL.Function where
  fn_sig := f.fn_sig
  fn_params := f.fn_params
  fn_stacksize := f.fn_stacksize
  fn_code := transf_code (prog_defmap cu) approxs f.fn_code
  fn_entrypoint := f.fn_entrypoint

/-- `CSEproof.regs_lessdef`. -/
abbrev regs_lessdef := LCC.regs_lessdef

omit TRANSF [CompilerOptions] in
/-- `CSEproof.regs_lessdef_regs`. -/
theorem regs_lessdef_regs (rs₁ rs₂ : regset)
    (hregs : regs_lessdef rs₁ rs₂) (regs : List reg) :
    Val.lessdef_list (rs₁ ## regs) (rs₂ ## regs) := by
  exact LCC.regs_lessdef_regs rs₁ rs₂ hregs regs

omit TRANSF [CompilerOptions] in
/-- `CSEproof.set_reg_lessdef`. -/
theorem set_reg_lessdef (r : reg) (v₁ v₂ : Val) (rs₁ rs₂ : regset)
    (hval : Val.lessdef v₁ v₂) (hregs : regs_lessdef rs₁ rs₂) :
    regs_lessdef (rs₁ # r <- v₁) (rs₂ # r <- v₂) := by
  exact LCC.set_reg_lessdef r v₁ v₂ rs₁ rs₂ hval hregs

omit TRANSF [CompilerOptions] in
/-- `CSEproof.init_regs_lessdef`. -/
theorem init_regs_lessdef (regs : List reg) {values₁ values₂ : List Val}
    (hvalues : Val.lessdef_list values₁ values₂) :
    regs_lessdef (RTL.init_regs values₁ regs) (RTL.init_regs values₂ regs) := by
  induction regs generalizing values₁ values₂ with
  | nil =>
      intro r
      simp only [RTL.init_regs, Regmap.gi]
      exact .lessdef_refl _
  | cons r regs ih =>
      cases hvalues with
      | lessdef_list_nil =>
          intro r'
          simp only [RTL.init_regs, Regmap.gi]
          exact .lessdef_refl _
      | lessdef_list_cons hval htail =>
          exact set_reg_lessdef r _ _ _ _ hval (ih htail)

omit TRANSF [CompilerOptions] in
private theorem find_funct_lessdef_eq {F V : Type} {genv : Genv.T F V}
    {v v' : Val} {f : F} (hfind : Genv.find_funct genv v = some f)
    (hless : Val.lessdef v v') : v' = v := by
  obtain ⟨b, hptr⟩ := Genv.find_funct_inv hfind
  subst v
  generalize hv' : v' = w at hless ⊢
  cases hless
  rfl

/-- `CSEproof.find_function_translated`. -/
theorem find_function_translated {ros : Sum reg Ident} {rs rs' : regset}
    {fd : RTL.fundef} (hfind : find_function (ge prog) ros rs = some fd)
    (hregs : regs_lessdef rs rs') :
    ∃ cu tfd, find_function (tge tprog) ros rs' = some tfd ∧
      CSE.transf_fundef (prog_defmap cu) (romem_for cu) fd = .ok tfd ∧
      linkorder cu prog := by
  cases ros with
  | inl r =>
      simp only [find_function] at hfind ⊢
      have heq : rs' # r = rs # r :=
        find_funct_lessdef_eq hfind (hregs r)
      rw [heq]
      exact functions_translated prog tprog TRANSF hfind
  | inr id =>
      simp only [find_function] at hfind ⊢
      rw [symbols_preserved prog tprog TRANSF id]
      cases hs : Genv.find_symbol (ge prog) id with
      | none => simp [hs] at hfind
      | some b =>
          simp only [hs] at hfind ⊢
          exact funct_ptr_translated prog tprog TRANSF hfind

end Preservation

/-- `CSEproof.analyze`. -/
def analyze [CompilerOptions] (cu : RTL.program) (f : RTL.Function) :
    Option (PMap.t numbering) :=
  CSE.analyze f (prog_defmap cu) (CSE.vanalyze (romem_for cu) f)

/-- `CSEproof.match_stackframes`. -/
inductive match_stackframes [CompilerOptions] (prog : RTL.program) :
    List Stackframe → List Stackframe → Prop where
  | match_stackframes_nil : match_stackframes prog [] []
  | match_stackframes_cons
      (res : reg) (sp : Val) (pc : node) (rs : regset)
      (f : RTL.Function) (stack stack' : List Stackframe) (rs' : regset)
      (cu : RTL.program) (approx : PMap.t numbering)
      (hlink : linkorder cu prog)
      (hanalyze : analyze cu f = some approx)
      (hsat : ∀ v m, ∃ valu,
        numbering_holds valu (Genv.globalenv prog) sp (rs # res <- v) m
          (PMap.get pc approx))
      (hregs : regs_lessdef rs rs')
      (hstacks : match_stackframes prog stack stack') :
      match_stackframes prog
        (.Stackframe res f sp pc rs :: stack)
        (.Stackframe res (transf_function' f cu approx) sp pc rs' :: stack')

/-- `CSEproof.match_states`. -/
inductive match_states [CompilerOptions] (prog : RTL.program) :
    RTL.State → RTL.State → Prop where
  | match_states_intro
      (stack stack' : List Stackframe) (sp : Val) (pc : node)
      (rs rs' : regset) (m m' : Mem) (f : RTL.Function)
      (cu : RTL.program) (approx : PMap.t numbering)
      (hlink : linkorder cu prog)
      (hanalyze : analyze cu f = some approx)
      (hsat : ∃ valu,
        numbering_holds valu (Genv.globalenv prog) sp rs m
          (PMap.get pc approx))
      (hregs : regs_lessdef rs rs')
      (hext : Mem.extends m m')
      (hstacks : match_stackframes prog stack stack') :
      match_states prog (.State stack f sp pc rs m)
        (.State stack' (transf_function' f cu approx) sp pc rs' m')
  | match_states_call
      (stack stack' : List Stackframe) (f tf : RTL.fundef)
      (args args' : List Val) (m m' : Mem) (cu : RTL.program)
      (hlink : linkorder cu prog)
      (hstacks : match_stackframes prog stack stack')
      (htransf : CSE.transf_fundef (prog_defmap cu) (romem_for cu) f = .ok tf)
      (hargs : Val.lessdef_list args args')
      (hext : Mem.extends m m') :
      match_states prog (.Callstate stack f args m)
        (.Callstate stack' tf args' m')
  | match_states_return
      (stack stack' : List Stackframe) (v v' : Val) (m m' : Mem)
      (hstacks : match_stackframes prog stack stack')
      (hval : Val.lessdef v v')
      (hext : Mem.extends m m') :
      match_states prog (.Returnstate stack v m)
        (.Returnstate stack' v' m')

/-- `CSEproof.eventually`. -/
def eventually [ExternalCalls] (prog : RTL.program) :=
  Smallstep.Eventually RTL.Step RTL.FinalState (Genv.globalenv prog)

private theorem runtime_eventually [ExternalCalls]
    (prog : RTL.program) (bf : builtin_function) (name : String)
    (sig : Signature) (hlookup : lookup_builtin_function name sig = some bf)
    (stack : List Stackframe) (f : RTL.Function) (sp : Val) (pc : node)
    (rs : regset) (res : reg) (args : List reg) (m : Mem)
    (P : RTL.State → Prop)
    (hspec : ∀ v, builtin_function_sem bf (rs ## args) = some v →
      P (.State stack f sp pc (rs # res <- v) m)) :
    eventually prog 2
      (.Callstate (.Stackframe res f sp pc rs :: stack)
        (.External (.EF_runtime name sig)) (rs ## args) m) P := by
  apply Smallstep.Eventually.later 1
  · intro result hfinal
    cases hfinal
  · intro trace state hstep
    cases hstep
    rename_i hext
    change builtin_or_external_sem name sig
      (Genv.to_senv (Genv.globalenv prog)) (rs ## args) m trace _ _ at hext
    simp only [builtin_or_external_sem, hlookup] at hext
    cases hext
    rfl
  · intro trace state hstep
    cases hstep
    rename_i hext
    change builtin_or_external_sem name sig
      (Genv.to_senv (Genv.globalenv prog)) (rs ## args) m trace _ _ at hext
    simp only [builtin_or_external_sem, hlookup] at hext
    cases hext
    rename_i result hsem
    apply Smallstep.Eventually.later 0
    · intro final hfinal
      cases hfinal
    · intro trace state hstep
      cases hstep
      rfl
    · intro trace state hstep
      cases hstep
      exact .now _ P (hspec result hsem)

private theorem id_valid_pointer {m₁ m₂ : Mem} (hext : Mem.extends m₁ m₂) :
    ∀ b₁ ofs b₂ delta, inject_id b₁ = some (b₂, delta) →
      Mem.valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      Mem.valid_pointer m₂ b₂
        (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true := by
  intro b₁ ofs b₂ delta hf hp
  simp [inject_id] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have hz : POfs.repr (0 : Int) = POfs.zero := rfl
  rw [hz, POfs.add_zero]
  exact Mem.valid_pointer_extends hext hp

private theorem id_weak_pointer {m₁ m₂ : Mem} (hext : Mem.extends m₁ m₂) :
    ∀ b₁ ofs b₂ delta, inject_id b₁ = some (b₂, delta) →
      Mem.weak_valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      Mem.weak_valid_pointer m₂ b₂
        (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true := by
  intro b₁ ofs b₂ delta hf hp
  simp [inject_id] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have hz : POfs.repr (0 : Int) = POfs.zero := rfl
  rw [hz, POfs.add_zero]
  exact Mem.weak_valid_pointer_extends hext hp

private theorem id_no_overflow {m : Mem} :
    ∀ b₁ ofs b₂ delta, inject_id b₁ = some (b₂, delta) →
      Mem.weak_valid_pointer m b₁ (POfs.unsigned ofs) = true →
      0 ≤ POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ∧
      POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ≤
        POfs.max_unsigned := by
  intro b₁ ofs b₂ delta hf _
  simp [inject_id] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have hz : POfs.repr (0 : Int) = POfs.zero := rfl
  rw [hz]
  have hu : POfs.unsigned POfs.zero = 0 := rfl
  rw [hu]
  simpa [POfs.unsigned, POfs.max_unsigned] using I64.unsigned_range_2 ofs

private theorem id_different_pointers {m : Mem} :
    ∀ b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂,
      b₁ ≠ b₂ →
      Mem.valid_pointer m b₁ (POfs.unsigned ofs₁) = true →
      Mem.valid_pointer m b₂ (POfs.unsigned ofs₂) = true →
      inject_id b₁ = some (b₁', delta₁) →
      inject_id b₂ = some (b₂', delta₂) →
      b₁' ≠ b₂' ∨
        POfs.unsigned (POfs.add ofs₁ (POfs.repr delta₁)) ≠
          POfs.unsigned (POfs.add ofs₂ (POfs.repr delta₂)) := by
  intro b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂ hne _ _ hf₁ hf₂
  simp [inject_id] at hf₁ hf₂
  obtain ⟨rfl, rfl⟩ := hf₁
  obtain ⟨rfl, rfl⟩ := hf₂
  exact Or.inl hne

private theorem eval_operation_lessdef {F V : Type}
    {genv : Genv.T F V} {sp : Val} {op : Operation}
    {values₁ values₂ : List Val} {result₁ : Val} {m₁ m₂ : Mem}
    (hvalues : Val.lessdef_list values₁ values₂)
    (hext : Mem.extends m₁ m₂)
    (heval : eval_operation genv sp op values₁ m₁ = some result₁) :
    ∃ result₂, eval_operation genv sp op values₂ m₂ = some result₂ ∧
      Val.lessdef result₁ result₂ := by
  obtain ⟨result₂, heval₂, hinject⟩ := eval_operation_inj genv genv
    (id_valid_pointer hext) (id_weak_pointer hext) id_no_overflow
    id_different_pointers
    (fun _ _ _ => (val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_list_lessdef _ _).mp hvalues) heval
  exact ⟨result₂, heval₂, (val_inject_lessdef _ _).mpr hinject⟩

private theorem eval_addressing_lessdef {F V : Type}
    {genv : Genv.T F V} {sp : Val} {addr : Addressing}
    {values₁ values₂ : List Val} {result₁ : Val}
    (hvalues : Val.lessdef_list values₁ values₂)
    (heval : eval_addressing genv sp addr values₁ = some result₁) :
    ∃ result₂, eval_addressing genv sp addr values₂ = some result₂ ∧
      Val.lessdef result₁ result₂ := by
  obtain ⟨result₂, heval₂, hinject⟩ := eval_addressing_inj genv genv
    (fun _ _ _ => (val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_list_lessdef _ _).mp hvalues) heval
  exact ⟨result₂, heval₂, (val_inject_lessdef _ _).mpr hinject⟩

private theorem eval_condition_lessdef {cond : Condition}
    {values₁ values₂ : List Val} {result : Bool} {m₁ m₂ : Mem}
    (hvalues : Val.lessdef_list values₁ values₂)
    (hext : Mem.extends m₁ m₂)
    (heval : eval_condition cond values₁ m₁ = some result) :
    eval_condition cond values₂ m₂ = some result := by
  exact eval_condition_inj (id_valid_pointer hext) (id_weak_pointer hext)
    id_no_overflow id_different_pointers
    ((val_inject_list_lessdef _ _).mp hvalues) heval

private theorem lessdef_eq_of_ne_undef {v v' : Val} (hne : v ≠ .Vundef)
    (hless : Val.lessdef v v') : v' = v := by
  cases hless with
  | lessdef_refl => rfl
  | lessdef_undef => exact (hne rfl).elim

/-- Lookup in a transformed CSE function. -/
theorem transf_instr_at {f : RTL.Function} {cu : RTL.program}
    {approx : PMap.t numbering} {pc : node} {instr : Instruction}
    (hcode : PTree.get pc f.fn_code = some instr) :
    PTree.get pc (transf_function' f cu approx).fn_code =
      some (transf_instr (prog_defmap cu) (PMap.get pc approx) instr) := by
  simp only [transf_function', transf_code, PTree.gmap, hcode, Option.map]

private theorem eventually_and_invariant
    {G S : Type} {step : G → S → Trace → S → Prop}
    {finalState : S → Int32 → Prop} {genv : G}
    (invariant : S → Prop)
    (hpreserved : ∀ state trace state', step genv state trace state' →
      invariant state → invariant state')
    {n : Nat} {state : S} {P : S → Prop}
    (hevent : Smallstep.Eventually step finalState genv n state P)
    (hinvariant : invariant state) :
    Smallstep.Eventually step finalState genv n state
      (fun state' => P state' ∧ invariant state') := by
  induction hevent with
  | now state _ hp => exact .now state _ ⟨hp, hinvariant⟩
  | later n state _ hfinal hsilent hnext ih =>
      apply Smallstep.Eventually.later n state _ hfinal hsilent
      intro trace state' hstep
      exact ih trace state' hstep (hpreserved state trace state' hstep hinvariant)

private theorem forward_simulation_eventually_plus
    {L₁ L₂ : Smallstep.Semantics}
    (publicPreserved : ∀ id,
      L₂.symbolenv.public_symbol id = L₁.symbolenv.public_symbol id)
    (matchStates : L₁.State → L₂.State → Prop)
    (initialStates : ∀ state, L₁.initial_state state →
      ∃ target, L₂.initial_state target ∧ matchStates state target)
    (finalStates : ∀ state target result,
      matchStates state target → L₁.final_state state result →
      L₂.final_state target result)
    (simulation : ∀ state trace state', L₁.Step state trace state' →
      ∀ target, matchStates state target →
        (∃ target', L₂.Plus target trace target' ∧
          matchStates state' target') ∨
        (∃ target' n, L₂.Plus target trace target' ∧
          Smallstep.Eventually L₁.step L₁.final_state L₁.globalenv
            n state' (fun future => matchStates future target'))) :
    Smallstep.ForwardSimulation L₁ L₂ := by
  let Index := Nat × L₁.State
  let indexMeasure : Index → Nat := fun idx => idx.1
  let order : Index → Index → Prop := InvImage (fun x y : Nat => x < y)
    indexMeasure
  let indexedMatch : Index → L₁.State → L₂.State → Prop :=
    fun idx state target => idx.2 = state ∧
      Smallstep.Eventually L₁.step L₁.final_state L₁.globalenv idx.1 state
        (fun future => matchStates future target)
  apply Smallstep.ForwardSimulation.intro Index order indexedMatch
  constructor
  · exact InvImage.wf indexMeasure Nat.lt_wfRel.wf
  · intro state hinitial
    obtain ⟨target, htarget, hmatch⟩ := initialStates state hinitial
    exact ⟨(0, state), target, htarget, rfl,
      .now state _ hmatch⟩
  · intro idx state target result hindexed hfinal
    rcases idx with ⟨n, base⟩
    change base = state ∧
      Smallstep.Eventually L₁.step L₁.final_state L₁.globalenv n state
        (fun future => matchStates future target) at hindexed
    rcases hindexed with ⟨heq, hevent⟩
    subst base
    cases hevent with
    | now _ _ hmatch => exact finalStates state target result hmatch hfinal
    | later _ _ _ hnotFinal _ _ => exact (hnotFinal result hfinal).elim
  · intro state trace state' hstep idx target hindexed
    rcases idx with ⟨n₀, base⟩
    change base = state ∧
      Smallstep.Eventually L₁.step L₁.final_state L₁.globalenv n₀ state
        (fun future => matchStates future target) at hindexed
    rcases hindexed with ⟨heq, hevent⟩
    subst base
    cases hevent with
    | now _ _ hmatch =>
        cases simulation state trace state' hstep target hmatch with
        | inl hregular =>
            obtain ⟨target', hplus, hmatch'⟩ := hregular
            exact ⟨(0, state'), target', Or.inl hplus, rfl,
              .now state' _ hmatch'⟩
        | inr heventual =>
            obtain ⟨target', n, hplus, hevent⟩ := heventual
            exact ⟨(n, state'), target', Or.inl hplus, rfl, hevent⟩
    | later n _ _ _ hsilent hnext =>
        have htrace : trace = E0 := hsilent trace state' hstep
        have hevent' := hnext trace state' hstep
        subst trace
        refine ⟨(n, state'), target, Or.inr ⟨.refl target, ?_⟩,
          rfl, hevent'⟩
        exact Nat.lt_succ_self n
  · exact publicPreserved

section Simulation

variable [CompilerOptions] [ExternalCalls]
variable (prog tprog : RTL.program)
variable (TRANSF : match_prog prog tprog)
include TRANSF

omit TRANSF in
private theorem simulate_Inop
    (stack : List Stackframe) (f : RTL.Function) (sp : Val)
    (pc : node) (rs : regset) (m : Mem) (pc' : node) {state₂ : RTL.State}
    (hcode : PTree.get pc f.fn_code = some (.Inop pc'))
    (hmatch : match_states prog (.State stack f sp pc rs m)
      state₂) :
    ∃ state₂',
      RTL.Step (Genv.globalenv tprog) state₂ E0 state₂' ∧
      match_states prog (.State stack f sp pc' rs m) state₂' := by
  cases hmatch with
  | match_states_intro stack stack' sp pc rs rs' m m' f cu approx hlink
      hanalyze hsat hregs hext hstacks =>
      have htcode : PTree.get pc (transf_function' f cu approx).fn_code =
          some (.Inop pc') := by
        simpa [transf_instr] using
          (transf_instr_at (f := f) (cu := cu) (approx := approx) hcode)
      have hsatBefore : ∃ valu,
          numbering_holds valu (Genv.globalenv prog) sp rs m
            (CSE.transfer f (prog_defmap cu)
              (CSE.vanalyze (romem_for cu) f) pc (PMap.get pc approx)) := by
        simpa [CSE.transfer, hcode] using hsat
      have hsatNext : ∃ valu,
          numbering_holds valu (Genv.globalenv prog) sp rs m
            (PMap.get pc' approx) := by
        apply analysis_correct_1
          (hanalyze := by simpa [CSEproof.analyze] using hanalyze)
          hcode (by simp [successors_instr]) hsatBefore
      refine ⟨.State stack' (transf_function' f cu approx) sp pc' rs' m',
        .exec_Inop stack' (transf_function' f cu approx) sp pc rs' m' pc'
          htcode, ?_⟩
      exact .match_states_intro stack stack' sp pc' rs rs' m m' f cu
        approx hlink hanalyze hsatNext hregs hext hstacks

private theorem simulate_Iop
    (stack : List Stackframe) (f : RTL.Function) (sp : Val)
    (pc : node) (rs : regset) (m : Mem) (op : Operation)
    (args : List reg) (res : reg) (pc' : node) (value : Val)
    {state₂ : RTL.State}
    (hcode : PTree.get pc f.fn_code = some (.Iop op args res pc'))
    (heval : eval_operation (Genv.globalenv prog) sp op (rs ## args) m =
      some value)
    (hmatch : match_states prog (.State stack f sp pc rs m) state₂) :
    ∃ state₂', RTL.Step (Genv.globalenv tprog) state₂ E0 state₂' ∧
      match_states prog (.State stack f sp pc' (rs # res <- value) m)
        state₂' := by
  cases hmatch with
  | match_states_intro stack stack' sp pc rs rs' m m' f cu approx hlink
      hanalyze hsat hregs hext hstacks =>
      have hsatNext : ∃ valu,
          numbering_holds valu (Genv.globalenv prog) sp
            (rs # res <- value) m (PMap.get pc' approx) := by
        apply analysis_correct_1
          (hanalyze := by simpa [CSEproof.analyze] using hanalyze)
          hcode (by simp [successors_instr])
        obtain ⟨valu, hholds⟩ := hsat
        simpa [CSE.transfer, hcode] using add_op_holds hholds heval
      cases htrivial : is_trivial_op op with
      | true =>
          obtain ⟨value', heval', hvalue⟩ :=
            eval_operation_lessdef
              (regs_lessdef_regs rs rs' hregs args) hext heval
          have htargetEval : eval_operation (Genv.globalenv tprog) sp op
              (rs' ## args) m' = some value' := by
            rw [eval_operation_preserved (Genv.globalenv prog)
              (Genv.globalenv tprog)
              (symbols_preserved prog tprog TRANSF) sp op (rs' ## args) m']
            exact heval'
          have htcode :
              PTree.get pc (transf_function' f cu approx).fn_code =
                some (.Iop op args res pc') := by
            simpa [transf_instr, htrivial] using
              (transf_instr_at (f := f) (cu := cu) (approx := approx) hcode)
          refine ⟨.State stack' (transf_function' f cu approx) sp pc'
              (rs' # res <- value') m',
            .exec_Iop stack' (transf_function' f cu approx) sp pc rs' m'
              op args res pc' value' htcode htargetEval, ?_⟩
          exact .match_states_intro stack stack' sp pc'
            (rs # res <- value) (rs' # res <- value') m m' f cu approx
            hlink hanalyze hsatNext
            (set_reg_lessdef res value value' rs rs' hvalue hregs)
            hext hstacks
      | false =>
          cases hvalnums : valnum_regs (PMap.get pc approx) args with
          | mk n₁ values =>
              obtain ⟨valu₂, hholds₂, hvalues, hagree, hbound, hle⟩ :=
                valnum_regs_holds args (by exact hsat.choose_spec) hvalnums
              cases hfind : find_rhs n₁ (.Op op values) with
              | some r =>
                  obtain ⟨found, hfoundEval, hfoundLess⟩ :=
                    find_rhs_sound hfind hholds₂
                  cases hfoundEval with
                  | op_eval_to _ _ _ hfoundOp =>
                      have hsourceEval : eval_operation (Genv.globalenv prog)
                          sp op (values.map valu₂) m = some value := by
                        rw [← hvalues]
                        exact heval
                      have hfoundEq : found = value := by
                        exact Option.some.inj (hfoundOp.symm.trans hsourceEval)
                      subst found
                      have htcode : PTree.get pc
                          (transf_function' f cu approx).fn_code =
                          some (.Iop .Omove [r] res pc') := by
                        simpa [transf_instr, htrivial, hvalnums, hfind] using
                          (transf_instr_at (f := f) (cu := cu)
                            (approx := approx) hcode)
                      have htargetEval : eval_operation
                          (Genv.globalenv tprog) sp .Omove [rs' # r] m' =
                          some (rs' # r) := rfl
                      refine ⟨.State stack'
                          (transf_function' f cu approx) sp pc'
                          (rs' # res <- rs' # r) m',
                        .exec_Iop stack' (transf_function' f cu approx) sp pc
                          rs' m' .Omove [r] res pc' (rs' # r) htcode
                          htargetEval, ?_⟩
                      have hresult : Val.lessdef value (rs' # r) :=
                        Val.lessdef_trans value (rs # r) (rs' # r)
                          hfoundLess (hregs r)
                      exact .match_states_intro stack stack' sp pc'
                        (rs # res <- value) (rs' # res <- rs' # r) m m'
                        f cu approx hlink hanalyze hsatNext
                        (set_reg_lessdef res value (rs' # r) rs rs'
                          hresult hregs) hext hstacks
              | none =>
                  cases hreduce : reduce CombineOp.combine_op n₁ op args values with
                  | mk op' args' =>
                      obtain ⟨value₁, heval₁, hless₁⟩ :=
                        reduce_lessdef_sound CombineOp.combine_op
                          (fun op values => eval_operation
                            (Genv.globalenv prog) sp op values m)
                          (by
                            intro eqs valu op₀ vals op₁ vals₁ result hget
                              hcomb heval₀
                            exact CombineOpproof.combine_op_sound
                              (Genv.globalenv prog) sp m eqs valu hget op₀ vals
                              op₁ vals₁ result hcomb heval₀)
                          hholds₂ hreduce hvalues.symm heval
                      obtain ⟨value₂, heval₂, hless₂⟩ :=
                        eval_operation_lessdef
                          (regs_lessdef_regs rs rs' hregs args') hext heval₁
                      have htargetEval : eval_operation (Genv.globalenv tprog)
                          sp op' (rs' ## args') m' = some value₂ := by
                        rw [eval_operation_preserved (Genv.globalenv prog)
                          (Genv.globalenv tprog)
                          (symbols_preserved prog tprog TRANSF) sp op'
                          (rs' ## args') m']
                        exact heval₂
                      have htcode : PTree.get pc
                          (transf_function' f cu approx).fn_code =
                          some (.Iop op' args' res pc') := by
                        simpa [transf_instr, htrivial, hvalnums, hfind,
                          hreduce] using
                          (transf_instr_at (f := f) (cu := cu)
                            (approx := approx) hcode)
                      refine ⟨.State stack'
                          (transf_function' f cu approx) sp pc'
                          (rs' # res <- value₂) m',
                        .exec_Iop stack' (transf_function' f cu approx) sp pc
                          rs' m' op' args' res pc' value₂ htcode htargetEval,
                        ?_⟩
                      have hresult : Val.lessdef value value₂ :=
                        Val.lessdef_trans value value₁ value₂ hless₁ hless₂
                      exact .match_states_intro stack stack' sp pc'
                        (rs # res <- value) (rs' # res <- value₂) m m'
                        f cu approx hlink hanalyze hsatNext
                        (set_reg_lessdef res value value₂ rs rs' hresult hregs)
                        hext hstacks

private theorem simulate_Iload
    (stack : List Stackframe) (f : RTL.Function) (sp : Val)
    (pc : node) (rs : regset) (m : Mem) (chunk : MemoryChunk)
    (addr : Addressing) (args : List reg) (dst : reg) (pc' : node)
    (address value : Val) {state₂ : RTL.State}
    (hcode : PTree.get pc f.fn_code =
      some (.Iload chunk addr args dst pc'))
    (haddr : eval_addressing (Genv.globalenv prog) sp addr (rs ## args) =
      some address)
    (hload : Mem.loadv chunk m address = some value)
    (hmatch : match_states prog (.State stack f sp pc rs m) state₂)
    (hsound : sound_state prog (.State stack f sp pc rs m)) :
    ∃ state₂', RTL.Step (Genv.globalenv tprog) state₂ E0 state₂' ∧
      match_states prog (.State stack f sp pc' (rs # dst <- value) m)
        state₂' := by
  cases hmatch with
  | match_states_intro stack stack' sp pc rs rs' m m' f cu approx hlink
      hanalyze hsat hregs hext hstacks =>
      have hbase := sound_state_inv prog
        (.State stack f sp pc rs m) cu hsound hlink
      cases hbase with
      | sound_regular_state stack f stackBlock pc rs m ae am bc hsoundStack
          hva henv hrom hmem hgenv hstack =>
          cases address with
          | Vundef => simp [Mem.loadv] at hload
          | Vint i => simp [Mem.loadv] at hload
          | Vlong i => simp [Mem.loadv] at hload
          | Vfloat x => simp [Mem.loadv] at hload
          | Vsingle x => simp [Mem.loadv] at hload
          | Vptr block ofs =>
              obtain ⟨bc', hpmatch, hgenv', hstack'⟩ :=
                aaddressing_sound cu prog stack f stackBlock pc rs m addr args
                  block ofs hsound hlink haddr
              have hsatNext : ∃ valu,
                  numbering_holds valu (Genv.globalenv prog)
                    (.Vptr stackBlock POfs.zero) (rs # dst <- value) m
                    (PMap.get pc' approx) := by
                apply analysis_correct_1
                  (hanalyze := by simpa [CSEproof.analyze] using hanalyze)
                  hcode (by simp [successors_instr])
                obtain ⟨valu, hholds⟩ := hsat
                simpa [CSE.transfer, hcode, CSE.vanalyze] using
                  add_load_holds hholds haddr hload hpmatch hgenv' hstack'
              cases hvalnums : valnum_regs (PMap.get pc approx) args with
              | mk n₁ values =>
                  obtain ⟨valu₂, hholds₂, hvalues, hagree, hbound, hle⟩ :=
                    valnum_regs_holds args hsat.choose_spec hvalnums
                  cases hfind : find_rhs n₁
                      (.Load chunk addr values .Ptop) with
                  | some r =>
                      obtain ⟨found, hfoundEval, hfoundLess⟩ :=
                        find_rhs_sound hfind hholds₂
                      cases hfoundEval with
                      | load_eval_to _ _ _ foundAddr _ _ hfoundAddr
                          hfoundLoad =>
                          have haddrEq : foundAddr = .Vptr block ofs := by
                            have : some foundAddr = some (.Vptr block ofs) := by
                              rw [← hfoundAddr, ← haddr]
                              exact congrArg
                                (fun values => eval_addressing
                                  (Genv.globalenv prog)
                                  (.Vptr stackBlock POfs.zero) addr values)
                                hvalues.symm
                            exact Option.some.inj this
                          subst foundAddr
                          have hfoundEq : found = value :=
                            Option.some.inj (hfoundLoad.symm.trans hload)
                          subst found
                          have htcode : PTree.get pc
                              (transf_function' f cu approx).fn_code =
                              some (.Iop .Omove [r] dst pc') := by
                            simpa [transf_instr, hvalnums, hfind] using
                              (transf_instr_at (f := f) (cu := cu)
                                (approx := approx) hcode)
                          have htargetEval : eval_operation
                              (Genv.globalenv tprog)
                              (.Vptr stackBlock POfs.zero) .Omove [rs' # r] m' =
                              some (rs' # r) := rfl
                          refine ⟨.State stack'
                              (transf_function' f cu approx)
                              (.Vptr stackBlock POfs.zero) pc'
                              (rs' # dst <- rs' # r) m',
                            .exec_Iop stack' (transf_function' f cu approx)
                              (.Vptr stackBlock POfs.zero) pc rs' m'
                              .Omove [r] dst pc' (rs' # r) htcode htargetEval,
                            ?_⟩
                          have hresult : Val.lessdef value (rs' # r) :=
                            Val.lessdef_trans value (rs # r) (rs' # r)
                              hfoundLess (hregs r)
                          exact .match_states_intro stack stack'
                            (.Vptr stackBlock POfs.zero) pc'
                            (rs # dst <- value) (rs' # dst <- rs' # r) m m'
                            f cu approx hlink hanalyze hsatNext
                            (set_reg_lessdef dst value (rs' # r) rs rs'
                              hresult hregs) hext hstacks
                  | none =>
                      cases hreduce : reduce CombineOp.combine_addr n₁ addr
                          args values with
                      | mk addr' args' =>
                          have haddrReduced : eval_addressing
                              (Genv.globalenv prog) (.Vptr stackBlock POfs.zero)
                              addr' (rs ## args') = some (.Vptr block ofs) := by
                            apply reduce_sound CombineOp.combine_addr
                              (fun addr values => eval_addressing
                                (Genv.globalenv prog)
                                (.Vptr stackBlock POfs.zero) addr values)
                              (by
                                intro eqs valu addr₀ vals addr₁ vals₁ hget hcomb
                                exact CombineOpproof.combine_addr_sound
                                  (Genv.globalenv prog)
                                  (.Vptr stackBlock POfs.zero) m eqs valu hget
                                  addr₀ vals addr₁ vals₁ hcomb)
                              hholds₂ hreduce hvalues.symm haddr
                          obtain ⟨address', haddr', haddress⟩ :=
                            eval_addressing_lessdef
                              (regs_lessdef_regs rs rs' hregs args') haddrReduced
                          have htargetAddr : eval_addressing
                              (Genv.globalenv tprog)
                              (.Vptr stackBlock POfs.zero) addr' (rs' ## args') =
                              some address' := by
                            rw [eval_addressing_preserved (Genv.globalenv prog)
                              (Genv.globalenv tprog)
                              (symbols_preserved prog tprog TRANSF)
                              (.Vptr stackBlock POfs.zero) addr' (rs' ## args')]
                            exact haddr'
                          obtain ⟨value', hload', hvalue⟩ :=
                            Mem.loadv_extends hext hload haddress
                          have htcode : PTree.get pc
                              (transf_function' f cu approx).fn_code =
                              some (.Iload chunk addr' args' dst pc') := by
                            simpa [transf_instr, hvalnums, hfind, hreduce] using
                              (transf_instr_at (f := f) (cu := cu)
                                (approx := approx) hcode)
                          refine ⟨.State stack'
                              (transf_function' f cu approx)
                              (.Vptr stackBlock POfs.zero) pc'
                              (rs' # dst <- value') m',
                            .exec_Iload stack' (transf_function' f cu approx)
                              (.Vptr stackBlock POfs.zero) pc rs' m' chunk addr'
                              args' dst pc' address' value' htcode htargetAddr
                              hload', ?_⟩
                          exact .match_states_intro stack stack'
                            (.Vptr stackBlock POfs.zero) pc'
                            (rs # dst <- value) (rs' # dst <- value') m m'
                            f cu approx hlink hanalyze hsatNext
                            (set_reg_lessdef dst value value' rs rs' hvalue hregs)
                            hext hstacks

private theorem simulate_Istore
    (stack : List Stackframe) (f : RTL.Function) (sp : Val)
    (pc : node) (rs : regset) (m : Mem) (chunk : MemoryChunk)
    (addr : Addressing) (args : List reg) (src : reg) (pc' : node)
    (address : Val) (m₁ : Mem) {state₂ : RTL.State}
    (hcode : PTree.get pc f.fn_code =
      some (.Istore chunk addr args src pc'))
    (haddr : eval_addressing (Genv.globalenv prog) sp addr (rs ## args) =
      some address)
    (hstore : Mem.storev chunk m address (rs # src) = some m₁)
    (hmatch : match_states prog (.State stack f sp pc rs m) state₂)
    (hsound : sound_state prog (.State stack f sp pc rs m)) :
    ∃ state₂', RTL.Step (Genv.globalenv tprog) state₂ E0 state₂' ∧
      match_states prog (.State stack f sp pc' rs m₁) state₂' := by
  cases hmatch with
  | match_states_intro stack stack' sp pc rs rs' m m' f cu approx hlink
      hanalyze hsat hregs hext hstacks =>
      have hbase := sound_state_inv prog
        (.State stack f sp pc rs m) cu hsound hlink
      cases hbase with
      | sound_regular_state stack f stackBlock pc rs m ae am bc hsoundStack
          hva henv hrom hmem hgenv hstack =>
          cases hvalnums : valnum_regs (PMap.get pc approx) args with
          | mk n₁ values =>
              obtain ⟨valu₂, hholds₂, hvalues, hagree, hbound, hle⟩ :=
                valnum_regs_holds args hsat.choose_spec hvalnums
              cases hreduce : reduce CombineOp.combine_addr n₁ addr args values with
              | mk addr' args' =>
                  have haddrReduced : eval_addressing (Genv.globalenv prog)
                      (.Vptr stackBlock POfs.zero) addr' (rs ## args') =
                      some address := by
                    apply reduce_sound CombineOp.combine_addr
                      (fun addr values => eval_addressing (Genv.globalenv prog)
                        (.Vptr stackBlock POfs.zero) addr values)
                      (by
                        intro eqs valu addr₀ vals addr₁ vals₁ hget hcomb
                        exact CombineOpproof.combine_addr_sound
                          (Genv.globalenv prog) (.Vptr stackBlock POfs.zero) m
                          eqs valu hget addr₀ vals addr₁ vals₁ hcomb)
                      hholds₂ hreduce hvalues.symm haddr
                  obtain ⟨address', haddr', haddress⟩ :=
                    eval_addressing_lessdef
                      (regs_lessdef_regs rs rs' hregs args') haddrReduced
                  have htargetAddr : eval_addressing (Genv.globalenv tprog)
                      (.Vptr stackBlock POfs.zero) addr' (rs' ## args') =
                      some address' := by
                    rw [eval_addressing_preserved (Genv.globalenv prog)
                      (Genv.globalenv tprog) (symbols_preserved prog tprog TRANSF)
                      (.Vptr stackBlock POfs.zero) addr' (rs' ## args')]
                    exact haddr'
                  obtain ⟨m₂, hstore₂, hext₂⟩ :=
                    Mem.storev_extends hext hstore haddress (hregs src)
                  have htcode : PTree.get pc
                      (transf_function' f cu approx).fn_code =
                      some (.Istore chunk addr' args' src pc') := by
                    simpa [transf_instr, hvalnums, hreduce] using
                      (transf_instr_at (f := f) (cu := cu) (approx := approx)
                        hcode)
                  have hsatNext : ∃ valu,
                      numbering_holds valu (Genv.globalenv prog)
                        (.Vptr stackBlock POfs.zero) rs m₁
                        (PMap.get pc' approx) := by
                    apply analysis_correct_1
                      (hanalyze := by simpa [CSEproof.analyze] using hanalyze)
                      hcode (by simp [successors_instr])
                    obtain ⟨valu, hholds⟩ := hsat
                    have hkilled := kill_loads_after_store_holds hholds haddr
                      hstore hgenv hstack henv hva
                    simpa [CSE.transfer, hcode, CSE.vanalyze] using
                      add_store_result_hold hkilled haddr hstore hgenv hstack
                        henv hva
                  refine ⟨.State stack' (transf_function' f cu approx)
                      (.Vptr stackBlock POfs.zero) pc' rs' m₂,
                    .exec_Istore stack' (transf_function' f cu approx)
                      (.Vptr stackBlock POfs.zero) pc rs' m' chunk addr' args'
                      src pc' address' m₂ htcode htargetAddr hstore₂, ?_⟩
                  exact .match_states_intro stack stack'
                    (.Vptr stackBlock POfs.zero) pc' rs rs' m₁ m₂ f cu approx
                    hlink hanalyze hsatNext hregs hext₂ hstacks

private theorem simulate_Icall
    (stack : List Stackframe) (f : RTL.Function) (sp : Val)
    (pc : node) (rs : regset) (m : Mem) (sig : Signature)
    (ros : Sum reg Ident) (args : List reg) (res : reg) (pc' : node)
    (fd : RTL.fundef) {state₂ : RTL.State}
    (hcode : PTree.get pc f.fn_code =
      some (.Icall sig ros args res pc'))
    (hfind : find_function (Genv.globalenv prog) ros rs = some fd)
    (hsig : RTL.funsig fd = sig)
    (hmatch : match_states prog (.State stack f sp pc rs m) state₂) :
    (∃ state₂', RTL.Step (Genv.globalenv tprog) state₂ E0 state₂' ∧
      match_states prog
        (.Callstate (.Stackframe res f sp pc' rs :: stack)
          fd (rs ## args) m) state₂') ∨
    (∃ state₂' n, Smallstep.Plus RTL.Step (Genv.globalenv tprog)
      state₂ E0 state₂' ∧
      eventually prog n
        (.Callstate (.Stackframe res f sp pc' rs :: stack)
          fd (rs ## args) m)
        (fun state₃ => match_states prog state₃ state₂')) := by
  cases hmatch with
  | match_states_intro stack stack' sp pc rs rs' m m' f cu approx hlink
      hanalyze hsat hregs hext hstacks =>
      obtain ⟨cu', tfd, hfind', htransf, hlink'⟩ :=
        find_function_translated prog tprog TRANSF hfind hregs
      obtain ⟨valu, hholds⟩ := hsat
      cases hknown : RTL.is_known_runtime_function (prog_defmap cu) ros with
      | none =>
          have htcode : PTree.get pc
              (transf_function' f cu approx).fn_code =
              some (.Icall sig ros args res pc') := by
            simpa [transf_instr, hknown] using
              (transf_instr_at (f := f) (cu := cu) (approx := approx) hcode)
          have hsatFrame : ∀ v mem, ∃ valu,
              numbering_holds valu (Genv.globalenv prog) sp
                (rs # res <- v) mem (PMap.get pc' approx) := by
            intro v mem
            apply analysis_correct_1
              (hanalyze := by simpa [CSEproof.analyze] using hanalyze)
              hcode (by simp [successors_instr])
            simpa [CSE.transfer, hcode, hknown] using
              (⟨fun _ => Val.Vundef,
                empty_numbering_holds (fun _ => Val.Vundef)
                  (Genv.globalenv prog) sp (rs # res <- v) mem⟩)
          exact Or.inl ⟨.Callstate
              (.Stackframe res (transf_function' f cu approx) sp pc' rs' ::
                stack') tfd (rs' ## args) m',
            .exec_Icall stack' (transf_function' f cu approx) sp pc rs' m'
              sig ros args res pc' tfd htcode hfind'
              ((sig_preserved htransf).trans hsig),
            .match_states_call
              (.Stackframe res f sp pc' rs :: stack)
              (.Stackframe res (transf_function' f cu approx) sp pc' rs' ::
                stack') fd tfd (rs ## args) (rs' ## args) m m' cu'
              hlink'
              (.match_stackframes_cons res sp pc' rs f stack stack' rs' cu
                approx hlink hanalyze hsatFrame hregs hstacks)
              htransf (regs_lessdef_regs rs rs' hregs args) hext⟩
      | some bf =>
          obtain ⟨name, runtimeSig, hfd, hlookup⟩ :=
            RTL.is_known_runtime_function_sound cu prog ros bf rs fd
              hknown hlink hfind
          subst fd
          simp only [CSE.transf_fundef, transf_partial_fundef] at htransf
          cases htransf
          cases hvalnums : valnum_builtin_args (PMap.get pc approx)
              (args.map .BA) with
          | mk n₁ args' =>
              cases hcached : find_rhs n₁ (.Builtin bf args') with
              | some r =>
                  obtain ⟨valu₁, hholds₁, hargs₁, hagree, hbound, hle⟩ :=
                    valnum_builtin_args_holds
                      (eval_builtin_args_trivial (Genv.globalenv prog) sp rs m
                        args)
                      hholds hvalnums
                  obtain ⟨found, hfound, hfoundLess⟩ :=
                    find_rhs_sound hcached hholds₁
                  cases hfound with
                  | builtin_eval_to bf' bargs values result hargsFound
                      hsemFound =>
                      have hvalues : values = rs ## args :=
                        eval_builtin_args_determ hargs₁ hargsFound
                      subst values
                      have htcode : PTree.get pc
                          (transf_function' f cu approx).fn_code =
                          some (.Iop .Omove [r] res pc') := by
                        simpa [transf_instr, hknown, hvalnums, hcached] using
                          (transf_instr_at (f := f) (cu := cu)
                            (approx := approx) hcode)
                      have hsatNext : ∃ valu,
                          numbering_holds valu (Genv.globalenv prog) sp
                            (rs # res <- found) m
                            (PMap.get pc' approx) := by
                        apply analysis_correct_1
                          (hanalyze := by
                            simpa [CSEproof.analyze] using hanalyze)
                          hcode (by simp [successors_instr])
                        simpa [CSE.transfer, hcode, hknown, regmap_setres] using
                          add_builtin_holds (res := .BR res)
                            (kill_cheap_computations_hold hholds)
                            (eval_builtin_args_trivial
                              (Genv.globalenv prog) sp rs m args)
                            hsemFound
                      have hplus : Smallstep.Plus RTL.Step
                          (Genv.globalenv tprog)
                          (.State stack' (transf_function' f cu approx) sp pc
                            rs' m') E0
                          (.State stack' (transf_function' f cu approx) sp pc'
                            (rs' # res <- rs' # r) m') := by
                        apply Smallstep.plus_one
                        exact .exec_Iop stack' (transf_function' f cu approx)
                          sp pc rs' m' .Omove [r] res pc' (rs' # r) htcode rfl
                      refine Or.inr ⟨.State stack'
                          (transf_function' f cu approx) sp pc'
                          (rs' # res <- rs' # r) m', 2, hplus, ?_⟩
                      apply runtime_eventually prog bf name runtimeSig hlookup
                        stack f sp pc' rs res args m
                      intro value hsem
                      have hresult : value = found := by
                        exact Option.some.inj (hsem.symm.trans hsemFound)
                      subst value
                      exact .match_states_intro stack stack' sp pc'
                        (rs # res <- found) (rs' # res <- rs' # r) m m'
                        f cu approx hlink hanalyze hsatNext
                        (set_reg_lessdef res found (rs' # r) rs rs'
                          (Val.lessdef_trans found (rs # r) (rs' # r)
                            hfoundLess (hregs r)) hregs)
                        hext hstacks
              | none =>
                  cases hsem : builtin_function_sem bf (rs ## args) with
                  | some result =>
                      obtain ⟨result', hsem', hresult⟩ :=
                        builtin_function_sem_lessdef bf (rs ## args) result
                          (rs' ## args) hsem
                          (regs_lessdef_regs rs rs' hregs args)
                      have htcode : PTree.get pc
                          (transf_function' f cu approx).fn_code =
                          some (.Icall sig ros args res pc') := by
                        simpa [transf_instr, hknown, hvalnums, hcached] using
                          (transf_instr_at (f := f) (cu := cu)
                            (approx := approx) hcode)
                      have hsatNext : ∃ valu,
                          numbering_holds valu (Genv.globalenv prog) sp
                            (rs # res <- result) m
                            (PMap.get pc' approx) := by
                        apply analysis_correct_1
                          (hanalyze := by
                            simpa [CSEproof.analyze] using hanalyze)
                          hcode (by simp [successors_instr])
                        simpa [CSE.transfer, hcode, hknown, regmap_setres] using
                          add_builtin_holds (res := .BR res)
                            (kill_cheap_computations_hold hholds)
                            (eval_builtin_args_trivial
                              (Genv.globalenv prog) sp rs m args)
                            hsem
                      have hextcall : external_call
                          (.EF_runtime name runtimeSig)
                          (Genv.to_senv (Genv.globalenv tprog))
                          (rs' ## args) m' E0 result' m' := by
                        change builtin_or_external_sem name runtimeSig
                          (Genv.to_senv (Genv.globalenv tprog))
                          (rs' ## args) m' E0 result' m'
                        simp only [builtin_or_external_sem, hlookup]
                        exact .intro _ _ _ hsem'
                      have hplus : Smallstep.Plus RTL.Step
                          (Genv.globalenv tprog)
                          (.State stack' (transf_function' f cu approx) sp pc
                            rs' m') E0
                          (.State stack' (transf_function' f cu approx) sp pc'
                            (rs' # res <- result') m') := by
                        apply Smallstep.plus_three
                        · exact .exec_Icall stack'
                            (transf_function' f cu approx) sp pc rs' m' sig
                            ros args res pc' (.External
                              (.EF_runtime name runtimeSig)) htcode hfind'
                            hsig
                        · exact .exec_function_external
                            (.Stackframe res (transf_function' f cu approx) sp
                              pc' rs' :: stack')
                            (.EF_runtime name runtimeSig) (rs' ## args)
                            result' E0 m' m' hextcall
                        · exact .exec_return res
                            (transf_function' f cu approx) sp pc' rs' stack'
                            result' m'
                        · rfl
                      refine Or.inr ⟨.State stack'
                          (transf_function' f cu approx) sp pc'
                          (rs' # res <- result') m', 2, hplus, ?_⟩
                      apply runtime_eventually prog bf name runtimeSig hlookup
                        stack f sp pc' rs res args m
                      intro value hvalue
                      have hvalueEq : value = result :=
                        Option.some.inj (hvalue.symm.trans hsem)
                      subst value
                      exact .match_states_intro stack stack' sp pc'
                        (rs # res <- result) (rs' # res <- result') m m'
                        f cu approx hlink hanalyze hsatNext
                        (set_reg_lessdef res result result' rs rs' hresult hregs)
                        hext hstacks
                  | none =>
                      have htcode : PTree.get pc
                          (transf_function' f cu approx).fn_code =
                          some (.Icall sig ros args res pc') := by
                        simpa [transf_instr, hknown, hvalnums, hcached] using
                          (transf_instr_at (f := f) (cu := cu)
                            (approx := approx) hcode)
                      refine Or.inr ⟨.Callstate
                          (.Stackframe res (transf_function' f cu approx) sp
                            pc' rs' :: stack')
                          (.External (.EF_runtime name runtimeSig))
                          (rs' ## args) m', 1, ?_, ?_⟩
                      · apply Smallstep.plus_one
                        exact .exec_Icall stack'
                          (transf_function' f cu approx) sp pc rs' m' sig ros
                          args res pc' (.External
                            (.EF_runtime name runtimeSig)) htcode hfind' hsig
                      · apply Smallstep.Eventually.later 0
                        · intro final hfinal
                          cases hfinal
                        · intro trace state hstep
                          cases hstep
                          rename_i hextRuntime
                          change builtin_or_external_sem name runtimeSig
                            (Genv.to_senv (Genv.globalenv prog))
                            (rs ## args) m trace _ _ at hextRuntime
                          simp only [builtin_or_external_sem, hlookup] at hextRuntime
                          cases hextRuntime
                          rename_i value hvalue
                          exfalso
                          simp [hsem] at hvalue
                        · intro trace state hstep
                          cases hstep
                          rename_i hextRuntime
                          change builtin_or_external_sem name runtimeSig
                            (Genv.to_senv (Genv.globalenv prog))
                            (rs ## args) m trace _ _ at hextRuntime
                          simp only [builtin_or_external_sem, hlookup] at hextRuntime
                          cases hextRuntime
                          rename_i value hvalue
                          exfalso
                          simp [hsem] at hvalue

private theorem simulate_Ibuiltin
    (stack : List Stackframe) (f : RTL.Function) (sp : Val)
    (pc : node) (rs : regset) (m : Mem) (ef : ExternalFunction)
    (args : List (BuiltinArg reg)) (res : BuiltinRes reg) (pc' : node)
    (vargs : List Val) (trace : Trace) (value : Val) (m₁ : Mem)
    {state₂ : RTL.State}
    (hcode : PTree.get pc f.fn_code = some (.Ibuiltin ef args res pc'))
    (hargs : EvalBuiltinArgs (Genv.to_senv (Genv.globalenv prog))
      (fun r => rs # r) sp m args vargs)
    (hcall : external_call ef (Genv.to_senv (Genv.globalenv prog))
      vargs m trace value m₁)
    (hmatch : match_states prog (.State stack f sp pc rs m) state₂)
    (hsound : sound_state prog (.State stack f sp pc rs m)) :
    ∃ state₂', RTL.Step (Genv.globalenv tprog) state₂ trace state₂' ∧
      match_states prog
        (.State stack f sp pc' (regmap_setres res value rs) m₁) state₂' := by
  cases hmatch with
  | match_states_intro stack stack' sp pc rs rs' m m' f cu approx hlink
      hanalyze hsat hregs hext hstacks =>
      have hbase := sound_state_inv prog
        (.State stack f sp pc rs m) cu hsound hlink
      cases hbase with
      | sound_regular_state stack f stackBlock pc rs m ae am bc hsoundStack
          hva henv hrom hmem hgenv hstack =>
          obtain ⟨vargs', hargs', hargsLess⟩ :=
            eval_builtin_args_lessdef hregs hext hargs
          obtain ⟨value', m₂, hcall', hvalue, hext', hunchanged⟩ :=
            external_call_mem_extends ef
              (Genv.to_senv (Genv.globalenv prog)) vargs m trace value m₁
              m' vargs' hcall hext hargsLess
          have htargetArgs : EvalBuiltinArgs
              (Genv.to_senv (Genv.globalenv tprog)) (fun r => rs' # r)
              (.Vptr stackBlock POfs.zero) m' args vargs' :=
            eval_builtin_args_preserved
              (symbols_preserved prog tprog TRANSF) hargs'
          have htargetCall : external_call ef
              (Genv.to_senv (Genv.globalenv tprog)) vargs' m' trace value'
                m₂ :=
            external_call_symbols_preserved ef _ _ _ _ _ _ _
              (senv_preserved prog tprog TRANSF) hcall'
          have hsatNext : ∃ valu,
              numbering_holds valu (Genv.globalenv prog)
                (.Vptr stackBlock POfs.zero)
                (regmap_setres res value rs) m₁ (PMap.get pc' approx) := by
            apply analysis_correct_1
              (hanalyze := by simpa [CSEproof.analyze] using hanalyze)
              hcode (by simp [successors_instr])
            obtain ⟨valu, hholds⟩ := hsat
            simpa [CSE.vanalyze] using
              (transfer_builtin_holds hcode hargs hcall hholds hva henv hrom
                hmem hgenv hstack)
          have hsourceCode :=
            transf_instr_at (f := f) (cu := cu) (approx := approx) hcode
          have hdefault
              (htcode : PTree.get pc (transf_function' f cu approx).fn_code =
                some (.Ibuiltin ef args res pc')) :
              ∃ state₂', RTL.Step (Genv.globalenv tprog)
                  (.State stack' (transf_function' f cu approx)
                    (.Vptr stackBlock POfs.zero) pc rs' m') trace state₂' ∧
                match_states prog
                  (.State stack f (.Vptr stackBlock POfs.zero) pc'
                    (regmap_setres res value rs) m₁) state₂' := by
            refine ⟨.State stack' (transf_function' f cu approx)
                (.Vptr stackBlock POfs.zero) pc'
                (regmap_setres res value' rs') m₂,
              .exec_Ibuiltin stack' (transf_function' f cu approx)
                (.Vptr stackBlock POfs.zero) pc rs' m' ef args res pc'
                vargs' trace value' m₂ htcode htargetArgs htargetCall, ?_⟩
            exact .match_states_intro stack stack'
              (.Vptr stackBlock POfs.zero) pc'
              (regmap_setres res value rs) (regmap_setres res value' rs')
              m₁ m₂ f cu approx hlink hanalyze hsatNext
              (set_res_lessdef res value value' rs rs' hvalue hregs)
              hext' hstacks
          cases ef <;> try
            exact hdefault (by simpa [transf_instr] using hsourceCode)
          case EF_builtin name sig =>
            cases res <;> try
              exact hdefault (by simpa [transf_instr] using hsourceCode)
            case BR dst =>
              cases hlookup : lookup_builtin_function name sig with
              | none =>
                  exact hdefault (by
                    simpa [transf_instr, hlookup] using hsourceCode)
              | some bf =>
                  cases hvalnums : valnum_builtin_args
                      (PMap.get pc approx) args with
                  | mk n₁ args' =>
                      cases hfind : find_rhs n₁ (.Builtin bf args') with
                      | none =>
                          exact hdefault (by
                            simpa [transf_instr, hlookup, hvalnums, hfind]
                              using hsourceCode)
                      | some foundReg =>
                          obtain ⟨valu, hholds⟩ := hsat
                          obtain ⟨valu', hholds', hargsFound, hagree,
                              hbound, hle⟩ :=
                            valnum_builtin_args_holds hargs hholds hvalnums
                          obtain ⟨found, hfoundEval, hfoundLess⟩ :=
                            find_rhs_sound hfind hholds'
                          cases hfoundEval with
                          | builtin_eval_to _ _ foundArgs _ hfoundArgs
                              hfoundSem =>
                              have hargsEq : foundArgs = vargs :=
                                eval_builtin_args_determ hargsFound hfoundArgs
                              subst foundArgs
                              change builtin_or_external_sem name sig
                                (Genv.to_senv (Genv.globalenv prog)) vargs m
                                  trace value m₁ at hcall
                              simp only [builtin_or_external_sem, hlookup]
                                at hcall
                              cases hcall
                              rename_i hsourceSem
                              have hfoundEq : found = value := by
                                exact Option.some.inj
                                  (hfoundSem.symm.trans hsourceSem)
                              subst found
                              have htcode : PTree.get pc
                                  (transf_function' f cu approx).fn_code =
                                  some (.Iop .Omove [foundReg] dst pc') := by
                                simpa [transf_instr, hlookup, hvalnums, hfind]
                                  using hsourceCode
                              have htargetEval : eval_operation
                                  (Genv.globalenv tprog)
                                  (.Vptr stackBlock POfs.zero) .Omove
                                  [rs' # foundReg] m' = some (rs' # foundReg) :=
                                rfl
                              refine ⟨.State stack'
                                  (transf_function' f cu approx)
                                  (.Vptr stackBlock POfs.zero) pc'
                                  (rs' # dst <- rs' # foundReg) m',
                                .exec_Iop stack'
                                  (transf_function' f cu approx)
                                  (.Vptr stackBlock POfs.zero) pc rs' m'
                                  .Omove [foundReg] dst pc' (rs' # foundReg)
                                  htcode htargetEval, ?_⟩
                              have hresult : Val.lessdef value
                                  (rs' # foundReg) :=
                                Val.lessdef_trans value (rs # foundReg)
                                  (rs' # foundReg) hfoundLess
                                  (hregs foundReg)
                              simpa [regmap_setres] using
                                (match_states.match_states_intro stack stack'
                                  (.Vptr stackBlock POfs.zero) pc'
                                  (rs # dst <- value)
                                  (rs' # dst <- rs' # foundReg) m m' f cu
                                  approx hlink hanalyze hsatNext
                                  (set_reg_lessdef dst value
                                    (rs' # foundReg) rs rs' hresult hregs)
                                  hext hstacks)

private theorem simulate_Itailcall
    (stack : List Stackframe) (f : RTL.Function) (stackBlock : Block)
    (pc : node) (rs : regset) (m : Mem) (sig : Signature)
    (ros : Sum reg Ident) (args : List reg) (fd : RTL.fundef) (m₁ : Mem)
    {state₂ : RTL.State}
    (hcode : PTree.get pc f.fn_code = some (.Itailcall sig ros args))
    (hfind : find_function (Genv.globalenv prog) ros rs = some fd)
    (hsig : RTL.funsig fd = sig)
    (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m₁)
    (hmatch : match_states prog
      (.State stack f (.Vptr stackBlock POfs.zero) pc rs m) state₂) :
    ∃ state₂', RTL.Step (Genv.globalenv tprog) state₂ E0 state₂' ∧
      match_states prog (.Callstate stack fd (rs ## args) m₁) state₂' := by
  cases hmatch with
  | match_states_intro stack stack' sp pc rs rs' m m' f cu approx hlink
      hanalyze hsat hregs hext hstacks =>
      obtain ⟨cu', tfd, hfind', htransf, hlink'⟩ :=
        find_function_translated prog tprog TRANSF hfind hregs
      obtain ⟨m₂, hfree', hext'⟩ := Mem.free_parallel_extends hext hfree
      have htcode : PTree.get pc (transf_function' f cu approx).fn_code =
          some (.Itailcall sig ros args) := by
        simpa [transf_instr] using
          (transf_instr_at (f := f) (cu := cu) (approx := approx) hcode)
      refine ⟨.Callstate stack' tfd (rs' ## args) m₂,
        .exec_Itailcall stack' (transf_function' f cu approx) stackBlock pc rs'
          m' sig ros args tfd m₂ htcode hfind'
          ((sig_preserved htransf).trans hsig) hfree', ?_⟩
      exact .match_states_call stack stack' fd tfd (rs ## args)
        (rs' ## args) m₁ m₂ cu' hlink' hstacks htransf
        (regs_lessdef_regs rs rs' hregs args) hext'

omit TRANSF in
private theorem simulate_Ijumptable
    (stack : List Stackframe) (f : RTL.Function) (sp : Val)
    (pc : node) (rs : regset) (m : Mem) (arg : reg)
    (table : List node) (index : Int32) (pc' : node) {state₂ : RTL.State}
    (hcode : PTree.get pc f.fn_code = some (.Ijumptable arg table))
    (harg : rs # arg = .Vint index)
    (hnth : list_nth_z table (I32.unsigned index) = some pc')
    (hmatch : match_states prog (.State stack f sp pc rs m) state₂) :
    ∃ state₂', RTL.Step (Genv.globalenv tprog) state₂ E0 state₂' ∧
      match_states prog (.State stack f sp pc' rs m) state₂' := by
  cases hmatch with
  | match_states_intro stack stack' sp pc rs rs' m m' f cu approx hlink
      hanalyze hsat hregs hext hstacks =>
      have htargetArg : rs' # arg = .Vint index := by
        rw [lessdef_eq_of_ne_undef (by
          intro hundef
          rw [harg] at hundef
          contradiction) (hregs arg)]
        exact harg
      have htcode : PTree.get pc (transf_function' f cu approx).fn_code =
          some (.Ijumptable arg table) := by
        simpa [transf_instr] using
          (transf_instr_at (f := f) (cu := cu) (approx := approx) hcode)
      have hsatNext : ∃ valu,
          numbering_holds valu (Genv.globalenv prog) sp rs m
            (PMap.get pc' approx) := by
        apply analysis_correct_1
          (hanalyze := by simpa [CSEproof.analyze] using hanalyze)
          hcode (by
            simp only [successors_instr]
            exact list_nth_z_in hnth)
        simpa [CSE.transfer, hcode] using hsat
      refine ⟨.State stack' (transf_function' f cu approx) sp pc' rs' m',
        .exec_Ijumptable stack' (transf_function' f cu approx) sp pc rs' m'
          arg table index pc' htcode htargetArg hnth, ?_⟩
      exact .match_states_intro stack stack' sp pc' rs rs' m m' f cu approx
        hlink hanalyze hsatNext hregs hext hstacks

omit TRANSF in
private theorem simulate_Ireturn
    (stack : List Stackframe) (f : RTL.Function) (stackBlock : Block)
    (pc : node) (rs : regset) (m : Mem) (result : Option reg) (m₁ : Mem)
    {state₂ : RTL.State}
    (hcode : PTree.get pc f.fn_code = some (.Ireturn result))
    (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m₁)
    (hmatch : match_states prog
      (.State stack f (.Vptr stackBlock POfs.zero) pc rs m) state₂) :
    ∃ state₂', RTL.Step (Genv.globalenv tprog) state₂ E0 state₂' ∧
      match_states prog
        (.Returnstate stack (regmap_optget result .Vundef rs) m₁) state₂' := by
  cases hmatch with
  | match_states_intro stack stack' sp pc rs rs' m m' f cu approx hlink
      hanalyze hsat hregs hext hstacks =>
      obtain ⟨m₂, hfree', hext'⟩ := Mem.free_parallel_extends hext hfree
      have htcode : PTree.get pc (transf_function' f cu approx).fn_code =
          some (.Ireturn result) := by
        simpa [transf_instr] using
          (transf_instr_at (f := f) (cu := cu) (approx := approx) hcode)
      have hresult : Val.lessdef (regmap_optget result .Vundef rs)
          (regmap_optget result .Vundef rs') := by
        cases result with
        | none => exact .lessdef_undef _
        | some r => exact hregs r
      refine ⟨.Returnstate stack' (regmap_optget result .Vundef rs') m₂,
        .exec_Ireturn stack' (transf_function' f cu approx) stackBlock pc rs'
          m' result m₂ htcode (by simpa [transf_function'] using hfree'), ?_⟩
      exact .match_states_return stack stack'
        (regmap_optget result .Vundef rs)
        (regmap_optget result .Vundef rs') m₁ m₂ hstacks hresult hext'

omit TRANSF in
private theorem simulate_Icond
    (stack : List Stackframe) (f : RTL.Function) (sp : Val)
    (pc : node) (rs : regset) (m : Mem) (cond : Condition)
    (args : List reg) (ifso ifnot : node) (result : Bool) (pc' : node)
    {state₂ : RTL.State}
    (hcode : PTree.get pc f.fn_code =
      some (.Icond cond args ifso ifnot))
    (heval : eval_condition cond (rs ## args) m = some result)
    (hpc : pc' = if result then ifso else ifnot)
    (hmatch : match_states prog (.State stack f sp pc rs m) state₂) :
    ∃ state₂', RTL.Step (Genv.globalenv tprog) state₂ E0 state₂' ∧
      match_states prog (.State stack f sp pc' rs m) state₂' := by
  cases hmatch with
  | match_states_intro stack stack' sp pc rs rs' m m' f cu approx hlink
      hanalyze hsat hregs hext hstacks =>
      have hsatNext : ∃ valu,
          numbering_holds valu (Genv.globalenv prog) sp rs m
            (PMap.get pc' approx) := by
        apply analysis_correct_1
          (hanalyze := by simpa [CSEproof.analyze] using hanalyze)
          hcode (by cases result <;> simp [successors_instr, hpc])
        simpa [CSE.transfer, hcode] using hsat
      cases hvalnums : valnum_regs (PMap.get pc approx) args with
      | mk n₁ values =>
          obtain ⟨valu₂, hholds₂, hvalues, hagree, hbound, hle⟩ :=
            valnum_regs_holds args hsat.choose_spec hvalnums
          cases hconstant : CombineOp.combine_cond' cond values with
          | some constant =>
              have hsourceEval : eval_condition cond (values.map valu₂) m =
                  some result := by
                rw [← hvalues]
                exact heval
              have hresultEq : result = constant :=
                CombineOpproof.combine_cond'_sound m valu₂ cond values
                  result constant hconstant hsourceEval
              subst constant
              have htcode : PTree.get pc
                  (transf_function' f cu approx).fn_code =
                  some (.Inop pc') := by
                simpa [transf_instr, hvalnums, hconstant, hpc] using
                  (transf_instr_at (f := f) (cu := cu) (approx := approx)
                    hcode)
              refine ⟨.State stack' (transf_function' f cu approx) sp pc'
                  rs' m',
                .exec_Inop stack' (transf_function' f cu approx) sp pc rs' m'
                  pc' htcode, ?_⟩
              exact .match_states_intro stack stack' sp pc' rs rs' m m' f cu
                approx hlink hanalyze hsatNext hregs hext hstacks
          | none =>
              cases hreduce : reduce CombineOp.combine_cond n₁ cond args values with
              | mk cond' args' =>
                  have hsourceEval : eval_condition cond' (rs ## args') m =
                      some result := by
                    apply reduce_sound CombineOp.combine_cond
                      (fun cond values => eval_condition cond values m)
                      (by
                        intro eqs valu cond₀ vals cond₁ vals₁ hget hcomb
                        exact CombineOpproof.combine_cond_sound
                          (Genv.globalenv prog) sp m eqs valu hget cond₀ vals
                          cond₁ vals₁ hcomb)
                      hholds₂ hreduce hvalues.symm heval
                  have htargetEval : eval_condition cond' (rs' ## args') m' =
                      some result :=
                    eval_condition_lessdef
                      (regs_lessdef_regs rs rs' hregs args') hext hsourceEval
                  have htcode : PTree.get pc
                      (transf_function' f cu approx).fn_code =
                      some (.Icond cond' args' ifso ifnot) := by
                    simpa [transf_instr, hvalnums, hconstant, hreduce] using
                      (transf_instr_at (f := f) (cu := cu) (approx := approx)
                        hcode)
                  refine ⟨.State stack' (transf_function' f cu approx) sp pc'
                      rs' m',
                    .exec_Icond stack' (transf_function' f cu approx) sp pc
                      rs' m' cond' args' ifso ifnot result pc' htcode
                      htargetEval hpc, ?_⟩
                  exact .match_states_intro stack stack' sp pc' rs rs' m m'
                    f cu approx hlink hanalyze hsatNext hregs hext hstacks

omit TRANSF in
private theorem simulate_function_internal
    (stack : List Stackframe) (f : RTL.Function) (args : List Val)
    (m m₁ : Mem) (stackBlock : Block) {state₂ : RTL.State}
    (hargs : Val.has_argtype_list args f.fn_sig.sig_args)
    (halloc : Mem.alloc m 0 f.fn_stacksize = (m₁, stackBlock))
    (hmatch : match_states prog (.Callstate stack (.Internal f) args m)
      state₂) :
    ∃ state₂', RTL.Step (Genv.globalenv tprog) state₂ E0 state₂' ∧
      match_states prog
        (.State stack f (.Vptr stackBlock POfs.zero) f.fn_entrypoint
          (init_regs args f.fn_params) m₁) state₂' := by
  cases hmatch with
  | match_states_call stack stack' _ tf args args' m m' cu hlink hstacks
      htransf hargsLess hext =>
      cases hanalyze : CSE.analyze f (prog_defmap cu)
          (CSE.vanalyze (romem_for cu) f) with
      | none =>
          simp [CSE.transf_fundef, transf_partial_fundef,
            CSE.transf_function, hanalyze] at htransf
      | some approx =>
          have htf : tf = .Internal (transf_function' f cu approx) := by
            simp [CSE.transf_fundef, transf_partial_fundef,
              CSE.transf_function, hanalyze] at htransf
            exact htransf.symm
          subst tf
          obtain ⟨m₂, halloc', hext'⟩ := Mem.alloc_extends hext halloc
            (lo₂ := 0) (hi₂ := f.fn_stacksize) (by omega) (by omega)
          have hargs' : Val.has_argtype_list args'
              (transf_function' f cu approx).fn_sig.sig_args := by
            exact Val.has_argtype_list_lessdef args f.fn_sig.sig_args args'
              hargs hargsLess
          have hanalyze' : CSEproof.analyze cu f = some approx := by
            simpa [CSEproof.analyze] using hanalyze
          have hsatEntry : ∃ valu,
              numbering_holds valu (Genv.globalenv prog)
                (.Vptr stackBlock POfs.zero)
                (init_regs args f.fn_params) m₁
                (PMap.get f.fn_entrypoint approx) :=
            analysis_correct_entry hanalyze
          refine ⟨.State stack' (transf_function' f cu approx)
              (.Vptr stackBlock POfs.zero) f.fn_entrypoint
              (init_regs args' f.fn_params) m₂,
            .exec_function_internal stack' (transf_function' f cu approx)
              args' m' m₂ stackBlock hargs' (by
                simpa [transf_function'] using halloc'), ?_⟩
          exact .match_states_intro stack stack'
            (.Vptr stackBlock POfs.zero) f.fn_entrypoint
            (init_regs args f.fn_params) (init_regs args' f.fn_params)
            m₁ m₂ f cu approx hlink hanalyze' hsatEntry
            (init_regs_lessdef f.fn_params hargsLess) hext' hstacks

private theorem simulate_function_external
    (stack : List Stackframe) (ef : ExternalFunction) (args : List Val)
    (result : Val) (trace : Trace) (m m₁ : Mem) {state₂ : RTL.State}
    (hcall : external_call ef (Genv.to_senv (Genv.globalenv prog))
      args m trace result m₁)
    (hmatch : match_states prog (.Callstate stack (.External ef) args m)
      state₂) :
    ∃ state₂', RTL.Step (Genv.globalenv tprog) state₂ trace state₂' ∧
      match_states prog (.Returnstate stack result m₁) state₂' := by
  cases hmatch with
  | match_states_call stack stack' _ tf args args' m m' cu hlink hstacks
      htransf hargsLess hext =>
      simp only [CSE.transf_fundef, transf_partial_fundef] at htransf
      cases htransf
      obtain ⟨result', m₂, hcall', hresult, hext', hunchanged⟩ :=
        external_call_mem_extends ef (Genv.to_senv (Genv.globalenv prog))
          args m trace result m₁ m' args' hcall hext hargsLess
      have htargetCall : external_call ef
          (Genv.to_senv (Genv.globalenv tprog)) args' m' trace result' m₂ :=
        external_call_symbols_preserved ef _ _ _ _ _ _ _
          (senv_preserved prog tprog TRANSF) hcall'
      refine ⟨.Returnstate stack' result' m₂,
        .exec_function_external stack' ef args' result' trace m' m₂
          htargetCall, ?_⟩
      exact .match_states_return stack stack' result result' m₁ m₂
        hstacks hresult hext'

omit TRANSF in
private theorem simulate_return
    (res : reg) (f : RTL.Function) (sp : Val) (pc : node) (rs : regset)
    (stack : List Stackframe) (value : Val) (m : Mem) {state₂ : RTL.State}
    (hmatch : match_states prog
      (.Returnstate (.Stackframe res f sp pc rs :: stack) value m) state₂) :
    ∃ state₂', RTL.Step (Genv.globalenv tprog) state₂ E0 state₂' ∧
      match_states prog (.State stack f sp pc (rs # res <- value) m)
        state₂' := by
  cases hmatch with
  | match_states_return _ stack' _ value' _ m' hstacks hvalue hext =>
      cases hstacks with
      | match_stackframes_cons res sp pc rs f stack targetStack rs' cu approx
          hlink hanalyze hsat hregs hstacks =>
          refine ⟨.State targetStack (transf_function' f cu approx) sp pc
              (rs' # res <- value') m',
            .exec_return res (transf_function' f cu approx) sp pc rs'
              targetStack value' m', ?_⟩
          exact .match_states_intro stack targetStack sp pc
            (rs # res <- value) (rs' # res <- value') m m' f cu approx
            hlink hanalyze (hsat value m)
            (set_reg_lessdef res value value' rs rs' hvalue hregs)
            hext hstacks

/-- `CSEproof.transf_step_correct`. -/
theorem transf_step_correct
    {state₁ : RTL.State} {trace : Trace} {state₂ : RTL.State}
    (hstep : RTL.Step (Genv.globalenv prog) state₁ trace state₂)
    {target₁ : RTL.State} (hmatch : match_states prog state₁ target₁)
    (hsound : sound_state prog state₁) :
    (∃ target₂, RTL.Step (Genv.globalenv tprog) target₁ trace target₂ ∧
      match_states prog state₂ target₂) ∨
    (∃ target₂ n, Smallstep.Plus RTL.Step (Genv.globalenv tprog)
      target₁ trace target₂ ∧ eventually prog n state₂
        (fun future => match_states prog future target₂)) := by
  cases hstep with
  | exec_Inop stack f sp pc rs m pc' hcode =>
      exact Or.inl
        (simulate_Inop prog tprog stack f sp pc rs m pc' hcode hmatch)
  | exec_Iop stack f sp pc rs m op args res pc' value hcode heval =>
      exact Or.inl
        (simulate_Iop prog tprog TRANSF stack f sp pc rs m op args res pc'
          value hcode heval hmatch)
  | exec_Iload stack f sp pc rs m chunk addr args dst pc' address value hcode
      haddr hload =>
      exact Or.inl
        (simulate_Iload prog tprog TRANSF stack f sp pc rs m chunk addr args
          dst pc' address value hcode haddr hload hmatch hsound)
  | exec_Istore stack f sp pc rs m chunk addr args src pc' address m₁ hcode
      haddr hstore =>
      exact Or.inl
        (simulate_Istore prog tprog TRANSF stack f sp pc rs m chunk addr args
          src pc' address m₁ hcode haddr hstore hmatch hsound)
  | exec_Icall stack f sp pc rs m sig ros args res pc' fd hcode hfind hsig =>
      exact simulate_Icall prog tprog TRANSF stack f sp pc rs m sig ros args
        res pc' fd hcode hfind hsig hmatch
  | exec_Itailcall stack f stackBlock pc rs m sig ros args fd m₁ hcode hfind
      hsig hfree =>
      exact Or.inl
        (simulate_Itailcall prog tprog TRANSF stack f stackBlock pc rs m sig
          ros args fd m₁ hcode hfind hsig hfree hmatch)
  | exec_Ibuiltin stack f sp pc rs m ef args res pc' vargs trace value m₁
      hcode hargs hcall =>
      exact Or.inl
        (simulate_Ibuiltin prog tprog TRANSF stack f sp pc rs m ef args res
          pc' vargs trace value m₁ hcode hargs hcall hmatch hsound)
  | exec_Icond stack f sp pc rs m cond args ifso ifnot result pc' hcode heval
      hpc =>
      exact Or.inl
        (simulate_Icond prog tprog stack f sp pc rs m cond args ifso ifnot
          result pc' hcode heval hpc hmatch)
  | exec_Ijumptable stack f sp pc rs m arg table index pc' hcode harg hnth =>
      exact Or.inl
        (simulate_Ijumptable prog tprog stack f sp pc rs m arg table index pc'
          hcode harg hnth hmatch)
  | exec_Ireturn stack f stackBlock pc rs m result m₁ hcode hfree =>
      exact Or.inl
        (simulate_Ireturn prog tprog stack f stackBlock pc rs m result
          m₁ hcode hfree hmatch)
  | exec_function_internal stack f args m m₁ stackBlock hargs halloc =>
      exact Or.inl
        (simulate_function_internal prog tprog stack f args m m₁
          stackBlock hargs halloc hmatch)
  | exec_function_external stack ef args value trace m m₁ hcall =>
      exact Or.inl
        (simulate_function_external prog tprog TRANSF stack ef args value
          trace m m₁ hcall hmatch)
  | exec_return res f sp pc rs stack value m =>
      exact Or.inl
        (simulate_return prog tprog res f sp pc rs stack value m hmatch)

omit [ExternalCalls] in
/-- `CSEproof.transf_initial_states`. -/
theorem transf_initial_states {state₁ : RTL.State}
    (hinit : RTL.InitialState prog state₁) :
    ∃ state₂, RTL.InitialState tprog state₂ ∧
      match_states prog state₁ state₂ := by
  cases hinit with
  | initial_state_intro b f m₀ hmem hsymbol hfun hsig =>
      obtain ⟨cu, tf, hfun', htransf, hlink⟩ :=
        funct_ptr_translated prog tprog TRANSF hfun
      refine ⟨.Callstate [] tf [] m₀, ?_, ?_⟩
      · apply RTL.InitialState.initial_state_intro b tf m₀
        · exact Genv.init_mem_match
            (fun cu f tf =>
              CSE.transf_fundef (prog_defmap cu) (romem_for cu) f = .ok tf)
            Eq prog TRANSF hmem
        · rw [match_program_main TRANSF,
              symbols_preserved prog tprog TRANSF]
          exact hsymbol
        · exact hfun'
        · exact (sig_preserved htransf).trans hsig
      · exact .match_states_call [] [] f tf [] [] m₀ m₀ cu hlink
          .match_stackframes_nil htransf .lessdef_list_nil
          (Mem.extends_refl m₀)

omit TRANSF [ExternalCalls] in
/-- `CSEproof.transf_final_states`. -/
theorem transf_final_states {state₁ state₂ : RTL.State} {result : Int32}
    (hmatch : match_states prog state₁ state₂)
    (hfinal : RTL.FinalState state₁ result) :
    RTL.FinalState state₂ result := by
  cases hfinal
  cases hmatch with
  | match_states_return _ stack' _ v' _ m' hstacks hval _ =>
      cases hstacks
      cases hval
      exact .final_state_intro result m'

private theorem transf_program_correct_of_step
    (stepCorrect : ∀ {state₁ trace state₂},
      RTL.Step (Genv.globalenv prog) state₁ trace state₂ →
      ∀ {target₁}, match_states prog state₁ target₁ →
        sound_state prog state₁ →
        (∃ target₂, RTL.Step (Genv.globalenv tprog)
          target₁ trace target₂ ∧ match_states prog state₂ target₂) ∨
        (∃ target₂ n, Smallstep.Plus RTL.Step (Genv.globalenv tprog)
          target₁ trace target₂ ∧ eventually prog n state₂
            (fun future => match_states prog future target₂))) :
    Smallstep.ForwardSimulation (RTL.semantics prog) (RTL.semantics tprog) := by
  let matched : RTL.State → RTL.State → Prop := fun state target =>
    match_states prog state target ∧ sound_state prog state
  have hinitial : ∀ state, RTL.InitialState prog state →
      ∃ target, RTL.InitialState tprog target ∧ matched state target := by
    intro state hinit
    obtain ⟨target, htarget, hmatch⟩ :=
      transf_initial_states prog tprog TRANSF hinit
    exact ⟨target, htarget, hmatch, sound_initial prog state hinit⟩
  have hfinal : ∀ state target result, matched state target →
      RTL.FinalState state result → RTL.FinalState target result := by
    intro state target result hmatch hstateFinal
    exact transf_final_states prog hmatch.1 hstateFinal
  apply forward_simulation_eventually_plus
    (senv_preserved prog tprog TRANSF).2.1 matched hinitial hfinal
  intro state trace state' hstep target hmatch
  have hsound' := sound_step prog state trace state' hstep hmatch.2
  cases stepCorrect hstep hmatch.1 hmatch.2 with
  | inl hregular =>
      obtain ⟨target', htargetStep, hmatch'⟩ := hregular
      exact Or.inl ⟨target', Smallstep.plus_one RTL.Step htargetStep,
        hmatch', hsound'⟩
  | inr heventual =>
      obtain ⟨target', n, htargetSteps, hevent⟩ := heventual
      refine Or.inr ⟨target', n, htargetSteps, ?_⟩
      exact eventually_and_invariant (sound_state prog)
        (fun source event source' hsource hs =>
          sound_step prog source event source' hsource hs)
        hevent hsound'

/-- `CSEproof.transf_program_correct`. -/
theorem transf_program_correct :
    Smallstep.ForwardSimulation (RTL.semantics prog) (RTL.semantics tprog) := by
  apply transf_program_correct_of_step prog tprog TRANSF
  intro state₁ trace state₂ hstep target₁ hmatch hsound
  exact transf_step_correct prog tprog TRANSF hstep hmatch hsound

end Simulation

end CSEproof
end LCC
