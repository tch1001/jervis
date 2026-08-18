/-
  LCC — Lean C Compiler
  Port of CompCert `backend/CleanupLabelsproof.v`.
-/
import LCC.Backend.CleanupLabels
import LCC.Common.Linking

namespace LCC
namespace CleanupLabelsproof

open Linear

/-- `CleanupLabelsproof.match_prog`. -/
def match_prog (p tp : Linear.program) : Prop :=
  match_program
    (fun _ f tf => tf = CleanupLabels.transf_fundef f) Eq p tp

/-- `CleanupLabelsproof.transf_program_match`. -/
theorem transf_program_match (p : Linear.program) :
    match_prog p (CleanupLabels.transf_program p) := by
  exact match_transform_program CleanupLabels.transf_fundef p

/-- `CleanupLabelsproof.sig_function_translated`. -/
theorem sig_function_translated (fd : Linear.fundef) :
    Linear.funsig (CleanupLabels.transf_fundef fd) = Linear.funsig fd := by
  cases fd <;> rfl

section Cleanup

variable (prog tprog : Linear.program)
variable (TRANSL : match_prog prog tprog)
include TRANSL

private abbrev ge := Genv.globalenv prog
private abbrev tge := Genv.globalenv tprog

/-- `CleanupLabelsproof.symbols_preserved`. -/
theorem symbols_preserved (id : Ident) :
    Genv.find_symbol (tge tprog) id = Genv.find_symbol (ge prog) id :=
  Genv.find_symbol_transf CleanupLabels.transf_fundef TRANSL id

/-- `CleanupLabelsproof.senv_preserved`. -/
theorem senv_preserved :
    Senv.equiv (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog)) :=
  Genv.senv_transf CleanupLabels.transf_fundef TRANSL

/-- `CleanupLabelsproof.functions_translated`. -/
theorem functions_translated {v : Val} {fd : Linear.fundef}
    (h : Genv.find_funct (ge prog) v = some fd) :
    Genv.find_funct (tge tprog) v =
      some (CleanupLabels.transf_fundef fd) :=
  Genv.find_funct_transf CleanupLabels.transf_fundef TRANSL h

/-- `CleanupLabelsproof.function_ptr_translated`. -/
theorem function_ptr_translated {b : Block} {fd : Linear.fundef}
    (h : Genv.find_funct_ptr (ge prog) b = some fd) :
    Genv.find_funct_ptr (tge tprog) b =
      some (CleanupLabels.transf_fundef fd) :=
  Genv.find_funct_ptr_transf CleanupLabels.transf_fundef TRANSL h

/-- `CleanupLabelsproof.find_function_translated`. -/
theorem find_function_translated {ros : Sum mreg Ident}
    {ls : Linear.locset} {fd : Linear.fundef}
    (h : Linear.find_function (ge prog) ros ls = some fd) :
    Linear.find_function (tge tprog) ros ls =
      some (CleanupLabels.transf_fundef fd) := by
  cases ros with
  | inl r => exact functions_translated prog tprog TRANSL h
  | inr id =>
      simp only [Linear.find_function] at h ⊢
      rw [symbols_preserved prog tprog TRANSL id]
      cases hs : Genv.find_symbol (ge prog) id with
      | none => simp [hs] at h
      | some b =>
          simp only [hs] at h
          exact function_ptr_translated prog tprog TRANSL h

end Cleanup

/-! ## Labels referenced by branch instructions -/

/-- `CleanupLabelsproof.instr_branches_to`. -/
def instr_branches_to (instr : Linear.Instruction)
    (lbl : Linear.label) : Prop :=
  match instr with
  | .Lgoto lbl' => lbl = lbl'
  | .Lcond _ _ lbl' => lbl = lbl'
  | .Ljumptable _ table => lbl ∈ table
  | _ => False

/-- `CleanupLabelsproof.add_label_branched_to_incr`. -/
theorem add_label_branched_to_incr (labels : CleanupLabels.Labelset)
    (instr : Linear.Instruction) :
    FSetAVLplus.Subset labels
      (CleanupLabels.add_label_branched_to labels instr) := by
  intro lbl hmem
  cases instr with
  | Lgoto target | Lcond _ _ target =>
      exact FSetAVLplus.add_2 hmem
  | Ljumptable arg table =>
      induction table with
      | nil => exact hmem
      | cons head tail ih =>
          simp only [CleanupLabels.add_label_branched_to, List.foldr_cons]
          exact FSetAVLplus.add_2 ih
  | _ => exact hmem

/-- `CleanupLabelsproof.add_label_branched_to_contains`. -/
theorem add_label_branched_to_contains (labels : CleanupLabels.Labelset)
    (instr : Linear.Instruction) (lbl : Linear.label)
    (hbranch : instr_branches_to instr lbl) :
    FSetAVLplus.In lbl
      (CleanupLabels.add_label_branched_to labels instr) := by
  cases instr with
  | Lgoto target | Lcond _ _ target =>
      subst target
      exact FSetAVLplus.add_1 rfl
  | Ljumptable arg table =>
      induction table with
      | nil => cases hbranch
      | cons head tail ih =>
          simp only [CleanupLabels.add_label_branched_to, List.foldr_cons]
          rcases List.mem_cons.mp hbranch with rfl | htail
          · exact FSetAVLplus.add_1 rfl
          · exact FSetAVLplus.add_2 (ih htail)
  | _ => exact False.elim hbranch

private theorem fold_labels_incr (c : Linear.code)
    (labels : CleanupLabels.Labelset) :
    FSetAVLplus.Subset labels
      (c.foldl CleanupLabels.add_label_branched_to labels) := by
  induction c generalizing labels with
  | nil => intro lbl hmem; exact hmem
  | cons instr rest ih =>
      intro lbl h
      exact ih _ (add_label_branched_to_incr labels instr h)

private theorem fold_labels_contains {instr : Linear.Instruction}
    {lbl : Linear.label} (hbranch : instr_branches_to instr lbl) :
    ∀ (c : Linear.code) (labels : CleanupLabels.Labelset), instr ∈ c →
      FSetAVLplus.In lbl
        (c.foldl CleanupLabels.add_label_branched_to labels) := by
  intro c
  induction c with
  | nil => intro labels hmem; cases hmem
  | cons head rest ih =>
      intro labels hmem
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact fold_labels_incr rest _
          (add_label_branched_to_contains labels instr lbl hbranch)
      · exact ih _ htail

/-- `CleanupLabelsproof.labels_branched_to_correct`. -/
theorem labels_branched_to_correct {c : Linear.code}
    {instr : Linear.Instruction} {lbl : Linear.label}
    (hmem : instr ∈ c) (hbranch : instr_branches_to instr lbl) :
    FSetAVLplus.In lbl (CleanupLabels.labels_branched_to c) :=
  fold_labels_contains hbranch c FSetAVLplus.empty hmem

/-! ## Commutation with label lookup -/

/-- `CleanupLabelsproof.remove_unused_labels_cons`. -/
theorem remove_unused_labels_cons (branchedTo : CleanupLabels.Labelset)
    (instr : Linear.Instruction) (c : Linear.code) :
    CleanupLabels.remove_unused_labels branchedTo (instr :: c) =
      match instr with
      | .Llabel lbl =>
          if FSetAVLplus.mem lbl branchedTo then
            instr :: CleanupLabels.remove_unused_labels branchedTo c
          else CleanupLabels.remove_unused_labels branchedTo c
      | _ => instr :: CleanupLabels.remove_unused_labels branchedTo c := by
  rfl

/-- `CleanupLabelsproof.find_label_commut`. -/
theorem find_label_commut (lbl : Linear.label)
    (branchedTo : CleanupLabels.Labelset)
    (hmem : FSetAVLplus.In lbl branchedTo) :
    ∀ (c c' : Linear.code), Linear.find_label lbl c = some c' →
      Linear.find_label lbl
          (CleanupLabels.remove_unused_labels branchedTo c) =
        some (CleanupLabels.remove_unused_labels branchedTo c') := by
  intro c
  induction c with
  | nil => intro c' h; simp [Linear.find_label] at h
  | cons instr rest ih =>
      intro c' hfind
      rw [remove_unused_labels_cons]
      cases instr with
      | Llabel lbl' =>
          by_cases heq : lbl = lbl'
          · subst lbl'
            simp [Linear.find_label, Linear.is_label] at hfind
            subst c'
            simp [Linear.find_label, Linear.is_label,
              FSetAVLplus.mem_1 hmem]
          · have his : Linear.is_label lbl (.Llabel lbl') = false := by
              simp [Linear.is_label, heq]
            simp only [Linear.find_label, his, Bool.false_eq_true,
              ↓reduceIte] at hfind
            by_cases hkeep : FSetAVLplus.mem lbl' branchedTo = true
            · simp only [hkeep, ↓reduceIte, Linear.find_label, his,
                Bool.false_eq_true]
              exact ih c' hfind
            · have hfalse : FSetAVLplus.mem lbl' branchedTo = false := by
                cases h : FSetAVLplus.mem lbl' branchedTo <;> simp_all
              simp only [hfalse]
              exact ih c' hfind
      | _ =>
          simp only [Linear.find_label, Linear.is_label, Bool.false_eq_true,
            ↓reduceIte] at hfind ⊢
          exact ih c' hfind

/-- `CleanupLabelsproof.find_label_incl`. -/
theorem find_label_incl (lbl : Linear.label) (c c' : Linear.code)
    (hfind : Linear.find_label lbl c = some c') : c'.Subset c := by
  induction c with
  | nil => simp [Linear.find_label] at hfind
  | cons instr rest ih =>
      simp only [Linear.find_label] at hfind
      by_cases hl : Linear.is_label lbl instr = true
      · rw [hl] at hfind
        cases hfind
        exact fun _ hm => List.mem_cons_of_mem instr hm
      · have hf : Linear.is_label lbl instr = false := by
          cases h : Linear.is_label lbl instr <;> simp_all
        rw [hf] at hfind
        exact fun x hx => List.mem_cons_of_mem instr (ih hfind hx)

/-- `CleanupLabelsproof.find_label_translated`. -/
theorem find_label_translated (f : Linear.Function)
    (instr : Linear.Instruction) (c' : Linear.code) (lbl : Linear.label)
    (c : Linear.code) (hincl : (instr :: c').Subset f.fn_code)
    (hfind : Linear.find_label lbl f.fn_code = some c)
    (hbranch : instr_branches_to instr lbl) :
    Linear.find_label lbl (CleanupLabels.transf_function f).fn_code =
      some (CleanupLabels.remove_unused_labels
        (CleanupLabels.labels_branched_to f.fn_code) c) := by
  unfold CleanupLabels.transf_function CleanupLabels.cleanup_labels
  apply find_label_commut lbl _
    (labels_branched_to_correct (hincl (List.Mem.head _)) hbranch)
    f.fn_code c hfind

/-! ## Matching run-time states -/

/-- `CleanupLabelsproof.match_stackframes`. -/
inductive match_stackframes : Linear.Stackframe → Linear.Stackframe → Prop where
  | match_stackframe_intro (f : Linear.Function) (sp : Val)
      (ls : Linear.locset) (c : Linear.code)
      (hincl : c.Subset f.fn_code) :
      match_stackframes (.Stackframe f sp ls c)
        (.Stackframe (CleanupLabels.transf_function f) sp ls
          (CleanupLabels.remove_unused_labels
            (CleanupLabels.labels_branched_to f.fn_code) c))

/-- `CleanupLabelsproof.match_states`. -/
inductive match_states : Linear.State → Linear.State → Prop where
  | match_states_intro (s : List Linear.Stackframe) (f : Linear.Function)
      (sp : Val) (c : Linear.code) (ls : Linear.locset) (m : Mem)
      (ts : List Linear.Stackframe)
      (STACKS : ListForall2 match_stackframes s ts)
      (INCL : c.Subset f.fn_code) :
      match_states (.State s f sp c ls m)
        (.State ts (CleanupLabels.transf_function f) sp
          (CleanupLabels.remove_unused_labels
            (CleanupLabels.labels_branched_to f.fn_code) c) ls m)
  | match_states_call (s : List Linear.Stackframe) (fd : Linear.fundef)
      (ls : Linear.locset) (m : Mem) (ts : List Linear.Stackframe)
      (STACKS : ListForall2 match_stackframes s ts) :
      match_states (.Callstate s fd ls m)
        (.Callstate ts (CleanupLabels.transf_fundef fd) ls m)
  | match_states_return (s : List Linear.Stackframe) (ls : Linear.locset)
      (m : Mem) (ts : List Linear.Stackframe)
      (STACKS : ListForall2 match_stackframes s ts) :
      match_states (.Returnstate s ls m) (.Returnstate ts ls m)

/-- `CleanupLabelsproof.measure`. -/
def measure : Linear.State → Nat
  | .State _ _ _ c _ _ => c.length
  | _ => 0

/-- `CleanupLabelsproof.match_parent_locset`. -/
theorem match_parent_locset {s ts : List Linear.Stackframe}
    (h : ListForall2 match_stackframes s ts) :
    Linear.parent_locset ts = Linear.parent_locset s := by
  cases h with
  | nil => rfl
  | cons hframe _ => cases hframe; rfl

private theorem subset_tail {A : Type} {head : A} {tail whole : List A}
    (h : (head :: tail).Subset whole) : tail.Subset whole :=
  fun _ hm => h (List.mem_cons_of_mem head hm)

private theorem subset_refl {A : Type} (l : List A) : l.Subset l :=
  fun _ h => h

private theorem match_stack_cons_inv {frame : Linear.Stackframe}
    {s ts : List Linear.Stackframe}
    (h : ListForall2 match_stackframes (frame :: s) ts) :
    ∃ tframe ts', ts = tframe :: ts' ∧
      match_stackframes frame tframe ∧
      ListForall2 match_stackframes s ts' := by
  cases h with
  | cons hframe htail => exact ⟨_, _, rfl, hframe, htail⟩

section Simulation

variable [ExternalCalls]
variable (prog tprog : Linear.program)
variable (TRANSL : match_prog prog tprog)
include TRANSL

private abbrev sim_ge := Genv.globalenv prog
private abbrev sim_tge := Genv.globalenv tprog

/-- `CleanupLabelsproof.transf_step_correct`. -/
theorem transf_step_correct {st₁ st₂ : Linear.State} {t : Trace}
    (hstep : Linear.Step (sim_ge prog) st₁ t st₂)
    {tst₁ : Linear.State} (hmatch : match_states st₁ tst₁) :
    (∃ tst₂, Linear.Step (sim_tge tprog) tst₁ t tst₂ ∧
      match_states st₂ tst₂) ∨
    (measure st₂ < measure st₁ ∧ t = E0 ∧
      match_states st₂ tst₁) := by
  cases hstep with
  | exec_Lgetstack s f sp sl ofs ty dst c rs m rs' hrs =>
      cases hmatch with
      | match_states_intro _ _ _ _ _ _ ts hstacks hincl =>
          let tc := CleanupLabels.remove_unused_labels
            (CleanupLabels.labels_branched_to f.fn_code) c
          refine Or.inl ⟨Linear.State.State ts
            (CleanupLabels.transf_function f) sp tc rs' m, ?_, ?_⟩
          · rw [remove_unused_labels_cons]
            exact .exec_Lgetstack ts _ sp sl ofs ty dst tc rs m rs' hrs
          · exact .match_states_intro s f sp c rs' m ts hstacks
              (subset_tail hincl)
  | exec_Lsetstack s f sp src sl ofs ty c rs m rs' hrs =>
      cases hmatch with
      | match_states_intro _ _ _ _ _ _ ts hstacks hincl =>
          let tc := CleanupLabels.remove_unused_labels
            (CleanupLabels.labels_branched_to f.fn_code) c
          refine Or.inl ⟨Linear.State.State ts
            (CleanupLabels.transf_function f) sp tc rs' m, ?_, ?_⟩
          · rw [remove_unused_labels_cons]
            exact .exec_Lsetstack ts _ sp src sl ofs ty tc rs m rs' hrs
          · exact .match_states_intro s f sp c rs' m ts hstacks
              (subset_tail hincl)
  | exec_Lop s f sp op args res c rs m v rs' heval hrs =>
      cases hmatch with
      | match_states_intro _ _ _ _ _ _ ts hstacks hincl =>
          let tc := CleanupLabels.remove_unused_labels
            (CleanupLabels.labels_branched_to f.fn_code) c
          have heval' : eval_operation (sim_tge tprog) sp op
              (LTL.reglist rs args) m = some v :=
            (eval_operation_preserved (sim_ge prog) (sim_tge tprog)
              (symbols_preserved prog tprog TRANSL) sp op
              (LTL.reglist rs args) m).trans heval
          refine Or.inl ⟨Linear.State.State ts
            (CleanupLabels.transf_function f) sp tc rs' m, ?_, ?_⟩
          · rw [remove_unused_labels_cons]
            exact .exec_Lop ts _ sp op args res tc rs m v rs' heval' hrs
          · exact .match_states_intro s f sp c rs' m ts hstacks
              (subset_tail hincl)
  | exec_Lload s f sp chunk addr args dst c rs m a v rs' haddr hload hrs =>
      cases hmatch with
      | match_states_intro _ _ _ _ _ _ ts hstacks hincl =>
          let tc := CleanupLabels.remove_unused_labels
            (CleanupLabels.labels_branched_to f.fn_code) c
          have haddr' : eval_addressing (sim_tge tprog) sp addr
              (LTL.reglist rs args) = some a :=
            (eval_addressing_preserved (sim_ge prog) (sim_tge tprog)
              (symbols_preserved prog tprog TRANSL) sp addr
              (LTL.reglist rs args)).trans haddr
          refine Or.inl ⟨Linear.State.State ts
            (CleanupLabels.transf_function f) sp tc rs' m, ?_, ?_⟩
          · rw [remove_unused_labels_cons]
            exact .exec_Lload ts _ sp chunk addr args dst tc rs m a v rs'
              haddr' hload hrs
          · exact .match_states_intro s f sp c rs' m ts hstacks
              (subset_tail hincl)
  | exec_Lstore s f sp chunk addr args src c rs m m' a rs' haddr hstore hrs =>
      cases hmatch with
      | match_states_intro _ _ _ _ _ _ ts hstacks hincl =>
          let tc := CleanupLabels.remove_unused_labels
            (CleanupLabels.labels_branched_to f.fn_code) c
          have haddr' : eval_addressing (sim_tge tprog) sp addr
              (LTL.reglist rs args) = some a :=
            (eval_addressing_preserved (sim_ge prog) (sim_tge tprog)
              (symbols_preserved prog tprog TRANSL) sp addr
              (LTL.reglist rs args)).trans haddr
          refine Or.inl ⟨Linear.State.State ts
            (CleanupLabels.transf_function f) sp tc rs' m', ?_, ?_⟩
          · rw [remove_unused_labels_cons]
            exact .exec_Lstore ts _ sp chunk addr args src tc rs m m' a rs'
              haddr' hstore hrs
          · exact .match_states_intro s f sp c rs' m' ts hstacks
              (subset_tail hincl)
  | exec_Lcall s f sp sig ros c rs m fd hfind hsig =>
      cases hmatch with
      | match_states_intro _ _ _ _ _ _ ts hstacks hincl =>
          let tfd := CleanupLabels.transf_fundef fd
          let tframe : Linear.Stackframe := .Stackframe
            (CleanupLabels.transf_function f) sp rs
            (CleanupLabels.remove_unused_labels
              (CleanupLabels.labels_branched_to f.fn_code) c)
          refine Or.inl ⟨Linear.State.Callstate (tframe :: ts) tfd rs m, ?_, ?_⟩
          · rw [remove_unused_labels_cons]
            apply Linear.Step.exec_Lcall
            · exact find_function_translated prog tprog TRANSL hfind
            · rw [sig_function_translated]
              exact hsig
          · exact .match_states_call _ fd rs m _
              (.cons (.match_stackframe_intro f sp rs c
                (subset_tail hincl)) hstacks)
  | exec_Ltailcall s f stackBlock sig ros c rs m rs' fd m' hrs hfind hsig hfree =>
      cases hmatch with
      | match_states_intro _ _ _ _ _ _ ts hstacks hincl =>
          have hparent : Linear.parent_locset ts = Linear.parent_locset s :=
            match_parent_locset hstacks
          refine Or.inl ⟨Linear.State.Callstate ts
            (CleanupLabels.transf_fundef fd) rs' m', ?_, ?_⟩
          · rw [remove_unused_labels_cons]
            apply Linear.Step.exec_Ltailcall
            · simpa [hparent] using hrs
            · exact find_function_translated prog tprog TRANSL hfind
            · rw [sig_function_translated]
              exact hsig
            · exact hfree
          · exact .match_states_call s fd rs' m' ts hstacks
  | exec_Lbuiltin s f sp rs m ef args res c vargs t vres rs' m' hargs hext hrs =>
      cases hmatch with
      | match_states_intro _ _ _ _ _ _ ts hstacks hincl =>
          let tc := CleanupLabels.remove_unused_labels
            (CleanupLabels.labels_branched_to f.fn_code) c
          have hargs' := eval_builtin_args_preserved
            (symbols_preserved prog tprog TRANSL) hargs
          have hext' := external_call_symbols_preserved ef _ _ _ _ _ _ _
            (senv_preserved prog tprog TRANSL) hext
          refine Or.inl ⟨Linear.State.State ts
            (CleanupLabels.transf_function f) sp tc rs' m', ?_, ?_⟩
          · rw [remove_unused_labels_cons]
            exact .exec_Lbuiltin ts _ sp rs m ef args res tc vargs t vres
              rs' m' hargs' hext' hrs
          · exact .match_states_intro s f sp c rs' m' ts hstacks
              (subset_tail hincl)
  | exec_Llabel s f sp lbl c rs m =>
      cases hmatch with
      | match_states_intro _ _ _ _ _ _ ts hstacks hincl =>
          by_cases hkeep : FSetAVLplus.mem lbl
              (CleanupLabels.labels_branched_to f.fn_code) = true
          · let tc := CleanupLabels.remove_unused_labels
              (CleanupLabels.labels_branched_to f.fn_code) c
            refine Or.inl ⟨Linear.State.State ts
              (CleanupLabels.transf_function f) sp tc rs m, ?_, ?_⟩
            · simpa only [CleanupLabels.remove_unused_labels,
                List.foldr_cons, CleanupLabels.remove_unused, hkeep,
                Bool.true_eq, if_true, tc] using
                (Linear.Step.exec_Llabel (ge := sim_tge tprog)
                  ts (CleanupLabels.transf_function f) sp lbl tc rs m)
            · exact .match_states_intro s f sp c rs m ts hstacks
                (subset_tail hincl)
          · have hfalse : FSetAVLplus.mem lbl
                (CleanupLabels.labels_branched_to f.fn_code) = false := by
              cases h : FSetAVLplus.mem lbl
                (CleanupLabels.labels_branched_to f.fn_code) <;> simp_all
            refine Or.inr ⟨by simp [measure], rfl, ?_⟩
            simpa only [remove_unused_labels_cons, hfalse,
              Bool.false_eq_true, if_false] using
              (match_states.match_states_intro s f sp c rs m ts hstacks
                (subset_tail hincl))
  | exec_Lgoto s f sp lbl c rs m c' hfind =>
      cases hmatch with
      | match_states_intro _ _ _ _ _ _ ts hstacks hincl =>
          let tc' := CleanupLabels.remove_unused_labels
            (CleanupLabels.labels_branched_to f.fn_code) c'
          refine Or.inl ⟨Linear.State.State ts
            (CleanupLabels.transf_function f) sp tc' rs m, ?_, ?_⟩
          · rw [remove_unused_labels_cons]
            exact .exec_Lgoto ts _ sp lbl _ rs m tc'
              (find_label_translated f (.Lgoto lbl) c lbl c' hincl hfind rfl)
          · exact .match_states_intro s f sp c' rs m ts hstacks
              (find_label_incl lbl f.fn_code c' hfind)
  | exec_Lcond_true s f sp cond args lbl c rs m rs' c' heval hrs hfind =>
      cases hmatch with
      | match_states_intro _ _ _ _ _ _ ts hstacks hincl =>
          let tc' := CleanupLabels.remove_unused_labels
            (CleanupLabels.labels_branched_to f.fn_code) c'
          refine Or.inl ⟨Linear.State.State ts
            (CleanupLabels.transf_function f) sp tc' rs' m, ?_, ?_⟩
          · rw [remove_unused_labels_cons]
            exact .exec_Lcond_true ts _ sp cond args lbl _ rs m rs' tc'
              heval hrs
              (find_label_translated f (.Lcond cond args lbl) c lbl c'
                hincl hfind rfl)
          · exact .match_states_intro s f sp c' rs' m ts hstacks
              (find_label_incl lbl f.fn_code c' hfind)
  | exec_Lcond_false s f sp cond args lbl c rs m rs' heval hrs =>
      cases hmatch with
      | match_states_intro _ _ _ _ _ _ ts hstacks hincl =>
          let tc := CleanupLabels.remove_unused_labels
            (CleanupLabels.labels_branched_to f.fn_code) c
          refine Or.inl ⟨Linear.State.State ts
            (CleanupLabels.transf_function f) sp tc rs' m, ?_, ?_⟩
          · rw [remove_unused_labels_cons]
            exact .exec_Lcond_false ts _ sp cond args lbl tc rs m rs'
              heval hrs
          · exact .match_states_intro s f sp c rs' m ts hstacks
              (subset_tail hincl)
  | exec_Ljumptable s f sp arg table c rs m n lbl c' rs' harg hnth hfind hrs =>
      cases hmatch with
      | match_states_intro _ _ _ _ _ _ ts hstacks hincl =>
          let tc' := CleanupLabels.remove_unused_labels
            (CleanupLabels.labels_branched_to f.fn_code) c'
          refine Or.inl ⟨Linear.State.State ts
            (CleanupLabels.transf_function f) sp tc' rs' m, ?_, ?_⟩
          · rw [remove_unused_labels_cons]
            exact .exec_Ljumptable ts _ sp arg table _ rs m n lbl tc' rs'
              harg hnth
              (find_label_translated f (.Ljumptable arg table) c lbl c'
                hincl hfind (list_nth_z_in hnth)) hrs
          · exact .match_states_intro s f sp c' rs' m ts hstacks
              (find_label_incl lbl f.fn_code c' hfind)
  | exec_Lreturn s f stackBlock c rs m m' hfree =>
      cases hmatch with
      | match_states_intro _ _ _ _ _ _ ts hstacks hincl =>
          have hparent := match_parent_locset hstacks
          refine Or.inl ⟨Linear.State.Returnstate ts
            (LTL.return_regs (Linear.parent_locset s) rs) m', ?_, ?_⟩
          · simpa only [CleanupLabels.remove_unused_labels,
                List.foldr_cons, CleanupLabels.remove_unused, hparent] using
              (Linear.Step.exec_Lreturn (ge := sim_tge tprog) ts
                (CleanupLabels.transf_function f) stackBlock
                (CleanupLabels.remove_unused_labels
                  (CleanupLabels.labels_branched_to f.fn_code) c)
                rs m m' hfree)
          · rw [← hparent]
            exact .match_states_return s _ m' ts hstacks
  | exec_function_internal s f rs m rs' m' stackBlock halloc hrs =>
      cases hmatch with
      | match_states_call _ _ _ _ ts hstacks =>
          refine Or.inl ⟨Linear.State.State ts
            (CleanupLabels.transf_function f) (.Vptr stackBlock POfs.zero)
            (CleanupLabels.transf_function f).fn_code rs' m', ?_, ?_⟩
          · exact .exec_function_internal ts _ rs m rs' m' stackBlock
              halloc hrs
          · exact .match_states_intro s f (.Vptr stackBlock POfs.zero)
              f.fn_code rs' m' ts hstacks (subset_refl f.fn_code)
  | exec_function_external s ef args result rs₁ rs₂ m t m' hargs hext hrs =>
      cases hmatch with
      | match_states_call _ _ _ _ ts hstacks =>
          have hext' := external_call_symbols_preserved ef _ _ _ _ _ _ _
            (senv_preserved prog tprog TRANSL) hext
          refine Or.inl ⟨Linear.State.Returnstate ts rs₂ m', ?_, ?_⟩
          · exact .exec_function_external ts ef args result rs₁ rs₂
              m t m' hargs hext' hrs
          · exact .match_states_return s rs₂ m' ts hstacks
  | exec_return s f sp rs₀ c rs m =>
      cases hmatch with
      | match_states_return _ _ _ ts hstacks =>
          obtain ⟨tframe, ts', rfl, hframe, htail⟩ :=
            match_stack_cons_inv hstacks
          cases hframe with
          | match_stackframe_intro _ _ _ _ hincl =>
              refine Or.inl ⟨Linear.State.State ts'
                (CleanupLabels.transf_function f) sp
                (CleanupLabels.remove_unused_labels
                  (CleanupLabels.labels_branched_to f.fn_code) c) rs m,
                ?_, ?_⟩
              · exact .exec_return ts' _ sp rs₀ _ rs m
              · exact .match_states_intro s f sp c rs m ts' htail hincl

omit [ExternalCalls] in
/-- `CleanupLabelsproof.transf_initial_states`. -/
theorem transf_initial_states {st₁ : Linear.State}
    (hinit : Linear.InitialState prog st₁) :
    ∃ st₂, Linear.InitialState tprog st₂ ∧ match_states st₁ st₂ := by
  cases hinit with
  | initial_state_intro b fd m₀ hmem hsymbol hfun hsig =>
      refine ⟨Linear.State.Callstate []
        (CleanupLabels.transf_fundef fd) (Locmap.init .Vundef) m₀, ?_, ?_⟩
      · apply Linear.InitialState.initial_state_intro b
          (CleanupLabels.transf_fundef fd) m₀
        · exact Genv.init_mem_transf CleanupLabels.transf_fundef TRANSL hmem
        · rw [match_program_main TRANSL,
            symbols_preserved prog tprog TRANSL]
          exact hsymbol
        · exact function_ptr_translated prog tprog TRANSL hfun
        · rw [sig_function_translated]
          exact hsig
      · exact .match_states_call [] fd _ m₀ [] .nil

omit [ExternalCalls] TRANSL in
/-- `CleanupLabelsproof.transf_final_states`. -/
theorem transf_final_states {st₁ st₂ : Linear.State} {r : Int32}
    (hmatch : match_states st₁ st₂)
    (hfinal : Linear.FinalState st₁ r) : Linear.FinalState st₂ r := by
  cases hfinal
  rename_i rs m hresult
  cases hmatch with
  | match_states_return _ _ _ ts hstacks =>
      cases hstacks
      exact .final_state_intro rs m r hresult

/-- `CleanupLabelsproof.transf_program_correct`. -/
theorem transf_program_correct :
    Smallstep.ForwardSimulation (Linear.semantics prog)
      (Linear.semantics tprog) := by
  apply Smallstep.forward_simulation_opt
    (senv_preserved prog tprog TRANSL).2.1 match_states
    (fun _ h => transf_initial_states prog tprog TRANSL h)
    (fun _ _ _ hm hf => transf_final_states hm hf)
    measure
  intro st₁ t st₁' hstep st₂ hmatch
  exact transf_step_correct prog tprog TRANSL hstep hmatch

end Simulation

end CleanupLabelsproof
end LCC
