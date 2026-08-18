/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Renumberproof.v`.
-/
import LCC.Backend.Renumber

namespace LCC
namespace Renumberproof

open RTL

/-- `Renumberproof.match_prog`. -/
def match_prog (p tp : RTL.program) : Prop :=
  match_program (fun _ f tf => tf = Renumber.transf_fundef f) Eq p tp

/-- `Renumberproof.transf_program_match`. -/
theorem transf_program_match (p : RTL.program) :
    match_prog p (Renumber.transf_program p) := by
  exact match_transform_program Renumber.transf_fundef p

section Preservation

variable (prog tprog : RTL.program)
variable (TRANSL : match_prog prog tprog)
include TRANSL

private abbrev ge := Genv.globalenv prog
private abbrev tge := Genv.globalenv tprog

/-- `Renumberproof.functions_translated`. -/
theorem functions_translated {v : Val} {f : RTL.fundef}
    (h : Genv.find_funct (ge prog) v = some f) :
    Genv.find_funct (tge tprog) v = some (Renumber.transf_fundef f) := by
  exact Genv.find_funct_transf Renumber.transf_fundef TRANSL h

/-- `Renumberproof.function_ptr_translated`. -/
theorem function_ptr_translated {b : Block} {f : RTL.fundef}
    (h : Genv.find_funct_ptr (ge prog) b = some f) :
    Genv.find_funct_ptr (tge tprog) b = some (Renumber.transf_fundef f) := by
  exact Genv.find_funct_ptr_transf Renumber.transf_fundef TRANSL h

/-- `Renumberproof.symbols_preserved`. -/
theorem symbols_preserved (id : Ident) :
    Genv.find_symbol (tge tprog) id = Genv.find_symbol (ge prog) id := by
  exact Genv.find_symbol_transf Renumber.transf_fundef TRANSL id

/-- `Renumberproof.senv_preserved`. -/
theorem senv_preserved :
    Senv.equiv (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog)) := by
  exact Genv.senv_transf Renumber.transf_fundef TRANSL

omit TRANSL in
/-- `Renumberproof.sig_preserved`. -/
theorem sig_preserved (f : RTL.fundef) :
    RTL.funsig (Renumber.transf_fundef f) = RTL.funsig f := by
  cases f <;> rfl

/-- `Renumberproof.find_function_translated`. -/
theorem find_function_translated {ros : Sum reg Ident} {rs : regset}
    {fd : RTL.fundef} (h : RTL.find_function (ge prog) ros rs = some fd) :
    RTL.find_function (tge tprog) ros rs =
      some (Renumber.transf_fundef fd) := by
  cases ros with
  | inl r =>
      exact functions_translated prog tprog TRANSL h
  | inr id =>
      simp only [RTL.find_function] at h ⊢
      rw [symbols_preserved prog tprog TRANSL id]
      cases hs : Genv.find_symbol (ge prog) id with
      | none => simp [hs] at h
      | some b =>
          simp only [hs] at h
          change Genv.find_funct_ptr (tge tprog) b =
            some (Renumber.transf_fundef fd)
          exact function_ptr_translated prog tprog TRANSL h

end Preservation

/-! ## Effect of an injective node renaming on a CFG -/

private theorem renum_foldl_preserve (f : PTree.t Pos) (y : Pos)
    (instr : RTL.Instruction) :
    ∀ (entries : List (Pos × RTL.Instruction)) (acc : RTL.code),
      (∀ k i, (k, i) ∈ entries → PTree.get k f ≠ some y) →
      PTree.get y acc = some instr →
      PTree.get y
          (entries.foldl
            (fun code entry =>
              Renumber.renum_node f code entry.1 entry.2) acc) =
        some instr := by
  intro entries
  induction entries with
  | nil =>
      intro acc _ hget
      exact hget
  | cons entry entries ih =>
      obtain ⟨k, i⟩ := entry
      intro acc havoid hget
      simp only [List.foldl_cons]
      apply ih
      · intro k' i' hmem
        exact havoid k' i' (List.mem_cons_of_mem _ hmem)
      · unfold Renumber.renum_node
        cases hk : PTree.get k f with
        | none => exact hget
        | some y' =>
            by_cases heq : y = y'
            · subst y'
              exact (havoid k i (List.Mem.head _)) hk |>.elim
            · rw [PTree.gso y y' (Renumber.renum_instr f i) acc heq]
              exact hget

private theorem renum_foldl_get (f : PTree.t Pos)
    (f_inj : ∀ x₁ x₂ y, PTree.get x₁ f = some y →
      PTree.get x₂ f = some y → x₁ = x₂)
    (x y : Pos) (instr : RTL.Instruction) :
    ∀ (entries : List (Pos × RTL.Instruction)) (acc : RTL.code),
      ListNorepet (entries.map Prod.fst) →
      (x, instr) ∈ entries →
      PTree.get x f = some y →
      PTree.get y
          (entries.foldl
            (fun code entry =>
              Renumber.renum_node f code entry.1 entry.2) acc) =
        some (Renumber.renum_instr f instr) := by
  intro entries
  induction entries with
  | nil =>
      intro acc _ hmem _
      simp at hmem
  | cons entry entries ih =>
      obtain ⟨k, i⟩ := entry
      intro acc hnodup hmem hfx
      cases hnodup with
      | cons hnot hnodup =>
      rcases List.mem_cons.mp hmem with hhead | htail
      · cases hhead
        simp only [List.foldl_cons]
        apply renum_foldl_preserve f y (Renumber.renum_instr f instr)
          entries (Renumber.renum_node f acc x instr)
        · intro k' i' hentry hfk'
          have hkx := f_inj k' x y hfk' hfx
          subst k'
          apply hnot
          exact List.mem_map.mpr ⟨(x, i'), hentry, rfl⟩
        · simp [Renumber.renum_node, hfx, PTree.gss]
      · simp only [List.foldl_cons]
        exact ih (Renumber.renum_node f acc k i) hnodup htail hfx

/-- `Renumberproof.renum_cfg_nodes`. -/
theorem renum_cfg_nodes (f : PTree.t Pos)
    (f_inj : ∀ x₁ x₂ y, PTree.get x₁ f = some y →
      PTree.get x₂ f = some y → x₁ = x₂)
    {c : RTL.code} {x y : Pos} {instr : RTL.Instruction}
    (hcode : PTree.get x c = some instr) (hnum : PTree.get x f = some y) :
    PTree.get y (Renumber.renum_cfg f c) =
      some (Renumber.renum_instr f instr) := by
  rw [Renumber.renum_cfg, PTree.fold_spec]
  exact renum_foldl_get f f_inj x y instr (PTree.elements c)
    (PTree.empty RTL.Instruction) (PTree.elements_keys_norepet c)
    (PTree.elements_correct c x instr hcode) hnum

/-- `Renumberproof.pnum`. -/
def pnum (f : RTL.Function) : PTree.t Pos :=
  Postorder.postorder (RTL.successors_map f) f.fn_entrypoint

/-- `Renumberproof.reach`. -/
def reach (f : RTL.Function) (pc : node) : Prop :=
  Postorder.Reachable (RTL.successors_map f) f.fn_entrypoint pc

/-- `Renumberproof.transf_function_at`. -/
theorem transf_function_at {f : RTL.Function} {pc : node}
    {instr : RTL.Instruction}
    (hcode : PTree.get pc f.fn_code = some instr)
    (hreach : reach f pc) :
    PTree.get (Renumber.renum_pc (pnum f) pc)
        (Renumber.transf_function f).fn_code =
      some (Renumber.renum_instr (pnum f) instr) := by
  rcases Postorder.postorder_correct
      (RTL.successors_map f) f.fn_entrypoint with ⟨hinj, hnumbered⟩
  change PTree.get (Renumber.renum_pc (pnum f) pc)
      (Renumber.renum_cfg (pnum f) f.fn_code) =
    some (Renumber.renum_instr (pnum f) instr)
  unfold Renumber.renum_pc
  cases hnum : PTree.get pc (pnum f) with
  | some pc' =>
      exact renum_cfg_nodes (pnum f) hinj hcode hnum
  | none =>
      have hpresent : PTree.get pc (RTL.successors_map f) ≠ none := by
        rw [RTL.successors_map, PTree.gmap1, hcode]
        simp
      exact (hnumbered pc hreach hpresent hnum).elim

/-- `Renumberproof.reach_succ`. -/
theorem reach_succ {f : RTL.Function} {pc : node}
    {instr : RTL.Instruction} {succ : node}
    (hcode : PTree.get pc f.fn_code = some instr)
    (hsucc : succ ∈ RTL.successors_instr instr)
    (hreach : reach f pc) : reach f succ := by
  unfold reach at hreach ⊢
  exact Postorder.Reachable.successor hreach
    (by rw [RTL.successors_map, PTree.gmap1, hcode]; rfl) hsucc

/-- `Renumberproof.match_frames`. -/
inductive match_frames : RTL.Stackframe → RTL.Stackframe → Prop where
  | match_frames_intro (res : reg) (f : RTL.Function) (sp : Val)
      (pc : node) (rs : regset) (hreach : reach f pc) :
      match_frames (.Stackframe res f sp pc rs)
        (.Stackframe res (Renumber.transf_function f) sp
          (Renumber.renum_pc (pnum f) pc) rs)

/-- `Renumberproof.match_states`. -/
inductive match_states : RTL.State → RTL.State → Prop where
  | match_regular_states (stack : List RTL.Stackframe) (f : RTL.Function)
      (sp : Val) (pc : node) (rs : regset) (m : Mem)
      (stack' : List RTL.Stackframe)
      (hstacks : ListForall2 match_frames stack stack')
      (hreach : reach f pc) :
      match_states (.State stack f sp pc rs m)
        (.State stack' (Renumber.transf_function f) sp
          (Renumber.renum_pc (pnum f) pc) rs m)
  | match_callstates (stack : List RTL.Stackframe) (f : RTL.fundef)
      (args : List Val) (m : Mem) (stack' : List RTL.Stackframe)
      (hstacks : ListForall2 match_frames stack stack') :
      match_states (.Callstate stack f args m)
        (.Callstate stack' (Renumber.transf_fundef f) args m)
  | match_returnstates (stack : List RTL.Stackframe) (v : Val) (m : Mem)
      (stack' : List RTL.Stackframe)
      (hstacks : ListForall2 match_frames stack stack') :
      match_states (.Returnstate stack v m) (.Returnstate stack' v m)

section Simulation

variable [ExternalCalls]
variable (prog tprog : RTL.program)
variable (TRANSL : match_prog prog tprog)
include TRANSL

/-- `Renumberproof.step_simulation`. -/
theorem step_simulation {S₁ S₂ : RTL.State} {t : Trace}
    (hstep : RTL.Step (Genv.globalenv prog) S₁ t S₂) :
    ∀ {S₁' : RTL.State}, match_states S₁ S₁' →
      ∃ S₂', RTL.Step (Genv.globalenv tprog) S₁' t S₂' ∧
        match_states S₂ S₂' := by
  cases hstep with
  | exec_Inop s f sp pc rs m pc' hcode =>
      intro S₁' hmatch
      cases hmatch with
      | match_regular_states _ _ _ _ _ _ stack' hstacks hreach =>
          have hcode' := transf_function_at hcode hreach
          simp only [Renumber.renum_instr] at hcode'
          refine ⟨.State stack' (Renumber.transf_function f) sp
            (Renumber.renum_pc (pnum f) pc') rs m, ?_, ?_⟩
          · exact RTL.Step.exec_Inop _ _ _ _ _ _ _ hcode'
          · exact .match_regular_states s f sp pc' rs m stack' hstacks
              (reach_succ hcode (by simp [RTL.successors_instr]) hreach)
  | exec_Iop s f sp pc rs m op args res pc' v hcode heval =>
      intro S₁' hmatch
      cases hmatch with
      | match_regular_states _ _ _ _ _ _ stack' hstacks hreach =>
          have hcode' := transf_function_at hcode hreach
          simp only [Renumber.renum_instr] at hcode'
          have heval' : eval_operation (Genv.globalenv tprog) sp op
              (rs ## args) m = some v := by
            rw [eval_operation_preserved (Genv.globalenv prog)
              (Genv.globalenv tprog)
              (symbols_preserved prog tprog TRANSL)]
            exact heval
          refine ⟨.State stack' (Renumber.transf_function f) sp
            (Renumber.renum_pc (pnum f) pc') (rs # res <- v) m, ?_, ?_⟩
          · exact RTL.Step.exec_Iop _ _ _ _ _ _ _ _ _ _ _ hcode' heval'
          · exact .match_regular_states s f sp pc' (rs # res <- v) m
              stack' hstacks
              (reach_succ hcode (by simp [RTL.successors_instr]) hreach)
  | exec_Iload s f sp pc rs m chunk addr args dst pc' a v
      hcode haddr hload =>
      intro S₁' hmatch
      cases hmatch with
      | match_regular_states _ _ _ _ _ _ stack' hstacks hreach =>
          have hcode' := transf_function_at hcode hreach
          simp only [Renumber.renum_instr] at hcode'
          have haddr' : eval_addressing (Genv.globalenv tprog) sp addr
              (rs ## args) = some a := by
            rw [eval_addressing_preserved (Genv.globalenv prog)
              (Genv.globalenv tprog)
              (symbols_preserved prog tprog TRANSL)]
            exact haddr
          refine ⟨.State stack' (Renumber.transf_function f) sp
            (Renumber.renum_pc (pnum f) pc') (rs # dst <- v) m, ?_, ?_⟩
          · exact RTL.Step.exec_Iload _ _ _ _ _ _ _ _ _ _ _ _ _
              hcode' haddr' hload
          · exact .match_regular_states s f sp pc' (rs # dst <- v) m
              stack' hstacks
              (reach_succ hcode (by simp [RTL.successors_instr]) hreach)
  | exec_Istore s f sp pc rs m chunk addr args src pc' a m'
      hcode haddr hstore =>
      intro S₁' hmatch
      cases hmatch with
      | match_regular_states _ _ _ _ _ _ stack' hstacks hreach =>
          have hcode' := transf_function_at hcode hreach
          simp only [Renumber.renum_instr] at hcode'
          have haddr' : eval_addressing (Genv.globalenv tprog) sp addr
              (rs ## args) = some a := by
            rw [eval_addressing_preserved (Genv.globalenv prog)
              (Genv.globalenv tprog)
              (symbols_preserved prog tprog TRANSL)]
            exact haddr
          refine ⟨.State stack' (Renumber.transf_function f) sp
            (Renumber.renum_pc (pnum f) pc') rs m', ?_, ?_⟩
          · exact RTL.Step.exec_Istore _ _ _ _ _ _ _ _ _ _ _ _ _
              hcode' haddr' hstore
          · exact .match_regular_states s f sp pc' rs m' stack' hstacks
              (reach_succ hcode (by simp [RTL.successors_instr]) hreach)
  | exec_Icall s f sp pc rs m sig ros args res pc' fd hcode hfind hsig =>
      intro S₁' hmatch
      cases hmatch with
      | match_regular_states _ _ _ _ _ _ stack' hstacks hreach =>
          have hcode' := transf_function_at hcode hreach
          simp only [Renumber.renum_instr] at hcode'
          have hfind' := find_function_translated prog tprog TRANSL hfind
          have hsig' : RTL.funsig (Renumber.transf_fundef fd) = sig :=
            (sig_preserved fd).trans hsig
          let frame' := RTL.Stackframe.Stackframe res
            (Renumber.transf_function f) sp
            (Renumber.renum_pc (pnum f) pc') rs
          refine ⟨.Callstate (frame' :: stack')
            (Renumber.transf_fundef fd) (rs ## args) m, ?_, ?_⟩
          · exact RTL.Step.exec_Icall _ _ _ _ _ _ _ _ _ _ _ _
              hcode' hfind' hsig'
          · apply match_states.match_callstates
            exact ListForall2.cons
              (.match_frames_intro res f sp pc' rs
                (reach_succ hcode (by simp [RTL.successors_instr]) hreach))
              hstacks
  | exec_Itailcall s f stackBlock pc rs m sig ros args fd m'
      hcode hfind hsig hfree =>
      intro S₁' hmatch
      cases hmatch with
      | match_regular_states _ _ _ _ _ _ stack' hstacks hreach =>
          have hcode' := transf_function_at hcode hreach
          simp only [Renumber.renum_instr] at hcode'
          have hfind' := find_function_translated prog tprog TRANSL hfind
          have hsig' : RTL.funsig (Renumber.transf_fundef fd) = sig :=
            (sig_preserved fd).trans hsig
          refine ⟨.Callstate stack' (Renumber.transf_fundef fd)
            (rs ## args) m', ?_, ?_⟩
          · exact RTL.Step.exec_Itailcall _ _ _ _ _ _ _ _ _ _ _
              hcode' hfind' hsig' (by simpa [Renumber.transf_function] using hfree)
          · exact .match_callstates s fd (rs ## args) m' stack' hstacks
  | exec_Ibuiltin s f sp pc rs m ef args res pc' vargs t vres m'
      hcode hargs hext =>
      intro S₁' hmatch
      cases hmatch with
      | match_regular_states _ _ _ _ _ _ stack' hstacks hreach =>
          have hcode' := transf_function_at hcode hreach
          simp only [Renumber.renum_instr] at hcode'
          have hargs' := eval_builtin_args_preserved
            (symbols_preserved prog tprog TRANSL) hargs
          have hext' := external_call_symbols_preserved ef
            (Genv.to_senv (Genv.globalenv prog))
            (Genv.to_senv (Genv.globalenv tprog)) vargs m t vres m'
            (senv_preserved prog tprog TRANSL) hext
          refine ⟨.State stack' (Renumber.transf_function f) sp
            (Renumber.renum_pc (pnum f) pc')
            (regmap_setres res vres rs) m', ?_, ?_⟩
          · exact RTL.Step.exec_Ibuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _
              hcode' hargs' hext'
          · exact .match_regular_states s f sp pc'
              (regmap_setres res vres rs) m' stack' hstacks
              (reach_succ hcode (by simp [RTL.successors_instr]) hreach)
  | exec_Icond s f sp pc rs m cond args ifso ifnot b pc'
      hcode heval hpc =>
      intro S₁' hmatch
      cases hmatch with
      | match_regular_states _ _ _ _ _ _ stack' hstacks hreach =>
          have hcode' := transf_function_at hcode hreach
          simp only [Renumber.renum_instr] at hcode'
          have hpc' : Renumber.renum_pc (pnum f) pc' =
              (if b then Renumber.renum_pc (pnum f) ifso
                else Renumber.renum_pc (pnum f) ifnot) := by
            subst pc'
            cases b <;> rfl
          refine ⟨.State stack' (Renumber.transf_function f) sp
            (Renumber.renum_pc (pnum f) pc') rs m, ?_, ?_⟩
          · exact RTL.Step.exec_Icond _ _ _ _ _ _ _ _ _ _ _ _
              hcode' heval hpc'
          · exact .match_regular_states s f sp pc' rs m stack' hstacks
              (reach_succ hcode (by
                subst pc'
                cases b <;> simp [RTL.successors_instr]) hreach)
  | exec_Ijumptable s f sp pc rs m arg table n pc'
      hcode harg hnth =>
      intro S₁' hmatch
      cases hmatch with
      | match_regular_states _ _ _ _ _ _ stack' hstacks hreach =>
          have hcode' := transf_function_at hcode hreach
          simp only [Renumber.renum_instr] at hcode'
          have hnth' : list_nth_z (table.map (Renumber.renum_pc (pnum f)))
              (I32.unsigned n) = some (Renumber.renum_pc (pnum f) pc') := by
            rw [list_nth_z_map, hnth]
            rfl
          refine ⟨.State stack' (Renumber.transf_function f) sp
            (Renumber.renum_pc (pnum f) pc') rs m, ?_, ?_⟩
          · exact RTL.Step.exec_Ijumptable _ _ _ _ _ _ _ _ _ _
              hcode' harg hnth'
          · exact .match_regular_states s f sp pc' rs m stack' hstacks
              (reach_succ hcode
                (by simpa [RTL.successors_instr] using list_nth_z_in hnth)
                hreach)
  | exec_Ireturn s f stackBlock pc rs m result m' hcode hfree =>
      intro S₁' hmatch
      cases hmatch with
      | match_regular_states _ _ _ _ _ _ stack' hstacks hreach =>
          have hcode' := transf_function_at hcode hreach
          simp only [Renumber.renum_instr] at hcode'
          refine ⟨.Returnstate stack' (regmap_optget result .Vundef rs) m',
            ?_, ?_⟩
          · exact RTL.Step.exec_Ireturn _ _ _ _ _ _ _ _
              hcode' (by simpa [Renumber.transf_function] using hfree)
          · exact .match_returnstates s (regmap_optget result .Vundef rs)
              m' stack' hstacks
  | exec_function_internal s f args m m' stackBlock hargs halloc =>
      intro S₁' hmatch
      cases hmatch with
      | match_callstates _ _ _ _ stack' hstacks =>
          have hreach : reach f f.fn_entrypoint := Postorder.Reachable.root
          refine ⟨.State stack' (Renumber.transf_function f)
            (.Vptr stackBlock POfs.zero)
            (Renumber.renum_pc (pnum f) f.fn_entrypoint)
            (RTL.init_regs args f.fn_params) m', ?_, ?_⟩
          · exact RTL.Step.exec_function_internal _ _ _ _ _ _
              (by simpa [Renumber.transf_function] using hargs)
              (by simpa [Renumber.transf_function] using halloc)
          · exact .match_regular_states s f (.Vptr stackBlock POfs.zero)
              f.fn_entrypoint (RTL.init_regs args f.fn_params) m'
              stack' hstacks hreach
  | exec_function_external s ef args res t m m' hext =>
      intro S₁' hmatch
      cases hmatch with
      | match_callstates _ _ _ _ stack' hstacks =>
          have hext' := external_call_symbols_preserved ef
            (Genv.to_senv (Genv.globalenv prog))
            (Genv.to_senv (Genv.globalenv tprog)) args m t res m'
            (senv_preserved prog tprog TRANSL) hext
          refine ⟨.Returnstate stack' res m', ?_, ?_⟩
          · exact RTL.Step.exec_function_external _ _ _ _ _ _ _ hext'
          · exact .match_returnstates s res m' stack' hstacks
  | exec_return res f sp pc rs s vres m =>
      intro S₁' hmatch
      cases hmatch with
      | match_returnstates _ _ _ stack' hstacks =>
          cases hstacks with
          | @cons _ targetFrame _ targetStack hframe hstacks =>
              cases hframe with
              | match_frames_intro _ _ _ _ _ hreach =>
                  refine ⟨.State targetStack (Renumber.transf_function f) sp
                    (Renumber.renum_pc (pnum f) pc)
                    (rs # res <- vres) m, ?_, ?_⟩
                  · exact RTL.Step.exec_return _ _ _ _ _ _ _ _
                  · exact .match_regular_states s f sp pc
                      (rs # res <- vres) m targetStack hstacks hreach

omit [ExternalCalls] in
/-- `Renumberproof.transf_initial_states`. -/
theorem transf_initial_states {S₁ : RTL.State}
    (hinit : RTL.InitialState prog S₁) :
    ∃ S₂, RTL.InitialState tprog S₂ ∧ match_states S₁ S₂ := by
  cases hinit with
  | initial_state_intro b f m₀ hmem hsymbol hfun hsig =>
      refine ⟨.Callstate [] (Renumber.transf_fundef f) [] m₀, ?_, ?_⟩
      · apply RTL.InitialState.initial_state_intro b
          (Renumber.transf_fundef f) m₀
        · exact Genv.init_mem_transf Renumber.transf_fundef TRANSL hmem
        · rw [match_program_main TRANSL,
            symbols_preserved prog tprog TRANSL]
          exact hsymbol
        · exact function_ptr_translated prog tprog TRANSL hfun
        · exact (sig_preserved f).trans hsig
      · exact .match_callstates [] f [] m₀ [] .nil

omit TRANSL [ExternalCalls] in
/-- `Renumberproof.transf_final_states`. -/
theorem transf_final_states {S₁ S₂ : RTL.State} {r : Int32}
    (hmatch : match_states S₁ S₂)
    (hfinal : RTL.FinalState S₁ r) : RTL.FinalState S₂ r := by
  cases hfinal with
  | final_state_intro result m =>
      cases hmatch with
      | match_returnstates _ _ _ stack' hstacks =>
          cases hstacks
          exact .final_state_intro r m

/-- `Renumberproof.transf_program_correct`. -/
theorem transf_program_correct :
    Smallstep.ForwardSimulation (RTL.semantics prog) (RTL.semantics tprog) := by
  apply Smallstep.forward_simulation_step
  · exact (senv_preserved prog tprog TRANSL).2.1
  · exact fun _ hinit => transf_initial_states prog tprog TRANSL hinit
  · exact fun _ _ _ hmatch hfinal => transf_final_states hmatch hfinal
  · exact fun _ _ _ hstep _ hmatch =>
      step_simulation prog tprog TRANSL hstep hmatch

end Simulation

end Renumberproof
end LCC
