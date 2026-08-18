/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Linearizeproof.v`.
-/
import LCC.Backend.Linearize

namespace LCC
namespace Linearizeproof

/-- `Linearizeproof.match_prog`. -/
def match_prog [Linearize.EnumerationOracle]
    (p : LTL.program) (tp : Linear.program) : Prop :=
  match_program
    (fun _ f tf => Linearize.transf_fundef f = .ok tf) Eq p tp

/-- `Linearizeproof.transf_program_match`. -/
theorem transf_program_match [Linearize.EnumerationOracle]
    {p : LTL.program} {tp : Linear.program}
    (h : Linearize.transf_program p = .ok tp) : match_prog p tp := by
  exact match_transform_partial_program Linearize.transf_fundef p tp h

section Linearization

variable [Linearize.EnumerationOracle]
variable (prog : LTL.program) (tprog : Linear.program)
variable (TRANSF : match_prog prog tprog)
include TRANSF

private abbrev ge := Genv.globalenv prog
private abbrev tge := Genv.globalenv tprog

/-- `Linearizeproof.functions_translated`. -/
theorem functions_translated {v : Val} {f : LTL.fundef}
    (h : Genv.find_funct (ge prog) v = some f) :
    ∃ tf, Genv.find_funct (tge tprog) v = some tf ∧
      Linearize.transf_fundef f = .ok tf := by
  exact Genv.find_funct_transf_partial Linearize.transf_fundef TRANSF h

/-- `Linearizeproof.function_ptr_translated`. -/
theorem function_ptr_translated {b : Block} {f : LTL.fundef}
    (h : Genv.find_funct_ptr (ge prog) b = some f) :
    ∃ tf, Genv.find_funct_ptr (tge tprog) b = some tf ∧
      Linearize.transf_fundef f = .ok tf := by
  exact Genv.find_funct_ptr_transf_partial Linearize.transf_fundef TRANSF h

/-- `Linearizeproof.symbols_preserved`. -/
theorem symbols_preserved (id : Ident) :
    Genv.find_symbol (tge tprog) id = Genv.find_symbol (ge prog) id := by
  exact Genv.find_symbol_transf_partial Linearize.transf_fundef TRANSF id

/-- `Linearizeproof.senv_preserved`. -/
theorem senv_preserved :
    Senv.equiv (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog)) := by
  exact Genv.senv_transf_partial Linearize.transf_fundef TRANSF

omit TRANSF in
/-- `Linearizeproof.sig_preserved`. -/
theorem sig_preserved {f : LTL.fundef} {tf : Linear.fundef}
    (h : Linearize.transf_fundef f = .ok tf) :
    Linear.funsig tf = LTL.funsig f := by
  cases f with
  | Internal fn =>
      simp only [Linearize.transf_fundef, transf_partial_fundef] at h
      cases hfn : Linearize.transf_function fn with
      | error msg => simp [hfn] at h
      | ok tfn =>
          simp [hfn] at h
          cases h
          simp only [Linearize.transf_function] at hfn
          cases henum : Linearize.enumerate fn with
          | error msg => simp [henum] at hfn
          | ok enum =>
              simp [henum] at hfn
              cases hfn
              rfl
  | External ef =>
      simp only [Linearize.transf_fundef, transf_partial_fundef] at h
      cases h
      rfl

omit TRANSF in
/-- `Linearizeproof.stacksize_preserved`. -/
theorem stacksize_preserved {f : LTL.Function} {tf : Linear.Function}
    (h : Linearize.transf_function f = .ok tf) :
    tf.fn_stacksize = f.fn_stacksize := by
  simp only [Linearize.transf_function] at h
  cases henum : Linearize.enumerate f with
  | error msg => simp [henum] at h
  | ok enum =>
      simp [henum] at h
      cases h
      rfl

/-- `Linearizeproof.find_function_translated`. -/
theorem find_function_translated {ros : Sum mreg Ident}
    {ls : LTL.locset} {f : LTL.fundef}
    (h : LTL.find_function (ge prog) ros ls = some f) :
    ∃ tf, Linear.find_function (tge tprog) ros ls = some tf ∧
      Linearize.transf_fundef f = .ok tf := by
  cases ros with
  | inl r =>
      exact functions_translated prog tprog TRANSF h
  | inr id =>
      simp only [LTL.find_function, Linear.find_function] at h ⊢
      rw [symbols_preserved prog tprog TRANSF id]
      cases hs : Genv.find_symbol (ge prog) id with
      | none => simp [hs] at h
      | some b =>
          simp only [hs] at h
          exact function_ptr_translated prog tprog TRANSF h

/-! ## Correctness of reachability analysis -/

omit TRANSF [Linearize.EnumerationOracle] in
/-- `Linearizeproof.reachable_entrypoint`. -/
theorem reachable_entrypoint (f : LTL.Function) :
    PMap.get f.fn_entrypoint (Linearize.reachable f) = true := by
  unfold Linearize.reachable
  cases haux : Linearize.reachable_aux f with
  | none => exact PMap.gi f.fn_entrypoint true
  | some reach =>
      have hfix := haux
      unfold Linearize.reachable_aux at hfix
      have hge := DataflowSolver.fixpoint_entry
        (f.fn_code) LTL.successors_block (fun _ reachable => reachable)
        f.fn_entrypoint true reach hfix
      change PMap.get f.fn_entrypoint reach = true ∨
        PMap.get f.fn_entrypoint reach = true at hge
      exact hge.elim id id

omit TRANSF [Linearize.EnumerationOracle] in
/-- `Linearizeproof.reachable_successors`. -/
theorem reachable_successors {f : LTL.Function} {pc pc' : LTL.node}
    {block : LTL.bblock}
    (hcode : PTree.get pc f.fn_code = some block)
    (hsucc : pc' ∈ LTL.successors_block block)
    (hreach : PMap.get pc (Linearize.reachable f) = true) :
    PMap.get pc' (Linearize.reachable f) = true := by
  unfold Linearize.reachable at hreach ⊢
  cases haux : Linearize.reachable_aux f with
  | none =>
      simpa only [haux] using PMap.gi pc' true
  | some reach =>
      simp only [haux] at hreach ⊢
      have hfix := haux
      unfold Linearize.reachable_aux at hfix
      have hge := DataflowSolver.fixpoint_solution
        f.fn_code LTL.successors_block (fun _ reachable => reachable)
        f.fn_entrypoint true reach pc block pc' hfix hcode hsucc
        (fun _ => rfl)
      change PMap.get pc' reach = PMap.get pc reach ∨
        PMap.get pc' reach = true at hge
      rw [hreach] at hge
      exact hge.elim id id

/-! ## Properties of node enumeration -/

omit TRANSF [Linearize.EnumerationOracle] in
/-- `Linearizeproof.nodeset_of_list_correct`. -/
theorem nodeset_of_list_correct {l : List LTL.node}
    {s s' : Linearize.Nodeset}
    (h : Linearize.nodeset_of_list l s = .ok s') :
    ListNorepet l ∧
      (∀ pc, FSetAVLplus.In pc s' ↔
        FSetAVLplus.In pc s ∨ pc ∈ l) ∧
      (∀ pc, pc ∈ l → ¬ FSetAVLplus.In pc s) := by
  induction l generalizing s s' with
  | nil =>
      simp only [Linearize.nodeset_of_list] at h
      cases h
      exact ⟨ListNorepet.nil, fun _ => by simp,
        fun _ hmem => by simp at hmem⟩
  | cons a l ih =>
      simp only [Linearize.nodeset_of_list] at h
      cases hm : FSetAVLplus.mem a s with
      | true => simp [hm] at h
      | false =>
          simp only [hm, Bool.false_eq_true, if_false] at h
          obtain ⟨hnodup, hmembers, hfresh⟩ := ih h
          have ha_notin : a ∉ l := by
            intro hal
            exact hfresh a hal
              ((FSetAVLplus.in_add (x := a) (y := a) (s := s)).mpr
                (Or.inl rfl))
          refine ⟨ListNorepet.cons ha_notin hnodup, ?_, ?_⟩
          · intro pc
            rw [hmembers, FSetAVLplus.in_add]
            constructor
            · intro hmem
              rcases hmem with (heq | hs) | hl
              · exact Or.inr (by subst pc; exact List.Mem.head _)
              · exact Or.inl hs
              · exact Or.inr (List.mem_cons_of_mem a hl)
            · intro hmem'
              rcases hmem' with hs | hmem
              · exact Or.inl (Or.inr hs)
              · rcases List.mem_cons.mp hmem with rfl | hl
                · exact Or.inl (Or.inl rfl)
                · exact Or.inr hl
          · intro pc hmem hs
            rcases List.mem_cons.mp hmem with rfl | hl
            · have htrue := FSetAVLplus.mem_1 hs
              rw [hm] at htrue
              contradiction
            · exact hfresh pc hl
                ((FSetAVLplus.in_add (x := a) (y := pc) (s := s)).mpr
                  (Or.inr hs))

omit TRANSF [Linearize.EnumerationOracle] in
private theorem check_reachable_fold_correct
    (reach : PMap.t Bool) (s : Linearize.Nodeset) :
    ∀ (entries : List (LTL.node × LTL.bblock)) (ok : Bool),
      entries.foldl
          (fun acc p => Linearize.check_reachable_aux reach s acc p.1 p.2)
          ok = true →
      ok = true ∧
        ∀ pc block, (pc, block) ∈ entries →
          PMap.get pc reach = true → FSetAVLplus.In pc s := by
  intro entries
  induction entries with
  | nil =>
      intro ok h
      exact ⟨h, fun _ _ hmem => by simp at hmem⟩
  | cons entry entries ih =>
      obtain ⟨pc₁, block₁⟩ := entry
      intro ok hfold
      simp only [List.foldl_cons] at hfold
      obtain ⟨haux, htail⟩ := ih _ hfold
      have hok : ok = true := by
        unfold Linearize.check_reachable_aux at haux
        cases hr : PMap.get pc₁ reach with
        | false => simpa [hr] using haux
        | true =>
            simp only [hr, if_true] at haux
            exact (Bool.and_eq_true_iff.mp haux).1
      refine ⟨hok, ?_⟩
      intro pc block hmem hreach
      rcases List.mem_cons.mp hmem with hhead | htailmem
      · cases hhead
        unfold Linearize.check_reachable_aux at haux
        rw [hreach] at haux
        exact FSetAVLplus.mem_2
          (Bool.and_eq_true_iff.mp haux).2
      · exact htail pc block htailmem hreach

omit TRANSF [Linearize.EnumerationOracle] in
/-- `Linearizeproof.check_reachable_correct`. -/
theorem check_reachable_correct {f : LTL.Function} {reach : PMap.t Bool}
    {s : Linearize.Nodeset} {pc : LTL.node} {block : LTL.bblock}
    (hcheck : Linearize.check_reachable f reach s = true)
    (hcode : PTree.get pc f.fn_code = some block)
    (hreach : PMap.get pc reach = true) : FSetAVLplus.In pc s := by
  unfold Linearize.check_reachable at hcheck
  rw [PTree.fold_spec] at hcheck
  exact (check_reachable_fold_correct reach s (PTree.elements f.fn_code)
    true hcheck).2 pc block (PTree.elements_correct _ _ _ hcode) hreach

omit TRANSF in
/-- `Linearizeproof.enumerate_complete`. -/
theorem enumerate_complete {f : LTL.Function} {enum : List LTL.node}
    {pc : LTL.node} {block : LTL.bblock}
    (henum : Linearize.enumerate f = .ok enum)
    (hcode : PTree.get pc f.fn_code = some block)
    (hreach : PMap.get pc (Linearize.reachable f) = true) : pc ∈ enum := by
  simp only [Linearize.enumerate] at henum
  let reach := Linearize.reachable f
  let proposed := Linearize.enumerate_aux f reach
  cases hs : Linearize.nodeset_of_list proposed FSetAVLplus.empty with
  | error msg => simp [reach, proposed, hs] at henum
  | ok nodes =>
      cases hc : Linearize.check_reachable f reach nodes with
      | false => simp [reach, proposed, hs, hc] at henum
      | true =>
          simp [reach, proposed, hs, hc] at henum
          cases henum
          have hin := check_reachable_correct hc hcode hreach
          have hmembers := (nodeset_of_list_correct hs).2.1 pc
          exact (hmembers.mp hin).elim
            (fun hempty => (FSetAVLplus.in_empty pc hempty).elim) id

omit TRANSF in
/-- `Linearizeproof.enumerate_norepet`. -/
theorem enumerate_norepet {f : LTL.Function} {enum : List LTL.node}
    (henum : Linearize.enumerate f = .ok enum) : ListNorepet enum := by
  simp only [Linearize.enumerate] at henum
  let reach := Linearize.reachable f
  let proposed := Linearize.enumerate_aux f reach
  cases hs : Linearize.nodeset_of_list proposed FSetAVLplus.empty with
  | error msg => simp [reach, proposed, hs] at henum
  | ok nodes =>
      cases hc : Linearize.check_reachable f reach nodes with
      | false => simp [reach, proposed, hs, hc] at henum
      | true =>
          simp [reach, proposed, hs, hc] at henum
          cases henum
          exact (nodeset_of_list_correct hs).1

/-! ## Properties related to labels -/

/-- `Linearizeproof.unique_labels`. -/
def unique_labels : Linear.code → Prop
  | [] => True
  | .Llabel lbl :: code => .Llabel lbl ∉ code ∧ unique_labels code
  | _ :: code => unique_labels code

omit TRANSF [Linearize.EnumerationOracle] in
private theorem suffix_cons_cases {A : Type} {a b : A} {l₁ l₂ : List A}
    (h : a :: l₁ <:+ b :: l₂) :
    (a = b ∧ l₁ = l₂) ∨ a :: l₁ <:+ l₂ := by
  rcases h with ⟨pre, hp⟩
  cases pre with
  | nil =>
      simp only [List.nil_append] at hp
      injection hp with hab hl
      exact Or.inl ⟨hab, hl⟩
  | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at hp
      exact Or.inr ⟨xs, hp.2⟩

omit TRANSF [Linearize.EnumerationOracle] in
private theorem unique_labels_tail {instr : Linear.Instruction}
    {code : Linear.code} (h : unique_labels (instr :: code)) :
    unique_labels code := by
  cases instr with
  | Llabel => exact h.2
  | _ => exact h

omit TRANSF [Linearize.EnumerationOracle] in
/-- `Linearizeproof.find_label_unique`. -/
theorem find_label_unique {lbl : Linear.label} {c₁ c₂ c₃ : Linear.code}
    (htail : .Llabel lbl :: c₁ <:+ c₂)
    (huniq : unique_labels c₂)
    (hfind : Linear.find_label lbl c₂ = some c₃) : c₁ = c₃ := by
  induction c₂ generalizing c₁ c₃ with
  | nil => simp [List.IsSuffix] at htail
  | cons instr code ih =>
      rcases suffix_cons_cases htail with hexact | htail'
      · rcases hexact with ⟨heq, hcode⟩
        subst instr
        simp [Linear.find_label, Linear.is_label] at hfind
        cases hfind
        exact hcode
      · cases hi : Linear.is_label lbl instr with
        | true =>
            have heq : instr = .Llabel lbl := by
              simpa [hi] using Linear.is_label_correct lbl instr
            subst instr
            exact (huniq.1
              (List.IsSuffix.mem (List.Mem.head c₁) htail')).elim
        | false =>
            simp only [Linear.find_label, hi, Bool.false_eq_true, if_false]
              at hfind
            exact ih htail' (unique_labels_tail huniq) hfind

omit TRANSF [Linearize.EnumerationOracle] in
/-- `Linearizeproof.starts_with_correct`. -/
theorem starts_with_correct [ExternalCalls]
    {lbl : Linear.label} {c₁ c₂ c₃ : Linear.code}
    {stack : List Linear.Stackframe} {f : Linear.Function}
    {sp : Val} {ls : Linear.locset} {m : Mem}
    (htail : c₁ <:+ c₂) (huniq : unique_labels c₂)
    (hstarts : Linearize.starts_with lbl c₁ = true)
    (hfind : Linear.find_label lbl c₂ = some c₃) :
    Smallstep.Plus Linear.Step (tge tprog)
      (.State stack f sp c₁ ls m) E0 (.State stack f sp c₃ ls m) := by
  induction c₁ with
  | nil => simp [Linearize.starts_with] at hstarts
  | cons instr code ih =>
      cases instr with
      | Llabel lbl' =>
          simp only [Linearize.starts_with] at hstarts
          by_cases heq : lbl = lbl'
          · subst lbl'
            have hcode : code = c₃ :=
              find_label_unique htail huniq hfind
            subst c₃
            exact Smallstep.plus_one Linear.Step
              (Linear.Step.exec_Llabel stack f sp lbl code ls m)
          · simp only [heq, if_false] at hstarts
            apply Smallstep.Plus.left
              (Linear.Step.exec_Llabel stack f sp lbl' code ls m)
              (Smallstep.plus_star Linear.Step
                (ih ((List.suffix_cons (.Llabel lbl') code).trans htail)
                  hstarts))
            rfl
      | _ => simp [Linearize.starts_with] at hstarts

omit TRANSF [Linearize.EnumerationOracle] in
/-- `Linearizeproof.find_label_add_branch`. -/
theorem find_label_add_branch (lbl succ : Linear.label) (code : Linear.code) :
    Linear.find_label lbl (Linearize.add_branch succ code) =
      Linear.find_label lbl code := by
  unfold Linearize.add_branch
  cases Linearize.starts_with succ code <;> rfl

omit TRANSF [Linearize.EnumerationOracle] in
/-- `Linearizeproof.find_label_lin_block`. -/
theorem find_label_lin_block (lbl : Linear.label) (code : Linear.code) :
    ∀ block : LTL.bblock,
      Linear.find_label lbl (Linearize.linearize_block block code) =
        Linear.find_label lbl code := by
  intro block
  induction block with
  | nil => rfl
  | cons instr block ih =>
      cases instr with
      | Lcond cond args ifso ifnot =>
          cases hstarts : Linearize.starts_with ifso code <;>
            simp [Linearize.linearize_block, hstarts, Linear.find_label,
              Linear.is_label, find_label_add_branch]
      | _ =>
          simp [Linearize.linearize_block, Linear.find_label, Linear.is_label,
            ih, find_label_add_branch]

omit TRANSF [Linearize.EnumerationOracle] in
/-- `Linearizeproof.linearize_body_cons`. -/
theorem linearize_body_cons (f : LTL.Function) (pc : LTL.node)
    (enum : List LTL.node) :
    Linearize.linearize_body f (pc :: enum) =
      match PTree.get pc f.fn_code with
      | none => Linearize.linearize_body f enum
      | some block => .Llabel pc ::
          Linearize.linearize_block block (Linearize.linearize_body f enum) := by
  rfl

omit TRANSF [Linearize.EnumerationOracle] in
/-- `Linearizeproof.find_label_lin_rec`. -/
theorem find_label_lin_rec {f : LTL.Function} {enum : List LTL.node}
    {pc : LTL.node} {block : LTL.bblock}
    (hmem : pc ∈ enum) (hcode : PTree.get pc f.fn_code = some block) :
    ∃ code, Linear.find_label pc (Linearize.linearize_body f enum) =
      some (Linearize.linearize_block block code) := by
  induction enum with
  | nil => simp at hmem
  | cons head enum ih =>
      rw [linearize_body_cons]
      by_cases heq : head = pc
      · subst head
        rw [hcode]
        refine ⟨Linearize.linearize_body f enum, ?_⟩
        simp [Linear.find_label, Linear.is_label]
      · have htail : pc ∈ enum :=
          (List.mem_cons.mp hmem).resolve_left (fun h => heq h.symm)
        obtain ⟨code, hfind⟩ := ih htail
        refine ⟨code, ?_⟩
        cases hhead : PTree.get head f.fn_code with
        | none => exact hfind
        | some headBlock =>
            simp only [Linear.find_label, Linear.is_label]
            rw [if_neg (by simpa [eq_comm] using heq)]
            rw [find_label_lin_block]
            exact hfind

omit TRANSF in
/-- `Linearizeproof.find_label_lin`. -/
theorem find_label_lin {f : LTL.Function} {tf : Linear.Function}
    {pc : LTL.node} {block : LTL.bblock}
    (htrans : Linearize.transf_function f = .ok tf)
    (hcode : PTree.get pc f.fn_code = some block)
    (hreach : PMap.get pc (Linearize.reachable f) = true) :
    ∃ code, Linear.find_label pc tf.fn_code =
      some (Linearize.linearize_block block code) := by
  simp only [Linearize.transf_function] at htrans
  cases henum : Linearize.enumerate f with
  | error msg => simp [henum] at htrans
  | ok enum =>
      simp [henum] at htrans
      cases htrans
      rw [find_label_add_branch]
      exact find_label_lin_rec (enumerate_complete henum hcode hreach) hcode

omit TRANSF in
/-- `Linearizeproof.find_label_lin_inv`. -/
theorem find_label_lin_inv {f : LTL.Function} {tf : Linear.Function}
    {pc : LTL.node} {block : LTL.bblock} {code : Linear.code}
    (htrans : Linearize.transf_function f = .ok tf)
    (hcode : PTree.get pc f.fn_code = some block)
    (hreach : PMap.get pc (Linearize.reachable f) = true)
    (hfind : Linear.find_label pc tf.fn_code = some code) :
    ∃ code', code = Linearize.linearize_block block code' := by
  obtain ⟨code', hfind'⟩ := find_label_lin htrans hcode hreach
  rw [hfind] at hfind'
  cases hfind'
  exact ⟨code', rfl⟩

omit TRANSF [Linearize.EnumerationOracle] in
/-- `Linearizeproof.label_in_add_branch`. -/
theorem label_in_add_branch {lbl succ : Linear.label} {code : Linear.code}
    (h : Linear.Instruction.Llabel lbl ∈ Linearize.add_branch succ code) :
    Linear.Instruction.Llabel lbl ∈ code := by
  unfold Linearize.add_branch at h
  cases hs : Linearize.starts_with succ code with
  | false => simpa [hs] using h
  | true => simpa [hs] using h

omit TRANSF [Linearize.EnumerationOracle] in
/-- `Linearizeproof.label_in_lin_block`. -/
theorem label_in_lin_block {lbl : Linear.label} {code : Linear.code} :
    ∀ {block : LTL.bblock},
      Linear.Instruction.Llabel lbl ∈
        Linearize.linearize_block block code →
      Linear.Instruction.Llabel lbl ∈ code := by
  intro block
  induction block with
  | nil => exact id
  | cons instr block ih =>
      intro hin
      cases instr with
      | Lop op args res =>
          exact ih (by simpa [Linearize.linearize_block] using hin)
      | Lload chunk addr args dst =>
          exact ih (by simpa [Linearize.linearize_block] using hin)
      | Lgetstack sl ofs ty dst =>
          exact ih (by simpa [Linearize.linearize_block] using hin)
      | Lsetstack src sl ofs ty =>
          exact ih (by simpa [Linearize.linearize_block] using hin)
      | Lstore chunk addr args src =>
          exact ih (by simpa [Linearize.linearize_block] using hin)
      | Lcall sig ros =>
          exact ih (by simpa [Linearize.linearize_block] using hin)
      | Ltailcall sig ros => simpa [Linearize.linearize_block] using hin
      | Lbuiltin ef args res =>
          exact ih (by simpa [Linearize.linearize_block] using hin)
      | Lbranch succ =>
          exact label_in_add_branch (by
            simpa [Linearize.linearize_block] using hin)
      | Lcond cond args ifso ifnot =>
          cases hs : Linearize.starts_with ifso code
          · exact label_in_add_branch (by
              simpa [Linearize.linearize_block, hs] using hin)
          · exact label_in_add_branch (by
              simpa [Linearize.linearize_block, hs] using hin)
      | Ljumptable arg table => simpa [Linearize.linearize_block] using hin
      | Lreturn => simpa [Linearize.linearize_block] using hin

omit TRANSF [Linearize.EnumerationOracle] in
/-- `Linearizeproof.label_in_lin_rec`. -/
theorem label_in_lin_rec {f : LTL.Function} {lbl : Linear.label}
    {enum : List LTL.node}
    (h : Linear.Instruction.Llabel lbl ∈ Linearize.linearize_body f enum) :
    lbl ∈ enum := by
  induction enum with
  | nil => simp [Linearize.linearize_body] at h
  | cons head enum ih =>
      rw [linearize_body_cons] at h
      cases hcode : PTree.get head f.fn_code with
      | none =>
          simp only [hcode] at h
          exact List.mem_cons_of_mem head (ih h)
      | some block =>
          simp only [hcode] at h
          rcases List.mem_cons.mp h with heq | htail
          · injection heq with heq'
            subst head
            exact List.Mem.head _
          · exact List.mem_cons_of_mem head
              (ih (label_in_lin_block htail))

omit TRANSF [Linearize.EnumerationOracle] in
/-- `Linearizeproof.unique_labels_add_branch`. -/
theorem unique_labels_add_branch (lbl : Linear.label) (code : Linear.code)
    (h : unique_labels code) : unique_labels (Linearize.add_branch lbl code) := by
  unfold Linearize.add_branch
  cases Linearize.starts_with lbl code <;> simpa [unique_labels] using h

omit TRANSF [Linearize.EnumerationOracle] in
/-- `Linearizeproof.unique_labels_lin_block`. -/
theorem unique_labels_lin_block (code : Linear.code) :
    ∀ (block : LTL.bblock), unique_labels code →
      unique_labels (Linearize.linearize_block block code) := by
  intro block
  induction block with
  | nil => exact id
  | cons instr block ih =>
      intro huniq
      cases instr with
      | Lop op args res =>
          simpa [Linearize.linearize_block, unique_labels] using ih huniq
      | Lload chunk addr args dst =>
          simpa [Linearize.linearize_block, unique_labels] using ih huniq
      | Lgetstack sl ofs ty dst =>
          simpa [Linearize.linearize_block, unique_labels] using ih huniq
      | Lsetstack src sl ofs ty =>
          simpa [Linearize.linearize_block, unique_labels] using ih huniq
      | Lstore chunk addr args src =>
          simpa [Linearize.linearize_block, unique_labels] using ih huniq
      | Lcall sig ros =>
          simpa [Linearize.linearize_block, unique_labels] using ih huniq
      | Ltailcall sig ros => simpa [Linearize.linearize_block, unique_labels]
          using huniq
      | Lbuiltin ef args res =>
          simpa [Linearize.linearize_block, unique_labels] using ih huniq
      | Lbranch succ => exact unique_labels_add_branch succ code huniq
      | Lcond cond args ifso ifnot =>
          cases hs : Linearize.starts_with ifso code
          · simpa [Linearize.linearize_block, hs, unique_labels] using
              unique_labels_add_branch ifnot code huniq
          · simpa [Linearize.linearize_block, hs, unique_labels] using
              unique_labels_add_branch ifso code huniq
      | Ljumptable arg table => simpa [Linearize.linearize_block, unique_labels]
          using huniq
      | Lreturn => simpa [Linearize.linearize_block, unique_labels] using huniq

omit TRANSF [Linearize.EnumerationOracle] in
/-- `Linearizeproof.unique_labels_lin_rec`. -/
theorem unique_labels_lin_rec (f : LTL.Function) {enum : List LTL.node}
    (hnodup : ListNorepet enum) :
    unique_labels (Linearize.linearize_body f enum) := by
  induction enum with
  | nil => trivial
  | cons head enum ih =>
      cases hnodup with
      | cons hnotin hnodup =>
          rw [linearize_body_cons]
          cases hcode : PTree.get head f.fn_code with
          | none => exact ih hnodup
          | some block =>
              constructor
              · intro hin
                exact hnotin
                  (label_in_lin_rec (label_in_lin_block hin))
              · exact unique_labels_lin_block _ _ (ih hnodup)

omit TRANSF in
/-- `Linearizeproof.unique_labels_transf_function`. -/
theorem unique_labels_transf_function {f : LTL.Function}
    {tf : Linear.Function} (htrans : Linearize.transf_function f = .ok tf) :
    unique_labels tf.fn_code := by
  simp only [Linearize.transf_function] at htrans
  cases henum : Linearize.enumerate f with
  | error msg => simp [henum] at htrans
  | ok enum =>
      simp [henum] at htrans
      cases htrans
      exact unique_labels_add_branch _ _
        (unique_labels_lin_rec f (enumerate_norepet henum))

omit TRANSF [Linearize.EnumerationOracle] in
/-- `Linearizeproof.is_tail_find_label`. -/
theorem is_tail_find_label {lbl : Linear.label} {code₁ code₂ : Linear.code}
    (hfind : Linear.find_label lbl code₁ = some code₂) :
    code₂ <:+ code₁ := by
  induction code₁ with
  | nil => simp [Linear.find_label] at hfind
  | cons instr code ih =>
      simp only [Linear.find_label] at hfind
      cases hi : Linear.is_label lbl instr with
      | true =>
          simp only [hi, if_true, Option.some.injEq] at hfind
          subst code₂
          exact List.suffix_cons instr code
      | false =>
          simp only [hi, Bool.false_eq_true, if_false] at hfind
          exact (ih hfind).trans (List.suffix_cons instr code)

omit TRANSF [Linearize.EnumerationOracle] in
/-- `Linearizeproof.is_tail_add_branch`. -/
theorem is_tail_add_branch {lbl : Linear.label} {code₁ code₂ : Linear.code}
    (htail : Linearize.add_branch lbl code₁ <:+ code₂) :
    code₁ <:+ code₂ := by
  unfold Linearize.add_branch at htail
  cases hs : Linearize.starts_with lbl code₁ with
  | true => simpa [hs] using htail
  | false =>
      exact (List.suffix_cons (.Lgoto lbl) code₁).trans
        (by simpa [hs] using htail)

omit TRANSF [Linearize.EnumerationOracle] in
/-- `Linearizeproof.is_tail_lin_block`. -/
theorem is_tail_lin_block {block : LTL.bblock} {code₁ code₂ : Linear.code}
    (htail : Linearize.linearize_block block code₁ <:+ code₂) :
    code₁ <:+ code₂ := by
  induction block with
  | nil => exact htail
  | cons instr block ih =>
      cases instr with
      | Lop op args res =>
          simp only [Linearize.linearize_block] at htail
          exact ih ((List.suffix_cons (.Lop op args res)
            (Linearize.linearize_block block code₁)).trans htail)
      | Lload chunk addr args dst =>
          simp only [Linearize.linearize_block] at htail
          exact ih ((List.suffix_cons (.Lload chunk addr args dst)
            (Linearize.linearize_block block code₁)).trans htail)
      | Lgetstack sl ofs ty dst =>
          simp only [Linearize.linearize_block] at htail
          exact ih ((List.suffix_cons (.Lgetstack sl ofs ty dst)
            (Linearize.linearize_block block code₁)).trans htail)
      | Lsetstack src sl ofs ty =>
          simp only [Linearize.linearize_block] at htail
          exact ih ((List.suffix_cons (.Lsetstack src sl ofs ty)
            (Linearize.linearize_block block code₁)).trans htail)
      | Lstore chunk addr args src =>
          simp only [Linearize.linearize_block] at htail
          exact ih ((List.suffix_cons (.Lstore chunk addr args src)
            (Linearize.linearize_block block code₁)).trans htail)
      | Lcall sig ros =>
          simp only [Linearize.linearize_block] at htail
          exact ih ((List.suffix_cons (.Lcall sig ros)
            (Linearize.linearize_block block code₁)).trans htail)
      | Ltailcall sig ros =>
          simp only [Linearize.linearize_block] at htail
          exact (List.suffix_cons (.Ltailcall sig ros) code₁).trans htail
      | Lbuiltin ef args res =>
          simp only [Linearize.linearize_block] at htail
          exact ih ((List.suffix_cons (.Lbuiltin ef args res)
            (Linearize.linearize_block block code₁)).trans htail)
      | Lbranch succ =>
          simp only [Linearize.linearize_block] at htail
          exact is_tail_add_branch htail
      | Lcond cond args ifso ifnot =>
          cases hs : Linearize.starts_with ifso code₁
          · apply is_tail_add_branch
            exact (List.suffix_cons (.Lcond cond args ifso)
              (Linearize.add_branch ifnot code₁)).trans
              (by simpa [Linearize.linearize_block, hs] using htail)
          · apply is_tail_add_branch
            exact (List.suffix_cons (.Lcond (negate_condition cond) args ifnot)
              (Linearize.add_branch ifso code₁)).trans
              (by simpa [Linearize.linearize_block, hs] using htail)
      | Ljumptable arg table =>
          simp only [Linearize.linearize_block] at htail
          exact (List.suffix_cons (.Ljumptable arg table) code₁).trans htail
      | Lreturn =>
          simp only [Linearize.linearize_block] at htail
          exact (List.suffix_cons .Lreturn code₁).trans htail

omit TRANSF in
/-- `Linearizeproof.add_branch_correct`. -/
theorem add_branch_correct [ExternalCalls]
    {lbl : Linear.label} {code k : Linear.code}
    {stack : List Linear.Stackframe} {f : LTL.Function}
    {tf : Linear.Function} {sp : Val} {ls : Linear.locset} {m : Mem}
    (htrans : Linearize.transf_function f = .ok tf)
    (htail : k <:+ tf.fn_code)
    (hfind : Linear.find_label lbl tf.fn_code = some code) :
    Smallstep.Plus Linear.Step (tge tprog)
      (.State stack tf sp (Linearize.add_branch lbl k) ls m) E0
      (.State stack tf sp code ls m) := by
  unfold Linearize.add_branch
  cases hs : Linearize.starts_with lbl k with
  | true =>
      exact starts_with_correct tprog htail
        (unique_labels_transf_function htrans) hs hfind
  | false =>
      exact Smallstep.plus_one Linear.Step
        (Linear.Step.exec_Lgoto stack tf sp lbl k ls m code hfind)

/-! ## Correctness of linearization -/

/-- `Linearizeproof.match_stackframes`. -/
inductive match_stackframes : LTL.Stackframe → Linear.Stackframe → Prop where
  | match_stackframe_intro (f : LTL.Function) (sp : Val)
      (block : LTL.bblock) (ls : LTL.locset) (tf : Linear.Function)
      (code : Linear.code)
      (htrans : Linearize.transf_function f = .ok tf)
      (hreach : ∀ pc, pc ∈ LTL.successors_block block →
        PMap.get pc (Linearize.reachable f) = true)
      (htail : code <:+ tf.fn_code) :
      match_stackframes (.Stackframe f sp ls block)
        (.Stackframe tf sp ls (Linearize.linearize_block block code))

/-- `Linearizeproof.match_states`. -/
inductive match_states : LTL.State → Linear.State → Prop where
  | match_states_add_branch (stack : List LTL.Stackframe) (f : LTL.Function)
      (sp : Val) (pc : LTL.node) (ls : LTL.locset) (m : Mem)
      (tf : Linear.Function) (tstack : List Linear.Stackframe)
      (code : Linear.code)
      (hstacks : ListForall2 match_stackframes stack tstack)
      (htrans : Linearize.transf_function f = .ok tf)
      (hreach : PMap.get pc (Linearize.reachable f) = true)
      (htail : code <:+ tf.fn_code) :
      match_states (.State stack f sp pc ls m)
        (.State tstack tf sp (Linearize.add_branch pc code) ls m)
  | match_states_cond_taken (stack : List LTL.Stackframe) (f : LTL.Function)
      (sp : Val) (pc : LTL.node) (ls : LTL.locset) (m : Mem)
      (tf : Linear.Function) (tstack : List Linear.Stackframe)
      (cond : Condition) (args : List mreg) (code : Linear.code)
      (hstacks : ListForall2 match_stackframes stack tstack)
      (htrans : Linearize.transf_function f = .ok tf)
      (hreach : PMap.get pc (Linearize.reachable f) = true)
      (hjump : eval_condition cond (LTL.reglist ls args) m = some true) :
      match_states
        (.State stack f sp pc
          (LTL.undef_regs (destroyed_by_cond cond) ls) m)
        (.State tstack tf sp (.Lcond cond args pc :: code) ls m)
  | match_states_jumptable (stack : List LTL.Stackframe) (f : LTL.Function)
      (sp : Val) (pc : LTL.node) (ls : LTL.locset) (m : Mem)
      (tf : Linear.Function) (tstack : List Linear.Stackframe)
      (arg : mreg) (table : List LTL.node) (code : Linear.code) (n : Int32)
      (hstacks : ListForall2 match_stackframes stack tstack)
      (htrans : Linearize.transf_function f = .ok tf)
      (hreach : PMap.get pc (Linearize.reachable f) = true)
      (harg : ls (.R arg) = .Vint n)
      (hjump : list_nth_z table (I32.unsigned n) = some pc) :
      match_states
        (.State stack f sp pc (LTL.undef_regs destroyed_by_jumptable ls) m)
        (.State tstack tf sp (.Ljumptable arg table :: code) ls m)
  | match_states_block (stack : List LTL.Stackframe) (f : LTL.Function)
      (sp : Val) (block : LTL.bblock) (ls : LTL.locset) (m : Mem)
      (tf : Linear.Function) (tstack : List Linear.Stackframe)
      (code : Linear.code)
      (hstacks : ListForall2 match_stackframes stack tstack)
      (htrans : Linearize.transf_function f = .ok tf)
      (hreach : ∀ pc, pc ∈ LTL.successors_block block →
        PMap.get pc (Linearize.reachable f) = true)
      (htail : code <:+ tf.fn_code) :
      match_states (.Block stack f sp block ls m)
        (.State tstack tf sp (Linearize.linearize_block block code) ls m)
  | match_states_call (stack : List LTL.Stackframe) (f : LTL.fundef)
      (ls : LTL.locset) (m : Mem) (tf : Linear.fundef)
      (tstack : List Linear.Stackframe)
      (hstacks : ListForall2 match_stackframes stack tstack)
      (htrans : Linearize.transf_fundef f = .ok tf) :
      match_states (.Callstate stack f ls m) (.Callstate tstack tf ls m)
  | match_states_return (stack : List LTL.Stackframe) (ls : LTL.locset)
      (m : Mem) (tstack : List Linear.Stackframe)
      (hstacks : ListForall2 match_stackframes stack tstack) :
      match_states (.Returnstate stack ls m) (.Returnstate tstack ls m)

/-- `Linearizeproof.measure`. -/
def measure : LTL.State → Nat
  | .Block .. => 1
  | _ => 0

omit TRANSF in
/-- `Linearizeproof.match_parent_locset`. -/
theorem match_parent_locset {stack : List LTL.Stackframe}
    {tstack : List Linear.Stackframe}
    (h : ListForall2 match_stackframes stack tstack) :
    Linear.parent_locset tstack = LTL.parent_locset stack := by
  cases h with
  | nil => rfl
  | cons hframe _ =>
      cases hframe
      rfl

/-- `Linearizeproof.transf_step_correct`. -/
theorem transf_step_correct [ExternalCalls]
    {s₁ s₂ : LTL.State} {t : Trace}
    (hstep : LTL.Step (ge prog) s₁ t s₂) :
    ∀ (s₁' : Linear.State), match_states s₁ s₁' →
      (∃ s₂', Smallstep.Plus Linear.Step (tge tprog) s₁' t s₂' ∧
        match_states s₂ s₂') ∨
      (measure s₂ < measure s₁ ∧ t = E0 ∧ match_states s₂ s₁') := by
  cases hstep with
  | exec_start_block stack f sp pc ls m block hcode =>
      intro s₁' hmatch
      cases hmatch with
      | match_states_add_branch _ _ _ _ _ _ tf tstack code
          hstacks htrans hreach htail =>
          obtain ⟨code', hfind⟩ := find_label_lin htrans hcode hreach
          apply Or.inl
          refine ⟨.State tstack tf sp
            (Linearize.linearize_block block code') ls m, ?_, ?_⟩
          · exact add_branch_correct tprog htrans htail hfind
          · exact .match_states_block stack f sp block ls m tf tstack code'
              hstacks htrans
              (fun succ hsucc => reachable_successors hcode hsucc hreach)
              (is_tail_lin_block (is_tail_find_label hfind))
      | match_states_cond_taken _ _ _ _ baseLs _ tf tstack cond args code
          hstacks htrans hreach hjump =>
          obtain ⟨code', hfind⟩ := find_label_lin htrans hcode hreach
          apply Or.inl
          refine ⟨.State tstack tf sp
            (Linearize.linearize_block block code')
            (LTL.undef_regs (destroyed_by_cond cond) baseLs) m, ?_, ?_⟩
          · exact Smallstep.plus_one Linear.Step
              (Linear.Step.exec_Lcond_true tstack tf sp cond args pc code baseLs m
                (LTL.undef_regs (destroyed_by_cond cond) baseLs)
                (Linearize.linearize_block block code')
                hjump rfl hfind)
          · exact .match_states_block stack f sp block
              (LTL.undef_regs (destroyed_by_cond cond) baseLs) m tf tstack code'
              hstacks htrans
              (fun succ hsucc => reachable_successors hcode hsucc hreach)
              (is_tail_lin_block (is_tail_find_label hfind))
      | match_states_jumptable _ _ _ _ baseLs _ tf tstack arg table code n
          hstacks htrans hreach harg hjump =>
          obtain ⟨code', hfind⟩ := find_label_lin htrans hcode hreach
          apply Or.inl
          refine ⟨.State tstack tf sp
            (Linearize.linearize_block block code')
            (LTL.undef_regs destroyed_by_jumptable baseLs) m, ?_, ?_⟩
          · exact Smallstep.plus_one Linear.Step
              (Linear.Step.exec_Ljumptable tstack tf sp arg table code baseLs m n
                pc (Linearize.linearize_block block code')
                (LTL.undef_regs destroyed_by_jumptable baseLs)
                harg hjump hfind rfl)
          · exact .match_states_block stack f sp block
              (LTL.undef_regs destroyed_by_jumptable baseLs) m tf tstack code'
              hstacks htrans
              (fun succ hsucc => reachable_successors hcode hsucc hreach)
              (is_tail_lin_block (is_tail_find_label hfind))
  | exec_Lop stack f sp op args res block ls m v ls' heval hrs =>
      intro s₁' hmatch
      cases hmatch with
      | match_states_block _ _ _ _ _ _ tf tstack code
          hstacks htrans hreach htail =>
          have heval' : eval_operation (tge tprog) sp op
              (LTL.reglist ls args) m = some v := by
            rw [eval_operation_preserved (ge prog) (tge tprog)
              (symbols_preserved prog tprog TRANSF)]
            exact heval
          apply Or.inl
          refine ⟨.State tstack tf sp
            (Linearize.linearize_block block code) ls' m, ?_, ?_⟩
          · exact Smallstep.plus_one Linear.Step
              (Linear.Step.exec_Lop tstack tf sp op args res
                (Linearize.linearize_block block code) ls m v ls' heval' hrs)
          · exact .match_states_block stack f sp block ls' m tf tstack code
              hstacks htrans hreach htail
  | exec_Lload stack f sp chunk addr args dst block ls m a v ls'
      haddr hload hrs =>
      intro s₁' hmatch
      cases hmatch with
      | match_states_block _ _ _ _ _ _ tf tstack code
          hstacks htrans hreach htail =>
          have haddr' : eval_addressing (tge tprog) sp addr
              (LTL.reglist ls args) = some a := by
            rw [eval_addressing_preserved (ge prog) (tge tprog)
              (symbols_preserved prog tprog TRANSF)]
            exact haddr
          apply Or.inl
          refine ⟨.State tstack tf sp
            (Linearize.linearize_block block code) ls' m, ?_, ?_⟩
          · exact Smallstep.plus_one Linear.Step
              (Linear.Step.exec_Lload tstack tf sp chunk addr args dst
                (Linearize.linearize_block block code) ls m a v ls'
                haddr' hload hrs)
          · exact .match_states_block stack f sp block ls' m tf tstack code
              hstacks htrans hreach htail
  | exec_Lgetstack stack f sp sl ofs ty dst block ls m ls' hrs =>
      intro s₁' hmatch
      cases hmatch with
      | match_states_block _ _ _ _ _ _ tf tstack code
          hstacks htrans hreach htail =>
          apply Or.inl
          refine ⟨.State tstack tf sp
            (Linearize.linearize_block block code) ls' m, ?_, ?_⟩
          · exact Smallstep.plus_one Linear.Step
              (Linear.Step.exec_Lgetstack tstack tf sp sl ofs ty dst
                (Linearize.linearize_block block code) ls m ls' hrs)
          · exact .match_states_block stack f sp block ls' m tf tstack code
              hstacks htrans hreach htail
  | exec_Lsetstack stack f sp src sl ofs ty block ls m ls' hrs =>
      intro s₁' hmatch
      cases hmatch with
      | match_states_block _ _ _ _ _ _ tf tstack code
          hstacks htrans hreach htail =>
          apply Or.inl
          refine ⟨.State tstack tf sp
            (Linearize.linearize_block block code) ls' m, ?_, ?_⟩
          · exact Smallstep.plus_one Linear.Step
              (Linear.Step.exec_Lsetstack tstack tf sp src sl ofs ty
                (Linearize.linearize_block block code) ls m ls' hrs)
          · exact .match_states_block stack f sp block ls' m tf tstack code
              hstacks htrans hreach htail
  | exec_Lstore stack f sp chunk addr args src block ls m a ls' m'
      haddr hstore hrs =>
      intro s₁' hmatch
      cases hmatch with
      | match_states_block _ _ _ _ _ _ tf tstack code
          hstacks htrans hreach htail =>
          have haddr' : eval_addressing (tge tprog) sp addr
              (LTL.reglist ls args) = some a := by
            rw [eval_addressing_preserved (ge prog) (tge tprog)
              (symbols_preserved prog tprog TRANSF)]
            exact haddr
          apply Or.inl
          refine ⟨.State tstack tf sp
            (Linearize.linearize_block block code) ls' m', ?_, ?_⟩
          · exact Smallstep.plus_one Linear.Step
              (Linear.Step.exec_Lstore tstack tf sp chunk addr args src
                (Linearize.linearize_block block code) ls m m' a ls'
                haddr' hstore hrs)
          · exact .match_states_block stack f sp block ls' m' tf tstack code
              hstacks htrans hreach htail
  | exec_Lcall stack f sp sig ros block ls m fd hfind hsig =>
      intro s₁' hmatch
      cases hmatch with
      | match_states_block _ _ _ _ _ _ tf tstack code
          hstacks htrans hreach htail =>
          obtain ⟨tfd, hfind', htfd⟩ :=
            find_function_translated prog tprog TRANSF hfind
          have hsig' : sig = Linear.funsig tfd :=
            hsig.symm.trans (sig_preserved htfd).symm
          apply Or.inl
          refine ⟨.Callstate
            (.Stackframe tf sp ls (Linearize.linearize_block block code) ::
              tstack) tfd ls m, ?_, ?_⟩
          · exact Smallstep.plus_one Linear.Step
              (Linear.Step.exec_Lcall tstack tf sp sig ros
                (Linearize.linearize_block block code) ls m tfd hfind' hsig')
          · exact .match_states_call (.Stackframe f sp ls block :: stack)
              fd ls m tfd
              (.Stackframe tf sp ls (Linearize.linearize_block block code) ::
                tstack)
              (.cons (.match_stackframe_intro f sp block ls tf code htrans
                hreach htail) hstacks) htfd
  | exec_Ltailcall stack f stackBlock sig ros block ls m fd ls' m'
      hrs hfind hsig hfree =>
      intro s₁' hmatch
      cases hmatch with
      | match_states_block _ _ _ _ _ _ tf tstack code
          hstacks htrans hreach htail =>
          obtain ⟨tfd, hfind', htfd⟩ :=
            find_function_translated prog tprog TRANSF hfind
          have hrs' : ls' = LTL.return_regs (Linear.parent_locset tstack) ls := by
            rw [match_parent_locset hstacks]
            exact hrs
          have hsig' : sig = Linear.funsig tfd :=
            hsig.symm.trans (sig_preserved htfd).symm
          have hfree' : Mem.free m stackBlock 0 tf.fn_stacksize = some m' := by
            rw [stacksize_preserved htrans]
            exact hfree
          apply Or.inl
          refine ⟨.Callstate tstack tfd ls' m', ?_, ?_⟩
          · exact Smallstep.plus_one Linear.Step
              (Linear.Step.exec_Ltailcall tstack tf stackBlock sig ros code ls m
                ls' tfd m' hrs' hfind' hsig' hfree')
          · exact .match_states_call stack fd ls' m' tfd tstack hstacks htfd
  | exec_Lbuiltin stack f sp ef args res block ls m vargs t vres ls' m'
      hargs hext hrs =>
      intro s₁' hmatch
      cases hmatch with
      | match_states_block _ _ _ _ _ _ tf tstack code
          hstacks htrans hreach htail =>
          have hargs' := eval_builtin_args_preserved
            (symbols_preserved prog tprog TRANSF) hargs
          have hext' := external_call_symbols_preserved ef
            (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog))
            vargs m t vres m' (senv_preserved prog tprog TRANSF) hext
          apply Or.inl
          refine ⟨.State tstack tf sp
            (Linearize.linearize_block block code) ls' m', ?_, ?_⟩
          · exact Smallstep.plus_one Linear.Step
              (Linear.Step.exec_Lbuiltin tstack tf sp ls m ef args res
                (Linearize.linearize_block block code) vargs t vres ls' m'
                hargs' hext' hrs)
          · exact .match_states_block stack f sp block ls' m' tf tstack code
              hstacks htrans hreach htail
  | exec_Lbranch stack f sp pc block ls m =>
      intro s₁' hmatch
      cases hmatch with
      | match_states_block _ _ _ _ _ _ tf tstack code
          hstacks htrans hreach htail =>
          apply Or.inr
          refine ⟨by simp [measure], rfl, ?_⟩
          exact .match_states_add_branch stack f sp pc ls m tf tstack code
            hstacks htrans (hreach pc (by simp [LTL.successors_block])) htail
  | exec_Lcond stack f sp cond args pc₁ pc₂ block ls b pc ls' m
      heval hpc hrs =>
      intro s₁' hmatch
      cases hmatch with
      | match_states_block _ _ _ _ _ _ tf tstack code
          hstacks htrans hreach htail =>
          have hreach₁ : PMap.get pc₁ (Linearize.reachable f) = true :=
            hreach pc₁ (by simp [LTL.successors_block])
          have hreach₂ : PMap.get pc₂ (Linearize.reachable f) = true :=
            hreach pc₂ (by simp [LTL.successors_block])
          have hdestroy : destroyed_by_cond (negate_condition cond) =
              destroyed_by_cond cond := by
            cases cond <;> rfl
          cases hstarts : Linearize.starts_with pc₁ code with
          | true =>
              cases b with
              | false =>
                  simp only [Bool.false_eq_true, if_false] at hpc
                  subst pc
                  subst ls'
                  have hneg : eval_condition (negate_condition cond)
                      (LTL.reglist ls args) m = some true := by
                    rw [eval_negate_condition, heval]
                    rfl
                  apply Or.inr
                  refine ⟨by simp [measure], rfl, ?_⟩
                  simpa only [Linearize.linearize_block, hstarts, if_true,
                    hdestroy] using
                    (match_states.match_states_cond_taken stack f sp pc₂ ls m
                      tf tstack (negate_condition cond) args
                      (Linearize.add_branch pc₁ code) hstacks htrans hreach₂ hneg)
              | true =>
                  simp only [if_true] at hpc
                  subst pc
                  subst ls'
                  have hneg : eval_condition (negate_condition cond)
                      (LTL.reglist ls args) m = some false := by
                    rw [eval_negate_condition, heval]
                    rfl
                  apply Or.inl
                  refine ⟨.State tstack tf sp (Linearize.add_branch pc₁ code)
                    (LTL.undef_regs (destroyed_by_cond cond) ls) m, ?_, ?_⟩
                  · simpa only [Linearize.linearize_block, hstarts, if_true] using
                      Smallstep.plus_one Linear.Step
                      (Linear.Step.exec_Lcond_false tstack tf sp
                        (negate_condition cond) args pc₂
                        (Linearize.add_branch pc₁ code) ls m
                        (LTL.undef_regs (destroyed_by_cond cond) ls) hneg
                        (by rw [hdestroy]))
                  · exact .match_states_add_branch stack f sp pc₁
                      (LTL.undef_regs (destroyed_by_cond cond) ls) m tf tstack
                      code hstacks htrans hreach₁ htail
          | false =>
              cases b with
              | false =>
                  simp only [Bool.false_eq_true, if_false] at hpc
                  subst pc
                  subst ls'
                  apply Or.inl
                  refine ⟨.State tstack tf sp (Linearize.add_branch pc₂ code)
                    (LTL.undef_regs (destroyed_by_cond cond) ls) m, ?_, ?_⟩
                  · simpa only [Linearize.linearize_block, hstarts,
                      Bool.false_eq_true, if_false] using
                      Smallstep.plus_one Linear.Step
                      (Linear.Step.exec_Lcond_false tstack tf sp cond args pc₁
                        (Linearize.add_branch pc₂ code) ls m
                        (LTL.undef_regs (destroyed_by_cond cond) ls) heval rfl)
                  · exact .match_states_add_branch stack f sp pc₂
                      (LTL.undef_regs (destroyed_by_cond cond) ls) m tf tstack
                      code hstacks htrans hreach₂ htail
              | true =>
                  simp only [if_true] at hpc
                  subst pc
                  subst ls'
                  apply Or.inr
                  refine ⟨by simp [measure], rfl, ?_⟩
                  simpa only [Linearize.linearize_block, hstarts,
                    Bool.false_eq_true, if_false] using
                    (match_states.match_states_cond_taken stack f sp pc₁ ls m
                      tf tstack cond args (Linearize.add_branch pc₂ code)
                      hstacks htrans hreach₁ heval)
  | exec_Ljumptable stack f sp arg table block ls m n pc ls'
      harg hnth hrs =>
      intro s₁' hmatch
      cases hmatch with
      | match_states_block _ _ _ _ _ _ tf tstack code
          hstacks htrans hreach htail =>
          have hreach' : PMap.get pc (Linearize.reachable f) = true :=
            hreach pc (by simpa [LTL.successors_block] using list_nth_z_in hnth)
          subst ls'
          apply Or.inr
          refine ⟨by simp [measure], rfl, ?_⟩
          exact .match_states_jumptable stack f sp pc ls m tf tstack arg table
            code n hstacks htrans hreach' harg hnth
  | exec_Lreturn stack f stackBlock block ls m m' hfree =>
      intro s₁' hmatch
      cases hmatch with
      | match_states_block _ _ _ _ _ _ tf tstack code
          hstacks htrans hreach htail =>
          have hfree' : Mem.free m stackBlock 0 tf.fn_stacksize = some m' := by
            rw [stacksize_preserved htrans]
            exact hfree
          apply Or.inl
          refine ⟨.Returnstate tstack
            (LTL.return_regs (Linear.parent_locset tstack) ls) m', ?_, ?_⟩
          · exact Smallstep.plus_one Linear.Step
              (Linear.Step.exec_Lreturn tstack tf stackBlock code ls m m' hfree')
          · rw [match_parent_locset hstacks]
            exact .match_states_return stack
              (LTL.return_regs (LTL.parent_locset stack) ls) m' tstack hstacks
  | exec_function_internal stack f ls m m' stackBlock ls' halloc hrs =>
      intro s₁' hmatch
      cases hmatch with
      | match_states_call _ _ _ _ tfFund tstack hstacks htfun =>
          simp only [Linearize.transf_fundef, transf_partial_fundef] at htfun
          cases htf : Linearize.transf_function f with
          | error msg => simp [htf] at htfun
          | ok tf =>
              simp [htf] at htfun
              cases htfun
              have halloc' : Mem.alloc m 0 tf.fn_stacksize = (m', stackBlock) := by
                rw [stacksize_preserved htf]
                exact halloc
              simp only [Linearize.transf_function] at htf
              cases henum : Linearize.enumerate f with
              | error msg => simp [henum] at htf
              | ok enum =>
                  simp [henum] at htf
                  cases htf
                  apply Or.inl
                  refine ⟨.State tstack
                    { fn_sig := f.fn_sig, fn_stacksize := f.fn_stacksize,
                      fn_code := Linearize.add_branch f.fn_entrypoint
                        (Linearize.linearize_body f enum) }
                    (.Vptr stackBlock POfs.zero)
                    (Linearize.add_branch f.fn_entrypoint
                      (Linearize.linearize_body f enum)) ls' m', ?_, ?_⟩
                  · exact Smallstep.plus_one Linear.Step
                      (Linear.Step.exec_function_internal tstack _ ls m ls' m'
                        stackBlock halloc hrs)
                  · exact .match_states_add_branch stack f
                      (.Vptr stackBlock POfs.zero) f.fn_entrypoint ls' m' _ tstack
                      (Linearize.linearize_body f enum) hstacks
                      (by simp [Linearize.transf_function, henum])
                      (reachable_entrypoint f)
                      (is_tail_add_branch ⟨[], rfl⟩)
  | exec_function_external stack ef t args result ls m ls' m'
      hargs hext hrs =>
      intro s₁' hmatch
      cases hmatch with
      | match_states_call _ _ _ _ tfFund tstack hstacks htfun =>
          simp only [Linearize.transf_fundef, transf_partial_fundef] at htfun
          cases htfun
          have hext' := external_call_symbols_preserved ef
            (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog))
            args m t result m' (senv_preserved prog tprog TRANSF) hext
          apply Or.inl
          refine ⟨.Returnstate tstack ls' m', ?_, ?_⟩
          · exact Smallstep.plus_one Linear.Step
              (Linear.Step.exec_function_external tstack ef args result ls ls'
                m t m' hargs hext' hrs)
          · exact .match_states_return stack ls' m' tstack hstacks
  | exec_return f sp ls₀ block stack ls m =>
      intro s₁' hmatch
      cases hmatch with
      | match_states_return _ _ _ tstack hstacks =>
          cases hstacks with
          | @cons _ targetFrame _ targetStack hframe hstacks =>
              cases hframe with
              | match_stackframe_intro _ _ _ _ tf code htrans hreach htail =>
                  apply Or.inl
                  refine ⟨.State targetStack tf sp
                    (Linearize.linearize_block block code) ls m, ?_, ?_⟩
                  · exact Smallstep.plus_one Linear.Step
                      (Linear.Step.exec_return targetStack tf sp ls₀
                        (Linearize.linearize_block block code) ls m)
                  · exact .match_states_block stack f sp block ls m tf
                      targetStack code hstacks htrans hreach htail

/-- `Linearizeproof.transf_initial_states`. -/
theorem transf_initial_states {st₁ : LTL.State}
    (hinit : LTL.InitialState prog st₁) :
    ∃ st₂, Linear.InitialState tprog st₂ ∧ match_states st₁ st₂ := by
  cases hinit with
  | initial_state_intro b f m₀ hmem hsymbol hfun hsig =>
      obtain ⟨tf, hfun', htrans⟩ :=
        function_ptr_translated prog tprog TRANSF hfun
      refine ⟨.Callstate [] tf (Locmap.init .Vundef) m₀, ?_, ?_⟩
      · apply Linear.InitialState.initial_state_intro b tf m₀
        · exact Genv.init_mem_transf_partial Linearize.transf_fundef TRANSF hmem
        · rw [match_program_main TRANSF,
            symbols_preserved prog tprog TRANSF]
          exact hsymbol
        · exact hfun'
        · exact (sig_preserved htrans).trans hsig
      · exact .match_states_call [] f (Locmap.init .Vundef) m₀ tf []
          .nil htrans

omit TRANSF in
/-- `Linearizeproof.transf_final_states`. -/
theorem transf_final_states {st₁ : LTL.State} {st₂ : Linear.State}
    {r : Int32} (hmatch : match_states st₁ st₂)
    (hfinal : LTL.FinalState st₁ r) : Linear.FinalState st₂ r := by
  cases hfinal with
  | final_state_intro ls m result hresult =>
      cases hmatch with
      | match_states_return _ _ _ tstack hstacks =>
          cases hstacks
          exact .final_state_intro ls m r hresult

/-- `Linearizeproof.transf_program_correct`. -/
theorem transf_program_correct [ExternalCalls] :
    Smallstep.ForwardSimulation (LTL.semantics prog) (Linear.semantics tprog) := by
  apply Smallstep.forward_simulation_star
  · exact (senv_preserved prog tprog TRANSF).2.1
  · exact fun _ hinit => transf_initial_states prog tprog TRANSF hinit
  · exact fun _ _ _ hmatch hfinal => transf_final_states hmatch hfinal
  · exact fun _ _ _ hstep _ hmatch =>
      transf_step_correct prog tprog TRANSF hstep _ hmatch

end Linearization
end Linearizeproof
end LCC
