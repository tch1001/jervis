/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Unusedglobproof.v`.
-/
import LCC.Backend.Unusedglob
import LCC.Common.Smallstep

namespace LCC
namespace Unusedglobproof

open RTL Unusedglob

namespace IS

abbrev In (id : Ident) (s : Unusedglob.IS.t) : Prop :=
  FSetAVLplus.In id s

abbrev Subset (s₁ s₂ : Unusedglob.IS.t) : Prop :=
  FSetAVLplus.Subset s₁ s₂

abbrev union (s₁ s₂ : Unusedglob.IS.t) : Unusedglob.IS.t :=
  FSetAVLplus.union s₁ s₂

theorem in_union {id : Ident} {s₁ s₂ : Unusedglob.IS.t} :
    In id (union s₁ s₂) ↔ In id s₁ ∨ In id s₂ := by
  constructor
  · exact FSetAVLplus.union_1
  · intro h
    rcases h with h | h
    · exact FSetAVLplus.union_2 h
    · exact FSetAVLplus.union_3 h

theorem mem_union (id : Ident) (s₁ s₂ : Unusedglob.IS.t) :
    Unusedglob.IS.mem id (union s₁ s₂) =
      (Unusedglob.IS.mem id s₁ || Unusedglob.IS.mem id s₂) := by
  apply Bool.eq_iff_iff.mpr
  simp only [FSetAVLplus.mem_iff, Bool.or_eq_true, in_union]

end IS

/-! ## Relational specification -/

/-- `Unusedglobproof.match_prog_1`. -/
structure match_prog_1 (u : Unusedglob.IS.t) (p tp : RTL.program) : Prop where
  match_prog_main : tp.prog_main = p.prog_main
  match_prog_public : tp.prog_public = p.prog_public
  match_prog_def : ∀ id,
    PTree.get id (prog_defmap tp) =
      if Unusedglob.IS.mem id u then PTree.get id (prog_defmap p) else none
  match_prog_unique : (prog_defs_names tp).Nodup

/-- `Unusedglobproof.ref_function`. -/
def ref_function (f : RTL.Function) (id : Ident) : Prop :=
  ∃ pc i, PTree.get pc f.fn_code = some i ∧ id ∈ Unusedglob.ref_instruction i

/-- `Unusedglobproof.ref_fundef`. -/
def ref_fundef (fd : RTL.fundef) (id : Ident) : Prop :=
  match fd with
  | .Internal f => ref_function f id
  | .External _ => False

/-- `Unusedglobproof.ref_init`. -/
def ref_init (il : List InitData) (id : Ident) : Prop :=
  ∃ ofs, InitData.Init_addrof id ofs ∈ il

/-- `Unusedglobproof.ref_def`. -/
def ref_def (gd : Globdef RTL.fundef Unit) (id : Ident) : Prop :=
  match gd with
  | .Gfun fd => ref_fundef fd id
  | .Gvar gv => ref_init gv.gvar_init id

/-- `Unusedglobproof.valid_used_set`. -/
structure valid_used_set (p : RTL.program) (u : Unusedglob.IS.t) : Prop where
  used_closed : ∀ id gd id',
    IS.In id u → PTree.get id (prog_defmap p) = some gd → ref_def gd id' →
      IS.In id' u
  used_main : IS.In p.prog_main u
  used_public : ∀ id, id ∈ p.prog_public → IS.In id u
  used_defined : ∀ id, IS.In id u →
    id ∈ prog_defs_names p ∨ id = p.prog_main

/-- `Unusedglobproof.match_prog`. -/
def match_prog (p tp : RTL.program) : Prop :=
  ∃ u, valid_used_set p u ∧ match_prog_1 u p tp

/-! ## Monotonic evolution of worksets -/

/-- `Unusedglobproof.workset_incl`. -/
structure workset_incl (w₁ w₂ : Unusedglob.workset) : Prop where
  seen : IS.Subset w₁.w_seen w₂.w_seen
  todo : ∀ {id}, id ∈ w₁.w_todo → id ∈ w₂.w_todo
  track : ∀ id, IS.In id w₂.w_seen →
    IS.In id w₁.w_seen ∨ id ∈ w₂.w_todo

/-- `Unusedglobproof.seen_workset_incl`. -/
theorem seen_workset_incl {w₁ w₂ : Unusedglob.workset} {id : Ident}
    (h : workset_incl w₁ w₂) (hin : IS.In id w₁.w_seen) :
    IS.In id w₂.w_seen :=
  h.seen hin

/-- `Unusedglobproof.workset_incl_refl`. -/
theorem workset_incl_refl (w : Unusedglob.workset) : workset_incl w w :=
  ⟨fun h => h, fun h => h, fun _ h => Or.inl h⟩

/-- `Unusedglobproof.workset_incl_trans`. -/
theorem workset_incl_trans {w₁ w₂ w₃ : Unusedglob.workset}
    (h₁₂ : workset_incl w₁ w₂) (h₂₃ : workset_incl w₂ w₃) :
    workset_incl w₁ w₃ := by
  refine ⟨fun hin => h₂₃.seen (h₁₂.seen hin),
    fun hin => h₂₃.todo (h₁₂.todo hin), ?_⟩
  intro id hin
  rcases h₂₃.track id hin with hseen | htodo
  · rcases h₁₂.track id hseen with hseen | htodo
    · exact Or.inl hseen
    · exact Or.inr (h₂₃.todo htodo)
  · exact Or.inr htodo

/-- `Unusedglobproof.add_workset_incl`. -/
theorem add_workset_incl (id : Ident) (w : Unusedglob.workset) :
    workset_incl w (Unusedglob.add_workset id w) := by
  unfold Unusedglob.add_workset
  split
  · exact workset_incl_refl w
  · rename_i hmem
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact FSetAVLplus.add_2 hx
    · intro x hx
      exact List.mem_cons_of_mem id hx
    · intro x hx
      by_cases hxi : id = x
      · subst x
        exact Or.inr List.mem_cons_self
      · exact Or.inl (FSetAVLplus.add_3 hxi hx)

/-- `Unusedglobproof.addlist_workset_incl`. -/
theorem addlist_workset_incl (l : List Ident) (w : Unusedglob.workset) :
    workset_incl w (Unusedglob.addlist_workset l w) := by
  induction l generalizing w with
  | nil => exact workset_incl_refl w
  | cons id ids ih =>
      exact workset_incl_trans (add_workset_incl id w)
        (ih (Unusedglob.add_workset id w))

/-- `Unusedglobproof.add_ref_function_incl`. -/
theorem add_ref_function_incl (f : RTL.Function) (w : Unusedglob.workset) :
    workset_incl w (Unusedglob.add_ref_function f w) := by
  unfold Unusedglob.add_ref_function
  rw [PTree.fold_spec]
  induction PTree.elements f.fn_code generalizing w with
  | nil => exact workset_incl_refl w
  | cons entry rest ih =>
      rcases entry with ⟨pc, instr⟩
      simp only [List.foldl_cons]
      exact workset_incl_trans
        (addlist_workset_incl (Unusedglob.ref_instruction instr) w)
        (ih (Unusedglob.add_ref_instruction w pc instr))

/-- `Unusedglobproof.add_ref_globvar_incl`. -/
theorem add_ref_globvar_incl (gv : Globvar Unit) (w : Unusedglob.workset) :
    workset_incl w (Unusedglob.add_ref_globvar gv w) := by
  unfold Unusedglob.add_ref_globvar
  induction gv.gvar_init generalizing w with
  | nil => exact workset_incl_refl w
  | cons init rest ih =>
      simp only [List.foldl_cons]
      apply workset_incl_trans
        (w₂ := Unusedglob.add_ref_init_data w init)
      · cases init <;> simp only [Unusedglob.add_ref_init_data]
        all_goals first | exact workset_incl_refl w | exact add_workset_incl _ w
      · exact ih (Unusedglob.add_ref_init_data w init)

/-- `Unusedglobproof.add_ref_definition_incl`. -/
theorem add_ref_definition_incl (pm : Unusedglob.prog_map) (id : Ident)
    (w : Unusedglob.workset) :
    workset_incl w (Unusedglob.add_ref_definition pm id w) := by
  unfold Unusedglob.add_ref_definition
  cases PTree.get id pm with
  | none => exact workset_incl_refl w
  | some gd =>
      cases gd with
      | Gfun fd =>
          cases fd with
          | Internal f => exact add_ref_function_incl f w
          | External ef => exact workset_incl_refl w
      | Gvar gv => exact add_ref_globvar_incl gv w

private theorem fold_add_workset_incl (ids : List Ident)
    (w : Unusedglob.workset) :
    workset_incl w (ids.foldl (fun acc id => Unusedglob.add_workset id acc) w) := by
  induction ids generalizing w with
  | nil => exact workset_incl_refl w
  | cons id rest ih =>
      exact workset_incl_trans (add_workset_incl id w)
        (ih (Unusedglob.add_workset id w))

/-- `Unusedglobproof.initial_workset_incl`. -/
theorem initial_workset_incl (p : RTL.program) :
    workset_incl ⟨Unusedglob.IS.empty, []⟩ (Unusedglob.initial_workset p) := by
  unfold Unusedglob.initial_workset
  exact workset_incl_trans (fold_add_workset_incl p.prog_public _)
    (add_workset_incl p.prog_main _)

/-! ## Identifiers introduced by workset operations -/

/-- `Unusedglobproof.seen_add_workset`. -/
theorem seen_add_workset (id : Ident) (w : Unusedglob.workset) :
    IS.In id (Unusedglob.add_workset id w).w_seen := by
  unfold Unusedglob.add_workset
  split
  · rename_i hmem
    exact FSetAVLplus.mem_2 hmem
  · exact FSetAVLplus.add_1 rfl

/-- `Unusedglobproof.seen_addlist_workset`. -/
theorem seen_addlist_workset {id : Ident} {l : List Ident}
    (w : Unusedglob.workset) (hin : id ∈ l) :
    IS.In id (Unusedglob.addlist_workset l w).w_seen := by
  induction l generalizing w with
  | nil => simp at hin
  | cons head tail ih =>
      simp only [Unusedglob.addlist_workset]
      rcases List.mem_cons.mp hin with rfl | hin
      · exact seen_workset_incl
          (addlist_workset_incl tail (Unusedglob.add_workset id w))
          (seen_add_workset id w)
      · exact ih (Unusedglob.add_workset head w) hin

private theorem addlist_workset_eq_foldl (l : List Ident)
    (w : Unusedglob.workset) :
    Unusedglob.addlist_workset l w =
      l.foldl (fun acc id => Unusedglob.add_workset id acc) w := by
  induction l generalizing w with
  | nil => rfl
  | cons head tail ih =>
      simp only [Unusedglob.addlist_workset, List.foldl_cons]
      exact ih (Unusedglob.add_workset head w)

private theorem fold_ref_instruction_incl
    (entries : List (Ident × RTL.Instruction)) (w : Unusedglob.workset) :
    workset_incl w
      (entries.foldl
        (fun acc entry =>
          Unusedglob.add_ref_instruction acc entry.1 entry.2) w) := by
  induction entries generalizing w with
  | nil => exact workset_incl_refl w
  | cons entry rest ih =>
      exact workset_incl_trans
        (addlist_workset_incl (Unusedglob.ref_instruction entry.2) w)
        (ih (Unusedglob.add_ref_instruction w entry.1 entry.2))

private theorem seen_fold_ref_instruction {id pc : Ident}
    {instr : RTL.Instruction} {entries : List (Ident × RTL.Instruction)}
    (w : Unusedglob.workset) (hentry : (pc, instr) ∈ entries)
    (href : id ∈ Unusedglob.ref_instruction instr) :
    IS.In id
      (entries.foldl
        (fun acc entry =>
          Unusedglob.add_ref_instruction acc entry.1 entry.2) w).w_seen := by
  induction entries generalizing w with
  | nil => simp at hentry
  | cons entry rest ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hentry with heq | htail
      · cases heq
        exact seen_workset_incl
          (fold_ref_instruction_incl rest
            (Unusedglob.add_ref_instruction w pc instr))
          (seen_addlist_workset w href)
      · exact ih (Unusedglob.add_ref_instruction w entry.1 entry.2) htail

/-- `Unusedglobproof.seen_add_ref_function`. -/
theorem seen_add_ref_function {id : Ident} {f : RTL.Function}
    (w : Unusedglob.workset) (href : ref_function f id) :
    IS.In id (Unusedglob.add_ref_function f w).w_seen := by
  rcases href with ⟨pc, instr, hget, href⟩
  unfold Unusedglob.add_ref_function
  rw [PTree.fold_spec]
  exact seen_fold_ref_instruction w
    (PTree.elements_correct f.fn_code pc instr hget) href

private theorem fold_ref_init_incl (l : List InitData)
    (w : Unusedglob.workset) :
    workset_incl w (l.foldl Unusedglob.add_ref_init_data w) := by
  induction l generalizing w with
  | nil => exact workset_incl_refl w
  | cons init rest ih =>
      simp only [List.foldl_cons]
      apply workset_incl_trans
        (w₂ := Unusedglob.add_ref_init_data w init)
      · cases init <;> simp only [Unusedglob.add_ref_init_data]
        all_goals first | exact workset_incl_refl w | exact add_workset_incl _ w
      · exact ih (Unusedglob.add_ref_init_data w init)

private theorem seen_fold_ref_init {id : Ident} {ofs : Ptrofs}
    {l : List InitData} (w : Unusedglob.workset)
    (hin : InitData.Init_addrof id ofs ∈ l) :
    IS.In id (l.foldl Unusedglob.add_ref_init_data w).w_seen := by
  induction l generalizing w with
  | nil => simp at hin
  | cons init rest ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hin with heq | htail
      · cases heq
        exact seen_workset_incl
          (fold_ref_init_incl rest
            (Unusedglob.add_ref_init_data w (.Init_addrof id ofs)))
          (seen_add_workset id w)
      · exact ih (Unusedglob.add_ref_init_data w init) htail

/-- `Unusedglobproof.seen_add_ref_definition`. -/
theorem seen_add_ref_definition {pm : Unusedglob.prog_map} {id : Ident}
    {gd : Globdef RTL.fundef Unit} {id' : Ident} (w : Unusedglob.workset)
    (hget : PTree.get id pm = some gd) (href : ref_def gd id') :
    IS.In id' (Unusedglob.add_ref_definition pm id w).w_seen := by
  unfold Unusedglob.add_ref_definition
  rw [hget]
  cases gd with
  | Gfun fd =>
      cases fd with
      | Internal f => exact seen_add_ref_function w href
      | External ef => exact False.elim href
  | Gvar gv =>
      rcases href with ⟨ofs, hin⟩
      exact seen_fold_ref_init w hin

/-- `Unusedglobproof.seen_main_initial_workset`. -/
theorem seen_main_initial_workset (p : RTL.program) :
    IS.In p.prog_main (Unusedglob.initial_workset p).w_seen := by
  unfold Unusedglob.initial_workset
  exact seen_add_workset p.prog_main _

/-- `Unusedglobproof.seen_public_initial_workset`. -/
theorem seen_public_initial_workset (p : RTL.program) {id : Ident}
    (hin : id ∈ p.prog_public) :
    IS.In id (Unusedglob.initial_workset p).w_seen := by
  unfold Unusedglob.initial_workset
  exact seen_workset_incl (add_workset_incl p.prog_main _)
    (by
      rw [← addlist_workset_eq_foldl]
      exact seen_addlist_workset ⟨Unusedglob.IS.empty, []⟩ hin)

/-! ## Correctness of the dependency-graph traversal -/

section Analysis

variable (p : RTL.program)

private abbrev pm := prog_defmap p

/-- `Unusedglobproof.workset_invariant`. -/
def workset_invariant (w : Unusedglob.workset) : Prop :=
  ∀ id gd id', IS.In id w.w_seen → id ∉ w.w_todo →
    PTree.get id (pm p) = some gd → ref_def gd id' →
      IS.In id' w.w_seen

/-- `Unusedglobproof.used_set_closed`. -/
def used_set_closed (u : Unusedglob.IS.t) : Prop :=
  ∀ id gd id', IS.In id u → PTree.get id (pm p) = some gd →
    ref_def gd id' → IS.In id' u

/-- `Unusedglobproof.iter_step_invariant`. -/
theorem iter_step_invariant (w : Unusedglob.workset)
    (hinv : workset_invariant p w) :
    match Unusedglob.iter_step (pm p) w with
    | .inl u => used_set_closed p u
    | .inr w' => workset_invariant p w' := by
  unfold Unusedglob.iter_step
  cases htodo : w.w_todo with
  | nil =>
      simp only
      intro id gd id' hseen hget href
      exact hinv id gd id' hseen (by simp [htodo]) hget href
  | cons current rest =>
      simp only
      let base : Unusedglob.workset := ⟨w.w_seen, rest⟩
      have hinc : workset_incl base
          (Unusedglob.add_ref_definition (pm p) current base) :=
        add_ref_definition_incl (pm p) current base
      intro id gd id' hseen hnot hget href
      by_cases heq : current = id
      · subst id
        exact seen_add_ref_definition base hget href
      · rcases hinc.track id hseen with hold | htodo'
        · apply hinc.seen
          apply hinv id gd id' hold
          · rw [htodo]
            simp only [List.mem_cons]
            intro hmem
            rcases hmem with hid | hrest
            · exact heq hid.symm
            · exact hnot (hinc.todo hrest)
          · exact hget
          · exact href
        · exact False.elim (hnot htodo')

/-- `Unusedglobproof.used_globals_sound`. -/
theorem used_globals_sound {u : Unusedglob.IS.t}
    (hused : Unusedglob.used_globals p (pm p) = some u) :
    used_set_closed p u := by
  unfold Unusedglob.used_globals at hused
  apply PrimIter.iterate_prop
    (step := Unusedglob.iter_step (pm p))
    (P := workset_invariant p) (Q := used_set_closed p)
    (fun w hw => by
      have h := iter_step_invariant p w hw
      cases hs : Unusedglob.iter_step (pm p) w with
      | inl u =>
          rw [hs] at h
          simpa only using h
      | inr w' =>
          rw [hs] at h
          simpa only using h)
    (Unusedglob.initial_workset p) u hused
  intro id gd id' hseen hnot hget href
  have hinc := initial_workset_incl p
  rcases hinc.track id hseen with hempty | htodo
  · exact False.elim (FSetAVLplus.empty_1 hempty)
  · exact False.elim (hnot htodo)

/-- `Unusedglobproof.used_globals_incl`. -/
theorem used_globals_incl {u : Unusedglob.IS.t}
    (hused : Unusedglob.used_globals p (pm p) = some u) :
    IS.Subset (Unusedglob.initial_workset p).w_seen u := by
  unfold Unusedglob.used_globals at hused
  refine PrimIter.iterate_prop
    (step := Unusedglob.iter_step (pm p))
    (P := fun w =>
      IS.Subset (Unusedglob.initial_workset p).w_seen w.w_seen)
    (Q := fun result =>
      IS.Subset (Unusedglob.initial_workset p).w_seen result)
    ?_ (Unusedglob.initial_workset p) u hused ?_
  · intro w hsubset
    unfold Unusedglob.iter_step
    cases w.w_todo with
    | nil => exact hsubset
    | cons current rest =>
        have hinc := add_ref_definition_incl (pm p) current
          (⟨w.w_seen, rest⟩ : Unusedglob.workset)
        intro id hin
        exact hinc.seen (hsubset hin)
  · intro id hin
    exact hin

/-- `Unusedglobproof.used_globals_valid`. -/
theorem used_globals_valid {u : Unusedglob.IS.t}
    (hused : Unusedglob.used_globals p (pm p) = some u)
    (hdefined : Unusedglob.IS.for_all
      (Unusedglob.global_defined p (pm p)) u = true) :
    valid_used_set p u := by
  have hall := FSetAVLplus.for_all_2
    (s := u) (p := Unusedglob.global_defined p (pm p))
    (fun x y hxy => by subst y; rfl) hdefined
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro id gd id' hin hget href
    exact used_globals_sound p hused id gd id' hin hget href
  · exact used_globals_incl p hused (seen_main_initial_workset p)
  · intro id hin
    exact used_globals_incl p hused (seen_public_initial_workset p hin)
  · intro id hin
    have hdef := hall id hin
    unfold Unusedglob.global_defined at hdef
    cases hget : PTree.get id (pm p) with
    | none =>
        right
        simpa [hget] using hdef
    | some gd =>
        left
        have hpair : (id, gd) ∈ p.prog_defs := in_prog_defmap hget
        exact List.mem_map.mpr ⟨(id, gd), hpair, rfl⟩

end Analysis

/-! ## Properties of filtering global definitions -/

section Transformation

private def add_def (m : Unusedglob.prog_map)
    (idg : Ident × Globdef RTL.fundef Unit) : Unusedglob.prog_map :=
  PTree.set idg.1 idg.2 m

/-- `Unusedglobproof.filter_globdefs_accu`. -/
theorem filter_globdefs_accu
    (defs accu₁ accu₂ : List (Ident × Globdef RTL.fundef Unit))
    (u : Unusedglob.IS.t) :
    Unusedglob.filter_globdefs u (accu₁ ++ accu₂) defs =
      Unusedglob.filter_globdefs u accu₁ defs ++ accu₂ := by
  induction defs generalizing accu₁ u with
  | nil => rfl
  | cons idg rest ih =>
      rcases idg with ⟨id, gd⟩
      simp only [Unusedglob.filter_globdefs]
      split
      · rw [← ih]
        rfl
      · exact ih accu₁ u

/-- `Unusedglobproof.filter_globdefs_nil`. -/
theorem filter_globdefs_nil (u : Unusedglob.IS.t)
    (accu defs : List (Ident × Globdef RTL.fundef Unit)) :
    Unusedglob.filter_globdefs u accu defs =
      Unusedglob.filter_globdefs u [] defs ++ accu := by
  simpa using filter_globdefs_accu defs [] accu u

private theorem mem_remove_false {id removed : Ident}
    {u : Unusedglob.IS.t} (hmem : Unusedglob.IS.mem id u = false) :
    Unusedglob.IS.mem id (Unusedglob.IS.remove removed u) = false := by
  cases hrem : Unusedglob.IS.mem id (Unusedglob.IS.remove removed u) with
  | false => rfl
  | true =>
      have hin := FSetAVLplus.remove_3 (FSetAVLplus.mem_2 hrem)
      have := FSetAVLplus.mem_1 hin
      have hfalse : FSetAVLplus.mem id u = false := hmem
      rw [hfalse] at this
      contradiction

private theorem mem_remove_true {id removed : Ident}
    {u : Unusedglob.IS.t} (hne : removed ≠ id)
    (hmem : Unusedglob.IS.mem id u = true) :
    Unusedglob.IS.mem id (Unusedglob.IS.remove removed u) = true :=
  FSetAVLplus.mem_1
    (FSetAVLplus.remove_2 hne (FSetAVLplus.mem_2 hmem))

/-- `Unusedglobproof.filter_globdefs_map_1`. -/
theorem filter_globdefs_map_1 (id : Ident)
    (l : List (Ident × Globdef RTL.fundef Unit))
    (u : Unusedglob.IS.t) (m₁ : Unusedglob.prog_map)
    (hmem : Unusedglob.IS.mem id u = false)
    (hget : PTree.get id m₁ = none) :
    PTree.get id
      ((Unusedglob.filter_globdefs u [] l).foldl add_def m₁) = none := by
  induction l generalizing u m₁ with
  | nil => exact hget
  | cons idg rest ih =>
      rcases idg with ⟨id₁, gd₁⟩
      simp only [Unusedglob.filter_globdefs]
      split
      · rename_i hkeep
        rw [filter_globdefs_nil, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, add_def]
        have hne : id ≠ id₁ := by
          intro heq
          subst id₁
          rw [hmem] at hkeep
          contradiction
        rw [PTree.gso id id₁ gd₁ _ hne]
        exact ih (Unusedglob.IS.remove id₁ u) m₁
          (mem_remove_false hmem) hget
      · exact ih u m₁ hmem hget

/-- `Unusedglobproof.filter_globdefs_map_2`. -/
theorem filter_globdefs_map_2 (id : Ident)
    (l : List (Ident × Globdef RTL.fundef Unit))
    (u : Unusedglob.IS.t) (m₁ m₂ : Unusedglob.prog_map)
    (hmem : Unusedglob.IS.mem id u = true)
    (hget : PTree.get id m₁ = PTree.get id m₂) :
    PTree.get id
      ((Unusedglob.filter_globdefs u [] l).foldl add_def m₁) =
    PTree.get id (l.reverse.foldl add_def m₂) := by
  induction l generalizing u m₁ m₂ with
  | nil => exact hget
  | cons idg rest ih =>
      rcases idg with ⟨id₁, gd₁⟩
      simp only [Unusedglob.filter_globdefs]
      rw [List.reverse_cons, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      split
      · rename_i hkeep
        rw [filter_globdefs_nil, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, add_def]
        by_cases heq : id = id₁
        · subst id₁
          rw [PTree.gss, PTree.gss]
        · rw [PTree.gso id id₁ gd₁ _ heq,
              PTree.gso id id₁ gd₁ _ heq]
          exact ih (Unusedglob.IS.remove id₁ u) m₁ m₂
            (mem_remove_true (Ne.symm heq) hmem) hget
      · rename_i hdrop
        have hne : id ≠ id₁ := by
          intro heq
          subst id₁
          rw [hmem] at hdrop
          contradiction
        simp only [add_def]
        rw [PTree.gso id id₁ gd₁ _ hne]
        exact ih u m₁ m₂ hmem hget

/-- `Unusedglobproof.filter_globdefs_map`. -/
theorem filter_globdefs_map (id : Ident) (u : Unusedglob.IS.t)
    (defs : List (Ident × Globdef RTL.fundef Unit)) :
    PTree.get id
      (PTree.of_list (Unusedglob.filter_globdefs u [] defs.reverse)) =
    if Unusedglob.IS.mem id u then PTree.get id (PTree.of_list defs)
    else none := by
  cases hmem : Unusedglob.IS.mem id u with
  | false =>
      simp only [Bool.false_eq_true, if_false]
      unfold PTree.of_list
      change PTree.get id
        ((Unusedglob.filter_globdefs u [] defs.reverse).foldl
          add_def (PTree.empty _)) = none
      exact filter_globdefs_map_1 id defs.reverse u (PTree.empty _) hmem
        (PTree.gempty (Globdef RTL.fundef Unit) id)
  | true =>
      simp only [if_true]
      unfold PTree.of_list
      change PTree.get id
          ((Unusedglob.filter_globdefs u [] defs.reverse).foldl
            add_def (PTree.empty _)) =
        PTree.get id (defs.foldl add_def (PTree.empty _))
      simpa only [List.reverse_reverse] using
        filter_globdefs_map_2 id defs.reverse u
          (PTree.empty _) (PTree.empty _) hmem rfl

/-- `Unusedglobproof.filter_globdefs_domain`. -/
theorem filter_globdefs_domain {id : Ident}
    (l : List (Ident × Globdef RTL.fundef Unit))
    (u : Unusedglob.IS.t)
    (hin : id ∈ (Unusedglob.filter_globdefs u [] l).map Prod.fst) :
    IS.In id u ∧ id ∈ l.map Prod.fst := by
  induction l generalizing u with
  | nil =>
      simp only [Unusedglob.filter_globdefs, List.map_nil,
        List.not_mem_nil] at hin
  | cons idg rest ih =>
      rcases idg with ⟨id₁, gd₁⟩
      simp only [Unusedglob.filter_globdefs] at hin
      split at hin
      · rename_i hkeep
        rw [filter_globdefs_nil, List.map_append] at hin
        rcases List.mem_append.mp hin with htail | hhead
        · obtain ⟨hinu, hinrest⟩ :=
            ih (Unusedglob.IS.remove id₁ u) htail
          exact ⟨FSetAVLplus.remove_3 hinu,
            List.mem_cons_of_mem id₁ hinrest⟩
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hhead
          subst id
          exact ⟨FSetAVLplus.mem_2 hkeep, List.mem_cons_self⟩
      · rename_i hdrop
        obtain ⟨hinu, hinrest⟩ := ih u hin
        exact ⟨hinu, List.mem_cons_of_mem id₁ hinrest⟩

/-- `Unusedglobproof.filter_globdefs_unique_names`. -/
theorem filter_globdefs_unique_names
    (l : List (Ident × Globdef RTL.fundef Unit))
    (u : Unusedglob.IS.t) :
    ((Unusedglob.filter_globdefs u [] l).map Prod.fst).Nodup := by
  induction l generalizing u with
  | nil => exact .nil
  | cons idg rest ih =>
      rcases idg with ⟨id₁, gd₁⟩
      simp only [Unusedglob.filter_globdefs]
      split
      · rw [filter_globdefs_nil, List.map_append]
        apply List.nodup_append.mpr
        refine ⟨ih (Unusedglob.IS.remove id₁ u), by simp, ?_⟩
        intro id hin b hb
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        subst b
        have hdomain := filter_globdefs_domain rest
          (Unusedglob.IS.remove id₁ u) hin
        exact (FSetAVLplus.in_remove.mp hdomain.1).1.symm
      · exact ih u

end Transformation

/-- `Unusedglobproof.transf_program_match`. -/
theorem transf_program_match {p tp : RTL.program}
    (htransf : Unusedglob.transform_program p = .ok tp) : match_prog p tp := by
  unfold Unusedglob.transform_program at htransf
  cases hused : Unusedglob.used_globals p (prog_defmap p) with
  | none => simp [hused] at htransf
  | some used =>
      cases hdefined : Unusedglob.IS.for_all
          (Unusedglob.global_defined p (prog_defmap p)) used with
      | false => simp [hused, hdefined] at htransf
      | true =>
          have htp : tp =
              { prog_defs := Unusedglob.filter_globdefs used [] p.prog_defs.reverse
                prog_public := p.prog_public
                prog_main := p.prog_main } := by
            simpa [hused, hdefined] using htransf.symm
          subst tp
          refine ⟨used, used_globals_valid p hused hdefined, ?_⟩
          refine ⟨rfl, rfl, ?_, ?_⟩
          · intro id
            exact filter_globdefs_map id used p.prog_defs
          · exact filter_globdefs_unique_names p.prog_defs.reverse used

/-! ## Semantic preservation -/

section Soundness

variable [ExternalCalls]
variable (p tp : RTL.program) (used : Unusedglob.IS.t)
variable (USED_VALID : valid_used_set p used)
variable (TRANSF : match_prog_1 used p tp)

private abbrev ge := Genv.globalenv p
private abbrev tge := Genv.globalenv tp
private abbrev pm' := prog_defmap p

/-- `Unusedglobproof.kept`. -/
def kept (id : Ident) : Prop := IS.In id used

include USED_VALID in
omit [ExternalCalls] in
/-- `Unusedglobproof.kept_closed`. -/
theorem kept_closed {id id' : Ident} {gd : Globdef RTL.fundef Unit}
    (hkeep : kept used id) (hget : PTree.get id (pm' p) = some gd)
    (href : ref_def gd id') : kept used id' :=
  valid_used_set.used_closed USED_VALID id gd id' hkeep hget href

include USED_VALID in
omit [ExternalCalls] TRANSF in
/-- `Unusedglobproof.kept_main`. -/
theorem kept_main : kept used p.prog_main :=
  valid_used_set.used_main USED_VALID

include USED_VALID in
omit [ExternalCalls] TRANSF in
/-- `Unusedglobproof.kept_public`. -/
theorem kept_public {id : Ident} (hin : id ∈ p.prog_public) : kept used id :=
  valid_used_set.used_public USED_VALID id hin

include TRANSF in
omit [ExternalCalls] USED_VALID in
/-- `Unusedglobproof.transform_find_symbol_1`. -/
theorem transform_find_symbol_1 {id : Ident} {b : Block}
    (hfind : Genv.find_symbol (ge p) id = some b) (hkeep : kept used id) :
    ∃ b', Genv.find_symbol (tge tp) id = some b' := by
  obtain ⟨gd, hget⟩ := prog_defmap_dom (Genv.find_symbol_inversion p hfind)
  apply Genv.find_symbol_exists tp
  apply in_prog_defmap
  have hmem : Unusedglob.IS.mem id used = true :=
    FSetAVLplus.mem_1 hkeep
  rw [match_prog_1.match_prog_def TRANSF id, hmem]
  exact hget

include TRANSF in
omit [ExternalCalls] USED_VALID in
/-- `Unusedglobproof.transform_find_symbol_2`. -/
theorem transform_find_symbol_2 {id : Ident} {b : Block}
    (hfind : Genv.find_symbol (tge tp) id = some b) :
    kept used id ∧ ∃ b', Genv.find_symbol (ge p) id = some b' := by
  obtain ⟨gd, hget⟩ := prog_defmap_dom (Genv.find_symbol_inversion tp hfind)
  rw [match_prog_1.match_prog_def TRANSF id] at hget
  cases hmem : Unusedglob.IS.mem id used with
  | false => simp [hmem] at hget
  | true =>
      refine ⟨FSetAVLplus.mem_2 hmem, ?_⟩
      apply Genv.find_symbol_exists p
      exact in_prog_defmap (by simpa [hmem] using hget)

/-- `Unusedglobproof.meminj_preserves_globals`. -/
structure meminj_preserves_globals (f : Meminj) : Prop where
  symbols_inject_1 : ∀ id b b' delta,
    f b = some (b', delta) → Genv.find_symbol (ge p) id = some b →
      delta = 0 ∧ Genv.find_symbol (tge tp) id = some b'
  symbols_inject_2 : ∀ id b,
    kept used id → Genv.find_symbol (ge p) id = some b →
      ∃ b', Genv.find_symbol (tge tp) id = some b' ∧ f b = some (b', 0)
  symbols_inject_3 : ∀ id b', Genv.find_symbol (tge tp) id = some b' →
    ∃ b, Genv.find_symbol (ge p) id = some b ∧ f b = some (b', 0)
  defs_inject : ∀ b b' delta gd,
    f b = some (b', delta) → Genv.find_def (ge p) b = some gd →
      Genv.find_def (tge tp) b' = some gd ∧ delta = 0 ∧
        ∀ id, ref_def gd id → kept used id
  defs_rev_inject : ∀ b b' delta gd,
    f b = some (b', delta) → Genv.find_def (tge tp) b' = some gd →
      Genv.find_def (ge p) b = some gd ∧ delta = 0

/-- `Unusedglobproof.init_meminj`. -/
def init_meminj : Meminj := fun b =>
  match Genv.invert_symbol (ge p) b with
  | some id =>
      match Genv.find_symbol (tge tp) id with
      | some b' => some (b', 0)
      | none => none
  | none => none

omit [ExternalCalls] USED_VALID TRANSF in
/-- `Unusedglobproof.init_meminj_eq`. -/
theorem init_meminj_eq {id : Ident} {b b' : Block}
    (hfind : Genv.find_symbol (ge p) id = some b)
    (htfind : Genv.find_symbol (tge tp) id = some b') :
    init_meminj p tp b = some (b', 0) := by
  simp [init_meminj, Genv.find_invert_symbol hfind, htfind]

omit [ExternalCalls] USED_VALID TRANSF in
/-- `Unusedglobproof.init_meminj_invert`. -/
theorem init_meminj_invert {b b' : Block} {delta : Int}
    (hinj : init_meminj p tp b = some (b', delta)) :
    delta = 0 ∧ ∃ id, Genv.find_symbol (ge p) id = some b ∧
      Genv.find_symbol (tge tp) id = some b' := by
  unfold init_meminj at hinj
  cases hinv : Genv.invert_symbol (ge p) b with
  | none => simp [hinv] at hinj
  | some id =>
      cases hfind : Genv.find_symbol (tge tp) id with
      | none => simp [hinv, hfind] at hinj
      | some found =>
          simp [hinv, hfind] at hinj
          obtain ⟨rfl, rfl⟩ := hinj
          exact ⟨rfl, id, Genv.invert_find_symbol hinv, hfind⟩

include USED_VALID TRANSF in
omit [ExternalCalls] in
/-- `Unusedglobproof.init_meminj_preserves_globals`. -/
theorem init_meminj_preserves_globals :
    meminj_preserves_globals p tp used (init_meminj p tp) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro id b b' delta hinj hfind
    obtain ⟨rfl, id', hfind', htfind⟩ :=
      init_meminj_invert p tp hinj
    have hid : id' = id := (ge p).genv_vars_inj hfind' hfind
    subst id'
    exact ⟨rfl, htfind⟩
  · intro id b hkeep hfind
    obtain ⟨b', htfind⟩ :=
      transform_find_symbol_1 p tp used TRANSF hfind hkeep
    exact ⟨b', htfind, init_meminj_eq p tp hfind htfind⟩
  · intro id b' htfind
    obtain ⟨hkeep, b, hfind⟩ :=
      transform_find_symbol_2 p tp used TRANSF htfind
    exact ⟨b, hfind, init_meminj_eq p tp hfind htfind⟩
  · intro b b' delta gd hinj hdef
    obtain ⟨rfl, id, hfind, htfind⟩ :=
      init_meminj_invert p tp hinj
    have hget : PTree.get id (pm' p) = some gd :=
      (Genv.find_def_symbol p).2 ⟨b, hfind, hdef⟩
    have hkeep : kept used id :=
      (transform_find_symbol_2 p tp used TRANSF htfind).1
    have htget : PTree.get id (prog_defmap tp) = some gd := by
      have hmem : Unusedglob.IS.mem id used = true :=
        FSetAVLplus.mem_1 hkeep
      rw [match_prog_1.match_prog_def TRANSF id, hmem]
      exact hget
    obtain ⟨found, htfind', htdef⟩ := (Genv.find_def_symbol tp).1 htget
    have hblock : found = b' := by
      rw [htfind] at htfind'
      exact (Option.some.inj htfind').symm
    subst found
    exact ⟨htdef, rfl, fun id' href =>
      kept_closed p used USED_VALID hkeep hget href⟩
  · intro b b' delta gd hinj htdef
    obtain ⟨rfl, id, hfind, htfind⟩ :=
      init_meminj_invert p tp hinj
    have htget : PTree.get id (prog_defmap tp) = some gd :=
      (Genv.find_def_symbol tp).2 ⟨b', htfind, htdef⟩
    rw [match_prog_1.match_prog_def TRANSF id] at htget
    cases hmem : Unusedglob.IS.mem id used with
    | false => simp [hmem] at htget
    | true =>
        have hget : PTree.get id (pm' p) = some gd := by
          simpa [hmem] using htget
        obtain ⟨found, hfind', hdef⟩ := (Genv.find_def_symbol p).1 hget
        have hblock : found = b := by
          rw [hfind] at hfind'
          exact (Option.some.inj hfind').symm
        subst found
        exact ⟨hdef, rfl⟩

include USED_VALID TRANSF in
omit [ExternalCalls] in
/-- `Unusedglobproof.globals_symbols_inject`. -/
theorem globals_symbols_inject {j : Meminj}
    (hglobals : meminj_preserves_globals p tp used j) :
    symbols_inject j (Genv.to_senv (ge p)) (Genv.to_senv (tge tp)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro id
    have hpublic : tp.prog_public = p.prog_public :=
      match_prog_1.match_prog_public TRANSF
    cases htfind : Genv.find_symbol (tge tp) id with
    | some tb =>
        obtain ⟨b, hfind, hinj⟩ :=
          meminj_preserves_globals.symbols_inject_3 hglobals id tb htfind
        simp [Genv.to_senv, Genv.public_symbol, Genv.globalenv_public,
          hpublic, htfind, hfind]
    | none =>
        cases hfind : Genv.find_symbol (ge p) id with
        | none =>
            simp [Genv.to_senv, Genv.public_symbol, Genv.globalenv_public,
              hpublic, htfind, hfind]
        | some b =>
            by_cases hpub : id ∈ p.prog_public
            · have hkeep := kept_public p used USED_VALID hpub
              obtain ⟨tb, htfind', hinj⟩ :=
                meminj_preserves_globals.symbols_inject_2 hglobals
                  id b hkeep hfind
              rw [htfind] at htfind'
              contradiction
            · simp [Genv.to_senv, Genv.public_symbol,
                Genv.globalenv_public, hpublic, htfind, hfind,
                hpub]
  · intro id b₁ b₂ delta hinj hfind
    exact meminj_preserves_globals.symbols_inject_1 hglobals
      id b₁ b₂ delta hinj hfind
  · intro id b₁ hpub hfind
    have hin : id ∈ p.prog_public := by
      have hp := hpub
      simp only [Genv.to_senv, Genv.public_symbol, Bool.and_eq_true,
        Genv.globalenv_public] at hp
      simpa using hp.2
    obtain ⟨b₂, htfind, hinj⟩ :=
      meminj_preserves_globals.symbols_inject_2 hglobals id b₁
        (kept_public p used USED_VALID hin) hfind
    exact ⟨b₂, hinj, htfind⟩
  · intro b₁ b₂ delta hinj
    cases hvar₁ : Genv.find_var_info (ge p) b₁ with
    | some gv =>
        have hdef₁ := (Genv.find_var_info_iff).1 hvar₁
        obtain ⟨hdef₂, hzero, hrefs⟩ :=
          meminj_preserves_globals.defs_inject hglobals
            b₁ b₂ delta (.Gvar gv) hinj hdef₁
        have hvar₂ := (Genv.find_var_info_iff).2 hdef₂
        simp [Genv.to_senv, Genv.block_is_volatile, hvar₁, hvar₂]
    | none =>
        cases hvar₂ : Genv.find_var_info (tge tp) b₂ with
        | none =>
            simp [Genv.to_senv, Genv.block_is_volatile, hvar₁, hvar₂]
        | some gv =>
            have hdef₂ := (Genv.find_var_info_iff).1 hvar₂
            obtain ⟨hdef₁, hzero⟩ :=
              meminj_preserves_globals.defs_rev_inject hglobals
                b₁ b₂ delta (.Gvar gv) hinj hdef₂
            have hvar₁' := (Genv.find_var_info_iff).2 hdef₁
            rw [hvar₁] at hvar₁'
            contradiction

omit [ExternalCalls] USED_VALID TRANSF in
/-- `Unusedglobproof.symbol_address_inject`. -/
theorem symbol_address_inject {j : Meminj} {id : Ident} (ofs : Ptrofs)
    (hglobals : meminj_preserves_globals p tp used j)
    (hkeep : kept used id) :
    Val.inject j (Genv.symbol_address (ge p) id ofs)
      (Genv.symbol_address (tge tp) id ofs) := by
  unfold Genv.symbol_address
  cases hfind : Genv.find_symbol (ge p) id with
  | none => exact .val_inject_undef _
  | some b =>
      obtain ⟨b', htfind, hinj⟩ :=
        meminj_preserves_globals.symbols_inject_2 hglobals
          id b hkeep hfind
      rw [htfind]
      exact .inject_ptr b ofs b' ofs 0 hinj (by
        change ofs = POfs.add ofs POfs.zero
        exact (POfs.add_zero ofs).symm)

/-! ### Register sets -/

/-- `Unusedglobproof.regset_inject`. -/
def regset_inject (f : Meminj) (rs rs' : RTL.regset) : Prop :=
  ∀ r, Val.inject f (Regmap.get r rs) (Regmap.get r rs')

omit [ExternalCalls] USED_VALID TRANSF in
/-- `Unusedglobproof.regs_inject`. -/
theorem regs_inject {f : Meminj} {rs rs' : RTL.regset}
    (hinj : regset_inject f rs rs') (l : List reg) :
    Val.inject_list f (rs ## l) (rs' ## l) := by
  unfold regset_inject at hinj
  induction l with
  | nil => exact .inject_list_nil
  | cons r rest ih => exact .inject_list_cons (hinj r) ih

omit [ExternalCalls] USED_VALID TRANSF in
/-- `Unusedglobproof.set_reg_inject`. -/
theorem set_reg_inject {f : Meminj} {rs rs' : RTL.regset} {r : reg}
    {v v' : Val} (hrs : regset_inject f rs rs')
    (hv : Val.inject f v v') :
    regset_inject f (Regmap.set r v rs) (Regmap.set r v' rs') := by
  unfold regset_inject at hrs ⊢
  intro r'
  rw [Regmap.gsspec, Regmap.gsspec]
  split
  · exact hv
  · exact hrs r'

omit [ExternalCalls] USED_VALID TRANSF in
/-- `Unusedglobproof.set_res_inject`. -/
theorem set_res_inject {f : Meminj} {rs rs' : RTL.regset}
    {res : BuiltinRes reg} {v v' : Val} (hrs : regset_inject f rs rs')
    (hv : Val.inject f v v') :
    regset_inject f (regmap_setres res v rs)
      (regmap_setres res v' rs') := by
  cases res <;> simp only [regmap_setres]
  case BR r => exact set_reg_inject hrs hv
  all_goals exact hrs

omit [ExternalCalls] USED_VALID TRANSF in
/-- `Unusedglobproof.regset_inject_incr`. -/
theorem regset_inject_incr {f f' : Meminj} {rs rs' : RTL.regset}
    (hrs : regset_inject f rs rs') (hincr : inject_incr f f') :
    regset_inject f' rs rs' := by
  unfold regset_inject at hrs ⊢
  intro r
  exact val_inject_incr f f' _ _ hincr (hrs r)

omit [ExternalCalls] USED_VALID TRANSF in
/-- `Unusedglobproof.regset_undef_inject`. -/
theorem regset_undef_inject (f : Meminj) :
    regset_inject f (Regmap.init .Vundef) (Regmap.init .Vundef) := by
  unfold regset_inject
  intro r
  exact .val_inject_undef _

omit [ExternalCalls] USED_VALID TRANSF in
/-- `Unusedglobproof.init_regs_inject`. -/
theorem init_regs_inject {f : Meminj} {args args' : List Val}
    (hargs : Val.inject_list f args args') (params : List reg) :
    regset_inject f (RTL.init_regs args params) (RTL.init_regs args' params) := by
  induction hargs generalizing params with
  | inject_list_nil =>
      cases params <;> exact regset_undef_inject f
  | inject_list_cons hv htail ih =>
      cases params with
      | nil => exact regset_undef_inject f
      | cons r rest =>
          exact set_reg_inject (ih rest) hv

/-! ### Matching stacks and states -/

omit [ExternalCalls] USED_VALID TRANSF in
/-- `Unusedglobproof.match_stacks`. -/
inductive match_stacks (j : Meminj) : List RTL.Stackframe →
    List RTL.Stackframe → Block → Block → Prop where
  | match_stacks_nil (bound tbound : Block)
      (hglobals : meminj_preserves_globals p tp used j)
      (hbound : Pos.le (ge p).genv_next bound)
      (htbound : Pos.le (tge tp).genv_next tbound) :
      match_stacks j [] [] bound tbound
  | match_stacks_cons (res : reg) (f : RTL.Function)
      (sp : Block) (pc : node) (rs : RTL.regset)
      (s : List RTL.Stackframe) (tsp : Block) (trs : RTL.regset)
      (ts : List RTL.Stackframe) (bound tbound : Block)
      (hstacks : match_stacks j s ts sp tsp)
      (hkept : ∀ id, ref_function f id → kept used id)
      (hspinj : j sp = some (tsp, 0))
      (hreginj : regset_inject j rs trs)
      (hbelow : Pos.lt sp bound) (htbelow : Pos.lt tsp tbound) :
      match_stacks j
        (.Stackframe res f (.Vptr sp POfs.zero) pc rs :: s)
        (.Stackframe res f (.Vptr tsp POfs.zero) pc trs :: ts)
        bound tbound

omit [ExternalCalls] USED_VALID TRANSF in
/-- `Unusedglobproof.match_stacks_preserves_globals`. -/
theorem match_stacks_preserves_globals {j : Meminj}
    {s ts : List RTL.Stackframe} {bound tbound : Block}
    (h : match_stacks p tp used j s ts bound tbound) :
    meminj_preserves_globals p tp used j := by
  induction h with
  | match_stacks_nil _ _ hglobals _ _ => exact hglobals
  | match_stacks_cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

omit [ExternalCalls] USED_VALID TRANSF in
/-- `Unusedglobproof.match_stacks_bound`. -/
theorem match_stacks_bound {j : Meminj} {s ts : List RTL.Stackframe}
    {bound tbound bound' tbound' : Block}
    (h : match_stacks p tp used j s ts bound tbound)
    (hbound : Pos.le bound bound') (htbound : Pos.le tbound tbound') :
    match_stacks p tp used j s ts bound' tbound' := by
  cases h with
  | match_stacks_nil _ _ hglobals hge htge =>
      exact .match_stacks_nil bound' tbound' hglobals
        (Pos.le_trans hge hbound) (Pos.le_trans htge htbound)
  | match_stacks_cons res f sp pc rs s tsp trs ts _ _ hstacks
      hkept hspinj hreginj hbelow htbelow =>
      exact .match_stacks_cons res f sp pc rs s tsp trs ts bound' tbound'
        hstacks hkept hspinj hreginj
        (Pos.lt_le_trans hbelow hbound) (Pos.lt_le_trans htbelow htbound)

omit [ExternalCalls] USED_VALID TRANSF in
/-- `Unusedglobproof.match_stacks_incr`. -/
theorem match_stacks_incr {j j' : Meminj} (hincr : inject_incr j j')
    {s ts : List RTL.Stackframe} {bound tbound : Block}
    (hstacks : match_stacks p tp used j s ts bound tbound)
    (hnew : ∀ b₁ b₂ delta, j b₁ = none →
      j' b₁ = some (b₂, delta) →
      Pos.le bound b₁ ∧ Pos.le tbound b₂) :
    match_stacks p tp used j' s ts bound tbound := by
  induction hstacks generalizing j' with
  | match_stacks_nil bound tbound hglobals hge htge =>
      have sameSource : ∀ {b b' delta}, Pos.lt b (ge p).genv_next →
          j' b = some (b', delta) → j b = some (b', delta) := by
        intro b b' delta hlt hj'
        cases hj : j b with
        | none =>
            obtain ⟨hb, htb⟩ := hnew b b' delta hj hj'
            exact False.elim (Pos.lt_irrefl b
              (Pos.lt_le_trans hlt (Pos.le_trans hge hb)))
        | some mapped =>
            rcases mapped with ⟨mapped, ofs⟩
            have hjincr := hincr b mapped ofs hj
            have hp : (mapped, ofs) = (b', delta) :=
              Option.some.inj (hjincr.symm.trans hj')
            cases hp
            rfl
      have sameTarget : ∀ {b b' delta}, Pos.lt b' (tge tp).genv_next →
          j' b = some (b', delta) → j b = some (b', delta) := by
        intro b b' delta hlt hj'
        cases hj : j b with
        | none =>
            obtain ⟨hb, htb⟩ := hnew b b' delta hj hj'
            exact False.elim (Pos.lt_irrefl b'
              (Pos.lt_le_trans hlt (Pos.le_trans htge htb)))
        | some mapped =>
            rcases mapped with ⟨mapped, ofs⟩
            have hjincr := hincr b mapped ofs hj
            have hp : (mapped, ofs) = (b', delta) :=
              Option.some.inj (hjincr.symm.trans hj')
            cases hp
            rfl
      apply match_stacks.match_stacks_nil bound tbound
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro id b b' delta hj' hfind
          exact meminj_preserves_globals.symbols_inject_1 hglobals
            id b b' delta
            (sameSource ((ge p).genv_symb_range hfind) hj') hfind
        · intro id b hkeep hfind
          obtain ⟨b', htfind, hj⟩ :=
            meminj_preserves_globals.symbols_inject_2 hglobals
              id b hkeep hfind
          exact ⟨b', htfind, hincr b b' 0 hj⟩
        · intro id b' htfind
          obtain ⟨b, hfind, hj⟩ :=
            meminj_preserves_globals.symbols_inject_3 hglobals id b' htfind
          exact ⟨b, hfind, hincr b b' 0 hj⟩
        · intro b b' delta gd hj' hdef
          exact meminj_preserves_globals.defs_inject hglobals
            b b' delta gd
            (sameSource ((ge p).genv_defs_range hdef) hj') hdef
        · intro b b' delta gd hj' htdef
          exact meminj_preserves_globals.defs_rev_inject hglobals
            b b' delta gd
            (sameTarget ((tge tp).genv_defs_range htdef) hj') htdef
      · exact hge
      · exact htge
  | match_stacks_cons res f sp pc rs s tsp trs ts bound tbound htail
      hkept hspinj hreginj hbelow htbelow ih =>
      apply match_stacks.match_stacks_cons res f sp pc rs s tsp trs ts bound tbound
      · apply ih hincr
        intro b₁ b₂ delta hj hj'
        obtain ⟨hb, htb⟩ := hnew b₁ b₂ delta hj hj'
        exact ⟨Pos.le_trans (Pos.lt_le hbelow) hb,
          Pos.le_trans (Pos.lt_le htbelow) htb⟩
      · exact hkept
      · exact hincr sp tsp 0 hspinj
      · exact regset_inject_incr hreginj hincr
      · exact hbelow
      · exact htbelow

omit [ExternalCalls] USED_VALID TRANSF in
/-- `Unusedglobproof.match_states`. -/
inductive match_states : RTL.State → RTL.State → Prop where
  | match_states_regular (s : List RTL.Stackframe) (f : RTL.Function)
      (sp : Block) (pc : node) (rs : RTL.regset) (m : Mem)
      (ts : List RTL.Stackframe) (tsp : Block) (trs : RTL.regset)
      (tm : Mem) (j : Meminj)
      (hstacks : match_stacks p tp used j s ts sp tsp)
      (hkept : ∀ id, ref_function f id → kept used id)
      (hspinj : j sp = some (tsp, 0))
      (hreginj : regset_inject j rs trs)
      (hmeminj : Mem.inject j m tm) :
      match_states
        (.State s f (.Vptr sp POfs.zero) pc rs m)
        (.State ts f (.Vptr tsp POfs.zero) pc trs tm)
  | match_states_call (s : List RTL.Stackframe) (fd : RTL.fundef)
      (args : List Val) (m : Mem) (ts : List RTL.Stackframe)
      (targs : List Val) (tm : Mem) (j : Meminj)
      (hstacks : match_stacks p tp used j s ts m.nextblock tm.nextblock)
      (hkept : ∀ id, ref_fundef fd id → kept used id)
      (harginj : Val.inject_list j args targs)
      (hmeminj : Mem.inject j m tm) :
      match_states (.Callstate s fd args m) (.Callstate ts fd targs tm)
  | match_states_return (s : List RTL.Stackframe) (res : Val) (m : Mem)
      (ts : List RTL.Stackframe) (tres : Val) (tm : Mem) (j : Meminj)
      (hstacks : match_stacks p tp used j s ts m.nextblock tm.nextblock)
      (hresinj : Val.inject j res tres)
      (hmeminj : Mem.inject j m tm) :
      match_states (.Returnstate s res m) (.Returnstate ts tres tm)

include USED_VALID TRANSF in
/-- `Unusedglobproof.external_call_inject`. -/
theorem external_call_inject {ef : ExternalFunction} {vargs : List Val}
    {m₁ : Mem} {t : Trace} {vres : Val} {m₂ : Mem} {f : Meminj}
    {m₁' : Mem} {vargs' : List Val}
    (hglobals : meminj_preserves_globals p tp used f)
    (hcall : external_call ef (Genv.to_senv (ge p))
      vargs m₁ t vres m₂)
    (hmem : Mem.inject f m₁ m₁')
    (hargs : Val.inject_list f vargs vargs') :
    ∃ f' vres' m₂',
      external_call ef (Genv.to_senv (tge tp))
        vargs' m₁' t vres' m₂' ∧
      Val.inject f' vres vres' ∧ Mem.inject f' m₂ m₂' ∧
      Mem.unchanged_on (loc_unmapped f) m₁ m₂ ∧
      Mem.unchanged_on (loc_out_of_reach f m₁) m₁' m₂' ∧
      inject_incr f f' ∧ inject_separated f f' m₁ m₁' :=
  external_call_mem_inject_gen ef
    (Genv.to_senv (ge p)) (Genv.to_senv (tge tp))
    vargs m₁ t vres m₂ f m₁' vargs'
    (globals_symbols_inject p tp used USED_VALID TRANSF hglobals)
    hcall hmem hargs

omit [ExternalCalls] USED_VALID TRANSF in
private theorem inject_ptr_source_inv {j : Meminj} {b : Block}
    {ofs : Ptrofs} {v : Val} (h : Val.inject j (.Vptr b ofs) v) :
    ∃ b' ofs' delta, v = .Vptr b' ofs' ∧ j b = some (b', delta) ∧
      ofs' = POfs.add ofs (POfs.repr delta) := by
  cases h with
  | inject_ptr _ _ b' ofs' delta hinj heq =>
      exact ⟨b', ofs', delta, rfl, hinj, heq⟩

omit [ExternalCalls] USED_VALID TRANSF in
/-- `Unusedglobproof.find_function_inject`. -/
theorem find_function_inject {j : Meminj} {ros : Sum reg Ident}
    {rs trs : RTL.regset} {fd : RTL.fundef}
    (hglobals : meminj_preserves_globals p tp used j)
    (hfind : RTL.find_function (ge p) ros rs = some fd)
    (hkind : match ros with
      | .inl _ => regset_inject j rs trs
      | .inr id => kept used id) :
    RTL.find_function (tge tp) ros trs = some fd ∧
      ∀ id, ref_fundef fd id → kept used id := by
  cases ros with
  | inr id =>
      simp only [RTL.find_function] at hfind ⊢
      cases hs : Genv.find_symbol (ge p) id with
      | none => simp [hs] at hfind
      | some b =>
          simp only [hs] at hfind
          obtain ⟨tb, hts, hinj⟩ :=
            meminj_preserves_globals.symbols_inject_2 hglobals
              id b hkind hs
          rw [hts]
          have hdef := Genv.find_funct_ptr_iff.mp hfind
          obtain ⟨htdef, hzero, href⟩ :=
            meminj_preserves_globals.defs_inject hglobals
              b tb 0 (.Gfun fd) hinj hdef
          exact ⟨Genv.find_funct_ptr_iff.mpr htdef,
            fun id' href' => href id' href'⟩
  | inl r =>
      simp only [RTL.find_function] at hfind ⊢
      obtain ⟨b, hval⟩ := Genv.find_funct_inv hfind
      have hptr : Genv.find_funct_ptr (ge p) b = some fd := by
        rw [hval] at hfind
        simpa using hfind
      unfold regset_inject at hkind
      have hv := hkind r
      rw [hval] at hv
      obtain ⟨tb, tofs, delta, htrs, hinj, heq⟩ := inject_ptr_source_inv hv
      have hdef := Genv.find_funct_ptr_iff.mp hptr
      obtain ⟨htdef, hzero, href⟩ :=
        meminj_preserves_globals.defs_inject hglobals
          b tb delta (.Gfun fd) hinj hdef
      subst delta
      have htofs : tofs = POfs.zero := by
        change tofs = POfs.add POfs.zero POfs.zero at heq
        simpa only [POfs.add_zero] using heq
      subst tofs
      rw [htrs]
      exact ⟨by
          have hz : POfs.repr (0 : Int) = POfs.zero := rfl
          simpa [hz, POfs.add_zero] using Genv.find_funct_ptr_iff.mpr htdef,
        fun id' href' => href id' href'⟩

omit [ExternalCalls] USED_VALID TRANSF in
/-- `Unusedglobproof.eval_builtin_arg_inject`. -/
theorem eval_builtin_arg_inject {rs rs' : RTL.regset} {sp sp' : Block}
    {m m' : Mem} {j : Meminj} {a : BuiltinArg reg} {v : Val}
    (heval : EvalBuiltinArg (Genv.to_senv (ge p))
      (fun r => Regmap.get r rs) (.Vptr sp POfs.zero) m a v)
    (hsp : j sp = some (sp', 0))
    (hglobals : meminj_preserves_globals p tp used j)
    (hregs : regset_inject j rs rs') (hmem : Mem.inject j m m')
    (hkept : ∀ id, id ∈ globals_of_builtin_arg a → kept used id) :
    ∃ v', EvalBuiltinArg (Genv.to_senv (tge tp))
        (fun r => Regmap.get r rs') (.Vptr sp' POfs.zero) m' a v' ∧
      Val.inject j v v' := by
  have hspval : Val.inject j (.Vptr sp POfs.zero) (.Vptr sp' POfs.zero) :=
    .inject_ptr sp POfs.zero sp' POfs.zero 0 hsp (by
      change POfs.zero = POfs.add POfs.zero POfs.zero
      exact (POfs.add_zero POfs.zero).symm)
  induction heval with
  | eval_BA x =>
      unfold regset_inject at hregs
      exact ⟨Regmap.get x rs', .eval_BA x, hregs x⟩
  | eval_BA_int n => exact ⟨.Vint n, .eval_BA_int n, .inject_int n⟩
  | eval_BA_long n => exact ⟨.Vlong n, .eval_BA_long n, .inject_long n⟩
  | eval_BA_float n => exact ⟨.Vfloat n, .eval_BA_float n, .inject_float n⟩
  | eval_BA_single n => exact ⟨.Vsingle n, .eval_BA_single n, .inject_single n⟩
  | eval_BA_loadstack chunk ofs value hload =>
      have haddr := Val.offset_ptr_inject j _ _ ofs hspval
      obtain ⟨value', hload', hvalue⟩ := Mem.loadv_inject hmem hload haddr
      exact ⟨value', .eval_BA_loadstack chunk ofs value' hload', hvalue⟩
  | eval_BA_addrstack ofs =>
      exact ⟨Val.offset_ptr (.Vptr sp' POfs.zero) ofs,
        .eval_BA_addrstack ofs, Val.offset_ptr_inject j _ _ ofs hspval⟩
  | eval_BA_loadglobal chunk id ofs value hload =>
      have hkeep : kept used id := hkept id (by
        simp [globals_of_builtin_arg])
      have haddr : Val.inject j
          (Senv.symbol_address (Genv.to_senv (ge p)) id ofs)
          (Senv.symbol_address (Genv.to_senv (tge tp)) id ofs) := by
        exact symbol_address_inject p tp used ofs hglobals hkeep
      obtain ⟨value', hload', hvalue⟩ := Mem.loadv_inject hmem hload haddr
      exact ⟨value', .eval_BA_loadglobal chunk id ofs value' hload', hvalue⟩
  | eval_BA_addrglobal id ofs =>
      exact ⟨Senv.symbol_address (Genv.to_senv (tge tp)) id ofs,
        .eval_BA_addrglobal id ofs,
        symbol_address_inject p tp used ofs hglobals
          (hkept id (by simp [globals_of_builtin_arg]))⟩
  | eval_BA_splitlong hi lo vhi vlo hhi hlo ihhi ihlo =>
      obtain ⟨vhi', hhi', hvhi⟩ := ihhi (fun id hin => hkept id (by
          simp only [globals_of_builtin_arg, List.mem_append]
          exact Or.inl hin))
      obtain ⟨vlo', hlo', hvlo⟩ := ihlo (fun id hin => hkept id (by
          simp only [globals_of_builtin_arg, List.mem_append]
          exact Or.inr hin))
      exact ⟨Val.longofwords vhi' vlo',
        .eval_BA_splitlong hi lo vhi' vlo' hhi' hlo',
        Val.longofwords_inject j vhi vlo vhi' vlo' hvhi hvlo⟩
  | eval_BA_addptr a₁ a₂ v₁ v₂ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨v₁', h₁', hv₁⟩ := ih₁ (fun id hin => hkept id (by
          simp only [globals_of_builtin_arg, List.mem_append]
          exact Or.inl hin))
      obtain ⟨v₂', h₂', hv₂⟩ := ih₂ (fun id hin => hkept id (by
          simp only [globals_of_builtin_arg, List.mem_append]
          exact Or.inr hin))
      refine ⟨if Archi.ptr64 then Val.addl v₁' v₂' else Val.add v₁' v₂',
        .eval_BA_addptr a₁ a₂ v₁' v₂' h₁' h₂', ?_⟩
      cases Archi.ptr64
      · exact Val.add_inject j v₁ v₁' v₂ v₂' hv₁ hv₂
      · exact Val.addl_inject j v₁ v₁' v₂ v₂' hv₁ hv₂

omit [ExternalCalls] USED_VALID TRANSF in
/-- `Unusedglobproof.eval_builtin_args_inject`. -/
theorem eval_builtin_args_inject {rs rs' : RTL.regset} {sp sp' : Block}
    {m m' : Mem} {j : Meminj} {al : List (BuiltinArg reg)} {vl : List Val}
    (heval : EvalBuiltinArgs (Genv.to_senv (ge p))
      (fun r => Regmap.get r rs) (.Vptr sp POfs.zero) m al vl)
    (hsp : j sp = some (sp', 0))
    (hglobals : meminj_preserves_globals p tp used j)
    (hregs : regset_inject j rs rs') (hmem : Mem.inject j m m')
    (hkept : ∀ id, id ∈ globals_of_builtin_args al → kept used id) :
    ∃ vl', EvalBuiltinArgs (Genv.to_senv (tge tp))
        (fun r => Regmap.get r rs') (.Vptr sp' POfs.zero) m' al vl' ∧
      Val.inject_list j vl vl' := by
  induction heval with
  | nil => exact ⟨[], .nil, .inject_list_nil⟩
  | cons ha ht ih =>
      obtain ⟨v', ha', hv'⟩ := eval_builtin_arg_inject p tp used ha
        hsp hglobals hregs hmem (fun id hin => hkept id (by
          simp only [globals_of_builtin_args, List.foldr_cons,
            List.mem_append]
          exact Or.inl hin))
      obtain ⟨vl', ht', hvl'⟩ := ih (fun id hin => hkept id (by
          simp only [globals_of_builtin_args, List.foldr_cons,
            List.mem_append]
          exact Or.inr hin))
      exact ⟨v' :: vl', .cons ha' ht', .inject_list_cons hv' hvl'⟩

omit [ExternalCalls] USED_VALID TRANSF in
private theorem stackptr_inject {j : Meminj} {sp tsp : Block}
    (hsp : j sp = some (tsp, 0)) :
    Val.inject j (.Vptr sp POfs.zero) (.Vptr tsp POfs.zero) :=
  .inject_ptr sp POfs.zero tsp POfs.zero 0 hsp (by
    change POfs.zero = POfs.add POfs.zero POfs.zero
    exact (POfs.add_zero POfs.zero).symm)

omit [ExternalCalls] USED_VALID TRANSF in
private theorem inject_int_source_inv {j : Meminj} {n : Int32} {v : Val}
    (h : Val.inject j (.Vint n) v) : v = .Vint n := by
  cases h
  rfl

omit [ExternalCalls] USED_VALID TRANSF in
private theorem kept_of_instruction {f : RTL.Function} {pc : node}
    {i : RTL.Instruction} {id : Ident}
    (hkept : ∀ id, ref_function f id → kept used id)
    (hcode : PTree.get pc f.fn_code = some i)
    (href : id ∈ Unusedglob.ref_instruction i) : kept used id :=
  hkept id ⟨pc, i, hcode, href⟩

omit [ExternalCalls] USED_VALID TRANSF in
private theorem eval_operation_inject_global {j : Meminj}
    {sp tsp : Block} {op : Operation} {rs trs : RTL.regset}
    {args : List reg} {m tm : Mem} {v : Val}
    (hglobals : meminj_preserves_globals p tp used j)
    (hmem : Mem.inject j m tm) (hsp : j sp = some (tsp, 0))
    (hregs : regset_inject j rs trs)
    (hkept : ∀ id, id ∈ globals_operation op → kept used id)
    (heval : eval_operation (ge p) (.Vptr sp POfs.zero) op
      (rs ## args) m = some v) :
    ∃ tv, eval_operation (tge tp) (.Vptr tsp POfs.zero) op
        (trs ## args) tm = some tv ∧ Val.inject j v tv := by
  apply eval_operation_inj (ge p) (tge tp)
    (fun b₁ ofs b₂ delta hf hp =>
      Mem.valid_pointer_inject_val hmem hp
        (.inject_ptr b₁ ofs b₂ (POfs.add ofs (POfs.repr delta))
          delta hf rfl))
    (fun b₁ ofs b₂ delta hf hp =>
      Mem.weak_valid_pointer_inject_val hmem hp
        (.inject_ptr b₁ ofs b₂ (POfs.add ofs (POfs.repr delta))
          delta hf rfl))
    (fun _ _ _ _ hf hp =>
      Mem.weak_valid_pointer_inject_no_overflow hmem hp hf)
    (fun _ _ _ _ _ _ _ _ hne hp₁ hp₂ hf₁ hf₂ =>
      Mem.different_pointers_inject hmem hne hp₁ hp₂ hf₁ hf₂)
    (fun id ofs hin =>
      symbol_address_inject p tp used ofs hglobals (hkept id hin))
    (stackptr_inject hsp) (regs_inject hregs args) heval

omit [ExternalCalls] USED_VALID TRANSF in
private theorem eval_addressing_inject_global {j : Meminj}
    {sp tsp : Block} {addr : Addressing} {rs trs : RTL.regset}
    {args : List reg} {v : Val}
    (hglobals : meminj_preserves_globals p tp used j)
    (hsp : j sp = some (tsp, 0)) (hregs : regset_inject j rs trs)
    (hkept : ∀ id, id ∈ globals_addressing addr → kept used id)
    (heval : eval_addressing (ge p) (.Vptr sp POfs.zero) addr
      (rs ## args) = some v) :
    ∃ tv, eval_addressing (tge tp) (.Vptr tsp POfs.zero) addr
        (trs ## args) = some tv ∧ Val.inject j v tv := by
  apply eval_addressing_inj (ge p) (tge tp)
    (fun id ofs hin =>
      symbol_address_inject p tp used ofs hglobals (hkept id hin))
    (stackptr_inject hsp) (regs_inject hregs args) heval

omit [ExternalCalls] USED_VALID TRANSF in
private theorem eval_condition_inject_global {j : Meminj}
    {cond : Condition} {rs trs : RTL.regset} {args : List reg}
    {m tm : Mem} {b : Bool} (hmem : Mem.inject j m tm)
    (hregs : regset_inject j rs trs)
    (heval : eval_condition cond (rs ## args) m = some b) :
    eval_condition cond (trs ## args) tm = some b := by
  apply eval_condition_inj
    (fun b₁ ofs b₂ delta hf hp =>
      Mem.valid_pointer_inject_val hmem hp
        (.inject_ptr b₁ ofs b₂ (POfs.add ofs (POfs.repr delta))
          delta hf rfl))
    (fun b₁ ofs b₂ delta hf hp =>
      Mem.weak_valid_pointer_inject_val hmem hp
        (.inject_ptr b₁ ofs b₂ (POfs.add ofs (POfs.repr delta))
          delta hf rfl))
    (fun _ _ _ _ hf hp =>
      Mem.weak_valid_pointer_inject_no_overflow hmem hp hf)
    (fun _ _ _ _ _ _ _ _ hne hp₁ hp₂ hf₁ hf₂ =>
      Mem.different_pointers_inject hmem hne hp₁ hp₂ hf₁ hf₂)
    (regs_inject hregs args) heval

omit [ExternalCalls] USED_VALID TRANSF in
private theorem find_function_inject_from_instruction {j : Meminj}
    {ros : Sum reg Ident} {rs trs : RTL.regset} {fd : RTL.fundef}
    {f : RTL.Function} {pc : node} {i : RTL.Instruction}
    (hglobals : meminj_preserves_globals p tp used j)
    (hcode : PTree.get pc f.fn_code = some i)
    (hfind : RTL.find_function (ge p) ros rs = some fd)
    (hregs : regset_inject j rs trs)
    (hkept : ∀ id, ref_function f id → kept used id)
    (href : ∀ id, ros = .inr id → id ∈ Unusedglob.ref_instruction i) :
    RTL.find_function (tge tp) ros trs = some fd ∧
      ∀ id, ref_fundef fd id → kept used id := by
  cases ros with
  | inl r =>
      exact find_function_inject p tp used hglobals hfind hregs
  | inr id =>
      exact find_function_inject p tp used hglobals hfind
        (kept_of_instruction used hkept hcode (href id rfl))

include USED_VALID TRANSF in
/-- `Unusedglobproof.step_simulation`. -/
theorem step_simulation {S₁ S₂ S₁' : RTL.State} {t : Trace}
    (hstep : RTL.Step (ge p) S₁ t S₂)
    (hmatch : match_states p tp used S₁ S₁') :
    ∃ S₂', RTL.Step (tge tp) S₁' t S₂' ∧
      match_states p tp used S₂ S₂' := by
  cases hstep <;> cases hmatch
  case exec_Inop.match_states_regular s f pc rs m pc' hcode sp ts tsp trs tm j
      hspinj hstacks hkept hreginj hmeminj =>
    refine ⟨.State ts f (.Vptr tsp POfs.zero) pc' trs tm, ?_, ?_⟩
    · exact .exec_Inop ts f (.Vptr tsp POfs.zero) pc trs tm pc' hcode
    · apply match_states.match_states_regular
      all_goals assumption
  case exec_Iop.match_states_regular s f pc rs m op args res pc' v hcode sp
      ts tsp trs tm j hspinj hstacks hkept heval hreginj hmeminj =>
    have hglobals := match_stacks_preserves_globals p tp used hstacks
    obtain ⟨tv, hteval, hvinj⟩ := eval_operation_inject_global p tp used
      hglobals hmeminj hspinj hreginj
      (fun id hin => kept_of_instruction used hkept hcode (by
        simpa [Unusedglob.ref_instruction] using hin)) heval
    refine ⟨.State ts f (.Vptr tsp POfs.zero) pc' (trs # res <- tv) tm,
      .exec_Iop ts f (.Vptr tsp POfs.zero) pc trs tm op args res pc' tv
        hcode hteval, ?_⟩
    apply match_states.match_states_regular
    · exact hstacks
    · exact hkept
    · exact hspinj
    · exact set_reg_inject hreginj hvinj
    · exact hmeminj
  case exec_Iload.match_states_regular s f pc rs m chunk addr args dst pc' a v
      hcode hload sp ts tsp trs tm j hspinj hstacks hkept haddr hreginj
      hmeminj =>
    have hglobals := match_stacks_preserves_globals p tp used hstacks
    obtain ⟨ta, htaddr, hainj⟩ := eval_addressing_inject_global p tp used
      hglobals hspinj hreginj
      (fun id hin => kept_of_instruction used hkept hcode (by
        simpa [Unusedglob.ref_instruction] using hin)) haddr
    obtain ⟨tv, htload, hvinj⟩ := Mem.loadv_inject hmeminj hload hainj
    refine ⟨.State ts f (.Vptr tsp POfs.zero) pc' (trs # dst <- tv) tm,
      .exec_Iload ts f (.Vptr tsp POfs.zero) pc trs tm chunk addr args dst
        pc' ta tv hcode htaddr htload, ?_⟩
    apply match_states.match_states_regular
    · exact hstacks
    · exact hkept
    · exact hspinj
    · exact set_reg_inject hreginj hvinj
    · exact hmeminj
  case exec_Istore.match_states_regular s f pc rs m chunk addr args src pc' a m'
      hcode hstore sp ts tsp trs tm j hspinj hstacks hkept haddr hreginj
      hmeminj =>
    have hglobals := match_stacks_preserves_globals p tp used hstacks
    obtain ⟨ta, htaddr, hainj⟩ := eval_addressing_inject_global p tp used
      hglobals hspinj hreginj
      (fun id hin => kept_of_instruction used hkept hcode (by
        simpa [Unusedglob.ref_instruction] using hin)) haddr
    obtain ⟨tm', htstore, htmeminj⟩ := Mem.storev_mapped_inject hmeminj
      hstore hainj (hreginj src)
    refine ⟨.State ts f (.Vptr tsp POfs.zero) pc' trs tm',
      .exec_Istore ts f (.Vptr tsp POfs.zero) pc trs tm chunk addr args src
        pc' ta tm' hcode htaddr htstore, ?_⟩
    apply match_states.match_states_regular
    · exact hstacks
    · exact hkept
    · exact hspinj
    · exact hreginj
    · exact htmeminj
  case exec_Icall.match_states_regular s f pc rs m sig ros args res pc' fd
      hcode hfind hsig sp ts tsp trs tm j hspinj hstacks hkept hreginj
      hmeminj =>
    have hglobals := match_stacks_preserves_globals p tp used hstacks
    obtain ⟨htfind, hfdkept⟩ :=
      find_function_inject_from_instruction p tp used hglobals hcode hfind
        hreginj hkept (by
          intro id heq
          cases heq
          simp [Unusedglob.ref_instruction])
    have hstack' : match_stacks p tp used j
        (.Stackframe res f (.Vptr sp POfs.zero) pc' rs :: s)
        (.Stackframe res f (.Vptr tsp POfs.zero) pc' trs :: ts)
        m.nextblock tm.nextblock := by
      apply match_stacks.match_stacks_cons
      · exact hstacks
      · exact hkept
      · exact hspinj
      · exact hreginj
      · exact Mem.valid_block_inject_1 hspinj hmeminj
      · exact Mem.valid_block_inject_2 hspinj hmeminj
    refine ⟨.Callstate
        (.Stackframe res f (.Vptr tsp POfs.zero) pc' trs :: ts)
        fd (trs ## args) tm,
      .exec_Icall ts f (.Vptr tsp POfs.zero) pc trs tm sig ros args res pc'
        fd hcode htfind hsig, ?_⟩
    apply match_states.match_states_call
    · exact hstack'
    · exact hfdkept
    · exact regs_inject hreginj args
    · exact hmeminj
  case exec_Itailcall.match_states_regular s f stackBlock pc rs m sig ros args
      fd m' hcode hfind hsig hfree ts tsp trs tm j hkept hspinj hstacks
      hreginj hmeminj =>
    have hglobals := match_stacks_preserves_globals p tp used hstacks
    obtain ⟨htfind, hfdkept⟩ :=
      find_function_inject_from_instruction p tp used hglobals hcode hfind
        hreginj hkept (by
          intro id heq
          cases heq
          simp [Unusedglob.ref_instruction])
    obtain ⟨tm', htfreeRaw, htmeminj⟩ :=
      Mem.free_parallel_inject hmeminj hfree hspinj
    have htfree : Mem.free tm tsp 0 f.fn_stacksize = some tm' := by
      simpa using htfreeRaw
    have hstack' : match_stacks p tp used j s ts m'.nextblock tm'.nextblock :=
      match_stacks_bound p tp used hstacks
        (Pos.lt_le (Mem.valid_block_inject_1 hspinj htmeminj))
        (Pos.lt_le (Mem.valid_block_inject_2 hspinj htmeminj))
    refine ⟨.Callstate ts fd (trs ## args) tm',
      .exec_Itailcall ts f tsp pc trs tm sig ros args fd tm'
        hcode htfind hsig htfree, ?_⟩
    apply match_states.match_states_call
    · exact hstack'
    · exact hfdkept
    · exact regs_inject hreginj args
    · exact htmeminj
  case exec_Ibuiltin.match_states_regular t s f pc rs m ef args res pc' vargs
      vres m' hcode hext sp ts tsp trs tm j hspinj hstacks hkept hargs
      hreginj hmeminj =>
    have hglobals := match_stacks_preserves_globals p tp used hstacks
    obtain ⟨tvargs, htargs, hvargs⟩ := eval_builtin_args_inject
      p tp used hargs hspinj hglobals hreginj hmeminj
      (fun id hin => kept_of_instruction used hkept hcode (by
        simpa [Unusedglob.ref_instruction] using hin))
    obtain ⟨j', tvres, tm', htext, hresinj, htmeminj, _hunmapped,
        _hunreachable, hincr, hsep⟩ :=
      external_call_inject p tp used USED_VALID TRANSF hglobals hext
        hmeminj hvargs
    have hsourceValid := Mem.valid_block_inject_1 hspinj hmeminj
    have htargetValid := Mem.valid_block_inject_2 hspinj hmeminj
    have hstacks' : match_stacks p tp used j' s ts sp tsp := by
      apply match_stacks_incr p tp used hincr hstacks
      intro b₁ b₂ delta hnone hnew
      obtain ⟨hsourceFresh, htargetFresh⟩ := hsep b₁ b₂ delta hnone hnew
      constructor
      · unfold Mem.valid_block Pos.lt at hsourceValid hsourceFresh
        unfold Pos.le
        omega
      · unfold Mem.valid_block Pos.lt at htargetValid htargetFresh
        unfold Pos.le
        omega
    refine ⟨.State ts f (.Vptr tsp POfs.zero) pc'
        (regmap_setres res tvres trs) tm',
      .exec_Ibuiltin ts f (.Vptr tsp POfs.zero) pc trs tm ef args res pc'
        tvargs t tvres tm' hcode htargs htext, ?_⟩
    apply match_states.match_states_regular
    · exact hstacks'
    · exact hkept
    · exact hincr sp tsp 0 hspinj
    · exact set_res_inject (regset_inject_incr hreginj hincr) hresinj
    · exact htmeminj
  case exec_Icond.match_states_regular s f pc rs m cond args ifso ifnot b pc'
      hcode heval hpc sp ts tsp trs tm j hspinj hstacks hkept hreginj
      hmeminj =>
    have hteval := eval_condition_inject_global hmeminj hreginj heval
    refine ⟨.State ts f (.Vptr tsp POfs.zero) pc' trs tm,
      .exec_Icond ts f (.Vptr tsp POfs.zero) pc trs tm cond args ifso ifnot
        b pc' hcode hteval hpc, ?_⟩
    apply match_states.match_states_regular
    all_goals assumption
  case exec_Ijumptable.match_states_regular s f pc rs m arg table n pc' hcode
      harg hnth sp ts tsp trs tm j hspinj hstacks hkept hreginj hmeminj =>
    have htarg : trs # arg = .Vint n := by
      have hv := hreginj arg
      rw [harg] at hv
      exact inject_int_source_inv hv
    refine ⟨.State ts f (.Vptr tsp POfs.zero) pc' trs tm,
      .exec_Ijumptable ts f (.Vptr tsp POfs.zero) pc trs tm arg table n pc'
        hcode htarg hnth, ?_⟩
    apply match_states.match_states_regular
    all_goals assumption
  case exec_Ireturn.match_states_regular s f stackBlock pc rs m result m' hcode
      hfree ts tsp trs tm j hkept hspinj hstacks hreginj hmeminj =>
    obtain ⟨tm', htfreeRaw, htmeminj⟩ :=
      Mem.free_parallel_inject hmeminj hfree hspinj
    have htfree : Mem.free tm tsp 0 f.fn_stacksize = some tm' := by
      simpa using htfreeRaw
    have hstack' : match_stacks p tp used j s ts m'.nextblock tm'.nextblock :=
      match_stacks_bound p tp used hstacks
        (Pos.lt_le (Mem.valid_block_inject_1 hspinj htmeminj))
        (Pos.lt_le (Mem.valid_block_inject_2 hspinj htmeminj))
    have hresult : Val.inject j (regmap_optget result .Vundef rs)
        (regmap_optget result .Vundef trs) := by
      cases result with
      | none => exact .val_inject_undef _
      | some r => exact hreginj r
    refine ⟨.Returnstate ts (regmap_optget result .Vundef trs) tm',
      .exec_Ireturn ts f tsp pc trs tm result tm' hcode htfree, ?_⟩
    apply match_states.match_states_return
    · exact hstack'
    · exact hresult
    · exact htmeminj
  case exec_function_internal.match_states_call s f args m m' stackBlock hargs
      halloc ts targs tm j hkept harginj hmeminj hstacks =>
    obtain ⟨j', tm', tstack, htalloc, htmeminj, hincr, hstackinj, hsame⟩ :=
      Mem.alloc_parallel_inject (lo₂ := 0) (hi₂ := f.fn_stacksize)
        hmeminj halloc (by omega) (by omega)
    have hsourceBlock : stackBlock = m.nextblock :=
      Mem.alloc_result m 0 f.fn_stacksize m' stackBlock halloc
    have htargetBlock : tstack = tm.nextblock :=
      Mem.alloc_result tm 0 f.fn_stacksize tm' tstack htalloc
    have hstacks' : match_stacks p tp used j' s ts stackBlock tstack := by
      rw [hsourceBlock, htargetBlock]
      apply match_stacks_incr p tp used hincr hstacks
      intro b₁ b₂ delta hnone hnew
      by_cases heq : b₁ = stackBlock
      · subst b₁
        have hp : (tstack, 0) = (b₂, delta) :=
          Option.some.inj (hstackinj.symm.trans hnew)
        cases hp
        exact ⟨by
            simpa only [hsourceBlock] using Pos.le_refl m.nextblock,
          by simpa only [htargetBlock] using Pos.le_refl tm.nextblock⟩
      · have hold : j' b₁ = j b₁ := hsame b₁ heq
        rw [hold, hnone] at hnew
        contradiction
    have htargs : Val.has_argtype_list targs f.fn_sig.sig_args :=
      Val.has_argtype_list_inject j args f.fn_sig.sig_args targs hargs harginj
    have harginj' := val_inject_list_incr j j' args targs hincr harginj
    refine ⟨.State ts f (.Vptr tstack POfs.zero) f.fn_entrypoint
        (RTL.init_regs targs f.fn_params) tm',
      .exec_function_internal ts f targs tm tm' tstack htargs htalloc, ?_⟩
    apply match_states.match_states_regular
    · exact hstacks'
    · simpa [ref_fundef] using hkept
    · exact hstackinj
    · exact init_regs_inject harginj' f.fn_params
    · exact htmeminj
  case exec_function_external.match_states_call t s ef args res m m' hext ts
      targs tm j hkept harginj hmeminj hstacks =>
    have hglobals := match_stacks_preserves_globals p tp used hstacks
    obtain ⟨j', tres, tm', htext, hresinj, htmeminj, _hunmapped,
        _hunreachable, hincr, hsep⟩ :=
      external_call_inject p tp used USED_VALID TRANSF hglobals hext
        hmeminj harginj
    have hstacksIncr : match_stacks p tp used j' s ts m.nextblock tm.nextblock := by
      apply match_stacks_incr p tp used hincr hstacks
      intro b₁ b₂ delta hnone hnew
      obtain ⟨hsourceFresh, htargetFresh⟩ := hsep b₁ b₂ delta hnone hnew
      constructor
      · unfold Mem.valid_block Pos.lt at hsourceFresh
        unfold Pos.le
        omega
      · unfold Mem.valid_block Pos.lt at htargetFresh
        unfold Pos.le
        omega
    have hstacks' : match_stacks p tp used j' s ts m'.nextblock tm'.nextblock :=
      match_stacks_bound p tp used hstacksIncr
        (external_call_nextblock hext) (external_call_nextblock htext)
    refine ⟨.Returnstate ts tres tm',
      .exec_function_external ts ef targs tres t tm tm' htext, ?_⟩
    apply match_states.match_states_return
    · exact hstacks'
    · exact hresinj
    · exact htmeminj
  case exec_return.match_states_return res f sp pc rs s vres m ts tres tm j
      hresinj hmeminj hstacks =>
    cases hstacks with
    | match_stacks_cons _ _ stackBlock _ _ _ tstack trs ts _ _ htail
        hkept hspinj hreginj _ _ =>
      refine ⟨.State ts f (.Vptr tstack POfs.zero) pc (trs # res <- tres) tm,
        .exec_return res f (.Vptr tstack POfs.zero) pc trs ts tres tm, ?_⟩
      apply match_states.match_states_regular
      · exact htail
      · exact hkept
      · exact hspinj
      · exact set_reg_inject hreginj hresinj
      · exact hmeminj

include USED_VALID TRANSF in
omit [ExternalCalls] in
/-- `Unusedglobproof.init_meminj_invert_strong`. -/
theorem init_meminj_invert_strong {b b' : Block} {delta : Int}
    (hinj : init_meminj p tp b = some (b', delta)) :
    delta = 0 ∧ ∃ id gd,
      Genv.find_symbol (ge p) id = some b ∧
      Genv.find_symbol (tge tp) id = some b' ∧
      Genv.find_def (ge p) b = some gd ∧
      Genv.find_def (tge tp) b' = some gd ∧
      ∀ i, ref_def gd i → kept used i := by
  obtain ⟨rfl, id, hfind, htfind⟩ := init_meminj_invert p tp hinj
  obtain ⟨gd, hget⟩ := prog_defmap_dom (Genv.find_symbol_inversion p hfind)
  obtain ⟨found, hfind', hdef⟩ := (Genv.find_def_symbol p).1 hget
  have hfound : found = b := by
    rw [hfind] at hfind'
    exact (Option.some.inj hfind').symm
  subst found
  obtain ⟨htdef, hzero, href⟩ :=
    meminj_preserves_globals.defs_inject
      (init_meminj_preserves_globals p tp used USED_VALID TRANSF)
      b b' 0 gd hinj hdef
  exact ⟨rfl, id, gd, hfind, htfind, hdef, htdef, href⟩

include USED_VALID TRANSF in
omit [ExternalCalls] in
/-- `Unusedglobproof.bytes_of_init_inject`. -/
theorem bytes_of_init_inject (il : List InitData)
    (href : ∀ id, ref_init il id → kept used id) :
    ListForall2 (memval_inject (init_meminj p tp))
      (Genv.bytes_of_init_data_list (ge p) il)
      (Genv.bytes_of_init_data_list (tge tp) il) := by
  induction il with
  | nil => exact .nil
  | cons i il ih =>
      simp only [Genv.bytes_of_init_data_list]
      apply ListForall2.app
      · cases i with
        | Init_int8 n => exact inj_bytes_inject _ _
        | Init_int16 n => exact inj_bytes_inject _ _
        | Init_int32 n => exact inj_bytes_inject _ _
        | Init_int64 n => exact inj_bytes_inject _ _
        | Init_float32 n => exact inj_bytes_inject _ _
        | Init_float64 n => exact inj_bytes_inject _ _
        | Init_space n =>
            simp only [Genv.bytes_of_init_data]
            generalize n.toNat = k
            induction k with
            | zero => exact .nil
            | succ k ih => exact .cons (.byte _) ih
        | Init_addrof id ofs =>
            simp only [Genv.bytes_of_init_data]
            cases hfind : Genv.find_symbol (ge p) id with
            | some b =>
                have hkeep : kept used id := href id ⟨ofs, List.Mem.head _⟩
                obtain ⟨b', htfind, hinj⟩ :=
                  meminj_preserves_globals.symbols_inject_2
                    (init_meminj_preserves_globals p tp used USED_VALID TRANSF)
                    id b hkeep hfind
                rw [htfind]
                apply inj_value_inject
                exact .inject_ptr b ofs b' ofs 0 hinj (by
                  change ofs = POfs.add ofs POfs.zero
                  exact (POfs.add_zero ofs).symm)
            | none =>
                cases htfind : Genv.find_symbol (tge tp) id with
                | none => exact repeat_Undef_inject_self _ _
                | some b' =>
                    obtain ⟨b, hfind', hinj⟩ :=
                      meminj_preserves_globals.symbols_inject_3
                        (init_meminj_preserves_globals p tp used USED_VALID TRANSF)
                        id b' htfind
                    rw [hfind] at hfind'
                    contradiction
      · apply ih
        intro id htail
        obtain ⟨ofs, hin⟩ := htail
        exact href id ⟨ofs, List.Mem.tail _ hin⟩

omit [ExternalCalls] USED_VALID TRANSF in
/-- `Unusedglobproof.Mem_getN_forall2`. -/
theorem Mem_getN_forall2 {P : Memval → Memval → Prop}
    {c₁ c₂ : ZMap.t Memval} {i p : Int} {n : Nat}
    (h : ListForall2 P (Mem.getN n p c₁) (Mem.getN n p c₂))
    (hlo : p ≤ i) (hhi : i < p + n) :
    P (ZMap.get i c₁) (ZMap.get i c₂) := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
      simp only [Mem.getN] at h
      cases h with
      | cons hhead htail =>
          by_cases heq : i = p
          · subst i
            exact hhead
          · apply ih htail
            · omega
            · push_cast at hhi ⊢
              omega

include USED_VALID TRANSF in
omit [ExternalCalls] in
/-- `Unusedglobproof.init_mem_inj_1`. -/
theorem init_mem_inj_1 {m tm : Mem}
    (hinit : Genv.init_mem p = some m)
    (htinit : Genv.init_mem tp = some tm) :
    Mem.mem_inj (init_meminj p tp) m tm := by
  constructor
  · intro b b' delta ofs k prm hinj hp
    obtain ⟨rfl, id, gd, hfind, htfind, hdef, htdef, href⟩ :=
      init_meminj_invert_strong p tp used USED_VALID TRANSF hinj
    have hs := Genv.init_mem_characterization_gen p hinit b gd hdef
    have ht := Genv.init_mem_characterization_gen tp htinit b' gd htdef
    cases gd with
    | Gfun fd =>
        obtain ⟨_hsbase, hsexact⟩ := hs
        obtain ⟨htbase, _htexact⟩ := ht
        obtain ⟨rfl, rfl⟩ := hsexact ofs k prm hp
        simpa using Mem.perm_cur tm b' 0 k .Nonempty htbase
    | Gvar gv =>
        obtain ⟨_hsrange, hsexact, _hsstore, _hsload⟩ := hs
        obtain ⟨htrange, _htexact, _htstore, _htload⟩ := ht
        obtain ⟨hlo, hhi, horder⟩ := hsexact ofs k prm hp
        have htbase := htrange ofs ⟨hlo, hhi⟩
        have htimplied := Mem.perm_implies tm b' ofs .Cur
          (Genv.perm_globvar gv) prm htbase horder
        simpa using Mem.perm_cur tm b' ofs k prm htimplied
  · intro b b' delta ofs sz prm hinj _hsize _hrange
    obtain ⟨rfl, _id, _hfind, _htfind⟩ :=
      init_meminj_invert p tp hinj
    exact Int.dvd_zero _
  · intro b ofs b' delta hinj hp
    obtain ⟨rfl, id, gd, hfind, htfind, hdef, htdef, href⟩ :=
      init_meminj_invert_strong p tp used USED_VALID TRANSF hinj
    have hs := Genv.init_mem_characterization_gen p hinit b gd hdef
    have ht := Genv.init_mem_characterization_gen tp htinit b' gd htdef
    cases gd with
    | Gfun fd =>
        obtain ⟨_hsbase, hsexact⟩ := hs
        have hcontra := (hsexact ofs .Cur .Readable hp).2
        cases hcontra
    | Gvar gv =>
        obtain ⟨_hsrange, hsexact, _hsstore, hsload⟩ := hs
        obtain ⟨_htrange, _htexact, _htstore, htload⟩ := ht
        obtain ⟨hlo, hhi, horder⟩ := hsexact ofs .Cur .Readable hp
        have hnonvol : gv.gvar_volatile = false := by
          cases hv : gv.gvar_volatile with
          | false => rfl
          | true =>
              simp only [Genv.perm_globvar, hv, if_true] at horder
              cases horder
        have hsbytes := hsload hnonvol
        have htbytes := htload hnonvol
        unfold Mem.loadbytes at hsbytes htbytes
        split at hsbytes <;> try contradiction
        split at htbytes <;> try contradiction
        have hgetS := Option.some.inj hsbytes
        have hgetT := Option.some.inj htbytes
        have hpairs := bytes_of_init_inject p tp used USED_VALID TRANSF
          gv.gvar_init href
        rw [← hgetS, ← hgetT] at hpairs
        have hcell := Mem_getN_forall2 hpairs hlo (by
          have hsize := init_data_list_size_pos gv.gvar_init
          rw [Int.toNat_of_nonneg hsize]
          simpa using hhi)
        simpa only [Int.add_zero] using hcell

include USED_VALID TRANSF in
omit [ExternalCalls] in
/-- `Unusedglobproof.init_mem_inj_2`. -/
theorem init_mem_inj_2 {m tm : Mem}
    (hinit : Genv.init_mem p = some m)
    (htinit : Genv.init_mem tp = some tm) :
    Mem.inject (init_meminj p tp) m tm := by
  constructor
  · exact init_mem_inj_1 p tp used USED_VALID TRANSF hinit htinit
  · intro b hnot
    cases hmap : init_meminj p tp b with
    | none => rfl
    | some pair =>
        rcases pair with ⟨b', delta⟩
        obtain ⟨rfl, id, hfind, _htfind⟩ :=
          init_meminj_invert p tp hmap
        exact (hnot (Genv.find_symbol_not_fresh p hinit hfind)).elim
  · intro b b' delta hmap
    obtain ⟨rfl, id, _hfind, htfind⟩ :=
      init_meminj_invert p tp hmap
    exact Genv.find_symbol_not_fresh tp htinit htfind
  · intro b₁ b₁' delta₁ b₂ b₂' delta₂ ofs₁ ofs₂ hne hmap₁ hmap₂
      _hp₁ _hp₂
    obtain ⟨rfl, id₁, hfind₁, htfind₁⟩ :=
      init_meminj_invert p tp hmap₁
    obtain ⟨rfl, id₂, hfind₂, htfind₂⟩ :=
      init_meminj_invert p tp hmap₂
    by_cases hid : id₁ = id₂
    · subst id₂
      rw [hfind₁] at hfind₂
      exact (hne (Option.some.inj hfind₂)).elim
    · exact Or.inl (Genv.global_addresses_distinct hid htfind₁ htfind₂)
  · intro b b' delta ofs hmap _hp
    obtain ⟨rfl, _id, _hfind, _htfind⟩ :=
      init_meminj_invert p tp hmap
    have hrange := I64.unsigned_range_2 ofs
    simpa [POfs.unsigned, POfs.max_unsigned] using
      (show (0 : Int) ≥ 0 ∧ 0 ≤ I64.unsigned ofs + 0 ∧
          I64.unsigned ofs + 0 ≤ I64.max_unsigned from by omega)
  · intro b ofs b' delta k prm hmap hp
    obtain ⟨rfl, id, gd, hfind, htfind, hdef, htdef, href⟩ :=
      init_meminj_invert_strong p tp used USED_VALID TRANSF hmap
    have hs := Genv.init_mem_characterization_gen p hinit b gd hdef
    have ht := Genv.init_mem_characterization_gen tp htinit b' gd htdef
    cases gd with
    | Gfun fd =>
        obtain ⟨hsbase, _hsexact⟩ := hs
        obtain ⟨_htbase, htexact⟩ := ht
        obtain ⟨hofs, hprm⟩ := htexact (ofs + 0) k prm hp
        have heq : ofs = 0 := by omega
        subst ofs
        subst prm
        exact Or.inl (by
          simpa using Mem.perm_cur m b 0 k .Nonempty hsbase)
    | Gvar gv =>
        obtain ⟨hsrange, _hsexact, _hsstore, _hsload⟩ := hs
        obtain ⟨_htrange, htexact, _htstore, _htload⟩ := ht
        obtain ⟨hlo, hhi, horder⟩ := htexact (ofs + 0) k prm hp
        have hsbase := hsrange ofs (by simpa using And.intro hlo hhi)
        have hsimplied := Mem.perm_implies m b ofs .Cur
          (Genv.perm_globvar gv) prm hsbase horder
        exact Or.inl (Mem.perm_cur m b ofs k prm hsimplied)

include USED_VALID TRANSF in
omit [ExternalCalls] in
/-- `Unusedglobproof.init_mem_exists`. -/
theorem init_mem_exists {m : Mem} (hinit : Genv.init_mem p = some m) :
    ∃ tm, Genv.init_mem tp = some tm := by
  apply Genv.init_mem_exists tp
  intro id gv htmem
  have htget : PTree.get id (prog_defmap tp) = some (.Gvar gv) :=
    prog_defmap_norepet tp id (.Gvar gv)
      (match_prog_1.match_prog_unique TRANSF) htmem
  rw [match_prog_1.match_prog_def TRANSF id] at htget
  cases hmem : Unusedglob.IS.mem id used with
  | false => simp [hmem] at htget
  | true =>
      have hget : PTree.get id (prog_defmap p) = some (.Gvar gv) := by
        simpa [hmem] using htget
      obtain ⟨halign, hresolve⟩ :=
        Genv.init_mem_inversion p hinit (in_prog_defmap hget)
      refine ⟨halign, ?_⟩
      intro sym ofs href
      obtain ⟨b, hfind⟩ := hresolve sym ofs href
      apply transform_find_symbol_1 p tp used TRANSF hfind
      apply kept_closed p used USED_VALID (FSetAVLplus.mem_2 hmem) hget
      exact ⟨ofs, href⟩

include USED_VALID TRANSF in
omit [ExternalCalls] in
/-- `Unusedglobproof.init_mem_inject`. -/
theorem init_mem_inject {m : Mem} (hinit : Genv.init_mem p = some m) :
    ∃ j tm, Genv.init_mem tp = some tm ∧
      Mem.inject j m tm ∧ meminj_preserves_globals p tp used j := by
  obtain ⟨tm, htinit⟩ := init_mem_exists p tp used USED_VALID TRANSF hinit
  exact ⟨init_meminj p tp, tm, htinit,
    init_mem_inj_2 p tp used USED_VALID TRANSF hinit htinit,
    init_meminj_preserves_globals p tp used USED_VALID TRANSF⟩

include USED_VALID TRANSF in
omit [ExternalCalls] in
/-- `Unusedglobproof.transf_initial_states`. -/
theorem transf_initial_states {S₁ : RTL.State}
    (hinitial : RTL.InitialState p S₁) :
    ∃ S₂, RTL.InitialState tp S₂ ∧ match_states p tp used S₁ S₂ := by
  cases hinitial with
  | initial_state_intro b f m hinit hsymbol hfun hsig =>
      obtain ⟨j, tm, htinit, hmeminj, hglobals⟩ :=
        init_mem_inject p tp used USED_VALID TRANSF hinit
      obtain ⟨tb, htsymbol, hbj⟩ :=
        meminj_preserves_globals.symbols_inject_2 hglobals
          p.prog_main b (kept_main p used USED_VALID) hsymbol
      obtain ⟨htdef, _hzero, href⟩ :=
        meminj_preserves_globals.defs_inject hglobals b tb 0 (.Gfun f)
          hbj (Genv.find_funct_ptr_iff.mp hfun)
      refine ⟨.Callstate [] f [] tm, ?_, ?_⟩
      · apply RTL.InitialState.initial_state_intro tb f tm htinit
        · simpa [match_prog_1.match_prog_main TRANSF] using htsymbol
        · exact Genv.find_funct_ptr_iff.mpr htdef
        · exact hsig
      · apply match_states.match_states_call
        · apply match_stacks.match_stacks_nil m.nextblock tm.nextblock hglobals
          · rw [Genv.init_mem_genv_next p hinit]
            exact Pos.le_refl _
          · rw [Genv.init_mem_genv_next tp htinit]
            exact Pos.le_refl _
        · exact href
        · exact .inject_list_nil
        · exact hmeminj

omit [ExternalCalls] USED_VALID TRANSF in
/-- `Unusedglobproof.transf_final_states`. -/
theorem transf_final_states {S₁ S₂ : RTL.State} {r : Int32}
    (hmatch : match_states p tp used S₁ S₂)
    (hfinal : RTL.FinalState S₁ r) : RTL.FinalState S₂ r := by
  cases hfinal
  cases hmatch with
  | match_states_return _ _ _ _ _ _ _ hstacks hres _ =>
      cases hstacks
      cases hres
      exact .final_state_intro _ _

include USED_VALID TRANSF in
/-- `Unusedglobproof.transf_program_correct_1`. -/
theorem transf_program_correct_1 :
    Smallstep.ForwardSimulation (RTL.semantics p) (RTL.semantics tp) := by
  apply Smallstep.forward_simulation_step
    (globals_symbols_inject p tp used USED_VALID TRANSF
      (init_meminj_preserves_globals p tp used USED_VALID TRANSF)).1
    (match_states p tp used)
  · intro S₁ hinitial
    exact transf_initial_states p tp used USED_VALID TRANSF hinitial
  · intro S₁ S₂ r hmatch hfinal
    exact transf_final_states p tp used hmatch hfinal
  · intro S₁ t S₂ hstep S₁' hmatch
    exact step_simulation p tp used USED_VALID TRANSF hstep hmatch

/-! ### Injection compatibility of x86 evaluations

CompCert states these facts in `Op.v`.  The current shared `Op` port does not
yet expose that section, so this proof keeps the exact instances needed by the
unused-global simulation local to this module. -/

omit [ExternalCalls] USED_VALID TRANSF in
private theorem mul_inject {j : Meminj} {v₁ v₂ v₁' v₂' : Val}
    (h₁ : Val.inject j v₁ v₁') (h₂ : Val.inject j v₂ v₂') :
    Val.inject j (Val.mul v₁ v₂) (Val.mul v₁' v₂') := by
  cases h₁ <;> cases h₂ <;> simp [Val.mul] <;> constructor

omit [ExternalCalls] USED_VALID TRANSF in
private theorem mull_inject {j : Meminj} {v₁ v₂ v₁' v₂' : Val}
    (h₁ : Val.inject j v₁ v₁') (h₂ : Val.inject j v₂ v₂') :
    Val.inject j (Val.mull v₁ v₂) (Val.mull v₁' v₂') := by
  cases h₁ <;> cases h₂ <;> simp [Val.mull] <;> constructor

omit [ExternalCalls] USED_VALID TRANSF in
private theorem eval_addressing32_inject_local {j : Meminj}
    {sp sp' : Val} {addr : Addressing} {vl vl' : List Val} {v : Val}
    (hsymbol : ∀ id ofs, id ∈ globals_addressing addr →
      Val.inject j (Genv.symbol_address (ge p) id ofs)
        (Genv.symbol_address (tge tp) id ofs))
    (_hsp : Val.inject j sp sp') (hvals : Val.inject_list j vl vl')
    (heval : eval_addressing32 (ge p) sp addr vl = some v) :
    ∃ v', eval_addressing32 (tge tp) sp' addr vl' = some v' ∧
      Val.inject j v v' := by
  cases hvals with
  | inject_list_nil =>
      cases addr <;> simp [eval_addressing32, Archi.ptr64] at heval
  | inject_list_cons h₁ htail =>
      cases htail with
      | inject_list_nil =>
          cases addr <;> simp [eval_addressing32, Archi.ptr64] at heval
          · cases heval
            exact ⟨_, rfl, Val.add_inject j _ _ _ _ h₁ (.inject_int _)⟩
          · cases heval
            exact ⟨_, rfl, Val.add_inject j _ _ _ _
              (mul_inject h₁ (.inject_int _)) (.inject_int _)⟩
      | inject_list_cons h₂ htail₂ =>
          cases htail₂ with
          | inject_list_nil =>
              cases addr <;> simp [eval_addressing32] at heval
              · cases heval
                exact ⟨_, rfl, Val.add_inject j _ _ _ _
                  (Val.add_inject j _ _ _ _ h₁ h₂) (.inject_int _)⟩
              · cases heval
                exact ⟨_, rfl, Val.add_inject j _ _ _ _ h₁
                  (Val.add_inject j _ _ _ _
                    (mul_inject h₂ (.inject_int _)) (.inject_int _))⟩
          | inject_list_cons h₃ htail₃ =>
              cases addr <;> simp [eval_addressing32] at heval

omit [ExternalCalls] USED_VALID TRANSF in
private theorem eval_addressing64_inject_local {j : Meminj}
    {sp sp' : Val} {addr : Addressing} {vl vl' : List Val} {v : Val}
    (hsymbol : ∀ id ofs, id ∈ globals_addressing addr →
      Val.inject j (Genv.symbol_address (ge p) id ofs)
        (Genv.symbol_address (tge tp) id ofs))
    (hsp : Val.inject j sp sp') (hvals : Val.inject_list j vl vl')
    (heval : eval_addressing64 (ge p) sp addr vl = some v) :
    ∃ v', eval_addressing64 (tge tp) sp' addr vl' = some v' ∧
      Val.inject j v v' := by
  cases hvals with
  | inject_list_nil =>
      cases addr <;> simp [eval_addressing64, Archi.ptr64] at heval
      · cases heval
        exact ⟨_, rfl, hsymbol _ _ (by simp [globals_addressing])⟩
      · cases heval
        exact ⟨_, rfl, Val.offset_ptr_inject j _ _ _ hsp⟩
  | inject_list_cons h₁ htail =>
      cases htail with
      | inject_list_nil =>
          cases addr <;> simp [eval_addressing64] at heval
          · cases heval
            exact ⟨_, rfl, Val.addl_inject j _ _ _ _ h₁ (.inject_long _)⟩
          · cases heval
            exact ⟨_, rfl, Val.addl_inject j _ _ _ _
              (mull_inject h₁ (.inject_long _)) (.inject_long _)⟩
      | inject_list_cons h₂ htail₂ =>
          cases htail₂ with
          | inject_list_nil =>
              cases addr <;> simp [eval_addressing64] at heval
              · cases heval
                exact ⟨_, rfl, Val.addl_inject j _ _ _ _
                  (Val.addl_inject j _ _ _ _ h₁ h₂) (.inject_long _)⟩
              · cases heval
                exact ⟨_, rfl, Val.addl_inject j _ _ _ _ h₁
                  (Val.addl_inject j _ _ _ _
                    (mull_inject h₂ (.inject_long _)) (.inject_long _))⟩
          | inject_list_cons h₃ htail₃ =>
              cases addr <;> simp [eval_addressing64] at heval

omit [ExternalCalls] USED_VALID TRANSF in
private theorem eval_addressing_inject_local {j : Meminj}
    {sp sp' : Val} {addr : Addressing} {vl vl' : List Val} {v : Val}
    (hsymbol : ∀ id ofs, id ∈ globals_addressing addr →
      Val.inject j (Genv.symbol_address (ge p) id ofs)
        (Genv.symbol_address (tge tp) id ofs))
    (hsp : Val.inject j sp sp') (hvals : Val.inject_list j vl vl')
    (heval : eval_addressing (ge p) sp addr vl = some v) :
    ∃ v', eval_addressing (tge tp) sp' addr vl' = some v' ∧
      Val.inject j v v' := by
  simp only [eval_addressing, Archi.ptr64] at heval ⊢
  exact eval_addressing64_inject_local (p := p) (tp := tp)
    hsymbol hsp hvals heval

omit [ExternalCalls] USED_VALID TRANSF in
private theorem cmpu_bool_inject_mem {j : Meminj} {m m' : Mem}
    {c : Comparison} {v₁ v₂ v₁' v₂' : Val} {b : Bool}
    (hmem : Mem.inject j m m') (h₁ : Val.inject j v₁ v₁')
    (h₂ : Val.inject j v₂ v₂')
    (heval : Val.cmpu_bool (Mem.valid_pointer m) c v₁ v₂ = some b) :
    Val.cmpu_bool (Mem.valid_pointer m') c v₁' v₂' = some b := by
  apply Val.cmpu_bool_inject j (Mem.valid_pointer m)
    (Mem.valid_pointer m') c v₁ v₂ v₁' v₂' b
  · intro b₁ ofs b₂ delta hf hp
    exact Mem.valid_pointer_inject_val hmem hp
      (.inject_ptr b₁ ofs b₂ (POfs.add ofs (POfs.repr delta)) delta hf rfl)
  · intro b₁ ofs b₂ delta hf hp
    exact Mem.weak_valid_pointer_inject_val hmem hp
      (.inject_ptr b₁ ofs b₂ (POfs.add ofs (POfs.repr delta)) delta hf rfl)
  · intro b₁ ofs b₂ delta hf hp
    exact Mem.weak_valid_pointer_inject_no_overflow hmem hp hf
  · intro b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂ hne hp₁ hp₂ hf₁ hf₂
    exact Mem.different_pointers_inject hmem hne hp₁ hp₂ hf₁ hf₂
  · exact h₁
  · exact h₂
  · exact heval

omit [ExternalCalls] USED_VALID TRANSF in
private theorem cmplu_bool_inject_mem {j : Meminj} {m m' : Mem}
    {c : Comparison} {v₁ v₂ v₁' v₂' : Val} {b : Bool}
    (hmem : Mem.inject j m m') (h₁ : Val.inject j v₁ v₁')
    (h₂ : Val.inject j v₂ v₂')
    (heval : Val.cmplu_bool (Mem.valid_pointer m) c v₁ v₂ = some b) :
    Val.cmplu_bool (Mem.valid_pointer m') c v₁' v₂' = some b := by
  apply Val.cmplu_bool_inject j (Mem.valid_pointer m)
    (Mem.valid_pointer m') c v₁ v₂ v₁' v₂' b
  · intro b₁ ofs b₂ delta hf hp
    exact Mem.valid_pointer_inject_val hmem hp
      (.inject_ptr b₁ ofs b₂ (POfs.add ofs (POfs.repr delta)) delta hf rfl)
  · intro b₁ ofs b₂ delta hf hp
    exact Mem.weak_valid_pointer_inject_val hmem hp
      (.inject_ptr b₁ ofs b₂ (POfs.add ofs (POfs.repr delta)) delta hf rfl)
  · intro b₁ ofs b₂ delta hf hp
    exact Mem.weak_valid_pointer_inject_no_overflow hmem hp hf
  · intro b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂ hne hp₁ hp₂ hf₁ hf₂
    exact Mem.different_pointers_inject hmem hne hp₁ hp₂ hf₁ hf₂
  · exact h₁
  · exact h₂
  · exact heval

omit [ExternalCalls] USED_VALID TRANSF in
private theorem eval_condition_inject_local {j : Meminj}
    {cond : Condition} {vl vl' : List Val} {b : Bool} {m m' : Mem}
    (hvals : Val.inject_list j vl vl') (hmem : Mem.inject j m m')
    (heval : eval_condition cond vl m = some b) :
    eval_condition cond vl' m' = some b := by
  cases hvals with
  | inject_list_nil =>
      cases cond <;> simp [eval_condition] at heval
  | inject_list_cons h₁ htail =>
      cases htail with
      | inject_list_nil =>
          cases cond <;> simp only [eval_condition] at heval ⊢
          case Ccomp => contradiction
          case Ccompu => contradiction
          case Ccompimm c n =>
            exact Val.cmp_bool_inject j c _ _ _ _ b h₁ (.inject_int n) heval
          case Ccompuimm c n =>
            exact cmpu_bool_inject_mem hmem h₁ (.inject_int n) heval
          case Ccompl => contradiction
          case Ccomplu => contradiction
          case Ccomplimm =>
            cases h₁ <;> first | exact heval | contradiction
          case Ccompluimm c n =>
            exact cmplu_bool_inject_mem hmem h₁ (.inject_long n) heval
          case Ccompf => contradiction
          case Cnotcompf => contradiction
          case Ccompfs => contradiction
          case Cnotcompfs => contradiction
          case Cmaskzero =>
            cases h₁ <;> first | exact heval | contradiction
          case Cmasknotzero =>
            cases h₁ <;> first | exact heval | contradiction
      | inject_list_cons h₂ htail₂ =>
          cases htail₂ with
          | inject_list_nil =>
              cases cond <;> simp only [eval_condition] at heval ⊢
              case Ccomp c =>
                exact Val.cmp_bool_inject j c _ _ _ _ b h₁ h₂ heval
              case Ccompu => exact cmpu_bool_inject_mem hmem h₁ h₂ heval
              case Ccompimm => contradiction
              case Ccompuimm => contradiction
              case Ccompl =>
                cases h₁ <;> cases h₂ <;>
                  first | exact heval | contradiction
              case Ccomplu => exact cmplu_bool_inject_mem hmem h₁ h₂ heval
              case Ccomplimm => contradiction
              case Ccompluimm => contradiction
              case Ccompf =>
                cases h₁ <;> cases h₂ <;>
                  first | exact heval | contradiction
              case Cnotcompf =>
                cases h₁ <;> cases h₂ <;>
                  first | exact heval | contradiction
              case Ccompfs =>
                cases h₁ <;> cases h₂ <;>
                  first | exact heval | contradiction
              case Cnotcompfs =>
                cases h₁ <;> cases h₂ <;>
                  first | exact heval | contradiction
              case Cmaskzero => contradiction
              case Cmasknotzero => contradiction
          | inject_list_cons h₃ htail₃ =>
              cases cond <;> simp [eval_condition] at heval

private def unaryEval (f : Val → Val) : List Val → Option Val
  | [v] => some (f v)
  | _ => none

private def nullaryEval (v : Val) : List Val → Option Val
  | [] => some v
  | _ => none

private def binaryEval (f : Val → Val → Val) : List Val → Option Val
  | [v₁, v₂] => some (f v₁ v₂)
  | _ => none

private def unaryPartialEval (f : Val → Option Val) : List Val → Option Val
  | [v] => f v
  | _ => none

private def binaryPartialEval (f : Val → Val → Option Val) :
    List Val → Option Val
  | [v₁, v₂] => f v₁ v₂
  | _ => none

omit [ExternalCalls] USED_VALID TRANSF in
private theorem unaryEval_inject {j : Meminj} {f : Val → Val}
    {vl vl' : List Val} {r : Val} (hvals : Val.inject_list j vl vl')
    (heval : unaryEval f vl = some r)
    (hcompat : ∀ {v v'}, Val.inject j v v' →
      Val.inject j (f v) (f v')) :
    ∃ r', unaryEval f vl' = some r' ∧ Val.inject j r r' := by
  cases hvals with
  | inject_list_nil => simp [unaryEval] at heval
  | inject_list_cons hv htail =>
      cases htail with
      | inject_list_nil =>
          simp only [unaryEval, Option.some.injEq] at heval
          subst r
          exact ⟨_, rfl, hcompat hv⟩
      | inject_list_cons hv₂ htail₂ => simp [unaryEval] at heval

omit [ExternalCalls] USED_VALID TRANSF in
private theorem nullaryEval_inject {j : Meminj} {value value' : Val}
    {vl vl' : List Val} {r : Val} (hvals : Val.inject_list j vl vl')
    (heval : nullaryEval value vl = some r)
    (hvalue : Val.inject j value value') :
    ∃ r', nullaryEval value' vl' = some r' ∧ Val.inject j r r' := by
  cases hvals with
  | inject_list_nil =>
      simp only [nullaryEval, Option.some.injEq] at heval
      subst r
      exact ⟨value', rfl, hvalue⟩
  | inject_list_cons hv htail => simp [nullaryEval] at heval

omit [ExternalCalls] USED_VALID TRANSF in
private theorem binaryEval_inject {j : Meminj} {f : Val → Val → Val}
    {vl vl' : List Val} {r : Val} (hvals : Val.inject_list j vl vl')
    (heval : binaryEval f vl = some r)
    (hcompat : ∀ {v₁ v₂ v₁' v₂'}, Val.inject j v₁ v₁' →
      Val.inject j v₂ v₂' → Val.inject j (f v₁ v₂) (f v₁' v₂')) :
    ∃ r', binaryEval f vl' = some r' ∧ Val.inject j r r' := by
  cases hvals with
  | inject_list_nil => simp [binaryEval] at heval
  | inject_list_cons hv₁ htail =>
      cases htail with
      | inject_list_nil => simp [binaryEval] at heval
      | inject_list_cons hv₂ htail₂ =>
          cases htail₂ with
          | inject_list_nil =>
              simp only [binaryEval, Option.some.injEq] at heval
              subst r
              exact ⟨_, rfl, hcompat hv₁ hv₂⟩
          | inject_list_cons hv₃ htail₃ => simp [binaryEval] at heval

omit [ExternalCalls] USED_VALID TRANSF in
private theorem unaryPartialEval_inject {j : Meminj}
    {f : Val → Option Val} {vl vl' : List Val} {r : Val}
    (hvals : Val.inject_list j vl vl')
    (heval : unaryPartialEval f vl = some r)
    (hcompat : ∀ {v v' r}, Val.inject j v v' → f v = some r →
      ∃ r', f v' = some r' ∧ Val.inject j r r') :
    ∃ r', unaryPartialEval f vl' = some r' ∧ Val.inject j r r' := by
  cases hvals with
  | inject_list_nil => simp [unaryPartialEval] at heval
  | inject_list_cons hv htail =>
      cases htail with
      | inject_list_nil => exact hcompat hv heval
      | inject_list_cons hv₂ htail₂ => simp [unaryPartialEval] at heval

omit [ExternalCalls] USED_VALID TRANSF in
private theorem binaryPartialEval_inject {j : Meminj}
    {f : Val → Val → Option Val} {vl vl' : List Val} {r : Val}
    (hvals : Val.inject_list j vl vl')
    (heval : binaryPartialEval f vl = some r)
    (hcompat : ∀ {v₁ v₂ v₁' v₂' r}, Val.inject j v₁ v₁' →
      Val.inject j v₂ v₂' → f v₁ v₂ = some r →
      ∃ r', f v₁' v₂' = some r' ∧ Val.inject j r r') :
    ∃ r', binaryPartialEval f vl' = some r' ∧ Val.inject j r r' := by
  cases hvals with
  | inject_list_nil => simp [binaryPartialEval] at heval
  | inject_list_cons hv₁ htail =>
      cases htail with
      | inject_list_nil => simp [binaryPartialEval] at heval
      | inject_list_cons hv₂ htail₂ =>
          cases htail₂ with
          | inject_list_nil => exact hcompat hv₁ hv₂ heval
          | inject_list_cons hv₃ htail₃ => simp [binaryPartialEval] at heval

end Soundness

/-- `Unusedglobproof.transf_program_correct`. -/
theorem transf_program_correct [ExternalCalls] {p tp : RTL.program}
    (hmatch : match_prog p tp) :
    Smallstep.ForwardSimulation (RTL.semantics p) (RTL.semantics tp) := by
  obtain ⟨used, hvalid, htransf⟩ := hmatch
  exact transf_program_correct_1 p tp used hvalid htransf

/-! ## Commutation with linking -/

private theorem listNorepet_to_nodup {A : Type} {l : List A}
    (h : ListNorepet l) : l.Nodup := by
  induction h with
  | nil => exact .nil
  | cons hnot _ ih =>
      exact .cons (fun a ha he => by
        subst a
        exact hnot ha) ih

private theorem link_fundef_either {f₁ f₂ f : RTL.fundef}
    (h : link_fundef f₁ f₂ = some f) : f = f₁ ∨ f = f₂ := by
  cases f₁ with
  | Internal fn₁ =>
      cases f₂ with
      | Internal fn₂ => simp [link_fundef] at h
      | External ef₂ =>
          cases ef₂ <;> simp [link_fundef] at h ⊢
          case EF_external => exact Or.inl h.symm
  | External ef₁ =>
      cases f₂ with
      | Internal fn₂ =>
          cases ef₁ <;> simp [link_fundef] at h ⊢
          case EF_external => exact Or.inr h.symm
      | External ef₂ =>
          simp only [link_fundef] at h
          split at h
          · exact Or.inl (Option.some.inj h).symm
          · contradiction

private theorem link_varinit_either {i₁ i₂ i : List InitData}
    (h : link_varinit i₁ i₂ = some i) : i = i₁ ∨ i = i₂ := by
  unfold link_varinit at h
  generalize hx : classify_init i₁ = c₁ at h
  generalize hy : classify_init i₂ = c₂ at h
  cases c₁ <;> cases c₂
  all_goals simp only at h
  · exact Or.inr (Option.some.inj h).symm
  · exact Or.inr (Option.some.inj h).symm
  · exact Or.inr (Option.some.inj h).symm
  · exact Or.inl (Option.some.inj h).symm
  · split at h
    · exact Or.inr (Option.some.inj h).symm
    · contradiction
  · split at h
    · exact Or.inr (Option.some.inj h).symm
    · contradiction
  · exact Or.inl (Option.some.inj h).symm
  · split at h
    · exact Or.inl (Option.some.inj h).symm
    · contradiction
  · contradiction

private theorem link_vardef_either {v₁ v₂ v : Globvar Unit}
    (h : link_vardef v₁ v₂ = some v) : v = v₁ ∨ v = v₂ := by
  rcases v₁ with ⟨info₁, init₁, ro₁, vo₁⟩
  rcases v₂ with ⟨info₂, init₂, ro₂, vo₂⟩
  cases info₁
  cases info₂
  change (match link_varinit init₁ init₂ with
    | none => (none : Option (Globvar Unit))
    | some init =>
        if ro₁ = ro₂ ∧ vo₁ = vo₂ then
          some (Globvar.mkglobvar () init ro₁ vo₁)
        else none) = some v at h
  cases hi : link_varinit init₁ init₂ with
  | none =>
      rw [hi] at h
      contradiction
  | some init =>
      by_cases hflags : ro₁ = ro₂ ∧ vo₁ = vo₂
      · simp only [hi, if_pos hflags] at h
        obtain ⟨rfl, rfl⟩ := hflags
        have hv := Option.some.inj h
        subst v
        rcases link_varinit_either hi with hinit | hinit
        · subst init
          exact Or.inl rfl
        · subst init
          exact Or.inr rfl
      · simp only [hi, if_neg hflags] at h
        contradiction

/-- `Unusedglobproof.link_def_either`. -/
theorem link_def_either {gd₁ gd₂ gd : Globdef RTL.fundef Unit}
    (h : link gd₁ gd₂ = some gd) : gd = gd₁ ∨ gd = gd₂ := by
  change link_def gd₁ gd₂ = some gd at h
  cases gd₁ with
  | Gfun f₁ =>
      cases gd₂ with
      | Gvar v₂ => simp [link_def] at h
      | Gfun f₂ =>
          change (link_fundef f₁ f₂).map Globdef.Gfun = some gd at h
          cases hf : link_fundef f₁ f₂ with
          | none => simp [hf] at h
          | some f =>
              simp only [hf, Option.map_some] at h
              have hgd := Option.some.inj h
              subst gd
              rcases link_fundef_either hf with hfeq | hfeq
              · subst f
                exact Or.inl rfl
              · subst f
                exact Or.inr rfl
  | Gvar v₁ =>
      cases gd₂ with
      | Gfun f₂ => simp [link_def] at h
      | Gvar v₂ =>
          change (link_vardef v₁ v₂).map Globdef.Gvar = some gd at h
          cases hv : link_vardef v₁ v₂ with
          | none => simp [hv] at h
          | some v =>
              simp only [hv, Option.map_some] at h
              have hgd := Option.some.inj h
              subst gd
              rcases link_vardef_either hv with hveq | hveq
              · subst v
                exact Or.inl rfl
              · subst v
                exact Or.inr rfl

/-- `Unusedglobproof.used_not_defined`. -/
theorem used_not_defined (p : RTL.program) (used : Unusedglob.IS.t)
    (id : Ident) (hvalid : valid_used_set p used)
    (hget : PTree.get id (prog_defmap p) = none) :
    Unusedglob.IS.mem id used = false ∨ id = p.prog_main := by
  cases hmem : Unusedglob.IS.mem id used with
  | false => exact Or.inl rfl
  | true =>
      rcases hvalid.used_defined id (FSetAVLplus.mem_2 hmem) with
        hname | hmain
      · obtain ⟨gd, hdef⟩ := prog_defmap_dom hname
        rw [hget] at hdef
        contradiction
      · exact Or.inr hmain

/-- `Unusedglobproof.used_not_defined_2`. -/
theorem used_not_defined_2 (p : RTL.program) (used : Unusedglob.IS.t)
    (id : Ident) (hvalid : valid_used_set p used)
    (hne : id ≠ p.prog_main)
    (hget : PTree.get id (prog_defmap p) = none) :
    ¬ IS.In id used := by
  intro hin
  rcases used_not_defined p used id hvalid hget with hmem | hmain
  · have htrue : Unusedglob.IS.mem id used = true :=
      FSetAVLplus.mem_1 hin
    rw [hmem] at htrue
    contradiction
  · exact hne hmain

/-- `Unusedglobproof.link_valid_used_set`. -/
theorem link_valid_used_set {p₁ p₂ p : RTL.program}
    {used₁ used₂ : Unusedglob.IS.t}
    (hlink : link p₁ p₂ = some p)
    (hvalid₁ : valid_used_set p₁ used₁)
    (hvalid₂ : valid_used_set p₂ used₂) :
    valid_used_set p (IS.union used₁ used₂) := by
  change link_prog p₁ p₂ = some p at hlink
  obtain ⟨hmain, hcompat, hshape⟩ := link_prog_inv p₁ p₂ p hlink
  subst p
  constructor
  · intro id gd id' hused hget href
    rw [prog_defmap_elements,
      PTree.gcombine link_prog_merge (by rfl)] at hget
    rcases IS.in_union.mp hused with hused₁ | hused₂
    · cases hget₁ : PTree.get id (prog_defmap p₁) with
      | none =>
          cases hget₂ : PTree.get id (prog_defmap p₂) with
          | none =>
              simp [link_prog_merge, hget₁, hget₂] at hget
          | some gd₂ =>
              simp only [link_prog_merge, hget₁, hget₂] at hget
              have hgd : gd = gd₂ := (Option.some.inj hget).symm
              subst gd
              rcases hvalid₁.used_defined id hused₁ with
                hdefined | hentry
              · obtain ⟨gd₁, hget₁'⟩ := prog_defmap_dom hdefined
                rw [hget₁] at hget₁'
                contradiction
              · have hused₂main : IS.In id used₂ := by
                  rw [hentry, hmain]
                  exact hvalid₂.used_main
                exact FSetAVLplus.union_3
                  (hvalid₂.used_closed id gd₂ id'
                    hused₂main hget₂ href)
      | some gd₁ =>
          cases hget₂ : PTree.get id (prog_defmap p₂) with
          | none =>
              simp only [link_prog_merge, hget₁, hget₂] at hget
              have hgd : gd = gd₁ := (Option.some.inj hget).symm
              subst gd
              exact FSetAVLplus.union_2
                (hvalid₁.used_closed id gd₁ id' hused₁ hget₁ href)
          | some gd₂ =>
              simp only [link_prog_merge, hget₁, hget₂] at hget
              obtain ⟨hpub₁, hpub₂, gd', hgd'⟩ :=
                hcompat id gd₁ gd₂ hget₁ hget₂
              rw [hgd'] at hget
              have hgd : gd = gd' := (Option.some.inj hget).symm
              subst gd
              rcases link_def_either hgd' with hleft | hright
              · subst gd'
                exact FSetAVLplus.union_2
                  (hvalid₁.used_closed id gd₁ id'
                    (hvalid₁.used_public id hpub₁) hget₁ href)
              · subst gd'
                exact FSetAVLplus.union_3
                  (hvalid₂.used_closed id gd₂ id'
                    (hvalid₂.used_public id hpub₂) hget₂ href)
    · cases hget₁ : PTree.get id (prog_defmap p₁) with
      | none =>
          cases hget₂ : PTree.get id (prog_defmap p₂) with
          | none =>
              simp [link_prog_merge, hget₁, hget₂] at hget
          | some gd₂ =>
              simp only [link_prog_merge, hget₁, hget₂] at hget
              have hgd : gd = gd₂ := (Option.some.inj hget).symm
              subst gd
              exact FSetAVLplus.union_3
                (hvalid₂.used_closed id gd₂ id' hused₂ hget₂ href)
      | some gd₁ =>
          cases hget₂ : PTree.get id (prog_defmap p₂) with
          | none =>
              simp only [link_prog_merge, hget₁, hget₂] at hget
              have hgd : gd = gd₁ := (Option.some.inj hget).symm
              subst gd
              rcases hvalid₂.used_defined id hused₂ with hdefined | hentry
              · obtain ⟨gd₂, hget₂'⟩ := prog_defmap_dom hdefined
                rw [hget₂] at hget₂'
                contradiction
              · have hused₁main : IS.In id used₁ := by
                  rw [hentry, ← hmain]
                  exact hvalid₁.used_main
                exact FSetAVLplus.union_2
                  (hvalid₁.used_closed id gd₁ id'
                    hused₁main hget₁ href)
          | some gd₂ =>
              simp only [link_prog_merge, hget₁, hget₂] at hget
              obtain ⟨hpub₁, hpub₂, gd', hgd'⟩ :=
                hcompat id gd₁ gd₂ hget₁ hget₂
              rw [hgd'] at hget
              have hgd : gd = gd' := (Option.some.inj hget).symm
              subst gd
              rcases link_def_either hgd' with hleft | hright
              · subst gd'
                exact FSetAVLplus.union_2
                  (hvalid₁.used_closed id gd₁ id'
                    (hvalid₁.used_public id hpub₁) hget₁ href)
              · subst gd'
                exact FSetAVLplus.union_3
                  (hvalid₂.used_closed id gd₂ id'
                    (hvalid₂.used_public id hpub₂) hget₂ href)
  · exact FSetAVLplus.union_2 hvalid₁.used_main
  · intro id hpub
    rcases List.mem_append.mp hpub with hpub₁ | hpub₂
    · exact FSetAVLplus.union_2 (hvalid₁.used_public id hpub₁)
    · exact FSetAVLplus.union_3 (hvalid₂.used_public id hpub₂)
  · intro id hused
    by_cases hentry : id = p₁.prog_main
    · exact Or.inr hentry
    · have hentry₂ : id ≠ p₂.prog_main := by
        intro heq
        exact hentry (heq.trans hmain.symm)
      have hcombined : ∃ gd,
          PTree.get id
            (PTree.combine link_prog_merge (prog_defmap p₁)
              (prog_defmap p₂)) = some gd := by
        cases hget₁ : PTree.get id (prog_defmap p₁) with
        | some gd₁ =>
            cases hget₂ : PTree.get id (prog_defmap p₂) with
            | none =>
                exact ⟨gd₁, by
                  rw [PTree.gcombine link_prog_merge (by rfl)]
                  simp [link_prog_merge, hget₁, hget₂]⟩
            | some gd₂ =>
                obtain ⟨_hpub₁, _hpub₂, gd, hgd⟩ :=
                  hcompat id gd₁ gd₂ hget₁ hget₂
                exact ⟨gd, by
                  rw [PTree.gcombine link_prog_merge (by rfl)]
                  simp [link_prog_merge, hget₁, hget₂, hgd]⟩
        | none =>
            cases hget₂ : PTree.get id (prog_defmap p₂) with
            | some gd₂ =>
                exact ⟨gd₂, by
                  rw [PTree.gcombine link_prog_merge (by rfl)]
                  simp [link_prog_merge, hget₁, hget₂]⟩
            | none =>
                rcases IS.in_union.mp hused with hused₁ | hused₂
                · exact (used_not_defined_2 p₁ used₁ id hvalid₁
                    hentry hget₁ hused₁).elim
                · exact (used_not_defined_2 p₂ used₂ id hvalid₂
                    hentry₂ hget₂ hused₂).elim
      obtain ⟨gd, hget⟩ := hcombined
      exact Or.inl (by
        unfold prog_defs_names
        exact List.mem_map.mpr ⟨(id, gd), PTree.elements_correct _ _ _ hget, rfl⟩)

/-- `Unusedglobproof.link_match_program`. -/
theorem link_match_program {p₁ p₂ tp₁ tp₂ p : RTL.program}
    (hlink : link p₁ p₂ = some p)
    (hmatch₁ : match_prog p₁ tp₁) (hmatch₂ : match_prog p₂ tp₂) :
    ∃ tp, link tp₁ tp₂ = some tp ∧ match_prog p tp := by
  obtain ⟨used₁, hvalid₁, htransf₁⟩ := hmatch₁
  obtain ⟨used₂, hvalid₂, htransf₂⟩ := hmatch₂
  change link_prog p₁ p₂ = some p at hlink
  obtain ⟨hmain, hcompat, hshape⟩ := link_prog_inv p₁ p₂ p hlink
  subst p
  let tp : RTL.program :=
    { prog_defs := PTree.elements
        (PTree.combine link_prog_merge (prog_defmap tp₁) (prog_defmap tp₂))
      prog_public := tp₁.prog_public ++ tp₂.prog_public
      prog_main := tp₁.prog_main }
  have htlink : link tp₁ tp₂ = some tp := by
    change link_prog tp₁ tp₂ = some tp
    apply link_prog_succeeds
    · exact htransf₁.match_prog_main.trans
        (hmain.trans htransf₂.match_prog_main.symm)
    · intro id gd₁ gd₂ htget₁ htget₂
      rw [htransf₁.match_prog_def id] at htget₁
      rw [htransf₂.match_prog_def id] at htget₂
      cases hmem₁ : Unusedglob.IS.mem id used₁ with
      | false => simp [hmem₁] at htget₁
      | true =>
          cases hmem₂ : Unusedglob.IS.mem id used₂ with
          | false => simp [hmem₂] at htget₂
          | true =>
              have hget₁ : PTree.get id (prog_defmap p₁) = some gd₁ := by
                simpa [hmem₁] using htget₁
              have hget₂ : PTree.get id (prog_defmap p₂) = some gd₂ := by
                simpa [hmem₂] using htget₂
              obtain ⟨hpub₁, hpub₂, gd, hgd⟩ :=
                hcompat id gd₁ gd₂ hget₁ hget₂
              refine ⟨?_, ?_, ?_⟩
              · simpa [htransf₁.match_prog_public] using hpub₁
              · simpa [htransf₂.match_prog_public] using hpub₂
              · intro hnone
                rw [hgd] at hnone
                contradiction
  refine ⟨tp, htlink, IS.union used₁ used₂,
    link_valid_used_set hlink hvalid₁ hvalid₂, ?_⟩
  constructor
  · exact htransf₁.match_prog_main
  · simp only [tp]
    rw [htransf₁.match_prog_public, htransf₂.match_prog_public]
  · intro id
    simp only [tp]
    rw [prog_defmap_elements, prog_defmap_elements,
      PTree.gcombine link_prog_merge (by rfl),
      PTree.gcombine link_prog_merge (by rfl),
      htransf₁.match_prog_def id, htransf₂.match_prog_def id,
      IS.mem_union]
    cases hget₁ : PTree.get id (prog_defmap p₁) with
    | some gd₁ =>
        cases hget₂ : PTree.get id (prog_defmap p₂) with
        | some gd₂ =>
            obtain ⟨hpub₁, hpub₂, gd, hgd⟩ :=
              hcompat id gd₁ gd₂ hget₁ hget₂
            have hmem₁ : Unusedglob.IS.mem id used₁ = true :=
              FSetAVLplus.mem_1 (hvalid₁.used_public id hpub₁)
            have hmem₂ : Unusedglob.IS.mem id used₂ = true :=
              FSetAVLplus.mem_1 (hvalid₂.used_public id hpub₂)
            simp [hmem₁, hmem₂, link_prog_merge, hgd]
        | none =>
            rcases used_not_defined p₂ used₂ id hvalid₂ hget₂ with
              hmem₂ | hentry
            · cases hmem₁ : Unusedglob.IS.mem id used₁ <;>
                simp [hmem₂, link_prog_merge]
            · have hmem₁ : Unusedglob.IS.mem id used₁ = true := by
                apply FSetAVLplus.mem_1
                rw [hentry, ← hmain]
                exact hvalid₁.used_main
              simp [hmem₁, link_prog_merge]
    | none =>
        cases hget₂ : PTree.get id (prog_defmap p₂) with
        | some gd₂ =>
            rcases used_not_defined p₁ used₁ id hvalid₁ hget₁ with
              hmem₁ | hentry
            · cases hmem₂ : Unusedglob.IS.mem id used₂ <;>
                simp [hmem₁, link_prog_merge]
            · have hmem₂ : Unusedglob.IS.mem id used₂ = true := by
                apply FSetAVLplus.mem_1
                rw [hentry, hmain]
                exact hvalid₂.used_main
              simp [hmem₂, link_prog_merge]
        | none => simp [link_prog_merge]
  · simp only [tp, prog_defs_names]
    exact listNorepet_to_nodup (PTree.elements_keys_norepet
      (PTree.combine link_prog_merge (prog_defmap tp₁) (prog_defmap tp₂)))

/-- `Unusedglobproof.TransfSelectionLink`. -/
instance TransfSelectionLink : TransfLink match_prog where
  transf_link := fun hlink hmatch₁ hmatch₂ =>
    link_match_program hlink hmatch₁ hmatch₂

end Unusedglobproof
end LCC
