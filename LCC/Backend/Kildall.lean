/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Kildall.v` — solvers for dataflow inequations:
  Kildall's worklist algorithm for forward and backward problems, plus the
  extended-basic-block approximate solver.

  Coq rendering vs. Lean rendering:
  - The module types `SEMILATTICE` / `NODE_SET` / `ORDERED_TYPE_WITH_TOP`
    become the typeclasses `SemiLattice` (from `LCC.Lib.Lattice`), `NodeSet`,
    and `OrderedTypeWithTop`.  The functors `Dataflow_Solver`,
    `Backward_Dataflow_Solver` and `BBlock_solver` become sections inside
    the namespaces `DataflowSolver`, `BackwardDataflowSolver` and
    `BBlockSolver`, parameterized by instance variables.  The "module type"
    interfaces `DATAFLOW_SOLVER` / `BACKWARD_DATAFLOW_SOLVER` /
    `BBLOCK_SOLVER` are not ported separately: their axioms are exactly the
    theorems proved in the corresponding namespace (same idiom as
    `LCC.Lib.Lattice`).
  - `positive` is `LCC.Pos`, `PTree.get`/`PMap.get` are written out (no
    `!`/`!!` notation).
  - `PrimIter.iterate` from `LCC.Lib.Iteration` is used for the fixpoint
    loops, as in Coq.

  `NodeSetForward` / `NodeSetBackward` use the proof-carrying `PHeap`
  implementation from `LCC.Lib.Heaps`, just as the Coq development does.
  Forward worklists pick the greatest node and backward worklists pick the
  smallest node, preserving CompCert's reverse-postorder/postorder heuristic.
-/
import LCC.Lib.Coqlib
import LCC.Lib.Iteration
import LCC.Lib.Maps
import LCC.Lib.Lattice
import LCC.Lib.Heaps

namespace LCC

/-! ## The `NODE_SET` interface (`Kildall.NODE_SET`) -/

/-- `Kildall.NODE_SET`: sets of CFG nodes equipped with a "pick next node
    to examine" operation, used as worklists by Kildall's algorithm. -/
class NodeSet (σ : Type) where
  /-- `NODE_SET.t` is `σ` itself. -/
  empty : σ
  /-- `NODE_SET.add`. -/
  add : Pos → σ → σ
  /-- `NODE_SET.pick`. -/
  pick : σ → Option (Pos × σ)
  /-- `NODE_SET.all_nodes`. -/
  allNodes {A : Type} : PTree.t A → σ
  /-- `NODE_SET.In`. -/
  In : Pos → σ → Prop
  /-- `NODE_SET.empty_spec`. -/
  empty_spec : ∀ n, ¬ In n empty
  /-- `NODE_SET.add_spec`. -/
  add_spec : ∀ n n' s, In n' (add n s) ↔ n = n' ∨ In n' s
  /-- `NODE_SET.pick_none`. -/
  pick_none : ∀ s n, pick s = none → ¬ In n s
  /-- `NODE_SET.pick_some`. -/
  pick_some : ∀ s n s', pick s = some (n, s') →
    ∀ n', In n' s ↔ n = n' ∨ In n' s'
  /-- `NODE_SET.all_nodes_spec`. -/
  all_nodes_spec : ∀ {A : Type} (code : PTree.t A) (n : Pos) (instr : A),
    PTree.get n code = some instr → In n (allNodes code)

/-! ## Reachability in a control-flow graph (`Kildall.REACHABLE`) -/

/-- `Kildall.reachable`: reachability in a control-flow graph. -/
inductive reachable {A : Type} (code : PTree.t A) (successors : A → List Pos) :
    Pos → Pos → Prop where
  /-- `Kildall.reachable_refl`. -/
  | refl : ∀ {n}, reachable code successors n n
  /-- `Kildall.reachable_left`. -/
  | left : ∀ {n1 n2 n3} {i},
      PTree.get n1 code = some i → n2 ∈ successors i →
      reachable code successors n2 n3 → reachable code successors n1 n3

/-- `Kildall.reachable_trans`. -/
theorem reachable_trans {A : Type} {code : PTree.t A} {successors : A → List Pos}
    {n1 n2 : Pos} (h : reachable code successors n1 n2) :
    ∀ {n3}, reachable code successors n2 n3 → reachable code successors n1 n3 := by
  induction h with
  | refl => exact id
  | left hcode hsucc _ ih =>
    intro _ hr
    exact reachable.left hcode hsucc (ih hr)

/-- `Kildall.reachable_right`. -/
theorem reachable_right {A : Type} {code : PTree.t A} {successors : A → List Pos}
    {n1 n2 n3 : Pos} {i : A}
    (h : reachable code successors n1 n2)
    (hcode : PTree.get n2 code = some i) (hsucc : n3 ∈ successors i) :
    reachable code successors n1 n3 :=
  reachable_trans h (reachable.left hcode hsucc reachable.refl)

/-! ## Solving forward dataflow problems using Kildall's algorithm
    (`Kildall.Dataflow_Solver`) -/

namespace DataflowSolver

/-- `Kildall.Dataflow_Solver.state`: the state of the iteration.  `visited`
    is a ghost component used only for stating and proving invariants. -/
structure state (α : Type) (σ : Type) where
  /-- `aval`: candidate solution found so far. -/
  aval : PTree.t α
  /-- `worklist`: program points that remain to be considered. -/
  worklist : σ
  /-- `visited`: program points put on the worklist at some point. -/
  visited : Pos → Prop

section Kildall

variable {A : Type} {α : Type} [L : SemiLattice α] {σ : Type} [NS : NodeSet σ]
variable (code : PTree.t A) (successors : A → List Pos) (transf : Pos → α → α)

/-- `Kildall.Dataflow_Solver.abstr_value`. -/
def abstr_value (n : Pos) (s : state α σ) : α :=
  match PTree.get n s.aval with
  | none => L.bot
  | some v => v

omit NS in
/-- Relate the solver's partial-map view to the total `PMap` returned at
    termination. -/
theorem pmap_get_eq_abstr_value (n : Pos) (s : state α σ) :
    PMap.get n (L.bot, s.aval) = abstr_value n s := by
  unfold PMap.get abstr_value
  cases PTree.get n s.aval <;> rfl

/-- `Kildall.Dataflow_Solver.propagate_succ`: the body of the `for` loop
    iterating over one successor. -/
def propagate_succ (s : state α σ) (out : α) (n : Pos) : state α σ :=
  match PTree.get n s.aval with
  | none =>
    { aval := PTree.set n out s.aval,
      worklist := NS.add n s.worklist,
      visited := fun p => p = n ∨ s.visited p }
  | some oldl =>
    if L.beq oldl (L.lub oldl out) then s
    else
      { aval := PTree.set n (L.lub oldl out) s.aval,
        worklist := NS.add n s.worklist,
        visited := fun p => p = n ∨ s.visited p }

/-- `Kildall.Dataflow_Solver.propagate_succ_list`: the `for` loop iterating
    over all successors. -/
def propagate_succ_list (s : state α σ) (out : α) :
    List Pos → state α σ
  | [] => s
  | n :: rem => propagate_succ_list (propagate_succ s out n) out rem

/-- `Kildall.Dataflow_Solver.step`: the body of the outer `while` loop. -/
def step (s : state α σ) : PMap.t α ⊕ state α σ :=
  match NS.pick s.worklist with
  | none => .inl (L.bot, s.aval)
  | some (n, rem) =>
    match PTree.get n code with
    | none => .inr { s with worklist := rem }
    | some instr =>
      .inr (propagate_succ_list { s with worklist := rem }
              (transf n (abstr_value n s)) (successors instr))

/-- `Kildall.Dataflow_Solver.fixpoint_from`: the whole fixpoint computation
    is the iteration of `step` from an initial state. -/
def fixpoint_from (start : state α σ) : Option (PMap.t α) :=
  PrimIter.iterate (step code successors transf) start

/-- `Kildall.Dataflow_Solver.start_state`: initial state for forward
    analyses — worklist is the entry point, which is mapped to the given
    abstract value. -/
def start_state (enode : Pos) (eval : α) : state α σ :=
  { aval := PTree.set enode eval (PTree.empty α),
    worklist := NS.add enode NS.empty,
    visited := fun n => n = enode }

/-- `Kildall.Dataflow_Solver.fixpoint`. -/
def fixpoint (enode : Pos) (eval : α) : Option (PMap.t α) :=
  fixpoint_from code successors transf (start_state (σ := σ) enode eval)

/-- `Kildall.Dataflow_Solver.start_state_nodeset`: initial state with an
    empty mapping and a given set of entry points in the worklist. -/
def start_state_nodeset (enodes : σ) : state α σ :=
  { aval := PTree.empty α,
    worklist := enodes,
    visited := fun n => NS.In n enodes }

/-- `Kildall.Dataflow_Solver.fixpoint_nodeset`. -/
def fixpoint_nodeset (enodes : σ) : Option (PMap.t α) :=
  fixpoint_from code successors transf (start_state_nodeset (σ := σ) enodes)

/-- `Kildall.Dataflow_Solver.start_state_allnodes`: initial state with an
    empty mapping and all program points in the worklist. -/
def start_state_allnodes : state α σ :=
  { aval := PTree.empty α,
    worklist := NS.allNodes code,
    visited := fun n => ∃ instr, PTree.get n code = some instr }

/-- `Kildall.Dataflow_Solver.fixpoint_allnodes`. -/
def fixpoint_allnodes : Option (PMap.t α) :=
  fixpoint_from code successors transf (start_state_allnodes (σ := σ) code)

/-! ### Characterization of the propagation functions -/

/-- `Kildall.Dataflow_Solver.optge`. -/
inductive optge : Option α → Option α → Prop where
  /-- `Kildall.optge_some`. -/
  | some : ∀ {l l'}, L.ge l l' → optge (some l) (some l')
  /-- `Kildall.optge_none`. -/
  | none : ∀ ol, optge ol none

/-- `Kildall.Dataflow_Solver.optge_refl`. -/
theorem optge_refl (ol : Option α) : optge ol ol := by
  cases ol with
  | none => exact .none _
  | some l => exact .some (L.ge_refl _ _ (L.eq_refl _))

/-- `Kildall.Dataflow_Solver.optge_trans`. -/
theorem optge_trans {ol1 ol2 ol3 : Option α} :
    optge ol1 ol2 → optge ol2 ol3 → optge ol1 ol3 := by
  intro h1 h2
  cases h2 with
  | some hg =>
    cases h1 with
    | some hg1 => exact .some (L.ge_trans _ _ _ hg1 hg)
  | none ol => exact .none _

/-- Inversion on `optge _ (some _)` (Coq gets this by `inv`; helper remark,
    not in Kildall.v). -/
theorem optge_some_inv {ol : Option α} {l : α} (h : optge ol (some l)) :
    ∃ l', ol = some l' ∧ L.ge l' l := by
  cases h with
  | some hg => exact ⟨_, rfl, hg⟩

omit NS in
/-- `Kildall.Dataflow_Solver.optge_abstr_value`. -/
theorem optge_abstr_value {st st' : state α σ} {n : Pos}
    (h : optge (PTree.get n st.aval) (PTree.get n st'.aval)) :
    L.ge (abstr_value n st) (abstr_value n st') := by
  generalize hx : PTree.get n st.aval = x at h
  generalize hy : PTree.get n st'.aval = y at h
  cases h with
  | some hg =>
    unfold abstr_value
    rw [hx, hy]
    exact hg
  | none ol =>
    unfold abstr_value
    rw [hx, hy]
    exact L.ge_bot _

/-- `Kildall.Dataflow_Solver.propagate_succ_charact`. -/
theorem propagate_succ_charact (st : state α σ) (out : α) (n : Pos) :
    optge (PTree.get n (propagate_succ st out n).aval) (some out)
    ∧ (∀ s, n ≠ s →
        PTree.get s (propagate_succ st out n).aval = PTree.get s st.aval)
    ∧ (∀ s, optge (PTree.get s (propagate_succ st out n).aval)
        (PTree.get s st.aval))
    ∧ (NS.In n (propagate_succ st out n).worklist ∨
        PTree.get n (propagate_succ st out n).aval = PTree.get n st.aval)
    ∧ (∀ n', NS.In n' st.worklist →
        NS.In n' (propagate_succ st out n).worklist)
    ∧ (∀ n', NS.In n' (propagate_succ st out n).worklist →
        n' = n ∨ NS.In n' st.worklist)
    ∧ (∀ n', st.visited n' → (propagate_succ st out n).visited n')
    ∧ (∀ n', (propagate_succ st out n).visited n' →
        NS.In n' (propagate_succ st out n).worklist ∨ st.visited n')
    ∧ (∀ n', PTree.get n' st.aval = none →
        PTree.get n' (propagate_succ st out n).aval ≠ none →
        (propagate_succ st out n).visited n') := by
  cases hE : PTree.get n st.aval with
  | some v =>
    simp only [propagate_succ, hE]
    by_cases hb : L.beq v (L.lub v out) = true
    · -- already there, unchanged
      rw [if_pos hb]
      have hge : L.ge v out :=
        L.ge_trans _ _ _
          (L.ge_refl _ _ (L.beq_correct _ _ hb)) (L.ge_lub_right _ _)
      refine ⟨?_, fun _ _ => rfl, fun _ => optge_refl _, Or.inr hE,
        fun _ h => h, fun _ h => Or.inr h, fun _ h => h, fun _ h => Or.inr h,
        fun _ h1 h2 => absurd h1 h2⟩
      rw [hE]
      exact .some hge
    · -- already there, updated
      rw [if_neg hb]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [PTree.gss]
        exact .some (L.ge_lub_right _ _)
      · intro s hs
        exact PTree.gso s n _ _ hs.symm
      · intro s
        rw [PTree.gsspec]
        by_cases hs : s = n
        · subst hs
          rw [if_pos rfl, hE]
          exact .some (L.ge_lub_left _ _)
        · rw [if_neg hs]
          exact optge_refl _
      · exact Or.inl ((NS.add_spec n n st.worklist).mpr (Or.inl rfl))
      · intro n' h
        exact (NS.add_spec n n' st.worklist).mpr (Or.inr h)
      · intro n' h
        exact ((NS.add_spec n n' st.worklist).mp h).imp_left Eq.symm
      · intro n' h
        exact Or.inr h
      · intro n' h
        cases h with
        | inl h => exact Or.inl ((NS.add_spec n n' st.worklist).mpr (Or.inl h.symm))
        | inr h => exact Or.inr h
      · intro n' h1 h2
        rw [PTree.gsspec] at h2
        by_cases hn : n' = n
        · exact Or.inl hn
        · rw [if_neg hn, h1] at h2
          exact absurd rfl h2
  | none =>
    simp only [propagate_succ, hE]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [PTree.gss]
      exact optge_refl _
    · intro s hs
      exact PTree.gso s n _ _ hs.symm
    · intro s
      rw [PTree.gsspec]
      by_cases hs : s = n
      · subst hs
        rw [if_pos rfl, hE]
        exact .none _
      · rw [if_neg hs]
        exact optge_refl _
    · exact Or.inl ((NS.add_spec n n st.worklist).mpr (Or.inl rfl))
    · intro n' h
      exact (NS.add_spec n n' st.worklist).mpr (Or.inr h)
    · intro n' h
      exact ((NS.add_spec n n' st.worklist).mp h).imp_left Eq.symm
    · intro n' h
      exact Or.inr h
    · intro n' h
      cases h with
      | inl h => exact Or.inl ((NS.add_spec n n' st.worklist).mpr (Or.inl h.symm))
      | inr h => exact Or.inr h
    · intro n' h1 h2
      rw [PTree.gsspec] at h2
      by_cases hn : n' = n
      · exact Or.inl hn
      · rw [if_neg hn, h1] at h2
        exact absurd rfl h2

/-- `Kildall.Dataflow_Solver.propagate_succ_list_charact`. -/
theorem propagate_succ_list_charact (out : α) (l : List Pos) (st : state α σ) :
    (∀ n, n ∈ l →
      optge (PTree.get n (propagate_succ_list st out l).aval) (some out))
    ∧ (∀ n, n ∉ l →
        PTree.get n (propagate_succ_list st out l).aval = PTree.get n st.aval)
    ∧ (∀ n, optge (PTree.get n (propagate_succ_list st out l).aval)
        (PTree.get n st.aval))
    ∧ (∀ n, NS.In n (propagate_succ_list st out l).worklist ∨
        PTree.get n (propagate_succ_list st out l).aval = PTree.get n st.aval)
    ∧ (∀ n', NS.In n' st.worklist →
        NS.In n' (propagate_succ_list st out l).worklist)
    ∧ (∀ n', NS.In n' (propagate_succ_list st out l).worklist →
        n' ∈ l ∨ NS.In n' st.worklist)
    ∧ (∀ n', st.visited n' → (propagate_succ_list st out l).visited n')
    ∧ (∀ n', (propagate_succ_list st out l).visited n' →
        NS.In n' (propagate_succ_list st out l).worklist ∨ st.visited n')
    ∧ (∀ n', PTree.get n' st.aval = none →
        PTree.get n' (propagate_succ_list st out l).aval ≠ none →
        (propagate_succ_list st out l).visited n') := by
  induction l generalizing st with
  | nil =>
    refine ⟨fun _ h => by simp at h, fun _ _ => rfl,
      fun _ => optge_refl _, fun _ => Or.inr rfl, fun _ h => h,
      fun _ h => Or.inr h, fun _ h => h, fun _ h => Or.inr h,
      fun _ h1 h2 => absurd h1 h2⟩
  | cons a l ih =>
    obtain ⟨A1, A2, A3, A4, A5, A6, A7, A8, A9⟩ := propagate_succ_charact st out a
    obtain ⟨B1, B2, B3, B4, B5, B6, B7, B8, B9⟩ :=
      ih (propagate_succ st out a)
    simp only [propagate_succ_list]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n hn
      cases hn with
      | head => exact optge_trans (B3 a) A1
      | tail _ h => exact B1 n h
    · intro n hn
      rw [B2 n (fun h => hn (List.mem_cons_of_mem a h))]
      exact A2 n (fun h => hn (by rw [h]; exact List.mem_cons_self))
    · intro n
      exact optge_trans (B3 n) (A3 n)
    · intro n
      cases B4 n with
      | inl h => exact Or.inl h
      | inr h =>
        by_cases hn : n = a
        · subst hn
          cases A4 with
          | inl ha => exact Or.inl (B5 _ ha)
          | inr ha => exact Or.inr (h.trans ha)
        · exact Or.inr (h.trans (A2 n (fun he => hn he.symm)))
    · intro n' h
      exact B5 _ (A5 _ h)
    · intro n' h
      cases B6 _ h with
      | inl h => exact Or.inl (List.mem_cons_of_mem a h)
      | inr h =>
        cases A6 _ h with
        | inl h => exact Or.inl (by rw [h]; exact List.mem_cons_self)
        | inr h => exact Or.inr h
    · intro n' h
      exact B7 _ (A7 _ h)
    · intro n' h
      cases B8 _ h with
      | inl h => exact Or.inl h
      | inr h =>
        cases A8 _ h with
        | inl h => exact Or.inl (B5 _ h)
        | inr h => exact Or.inr h
    · intro n' h1 h2
      cases hst1 : PTree.get n' (propagate_succ st out a).aval with
      | some v =>
        exact B7 _ (A9 _ h1 (by rw [hst1]; exact Option.some_ne_none v))
      | none =>
        exact B9 _ hst1 h2

/-! ### Characterization of `fixpoint_from` -/

/-- `Kildall.Dataflow_Solver.steps`. -/
inductive steps : state α σ → state α σ → Prop where
  /-- `Kildall.steps_base`. -/
  | base : ∀ {s}, steps s s
  /-- `Kildall.steps_right`. -/
  | right : ∀ {s1 s2 s3}, steps s1 s2 →
      step code successors transf s2 = .inr s3 → steps s1 s3

/-- `Kildall.Dataflow_Solver.fixpoint_from_charact`. -/
theorem fixpoint_from_charact (start : state α σ) (res : PMap.t α)
    (h : fixpoint_from code successors transf start = some res) :
    ∃ st, steps code successors transf start st ∧ NS.pick st.worklist = none ∧
      res = (L.bot, st.aval) := by
  unfold fixpoint_from at h
  refine PrimIter.iterate_prop (step code successors transf)
    (fun st => steps code successors transf start st)
    (fun res => ∃ st, steps code successors transf start st ∧
      NS.pick st.worklist = none ∧ res = (L.bot, st.aval))
    ?_ start res h steps.base
  intro a hsteps
  cases hs : step code successors transf a with
  | inl b =>
    have hpick : NS.pick a.worklist = none := by
      cases hp : NS.pick a.worklist with
      | none => rfl
      | some pr =>
        obtain ⟨n, rem⟩ := pr
        exfalso
        simp only [step, hp] at hs
        cases hgc : PTree.get n code with
        | none => simp only [hgc] at hs; injection hs
        | some instr => simp only [hgc] at hs; injection hs
    have hb : b = (L.bot, a.aval) := by
      simp only [step, hpick, Sum.inl.injEq] at hs
      exact hs.symm
    exact ⟨a, hsteps, hpick, hb⟩
  | inr a' =>
    exact steps.right hsteps hs

/-! ### Monotonicity properties -/

/-- `Kildall.Dataflow_Solver.step_incr`. -/
theorem step_incr {s1 s2 : state α σ} (n : Pos)
    (h : step code successors transf s1 = .inr s2) :
    optge (PTree.get n s2.aval) (PTree.get n s1.aval) ∧
      (s1.visited n → s2.visited n) := by
  cases hp : NS.pick s1.worklist with
  | none => simp only [step, hp] at h; injection h
  | some pr =>
    obtain ⟨p, rem⟩ := pr
    simp only [step, hp] at h
    cases hc : PTree.get p code with
    | none =>
      simp only [hc] at h
      injection h with h'
      subst h'
      exact ⟨optge_refl _, id⟩
    | some instr =>
      simp only [hc] at h
      injection h with h'
      subst h'
      obtain ⟨A1, A2, A3, A4, A5, A6, A7, A8, A9⟩ :=
        propagate_succ_list_charact (transf p (abstr_value p s1)) (successors instr)
          { s1 with worklist := rem }
      exact ⟨A3 n, A7 n⟩

/-- `Kildall.Dataflow_Solver.steps_incr`. -/
theorem steps_incr {s1 s2 : state α σ} (n : Pos)
    (h : steps code successors transf s1 s2) :
    optge (PTree.get n s2.aval) (PTree.get n s1.aval) ∧
      (s1.visited n → s2.visited n) := by
  induction h with
  | base => exact ⟨optge_refl _, id⟩
  | right hsteps hstep ih =>
    obtain ⟨P, Q⟩ := ih
    obtain ⟨P', Q'⟩ := step_incr code successors transf n hstep
    exact ⟨optge_trans P' P, fun hv => Q' (Q hv)⟩

/-! ### Correctness invariant -/

/-- `Kildall.Dataflow_Solver.good_state`: the invariant preserved at each
    iteration of Kildall's algorithm — the worklist contains all visited
    nodes that do not yet satisfy their inequations. -/
structure good_state (st : state α σ) : Prop where
  /-- `good_state.gs_stable`. -/
  gs_stable : ∀ n, st.visited n →
    NS.In n st.worklist ∨
      (∀ i s, PTree.get n code = some i → s ∈ successors i →
        optge (PTree.get s st.aval) (some (transf n (abstr_value n st))))
  /-- `good_state.gs_defined`. -/
  gs_defined : ∀ n v, PTree.get n st.aval = some v → st.visited n

/-- `Kildall.Dataflow_Solver.step_state_good`: `step` preserves the
    invariant (case where the picked node has an instruction). -/
theorem step_state_good (st : state α σ) (pc : Pos) (rem : σ) (instr : A)
    (PICK : NS.pick st.worklist = some (pc, rem))
    (CODEAT : PTree.get pc code = some instr)
    (GOOD : good_state code successors transf st) :
    good_state code successors transf
      (propagate_succ_list { st with worklist := rem }
        (transf pc (abstr_value pc st)) (successors instr)) := by
  obtain ⟨GOOD1, GOOD2⟩ := GOOD
  have PICK2 := NS.pick_some _ _ _ PICK
  obtain ⟨A1, A2, A3, A4, A5, A6, A7, A8, A9⟩ :=
    propagate_succ_list_charact (transf pc (abstr_value pc st)) (successors instr)
      { st with worklist := rem }
  refine ⟨?_, ?_⟩
  · -- stable
    intro n hn
    cases A8 n hn with
    | inl h => exact Or.inl h
    | inr hv =>
      cases A4 n with
      | inl h => exact Or.inl h
      | inr heq =>
        have hab : abstr_value n (propagate_succ_list { st with worklist := rem }
              (transf pc (abstr_value pc st)) (successors instr)) =
            abstr_value n { st with worklist := rem } :=
          congrArg (fun o => match o with | none => L.bot | some v => v) heq
        rw [hab]
        cases GOOD1 n hv with
        | inl hin =>
          cases (PICK2 n).mp hin with
          | inl hnpc =>
            subst hnpc
            right
            intro i s hi hs
            have hii : i = instr := by
              rw [CODEAT] at hi
              exact (Option.some.inj hi).symm
            subst hii
            exact A1 s hs
          | inr hin' =>
            exact Or.inl (A5 n hin')
        | inr hstable =>
          right
          intro i s hi hs
          exact optge_trans (A3 s) (hstable i s hi hs)
  · -- defined
    intro n v hv
    cases hst : PTree.get n st.aval with
    | some v' =>
      exact A7 n (GOOD2 n v' hst)
    | none =>
      exact A9 n hst (by rw [hv]; exact Option.some_ne_none v)

/-- `Kildall.Dataflow_Solver.step_state_good_2`: `step` preserves the
    invariant (case where the picked node has no instruction). -/
theorem step_state_good_2 (st : state α σ) (pc : Pos) (rem : σ)
    (GOOD : good_state code successors transf st)
    (PICK : NS.pick st.worklist = some (pc, rem))
    (CODE : PTree.get pc code = none) :
    good_state code successors transf { st with worklist := rem } := by
  obtain ⟨GOOD1, GOOD2⟩ := GOOD
  have PICK2 := NS.pick_some _ _ _ PICK
  refine ⟨?_, ?_⟩
  · intro n hn
    cases GOOD1 n hn with
    | inl hin =>
      cases (PICK2 n).mp hin with
      | inl hnpc =>
        subst hnpc
        right
        intro i s hi hs
        rw [CODE] at hi
        simp at hi
      | inr hin' => exact Or.inl hin'
    | inr hstable => exact Or.inr hstable
  · intro n v hv
    exact GOOD2 n v hv

/-- `Kildall.Dataflow_Solver.steps_state_good`. -/
theorem steps_state_good {st1 st2 : state α σ}
    (h : steps code successors transf st1 st2)
    (hg : good_state code successors transf st1) :
    good_state code successors transf st2 := by
  induction h with
  | base => exact hg
  | right hsteps hstep ih =>
    rename_i mid final
    cases hp : NS.pick mid.worklist with
    | none => simp only [step, hp] at hstep; injection hstep
    | some pr =>
      obtain ⟨pc, rem⟩ := pr
      simp only [step, hp] at hstep
      cases hc : PTree.get pc code with
      | some instr =>
        simp only [hc] at hstep
        injection hstep with h'
        subst h'
        exact step_state_good code successors transf mid pc rem instr hp hc ih
      | none =>
        simp only [hc] at hstep
        injection hstep with h'
        subst h'
        exact step_state_good_2 code successors transf mid pc rem ih hp hc

/-- `Kildall.Dataflow_Solver.start_state_good`. -/
theorem start_state_good (enode : Pos) (eval : α) :
    good_state code successors transf (start_state (σ := σ) enode eval) := by
  refine ⟨?_, ?_⟩
  · intro n hn
    left
    exact (NS.add_spec enode n NS.empty).mpr (Or.inl hn.symm)
  · intro n v hv
    change PTree.get n (PTree.set enode eval (PTree.empty α)) = some v at hv
    rw [PTree.gsspec, PTree.gempty] at hv
    by_cases hne : n = enode
    · rw [if_pos hne] at hv
      exact hne
    · rw [if_neg hne] at hv
      simp at hv

/-- `Kildall.Dataflow_Solver.start_state_nodeset_good`. -/
theorem start_state_nodeset_good (enodes : σ) :
    good_state code successors transf (start_state_nodeset (σ := σ) enodes) := by
  refine ⟨?_, ?_⟩
  · intro n hn
    exact Or.inl hn
  · intro n v hv
    change PTree.get n (PTree.empty α) = some v at hv
    rw [PTree.gempty] at hv
    simp at hv

/-- `Kildall.Dataflow_Solver.start_state_allnodes_good`. -/
theorem start_state_allnodes_good :
    good_state code successors transf (start_state_allnodes (σ := σ) code) := by
  refine ⟨?_, ?_⟩
  · intro n hn
    left
    obtain ⟨instr, hcode⟩ := hn
    exact NS.all_nodes_spec code n instr hcode
  · intro n v hv
    change PTree.get n (PTree.empty α) = some v at hv
    rw [PTree.gempty] at hv
    simp at hv

/-- `Kildall.Dataflow_Solver.reachable_visited`. -/
theorem reachable_visited {st : state α σ}
    (GOOD : good_state code successors transf st)
    (PICK : NS.pick st.worklist = none)
    {p q : Pos} (hr : reachable code successors p q) :
    st.visited p → st.visited q := by
  obtain ⟨GOOD1, GOOD2⟩ := GOOD
  induction hr with
  | refl => exact id
  | left hcode hsucc hrec ih =>
    intro hp
    apply ih
    cases GOOD1 _ hp with
    | inl hin => exact absurd hin (NS.pick_none _ _ PICK)
    | inr hstable =>
      have oge := hstable _ _ hcode hsucc
      obtain ⟨l', hx, hg⟩ := optge_some_inv oge
      exact GOOD2 _ _ hx

/-! ### Correctness of the solution returned by `fixpoint` -/

/-- `Kildall.Dataflow_Solver.fixpoint_solution` (the
    `DATAFLOW_SOLVER.fixpoint_solution` interface axiom). -/
theorem fixpoint_solution (ep : Pos) (ev : α) (res : PMap.t α)
    (n : Pos) (instr : A) (s : Pos)
    (hfix : fixpoint (σ := σ) code successors transf ep ev = some res)
    (hcode : PTree.get n code = some instr)
    (hsucc : s ∈ successors instr)
    (hbot : ∀ n, L.eq (transf n L.bot) L.bot) :
    L.ge (PMap.get s res) (transf n (PMap.get n res)) := by
  unfold fixpoint at hfix
  obtain ⟨st, STEPS, PICK, RES⟩ := fixpoint_from_charact code successors transf _ _ hfix
  obtain ⟨GOOD1, GOOD2⟩ :=
    steps_state_good code successors transf STEPS
      (start_state_good code successors transf ep ev)
  subst RES
  rw [pmap_get_eq_abstr_value, pmap_get_eq_abstr_value]
  cases hst : PTree.get n st.aval with
  | some v =>
    have hv : st.visited n := GOOD2 n v hst
    cases GOOD1 n hv with
    | inl hin => exact absurd hin (NS.pick_none _ _ PICK)
    | inr hstable =>
      have oge := hstable _ _ hcode hsucc
      obtain ⟨l', hx, hg⟩ := optge_some_inv oge
      have h2 : L.ge l' (transf n v) := by
        have h3 := hg
        unfold abstr_value at h3
        rw [hst] at h3
        exact h3
      show L.ge (match PTree.get s st.aval with | none => L.bot | some v => v)
        (transf n (match PTree.get n st.aval with | none => L.bot | some v => v))
      rw [hx, hst]
      exact h2
  | none =>
    show L.ge (match PTree.get s st.aval with | none => L.bot | some v => v)
      (transf n (match PTree.get n st.aval with | none => L.bot | some v => v))
    rw [hst]
    exact L.ge_trans _ _ _ (L.ge_bot _) (L.ge_refl _ _ (L.eq_sym _ _ (hbot n)))

/-- `Kildall.Dataflow_Solver.fixpoint_entry` (the
    `DATAFLOW_SOLVER.fixpoint_entry` interface axiom). -/
theorem fixpoint_entry (ep : Pos) (ev : α) (res : PMap.t α)
    (hfix : fixpoint (σ := σ) code successors transf ep ev = some res) :
    L.ge (PMap.get ep res) ev := by
  unfold fixpoint at hfix
  obtain ⟨st, STEPS, PICK, RES⟩ := fixpoint_from_charact code successors transf _ _ hfix
  obtain ⟨P, Q⟩ := steps_incr code successors transf ep STEPS
  subst RES
  rw [pmap_get_eq_abstr_value]
  have hs : PTree.get ep (start_state (σ := σ) ep ev).aval = some ev := by
    show PTree.get ep (PTree.set ep ev (PTree.empty α)) = some ev
    exact PTree.gss ep ev _
  rw [hs] at P
  obtain ⟨l', hx, hg⟩ := optge_some_inv P
  show L.ge (match PTree.get ep st.aval with | none => L.bot | some v => v) ev
  rw [hx]
  exact hg

/-- `Kildall.Dataflow_Solver.fixpoint_allnodes_solution`. -/
theorem fixpoint_allnodes_solution (res : PMap.t α) (n : Pos) (instr : A) (s : Pos)
    (hfix : fixpoint_allnodes (σ := σ) code successors transf = some res)
    (hcode : PTree.get n code = some instr)
    (hsucc : s ∈ successors instr) :
    L.ge (PMap.get s res) (transf n (PMap.get n res)) := by
  unfold fixpoint_allnodes at hfix
  obtain ⟨st, STEPS, PICK, RES⟩ := fixpoint_from_charact code successors transf _ _ hfix
  obtain ⟨GOOD1, GOOD2⟩ :=
    steps_state_good code successors transf STEPS
      (start_state_allnodes_good code successors transf)
  obtain ⟨U, V⟩ := steps_incr code successors transf n STEPS
  subst RES
  rw [pmap_get_eq_abstr_value, pmap_get_eq_abstr_value]
  have hvn : st.visited n := V ⟨instr, hcode⟩
  cases GOOD1 n hvn with
  | inl hin => exact absurd hin (NS.pick_none _ _ PICK)
  | inr hstable =>
    have oge := hstable _ _ hcode hsucc
    obtain ⟨l', hx, hg⟩ := optge_some_inv oge
    show L.ge (match PTree.get s st.aval with | none => L.bot | some v => v)
      (transf n (match PTree.get n st.aval with | none => L.bot | some v => v))
    rw [hx]
    exact hg

/-- `Kildall.Dataflow_Solver.fixpoint_nodeset_solution`. -/
theorem fixpoint_nodeset_solution (enodes : σ) (res : PMap.t α) (e n : Pos)
    (instr : A) (s : Pos)
    (hfix : fixpoint_nodeset code successors transf enodes = some res)
    (he : NS.In e enodes)
    (hreach : reachable code successors e n)
    (hcode : PTree.get n code = some instr)
    (hsucc : s ∈ successors instr) :
    L.ge (PMap.get s res) (transf n (PMap.get n res)) := by
  unfold fixpoint_nodeset at hfix
  obtain ⟨st, STEPS, PICK, RES⟩ := fixpoint_from_charact code successors transf _ _ hfix
  have GOOD := steps_state_good code successors transf STEPS
    (start_state_nodeset_good code successors transf enodes)
  obtain ⟨U, V⟩ := steps_incr code successors transf e STEPS
  have hvn : st.visited n :=
    reachable_visited code successors transf GOOD PICK hreach (V he)
  obtain ⟨GOOD1, GOOD2⟩ := GOOD
  subst RES
  rw [pmap_get_eq_abstr_value, pmap_get_eq_abstr_value]
  cases GOOD1 n hvn with
  | inl hin => exact absurd hin (NS.pick_none _ _ PICK)
  | inr hstable =>
    have oge := hstable _ _ hcode hsucc
    obtain ⟨l', hx, hg⟩ := optge_some_inv oge
    show L.ge (match PTree.get s st.aval with | none => L.bot | some v => v)
      (transf n (match PTree.get n st.aval with | none => L.bot | some v => v))
    rw [hx]
    exact hg

/-! ### Preservation of a property over solutions -/

/-- `Kildall.Dataflow_Solver.fixpoint_invariant` (the
    `DATAFLOW_SOLVER.fixpoint_invariant` interface axiom). -/
theorem fixpoint_invariant (ep : Pos) (ev : α) (P : α → Prop)
    (P_bot : P L.bot)
    (P_lub : ∀ x y, P x → P y → P (L.lub x y))
    (P_transf : ∀ pc instr x, PTree.get pc code = some instr → P x → P (transf pc x))
    (P_entrypoint : P ev)
    (res : PMap.t α) (pc : Pos)
    (hfix : fixpoint (σ := σ) code successors transf ep ev = some res) :
    P (PMap.get pc res) := by
  unfold fixpoint at hfix
  let inv := fun st : state α σ => ∀ x, P (abstr_value x st)
  have h0 : inv (start_state (σ := σ) ep ev) := by
    intro x
    show P (match PTree.get x (PTree.set ep ev (PTree.empty α)) with
      | none => L.bot | some v => v)
    rw [PTree.gsspec, PTree.gempty]
    by_cases hx : x = ep
    · rw [if_pos hx]
      exact P_entrypoint
    · rw [if_neg hx]
      exact P_bot
  have h1 : ∀ (st : state α σ) (v : α) (n : Pos), inv st → P v →
      inv (propagate_succ st v n) := by
    intro st v n hinvst hv x
    cases hE : PTree.get n st.aval with
    | some oldl =>
      simp only [propagate_succ, hE]
      by_cases hb : L.beq oldl (L.lub oldl v) = true
      · rw [if_pos hb]
        exact hinvst x
      · rw [if_neg hb]
        show P (match PTree.get x (PTree.set n (L.lub oldl v) st.aval) with
          | none => L.bot | some u => u)
        rw [PTree.gsspec]
        by_cases hx : x = n
        · rw [if_pos hx]
          apply P_lub
          · have h3 := hinvst n
            unfold abstr_value at h3
            rw [hE] at h3
            exact h3
          · exact hv
        · rw [if_neg hx]
          exact hinvst x
    | none =>
      simp only [propagate_succ, hE]
      show P (match PTree.get x (PTree.set n v st.aval) with
        | none => L.bot | some u => u)
      rw [PTree.gsspec]
      by_cases hx : x = n
      · rw [if_pos hx]
        exact hv
      · rw [if_neg hx]
        exact hinvst x
  have h2 : ∀ (l : List Pos) (st : state α σ) (v : α), inv st → P v →
      inv (propagate_succ_list st v l) := by
    intro l
    induction l with
    | nil => intro st v hinvst hv; exact hinvst
    | cons a l ih =>
      intro st v hinvst hv x
      exact ih (propagate_succ st v a) v (h1 st v a hinvst hv) hv x
  have h3 : ∀ {st1 st2 : state α σ}, steps code successors transf st1 st2 →
      inv st1 → inv st2 := by
    intro st1 st2 hsteps
    induction hsteps with
    | base => exact id
    | right hs hstep ih =>
      rename_i mid final
      intro hinv1
      have hinv2 := ih hinv1
      cases hp : NS.pick mid.worklist with
      | none => simp only [step, hp] at hstep; injection hstep
      | some pr =>
        obtain ⟨n, rem⟩ := pr
        simp only [step, hp] at hstep
        cases hc : PTree.get n code with
        | none =>
          simp only [hc] at hstep
          injection hstep with h'
          subst h'
          exact hinv2
        | some instr =>
          simp only [hc] at hstep
          injection hstep with h'
          subst h'
          apply h2
          · exact hinv2
          · exact P_transf _ _ _ hc (hinv2 n)
  obtain ⟨st, STEPS, PICK, RES⟩ := fixpoint_from_charact code successors transf _ _ hfix
  subst RES
  have h4 := h3 STEPS h0 pc
  rw [pmap_get_eq_abstr_value]
  exact h4

end Kildall

end DataflowSolver

/-! ## Solving backward dataflow problems using Kildall's algorithm
    (`Kildall.Backward_Dataflow_Solver`) -/

/-- Look up the successor list associated with a node, returning the empty
    list for nodes absent from the map.  This is Coq's `successors_list`
    and its `!!!` notation. -/
def successors_list (successors : PTree.t (List Pos)) (pc : Pos) : List Pos :=
  match PTree.get pc successors with
  | none => []
  | some l => l

section Predecessors

variable {A : Type} (code : PTree.t A) (successors : A → List Pos)

/-- Add `src` as predecessor of every node in `tolist`. -/
def add_successors (pred : PTree.t (List Pos)) (src : Pos) :
    List Pos → PTree.t (List Pos)
  | [] => pred
  | to :: rem =>
      add_successors
        (PTree.set to (src :: successors_list pred to) pred) src rem

private theorem successors_list_set_old (pred : PTree.t (List Pos))
    (src to n s : Pos) (h : n ∈ successors_list pred s) :
    n ∈ successors_list
      (PTree.set to (src :: successors_list pred to) pred) s := by
  unfold successors_list at h ⊢
  rw [PTree.gsspec]
  by_cases heq : s = to
  · rw [if_pos heq]
    subst s
    exact List.mem_cons_of_mem src h
  · rw [if_neg heq]
    exact h

private theorem successors_list_set_new (pred : PTree.t (List Pos))
    (src to : Pos) :
    src ∈ successors_list
      (PTree.set to (src :: successors_list pred to) pred) to := by
  simp [successors_list, PTree.gss]

/-- `Kildall.add_successors_correct`. -/
theorem add_successors_correct (tolist : List Pos) (src : Pos)
    (pred : PTree.t (List Pos)) (n s : Pos)
    (h : n ∈ successors_list pred s ∨ (n = src ∧ s ∈ tolist)) :
    n ∈ successors_list (add_successors pred src tolist) s := by
  induction tolist generalizing pred with
  | nil =>
      rcases h with h | ⟨_, hs⟩
      · exact h
      · simp at hs
  | cons to rem ih =>
      simp only [add_successors]
      apply ih
      rcases h with hold | ⟨hn, hs⟩
      · exact Or.inl (successors_list_set_old pred src to n s hold)
      · rw [List.mem_cons] at hs
        rcases hs with rfl | hs
        · subst n
          exact Or.inl (successors_list_set_new pred src s)
        · exact Or.inr ⟨hn, hs⟩

/-- The predecessor map of a finite control-flow graph. -/
def make_predecessors : PTree.t (List Pos) :=
  PTree.fold
    (fun pred pc instr => add_successors pred pc (successors instr))
    code (PTree.empty (List Pos))

private theorem fold_add_successors_preserves
    (entries : List (Pos × A)) (pred : PTree.t (List Pos)) (n s : Pos)
    (h : n ∈ successors_list pred s) :
    n ∈ successors_list
      (entries.foldl
        (fun p entry => add_successors p entry.1 (successors entry.2)) pred) s := by
  induction entries generalizing pred with
  | nil => exact h
  | cons entry entries ih =>
      rw [List.foldl_cons]
      apply ih
      exact add_successors_correct _ _ _ _ _ (Or.inl h)

private theorem fold_add_successors_contains
    (entries : List (Pos × A)) (pred : PTree.t (List Pos))
    (n : Pos) (instr : A) (s : Pos)
    (hentry : (n, instr) ∈ entries) (hs : s ∈ successors instr) :
    n ∈ successors_list
      (entries.foldl
        (fun p entry => add_successors p entry.1 (successors entry.2)) pred) s := by
  induction entries generalizing pred with
  | nil => simp at hentry
  | cons entry entries ih =>
      rw [List.mem_cons] at hentry
      rw [List.foldl_cons]
      rcases hentry with heq | hentry
      · subst entry
        apply fold_add_successors_preserves successors
        exact add_successors_correct _ n pred n s
          (Or.inr ⟨rfl, hs⟩)
      · exact ih
          (add_successors pred entry.1 (successors entry.2)) hentry

/-- `Kildall.make_predecessors_correct_1`. -/
theorem make_predecessors_correct_1 (n : Pos) (instr : A) (s : Pos)
    (hcode : PTree.get n code = some instr) (hs : s ∈ successors instr) :
    n ∈ successors_list (make_predecessors code successors) s := by
  unfold make_predecessors
  rw [PTree.fold_spec]
  exact fold_add_successors_contains successors (PTree.elements code)
    (PTree.empty (List Pos)) n instr s (PTree.elements_correct code n instr hcode) hs

/-- `Kildall.make_predecessors_correct_2`. -/
theorem make_predecessors_correct_2 (n : Pos) (instr : A) (s : Pos)
    (hcode : PTree.get n code = some instr) (hs : s ∈ successors instr) :
    ∃ l, PTree.get s (make_predecessors code successors) = some l ∧ n ∈ l := by
  have h := make_predecessors_correct_1 code successors n instr s hcode hs
  unfold successors_list at h
  cases hp : PTree.get s (make_predecessors code successors) with
  | none => simp [hp] at h
  | some l =>
      simp only [hp] at h
      exact ⟨l, rfl, h⟩

/-- Reversing the graph reverses reachability. -/
theorem reachable_predecessors {p q : Pos}
    (h : reachable code successors p q) :
    reachable (make_predecessors code successors) (fun l => l) q p := by
  induction h with
  | refl => exact .refl
  | left hcode hsucc _ ih =>
      obtain ⟨l, hp, hn⟩ :=
        make_predecessors_correct_2 code successors _ _ _ hcode hsucc
      exact reachable_right ih hp hn

end Predecessors

namespace BackwardDataflowSolver

section Kildall

variable {A : Type} {alpha : Type} [L : SemiLattice alpha]
variable {sigma : Type} [NS : NodeSet sigma]
variable (code : PTree.t A) (successors : A → List Pos)
variable (transf : Pos → alpha → alpha)

/-! ### Entry points for the reverse control-flow graph -/

/-- A node is sequential when it has an outgoing edge to a smaller,
    present node. -/
def sequential_node (pc : Pos) (instr : A) : Bool :=
  (successors instr).any fun s =>
    match PTree.get s code with
    | none => false
    | some _ => decide (Pos.lt s pc)

/-- Exit nodes and loop-body ends form entry points for reverse traversal. -/
def exit_points : sigma :=
  PTree.fold
    (fun ep pc instr =>
      if sequential_node code successors pc instr then ep else NS.add pc ep)
    code NS.empty

private theorem fold_exit_points_charact
    (entries : List (Pos × A)) (ep : sigma) (n : Pos) :
    NS.In n
        (entries.foldl
          (fun acc entry =>
            if sequential_node code successors entry.1 entry.2 then acc
            else NS.add entry.1 acc) ep) ↔
      NS.In n ep ∨
        ∃ pc instr, (pc, instr) ∈ entries ∧ pc = n ∧
          sequential_node code successors pc instr = false := by
  induction entries generalizing ep with
  | nil => simp
  | cons entry entries ih =>
      rw [List.foldl_cons, ih]
      cases hs : sequential_node code successors entry.1 entry.2
      · rw [if_neg (by simp)]
        rw [NS.add_spec]
        constructor
        · rintro ((heq | hin) | ⟨pc, instr, hmem, hpc, hseq⟩)
          · right
            exact ⟨entry.1, entry.2, List.Mem.head _, heq, hs⟩
          · exact Or.inl hin
          · right
            exact ⟨pc, instr, List.mem_cons_of_mem entry hmem, hpc, hseq⟩
        · rintro (hin | ⟨pc, instr, hmem, hpc, hseq⟩)
          · exact Or.inl (Or.inr hin)
          · rw [List.mem_cons] at hmem
            rcases hmem with heq | hmem
            · cases heq
              exact Or.inl (Or.inl hpc)
            · exact Or.inr ⟨pc, instr, hmem, hpc, hseq⟩
      · rw [if_pos (by simp)]
        constructor
        · rintro (hin | ⟨pc, instr, hmem, hpc, hseq⟩)
          · exact Or.inl hin
          · right
            exact ⟨pc, instr, List.mem_cons_of_mem entry hmem, hpc, hseq⟩
        · rintro (hin | ⟨pc, instr, hmem, hpc, hseq⟩)
          · exact Or.inl hin
          · rw [List.mem_cons] at hmem
            rcases hmem with heq | hmem
            · cases heq
              simp [hs] at hseq
            · exact Or.inr ⟨pc, instr, hmem, hpc, hseq⟩

/-- Characterization of reverse-CFG entry points. -/
theorem exit_points_charact (n : Pos) :
    NS.In n (exit_points (sigma := sigma) code successors) ↔
      ∃ i, PTree.get n code = some i ∧
        sequential_node code successors n i = false := by
  unfold exit_points
  rw [PTree.fold_spec, fold_exit_points_charact]
  constructor
  · rintro (hempty | ⟨pc, instr, hmem, hpc, hseq⟩)
    · exact (NS.empty_spec n hempty).elim
    · subst pc
      exact ⟨instr, PTree.elements_complete code n instr hmem, hseq⟩
  · rintro ⟨instr, hcode, hseq⟩
    right
    exact ⟨n, instr, PTree.elements_correct code n instr hcode, rfl, hseq⟩

/-- Every present CFG node reaches one of the chosen reverse entry points. -/
theorem reachable_exit_points (pc : Pos) (i : A)
    (hcode : PTree.get pc code = some i) :
    ∃ x, NS.In x (exit_points (sigma := sigma) code successors) ∧
      reachable code successors pc x := by
  let rel : Pos → Pos → Prop := fun x y => Pos.lt x y
  have hwf : WellFounded rel := InvImage.wf Pos.toNat Nat.lt_wfRel.wf
  induction pc using hwf.induction generalizing i with
  | h pc ih =>
      cases hs : sequential_node code successors pc i with
      | false =>
          exact ⟨pc, (exit_points_charact (sigma := sigma) code successors pc).mpr
            ⟨i, hcode, hs⟩, reachable.refl⟩
      | true =>
          unfold sequential_node at hs
          rw [List.any_eq_true] at hs
          obtain ⟨s, hsucc, hsmaller⟩ := hs
          cases hsCode : PTree.get s code with
          | none => simp [hsCode] at hsmaller
          | some i' =>
              have hlt : Pos.lt s pc := by
                simp only [hsCode] at hsmaller
                exact of_decide_eq_true hsmaller
              obtain ⟨x, hx, hreach⟩ := ih s hlt i' hsCode
              exact ⟨x, hx, reachable.left hcode hsucc hreach⟩

/-- Every present node is reachable from a reverse entry point in the
    predecessor graph. -/
theorem reachable_exit_points_predecessor (pc : Pos) (i : A)
    (hcode : PTree.get pc code = some i) :
    ∃ x, NS.In x (exit_points (sigma := sigma) code successors) ∧
      reachable (make_predecessors code successors) (fun l => l) x pc := by
  obtain ⟨x, hx, hreach⟩ :=
    reachable_exit_points (sigma := sigma) code successors pc i hcode
  exact ⟨x, hx, reachable_predecessors code successors hreach⟩

/-! ### Backward fixpoint and correctness -/

/-- Efficient backward fixpoint, implemented as a forward fixpoint on the
    reversed graph from `exit_points`. -/
def fixpoint : Option (PMap.t alpha) :=
  DataflowSolver.fixpoint_nodeset
    (σ := sigma) (make_predecessors code successors) (fun l => l)
    transf (exit_points (sigma := sigma) code successors)

/-- A returned backward fixpoint satisfies every backward inequation. -/
theorem fixpoint_solution (res : PMap.t alpha) (n : Pos) (instr : A) (s : Pos)
    (hfix : fixpoint (sigma := sigma) code successors transf = some res)
    (hcode : PTree.get n code = some instr)
    (hsucc : s ∈ successors instr)
    (hundef : ∀ n a, PTree.get n code = none → L.eq (transf n a) L.bot) :
    L.ge (PMap.get n res) (transf s (PMap.get s res)) := by
  obtain ⟨l, hp, hn⟩ :=
    make_predecessors_correct_2 code successors n instr s hcode hsucc
  cases hsCode : PTree.get s code with
  | some instr' =>
      obtain ⟨ep, hep, hreach⟩ :=
        reachable_exit_points_predecessor (sigma := sigma) code successors
          s instr' hsCode
      unfold fixpoint at hfix
      exact DataflowSolver.fixpoint_nodeset_solution
        (make_predecessors code successors) (fun l => l) transf
        (exit_points (sigma := sigma) code successors) res ep s l n
        hfix hep hreach hp hn
  | none =>
      exact L.ge_trans _ _ _ (L.ge_bot _)
        (L.ge_refl _ _ (L.eq_sym _ _ (hundef s (PMap.get s res) hsCode)))

/-- Alternate backward fixpoint starting from all predecessor-graph nodes. -/
def fixpoint_allnodes : Option (PMap.t alpha) :=
  DataflowSolver.fixpoint_allnodes
    (σ := sigma) (make_predecessors code successors) (fun l => l) transf

/-- Correctness of the all-nodes backward fixpoint. -/
theorem fixpoint_allnodes_solution (res : PMap.t alpha) (n : Pos)
    (instr : A) (s : Pos)
    (hfix : fixpoint_allnodes (sigma := sigma) code successors transf = some res)
    (hcode : PTree.get n code = some instr)
    (hsucc : s ∈ successors instr) :
    L.ge (PMap.get n res) (transf s (PMap.get s res)) := by
  obtain ⟨l, hp, hn⟩ :=
    make_predecessors_correct_2 code successors n instr s hcode hsucc
  unfold fixpoint_allnodes at hfix
  exact DataflowSolver.fixpoint_allnodes_solution
    (make_predecessors code successors) (fun l => l) transf res s l n
    hfix hp hn

end Kildall

end BackwardDataflowSolver

/-! ## Extended-basic-block analysis (`Kildall.BBlock_solver`)

This solver needs only a preorder with a greatest element.  Unlike the
ordinary Kildall solver, it does not join information at control-flow merge
points: those points start and remain at `top`, while information is
propagated exactly along single-predecessor stretches.
-/

/-- `Kildall.ORDERED_TYPE_WITH_TOP`. -/
class OrderedTypeWithTop (α : Type u) where
  ge : α → α → Prop
  top : α
  ge_top : ∀ x, ge top x
  ge_refl : ∀ x, ge x x

namespace BBlockSolver

/-- `Kildall.BBlock_solver.bbmap`. -/
abbrev bbmap := Pos → Bool

/-- `Kildall.BBlock_solver.result`. -/
abbrev result (α : Type u) := PMap.t α

/-- `Kildall.BBlock_solver.state`. -/
structure state (α : Type u) where
  aval : result α
  worklist : List Pos

section Solver

variable {A : Type} {α : Type u} [L : OrderedTypeWithTop α]

/-- `Kildall.BBlock_solver.propagate_successors`. -/
def propagate_successors (bb : bbmap) :
    List Pos → α → state α → state α
  | [], _l, st => st
  | succ :: succs, l, st =>
      if bb succ then propagate_successors bb succs l st
      else
        propagate_successors bb succs l
          { aval := PMap.set succ l st.aval
            worklist := succ :: st.worklist }

/-- `Kildall.BBlock_solver.step`. -/
def step (code : PTree.t A) (successors : A → List Pos)
    (transf : Pos → α → α) (bb : bbmap) (st : state α) :
    result α ⊕ state α :=
  match st.worklist with
  | [] => .inl st.aval
  | pc :: rem =>
      match PTree.get pc code with
      | none => .inr { st with worklist := rem }
      | some instr =>
          .inr (propagate_successors bb (successors instr)
            (transf pc (PMap.get pc st.aval))
            { st with worklist := rem })

/-- `Kildall.BBlock_solver.is_basic_block_head`. -/
def is_basic_block_head (preds : PTree.t (List Pos)) (entrypoint pc : Pos) :
    Bool :=
  if pc = entrypoint then true
  else
    match successors_list preds pc with
    | [] => false
    | [pred] => decide (pred = pc)
    | _ :: _ :: _ => true

/-- `Kildall.BBlock_solver.basic_block_map`. -/
def basic_block_map (code : PTree.t A) (successors : A → List Pos)
    (entrypoint : Pos) : bbmap :=
  is_basic_block_head (make_predecessors code successors) entrypoint

/-- `Kildall.BBlock_solver.basic_block_list`. -/
def basic_block_list (code : PTree.t A) (bb : bbmap) : List Pos :=
  PTree.fold (fun points pc _ => if bb pc then pc :: points else points)
    code []

/-- `Kildall.BBlock_solver.fixpoint`. -/
def fixpoint (code : PTree.t A) (successors : A → List Pos)
    (transf : Pos → α → α) (entrypoint : Pos) : Option (result α) :=
  let bb := basic_block_map code successors entrypoint
  PrimIter.iterate (step code successors transf bb)
    { aval := PMap.init L.top
      worklist := basic_block_list code bb }

/-! ### Predecessors and basic-block heads -/

/-- `Kildall.BBlock_solver.predecessors`. -/
def predecessors (code : PTree.t A) (successors : A → List Pos) :
    PTree.t (List Pos) :=
  make_predecessors code successors

/-- `Kildall.BBlock_solver.predecessors_correct`. -/
theorem predecessors_correct (code : PTree.t A) (successors : A → List Pos)
    (n : Pos) (instr : A) (s : Pos)
    (hcode : PTree.get n code = some instr)
    (hsucc : s ∈ successors instr) :
    n ∈ successors_list (predecessors code successors) s :=
  make_predecessors_correct_1 code successors n instr s hcode hsucc

/-- `Kildall.BBlock_solver.multiple_predecessors`. -/
theorem multiple_predecessors (code : PTree.t A)
    (successors : A → List Pos) (entrypoint s n₁ n₂ : Pos)
    (instr₁ instr₂ : A)
    (hcode₁ : PTree.get n₁ code = some instr₁)
    (hsucc₁ : s ∈ successors instr₁)
    (hcode₂ : PTree.get n₂ code = some instr₂)
    (hsucc₂ : s ∈ successors instr₂) (hne : n₁ ≠ n₂) :
    basic_block_map code successors entrypoint s = true := by
  have hpred₁ := predecessors_correct code successors n₁ instr₁ s
    hcode₁ hsucc₁
  have hpred₂ := predecessors_correct code successors n₂ instr₂ s
    hcode₂ hsucc₂
  unfold basic_block_map is_basic_block_head
  split
  · rfl
  · cases hp : successors_list (predecessors code successors) s with
    | nil => simp [hp] at hpred₁
    | cons pred rest =>
        cases rest with
        | nil =>
            simp only [hp, List.mem_singleton] at hpred₁ hpred₂
            exact (hne (hpred₁.trans hpred₂.symm)).elim
        | cons pred₂ rest =>
            change successors_list (make_predecessors code successors) s =
              pred :: pred₂ :: rest at hp
            rw [hp]

/-- `Kildall.BBlock_solver.no_self_loop`. -/
theorem no_self_loop (code : PTree.t A) (successors : A → List Pos)
    (entrypoint n : Pos) (instr : A)
    (hcode : PTree.get n code = some instr)
    (hsucc : n ∈ successors instr) :
    basic_block_map code successors entrypoint n = true := by
  have hpred := predecessors_correct code successors n instr n hcode hsucc
  unfold basic_block_map is_basic_block_head
  split
  · rfl
  · cases hp : successors_list (predecessors code successors) n with
    | nil => simp [hp] at hpred
    | cons pred rest =>
        cases rest with
        | nil =>
            simp only [hp, List.mem_singleton] at hpred
            subst pred
            change successors_list (make_predecessors code successors) n = [n] at hp
            rw [hp]
            simp
        | cons pred₂ rest =>
            change successors_list (make_predecessors code successors) n =
              pred :: pred₂ :: rest at hp
            rw [hp]

/-! ### Correctness invariant -/

/-- `Kildall.BBlock_solver.state_invariant`. -/
def state_invariant (code : PTree.t A) (successors : A → List Pos)
    (transf : Pos → α → α) (entrypoint : Pos) (st : state α) : Prop :=
  (∀ n, basic_block_map code successors entrypoint n = true →
      PMap.get n st.aval = L.top) ∧
    ∀ n, n ∈ st.worklist ∨
      ∀ instr s, PTree.get n code = some instr → s ∈ successors instr →
        L.ge (PMap.get s st.aval) (transf n (PMap.get n st.aval))

omit L in
/-- `Kildall.BBlock_solver.propagate_successors_charact1`. -/
theorem propagate_successors_charact1 (bb : bbmap) (succs : List Pos)
    (l : α) (st : state α) :
    List.Subset st.worklist (propagate_successors bb succs l st).worklist := by
  induction succs generalizing st with
  | nil =>
      intro n hn
      exact hn
  | cons succ succs ih =>
      cases hbb : bb succ with
      | true =>
          simpa [propagate_successors, hbb] using ih st
      | false =>
          simp only [propagate_successors, hbb, Bool.false_eq_true, if_false]
          apply List.Subset.trans (l₂ := succ :: st.worklist)
          · intro n hn
            exact List.mem_cons_of_mem succ hn
          · exact ih
              { aval := PMap.set succ l st.aval
                worklist := succ :: st.worklist }

omit L in
/-- `Kildall.BBlock_solver.propagate_successors_charact2`. -/
theorem propagate_successors_charact2 (bb : bbmap) (succs : List Pos)
    (l : α) (st : state α) (n : Pos) :
    let st' := propagate_successors bb succs l st
    ((n ∈ succs → bb n = false →
        n ∈ st'.worklist ∧ PMap.get n st'.aval = l) ∧
      ((n ∉ succs ∨ bb n = true) →
        PMap.get n st'.aval = PMap.get n st.aval)) := by
  induction succs generalizing st with
  | nil =>
      simp [propagate_successors]
  | cons succ succs ih =>
      cases hbb : bb succ with
      | true =>
          simp only [propagate_successors, hbb, if_true]
          rcases ih st with ⟨hu, hv⟩
          constructor
          · intro hn hfalse
            rcases List.mem_cons.mp hn with heq | hn
            · subst n
              simp [hbb] at hfalse
            · exact hu hn hfalse
          · intro hout
            apply hv
            rcases hout with hnot | htrue
            · exact Or.inl (fun hn => hnot (List.mem_cons_of_mem succ hn))
            · exact Or.inr htrue
      | false =>
          simp only [propagate_successors, hbb, Bool.false_eq_true, if_false]
          let st₁ : state α :=
            { aval := PMap.set succ l st.aval
              worklist := succ :: st.worklist }
          have hi := ih st₁
          change
            ((n ∈ succ :: succs → bb n = false →
                n ∈ (propagate_successors bb succs l st₁).worklist ∧
                  PMap.get n (propagate_successors bb succs l st₁).aval = l) ∧
              ((n ∉ succ :: succs ∨ bb n = true) →
                PMap.get n (propagate_successors bb succs l st₁).aval =
                  PMap.get n st.aval))
          rcases hi with ⟨hu, hv⟩
          constructor
          · intro hn hfalse
            rcases List.mem_cons.mp hn with heq | hn
            · subst n
              constructor
              · apply propagate_successors_charact1 bb succs l st₁
                simp [st₁]
              · by_cases hmem : succ ∈ succs
                · exact (hu hmem hbb).2
                · rw [hv (Or.inl hmem)]
                  exact PMap.gss succ l st.aval
            · exact hu hn hfalse
          · intro hout
            have hrest : n ∉ succs ∨ bb n = true := by
              rcases hout with hnot | htrue
              · exact Or.inl (fun hn => hnot (List.mem_cons_of_mem succ hn))
              · exact Or.inr htrue
            rw [hv hrest]
            apply PMap.gso
            intro heq
            subst n
            rcases hout with hnot | htrue
            · exact hnot (List.mem_cons_self)
            · rw [hbb] at htrue
              contradiction

/-- `Kildall.BBlock_solver.propagate_successors_invariant`. -/
theorem propagate_successors_invariant (code : PTree.t A)
    (successors : A → List Pos) (transf : Pos → α → α)
    (entrypoint pc : Pos) (instr : A) (res : PMap.t α) (rem : List Pos)
    (hcode : PTree.get pc code = some instr)
    (hinv : state_invariant code successors transf entrypoint
      { aval := res, worklist := pc :: rem }) :
    state_invariant code successors transf entrypoint
      (propagate_successors (basic_block_map code successors entrypoint)
        (successors instr) (transf pc (PMap.get pc res))
        { aval := res, worklist := rem }) := by
  rcases hinv with ⟨hinvTop, hinvFlow⟩
  let bb := basic_block_map code successors entrypoint
  let out := transf pc (PMap.get pc res)
  let st₀ : state α := { aval := res, worklist := rem }
  let st₁ := propagate_successors bb (successors instr) out st₀
  change state_invariant code successors transf entrypoint st₁
  have hchar (n : Pos) :=
    propagate_successors_charact2 bb (successors instr) out st₀ n
  have hwork :=
    propagate_successors_charact1 bb (successors instr) out st₀
  constructor
  · intro n hhead
    have hsame := (hchar n).2 (Or.inr hhead)
    rw [hsame]
    exact hinvTop n hhead
  · intro n
    by_cases hnpc : n = pc
    · subst n
      right
      intro instr' s hcode' hsucc
      have hinstr : instr' = instr := by
        rw [hcode] at hcode'
        exact (Option.some.inj hcode').symm
      subst instr'
      have hpcSame : PMap.get pc st₁.aval = PMap.get pc res := by
        have hpcCond : pc ∉ successors instr ∨ bb pc = true := by
          by_cases hself : pc ∈ successors instr
          · exact Or.inr (no_self_loop code successors entrypoint pc instr
              hcode hself)
          · exact Or.inl hself
        simpa [st₀] using (hchar pc).2 hpcCond
      rw [hpcSame]
      by_cases hsHead : bb s = true
      · have hsSame := (hchar s).2 (Or.inr hsHead)
        rw [hsSame]
        have htop := hinvTop s hsHead
        rw [htop]
        exact L.ge_top out
      · have hsFalse : bb s = false := by
          cases hbs : bb s <;> simp_all
        have hsOut := ((hchar s).1 hsucc hsFalse).2
        rw [hsOut]
        exact L.ge_refl out
    · rcases hinvFlow n with hnwork | hnflow
      · left
        apply hwork
        simp only [st₀]
        rcases List.mem_cons.mp hnwork with heq | hrem
        · exact (hnpc heq).elim
        · exact hrem
      · have hsuccSame : ∀ instr' s,
            PTree.get n code = some instr' → s ∈ successors instr' →
              PMap.get s st₁.aval = PMap.get s res := by
          intro instr' s hcode' hsucc'
          apply (hchar s).2
          by_cases hshared : s ∈ successors instr
          · exact Or.inr (multiple_predecessors code successors entrypoint s
              pc n instr instr' hcode hshared hcode' hsucc'
                (fun h => hnpc h.symm))
          · exact Or.inl hshared
        by_cases hnsucc : n ∈ successors instr
        · by_cases hnhead : bb n = true
          · right
            intro instr' s hcode' hsucc'
            rw [hsuccSame instr' s hcode' hsucc']
            have hnSame := (hchar n).2 (Or.inr hnhead)
            rw [hnSame]
            exact hnflow instr' s hcode' hsucc'
          · left
            have hnfalse : bb n = false := by
              cases hbn : bb n <;> simp_all
            exact ((hchar n).1 hnsucc hnfalse).1
        · right
          intro instr' s hcode' hsucc'
          rw [hsuccSame instr' s hcode' hsucc']
          have hnSame := (hchar n).2 (Or.inl hnsucc)
          rw [hnSame]
          exact hnflow instr' s hcode' hsucc'

/-- `Kildall.BBlock_solver.propagate_successors_invariant_2`. -/
theorem propagate_successors_invariant_2 (code : PTree.t A)
    (successors : A → List Pos) (transf : Pos → α → α)
    (entrypoint pc : Pos) (res : PMap.t α) (rem : List Pos)
    (hcode : PTree.get pc code = none)
    (hinv : state_invariant code successors transf entrypoint
      { aval := res, worklist := pc :: rem }) :
    state_invariant code successors transf entrypoint
      { aval := res, worklist := rem } := by
  rcases hinv with ⟨hinvTop, hinvFlow⟩
  constructor
  · intro n hhead
    exact hinvTop n hhead
  · intro n
    rcases hinvFlow n with hnwork | hnflow
    · rcases List.mem_cons.mp hnwork with heq | hrem
      · subst n
        right
        intro instr s hcode' _
        rw [hcode] at hcode'
        contradiction
      · exact Or.inl hrem
    · exact Or.inr hnflow

/-- `Kildall.BBlock_solver.initial_state_invariant`. -/
theorem initial_state_invariant (code : PTree.t A)
    (successors : A → List Pos) (transf : Pos → α → α)
    (entrypoint : Pos) :
    state_invariant code successors transf entrypoint
      { aval := PMap.init L.top
        worklist := basic_block_list code
          (basic_block_map code successors entrypoint) } := by
  constructor
  · intro n _
    exact PMap.gi n L.top
  · intro n
    right
    intro instr s _ _
    rw [PMap.gi, PMap.gi]
    exact L.ge_top _

/-- `Kildall.BBlock_solver.analyze_invariant`. -/
theorem analyze_invariant (code : PTree.t A) (successors : A → List Pos)
    (transf : Pos → α → α) (entrypoint : Pos) (res : result α)
    (hfix : fixpoint code successors transf entrypoint = some res) :
    state_invariant code successors transf entrypoint
      { aval := res, worklist := [] } := by
  let bb := basic_block_map code successors entrypoint
  let initial : state α :=
    { aval := PMap.init L.top
      worklist := basic_block_list code bb }
  have hfix' : PrimIter.iterate (step code successors transf bb) initial =
      some res := by
    simpa [fixpoint, bb, initial] using hfix
  let Inv := state_invariant code successors transf entrypoint
  let Done : result α → Prop := fun result =>
    Inv { aval := result, worklist := [] }
  apply PrimIter.iterate_prop (A := state α) (B := result α)
    (step code successors transf bb) Inv Done
  · intro st hinv
    rcases st with ⟨aval, worklist⟩
    cases worklist with
    | nil =>
        simpa [step, Inv, Done] using hinv
    | cons pc rem =>
        cases hcode : PTree.get pc code with
        | none =>
            simpa [step, hcode, bb, Inv] using
              (propagate_successors_invariant_2 code successors transf
                entrypoint pc aval rem hcode hinv)
        | some instr =>
            simpa [step, hcode, bb, Inv] using
              (propagate_successors_invariant code successors transf
                entrypoint pc instr aval rem hcode hinv)
  · exact hfix'
  · simpa [initial, bb, Inv] using
      initial_state_invariant code successors transf entrypoint

/-- `Kildall.BBlock_solver.fixpoint_solution`. -/
theorem fixpoint_solution (code : PTree.t A) (successors : A → List Pos)
    (transf : Pos → α → α) (entrypoint : Pos) (res : result α)
    (n : Pos) (instr : A) (s : Pos)
    (hfix : fixpoint code successors transf entrypoint = some res)
    (hcode : PTree.get n code = some instr)
    (hsucc : s ∈ successors instr) :
    L.ge (PMap.get s res) (transf n (PMap.get n res)) := by
  have hinv := analyze_invariant code successors transf entrypoint res hfix
  rcases hinv with ⟨_, hflow⟩
  rcases hflow n with hwork | hstable
  · cases hwork
  · exact hstable instr s hcode hsucc

/-- `Kildall.BBlock_solver.fixpoint_entry`. -/
theorem fixpoint_entry (code : PTree.t A) (successors : A → List Pos)
    (transf : Pos → α → α) (entrypoint : Pos) (res : result α)
    (hfix : fixpoint code successors transf entrypoint = some res) :
    PMap.get entrypoint res = L.top := by
  have hinv := analyze_invariant code successors transf entrypoint res hfix
  exact hinv.1 entrypoint (by
    simp [basic_block_map, is_basic_block_head])

/-! ### Preservation of properties over solutions -/

/-- `Kildall.BBlock_solver.Pstate`. -/
def Pstate (P : α → Prop) (st : state α) : Prop :=
  ∀ pc, P (PMap.get pc st.aval)

omit L in
/-- `Kildall.BBlock_solver.propagate_successors_P`. -/
theorem propagate_successors_P (P : α → Prop) (bb : bbmap) (l : α)
    (hl : P l) (succs : List Pos) (st : state α)
    (hst : Pstate P st) :
    Pstate P (propagate_successors bb succs l st) := by
  induction succs generalizing st with
  | nil => exact hst
  | cons succ succs ih =>
      cases hbb : bb succ with
      | true =>
          simpa [propagate_successors, hbb] using ih st hst
      | false =>
          simp only [propagate_successors, hbb, Bool.false_eq_true, if_false]
          apply ih
          intro pc
          rw [PMap.gsspec]
          split
          · exact hl
          · exact hst pc

/-- `Kildall.BBlock_solver.fixpoint_invariant`. -/
theorem fixpoint_invariant (code : PTree.t A) (successors : A → List Pos)
    (transf : Pos → α → α) (entrypoint : Pos) (P : α → Prop)
    (hTop : P L.top)
    (hTransf : ∀ pc instr x, PTree.get pc code = some instr →
      P x → P (transf pc x))
    (res : result α) (pc : Pos)
    (hfix : fixpoint code successors transf entrypoint = some res) :
    P (PMap.get pc res) := by
  let bb := basic_block_map code successors entrypoint
  let initial : state α :=
    { aval := PMap.init L.top
      worklist := basic_block_list code bb }
  have hfix' : PrimIter.iterate (step code successors transf bb) initial =
      some res := by
    simpa [fixpoint, bb, initial] using hfix
  apply PrimIter.iterate_prop (A := state α) (B := result α)
    (step code successors transf bb) (Pstate P)
    (fun result => ∀ pc, P (PMap.get pc result))
  · intro st hst
    rcases st with ⟨aval, worklist⟩
    cases worklist with
    | nil =>
        simpa [step, Pstate] using hst
    | cons node rem =>
        cases hcode : PTree.get node code with
        | none =>
            simpa [step, hcode, Pstate] using hst
        | some instr =>
            have hout : P (transf node (PMap.get node aval)) :=
              hTransf node instr (PMap.get node aval) hcode (hst node)
            have hrem : Pstate P ({ aval := aval, worklist := rem } : state α) :=
              hst
            simpa [step, hcode] using
              propagate_successors_P P bb
                (transf node (PMap.get node aval)) hout
                (successors instr) { aval := aval, worklist := rem } hrem
  · exact hfix'
  · intro node
    simpa [initial, Pstate] using hTop

end Solver

end BBlockSolver

/-! ## Heap-backed node sets (`Kildall.NodeSetForward` / `NodeSetBackward`)

The wrappers are intentionally distinct Lean types.  Both contain a `PHeap`,
but they carry different `NodeSet` instances because their `pick` operations
select opposite ends of the ordered heap. -/

/-- Fold all keys of a `PTree` into a positive-number heap. -/
private def heapAllNodes {A : Type} (code : PTree.t A) : PHeap.t :=
  PTree.fold (fun s pc _ => PHeap.insert pc s) code PHeap.empty

/-- Folding more insertions cannot remove an existing heap member. -/
private theorem foldHeap_preserves {A : Type} (entries : List (Pos × A))
    (s : PHeap.t) (n : Pos) (hin : PHeap.In n s) :
    PHeap.In n
      (List.foldl (fun h p => PHeap.insert p.1 h) s entries) := by
  induction entries generalizing s with
  | nil => exact hin
  | cons entry entries ih =>
    simp only [List.foldl_cons]
    apply ih
    exact (PHeap.In_insert entry.1 s n).mpr (Or.inr hin)

/-- A key occurring in a fold input occurs in the resulting heap. -/
private theorem foldHeap_contains {A : Type} (entries : List (Pos × A))
    (s : PHeap.t) (n : Pos) (value : A) (hmem : (n, value) ∈ entries) :
    PHeap.In n
      (List.foldl (fun h p => PHeap.insert p.1 h) s entries) := by
  induction entries generalizing s with
  | nil => simp at hmem
  | cons entry entries ih =>
    simp only [List.foldl_cons]
    rw [List.mem_cons] at hmem
    rcases hmem with heq | hmem
    · subst entry
      apply foldHeap_preserves
      exact (PHeap.In_insert n s n).mpr (Or.inl rfl)
    · exact ih (PHeap.insert entry.1 s) hmem

/-- Every binding of a `PTree` is included in `heapAllNodes`. -/
private theorem heapAllNodes_spec {A : Type} (code : PTree.t A)
    (n : Pos) (instr : A) (hget : PTree.get n code = some instr) :
    PHeap.In n (heapAllNodes code) := by
  unfold heapAllNodes
  rw [PTree.fold_spec]
  exact foldHeap_contains (PTree.elements code) PHeap.empty n instr
    (PTree.elements_correct code n instr hget)

/-- Forward-analysis worklists, whose `pick` selects the greatest node. -/
structure NodeSetForward where
  heap : PHeap.t

namespace NodeSetForward

def empty : NodeSetForward := ⟨PHeap.empty⟩

def add (n : Pos) (s : NodeSetForward) : NodeSetForward :=
  ⟨PHeap.insert n s.heap⟩

def pick (s : NodeSetForward) : Option (Pos × NodeSetForward) :=
  match PHeap.findMax s.heap with
  | some n => some (n, ⟨PHeap.deleteMax s.heap⟩)
  | none => none

def allNodes {A : Type} (code : PTree.t A) : NodeSetForward :=
  ⟨heapAllNodes code⟩

def In (n : Pos) (s : NodeSetForward) : Prop := PHeap.In n s.heap

/-- The exact `NODE_SET` specification for CompCert's forward worklist. -/
instance instNodeSetForward : NodeSet NodeSetForward where
  empty := empty
  add := add
  pick := pick
  allNodes := allNodes
  In := In
  empty_spec := by
    intro n
    exact PHeap.In_empty n
  add_spec := by
    intro n n' s
    change PHeap.In n' (PHeap.insert n s.heap) ↔
      n = n' ∨ PHeap.In n' s.heap
    rw [PHeap.In_insert]
    constructor
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
  pick_none := by
    intro s n hp
    unfold pick at hp
    cases hf : PHeap.findMax s.heap with
    | none => exact PHeap.findMax_empty s.heap n hf
    | some x => simp [hf] at hp
  pick_some := by
    intro s n s' hp n'
    unfold pick at hp
    cases hf : PHeap.findMax s.heap with
    | none => simp [hf] at hp
    | some x =>
      simp only [hf, Option.some.injEq, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩
      change PHeap.In n' s.heap ↔
        x = n' ∨ PHeap.In n' (PHeap.deleteMax s.heap)
      rw [PHeap.In_deleteMax s.heap x n' hf]
      constructor
      · intro h
        rcases h with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
      · intro h
        rcases h with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
  all_nodes_spec := by
    intro A code n instr hget
    exact heapAllNodes_spec code n instr hget

/-- `pick` really chooses a greatest member, not merely an arbitrary one. -/
theorem pick_greatest {s : NodeSetForward} {n : Pos} {s' : NodeSetForward}
    (hp : pick s = some (n, s')) {n' : Pos} (hin : In n' s) :
    n' = n ∨ Pos.lt n' n := by
  unfold pick at hp
  cases hf : PHeap.findMax s.heap with
  | none => simp [hf] at hp
  | some x =>
    simp only [hf, Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact PHeap.findMax_max s.heap x n' hf hin

end NodeSetForward

/-- Backward-analysis worklists, whose `pick` selects the smallest node. -/
structure NodeSetBackward where
  heap : PHeap.t

namespace NodeSetBackward

def empty : NodeSetBackward := ⟨PHeap.empty⟩

def add (n : Pos) (s : NodeSetBackward) : NodeSetBackward :=
  ⟨PHeap.insert n s.heap⟩

def pick (s : NodeSetBackward) : Option (Pos × NodeSetBackward) :=
  match PHeap.findMin s.heap with
  | some n => some (n, ⟨PHeap.deleteMin s.heap⟩)
  | none => none

def allNodes {A : Type} (code : PTree.t A) : NodeSetBackward :=
  ⟨heapAllNodes code⟩

def In (n : Pos) (s : NodeSetBackward) : Prop := PHeap.In n s.heap

/-- The exact `NODE_SET` specification for CompCert's backward worklist. -/
instance instNodeSetBackward : NodeSet NodeSetBackward where
  empty := empty
  add := add
  pick := pick
  allNodes := allNodes
  In := In
  empty_spec := by
    intro n
    exact PHeap.In_empty n
  add_spec := by
    intro n n' s
    change PHeap.In n' (PHeap.insert n s.heap) ↔
      n = n' ∨ PHeap.In n' s.heap
    rw [PHeap.In_insert]
    constructor
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
  pick_none := by
    intro s n hp
    unfold pick at hp
    cases hf : PHeap.findMin s.heap with
    | none => exact PHeap.findMin_empty s.heap n hf
    | some x => simp [hf] at hp
  pick_some := by
    intro s n s' hp n'
    unfold pick at hp
    cases hf : PHeap.findMin s.heap with
    | none => simp [hf] at hp
    | some x =>
      simp only [hf, Option.some.injEq, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩
      change PHeap.In n' s.heap ↔
        x = n' ∨ PHeap.In n' (PHeap.deleteMin s.heap)
      rw [PHeap.In_deleteMin s.heap x n' hf]
      constructor
      · intro h
        rcases h with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
      · intro h
        rcases h with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
  all_nodes_spec := by
    intro A code n instr hget
    exact heapAllNodes_spec code n instr hget

/-- `pick` really chooses a least member, not merely an arbitrary one. -/
theorem pick_smallest {s : NodeSetBackward} {n : Pos} {s' : NodeSetBackward}
    (hp : pick s = some (n, s')) {n' : Pos} (hin : In n' s) :
    n = n' ∨ Pos.lt n n' := by
  unfold pick at hp
  cases hf : PHeap.findMin s.heap with
  | none => simp [hf] at hp
  | some x =>
    simp only [hf, Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact PHeap.findMin_min s.heap x n' hf hin

end NodeSetBackward

end LCC
