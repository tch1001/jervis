/-
  LCC — Lean C Compiler
  Port of CompCert `lib/Postorder.v`.

  Postorder numbering of a directed graph represented by a `PTree` of
  successor lists.  The traversal removes discovered (white) nodes from the
  graph, maintains an explicit DFS stack, and numbers nodes as they turn
  black.  Its executable transition and well-founded iterator are exact
  counterparts of CompCert's implementation.
-/
import LCC.Lib.Iteration
import LCC.Lib.Maps

namespace LCC
namespace Postorder

/-- `Postorder.node`. -/
abbrev Node := Pos

/-- `Postorder.graph`. -/
abbrev Graph := PTree.t (List Node)

/-- Increasing order on positive nodes, used only as a deterministic DFS
    heuristic. -/
def nodeLe (x y : Node) : Bool := decide (x.toNat ≤ y.toNat)

/-- CompCert's `Sort.sort`. -/
def sort (nodes : List Node) : List Node := nodes.mergeSort nodeLe

/-- `Postorder.In_sort`. -/
@[simp] theorem mem_sort (x : Node) (nodes : List Node) :
    x ∈ sort nodes ↔ x ∈ nodes := by
  exact List.mem_mergeSort

/-- `Postorder.state`. -/
structure State where
  graph : Graph
  work : List (Node × List Node)
  numbering : PTree.t Pos
  next : Pos
  deriving Repr, DecidableEq

private def numberState (s : State) (x : Node)
    (rest : List (Node × List Node)) : State :=
  { graph := s.graph
    work := rest
    numbering := PTree.set x s.next s.numbering
    next := s.next.succ }

private def skipState (s : State) (x : Node) (successorsX : List Node)
    (rest : List (Node × List Node)) : State :=
  { graph := s.graph
    work := (x, successorsX) :: rest
    numbering := s.numbering
    next := s.next }

private def discoverState (s : State) (x y : Node)
    (successorsX successorsY : List Node)
    (rest : List (Node × List Node)) : State :=
  { graph := PTree.remove y s.graph
    work := (y, sort successorsY) :: (x, successorsX) :: rest
    numbering := s.numbering
    next := s.next }

/-- `Postorder.init_state`. -/
def initState (g : Graph) (root : Node) : State :=
  match PTree.get root g with
  | some successors =>
      { graph := PTree.remove root g
        work := [(root, sort successors)]
        numbering := PTree.empty Pos
        next := .xH }
  | none =>
      { graph := g
        work := []
        numbering := PTree.empty Pos
        next := .xH }

/-- `Postorder.transition`. -/
def transition (s : State) : PTree.t Pos ⊕ State :=
  match s.work with
  | [] => .inl s.numbering
  | (x, []) :: rest => .inr (numberState s x rest)
  | (x, y :: successorsX) :: rest =>
      match PTree.get y s.graph with
      | none => .inr (skipState s x successorsX rest)
      | some successorsY => .inr (discoverState s x y successorsX successorsY rest)

/-- `Postorder.invariant`. -/
structure Invariant (initial : Graph) (root : Node) (s : State) : Prop where
  subset : ∀ x successors, PTree.get x s.graph = some successors →
    PTree.get x initial = some successors
  rootAbsent : PTree.get root s.graph = none
  belowNext : ∀ x n, PTree.get x s.numbering = some n → n.toNat < s.next.toNat
  injective : ∀ x₁ x₂ n, PTree.get x₁ s.numbering = some n →
    PTree.get x₂ s.numbering = some n → x₁ = x₂
  remainingUnnumbered : ∀ x successors, PTree.get x s.graph = some successors →
    PTree.get x s.numbering = none
  blackNoWhite : ∀ x successors n y,
    PTree.get x initial = some successors →
    PTree.get x s.numbering = some n → y ∈ successors →
    PTree.get y s.graph = none
  workWellformed : ∀ x pending, (x, pending) ∈ s.work →
    PTree.get x s.graph = none ∧
      ∃ all, PTree.get x initial = some all ∧
        ∀ y, y ∈ all → y ∉ pending → PTree.get y s.graph = none
  greyOnWork : ∀ x, PTree.get x initial ≠ none →
    PTree.get x s.graph = none → PTree.get x s.numbering = none →
    ∃ pending, (x, pending) ∈ s.work

/-- `Postorder.postcondition`. -/
structure Postcondition (initial : Graph) (root : Node)
    (numbering : PTree.t Pos) : Prop where
  injective : ∀ x₁ x₂ n, PTree.get x₁ numbering = some n →
    PTree.get x₂ numbering = some n → x₁ = x₂
  rootNumbered : PTree.get root initial ≠ none →
    PTree.get root numbering ≠ none
  successorsNumbered : ∀ x successors y,
    PTree.get x initial = some successors → PTree.get x numbering ≠ none →
    y ∈ successors → PTree.get y initial ≠ none →
    PTree.get y numbering ≠ none

/-- `Postorder.initial_state_spec`. -/
theorem initialState_spec (initial : Graph) (root : Node) :
    Invariant initial root (initState initial root) := by
  unfold initState
  cases hroot : PTree.get root initial with
  | none =>
      refine ⟨?_, hroot, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact fun _ _ h => h
      · intro x n h
        simp at h
      · intro x₁ x₂ n h
        simp at h
      · intro x successors _
        exact PTree.gempty Pos x
      · intro x successors n y _ h
        simp at h
      · intro x pending h
        simp at h
      · intro x hpresent habsent _
        exact (hpresent habsent).elim
  | some rootSuccessors =>
      refine ⟨?_, PTree.grs root initial, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x successors hx
        rw [PTree.grspec] at hx
        by_cases heq : x = root
        · simp [heq] at hx
        · simpa [heq] using hx
      · intro x n h
        simp at h
      · intro x₁ x₂ n h
        simp at h
      · intro x successors _
        exact PTree.gempty Pos x
      · intro x successors n y _ h
        simp at h
      · intro x pending hmem
        simp only [List.mem_singleton] at hmem
        cases hmem
        refine ⟨PTree.grs root initial, rootSuccessors, hroot, ?_⟩
        intro y hy hnot
        exact (hnot ((mem_sort y rootSuccessors).2 hy)).elim
      · intro x hpresent habsent _
        by_cases heq : x = root
        · subst x
          exact ⟨sort rootSuccessors, by simp⟩
        · have hsame := PTree.gro x root initial heq
          rw [hsame] at habsent
          exact (hpresent habsent).elim
private theorem finish_postcondition {initial : Graph} {root : Node} {s : State}
    (hinv : Invariant initial root s) (hwork : s.work = []) :
    Postcondition initial root s.numbering := by
  refine ⟨hinv.injective, ?_, ?_⟩
  · intro hpresent habsent
    obtain ⟨pending, hmem⟩ :=
      hinv.greyOnWork root hpresent hinv.rootAbsent habsent
    rw [hwork] at hmem
    simp at hmem
  · intro x successors y hgraph hxNumbered hy hyPresent hyAbsent
    cases hx : PTree.get x s.numbering with
    | none => exact (hxNumbered hx).elim
    | some n =>
        have hyWhite := hinv.blackNoWhite x successors n y hgraph hx hy
        obtain ⟨pending, hmem⟩ := hinv.greyOnWork y hyPresent hyWhite hyAbsent
        rw [hwork] at hmem
        simp at hmem

private theorem number_preserves {initial : Graph} {root : Node} {s : State}
    (hinv : Invariant initial root s) (x : Node)
    (rest : List (Node × List Node))
    (hwork : s.work = (x, []) :: rest) :
    Invariant initial root (numberState s x rest) := by
  refine ⟨hinv.subset, hinv.rootAbsent, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro key n hget
    simp only [numberState] at hget ⊢
    rw [PTree.gsspec] at hget
    by_cases heq : key = x
    · simp [heq] at hget
      cases hget
      rw [Pos.toNat_succ]
      omega
    · simp [heq] at hget
      have := hinv.belowNext key n hget
      rw [Pos.toNat_succ]
      omega
  · intro key₁ key₂ n hget₁ hget₂
    simp only [numberState] at hget₁ hget₂
    rw [PTree.gsspec] at hget₁ hget₂
    by_cases heq₁ : key₁ = x
    · subst key₁
      simp at hget₁
      cases hget₁
      by_cases heq₂ : key₂ = x
      · exact heq₂.symm
      · simp [heq₂] at hget₂
        have := hinv.belowNext key₂ s.next hget₂
        omega
    · simp [heq₁] at hget₁
      by_cases heq₂ : key₂ = x
      · subst key₂
        simp at hget₂
        cases hget₂
        have := hinv.belowNext key₁ s.next hget₁
        omega
      · simp [heq₂] at hget₂
        exact hinv.injective key₁ key₂ n hget₁ hget₂
  · intro key successors hgraph
    simp only [numberState] at hgraph ⊢
    rw [PTree.gsspec]
    by_cases heq : key = x
    · subst key
      obtain ⟨habsent, _⟩ := hinv.workWellformed x [] (by simp [hwork])
      rw [hgraph] at habsent
      contradiction
    · simp [heq]
      exact hinv.remainingUnnumbered key successors hgraph
  · intro key successors n y hinitial hnumbered hy
    simp only [numberState] at hnumbered ⊢
    rw [PTree.gsspec] at hnumbered
    by_cases heq : key = x
    · subst key
      simp at hnumbered
      cases hnumbered
      obtain ⟨_, all, hxInitial, hprocessed⟩ :=
        hinv.workWellformed x [] (by simp [hwork])
      have hall : all = successors := by
        rw [hinitial] at hxInitial
        exact Option.some.inj hxInitial.symm
      subst all
      exact hprocessed y hy (by simp)
    · simp [heq] at hnumbered
      exact hinv.blackNoWhite key successors n y hinitial hnumbered hy
  · intro key pending hmem
    simp only [numberState] at hmem ⊢
    apply hinv.workWellformed key pending
    rw [hwork]
    simp only [List.mem_cons]
    exact Or.inr hmem
  · intro key hpresent habsent hnumbered
    simp only [numberState] at hnumbered ⊢
    have hne : key ≠ x := by
      intro heq
      subst key
      rw [PTree.gss] at hnumbered
      contradiction
    rw [PTree.gso key x s.next s.numbering hne] at hnumbered
    obtain ⟨pending, hmem⟩ := hinv.greyOnWork key hpresent habsent hnumbered
    rw [hwork] at hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with hhead | hrest
    · exact (hne (congrArg Prod.fst hhead)).elim
    · exact ⟨pending, hrest⟩

private theorem skip_preserves {initial : Graph} {root : Node} {s : State}
    (hinv : Invariant initial root s) (x y : Node) (successorsX : List Node)
    (rest : List (Node × List Node))
    (hwork : s.work = (x, y :: successorsX) :: rest)
    (hyAbsent : PTree.get y s.graph = none) :
    Invariant initial root (skipState s x successorsX rest) := by
  refine ⟨hinv.subset, hinv.rootAbsent, hinv.belowNext, hinv.injective,
    hinv.remainingUnnumbered, hinv.blackNoWhite, ?_, ?_⟩
  · intro key pending hmem
    simp only [skipState] at hmem ⊢
    simp only [List.mem_cons] at hmem
    rcases hmem with hhead | hrest
    · cases hhead
      obtain ⟨hxAbsent, all, hxInitial, hprocessed⟩ :=
        hinv.workWellformed x (y :: successorsX) (by simp [hwork])
      refine ⟨hxAbsent, all, hxInitial, ?_⟩
      intro z hz hnot
      by_cases heq : z = y
      · simpa [heq] using hyAbsent
      · apply hprocessed z hz
        simp only [List.mem_cons]
        intro hmem
        rcases hmem with hzy | htail
        · exact heq hzy
        · exact hnot htail
    · apply hinv.workWellformed key pending
      rw [hwork]
      simp only [List.mem_cons]
      exact Or.inr hrest
  · intro key hpresent habsent hnumbered
    obtain ⟨pending, hmem⟩ := hinv.greyOnWork key hpresent habsent hnumbered
    rw [hwork] at hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with hhead | hrest
    · have hkey : key = x := congrArg Prod.fst hhead
      subst key
      exact ⟨successorsX, by simp [skipState]⟩
    · exact ⟨pending, by simp [skipState, hrest]⟩

private theorem discover_preserves {initial : Graph} {root : Node} {s : State}
    (hinv : Invariant initial root s) (x y : Node)
    (successorsX successorsY : List Node) (rest : List (Node × List Node))
    (hwork : s.work = (x, y :: successorsX) :: rest)
    (hyPresent : PTree.get y s.graph = some successorsY) :
    Invariant initial root (discoverState s x y successorsX successorsY rest) := by
  refine ⟨?_, ?_, hinv.belowNext, hinv.injective, ?_, ?_, ?_, ?_⟩
  · intro key successors hget
    simp only [discoverState] at hget
    rw [PTree.grspec] at hget
    by_cases heq : key = y
    · simp [heq] at hget
    · exact hinv.subset key successors (by simpa [heq] using hget)
  · simp only [discoverState]
    rw [PTree.grspec]
    by_cases heq : root = y
    · simp [heq]
    · simpa [heq] using hinv.rootAbsent
  · intro key successors hget
    simp only [discoverState] at hget ⊢
    rw [PTree.grspec] at hget
    by_cases heq : key = y
    · simp [heq] at hget
    · apply hinv.remainingUnnumbered key successors
      simpa [heq] using hget
  · intro key successors n z hinitial hnumbered hz
    simp only [discoverState]
    rw [PTree.grspec]
    by_cases heq : z = y
    · simp [heq]
    · simp [heq]
      exact hinv.blackNoWhite key successors n z hinitial hnumbered hz
  · intro key pending hmem
    simp only [discoverState] at hmem ⊢
    simp only [List.mem_cons] at hmem
    rcases hmem with hnew | hmem
    · cases hnew
      refine ⟨PTree.grs y s.graph, successorsY, hinv.subset y successorsY hyPresent, ?_⟩
      intro z hz hnot
      exact (hnot ((mem_sort z successorsY).2 hz)).elim
    · rcases hmem with hupdated | hrest
      · cases hupdated
        obtain ⟨hxAbsent, all, hxInitial, hprocessed⟩ :=
          hinv.workWellformed x (y :: successorsX) (by simp [hwork])
        have hxy : x ≠ y := by
          intro heq
          subst x
          rw [hyPresent] at hxAbsent
          contradiction
        refine ⟨by simpa [PTree.gro x y s.graph hxy] using hxAbsent,
          all, hxInitial, ?_⟩
        intro z hz hnot
        by_cases heq : z = y
        · subst z
          exact PTree.grs y s.graph
        · rw [PTree.gro z y s.graph heq]
          apply hprocessed z hz
          simp only [List.mem_cons]
          intro hmem
          rcases hmem with hzy | htail
          · exact heq hzy
          · exact hnot htail
      · obtain ⟨hkeyAbsent, all, hkeyInitial, hprocessed⟩ :=
          hinv.workWellformed key pending (by
            rw [hwork]
            simp only [List.mem_cons]
            exact Or.inr hrest)
        refine ⟨?_, all, hkeyInitial, ?_⟩
        · rw [PTree.grspec]
          by_cases heq : key = y
          · simp [heq]
          · simpa [heq] using hkeyAbsent
        · intro z hz hnot
          rw [PTree.grspec]
          by_cases heq : z = y
          · simp [heq]
          · simpa [heq] using hprocessed z hz hnot
  · intro key hpresent habsent hnumbered
    simp only [discoverState] at habsent hnumbered ⊢
    by_cases heq : key = y
    · subst key
      exact ⟨sort successorsY, by simp⟩
    · have holdAbsent : PTree.get key s.graph = none := by
        rw [PTree.gro key y s.graph heq] at habsent
        exact habsent
      obtain ⟨pending, hmem⟩ :=
        hinv.greyOnWork key hpresent holdAbsent hnumbered
      rw [hwork] at hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with hhead | hrest
      · have hkey : key = x := congrArg Prod.fst hhead
        subst key
        exact ⟨successorsX, by simp⟩
      · exact ⟨pending, by simp [hrest]⟩

/-- `Postorder.transition_spec`. -/
theorem transition_spec {initial : Graph} {root : Node} (s : State)
    (hinv : Invariant initial root s) :
    match transition s with
    | .inl numbering => Postcondition initial root numbering
    | .inr s' => Invariant initial root s' := by
  unfold transition
  cases hwork : s.work with
  | nil => exact finish_postcondition hinv hwork
  | cons entry rest =>
      obtain ⟨x, successors⟩ := entry
      cases successors with
      | nil => exact number_preserves hinv x rest hwork
      | cons y successorsX =>
          cases hget : PTree.get y s.graph with
          | none =>
              simpa [hget] using skip_preserves hinv x y successorsX rest hwork hget
          | some successorsY =>
              simpa [hget] using
                discover_preserves hinv x y successorsX successorsY rest hwork hget

private def graphSize (g : Graph) : Nat := (PTree.elements g).length

/-- `Postorder.size_worklist`. -/
def workSize : List (Node × List Node) → Nat
  | [] => 0
  | (_, successors) :: rest => successors.length + 1 + workSize rest

private def stateMeasure (s : State) : Nat × Nat :=
  (graphSize s.graph, workSize s.work)

/-- `Postorder.lt_state`. -/
def LtState (s₁ s₂ : State) : Prop :=
  Prod.Lex (fun x y : Nat => x < y) (fun x y : Nat => x < y)
    (stateMeasure s₁) (stateMeasure s₂)

/-- `Postorder.lt_state_wf`. -/
theorem ltState_wf : WellFounded LtState := by
  exact InvImage.wf stateMeasure (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

private theorem graphSize_remove_lt (g : Graph) (x : Node) (successors : List Node)
    (hget : PTree.get x g = some successors) :
    graphSize (PTree.remove x g) < graphSize g := by
  obtain ⟨before, after, hall, hremove⟩ :=
    PTree.elements_remove x successors g hget
  simp only [graphSize, hall, hremove, List.length_append, List.length_cons]
  omega

/-- `Postorder.transition_decreases`. -/
theorem transition_decreases (s s' : State)
    (hstep : transition s = .inr s') : LtState s' s := by
  unfold transition at hstep
  cases hwork : s.work with
  | nil => simp [hwork] at hstep
  | cons entry rest =>
      obtain ⟨x, successors⟩ := entry
      cases successors with
      | nil =>
          simp only [hwork] at hstep
          cases hstep
          apply Prod.Lex.right
          rw [hwork]
          simp [numberState, workSize]
      | cons y successorsX =>
          cases hget : PTree.get y s.graph with
          | none =>
              simp only [hwork, hget] at hstep
              cases hstep
              apply Prod.Lex.right
              rw [hwork]
              simp [skipState, workSize]
          | some successorsY =>
              simp only [hwork, hget] at hstep
              cases hstep
              apply Prod.Lex.left
              exact graphSize_remove_lt s.graph y successorsY hget

/-- `Postorder.postorder`. -/
def postorder (g : Graph) (root : Node) : PTree.t Pos :=
  WfIter.iterate transition LtState ltState_wf transition_decreases
    (initState g root)

/-- `Postorder.reachable`. -/
inductive Reachable (g : Graph) (root : Node) : Node → Prop where
  | root : Reachable g root root
  | successor {x : Node} {successors : List Node} {y : Node} :
      Reachable g root x → PTree.get x g = some successors →
      y ∈ successors → Reachable g root y

/-- `Postorder.postorder_correct`. -/
theorem postorder_correct (g : Graph) (root : Node) :
    let numbering := postorder g root
    (∀ x₁ x₂ n, PTree.get x₁ numbering = some n →
      PTree.get x₂ numbering = some n → x₁ = x₂) ∧
    ∀ x, Reachable g root x → PTree.get x g ≠ none →
      PTree.get x numbering ≠ none := by
  have hpost : Postcondition g root (postorder g root) := by
    apply WfIter.iterate_prop transition LtState ltState_wf transition_decreases
      (Invariant g root) (Postcondition g root)
      (fun s hs => by
        have h := transition_spec (initial := g) (root := root) s hs
        cases ht : transition s with
        | inl numbering =>
            rw [ht] at h
            exact h
        | inr s' =>
            rw [ht] at h
            exact h)
    exact initialState_spec g root
  refine ⟨hpost.injective, ?_⟩
  intro x hreach
  induction hreach with
  | root => exact hpost.rootNumbered
  | @successor x successors y hreach hgraph hy ih =>
      intro hyPresent
      apply hpost.successorsNumbered x successors y hgraph
        (ih (by rw [hgraph]; simp)) hy hyPresent

end Postorder
end LCC
