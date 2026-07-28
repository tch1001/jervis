/-
  LCC — Lean C Compiler
  Port of CompCert `common/Unityping.v` — a solver for sets of
  unification constraints of the kinds `T(x) = base-type` or
  `T(x) = T(y)`, where the unknowns are the types `T(x)` of every
  identifier `x`. Used by RTLtyping.

  Coq's `Module Type TYPE_ALGEBRA` (a type `t` with decidable equality
  `eq` and an element `default`) is rendered as a section over
  `{T : Type} [DecidableEq T] [Inhabited T]`, with `Inhabited.default`
  playing the role of `T.default`; the functor `UniSolver(T)` becomes
  the namespace `UniSolver`.

  Coq's `Function solve_constraints ... {measure weight_typenv e}`
  becomes a Lean well-founded definition (`termination_by
  weight_typenv e`), and uses of Coq's `functional induction` become
  `fun_induction`.
-/
import LCC.Lib.Coqlib
import LCC.Lib.Maps
import LCC.Common.Errors

namespace LCC

namespace UniSolver

/-- `Unityping.UniSolver.constraint`: a pair `(x, y)` of variables whose
    types must be equal. -/
abbrev Constraint : Type := Pos × Pos

/-- `Unityping.UniSolver.typenv`: the current set of constraints.
    `te_typ` maps variables to types; `te_equ` lists the remaining
    equality constraints. -/
structure Typenv (T : Type) where
  te_typ : PTree.t T
  te_equ : List Constraint

variable {T : Type} [DecidableEq T]

/-- `UniSolver.initial`. -/
def initial : Typenv T := ⟨PTree.empty T, []⟩

/-- `UniSolver.set`: add the constraint `T(x) = ty`. -/
def set (e : Typenv T) (x : Pos) (ty : T) : Res (Typenv T) :=
  match PTree.get x e.te_typ with
  | none => .ok ⟨PTree.set x ty e.te_typ, e.te_equ⟩
  | some ty' =>
      if ty = ty' then .ok e
      else .error [.MSG "bad definition/use of variable ", .POS x]

/-- `UniSolver.set_list`. -/
def set_list : Typenv T → List Pos → List T → Res (Typenv T)
  | e, [], [] => .ok e
  | e, r1 :: rs, ty1 :: tys => do
      let e1 ← set e r1 ty1
      set_list e1 rs tys
  | _, _, _ => .error (msg "arity mismatch")

/-- `UniSolver.move`: add the constraint `T(r1) = T(r2)`. The boolean
    result is `true` if the types of `r1` or `r2` could be made more
    precise; otherwise `te_typ` does not change and `false` is
    returned. -/
def move (e : Typenv T) (r1 r2 : Pos) : Res (Bool × Typenv T) :=
  if r1 = r2 then .ok (false, e) else
  match PTree.get r1 e.te_typ, PTree.get r2 e.te_typ with
  | none, none => .ok (false, ⟨e.te_typ, (r1, r2) :: e.te_equ⟩)
  | some ty1, none => .ok (true, ⟨PTree.set r2 ty1 e.te_typ, e.te_equ⟩)
  | none, some ty2 => .ok (true, ⟨PTree.set r1 ty2 e.te_typ, e.te_equ⟩)
  | some ty1, some ty2 =>
      if ty1 = ty2 then .ok (false, e)
      else .error [.MSG "ill-typed move from ", .POS r1, .MSG " to ", .POS r2]

/-- `UniSolver.solve_rec`: process a list of equality constraints. -/
def solve_rec : Typenv T → Bool → List Constraint → Res (Typenv T × Bool)
  | e, changed, [] => .ok (e, changed)
  | e, changed, (r1, r2) :: q' => do
      let (changed1, e1) ← move e r1 r2
      solve_rec e1 (changed || changed1) q'

/-! ### Measuring the state -/

/-- `UniSolver.move_shape`. -/
theorem move_shape {e : Typenv T} {r1 r2 : Pos} {changed : Bool}
    {e' : Typenv T} (h : move e r1 r2 = .ok (changed, e')) :
    (e'.te_equ = e.te_equ ∨ e'.te_equ = (r1, r2) :: e.te_equ) ∧
    (changed = true → e'.te_equ = e.te_equ) := by
  unfold move at h
  by_cases hr : r1 = r2
  · rw [if_pos hr] at h
    injection h with h; injection h with h1 h2; subst h1; subst h2
    exact ⟨.inl rfl, fun _ => rfl⟩
  · rw [if_neg hr] at h
    cases h1 : PTree.get r1 e.te_typ <;> cases h2 : PTree.get r2 e.te_typ <;>
      simp only [h1, h2] at h
    · injection h with h; injection h with hc he; subst hc; subst he
      exact ⟨.inr rfl, fun hc => nomatch hc⟩
    · injection h with h; injection h with hc he; subst hc; subst he
      exact ⟨.inl rfl, fun _ => rfl⟩
    · injection h with h; injection h with hc he; subst hc; subst he
      exact ⟨.inl rfl, fun _ => rfl⟩
    · rename_i ty1 ty2
      by_cases hty : ty1 = ty2
      · rw [if_pos hty] at h
        injection h with h; injection h with hc he; subst hc; subst he
        exact ⟨.inl rfl, fun hc => nomatch hc⟩
      · rw [if_neg hty] at h
        exact absurd h (by simp)

/-- `UniSolver.length_move`. -/
theorem length_move {e : Typenv T} {r1 r2 : Pos} {changed : Bool}
    {e' : Typenv T} (h : move e r1 r2 = .ok (changed, e')) :
    e'.te_equ.length + (if changed then 1 else 0) ≤ e.te_equ.length + 1 := by
  unfold move at h
  by_cases hr : r1 = r2
  · rw [if_pos hr] at h
    injection h with h; injection h with hc he; subst hc; subst he
    simp
  · rw [if_neg hr] at h
    cases h1 : PTree.get r1 e.te_typ <;> cases h2 : PTree.get r2 e.te_typ <;>
      simp only [h1, h2] at h
    · injection h with h; injection h with hc he; subst hc; subst he
      simp
    · injection h with h; injection h with hc he; subst hc; subst he
      simp
    · injection h with h; injection h with hc he; subst hc; subst he
      simp
    · rename_i ty1 ty2
      by_cases hty : ty1 = ty2
      · rw [if_pos hty] at h
        injection h with h; injection h with hc he; subst hc; subst he
        simp
      · rw [if_neg hty] at h
        exact absurd h (by simp)

/-- `UniSolver.length_solve_rec`. -/
theorem length_solve_rec :
    ∀ (q : List Constraint) (e : Typenv T) (ch : Bool) (e' : Typenv T)
      (ch' : Bool),
    solve_rec e ch q = .ok (e', ch') →
    e'.te_equ.length + (if ch' && !ch then 1 else 0) ≤
      e.te_equ.length + q.length := by
  intro q
  induction q with
  | nil =>
    intro e ch e' ch' h
    simp only [solve_rec] at h
    injection h with h; injection h with h1 h2; subst h1; subst h2
    cases ch <;> simp
  | cons c q' ih =>
    obtain ⟨r1, r2⟩ := c
    intro e ch e' ch' h
    simp only [solve_rec] at h
    obtain ⟨⟨ch0, e0⟩, hmv, hrec⟩ := Res.bind_inversion h
    have A := ih e0 (ch || ch0) e' ch' hrec
    have B := length_move hmv
    simp only [List.length_cons]
    cases ch <;> cases ch0 <;> cases ch' <;>
      simp only [Bool.or_self, Bool.or_true, Bool.or_false, Bool.true_or,
        Bool.false_or, Bool.not_true, Bool.not_false, Bool.and_true,
        Bool.and_false, Bool.true_and, Bool.false_and, reduceIte] at A B ⊢ <;>
      omega

/-- `UniSolver.weight_typenv`. -/
def weight_typenv (e : Typenv T) : Nat := e.te_equ.length

/-! ### Iterative solving of the remaining constraints -/

/-- `UniSolver.solve_constraints` (Coq `Function ... {measure
    weight_typenv e}`): iterate `solve_rec` until a fixpoint is
    reached. -/
def solve_constraints (e : Typenv T) : Res (Typenv T) :=
  match h : solve_rec ⟨e.te_typ, []⟩ false e.te_equ with
  | .ok (_, false) => .ok e      -- no more changes, fixpoint reached
  | .ok (e', true) => solve_constraints e'  -- one more iteration
  | .error m => .error m
termination_by weight_typenv e
decreasing_by
  have A := length_solve_rec e.te_equ ⟨e.te_typ, []⟩ false e' true h
  simp only [List.length_nil, Bool.not_false, Bool.and_true, if_true] at A
  simp only [weight_typenv]
  omega

/-- `UniSolver.typassign`. -/
abbrev Typassign (T : Type) := Pos → T

/-- `UniSolver.makeassign`. -/
def makeassign [Inhabited T] (e : Typenv T) : Typassign T := fun x =>
  match PTree.get x e.te_typ with
  | some ty => ty
  | none => default

/-- `UniSolver.solve`. -/
def solve [Inhabited T] (e : Typenv T) : Res (Typassign T) := do
  let e' ← solve_constraints e
  .ok (makeassign e')

/-! ### What it means to be a solution -/

/-- `UniSolver.satisf`. -/
def satisf (te : Typassign T) (e : Typenv T) : Prop :=
  (∀ x ty, PTree.get x e.te_typ = some ty → te x = ty) ∧
  (∀ x y, (x, y) ∈ e.te_equ → te x = te y)

/-- `UniSolver.satisf_initial`. -/
theorem satisf_initial (te : Typassign T) : satisf te (initial (T := T)) := by
  refine ⟨fun x ty h => ?_, fun x y h => ?_⟩
  · simp [initial] at h
  · simp [initial] at h

/-! ### Soundness proof -/

/-- `UniSolver.set_incr`. -/
theorem set_incr {te : Typassign T} {x : Pos} {ty : T} {e e' : Typenv T}
    (h : set e x ty = .ok e') (hs : satisf te e') : satisf te e := by
  unfold set at h
  cases hx : PTree.get x e.te_typ with
  | some ty' =>
    simp only [hx] at h
    by_cases hty : ty = ty'
    · rw [if_pos hty] at h
      injection h with h; subst h
      exact hs
    · rw [if_neg hty] at h
      exact absurd h (by simp)
  | none =>
    simp only [hx] at h
    injection h with h; subst h
    obtain ⟨A, B⟩ := hs
    refine ⟨fun y ty0 hy => ?_, B⟩
    apply A
    show PTree.get y (PTree.set x ty e.te_typ) = some ty0
    have hyx : y ≠ x := by
      intro hc; subst hc
      rw [hy] at hx
      simp at hx
    rw [PTree.gso y x ty e.te_typ hyx]
    exact hy

/-- `UniSolver.set_sound`. -/
theorem set_sound {te : Typassign T} {x : Pos} {ty : T} {e e' : Typenv T}
    (h : set e x ty = .ok e') (hs : satisf te e') : te x = ty := by
  obtain ⟨P, _⟩ := hs
  unfold set at h
  cases hx : PTree.get x e.te_typ with
  | some ty' =>
    simp only [hx] at h
    by_cases hty : ty = ty'
    · rw [if_pos hty] at h
      injection h with h; subst h
      rw [P x ty' hx]
      exact hty.symm
    · rw [if_neg hty] at h
      exact absurd h (by simp)
  | none =>
    simp only [hx] at h
    injection h with h; subst h
    exact P x ty (PTree.gss x ty e.te_typ)

/-- `UniSolver.set_list_incr`. -/
theorem set_list_incr {te : Typassign T} :
    ∀ (xl : List Pos) (tyl : List T) {e e' : Typenv T},
    set_list e xl tyl = .ok e' → satisf te e' → satisf te e := by
  intro xl
  induction xl with
  | nil =>
    intro tyl e e' h hs
    cases tyl with
    | nil =>
      simp only [set_list] at h
      injection h with h; subst h
      exact hs
    | cons ty tys => simp [set_list] at h
  | cons r rs ih =>
    intro tyl e e' h hs
    cases tyl with
    | nil => simp [set_list] at h
    | cons ty tys =>
      simp only [set_list] at h
      obtain ⟨e1, hset, hrest⟩ := Res.bind_inversion h
      exact set_incr hset (ih tys hrest hs)

/-- `UniSolver.set_list_sound`. -/
theorem set_list_sound {te : Typassign T} :
    ∀ (xl : List Pos) (tyl : List T) {e e' : Typenv T},
    set_list e xl tyl = .ok e' → satisf te e' → xl.map te = tyl := by
  intro xl
  induction xl with
  | nil =>
    intro tyl e e' h _
    cases tyl with
    | nil => rfl
    | cons ty tys => simp [set_list] at h
  | cons r rs ih =>
    intro tyl e e' h hs
    cases tyl with
    | nil => simp [set_list] at h
    | cons ty tys =>
      simp only [set_list] at h
      obtain ⟨e1, hset, hrest⟩ := Res.bind_inversion h
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨set_sound hset (set_list_incr rs tys hrest hs), ih tys hrest hs⟩

/-- `UniSolver.move_incr`. -/
theorem move_incr {te : Typassign T} {e : Typenv T} {r1 r2 : Pos}
    {e' : Typenv T} {changed : Bool}
    (h : move e r1 r2 = .ok (changed, e')) (hs : satisf te e') :
    satisf te e := by
  unfold move at h
  by_cases hr : r1 = r2
  · rw [if_pos hr] at h
    injection h with h; injection h with hc he; subst hc; subst he
    exact hs
  · rw [if_neg hr] at h
    obtain ⟨P, Q⟩ := hs
    cases h1 : PTree.get r1 e.te_typ with
    | none =>
      cases h2 : PTree.get r2 e.te_typ with
      | none =>
        simp only [h1, h2] at h
        injection h with h; injection h with hc he; subst hc; subst he
        exact ⟨P, fun x y hin => Q x y (List.mem_cons_of_mem _ hin)⟩
      | some ty2 =>
        simp only [h1, h2] at h
        injection h with h; injection h with hc he; subst hc; subst he
        refine ⟨fun x ty hx => ?_, Q⟩
        apply P
        show PTree.get x (PTree.set r1 ty2 e.te_typ) = some ty
        have hx1 : x ≠ r1 := by
          intro hc; subst hc
          rw [hx] at h1
          simp at h1
        rw [PTree.gso x r1 ty2 e.te_typ hx1]
        exact hx
    | some ty1 =>
      cases h2 : PTree.get r2 e.te_typ with
      | none =>
        simp only [h1, h2] at h
        injection h with h; injection h with hc he; subst hc; subst he
        refine ⟨fun x ty hx => ?_, Q⟩
        apply P
        show PTree.get x (PTree.set r2 ty1 e.te_typ) = some ty
        have hx2 : x ≠ r2 := by
          intro hc; subst hc
          rw [hx] at h2
          simp at h2
        rw [PTree.gso x r2 ty1 e.te_typ hx2]
        exact hx
      | some ty2 =>
        simp only [h1, h2] at h
        by_cases hty : ty1 = ty2
        · rw [if_pos hty] at h
          injection h with h; injection h with hc he; subst hc; subst he
          exact ⟨P, Q⟩
        · rw [if_neg hty] at h
          exact absurd h (by simp)

/-- `UniSolver.move_sound`. -/
theorem move_sound {te : Typassign T} {e : Typenv T} {r1 r2 : Pos}
    {e' : Typenv T} {changed : Bool}
    (h : move e r1 r2 = .ok (changed, e')) (hs : satisf te e') :
    te r1 = te r2 := by
  obtain ⟨P, Q⟩ := hs
  unfold move at h
  by_cases hr : r1 = r2
  · rw [hr]
  · rw [if_neg hr] at h
    cases h1 : PTree.get r1 e.te_typ with
    | none =>
      cases h2 : PTree.get r2 e.te_typ with
      | none =>
        simp only [h1, h2] at h
        injection h with h; injection h with hc he; subst hc; subst he
        exact Q r1 r2 (List.mem_cons_self ..)
      | some ty2 =>
        simp only [h1, h2] at h
        injection h with h; injection h with hc he; subst hc; subst he
        rw [P r1 ty2 (PTree.gss r1 ty2 e.te_typ),
            P r2 ty2 (by rw [PTree.gso r2 r1 ty2 e.te_typ (fun hc => hr hc.symm)]; exact h2)]
    | some ty1 =>
      cases h2 : PTree.get r2 e.te_typ with
      | none =>
        simp only [h1, h2] at h
        injection h with h; injection h with hc he; subst hc; subst he
        rw [P r1 ty1 (by rw [PTree.gso r1 r2 ty1 e.te_typ hr]; exact h1),
            P r2 ty1 (PTree.gss r2 ty1 e.te_typ)]
      | some ty2 =>
        simp only [h1, h2] at h
        by_cases hty : ty1 = ty2
        · rw [if_pos hty] at h
          injection h with h; injection h with hc he; subst hc; subst he
          rw [P r1 ty1 h1, P r2 ty2 h2, hty]
        · rw [if_neg hty] at h
          exact absurd h (by simp)

/-- `UniSolver.solve_rec_incr`. -/
theorem solve_rec_incr {te : Typassign T} :
    ∀ (q : List Constraint) {e : Typenv T} {changed : Bool}
      {e' : Typenv T} {changed' : Bool},
    solve_rec e changed q = .ok (e', changed') → satisf te e' →
    satisf te e := by
  intro q
  induction q with
  | nil =>
    intro e ch e' ch' h hs
    simp only [solve_rec] at h
    injection h with h; injection h with h1 h2; subst h1
    exact hs
  | cons c q' ih =>
    obtain ⟨r1, r2⟩ := c
    intro e ch e' ch' h hs
    simp only [solve_rec] at h
    obtain ⟨⟨ch0, e0⟩, hmv, hrec⟩ := Res.bind_inversion h
    exact move_incr hmv (ih hrec hs)

/-- `UniSolver.solve_rec_sound`. -/
theorem solve_rec_sound {te : Typassign T} {r1 r2 : Pos} :
    ∀ (q : List Constraint) {e : Typenv T} {changed : Bool}
      {e' : Typenv T} {changed' : Bool},
    solve_rec e changed q = .ok (e', changed') → (r1, r2) ∈ q →
    satisf te e' → te r1 = te r2 := by
  intro q
  induction q with
  | nil =>
    intro e ch e' ch' _ hin _
    exact nomatch hin
  | cons c q' ih =>
    obtain ⟨r3, r4⟩ := c
    intro e ch e' ch' h hin hs
    simp only [solve_rec] at h
    obtain ⟨⟨ch0, e0⟩, hmv, hrec⟩ := Res.bind_inversion h
    rcases List.mem_cons.mp hin with heq | hin'
    · injection heq with ha hb
      subst ha; subst hb
      exact move_sound hmv (solve_rec_incr q' hrec hs)
    · exact ih hrec hin' hs

/-- `UniSolver.move_false`. -/
theorem move_false [Inhabited T] {e : Typenv T} {r1 r2 : Pos} {e' : Typenv T}
    (h : move e r1 r2 = .ok (false, e')) :
    e'.te_typ = e.te_typ ∧ makeassign e r1 = makeassign e r2 := by
  unfold move at h
  by_cases hr : r1 = r2
  · rw [if_pos hr] at h
    injection h with h; injection h with _ he; subst he
    exact ⟨rfl, by rw [hr]⟩
  · rw [if_neg hr] at h
    cases h1 : PTree.get r1 e.te_typ with
    | none =>
      cases h2 : PTree.get r2 e.te_typ with
      | none =>
        simp only [h1, h2] at h
        injection h with h; injection h with _ he; subst he
        exact ⟨rfl, by simp [makeassign, h1, h2]⟩
      | some ty2 =>
        simp only [h1, h2] at h
        injection h with h; injection h with hc _
        exact nomatch hc
    | some ty1 =>
      cases h2 : PTree.get r2 e.te_typ with
      | none =>
        simp only [h1, h2] at h
        injection h with h; injection h with hc _
        exact nomatch hc
      | some ty2 =>
        simp only [h1, h2] at h
        by_cases hty : ty1 = ty2
        · rw [if_pos hty] at h
          injection h with h; injection h with _ he; subst he
          exact ⟨rfl, by simp [makeassign, h1, h2, hty]⟩
        · rw [if_neg hty] at h
          exact absurd h (by simp)

/-- `UniSolver.solve_rec_false`. -/
theorem solve_rec_false [Inhabited T] {r1 r2 : Pos} :
    ∀ (q : List Constraint) {e : Typenv T} {changed : Bool} {e' : Typenv T},
    solve_rec e changed q = .ok (e', false) →
    changed = false ∧
    ((r1, r2) ∈ q → makeassign e r1 = makeassign e r2) := by
  intro q
  induction q with
  | nil =>
    intro e ch e' h
    simp only [solve_rec] at h
    injection h with h; injection h with _ h2
    exact ⟨h2.symm, fun hin => nomatch hin⟩
  | cons c q' ih =>
    obtain ⟨r3, r4⟩ := c
    intro e ch e' h
    simp only [solve_rec] at h
    obtain ⟨⟨ch0, e0⟩, hmv, hrec⟩ := Res.bind_inversion h
    obtain ⟨P, Q⟩ := ih hrec
    have hch : ch = false := by cases ch <;> simp_all
    have hch0 : ch0 = false := by cases ch0 <;> simp_all
    subst hch0
    obtain ⟨U, V⟩ := move_false hmv
    refine ⟨hch, fun hin => ?_⟩
    rcases List.mem_cons.mp hin with heq | hin'
    · injection heq with ha hb
      subst ha; subst hb
      exact V
    · have hQ := Q hin'
      unfold makeassign at hQ ⊢
      rw [U] at hQ
      exact hQ

/-- `UniSolver.solve_constraints_incr`. -/
theorem solve_constraints_incr {te : Typassign T} (e : Typenv T) :
    ∀ e', solve_constraints e = .ok e' → satisf te e' → satisf te e := by
  fun_induction solve_constraints e with
  | case1 e x h =>
    intro e' hsolve hs
    injection hsolve with h'
    subst h'
    exact hs
  | case2 e x h ih =>
    intro e' hsolve hs
    have hs0 := ih e' hsolve hs
    refine ⟨(solve_rec_incr e.te_equ h hs0).1, fun a b hin => ?_⟩
    exact solve_rec_sound e.te_equ h hin hs0
  | case3 e m h =>
    intro e' hsolve _
    exact absurd hsolve (by simp)

/-- `UniSolver.solve_constraints_sound`. -/
theorem solve_constraints_sound [Inhabited T] (e : Typenv T) :
    ∀ e', solve_constraints e = .ok e' → satisf (makeassign e') e' := by
  fun_induction solve_constraints e with
  | case1 e x h =>
    intro e' hsolve
    injection hsolve with h'
    subst h'
    refine ⟨fun y ty hy => ?_, fun y z hin => ?_⟩
    · unfold makeassign
      rw [hy]
    · exact (solve_rec_false e.te_equ h).2 hin
  | case2 e x h ih =>
    intro e' hsolve
    exact ih e' hsolve
  | case3 e m h =>
    intro e' hsolve
    exact absurd hsolve (by simp)

/-- `UniSolver.solve_sound`. -/
theorem solve_sound [Inhabited T] {e : Typenv T} {te : Typassign T}
    (h : solve e = .ok te) : satisf te e := by
  unfold solve at h
  obtain ⟨e', hsc, hmk⟩ := Res.bind_inversion h
  injection hmk with hmk
  subst hmk
  exact solve_constraints_incr e e' hsc (solve_constraints_sound e e' hsc)

/-! ### Completeness proof -/

/-- `UniSolver.set_complete`. -/
theorem set_complete {te : Typassign T} {e : Typenv T} {x : Pos} {ty : T}
    (hs : satisf te e) (hty : te x = ty) :
    ∃ e', set e x ty = .ok e' ∧ satisf te e' := by
  obtain ⟨P, Q⟩ := hs
  cases hx : PTree.get x e.te_typ with
  | some ty1 =>
    have hty1 : ty1 = ty := by rw [← hty]; exact (P x ty1 hx).symm
    subst hty1
    refine ⟨e, ?_, P, Q⟩
    unfold set
    rw [hx]
    simp
  | none =>
    refine ⟨⟨PTree.set x ty e.te_typ, e.te_equ⟩, ?_, fun y ty0 hy => ?_, Q⟩
    · unfold set
      rw [hx]
    · rw [show (⟨PTree.set x ty e.te_typ, e.te_equ⟩ : Typenv T).te_typ =
            PTree.set x ty e.te_typ from rfl, PTree.gsspec] at hy
      by_cases hyx : y = x
      · rw [if_pos hyx] at hy
        injection hy with hy
        rw [hyx, hty, hy]
      · rw [if_neg hyx] at hy
        exact P y ty0 hy

/-- `UniSolver.set_list_complete`. -/
theorem set_list_complete {te : Typassign T} :
    ∀ (xl : List Pos) (tyl : List T) (e : Typenv T),
    satisf te e → xl.map te = tyl →
    ∃ e', set_list e xl tyl = .ok e' ∧ satisf te e' := by
  intro xl
  induction xl with
  | nil =>
    intro tyl e hs hmap
    subst hmap
    exact ⟨e, rfl, hs⟩
  | cons r rs ih =>
    intro tyl e hs hmap
    subst hmap
    obtain ⟨e1, hset, hs1⟩ := set_complete hs rfl
    obtain ⟨e2, hrest, hs2⟩ := ih (rs.map te) e1 hs1 rfl
    refine ⟨e2, ?_, hs2⟩
    simp only [List.map_cons, set_list]
    rw [hset]
    exact hrest

/-- `UniSolver.move_complete`. -/
theorem move_complete {te : Typassign T} {e : Typenv T} {r1 r2 : Pos}
    (hs : satisf te e) (heq : te r1 = te r2) :
    ∃ changed e', move e r1 r2 = .ok (changed, e') ∧ satisf te e' := by
  obtain ⟨P, Q⟩ := hs
  unfold move
  by_cases hr : r1 = r2
  · rw [if_pos hr]
    exact ⟨false, e, rfl, P, Q⟩
  · rw [if_neg hr]
    cases h1 : PTree.get r1 e.te_typ with
    | none =>
      cases h2 : PTree.get r2 e.te_typ with
      | none =>
        refine ⟨false, _, rfl, P, fun x y hin => ?_⟩
        rcases List.mem_cons.mp hin with hc | hin'
        · injection hc with ha hb
          subst ha; subst hb
          exact heq
        · exact Q x y hin'
      | some ty2 =>
        refine ⟨true, _, rfl, fun x ty hx => ?_, Q⟩
        rw [show (⟨PTree.set r1 ty2 e.te_typ, e.te_equ⟩ : Typenv T).te_typ =
              PTree.set r1 ty2 e.te_typ from rfl, PTree.gsspec] at hx
        by_cases hx1 : x = r1
        · rw [if_pos hx1] at hx
          injection hx with hx
          rw [hx1, heq, P r2 ty2 h2]
          exact hx
        · rw [if_neg hx1] at hx
          exact P x ty hx
    | some ty1 =>
      cases h2 : PTree.get r2 e.te_typ with
      | none =>
        refine ⟨true, _, rfl, fun x ty hx => ?_, Q⟩
        rw [show (⟨PTree.set r2 ty1 e.te_typ, e.te_equ⟩ : Typenv T).te_typ =
              PTree.set r2 ty1 e.te_typ from rfl, PTree.gsspec] at hx
        by_cases hx2 : x = r2
        · rw [if_pos hx2] at hx
          injection hx with hx
          rw [hx2, ← heq, P r1 ty1 h1]
          exact hx
        · rw [if_neg hx2] at hx
          exact P x ty hx
      | some ty2 =>
        have hty : ty1 = ty2 := by
          rw [← P r1 ty1 h1, ← P r2 ty2 h2, heq]
        subst hty
        rw [if_pos rfl]
        exact ⟨false, e, rfl, P, Q⟩

/-- `UniSolver.solve_rec_complete`. -/
theorem solve_rec_complete {te : Typassign T} :
    ∀ (q : List Constraint) (e : Typenv T) (changed : Bool),
    satisf te e →
    (∀ r1 r2, (r1, r2) ∈ q → te r1 = te r2) →
    ∃ e' changed', solve_rec e changed q = .ok (e', changed') ∧
      satisf te e' := by
  intro q
  induction q with
  | nil =>
    intro e ch hs _
    exact ⟨e, ch, rfl, hs⟩
  | cons c q' ih =>
    obtain ⟨r1, r2⟩ := c
    intro e ch hs hall
    obtain ⟨ch1, e1, hmv, hs1⟩ :=
      move_complete hs (hall r1 r2 (List.mem_cons_self ..))
    obtain ⟨e', ch', hrec, hs'⟩ :=
      ih e1 (ch || ch1) hs1 (fun x y hin => hall x y (List.mem_cons_of_mem _ hin))
    refine ⟨e', ch', ?_, hs'⟩
    simp only [solve_rec]
    rw [hmv]
    exact hrec

/-- `UniSolver.solve_constraints_complete`. -/
theorem solve_constraints_complete {te : Typassign T} (e : Typenv T) :
    satisf te e → ∃ e', solve_constraints e = .ok e' ∧ satisf te e' := by
  fun_induction solve_constraints e with
  | case1 e x h =>
    intro hs
    exact ⟨e, rfl, hs⟩
  | case2 e x h ih =>
    intro hs
    obtain ⟨e1, ch1, hrec, hs1⟩ :=
      solve_rec_complete e.te_equ ⟨e.te_typ, []⟩ false
        ⟨hs.1, fun a b hin => nomatch hin⟩ (fun a b hin => hs.2 a b hin)
    rw [h] at hrec
    injection hrec with hrec
    injection hrec with ha hb
    subst ha
    exact ih hs1
  | case3 e m h =>
    intro hs
    exfalso
    obtain ⟨e1, ch1, hrec, _⟩ :=
      solve_rec_complete e.te_equ ⟨e.te_typ, []⟩ false
        ⟨hs.1, fun a b hin => nomatch hin⟩ (fun a b hin => hs.2 a b hin)
    rw [h] at hrec
    exact absurd hrec (by simp)

/-- `UniSolver.solve_complete`. -/
theorem solve_complete [Inhabited T] {te : Typassign T} {e : Typenv T}
    (hs : satisf te e) : ∃ te', solve e = .ok te' := by
  obtain ⟨e', hsc, _⟩ := solve_constraints_complete e hs
  refine ⟨makeassign e', ?_⟩
  unfold solve
  rw [hsc]

end UniSolver

end LCC
