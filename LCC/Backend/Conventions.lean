/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Conventions.v`.

  Architecture-independent consequences of the target calling convention:
  argument-area bounds, parameter locations, tail-call eligibility, and
  preservation of callee-save locations when assigning call results.
-/
import LCC.X86.Conventions1

namespace LCC

open Typ Mreg Loc Slot Rpair

/-- Every flattened argument location is acceptable. -/
theorem loc_arguments_acceptable_2 (s : Signature) (l : loc)
    (h : l ∈ regs_of_rpairs (loc_arguments s)) :
    loc_argument_acceptable l := by
  obtain ⟨p, hp, hl⟩ := in_regs_of_rpairs_inv h
  have ha := loc_arguments_acceptable s p hp
  cases p with
  | One x =>
      simp only [regs_of_rpair, List.mem_singleton] at hl
      subst x
      exact ha
  | Twolong hi lo =>
      simp [regs_of_rpair] at hl
      rcases hl with rfl | rfl
      · exact ha.1
      · exact ha.2

/-! ## Stack size of function arguments -/

/-- Increase an accumulator to cover one outgoing stack location. -/
def max_outgoing_1 (accu : Int) (l : loc) : Int :=
  match l with
  | .S .Outgoing ofs ty => max accu (ofs + slot_typesize ty)
  | _ => accu

/-- Increase an accumulator to cover both locations of an argument pair. -/
def max_outgoing_2 (accu : Int) (rl : Rpair loc) : Int :=
  match rl with
  | .One l => max_outgoing_1 accu l
  | .Twolong l₁ l₂ => max_outgoing_1 (max_outgoing_1 accu l₁) l₂

/-- Number of outgoing 32-bit stack slots needed for a call. -/
def size_arguments (s : Signature) : Int :=
  (loc_arguments s).foldl max_outgoing_2 0

private theorem max_outgoing_1_above (n : Int) (l : loc) :
    n ≤ max_outgoing_1 n l := by
  cases l with
  | R _ => exact Int.le_refl _
  | S sl ofs ty =>
      cases sl with
      | Local => exact Int.le_refl _
      | Incoming => exact Int.le_refl _
      | Outgoing => exact Int.le_max_left _ _

private theorem max_outgoing_2_above (n : Int) (p : Rpair loc) :
    n ≤ max_outgoing_2 n p := by
  cases p with
  | One l => exact max_outgoing_1_above n l
  | Twolong l₁ l₂ =>
      exact Int.le_trans (max_outgoing_1_above n l₁)
        (max_outgoing_1_above (max_outgoing_1 n l₁) l₂)

/-- Folding `max_outgoing_2` never decreases its accumulator. -/
theorem fold_max_outgoing_above (l : List (Rpair loc)) (n : Int) :
    (l.foldl max_outgoing_2 n) ≥ n := by
  induction l generalizing n with
  | nil => exact Int.le_refl _
  | cons p l ih =>
      rw [List.foldl_cons]
      exact Int.le_trans (max_outgoing_2_above n p) (ih (max_outgoing_2 n p))

/-- Argument stack size is nonnegative. -/
theorem size_arguments_above (s : Signature) : size_arguments s ≥ 0 := by
  exact fold_max_outgoing_above (loc_arguments s) 0

private theorem max_outgoing_2_contains (p : Rpair loc) (n ofs : Int) (ty : Typ)
    (h : .S .Outgoing ofs ty ∈ regs_of_rpair p) :
    ofs + slot_typesize ty ≤ max_outgoing_2 n p := by
  cases p with
  | One l =>
      simp only [regs_of_rpair, List.mem_singleton] at h
      subst l
      exact Int.le_max_right _ _
  | Twolong hi lo =>
      simp [regs_of_rpair] at h
      rcases h with h | h
      · subst hi
        exact Int.le_trans (Int.le_max_right n (ofs + slot_typesize ty))
          (max_outgoing_1_above (max n (ofs + slot_typesize ty)) lo)
      · subst lo
        exact Int.le_max_right _ _

private theorem fold_max_outgoing_contains (args : List (Rpair loc))
    (n ofs : Int) (ty : Typ)
    (h : .S .Outgoing ofs ty ∈ regs_of_rpairs args) :
    ofs + slot_typesize ty ≤ args.foldl max_outgoing_2 n := by
  induction args generalizing n with
  | nil => simp [regs_of_rpairs] at h
  | cons p args ih =>
      simp only [regs_of_rpairs, List.mem_append] at h
      rw [List.foldl_cons]
      rcases h with hp | ht
      · exact Int.le_trans (max_outgoing_2_contains p n ofs ty hp)
          (fold_max_outgoing_above args (max_outgoing_2 n p))
      · exact ih (max_outgoing_2 n p) ht

/-- Every outgoing argument slot ends no later than `size_arguments`. -/
theorem loc_arguments_bounded (s : Signature) (ofs : Int) (ty : Typ)
    (h : .S .Outgoing ofs ty ∈ regs_of_rpairs (loc_arguments s)) :
    ofs + slot_typesize ty ≤ size_arguments s := by
  unfold size_arguments
  exact fold_max_outgoing_contains (loc_arguments s) 0 ofs ty h

/-! ## Location of function parameters -/

/-- Convert a caller's outgoing slot into the callee's incoming slot. -/
def parameter_of_argument : loc → loc
  | .S .Outgoing n ty => .S .Incoming n ty
  | l => l

/-- Locations from which a callee reads its parameters. -/
def loc_parameters (s : Signature) : List (Rpair loc) :=
  (loc_arguments s).map (map_rpair parameter_of_argument)

private theorem regs_of_rpairs_map_rpair {A B : Type}
    (f : A → B) (l : List (Rpair A)) :
    regs_of_rpairs (l.map (map_rpair f)) = (regs_of_rpairs l).map f := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      cases p <;>
        simp [regs_of_rpairs, regs_of_rpair, map_rpair, ih]

/-- An incoming parameter slot corresponds to the same outgoing argument
    slot at the caller. -/
theorem incoming_slot_in_parameters (ofs : Int) (ty : Typ) (sg : Signature)
    (h : .S .Incoming ofs ty ∈ regs_of_rpairs (loc_parameters sg)) :
    .S .Outgoing ofs ty ∈ regs_of_rpairs (loc_arguments sg) := by
  rw [loc_parameters, regs_of_rpairs_map_rpair] at h
  obtain ⟨x, hx, heq⟩ := List.mem_map.mp h
  have hacceptable := loc_arguments_acceptable_2 sg x hx
  cases x with
  | R r => simp [parameter_of_argument] at heq
  | S sl pos xty =>
      cases sl with
      | Local => simp [loc_argument_acceptable] at hacceptable
      | Incoming => simp [loc_argument_acceptable] at hacceptable
      | Outgoing =>
          change Loc.S .Incoming pos xty = Loc.S .Incoming ofs ty at heq
          injection heq with hpos hty
          subst pos
          subst xty
          exact hx

/-! ## Tail calls -/

/-- A tail call is possible exactly when all arguments are register passed. -/
def tailcall_possible (s : Signature) : Prop :=
  ∀ l, l ∈ regs_of_rpairs (loc_arguments s) →
    match l with
    | .R _ => True
    | .S _ _ _ => False

/-- Executable sufficient test for tail-call eligibility. -/
def tailcall_is_possible (sg : Signature) : Bool :=
  (regs_of_rpairs (loc_arguments sg)).all fun l =>
    match l with
    | .R _ => true
    | .S _ _ _ => false

/-- Correctness of the executable tail-call test. -/
theorem tailcall_is_possible_correct (s : Signature)
    (h : tailcall_is_possible s = true) : tailcall_possible s := by
  rw [tailcall_is_possible, List.all_eq_true] at h
  intro l hl
  have ht := h l hl
  cases l with
  | R _ => trivial
  | S _ _ _ => simp at ht

/-- A zero-sized outgoing area implies that all arguments are register
    passed, hence a tail call is possible. -/
theorem zero_size_arguments_tailcall_possible (sg : Signature)
    (hsize : size_arguments sg = 0) : tailcall_possible sg := by
  intro l hl
  have hacceptable := loc_arguments_acceptable_2 sg l hl
  cases l with
  | R _ => trivial
  | S sl ofs ty =>
      cases sl with
      | Local => simp [loc_argument_acceptable] at hacceptable
      | Incoming => simp [loc_argument_acceptable] at hacceptable
      | Outgoing =>
          rcases hacceptable with ⟨hnonneg, _⟩
          have hb := loc_arguments_bounded sg ofs ty hl
          have hpos := slot_typesize_pos ty
          rw [hsize] at hb
          exact (by omega)

/-! ## Callee-save locations -/

/-- Callee-save registers and non-outgoing stack slots. -/
def callee_save_loc : loc → Prop
  | .R r => is_callee_save r = true
  | .S sl _ _ => sl ≠ .Outgoing

/-- Two location maps agree on every callee-save location. -/
def agree_callee_save (ls₁ ls₂ : Locmap.t) : Prop :=
  ∀ l, callee_save_loc l → ls₁ l = ls₂ l

/-! ## Assigning result locations -/

/-- Assigning a call result leaves callee-save registers and every stack
    location unchanged. -/
theorem locmap_get_set_loc_result (sg : Signature) (v : Val) (rs : Locmap.t)
    (l : loc)
    (h : match l with
      | .R r => is_callee_save r = true
      | .S _ _ _ => True) :
    Locmap.setpair (loc_result sg) v rs l = rs l := by
  apply Locmap.gpo
  have hd : ∀ r, is_callee_save r = false → Loc.diff l (.R r) := by
    intro r hr
    cases l with
    | R r' =>
        simp only [Loc.diff]
        intro heq
        subst r'
        simp_all
    | S _ _ _ => trivial
  have hc := loc_result_caller_save sg
  cases hp : loc_result sg with
  | One r =>
      rw [hp] at hc
      exact hd r hc
  | Twolong hi lo =>
      rw [hp] at hc
      exact ⟨hd hi hc.1, hd lo hc.2⟩

/-- Assigning a call result preserves every callee-save location. -/
theorem locmap_get_set_loc_result_callee_save (sg : Signature) (v : Val)
    (rs : Locmap.t) (l : loc) (h : callee_save_loc l) :
    Locmap.setpair (loc_result sg) v rs l = rs l := by
  apply locmap_get_set_loc_result
  cases l with
  | R r => exact h
  | S _ _ _ => trivial

end LCC
