/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Bounds.v`.

  Executable resource-bound inference for Linear functions, its correctness
  proof, and the target-independent frame-layout environment.
-/
import LCC.Backend.Linear
import LCC.Backend.Conventions
import LCC.Lib.FSetAVLplus

namespace LCC
namespace Bounds

open Linear Typ Mreg Loc Slot

/-! ## Finite sets of machine registers -/

local instance : OrderedIndexedType mreg where
  index := IndexedMreg.index
  index_inj := IndexedMreg.index_injective

local instance : OrderedType mreg := OrderedIndexed mreg

/- The `FSetAVL.Make (OrderedIndexed IndexedMreg)` instance used upstream. -/
namespace RegSet

abbrev t := FSetAVLplus.t mreg
abbrev In (r : mreg) (s : t) : Prop := FSetAVLplus.In r s
abbrev empty : t := FSetAVLplus.empty
abbrev add (r : mreg) (s : t) : t := FSetAVLplus.add r s
abbrev elements (s : t) : List mreg := FSetAVLplus.elements s

theorem empty_1 : ∀ {r : mreg}, ¬In r empty :=
  FSetAVLplus.empty_1

theorem add_1 {r r' : mreg} {s : t} (h : r = r') : In r' (add r s) :=
  FSetAVLplus.add_1 h

theorem add_2 {r r' : mreg} {s : t} (h : In r' s) : In r' (add r s) :=
  FSetAVLplus.add_2 h

theorem add_3 {r r' : mreg} {s : t} (hne : r ≠ r')
    (h : In r' (add r s)) : In r' s :=
  FSetAVLplus.add_3 hne h

theorem elements_1 {r : mreg} {s : t} (h : In r s) : r ∈ elements s :=
  FSetAVLplus.elements_1 h

theorem elements_2 {r : mreg} {s : t} (h : r ∈ elements s) : In r s :=
  FSetAVLplus.elements_2 h

theorem elements_3w (s : t) : (elements s).Nodup :=
  FSetAVLplus.elements_3w s

end RegSet

/-! ## Resource bounds and their specification -/

/-- Resource bounds inferred for one Linear function. -/
structure Bounds : Type where
  used_callee_save : List mreg
  bound_local : Int
  bound_outgoing : Int
  bound_stack_data : Int
  bound_local_pos : 0 ≤ bound_local
  bound_outgoing_pos : 0 ≤ bound_outgoing
  bound_stack_data_pos : 0 ≤ bound_stack_data
  used_callee_save_norepet : used_callee_save.Nodup
  used_callee_save_prop : ∀ r, r ∈ used_callee_save → is_callee_save r = true

/-- Coq-compatible lower-case name. -/
abbrev bounds := Bounds

def mreg_within_bounds (b : bounds) (r : mreg) : Prop :=
  is_callee_save r = true → r ∈ b.used_callee_save

def slot_within_bounds (b : bounds) (sl : slot) (ofs : Int) (ty : Typ) : Prop :=
  match sl with
  | .Local => ofs + slot_typesize ty ≤ b.bound_local
  | .Outgoing => ofs + slot_typesize ty ≤ b.bound_outgoing
  | .Incoming => True

def instr_within_bounds (b : bounds) : Instruction → Prop
  | .Lgetstack sl ofs ty r =>
      slot_within_bounds b sl ofs ty ∧ mreg_within_bounds b r
  | .Lsetstack _ sl ofs ty => slot_within_bounds b sl ofs ty
  | .Lop _ _ res => mreg_within_bounds b res
  | .Lload _ _ _ dst => mreg_within_bounds b dst
  | .Lcall sig _ => size_arguments sig ≤ b.bound_outgoing
  | .Lbuiltin ef args res =>
      (∀ r, r ∈ params_of_builtin_res res ∨ r ∈ destroyed_by_builtin ef →
        mreg_within_bounds b r) ∧
      (∀ sl ofs ty, .S sl ofs ty ∈ params_of_builtin_args args →
        slot_within_bounds b sl ofs ty)
  | _ => True

def function_within_bounds (f : Linear.Function) (b : bounds) : Prop :=
  ∀ instr, instr ∈ f.fn_code → instr_within_bounds b instr

/-! ## Executable inference -/

def record_reg (u : RegSet.t) (r : mreg) : RegSet.t :=
  if is_callee_save r then RegSet.add r u else u

def record_regs (u : RegSet.t) (rl : List mreg) : RegSet.t :=
  rl.foldl record_reg u

def record_regs_of_instr (u : RegSet.t) : Instruction → RegSet.t
  | .Lgetstack _ _ _ r => record_reg u r
  | .Lsetstack r _ _ _ => record_reg u r
  | .Lop _ _ res => record_reg u res
  | .Lload _ _ _ dst => record_reg u dst
  | .Lstore _ _ _ _ => u
  | .Lcall _ _ => u
  | .Ltailcall _ _ => u
  | .Lbuiltin ef _ res =>
      record_regs (record_regs u (params_of_builtin_res res))
        (destroyed_by_builtin ef)
  | .Llabel _ | .Lgoto _ | .Lcond _ _ _ | .Ljumptable _ _ | .Lreturn => u

def record_regs_of_function (f : Linear.Function) : RegSet.t :=
  f.fn_code.foldl record_regs_of_instr RegSet.empty

def slots_of_locs : List loc → List (slot × Int × Typ)
  | [] => []
  | .S sl ofs ty :: l => (sl, ofs, ty) :: slots_of_locs l
  | .R _ :: l => slots_of_locs l

def slots_of_instr : Instruction → List (slot × Int × Typ)
  | .Lgetstack sl ofs ty _ => [(sl, ofs, ty)]
  | .Lsetstack _ sl ofs ty => [(sl, ofs, ty)]
  | .Lbuiltin _ args _ => slots_of_locs (params_of_builtin_args args)
  | _ => []

def max_over_list {A : Type} (valu : A → Int) (l : List A) : Int :=
  l.foldl (fun m x => max m (valu x)) 0

def max_over_instrs (f : Linear.Function) (valu : Instruction → Int) : Int :=
  max_over_list valu f.fn_code

def max_over_slots_of_instr (valu : slot × Int × Typ → Int)
    (i : Instruction) : Int :=
  max_over_list valu (slots_of_instr i)

def max_over_slots_of_funct (f : Linear.Function)
    (valu : slot × Int × Typ → Int) : Int :=
  max_over_instrs f (max_over_slots_of_instr valu)

def local_slot : slot × Int × Typ → Int
  | (.Local, ofs, ty) => ofs + slot_typesize ty
  | _ => 0

def outgoing_slot : slot × Int × Typ → Int
  | (.Outgoing, ofs, ty) => ofs + slot_typesize ty
  | _ => 0

def outgoing_space : Instruction → Int
  | .Lcall sig _ => size_arguments sig
  | _ => 0

/-! ### Positivity and the inferred record -/

private theorem foldl_max_above {A : Type} (valu : A → Int) :
    ∀ (l : List A) (z : Int),
      z ≤ l.foldl (fun m x => max m (valu x)) z := by
  intro l
  induction l with
  | nil => intro z; exact Int.le_refl z
  | cons x l ih =>
      intro z
      rw [List.foldl_cons]
      exact Int.le_trans (Int.le_max_left z (valu x))
        (ih (max z (valu x)))

theorem max_over_list_pos {A : Type} (valu : A → Int) (l : List A) :
    0 ≤ max_over_list valu l := by
  exact foldl_max_above valu l 0

theorem max_over_slots_of_funct_pos (f : Linear.Function)
    (valu : slot × Int × Typ → Int) :
    0 ≤ max_over_slots_of_funct f valu := by
  exact max_over_list_pos _ _

theorem fold_left_preserves {A B : Type} (fn : A → B → A)
    (P : A → Prop) (hstep : ∀ a b, P a → P (fn a b)) :
    ∀ (l : List B) (a : A), P a → P (l.foldl fn a) := by
  intro l
  induction l with
  | nil => intro a ha; exact ha
  | cons b l ih =>
      intro a ha
      exact ih (fn a b) (hstep a b ha)

theorem fold_left_ensures {A B : Type} (fn : A → B → A)
    (P : A → Prop) (b₀ : B)
    (hstep : ∀ a b, P a → P (fn a b))
    (hbase : ∀ a, P (fn a b₀)) :
    ∀ (l : List B) (a : A), b₀ ∈ l → P (l.foldl fn a) := by
  intro l
  induction l with
  | nil => intro a hmem; simp at hmem
  | cons b l ih =>
      intro a hmem
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact fold_left_preserves fn P hstep l (fn a b₀) (hbase a)
      · exact ih (fn a b) hmem

def only_callee_saves (u : RegSet.t) : Prop :=
  ∀ r, RegSet.In r u → is_callee_save r = true

theorem record_reg_only (u : RegSet.t) (r : mreg)
    (hu : only_callee_saves u) : only_callee_saves (record_reg u r) := by
  intro r' hr'
  unfold record_reg at hr'
  by_cases hc : is_callee_save r = true
  · rw [if_pos hc] at hr'
    by_cases heq : r = r'
    · subst r'
      exact hc
    · exact hu r' (RegSet.add_3 heq hr')
  · rw [if_neg hc] at hr'
    exact hu r' hr'

theorem record_regs_only (rl : List mreg) (u : RegSet.t)
    (hu : only_callee_saves u) : only_callee_saves (record_regs u rl) := by
  exact fold_left_preserves record_reg only_callee_saves
    (fun u r => record_reg_only u r) rl u hu

theorem record_regs_of_instr_only (u : RegSet.t) (i : Instruction)
    (hu : only_callee_saves u) :
    only_callee_saves (record_regs_of_instr u i) := by
  cases i <;> simp only [record_regs_of_instr] <;> first
    | exact hu
    | exact record_reg_only _ _ hu
    | exact record_regs_only _ _ (record_regs_only _ _ hu)

theorem record_regs_of_function_only (f : Linear.Function) :
    only_callee_saves (record_regs_of_function f) := by
  unfold record_regs_of_function
  apply fold_left_preserves record_regs_of_instr only_callee_saves
    (fun u i => record_regs_of_instr_only u i) f.fn_code RegSet.empty
  intro r hr
  exact (RegSet.empty_1 hr).elim

/-- The executable resource bounds inferred by one linear scan. -/
def function_bounds (f : Linear.Function) : bounds where
  used_callee_save := RegSet.elements (record_regs_of_function f)
  bound_local := max_over_slots_of_funct f local_slot
  bound_outgoing := max (max_over_instrs f outgoing_space)
    (max_over_slots_of_funct f outgoing_slot)
  bound_stack_data := max f.fn_stacksize 0
  bound_local_pos := max_over_slots_of_funct_pos f local_slot
  bound_outgoing_pos := Int.le_trans
    (max_over_slots_of_funct_pos f outgoing_slot) (Int.le_max_right _ _)
  bound_stack_data_pos := Int.le_max_right _ _
  used_callee_save_norepet := RegSet.elements_3w _
  used_callee_save_prop := fun r hr =>
    record_regs_of_function_only f r (RegSet.elements_2 hr)

/-! ### Correctness of inferred bounds -/

theorem record_reg_incr (u : RegSet.t) (r r' : mreg)
    (h : RegSet.In r' u) : RegSet.In r' (record_reg u r) := by
  unfold record_reg
  by_cases hc : is_callee_save r = true
  · rw [if_pos hc]
    exact RegSet.add_2 h
  · rw [if_neg hc]
    exact h

theorem record_reg_ok (u : RegSet.t) (r : mreg)
    (h : is_callee_save r = true) : RegSet.In r (record_reg u r) := by
  unfold record_reg
  rw [if_pos h]
  exact RegSet.add_1 rfl

theorem record_regs_incr (r' : mreg) (rl : List mreg) (u : RegSet.t)
    (h : RegSet.In r' u) : RegSet.In r' (record_regs u rl) := by
  exact fold_left_preserves record_reg (fun s => RegSet.In r' s)
    (fun s r => record_reg_incr s r r') rl u h

theorem record_regs_ok (r : mreg) (rl : List mreg) (u : RegSet.t)
    (hmem : r ∈ rl) (hc : is_callee_save r = true) :
    RegSet.In r (record_regs u rl) := by
  exact fold_left_ensures record_reg (fun s => RegSet.In r s) r
    (fun s r' => record_reg_incr s r' r)
    (fun s => record_reg_ok s r hc) rl u hmem

theorem record_regs_of_instr_incr (r' : mreg) (u : RegSet.t)
    (i : Instruction) (h : RegSet.In r' u) :
    RegSet.In r' (record_regs_of_instr u i) := by
  cases i <;> simp only [record_regs_of_instr] <;> first
    | exact h
    | exact record_reg_incr _ _ _ h
    | exact record_regs_incr r' _ _ (record_regs_incr r' _ _ h)

def defined_by_instr (r' : mreg) : Instruction → Prop
  | .Lgetstack _ _ _ r => r' = r
  | .Lop _ _ res => r' = res
  | .Lload _ _ _ dst => r' = dst
  | .Lbuiltin ef _ res =>
      r' ∈ params_of_builtin_res res ∨ r' ∈ destroyed_by_builtin ef
  | _ => False

theorem record_regs_of_instr_ok (r' : mreg) (u : RegSet.t)
    (i : Instruction) (hdef : defined_by_instr r' i)
    (hc : is_callee_save r' = true) :
    RegSet.In r' (record_regs_of_instr u i) := by
  cases i with
  | Lgetstack sl ofs ty r =>
      simp only [defined_by_instr] at hdef
      subst r
      exact record_reg_ok u r' hc
  | Lsetstack src sl ofs ty => exact False.elim hdef
  | Lop op args res =>
      simp only [defined_by_instr] at hdef
      subst res
      exact record_reg_ok u r' hc
  | Lload chunk addr args dst =>
      simp only [defined_by_instr] at hdef
      subst dst
      exact record_reg_ok u r' hc
  | Lstore chunk addr args src => exact False.elim hdef
  | Lcall sig ros => exact False.elim hdef
  | Ltailcall sig ros => exact False.elim hdef
  | Lbuiltin ef args res =>
      simp only [defined_by_instr] at hdef
      rcases hdef with hres | hdestroyed
      · exact record_regs_incr r' (destroyed_by_builtin ef) _
          (record_regs_ok r' (params_of_builtin_res res) u hres hc)
      · exact record_regs_ok r' (destroyed_by_builtin ef) _ hdestroyed hc
  | Llabel lbl => exact False.elim hdef
  | Lgoto lbl => exact False.elim hdef
  | Lcond cond args lbl => exact False.elim hdef
  | Ljumptable arg tbl => exact False.elim hdef
  | Lreturn => exact False.elim hdef

theorem record_regs_of_function_ok (f : Linear.Function) (r : mreg)
    (i : Instruction) (hmem : i ∈ f.fn_code)
    (hdef : defined_by_instr r i) (hc : is_callee_save r = true) :
    RegSet.In r (record_regs_of_function f) := by
  exact fold_left_ensures record_regs_of_instr (fun s => RegSet.In r s) i
    (fun s i' => record_regs_of_instr_incr r s i')
    (fun s => record_regs_of_instr_ok r s i hdef hc)
    f.fn_code RegSet.empty hmem

private theorem foldl_max_contains {A : Type} (valu : A → Int) (x : A) :
    ∀ (l : List A) (z : Int), x ∈ l →
      valu x ≤ l.foldl (fun m y => max m (valu y)) z := by
  intro l
  induction l with
  | nil => intro z hmem; simp at hmem
  | cons y l ih =>
      intro z hmem
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact Int.le_trans (Int.le_max_right z (valu x))
          (foldl_max_above valu l (max z (valu x)))
      · exact ih (max z (valu y)) hmem

theorem max_over_list_bound {A : Type} (valu : A → Int) (l : List A)
    (x : A) (hmem : x ∈ l) : valu x ≤ max_over_list valu l := by
  exact foldl_max_contains valu x l 0 hmem

theorem max_over_instrs_bound (f : Linear.Function)
    (valu : Instruction → Int) (i : Instruction) (hmem : i ∈ f.fn_code) :
    valu i ≤ max_over_instrs f valu := by
  exact max_over_list_bound valu f.fn_code i hmem

theorem max_over_slots_of_funct_bound (f : Linear.Function)
    (valu : slot × Int × Typ → Int) (i : Instruction)
    (s : slot × Int × Typ) (hi : i ∈ f.fn_code)
    (hs : s ∈ slots_of_instr i) :
    valu s ≤ max_over_slots_of_funct f valu := by
  exact Int.le_trans (max_over_list_bound valu (slots_of_instr i) s hs)
    (max_over_instrs_bound f (max_over_slots_of_instr valu) i hi)

theorem local_slot_bound (f : Linear.Function) (i : Instruction)
    (ofs : Int) (ty : Typ) (hi : i ∈ f.fn_code)
    (hs : (.Local, ofs, ty) ∈ slots_of_instr i) :
    ofs + slot_typesize ty ≤ (function_bounds f).bound_local := by
  change local_slot (.Local, ofs, ty) ≤ max_over_slots_of_funct f local_slot
  exact max_over_slots_of_funct_bound f local_slot i (.Local, ofs, ty) hi hs

theorem outgoing_slot_bound (f : Linear.Function) (i : Instruction)
    (ofs : Int) (ty : Typ) (hi : i ∈ f.fn_code)
    (hs : (.Outgoing, ofs, ty) ∈ slots_of_instr i) :
    ofs + slot_typesize ty ≤ (function_bounds f).bound_outgoing := by
  change outgoing_slot (.Outgoing, ofs, ty) ≤
    max (max_over_instrs f outgoing_space)
      (max_over_slots_of_funct f outgoing_slot)
  exact Int.le_trans
    (max_over_slots_of_funct_bound f outgoing_slot i (.Outgoing, ofs, ty) hi hs)
    (Int.le_max_right _ _)

theorem size_arguments_bound (f : Linear.Function) (sig : Signature)
    (ros : Sum mreg Ident) (hmem : .Lcall sig ros ∈ f.fn_code) :
    size_arguments sig ≤ (function_bounds f).bound_outgoing := by
  change outgoing_space (.Lcall sig ros) ≤
    max (max_over_instrs f outgoing_space)
      (max_over_slots_of_funct f outgoing_slot)
  exact Int.le_trans (max_over_instrs_bound f outgoing_space (.Lcall sig ros) hmem)
    (Int.le_max_left _ _)

theorem mreg_is_within_bounds (f : Linear.Function) (i : Instruction)
    (hi : i ∈ f.fn_code) (r : mreg) (hdef : defined_by_instr r i) :
    mreg_within_bounds (function_bounds f) r := by
  intro hc
  exact RegSet.elements_1 (record_regs_of_function_ok f r i hi hdef hc)

theorem slot_is_within_bounds (f : Linear.Function) (i : Instruction)
    (hi : i ∈ f.fn_code) (sl : slot) (ty : Typ) (ofs : Int)
    (hs : (sl, ofs, ty) ∈ slots_of_instr i) :
    slot_within_bounds (function_bounds f) sl ofs ty := by
  cases sl with
  | Local => exact local_slot_bound f i ofs ty hi hs
  | Incoming => trivial
  | Outgoing => exact outgoing_slot_bound f i ofs ty hi hs

theorem slots_of_locs_charact (sl : slot) (ofs : Int) (ty : Typ)
    (l : List loc) :
    (sl, ofs, ty) ∈ slots_of_locs l ↔ .S sl ofs ty ∈ l := by
  induction l with
  | nil => simp [slots_of_locs]
  | cons x l ih =>
      cases x <;> simp [slots_of_locs, ih]

theorem instr_is_within_bounds (f : Linear.Function) (i : Instruction)
    (hi : i ∈ f.fn_code) : instr_within_bounds (function_bounds f) i := by
  cases i with
  | Lgetstack sl ofs ty r =>
      exact ⟨slot_is_within_bounds f _ hi sl ty ofs (by simp [slots_of_instr]),
        mreg_is_within_bounds f _ hi r (by simp [defined_by_instr])⟩
  | Lsetstack src sl ofs ty =>
      exact slot_is_within_bounds f _ hi sl ty ofs (by simp [slots_of_instr])
  | Lop op args res =>
      exact mreg_is_within_bounds f _ hi res (by simp [defined_by_instr])
  | Lload chunk addr args dst =>
      exact mreg_is_within_bounds f _ hi dst (by simp [defined_by_instr])
  | Lstore chunk addr args src => trivial
  | Lcall sig ros => exact size_arguments_bound f sig ros hi
  | Ltailcall sig ros => trivial
  | Lbuiltin ef args res =>
      constructor
      · intro r hr
        exact mreg_is_within_bounds f _ hi r (by simpa [defined_by_instr])
      · intro sl ofs ty hloc
        apply slot_is_within_bounds f _ hi sl ty ofs
        simp only [slots_of_instr]
        exact (slots_of_locs_charact sl ofs ty _).2 hloc
  | Llabel lbl => trivial
  | Lgoto lbl => trivial
  | Lcond cond args lbl => trivial
  | Ljumptable arg tbl => trivial
  | Lreturn => trivial

theorem function_is_within_bounds (f : Linear.Function) :
    function_within_bounds f (function_bounds f) := by
  intro i hi
  exact instr_is_within_bounds f i hi

/-! ## Callee-save area and frame environment -/

def size_callee_save_area_rec : List mreg → Int → Int
  | [], ofs => ofs
  | r :: l, ofs =>
      let sz := typesize (mreg_type r)
      size_callee_save_area_rec l (align ofs sz + sz)

def size_callee_save_area (b : bounds) (ofs : Int) : Int :=
  size_callee_save_area_rec b.used_callee_save ofs

theorem size_callee_save_area_rec_incr (l : List mreg) (ofs : Int) :
    ofs ≤ size_callee_save_area_rec l ofs := by
  induction l generalizing ofs with
  | nil => exact Int.le_refl ofs
  | cons r l ih =>
      simp only [size_callee_save_area_rec]
      apply Int.le_trans _ (ih (align ofs (typesize (mreg_type r)) +
        typesize (mreg_type r)))
      have hpos := typesize_pos (mreg_type r)
      have halign := align_le ofs (typesize (mreg_type r)) hpos
      omega

theorem size_callee_save_area_incr (b : bounds) (ofs : Int) :
    ofs ≤ size_callee_save_area b ofs :=
  size_callee_save_area_rec_incr b.used_callee_save ofs

/-- Target-independent facts about a concrete stack-frame layout. -/
structure FrameEnv : Type where
  fe_size : Int
  fe_ofs_link : Int
  fe_ofs_retaddr : Int
  fe_ofs_local : Int
  fe_ofs_callee_save : Int
  fe_stack_data : Int
  fe_used_callee_save : List mreg

/-- Coq-compatible lower-case name. -/
abbrev frame_env := FrameEnv

end Bounds
end LCC
