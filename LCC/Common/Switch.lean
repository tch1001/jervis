/-
  LCC — Lean C Compiler
  Port of CompCert `common/Switch.v` — multi-way branches ("switch"
  statements) and their compilation to comparison trees + jump tables.

  The translation from a table to a comparison tree is performed by
  untrusted OCaml code (`compile_switch` in `Switchaux.ml`); here we port
  the a-posteriori validator `validate_switch` and its correctness proof
  `validate_switch_correct`.

  Coq's `Section COMPTREE` is parameterized by a `modulus` variable
  (instantiated with `Int.modulus` or `Int64.modulus` by CminorSel);
  we mirror this with a Lean `section` + `variable (modulus : Int)`,
  passing `modulus_pos` as an explicit hypothesis to the theorems that
  need it.

  `Switch.v` also uses `Coqlib.list_nth_z`/`list_length_z` and
  `Maps.ZMap`, none of which are in the Lean port yet; minimal versions
  live in this file (see `list_nth_z`, `ZNMap`).
-/
import LCC.Lib.Coqlib
import LCC.Lib.Maps
import LCC.Lib.Integers
import LCC.Common.Values

namespace LCC

/-! ### Missing Coqlib material: `list_length_z`, `list_nth_z` -/

/-- `Coqlib.list_length_z`: length of a list as an integer. -/
def list_length_z (l : List A) : Int := (l.length : Int)

/-- `Coqlib.list_length_z_cons`. -/
theorem list_length_z_cons (hd : A) (tl : List A) :
    list_length_z (hd :: tl) = list_length_z tl + 1 := by
  simp [list_length_z]

/-- `Coqlib.list_nth_z`: `n`-th element of a list, `Z` index. -/
def list_nth_z : List A → Int → Option A
  | [], _ => none
  | hd :: tl, n => if n = 0 then some hd else list_nth_z tl (n - 1)

/-- `Coqlib.list_nth_z_in`. -/
theorem list_nth_z_in {l : List A} {n : Int} {x : A}
    (h : list_nth_z l n = some x) : x ∈ l := by
  induction l generalizing n with
  | nil => simp [list_nth_z] at h
  | cons head tail ih =>
      simp only [list_nth_z] at h
      by_cases hn : n = 0
      · rw [if_pos hn] at h
        cases h
        exact List.Mem.head _
      · rw [if_neg hn] at h
        exact List.mem_cons_of_mem head (ih h)

/-- `Coqlib.list_nth_z_map`. -/
theorem list_nth_z_map (f : A → B) (l : List A) (n : Int) :
    list_nth_z (l.map f) n = (list_nth_z l n).map f := by
  induction l generalizing n with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.map_cons, list_nth_z]
      by_cases hn : n = 0
      · simp [hn]
      · simp [hn, ih]

/-- `Coqlib.list_nth_z_range`. -/
theorem list_nth_z_range {l : List A} {n : Int} {x : A}
    (h : list_nth_z l n = some x) :
    0 ≤ n ∧ n < list_length_z l := by
  induction l generalizing n with
  | nil => simp [list_nth_z] at h
  | cons head tail ih =>
      simp only [list_nth_z] at h
      by_cases hn : n = 0
      · subst n
        simp [list_length_z]
      · rw [if_neg hn] at h
        have hrange := ih h
        rw [list_length_z_cons]
        omega

/-! ### Missing Maps material: a total map over `Z`

  Stand-in for Coq `ZMap.t nat` (`Maps.v`), which `Maps.lean` does not
  provide yet. `Switch.v` only ever uses `init`/`get`/`set` at type
  `nat`, so a plain function suffices (and stays executable). -/

/-- `ZMap.t Nat` stand-in: a total map from `Int` to `Nat`. -/
abbrev ZNMap := Int → Nat

namespace ZNMap

/-- `ZMap.init`. -/
def init (d : Nat) : ZNMap := fun _ => d

/-- `ZMap.get`. -/
def get (k : Int) (m : ZNMap) : Nat := m k

/-- `ZMap.set`. -/
def set (k : Int) (v : Nat) (m : ZNMap) : ZNMap :=
  fun x => if x = k then v else m x

/-- `ZMap.gi`. -/
@[simp] theorem gi (d : Nat) (k : Int) : get k (init d) = d := rfl

/-- `ZMap.gsspec`. -/
theorem gsspec (i j : Int) (v : Nat) (m : ZNMap) :
    get i (set j v m) = if i = j then v else get i m := rfl

end ZNMap

/-! ### Multi-way branch tables — `Switch.table` -/

/-- `Switch.table`: a multi-way branch is a list of (key, action) pairs,
    plus a default action (kept separately). -/
abbrev Table : Type := List (Int × Nat)

/-- `Switch.switch_target`: the action taken on key `n`. -/
def switch_target (n : Int) (dfl : Nat) : Table → Nat
  | [] => dfl
  | (key, action) :: rem =>
      if n = key then action else switch_target n dfl rem

/-- `Switch.switch_argument`: relates the switch scrutinee value to the
    `Z` key it selects, for the 32-bit (`long = false`) and 64-bit
    (`long = true`) forms. -/
inductive switch_argument : Bool → Val → Int → Prop where
  | switch_argument_32 (i : Int32) :
      switch_argument false (.Vint i) (I32.unsigned i)
  | switch_argument_64 (i : Int64) :
      switch_argument true (.Vlong i) (I64.unsigned i)

/-! ### Comparison trees — `Switch.comptree` -/

/-- `Switch.comptree`: each node performs an equality test, a less-than
    test, or a computed branch (jump table) over a range of keys. -/
inductive Comptree : Type where
  | CTaction (act : Nat)
  | CTifeq (key : Int) (act : Nat) (cne : Comptree)
  | CTiflt (key : Int) (clt : Comptree) (cge : Comptree)
  | CTjumptable (ofs : Int) (sz : Int) (acts : List Nat) (cother : Comptree)

section COMPTREE

variable (modulus : Int)

/-- `Switch.comptree_match`: semantics of a comparison tree on key `n`.
    The jump-table index is reduced modulo `Int.modulus` (32 bits),
    as in the Coq source. -/
def comptree_match (n : Int) : Comptree → Option Nat
  | .CTaction act => some act
  | .CTifeq key act t' =>
      if n = key then some act else comptree_match n t'
  | .CTiflt key t1 t2 =>
      if n < key then comptree_match n t1 else comptree_match n t2
  | .CTjumptable ofs sz tbl t' =>
      if (n - ofs) % modulus < sz
      then list_nth_z tbl ((n - ofs) % modulus % I32.modulus)
      else comptree_match n t'

/-- `Switch.split_lt`: partition a table into keys `< pivot` and keys
    `≥ pivot`. -/
def split_lt (pivot : Int) : Table → Table × Table
  | [] => ([], [])
  | (key, act) :: rem =>
      match split_lt pivot rem with
      | (l, r) =>
          if key < pivot then ((key, act) :: l, r) else (l, (key, act) :: r)

/-- `Switch.split_eq`: extract the action associated with `pivot` (if
    any) and the remaining cases. -/
def split_eq (pivot : Int) : Table → Option Nat × Table
  | [] => (none, [])
  | (key, act) :: rem =>
      match split_eq pivot rem with
      | (same, others) =>
          if key = pivot then (some act, others)
          else (same, (key, act) :: others)

/-- `Switch.split_between`: partition into cases whose key lies in the
    range `[ofs, ofs+sz)` modulo `modulus` (as a `ZNMap`) and the
    others. -/
def split_between (dfl : Nat) (ofs sz : Int) : Table → ZNMap × Table
  | [] => (ZNMap.init dfl, [])
  | (key, act) :: rem =>
      match split_between dfl ofs sz rem with
      | (inside, outside) =>
          if (key - ofs) % modulus < sz
          then (ZNMap.set key act inside, outside)
          else (inside, (key, act) :: outside)

/-- `Switch.refine_low_bound`. -/
def refine_low_bound (v lo : Int) : Int := if v = lo then lo + 1 else lo

/-- `Switch.refine_high_bound`. -/
def refine_high_bound (v hi : Int) : Int := if v = hi then hi - 1 else hi

/-- `Switch.validate_jumptable`: check that the actions in `tbl` agree
    with the map `cases` starting at key `n`. -/
def validate_jumptable (cases : ZNMap) : List Nat → Int → Bool
  | [], _ => true
  | act :: rem, n =>
      decide (act = ZNMap.get n cases) && validate_jumptable cases rem (n + 1)

/-- `Switch.validate`: check that comparison tree `t` implements table
    `cases` (with default `default`) for all keys in `[lo, hi]`. -/
def validate (default : Nat) : Table → Comptree → Int → Int → Bool
  | cases, .CTaction act, lo, hi =>
      match cases with
      | [] => decide (act = default)
      | (key1, act1) :: _ =>
          decide (key1 = lo) && decide (lo = hi) && decide (act = act1)
  | cases, .CTifeq pivot act t', lo, hi =>
      decide (0 ≤ pivot) && decide (pivot < modulus) &&
      match split_eq pivot cases with
      | (none, _) => false
      | (some act', others) =>
          decide (act = act') &&
          validate default others t'
            (refine_low_bound pivot lo) (refine_high_bound pivot hi)
  | cases, .CTiflt pivot t1 t2, lo, hi =>
      decide (0 ≤ pivot) && decide (pivot < modulus) &&
      match split_lt pivot cases with
      | (lcases, rcases) =>
          validate default lcases t1 lo (pivot - 1) &&
          validate default rcases t2 pivot hi
  | cases, .CTjumptable ofs sz tbl t', lo, hi =>
      decide (0 ≤ ofs) && decide (ofs < modulus) &&
      decide (0 ≤ sz) && decide (sz < modulus) &&
      decide (ofs + sz ≤ modulus) && decide (sz ≤ list_length_z tbl) &&
      decide (sz < I32.modulus) &&
      match split_between modulus default ofs sz cases with
      | (inside, outside) =>
          validate_jumptable inside tbl ofs &&
          validate default outside t' lo hi

/-- `Switch.validate_switch`. -/
def validate_switch (default : Nat) (cases : Table) (t : Comptree) : Bool :=
  validate modulus default cases t 0 (modulus - 1)

/-! ### Structural properties checked by validation -/

/-- `Switch.wf_comptree`. The Coq `0 <= key < modulus` conjunctions are
    split into two separate hypotheses. -/
inductive wf_comptree : Comptree → Prop where
  | wf_action (act : Nat) : wf_comptree (.CTaction act)
  | wf_ifeq (key : Int) (act : Nat) (cne : Comptree) :
      0 ≤ key → key < modulus → wf_comptree cne →
      wf_comptree (.CTifeq key act cne)
  | wf_iflt (key : Int) (clt cge : Comptree) :
      0 ≤ key → key < modulus → wf_comptree clt → wf_comptree cge →
      wf_comptree (.CTiflt key clt cge)
  | wf_jumptable (ofs sz : Int) (acts : List Nat) (cother : Comptree) :
      0 ≤ ofs → ofs < modulus → 0 ≤ sz → sz < modulus →
      wf_comptree cother →
      wf_comptree (.CTjumptable ofs sz acts cother)

/-- `Switch.validate_wf`: a validated tree is well formed. -/
theorem validate_wf (default : Nat) :
    ∀ (t : Comptree) (cs : Table) (lo hi : Int),
    validate modulus default cs t lo hi = true → wf_comptree modulus t := by
  intro t
  induction t with
  | CTaction act =>
    intro cs lo hi _
    exact .wf_action act
  | CTifeq key act cne ih =>
    intro cs lo hi h
    simp only [validate] at h
    rcases hse : split_eq key cs with ⟨optact, others⟩
    rw [hse] at h
    cases optact with
    | none => simp at h
    | some act' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact .wf_ifeq key act cne h.1.1 h.1.2 (ih others _ _ h.2.2)
  | CTiflt key clt cge ih1 ih2 =>
    intro cs lo hi h
    simp only [validate] at h
    rcases hse : split_lt key cs with ⟨lcs, rcs⟩
    rw [hse] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact .wf_iflt key clt cge h.1.1 h.1.2 (ih1 lcs _ _ h.2.1) (ih2 rcs _ _ h.2.2)
  | CTjumptable ofs sz acts cother ih =>
    intro cs lo hi h
    simp only [validate] at h
    rcases hsb : split_between modulus default ofs sz cs with ⟨ins, outs⟩
    rw [hsb] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩, _⟩, _⟩, _, hval⟩ := h
    exact .wf_jumptable ofs sz acts cother h1 h2 h3 h4 (ih outs _ _ hval)

/-! ### Semantic correctness proof for validation -/

/-- `Switch.split_eq_prop`. Coq's
    `match optact with Some act => act | None => default end` is
    rendered as `optact.getD default`. -/
theorem split_eq_prop (v : Int) (default : Nat) (n : Int) :
    ∀ (cs : Table) {optact : Option Nat} {cs' : Table},
    split_eq n cs = (optact, cs') →
    switch_target v default cs =
      (if v = n then optact.getD default else switch_target v default cs') := by
  intro cs
  induction cs with
  | nil =>
    intro optact cs' h
    simp only [split_eq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    by_cases hv : v = n <;> simp [switch_target, hv]
  | cons kv rem ih =>
    obtain ⟨key, act⟩ := kv
    intro optact cs' h
    simp only [split_eq] at h
    rcases hse : split_eq n rem with ⟨same, others⟩
    rw [hse] at h
    have IH := ih hse
    by_cases hk : key = n
    · rw [if_pos hk] at h
      injection h with h1 h2
      subst h1; subst h2; subst hk
      simp only [switch_target]
      rw [IH]
      by_cases hv : v = key <;> simp [hv]
    · rw [if_neg hk] at h
      injection h with h1 h2
      subst h1; subst h2
      simp only [switch_target]
      rw [IH]
      by_cases hv : v = key
      · subst hv
        simp [hk]
      · by_cases hvn : v = n
        · have hnk : ¬ n = key := fun hc => hk hc.symm
          simp [hvn, hnk]
        · simp [hv, hvn]

/-- `Switch.split_lt_prop`. -/
theorem split_lt_prop (v : Int) (default : Nat) (n : Int) :
    ∀ (cs : Table) {lcases rcases : Table},
    split_lt n cs = (lcases, rcases) →
    switch_target v default cs =
      (if v < n
       then switch_target v default lcases
       else switch_target v default rcases) := by
  intro cs
  induction cs with
  | nil =>
    intro lcs rcs h
    simp only [split_lt, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    by_cases hv : v < n <;> simp [switch_target, hv]
  | cons kv rem ih =>
    obtain ⟨key, act⟩ := kv
    intro lcs rcs h
    simp only [split_lt] at h
    rcases hse : split_lt n rem with ⟨lc, rc⟩
    rw [hse] at h
    have IH := ih hse
    by_cases hk : key < n
    · rw [if_pos hk] at h
      injection h with h1 h2
      subst h1; subst h2
      simp only [switch_target]
      rw [IH]
      by_cases hv : v = key
      · simp [hv, hk]
      · simp [hv]
    · rw [if_neg hk] at h
      injection h with h1 h2
      subst h1; subst h2
      simp only [switch_target]
      rw [IH]
      by_cases hv : v = key
      · simp [hv, hk]
      · by_cases hvn : v < n <;> simp [hv, hvn]

/-- `Switch.split_between_prop`. -/
theorem split_between_prop (v : Int) (default : Nat) (ofs sz : Int) :
    ∀ (cs : Table) {inside : ZNMap} {outside : Table},
    split_between modulus default ofs sz cs = (inside, outside) →
    switch_target v default cs =
      (if (v - ofs) % modulus < sz
       then ZNMap.get v inside
       else switch_target v default outside) := by
  intro cs
  induction cs with
  | nil =>
    intro ins outs h
    simp only [split_between, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    by_cases hv : (v - ofs) % modulus < sz <;> simp [switch_target, hv]
  | cons kv rem ih =>
    obtain ⟨key, act⟩ := kv
    intro ins outs h
    simp only [split_between] at h
    rcases hsb : split_between modulus default ofs sz rem with ⟨ins0, outs0⟩
    rw [hsb] at h
    have IH := ih hsb
    by_cases hk : (key - ofs) % modulus < sz
    · rw [if_pos hk] at h
      injection h with h1 h2
      subst h1; subst h2
      simp only [switch_target]
      rw [IH]
      by_cases hv : v = key
      · subst hv
        simp [hk, ZNMap.gsspec]
      · by_cases hin : (v - ofs) % modulus < sz <;> simp [hv, hin, ZNMap.gsspec]
    · rw [if_neg hk] at h
      injection h with h1 h2
      subst h1; subst h2
      simp only [switch_target]
      rw [IH]
      by_cases hv : v = key
      · subst hv
        simp [hk]
      · by_cases hin : (v - ofs) % modulus < sz <;> simp [hv, hin]

/-- `Switch.validate_jumptable_correct_rec`. -/
theorem validate_jumptable_correct_rec (cases : ZNMap) :
    ∀ (tbl : List Nat) (base v : Int),
    validate_jumptable cases tbl base = true →
    0 ≤ v → v < list_length_z tbl →
    list_nth_z tbl v = some (ZNMap.get (base + v) cases) := by
  intro tbl
  induction tbl with
  | nil =>
    intro base v _ h0 h1
    simp [list_length_z] at h1
    omega
  | cons act rem ih =>
    intro base v h h0 h1
    simp only [validate_jumptable, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hact, hrest⟩ := h
    rw [list_length_z_cons] at h1
    simp only [list_nth_z]
    by_cases hv : v = 0
    · subst hv
      simp [hact]
    · rw [if_neg hv]
      have IH := ih (base + 1) (v - 1) hrest (by omega) (by omega)
      rw [show base + 1 + (v - 1) = base + v by omega] at IH
      exact IH

/-- `Switch.validate_jumptable_correct`. -/
theorem validate_jumptable_correct (modulus_pos : modulus > 0)
    (cases : ZNMap) (tbl : List Nat) (ofs v sz : Int)
    (h : validate_jumptable cases tbl ofs = true)
    (h0 : (v - ofs) % modulus < sz)
    (_h1 : 0 ≤ sz) (h2 : 0 ≤ ofs) (h3 : ofs + sz ≤ modulus)
    (h4 : 0 ≤ v) (h5 : v < modulus)
    (h6 : sz ≤ list_length_z tbl) :
    list_nth_z tbl ((v - ofs) % modulus) = some (ZNMap.get v cases) := by
  have hd0 : 0 ≤ (v - ofs) % modulus := Int.emod_nonneg _ (by omega)
  have hmod : (v - ofs) % modulus = v - ofs := by
    by_cases hle : ofs ≤ v
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · exfalso
      have heq : (v - ofs) % modulus = v - ofs + modulus := by
        rw [← Int.add_emod_right (v - ofs) modulus]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [heq] at h0
      omega
  rw [hmod] at h0 hd0 ⊢
  have IH := validate_jumptable_correct_rec cases tbl ofs (v - ofs) h
    (by omega) (by omega)
  rw [show ofs + (v - ofs) = v by omega] at IH
  exact IH

/-- `Switch.validate_correct_rec`. -/
theorem validate_correct_rec (modulus_pos : modulus > 0)
    (default : Nat) (v : Int) (hv0 : 0 ≤ v) (hv1 : v < modulus) :
    ∀ (t : Comptree) (cs : Table) (lo hi : Int),
    validate modulus default cs t lo hi = true →
    lo ≤ v → v ≤ hi →
    comptree_match modulus v t = some (switch_target v default cs) := by
  intro t
  induction t with
  | CTaction act =>
    intro cs lo hi h hlo hhi
    cases cs with
    | nil =>
      simp only [validate, decide_eq_true_eq] at h
      subst h
      rfl
    | cons kv cs1 =>
      obtain ⟨key1, act1⟩ := kv
      simp only [validate, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hk, hlh⟩, ha⟩ := h
      have hveq : v = key1 := by omega
      simp [comptree_match, switch_target, hveq, ha]
  | CTifeq pivot act t' ih =>
    intro cs lo hi h hlo hhi
    simp only [validate] at h
    rcases hse : split_eq pivot cs with ⟨optact, others⟩
    rw [hse] at h
    cases optact with
    | none => simp at h
    | some act' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hp0, hp1⟩, ha, hval⟩ := h
      simp only [comptree_match]
      rw [split_eq_prop v default pivot cs hse]
      by_cases hvp : v = pivot
      · simp [hvp, ha]
      · simp only [if_neg hvp]
        refine ih others _ _ hval ?_ ?_
        · unfold refine_low_bound
          split <;> omega
        · unfold refine_high_bound
          split <;> omega
  | CTiflt pivot t1 t2 ih1 ih2 =>
    intro cs lo hi h hlo hhi
    simp only [validate] at h
    rcases hse : split_lt pivot cs with ⟨lcs, rcs⟩
    rw [hse] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp0, hp1⟩, hval1, hval2⟩ := h
    simp only [comptree_match]
    rw [split_lt_prop v default pivot cs hse]
    by_cases hvp : v < pivot
    · simp only [if_pos hvp]
      exact ih1 lcs _ _ hval1 hlo (by omega)
    · simp only [if_neg hvp]
      exact ih2 rcs _ _ hval2 (by omega) hhi
  | CTjumptable ofs sz tbl t' ih =>
    intro cs lo hi h hlo hhi
    simp only [validate] at h
    rcases hsb : split_between modulus default ofs sz cs with ⟨ins, outs⟩
    rw [hsb] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hjt, hval⟩ := h
    simp only [comptree_match]
    rw [split_between_prop modulus v default ofs sz cs hsb]
    have hd0 : 0 ≤ (v - ofs) % modulus := Int.emod_nonneg _ (by omega)
    by_cases hin : (v - ofs) % modulus < sz
    · simp only [if_pos hin]
      rw [Int.emod_eq_of_lt hd0 (by omega)]
      exact validate_jumptable_correct modulus modulus_pos ins tbl ofs v sz hjt
        hin h3 h1 h5 hv0 hv1 h6
    · simp only [if_neg hin]
      exact ih outs _ _ hval hlo hhi

/-- `Switch.table_tree_agree`. -/
def table_tree_agree (default : Nat) (cs : Table) (t : Comptree) : Prop :=
  ∀ v, 0 ≤ v → v < modulus →
    comptree_match modulus v t = some (switch_target v default cs)

/-- `Switch.validate_switch_correct`: the correctness theorem for the
    switch validator. -/
theorem validate_switch_correct (modulus_pos : modulus > 0)
    (default : Nat) (t : Comptree) (cs : Table)
    (h : validate_switch modulus default cs t = true) :
    wf_comptree modulus t ∧ table_tree_agree modulus default cs t := by
  refine ⟨validate_wf modulus default t cs 0 (modulus - 1) h, ?_⟩
  intro v h0 h1
  exact validate_correct_rec modulus modulus_pos default v h0 h1 t cs 0
    (modulus - 1) h (by omega) (by omega)

end COMPTREE

end LCC
