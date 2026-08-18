/-
  LCC — Lean C Compiler
  Port of CompCert `backend/RTLgenspec.v`.

  This module gives relational specifications for the executable CminorSel
  to RTL generator and proves that its proof-carrying state computations
  satisfy them.
-/
import LCC.Backend.RTLgen

namespace LCC
namespace RTLgenspec

open RTL CminorSel RTLgen

/-! ## Reasoning about monadic computations -/

/-- `RTLgenspec.bind_inversion`. -/
theorem bind_inversion (f : mon A) (g : A → mon B) (y : B)
    (s₁ s₃ : state) (i : state_incr s₁ s₃)
    (h : RTLgen.bind f g s₁ = .OK y s₃ i) :
    ∃ x s₂ i₁ i₂,
      f s₁ = .OK x s₂ i₁ ∧ g x s₂ = .OK y s₃ i₂ := by
  unfold RTLgen.bind at h
  cases hf : f s₁ with
  | Error msg => simp [hf] at h
  | OK x s₂ i₁ =>
      cases hg : g x s₂ with
      | Error msg => simp [hf, hg] at h
      | OK z s₄ i₂ =>
          simp only [hf, hg] at h
          cases h
          exact ⟨x, s₂, i₁, i₂, rfl, hg⟩

/-- `RTLgenspec.bind2_inversion`. -/
theorem bind2_inversion (f : mon (A × B)) (g : A → B → mon C) (z : C)
    (s₁ s₃ : state) (i : state_incr s₁ s₃)
    (h : bind2 f g s₁ = .OK z s₃ i) :
    ∃ x y s₂ i₁ i₂,
      f s₁ = .OK (x, y) s₂ i₁ ∧ g x y s₂ = .OK z s₃ i₂ := by
  unfold bind2 at h
  obtain ⟨xy, s₂, i₁, i₂, hf, hg⟩ :=
    bind_inversion f (fun xy => g xy.1 xy.2) z s₁ s₃ i h
  exact ⟨xy.1, xy.2, s₂, i₁, i₂, hf, hg⟩

/-! ## Monotonicity and freshness -/

/-- `RTLgenspec.instr_at_incr`. -/
theorem instr_at_incr {s₁ s₂ : state} {n : node} {instr : Instruction}
    (hincr : state_incr s₁ s₂)
    (hat : PTree.get n s₁.st_code = some instr) :
    PTree.get n s₂.st_code = some instr := by
  cases hincr with
  | intro _ _ hcode =>
      rcases hcode n with hnone | heq
      · rw [hat] at hnone
        contradiction
      · rw [heq, hat]

/-- `RTLgenspec.reg_valid`. -/
def reg_valid (r : reg) (s : state) : Prop := Pos.lt r s.st_nextreg

/-- `RTLgenspec.reg_fresh`. -/
def reg_fresh (r : reg) (s : state) : Prop := ¬Pos.lt r s.st_nextreg

/-- `RTLgenspec.valid_fresh_absurd`. -/
theorem valid_fresh_absurd {r : reg} {s : state}
    (hvalid : reg_valid r s) (hfresh : reg_fresh r s) : False :=
  hfresh hvalid

/-- `RTLgenspec.valid_fresh_different`. -/
theorem valid_fresh_different {r₁ r₂ : reg} {s : state}
    (hvalid : reg_valid r₁ s) (hfresh : reg_fresh r₂ s) : r₁ ≠ r₂ := by
  intro heq
  subst r₂
  exact valid_fresh_absurd hvalid hfresh

/-- `RTLgenspec.reg_valid_incr`. -/
theorem reg_valid_incr {r : reg} {s₁ s₂ : state}
    (hincr : state_incr s₁ s₂) (hvalid : reg_valid r s₁) :
    reg_valid r s₂ := by
  cases hincr with
  | intro _ hreg _ => exact Pos.lt_le_trans hvalid hreg

/-- `RTLgenspec.reg_fresh_decr`. -/
theorem reg_fresh_decr {r : reg} {s₁ s₂ : state}
    (hincr : state_incr s₁ s₂) (hfresh : reg_fresh r s₂) :
    reg_fresh r s₁ := by
  intro hvalid
  exact hfresh (reg_valid_incr hincr hvalid)

/-- `RTLgenspec.regs_valid`. -/
def regs_valid (rl : List reg) (s : state) : Prop :=
  ∀ r, r ∈ rl → reg_valid r s

/-- `RTLgenspec.regs_valid_nil`. -/
theorem regs_valid_nil (s : state) : regs_valid [] s := by simp [regs_valid]

/-- `RTLgenspec.regs_valid_cons`. -/
theorem regs_valid_cons {r : reg} {rl : List reg} {s : state}
    (hr : reg_valid r s) (hrs : regs_valid rl s) :
    regs_valid (r :: rl) s := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hr
  · exact hrs x hx

/-- `RTLgenspec.regs_valid_app`. -/
theorem regs_valid_app {rl₁ rl₂ : List reg} {s : state}
    (h₁ : regs_valid rl₁ s) (h₂ : regs_valid rl₂ s) :
    regs_valid (rl₁ ++ rl₂) s := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact h₁ r hr
  · exact h₂ r hr

/-- `RTLgenspec.regs_valid_incr`. -/
theorem regs_valid_incr {s₁ s₂ : state} {rl : List reg}
    (hincr : state_incr s₁ s₂) (hvalid : regs_valid rl s₁) :
    regs_valid rl s₂ := by
  intro r hr
  exact reg_valid_incr hincr (hvalid r hr)

/-- `RTLgenspec.reg_in_map`. -/
def reg_in_map (map : mapping) (r : reg) : Prop :=
  (∃ id, PTree.get id map.map_vars = some r) ∨ r ∈ map.map_letvars

/-- `RTLgenspec.map_valid`. -/
def map_valid (map : mapping) (s : state) : Prop :=
  ∀ r, reg_in_map map r → reg_valid r s

/-- `RTLgenspec.map_valid_incr`. -/
theorem map_valid_incr {s₁ s₂ : state} {map : mapping}
    (hincr : state_incr s₁ s₂) (hvalid : map_valid map s₁) :
    map_valid map s₂ := by
  intro r hr
  exact reg_valid_incr hincr (hvalid r hr)

/-! ## Primitive state operations -/

/-- `RTLgenspec.add_instr_at`. -/
theorem add_instr_at {s₁ s₂ : state} {incr : state_incr s₁ s₂}
    {instr : Instruction} {n : node}
    (h : add_instr instr s₁ = .OK n s₂ incr) :
    PTree.get n s₂.st_code = some instr := by
  unfold add_instr at h
  cases h
  exact PTree.gss s₁.st_nextnode instr s₁.st_code

/-- `RTLgenspec.update_instr_at`. -/
theorem update_instr_at {n : node} {instr : Instruction} {s₁ s₂ : state}
    {incr : state_incr s₁ s₂} {u : Unit}
    (h : update_instr n instr s₁ = .OK u s₂ incr) :
    PTree.get n s₂.st_code = some instr := by
  unfold update_instr at h
  split at h <;> rename_i hlt
  · split at h <;> rename_i hempty
    · cases h
      exact PTree.gss n instr s₁.st_code
    · contradiction
  · contradiction

/-- `RTLgenspec.new_reg_valid`. -/
theorem new_reg_valid {s₁ s₂ : state} {r : reg}
    {incr : state_incr s₁ s₂}
    (h : new_reg s₁ = .OK r s₂ incr) : reg_valid r s₂ := by
  unfold new_reg at h
  cases h
  exact Pos.lt_succ _

/-- `RTLgenspec.new_reg_fresh`. -/
theorem new_reg_fresh {s₁ s₂ : state} {r : reg}
    {incr : state_incr s₁ s₂}
    (h : new_reg s₁ = .OK r s₂ incr) : reg_fresh r s₁ := by
  unfold new_reg at h
  cases h
  exact Pos.lt_irrefl _

/-- `RTLgenspec.new_reg_not_in_map`. -/
theorem new_reg_not_in_map {s₁ s₂ : state} {map : mapping} {r : reg}
    {incr : state_incr s₁ s₂}
    (hnew : new_reg s₁ = .OK r s₂ incr)
    (hmap : map_valid map s₁) : ¬reg_in_map map r := by
  intro hin
  exact valid_fresh_absurd (hmap r hin) (new_reg_fresh hnew)

/-! ## Compilation mappings -/

/-- `RTLgenspec.init_mapping_valid`. -/
theorem init_mapping_valid (s : state) : map_valid init_mapping s := by
  intro r hin
  rcases hin with ⟨id, hget⟩ | hmem
  · simp [init_mapping] at hget
  · simp [init_mapping] at hmem

/-- `RTLgenspec.find_var_in_map`. -/
theorem find_var_in_map {s₁ s₂ : state} {map : mapping} {name : Ident}
    {r : reg} {incr : state_incr s₁ s₂}
    (h : find_var map name s₁ = .OK r s₂ incr) : reg_in_map map r := by
  unfold find_var at h
  cases hget : PTree.get name map.map_vars with
  | none => simp [hget, error] at h
  | some found =>
      simp only [hget, ret] at h
      cases h
      exact Or.inl ⟨name, hget⟩

/-- `RTLgenspec.find_var_valid`. -/
theorem find_var_valid {s₁ s₂ : state} {map : mapping} {name : Ident}
    {r : reg} {incr : state_incr s₁ s₂}
    (hfind : find_var map name s₁ = .OK r s₂ incr)
    (hmap : map_valid map s₁) : reg_valid r s₁ :=
  hmap r (find_var_in_map hfind)

/-- `RTLgenspec.find_letvar_in_map`. -/
theorem find_letvar_in_map {s₁ s₂ : state} {map : mapping} {idx : Nat}
    {r : reg} {incr : state_incr s₁ s₂}
    (h : find_letvar map idx s₁ = .OK r s₂ incr) : reg_in_map map r := by
  unfold find_letvar at h
  cases hget : map.map_letvars[idx]? with
  | none => simp [hget, error] at h
  | some found =>
      simp only [hget, ret] at h
      have hmem : found ∈ map.map_letvars := by
        obtain ⟨bound, heq⟩ := List.getElem?_eq_some_iff.mp hget
        exact heq ▸ List.getElem_mem bound
      cases h
      exact Or.inr hmem

/-- `RTLgenspec.find_letvar_valid`. -/
theorem find_letvar_valid {s₁ s₂ : state} {map : mapping} {idx : Nat}
    {r : reg} {incr : state_incr s₁ s₂}
    (hfind : find_letvar map idx s₁ = .OK r s₂ incr)
    (hmap : map_valid map s₁) : reg_valid r s₁ :=
  hmap r (find_letvar_in_map hfind)

/-- `RTLgenspec.add_var_valid`. -/
theorem add_var_valid {s₁ s₂ : state} {map₁ map₂ : mapping}
    {name : Ident} {r : reg} {incr : state_incr s₁ s₂}
    (hadd : add_var map₁ name s₁ = .OK (r, map₂) s₂ incr)
    (hvalid : map_valid map₁ s₁) :
    reg_valid r s₂ ∧ map_valid map₂ s₂ := by
  unfold add_var at hadd
  obtain ⟨fresh, smid, i₁, i₂, hnew, hret⟩ :=
    bind_inversion new_reg
      (fun r => ret (r, ⟨PTree.set name r map₁.map_vars, map₁.map_letvars⟩))
      (r, map₂) s₁ s₂ incr hadd
  unfold ret at hret
  cases hret
  constructor
  · exact new_reg_valid hnew
  · intro x hx
    rcases hx with ⟨id, hget⟩ | hmem
    · rw [PTree.gsspec] at hget
      by_cases heq : id = name
      · simp [heq] at hget
        cases hget
        exact new_reg_valid hnew
      · simp [heq] at hget
        exact reg_valid_incr i₁ (hvalid x (Or.inl ⟨id, hget⟩))
    · exact reg_valid_incr i₁ (hvalid x (Or.inr hmem))

/-- `RTLgenspec.add_var_find`. -/
theorem add_var_find {s₁ s₂ : state} {map map' : mapping}
    {name : Ident} {r : reg} {incr : state_incr s₁ s₂}
    (hadd : add_var map name s₁ = .OK (r, map') s₂ incr) :
    PTree.get name map'.map_vars = some r := by
  unfold add_var at hadd
  obtain ⟨fresh, smid, i₁, i₂, hnew, hret⟩ :=
    bind_inversion new_reg
      (fun r => ret (r, ⟨PTree.set name r map.map_vars, map.map_letvars⟩))
      (r, map') s₁ s₂ incr hadd
  unfold ret at hret
  cases hret
  exact PTree.gss name r map.map_vars

/-- `RTLgenspec.add_vars_valid`. -/
theorem add_vars_valid (names : List Ident) {s₁ s₂ : state}
    {map₁ map₂ : mapping} {rl : List reg}
    {incr : state_incr s₁ s₂}
    (hadd : add_vars map₁ names s₁ = .OK (rl, map₂) s₂ incr)
    (hvalid : map_valid map₁ s₁) :
    regs_valid rl s₂ ∧ map_valid map₂ s₂ := by
  induction names generalizing s₁ s₂ map₁ map₂ rl with
  | nil =>
      simp only [add_vars, ret] at hadd
      cases hadd
      exact ⟨regs_valid_nil s₁, hvalid⟩
  | cons name names ih =>
      simp only [add_vars] at hadd
      obtain ⟨regs, midmap, smid, i₁, irest, hrest, hnext⟩ :=
        bind2_inversion (add_vars map₁ names)
          (fun regs midmap =>
            RTLgen.bind (add_var midmap name) fun result =>
              ret (result.1 :: regs, result.2))
          (rl, map₂) s₁ s₂ incr hadd
      obtain ⟨result, slast, iadd, iret, hone, hret⟩ :=
        bind_inversion (add_var midmap name)
          (fun result => ret (result.1 :: regs, result.2))
          (rl, map₂) smid s₂ irest hnext
      obtain ⟨hregs, hmidmap⟩ := ih hrest hvalid
      obtain ⟨hr, hmap⟩ := add_var_valid hone hmidmap
      unfold ret at hret
      cases hret
      exact ⟨regs_valid_cons hr (regs_valid_incr iadd hregs), hmap⟩

/-- `RTLgenspec.add_var_letenv`. -/
theorem add_var_letenv {map₁ map₂ : mapping} {id : Ident}
    {s₁ s₂ : state} {r : reg} {incr : state_incr s₁ s₂}
    (hadd : add_var map₁ id s₁ = .OK (r, map₂) s₂ incr) :
    map₂.map_letvars = map₁.map_letvars := by
  unfold add_var at hadd
  obtain ⟨fresh, smid, i₁, i₂, hnew, hret⟩ :=
    bind_inversion new_reg
      (fun r => ret (r, ⟨PTree.set id r map₁.map_vars, map₁.map_letvars⟩))
      (r, map₂) s₁ s₂ incr hadd
  unfold ret at hret
  cases hret
  rfl

/-- `RTLgenspec.add_vars_letenv`. -/
theorem add_vars_letenv (ids : List Ident) {map₁ map₂ : mapping}
    {s₁ s₂ : state} {rl : List reg} {incr : state_incr s₁ s₂}
    (hadd : add_vars map₁ ids s₁ = .OK (rl, map₂) s₂ incr) :
    map₂.map_letvars = map₁.map_letvars := by
  induction ids generalizing map₁ map₂ s₁ s₂ rl with
  | nil =>
      simp only [add_vars, ret] at hadd
      cases hadd
      rfl
  | cons id ids ih =>
      simp only [add_vars] at hadd
      obtain ⟨regs, midmap, smid, i₁, i₂, hrest, hnext⟩ :=
        bind2_inversion (add_vars map₁ ids)
          (fun regs midmap =>
            RTLgen.bind (add_var midmap id) fun result =>
              ret (result.1 :: regs, result.2))
          (rl, map₂) s₁ s₂ incr hadd
      obtain ⟨result, slast, iadd, iret, hone, hret⟩ :=
        bind_inversion (add_var midmap id)
          (fun result => ret (result.1 :: regs, result.2))
          (rl, map₂) smid s₂ i₂ hnext
      unfold ret at hret
      cases hret
      exact (add_var_letenv hone).trans (ih hrest)

/-- `RTLgenspec.add_letvar_valid`. -/
theorem add_letvar_valid {map : mapping} {s : state} {r : reg}
    (hmap : map_valid map s) (hr : reg_valid r s) :
    map_valid (add_letvar map r) s := by
  intro x hx
  rcases hx with ⟨id, hget⟩ | hmem
  · exact hmap x (Or.inl ⟨id, hget⟩)
  · simp only [add_letvar, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact hr
    · exact hmap x (Or.inr hmem)

/-! ## Register allocation -/

/-- `RTLgenspec.alloc_reg_valid`. -/
theorem alloc_reg_valid {a : Expr} {s₁ s₂ : state} {map : mapping}
    {r : reg} {incr : state_incr s₁ s₂}
    (hmap : map_valid map s₁)
    (halloc : alloc_reg map a s₁ = .OK r s₂ incr) : reg_valid r s₂ := by
  cases a <;> simp only [alloc_reg] at halloc
  case Evar => exact reg_valid_incr incr (find_var_valid halloc hmap)
  case Eletvar => exact reg_valid_incr incr (find_letvar_valid halloc hmap)
  all_goals exact new_reg_valid halloc

/-- `RTLgenspec.alloc_reg_fresh_or_in_map`. -/
theorem alloc_reg_fresh_or_in_map {map : mapping} {a : Expr}
    {s s' : state} {r : reg} {incr : state_incr s s'}
    (_hmap : map_valid map s)
    (halloc : alloc_reg map a s = .OK r s' incr) :
    reg_in_map map r ∨ reg_fresh r s := by
  cases a <;> simp only [alloc_reg] at halloc
  case Evar => exact Or.inl (find_var_in_map halloc)
  case Eletvar => exact Or.inl (find_letvar_in_map halloc)
  all_goals exact Or.inr (new_reg_fresh halloc)

/-- `RTLgenspec.alloc_regs_valid`. -/
theorem alloc_regs_valid {args : ExprList} {s₁ s₂ : state}
    {map : mapping} {rl : List reg} {incr : state_incr s₁ s₂}
    (hmap : map_valid map s₁)
    (halloc : alloc_regs map args s₁ = .OK rl s₂ incr) :
    regs_valid rl s₂ := by
  induction args using ExprList.rec
      (motive_1 := fun _ => True) (motive_3 := fun _ => True)
      generalizing s₁ s₂ rl with
  | Enil =>
      simp only [alloc_regs, ret] at halloc
      cases halloc
      exact regs_valid_nil s₁
  | Econs arg rest _ ih =>
      simp only [alloc_regs] at halloc
      obtain ⟨r, smid, i₁, i₂, hhead, htailbind⟩ :=
        bind_inversion (alloc_reg map arg)
          (fun r => RTLgen.bind (alloc_regs map rest) fun rs => ret (r :: rs))
          rl s₁ s₂ incr halloc
      obtain ⟨rs, slast, itail, iret, htail, hret⟩ :=
        bind_inversion (alloc_regs map rest) (fun rs => ret (r :: rs))
          rl smid s₂ i₂ htailbind
      have hr := alloc_reg_valid hmap hhead
      have hmap' := map_valid_incr i₁ hmap
      have hrs := ih hmap' htail
      unfold ret at hret
      cases hret
      exact regs_valid_cons (reg_valid_incr itail hr) hrs
  | _ => trivial

/-- `RTLgenspec.alloc_regs_fresh_or_in_map`. -/
theorem alloc_regs_fresh_or_in_map {map : mapping} {args : ExprList}
    {s s' : state} {rl : List reg} {incr : state_incr s s'}
    (hmap : map_valid map s)
    (halloc : alloc_regs map args s = .OK rl s' incr) :
    ∀ r, r ∈ rl → reg_in_map map r ∨ reg_fresh r s := by
  induction args using ExprList.rec
      (motive_1 := fun _ => True) (motive_3 := fun _ => True)
      generalizing s s' rl with
  | Enil =>
      simp only [alloc_regs, ret] at halloc
      cases halloc
      simp
  | Econs arg rest _ ih =>
      simp only [alloc_regs] at halloc
      obtain ⟨head, smid, i₁, i₂, hhead, htailbind⟩ :=
        bind_inversion (alloc_reg map arg)
          (fun r => RTLgen.bind (alloc_regs map rest) fun rs => ret (r :: rs))
          rl s s' incr halloc
      obtain ⟨tail, slast, itail, iret, htail, hret⟩ :=
        bind_inversion (alloc_regs map rest) (fun rs => ret (head :: rs))
          rl smid s' i₂ htailbind
      unfold ret at hret
      cases hret
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact alloc_reg_fresh_or_in_map hmap hhead
      · rcases ih (map_valid_incr i₁ hmap) htail r hr with hin | hfresh
        · exact Or.inl hin
        · exact Or.inr (reg_fresh_decr i₁ hfresh)
  | _ => trivial

/-- `RTLgenspec.alloc_optreg_valid`. -/
theorem alloc_optreg_valid {dest : Option Ident} {s₁ s₂ : state}
    {map : mapping} {r : reg} {incr : state_incr s₁ s₂}
    (hmap : map_valid map s₁)
    (halloc : alloc_optreg map dest s₁ = .OK r s₂ incr) :
    reg_valid r s₂ := by
  cases dest with
  | none => exact new_reg_valid halloc
  | some id => exact reg_valid_incr incr (find_var_valid halloc hmap)

/-- `RTLgenspec.alloc_optreg_fresh_or_in_map`. -/
theorem alloc_optreg_fresh_or_in_map {map : mapping} {dest : Option Ident}
    {s s' : state} {r : reg} {incr : state_incr s s'}
    (_hmap : map_valid map s)
    (halloc : alloc_optreg map dest s = .OK r s' incr) :
    reg_in_map map r ∨ reg_fresh r s := by
  cases dest with
  | none => exact Or.inr (new_reg_fresh halloc)
  | some id => exact Or.inl (find_var_in_map halloc)

/-! ## Adequate result registers -/

/-- `RTLgenspec.target_reg_ok`. -/
inductive target_reg_ok (map : mapping) (preserved : List reg) :
    Expr → reg → Prop where
  | target_reg_var (id : Ident) (r : reg)
      (hget : PTree.get id map.map_vars = some r) :
      target_reg_ok map preserved (.Evar id) r
  | target_reg_letvar (idx : Nat) (r : reg)
      (hget : map.map_letvars[idx]? = some r) :
      target_reg_ok map preserved (.Eletvar idx) r
  | target_reg_other (a : Expr) (r : reg)
      (hnotmap : ¬reg_in_map map r) (hnotpreserved : r ∉ preserved) :
      target_reg_ok map preserved a r

/-- `RTLgenspec.target_regs_ok`. -/
inductive target_regs_ok (map : mapping) :
    List reg → ExprList → List reg → Prop where
  | target_regs_nil (preserved : List reg) :
      target_regs_ok map preserved .Enil []
  | target_regs_cons (preserved : List reg) (a : Expr) (args : ExprList)
      (r : reg) (regs : List reg)
      (hhead : target_reg_ok map preserved a r)
      (htail : target_regs_ok map (r :: preserved) args regs) :
      target_regs_ok map preserved (.Econs a args) (r :: regs)

/-- `RTLgenspec.target_reg_ok_append`. -/
theorem target_reg_ok_append {map : mapping} {preserved : List reg}
    {a : Expr} {r : reg} (hok : target_reg_ok map preserved a r)
    (pre : List reg)
    (hpre : ∀ r', r' ∈ pre → reg_in_map map r' ∨ r' ≠ r) :
    target_reg_ok map (pre ++ preserved) a r := by
  cases hok with
  | target_reg_var id r hget => exact .target_reg_var id r hget
  | target_reg_letvar idx r hget => exact .target_reg_letvar idx r hget
  | target_reg_other a r hnotmap hnotpreserved =>
      apply target_reg_ok.target_reg_other a r hnotmap
      intro hmem
      rcases List.mem_append.mp hmem with hp | hp
      · rcases hpre r hp with hin | hne
        · exact hnotmap hin
        · exact hne rfl
      · exact hnotpreserved hp

/-- `RTLgenspec.target_reg_ok_cons`. -/
theorem target_reg_ok_cons {map : mapping} {preserved : List reg}
    {a : Expr} {r r' : reg} (hok : target_reg_ok map preserved a r)
    (h : reg_in_map map r' ∨ r' ≠ r) :
    target_reg_ok map (r' :: preserved) a r := by
  change target_reg_ok map ([r'] ++ preserved) a r
  apply target_reg_ok_append hok [r']
  intro x hx
  simp only [List.mem_singleton] at hx
  subst x
  exact h

/-- `RTLgenspec.new_reg_target_ok`. -/
theorem new_reg_target_ok {map : mapping} {preserved : List reg}
    {s₁ s₂ : state} {a : Expr} {r : reg}
    {incr : state_incr s₁ s₂}
    (hmap : map_valid map s₁) (hpreserved : regs_valid preserved s₁)
    (hnew : new_reg s₁ = .OK r s₂ incr) :
    target_reg_ok map preserved a r := by
  apply target_reg_ok.target_reg_other a r (new_reg_not_in_map hnew hmap)
  intro hmem
  exact valid_fresh_absurd (hpreserved r hmem) (new_reg_fresh hnew)

/-- `RTLgenspec.alloc_reg_target_ok`. -/
theorem alloc_reg_target_ok {map : mapping} {preserved : List reg}
    {s₁ s₂ : state} {a : Expr} {r : reg}
    {incr : state_incr s₁ s₂}
    (hmap : map_valid map s₁) (hpreserved : regs_valid preserved s₁)
    (halloc : alloc_reg map a s₁ = .OK r s₂ incr) :
    target_reg_ok map preserved a r := by
  cases a with
  | Evar id =>
      simp only [alloc_reg] at halloc
      unfold find_var at halloc
      cases hget : PTree.get id map.map_vars with
      | none => simp [hget, error] at halloc
      | some found =>
          simp only [hget, ret] at halloc
          cases halloc
          exact .target_reg_var id r hget
  | Eletvar idx =>
      simp only [alloc_reg] at halloc
      unfold find_letvar at halloc
      cases hget : map.map_letvars[idx]? with
      | none => simp [hget, error] at halloc
      | some found =>
          simp only [hget, ret] at halloc
          cases halloc
          exact .target_reg_letvar idx r hget
  | _ => exact new_reg_target_ok hmap hpreserved halloc

/-- `RTLgenspec.alloc_regs_target_ok`. -/
theorem alloc_regs_target_ok {map : mapping} {args : ExprList}
    {preserved : List reg} {s₁ s₂ : state} {regs : List reg}
    {incr : state_incr s₁ s₂}
    (hmap : map_valid map s₁) (hpreserved : regs_valid preserved s₁)
    (halloc : alloc_regs map args s₁ = .OK regs s₂ incr) :
    target_regs_ok map preserved args regs := by
  induction args using ExprList.rec
      (motive_1 := fun _ => True) (motive_3 := fun _ => True)
      generalizing preserved s₁ s₂ regs with
  | Enil =>
      simp only [alloc_regs, ret] at halloc
      cases halloc
      exact .target_regs_nil preserved
  | Econs arg rest _ ih =>
      simp only [alloc_regs] at halloc
      obtain ⟨r, smid, i₁, i₂, hhead, htailbind⟩ :=
        bind_inversion (alloc_reg map arg)
          (fun r => RTLgen.bind (alloc_regs map rest) fun rs => ret (r :: rs))
          regs s₁ s₂ incr halloc
      obtain ⟨rs, slast, itail, iret, htail, hret⟩ :=
        bind_inversion (alloc_regs map rest) (fun rs => ret (r :: rs))
          regs smid s₂ i₂ htailbind
      have hheadok := alloc_reg_target_ok hmap hpreserved hhead
      have hmap' := map_valid_incr i₁ hmap
      have hpreserved' : regs_valid (r :: preserved) smid :=
        regs_valid_cons (alloc_reg_valid hmap hhead)
          (regs_valid_incr i₁ hpreserved)
      have htailok := ih hmap' hpreserved' htail
      unfold ret at hret
      cases hret
      exact .target_regs_cons preserved arg rest r rs hheadok htailok
  | _ => trivial

/-- `RTLgenspec.return_reg_ok`. -/
inductive return_reg_ok : state → mapping → Option reg → Prop where
  | return_reg_ok_none (s : state) (map : mapping) : return_reg_ok s map none
  | return_reg_ok_some (s : state) (map : mapping) (r : reg)
      (hnotmap : ¬reg_in_map map r) (hvalid : reg_valid r s) :
      return_reg_ok s map (some r)

/-- `RTLgenspec.return_reg_ok_incr`. -/
theorem return_reg_ok_incr {s : state} {map : mapping} {rret : Option reg}
    (hok : return_reg_ok s map rret) {s' : state}
    (hincr : state_incr s s') : return_reg_ok s' map rret := by
  cases hok with
  | return_reg_ok_none => exact .return_reg_ok_none s' map
  | return_reg_ok_some r hnot hvalid =>
      exact .return_reg_ok_some s' map r hnot (reg_valid_incr hincr hvalid)

/-- `RTLgenspec.new_reg_return_ok`. -/
theorem new_reg_return_ok {s₁ s₂ : state} {r : reg} {map : mapping}
    {sig : Signature} {incr : state_incr s₁ s₂}
    (hnew : new_reg s₁ = .OK r s₂ incr)
    (hmap : map_valid map s₁) :
    return_reg_ok s₂ map (ret_reg sig r) := by
  unfold ret_reg
  split <;> rename_i hres
  · exact .return_reg_ok_none s₂ map
  · exact .return_reg_ok_some s₂ map r
      (new_reg_not_in_map hnew hmap) (new_reg_valid hnew)

/-! ## Relational specification of translation -/

/-- `RTLgenspec.tr_move`. -/
inductive tr_move (c : code) : node → reg → node → reg → Prop where
  | tr_move_0 (n : node) (r : reg) : tr_move c n r n r
  | tr_move_1 (ns : node) (rs : reg) (nd : node) (rd : reg)
      (hat : PTree.get ns c = some (.Iop .Omove [rs] rd nd)) :
      tr_move c ns rs nd rd

/-- `RTLgenspec.reg_map_ok`. -/
inductive reg_map_ok : mapping → reg → Option Ident → Prop where
  | reg_map_ok_novar (map : mapping) (rd : reg)
      (hnot : ¬reg_in_map map rd) : reg_map_ok map rd none
  | reg_map_ok_somevar (map : mapping) (rd : reg) (id : Ident)
      (hget : PTree.get id map.map_vars = some rd) :
      reg_map_ok map rd (some id)

mutual
  /-- `RTLgenspec.tr_expr`. -/
  inductive tr_expr (c : code) : mapping → List reg → Expr →
      node → node → reg → Option Ident → Prop where
    | tr_Evar (map : mapping) (pr : List reg) (id : Ident)
        (ns nd : node) (r rd : reg) (dst : Option Ident)
        (hget : PTree.get id map.map_vars = some r)
        (hok : (rd = r ∧ dst = none) ∨
          (reg_map_ok map rd dst ∧ rd ∉ pr))
        (hmove : tr_move c ns r nd rd) :
        tr_expr c map pr (.Evar id) ns nd rd dst
    | tr_Eop (map : mapping) (pr : List reg) (op : Operation)
        (args : ExprList) (ns nd : node) (rd : reg) (n₁ : node)
        (rl : List reg)
        (dst : Option Ident)
        (hargs : tr_exprlist c map pr args ns n₁ rl)
        (hat : PTree.get n₁ c = some (.Iop op rl rd nd))
        (hmap : reg_map_ok map rd dst) (hnot : rd ∉ pr) :
        tr_expr c map pr (.Eop op args) ns nd rd dst
    | tr_Eload (map : mapping) (pr : List reg) (chunk : MemoryChunk)
        (addr : Addressing) (args : ExprList) (ns nd : node)
        (rd : reg) (n₁ : node) (rl : List reg) (dst : Option Ident)
        (hargs : tr_exprlist c map pr args ns n₁ rl)
        (hat : PTree.get n₁ c = some (.Iload chunk addr rl rd nd))
        (hmap : reg_map_ok map rd dst) (hnot : rd ∉ pr) :
        tr_expr c map pr (.Eload chunk addr args) ns nd rd dst
    | tr_Econdition (map : mapping) (pr : List reg) (cond : CondExpr)
        (ifso ifnot : Expr) (ns nd : node) (rd : reg)
        (ntrue nfalse : node) (dst : Option Ident)
        (hcond : tr_condition c map pr cond ns ntrue nfalse)
        (htrue : tr_expr c map pr ifso ntrue nd rd dst)
        (hfalse : tr_expr c map pr ifnot nfalse nd rd dst) :
        tr_expr c map pr (.Econdition cond ifso ifnot) ns nd rd dst
    | tr_Elet (map : mapping) (pr : List reg) (bound body : Expr)
        (ns nd : node) (rd : reg) (n₁ : node) (r : reg)
        (dst : Option Ident) (hnot : ¬reg_in_map map r)
        (hbound : tr_expr c map pr bound ns n₁ r none)
        (hbody : tr_expr c (add_letvar map r) pr body n₁ nd rd dst) :
        tr_expr c map pr (.Elet bound body) ns nd rd dst
    | tr_Eletvar (map : mapping) (pr : List reg) (idx : Nat)
        (ns nd : node) (rd r : reg) (dst : Option Ident)
        (hget : map.map_letvars[idx]? = some r)
        (hok : (rd = r ∧ dst = none) ∨
          (reg_map_ok map rd dst ∧ rd ∉ pr))
        (hmove : tr_move c ns r nd rd) :
        tr_expr c map pr (.Eletvar idx) ns nd rd dst
    | tr_Ebuiltin (map : mapping) (pr : List reg) (ef : ExternalFunction)
        (args : ExprList) (ns nd : node) (rd : reg) (dst : Option Ident)
        (n₁ : node) (rl : List reg)
        (hargs : tr_exprlist c map pr args ns n₁ rl)
        (hat : PTree.get n₁ c =
          some (.Ibuiltin ef (rl.map .BA) (.BR rd) nd))
        (hmap : reg_map_ok map rd dst) (hnot : rd ∉ pr) :
        tr_expr c map pr (.Ebuiltin ef args) ns nd rd dst
    | tr_Eexternal (map : mapping) (pr : List reg) (id : Ident)
        (sg : Signature) (args : ExprList) (ns nd : node) (rd : reg)
        (dst : Option Ident) (n₁ : node) (rl : List reg)
        (hargs : tr_exprlist c map pr args ns n₁ rl)
        (hat : PTree.get n₁ c = some (.Icall sg (.inr id) rl rd nd))
        (hmap : reg_map_ok map rd dst) (hnot : rd ∉ pr) :
        tr_expr c map pr (.Eexternal id sg args) ns nd rd dst

  /-- `RTLgenspec.tr_condition`. -/
  inductive tr_condition (c : code) : mapping → List reg → CondExpr →
      node → node → node → Prop where
    | tr_CEcond (map : mapping) (pr : List reg) (cond : Condition)
        (args : ExprList) (ns ntrue nfalse n₁ : node) (rl : List reg)
        (hargs : tr_exprlist c map pr args ns n₁ rl)
        (hat : PTree.get n₁ c = some (.Icond cond rl ntrue nfalse)) :
        tr_condition c map pr (.CEcond cond args) ns ntrue nfalse
    | tr_CEcondition (map : mapping) (pr : List reg)
        (cond ifso ifnot : CondExpr) (ns ntrue nfalse n₂ n₃ : node)
        (hcond : tr_condition c map pr cond ns n₂ n₃)
        (htrue : tr_condition c map pr ifso n₂ ntrue nfalse)
        (hfalse : tr_condition c map pr ifnot n₃ ntrue nfalse) :
        tr_condition c map pr (.CEcondition cond ifso ifnot) ns ntrue nfalse
    | tr_CElet (map : mapping) (pr : List reg) (bound : Expr)
        (body : CondExpr) (ns ntrue nfalse : node) (r : reg) (n₁ : node)
        (hnot : ¬reg_in_map map r)
        (hbound : tr_expr c map pr bound ns n₁ r none)
        (hbody : tr_condition c (add_letvar map r) pr body n₁ ntrue nfalse) :
        tr_condition c map pr (.CElet bound body) ns ntrue nfalse

  /-- `RTLgenspec.tr_exprlist`. -/
  inductive tr_exprlist (c : code) : mapping → List reg → ExprList →
      node → node → List reg → Prop where
    | tr_Enil (map : mapping) (pr : List reg) (n : node) :
        tr_exprlist c map pr .Enil n n []
    | tr_Econs (map : mapping) (pr : List reg) (head : Expr)
        (tail : ExprList) (ns nd : node) (r : reg) (rl : List reg)
        (n₁ : node) (hhead : tr_expr c map pr head ns n₁ r none)
        (htail : tr_exprlist c map (r :: pr) tail n₁ nd rl) :
        tr_exprlist c map pr (.Econs head tail) ns nd (r :: rl)
end

/-- `RTLgenspec.tr_jumptable`. -/
def tr_jumptable (exits : List node) (table : List Nat)
    (translated : List node) : Prop :=
  ∀ value action, list_nth_z table value = some action →
    ∃ n, list_nth_z translated value = some n ∧ exits[action]? = some n

/-- `RTLgenspec.tr_exitexpr`. -/
inductive tr_exitexpr (c : code) :
    mapping → ExitExpr → node → List node → Prop where
  | tr_XEcond (map : mapping) (depth : Nat) (n : node) (exits : List node)
      (hget : exits[depth]? = some n) :
      tr_exitexpr c map (.XEexit depth) n exits
  | tr_XEjumptable (map : mapping) (arg : Expr) (table : List Nat)
      (ns : node) (exits : List node) (n₁ : node) (r : reg)
      (table' : List node) (htable : tr_jumptable exits table table')
      (harg : tr_expr c map [] arg ns n₁ r none)
      (hat : PTree.get n₁ c = some (.Ijumptable r table')) :
      tr_exitexpr c map (.XEjumptable arg table) ns exits
  | tr_XEcondition (map : mapping) (cond : CondExpr)
      (ifso ifnot : ExitExpr) (ns : node) (exits : List node)
      (ntrue nfalse : node)
      (hcond : tr_condition c map [] cond ns ntrue nfalse)
      (htrue : tr_exitexpr c map ifso ntrue exits)
      (hfalse : tr_exitexpr c map ifnot nfalse exits) :
      tr_exitexpr c map (.XEcondition cond ifso ifnot) ns exits
  | tr_XElet (map : mapping) (bound : Expr) (body : ExitExpr)
      (ns : node) (exits : List node) (r : reg) (n₁ : node)
      (hnot : ¬reg_in_map map r)
      (hbound : tr_expr c map [] bound ns n₁ r none)
      (hbody : tr_exitexpr c (add_letvar map r) body n₁ exits) :
      tr_exitexpr c map (.XElet bound body) ns exits

/-- `RTLgenspec.tr_builtin_res`. -/
inductive tr_builtin_res : mapping → BuiltinRes Ident → BuiltinRes reg → Prop where
  | tr_builtin_res_var (map : mapping) (id : Ident) (r : reg)
      (hget : PTree.get id map.map_vars = some r) :
      tr_builtin_res map (.BR id) (.BR r)
  | tr_builtin_res_none (map : mapping) :
      tr_builtin_res map .BR_none .BR_none
  | tr_builtin_res_fresh (map : mapping) (r : reg)
      (hnot : ¬reg_in_map map r) :
      tr_builtin_res map .BR_none (.BR r)

/-- `RTLgenspec.tr_stmt`. -/
inductive tr_stmt (c : code) (map : mapping) : Stmt → node → node →
    List node → labelmap → node → Option reg → Prop where
  | tr_Sskip (ns : node) (exits : List node) (gotos : labelmap)
      (nret : node) (rret : Option reg) :
      tr_stmt c map .Sskip ns ns exits gotos nret rret
  | tr_Sassign (id : Ident) (rhs : Expr) (ns nd : node)
      (exits : List node) (gotos : labelmap) (nret : node)
      (rret : Option reg) (r : reg)
      (hget : PTree.get id map.map_vars = some r)
      (hrhs : tr_expr c map [] rhs ns nd r (some id)) :
      tr_stmt c map (.Sassign id rhs) ns nd exits gotos nret rret
  | tr_Sstore (chunk : MemoryChunk) (addr : Addressing) (args : ExprList)
      (rhs : Expr) (ns nd : node) (exits : List node) (gotos : labelmap)
      (nret : node) (rret : Option reg) (src : reg) (n₁ : node)
      (rl : List reg) (n₂ : node)
      (hargs : tr_exprlist c map [] args ns n₁ rl)
      (hrhs : tr_expr c map rl rhs n₁ n₂ src none)
      (hat : PTree.get n₂ c = some (.Istore chunk addr rl src nd)) :
      tr_stmt c map (.Sstore chunk addr args rhs) ns nd exits gotos nret rret
  | tr_Scall (dest : Option Ident) (sig : Signature) (fn : Expr)
      (args : ExprList) (ns nd : node) (exits : List node) (gotos : labelmap)
      (nret : node) (rret : Option reg) (dst : reg) (n₁ : node)
      (rfn : reg) (n₂ : node) (rargs : List reg)
      (hfn : tr_expr c map [] fn ns n₁ rfn none)
      (hargs : tr_exprlist c map [rfn] args n₁ n₂ rargs)
      (hat : PTree.get n₂ c = some (.Icall sig (.inl rfn) rargs dst nd))
      (hdst : reg_map_ok map dst dest) :
      tr_stmt c map (.Scall dest sig (.inl fn) args) ns nd exits gotos nret rret
  | tr_Scall_imm (dest : Option Ident) (sig : Signature) (id : Ident)
      (args : ExprList) (ns nd : node) (exits : List node) (gotos : labelmap)
      (nret : node) (rret : Option reg) (dst : reg) (n₂ : node)
      (rargs : List reg)
      (hargs : tr_exprlist c map [] args ns n₂ rargs)
      (hat : PTree.get n₂ c = some (.Icall sig (.inr id) rargs dst nd))
      (hdst : reg_map_ok map dst dest) :
      tr_stmt c map (.Scall dest sig (.inr id) args) ns nd exits gotos nret rret
  | tr_Stailcall (sig : Signature) (fn : Expr) (args : ExprList)
      (ns nd : node) (exits : List node) (gotos : labelmap) (nret : node)
      (rret : Option reg) (n₁ : node) (rfn : reg) (n₂ : node)
      (rargs : List reg) (hfn : tr_expr c map [] fn ns n₁ rfn none)
      (hargs : tr_exprlist c map [rfn] args n₁ n₂ rargs)
      (hat : PTree.get n₂ c = some (.Itailcall sig (.inl rfn) rargs)) :
      tr_stmt c map (.Stailcall sig (.inl fn) args) ns nd exits gotos nret rret
  | tr_Stailcall_imm (sig : Signature) (id : Ident) (args : ExprList)
      (ns nd : node) (exits : List node) (gotos : labelmap) (nret : node)
      (rret : Option reg) (n₂ : node) (rargs : List reg)
      (hargs : tr_exprlist c map [] args ns n₂ rargs)
      (hat : PTree.get n₂ c = some (.Itailcall sig (.inr id) rargs)) :
      tr_stmt c map (.Stailcall sig (.inr id) args) ns nd exits gotos nret rret
  | tr_Sbuiltin (result : BuiltinRes Ident) (ef : ExternalFunction)
      (args : List (BuiltinArg Expr)) (ns nd : node) (exits : List node)
      (gotos : labelmap) (nret : node) (rret : Option reg)
      (result' : BuiltinRes reg) (n₁ : node) (rargs : List reg)
      (hargs : tr_exprlist c map []
        (exprlist_of_expr_list (params_of_builtin_args args)) ns n₁ rargs)
      (hat : PTree.get n₁ c =
        some (.Ibuiltin ef (convert_builtin_args args rargs) result' nd))
      (hresult : tr_builtin_res map result result') :
      tr_stmt c map (.Sbuiltin result ef args) ns nd exits gotos nret rret
  | tr_Sseq (first second : Stmt) (ns nd : node) (exits : List node)
      (gotos : labelmap) (nret : node) (rret : Option reg) (n : node)
      (hsecond : tr_stmt c map second n nd exits gotos nret rret)
      (hfirst : tr_stmt c map first ns n exits gotos nret rret) :
      tr_stmt c map (.Sseq first second) ns nd exits gotos nret rret
  | tr_Sifthenelse (cond : CondExpr) (ifso ifnot : Stmt)
      (ns nd : node) (exits : List node) (gotos : labelmap) (nret : node)
      (rret : Option reg) (ntrue nfalse : node)
      (htrue : tr_stmt c map ifso ntrue nd exits gotos nret rret)
      (hfalse : tr_stmt c map ifnot nfalse nd exits gotos nret rret)
      (hcond : tr_condition c map [] cond ns ntrue nfalse) :
      tr_stmt c map (.Sifthenelse cond ifso ifnot) ns nd exits gotos nret rret
  | tr_Sloop (body : Stmt) (ns nd : node) (exits : List node)
      (gotos : labelmap) (nret : node) (rret : Option reg)
      (nloop nend : node)
      (hbody : tr_stmt c map body nloop nend exits gotos nret rret)
      (hstart : PTree.get ns c = some (.Inop nloop))
      (hend : PTree.get nend c = some (.Inop nloop)) :
      tr_stmt c map (.Sloop body) ns nd exits gotos nret rret
  | tr_Sblock (body : Stmt) (ns nd : node) (exits : List node)
      (gotos : labelmap) (nret : node) (rret : Option reg)
      (hbody : tr_stmt c map body ns nd (nd :: exits) gotos nret rret) :
      tr_stmt c map (.Sblock body) ns nd exits gotos nret rret
  | tr_Sexit (depth : Nat) (ns nd : node) (exits : List node)
      (gotos : labelmap) (nret : node) (rret : Option reg)
      (hget : exits[depth]? = some ns) :
      tr_stmt c map (.Sexit depth) ns nd exits gotos nret rret
  | tr_Sswitch (arg : ExitExpr) (ns nd : node) (exits : List node)
      (gotos : labelmap) (nret : node) (rret : Option reg)
      (harg : tr_exitexpr c map arg ns exits) :
      tr_stmt c map (.Sswitch arg) ns nd exits gotos nret rret
  | tr_Sreturn_none (nret nd : node) (exits : List node)
      (gotos : labelmap) (rret : Option reg) :
      tr_stmt c map (.Sreturn none) nret nd exits gotos nret rret
  | tr_Sreturn_some (arg : Expr) (ns nd : node) (exits : List node)
      (gotos : labelmap) (nret : node) (rret : reg)
      (harg : tr_expr c map [] arg ns nret rret none) :
      tr_stmt c map (.Sreturn (some arg)) ns nd exits gotos nret (some rret)
  | tr_Slabel (label : Label) (body : Stmt) (ns nd : node)
      (exits : List node) (gotos : labelmap) (nret : node)
      (rret : Option reg) (n : node) (hlabel : PTree.get label gotos = some n)
      (hat : PTree.get n c = some (.Inop ns))
      (hbody : tr_stmt c map body ns nd exits gotos nret rret) :
      tr_stmt c map (.Slabel label body) ns nd exits gotos nret rret
  | tr_Sgoto (label : Label) (ns nd : node) (exits : List node)
      (gotos : labelmap) (nret : node) (rret : Option reg)
      (hlabel : PTree.get label gotos = some ns) :
      tr_stmt c map (.Sgoto label) ns nd exits gotos nret rret

/-- `RTLgenspec.tr_function`. -/
inductive tr_function : CminorSel.Function → RTL.Function → Prop where
  | tr_function_intro (f : CminorSel.Function) (code : RTL.code)
      (rparams : List reg) (map₁ : mapping) (s₀ s₁ : state)
      (i₁ : state_incr s₀ s₁) (rvars : List reg) (map₂ : mapping)
      (s₂ : state) (i₂ : state_incr s₁ s₂) (entry : node)
      (gotos : labelmap) (nret : node) (rret : reg) (result : Option reg)
      (hparams : add_vars init_mapping f.fn_params s₀ =
        .OK (rparams, map₁) s₁ i₁)
      (hvars : add_vars map₁ f.fn_vars s₁ =
        .OK (rvars, map₂) s₂ i₂)
      (hresult : result = ret_reg f.fn_sig rret)
      (hbody : tr_stmt code map₂ f.fn_body entry nret [] gotos nret result)
      (hreturn : PTree.get nret code = some (.Ireturn result)) :
      tr_function f
        { fn_sig := f.fn_sig
          fn_params := rparams
          fn_stacksize := f.fn_stackspace
          fn_code := code
          fn_entrypoint := entry }

/-! ## Correctness of the translation functions -/

/-- `RTLgenspec.tr_move_incr`. -/
theorem tr_move_incr {s₁ s₂ : state} (hincr : state_incr s₁ s₂)
    {ns : node} {rs : reg} {nd : node} {rd : reg}
    (hmove : tr_move s₁.st_code ns rs nd rd) :
    tr_move s₂.st_code ns rs nd rd := by
  cases hmove with
  | tr_move_0 => exact .tr_move_0 _ _
  | tr_move_1 nd rd hat =>
      exact .tr_move_1 _ _ nd rd (instr_at_incr hincr hat)

mutual
  /-- `RTLgenspec.tr_expr_incr`. -/
  theorem tr_expr_incr {s₁ s₂ : state} (hincr : state_incr s₁ s₂)
      {map : mapping} {pr : List reg} {a : Expr} {ns nd : node}
      {rd : reg} {dst : Option Ident}
      (h : tr_expr s₁.st_code map pr a ns nd rd dst) :
      tr_expr s₂.st_code map pr a ns nd rd dst := by
    cases h with
    | tr_Evar _ _ id _ _ r _ _ hget hok hmove =>
        exact .tr_Evar _ _ _ _ _ r _ _ hget hok
          (tr_move_incr hincr hmove)
    | tr_Eop _ _ op args _ _ _ n₁ rl _ hargs hat hmap hnot =>
        exact .tr_Eop _ _ _ _ _ _ _ n₁ rl _
          (tr_exprlist_incr hincr hargs) (instr_at_incr hincr hat) hmap hnot
    | tr_Eload _ _ chunk addr args _ _ _ n₁ rl _ hargs hat hmap hnot =>
        exact .tr_Eload _ _ _ _ _ _ _ _ n₁ rl _
          (tr_exprlist_incr hincr hargs) (instr_at_incr hincr hat) hmap hnot
    | tr_Econdition _ _ cond ifso ifnot _ _ _ ntrue nfalse _ hcond htrue hfalse =>
        exact .tr_Econdition _ _ _ _ _ _ _ _ ntrue nfalse _
          (tr_condition_incr hincr hcond) (tr_expr_incr hincr htrue)
          (tr_expr_incr hincr hfalse)
    | tr_Elet _ _ bound body _ _ _ n₁ r _ hnot hbound hbody =>
        exact .tr_Elet _ _ _ _ _ _ _ n₁ r _ hnot
          (tr_expr_incr hincr hbound) (tr_expr_incr hincr hbody)
    | tr_Eletvar _ _ idx _ _ _ r _ hget hok hmove =>
        exact .tr_Eletvar _ _ _ _ _ _ r _ hget hok
          (tr_move_incr hincr hmove)
    | tr_Ebuiltin _ _ ef args _ _ _ _ n₁ rl hargs hat hmap hnot =>
        exact .tr_Ebuiltin _ _ _ _ _ _ _ _ n₁ rl
          (tr_exprlist_incr hincr hargs) (instr_at_incr hincr hat) hmap hnot
    | tr_Eexternal _ _ id sg args _ _ _ _ n₁ rl hargs hat hmap hnot =>
        exact .tr_Eexternal _ _ _ _ _ _ _ _ _ n₁ rl
          (tr_exprlist_incr hincr hargs) (instr_at_incr hincr hat) hmap hnot

  /-- `RTLgenspec.tr_condition_incr`. -/
  theorem tr_condition_incr {s₁ s₂ : state}
      (hincr : state_incr s₁ s₂) {map : mapping} {pr : List reg}
      {a : CondExpr} {ns ntrue nfalse : node}
      (h : tr_condition s₁.st_code map pr a ns ntrue nfalse) :
      tr_condition s₂.st_code map pr a ns ntrue nfalse := by
    cases h with
    | tr_CEcond _ _ cond args _ _ _ n₁ rl hargs hat =>
        exact .tr_CEcond _ _ _ _ _ _ _ n₁ rl
          (tr_exprlist_incr hincr hargs) (instr_at_incr hincr hat)
    | tr_CEcondition _ _ cond ifso ifnot _ _ _ n₂ n₃ hcond htrue hfalse =>
        exact .tr_CEcondition _ _ _ _ _ _ _ _ n₂ n₃
          (tr_condition_incr hincr hcond) (tr_condition_incr hincr htrue)
          (tr_condition_incr hincr hfalse)
    | tr_CElet _ _ bound body _ _ _ r n₁ hnot hbound hbody =>
        exact .tr_CElet _ _ _ _ _ _ _ r n₁ hnot
          (tr_expr_incr hincr hbound) (tr_condition_incr hincr hbody)

  /-- `RTLgenspec.tr_exprlist_incr`. -/
  theorem tr_exprlist_incr {s₁ s₂ : state}
      (hincr : state_incr s₁ s₂) {map : mapping} {pr : List reg}
      {al : ExprList} {ns nd : node} {rl : List reg}
      (h : tr_exprlist s₁.st_code map pr al ns nd rl) :
      tr_exprlist s₂.st_code map pr al ns nd rl := by
    cases h with
    | tr_Enil => exact .tr_Enil _ _ _
    | tr_Econs _ _ head tail _ _ r rl n₁ hhead htail =>
        exact .tr_Econs _ _ _ _ _ _ r rl n₁
          (tr_expr_incr hincr hhead) (tr_exprlist_incr hincr htail)
end

/-- `RTLgenspec.add_move_charact`. -/
theorem add_move_charact {s s' : state} {ns nd : node} {rs rd : reg}
    {incr : state_incr s s'}
    (h : add_move rs rd nd s = .OK ns s' incr) :
    tr_move s'.st_code ns rs nd rd := by
  unfold add_move at h
  split at h <;> rename_i heq
  · unfold ret at h
    cases h
    subst rs
    exact .tr_move_0 _ _
  · exact .tr_move_1 ns rs nd rd (add_instr_at h)

private theorem find_var_charact {map : mapping} {id : Ident}
    {s s' : state} {r : reg} {incr : state_incr s s'}
    (h : find_var map id s = .OK r s' incr) :
    PTree.get id map.map_vars = some r := by
  unfold find_var at h
  cases hget : PTree.get id map.map_vars with
  | none => simp [hget, error] at h
  | some found =>
    simp only [hget] at h
    unfold ret at h
    cases h
    rfl

private theorem find_letvar_charact {map : mapping} {idx : Nat}
    {s s' : state} {r : reg} {incr : state_incr s s'}
    (h : find_letvar map idx s = .OK r s' incr) :
    map.map_letvars[idx]? = some r := by
  unfold find_letvar at h
  cases hget : map.map_letvars[idx]? with
  | none => simp [hget, error] at h
  | some found =>
    simp only [hget] at h
    unfold ret at h
    cases h
    rfl

mutual
  /-- `RTLgenspec.transl_expr_charact`. -/
  theorem transl_expr_charact {a : Expr} {map : mapping} {rd : reg}
      {nd : node} {s s' : state} {ns : node} {pr : List reg}
      {incr : state_incr s s'}
      (htrans : transl_expr map a rd nd s = .OK ns s' incr)
      (hmap : map_valid map s) (hok : target_reg_ok map pr a rd)
      (hpr : regs_valid pr s) (hrd : reg_valid rd s) :
      tr_expr s'.st_code map pr a ns nd rd none := by
    cases a with
    | Evar id =>
        simp only [transl_expr] at htrans
        obtain ⟨r, smid, i₁, i₂, hfind, hmove⟩ :=
          bind_inversion (find_var map id) (fun r => add_move r rd nd)
            ns s s' incr htrans
        have hget := find_var_charact hfind
        refine .tr_Evar map pr id ns nd r rd none hget ?_
          (add_move_charact hmove)
        cases hok with
        | target_reg_var _ _ hdst =>
            exact Or.inl ⟨Option.some.inj (hdst.symm.trans hget), rfl⟩
        | target_reg_other _ _ hnotmap hnotpr =>
            exact Or.inr ⟨.reg_map_ok_novar map rd hnotmap, hnotpr⟩
    | Eop op args =>
        simp only [transl_expr] at htrans
        obtain ⟨regs, s₀, i₀, irest, halloc, hrest⟩ :=
          bind_inversion (alloc_regs map args)
            (fun regs => RTLgen.bind
              (add_instr (.Iop op regs rd nd))
              (fun first => transl_exprlist map args regs first))
            ns s s' incr htrans
        obtain ⟨first, s₁, i₁, i₂, hadd, hargs⟩ :=
          bind_inversion (add_instr (.Iop op regs rd nd))
            (fun first => transl_exprlist map args regs first)
            ns s₀ s' irest hrest
        cases hok with
        | target_reg_other _ _ hnotmap hnotpr =>
            have h₀₁ := state_incr_trans i₀ i₁
            have hargs' := transl_exprlist_charact hargs
              (map_valid_incr h₀₁ hmap)
              (alloc_regs_target_ok hmap hpr halloc)
              (regs_valid_incr h₀₁ hpr)
              (regs_valid_incr i₁ (alloc_regs_valid hmap halloc))
            exact .tr_Eop map pr op args ns nd rd first regs none hargs'
              (instr_at_incr i₂ (add_instr_at hadd))
              (.reg_map_ok_novar map rd hnotmap) hnotpr
    | Eload chunk addr args =>
        simp only [transl_expr] at htrans
        obtain ⟨regs, s₀, i₀, irest, halloc, hrest⟩ :=
          bind_inversion (alloc_regs map args)
            (fun regs => RTLgen.bind
              (add_instr (.Iload chunk addr regs rd nd))
              (fun first => transl_exprlist map args regs first))
            ns s s' incr htrans
        obtain ⟨first, s₁, i₁, i₂, hadd, hargs⟩ :=
          bind_inversion (add_instr (.Iload chunk addr regs rd nd))
            (fun first => transl_exprlist map args regs first)
            ns s₀ s' irest hrest
        cases hok with
        | target_reg_other _ _ hnotmap hnotpr =>
            have h₀₁ := state_incr_trans i₀ i₁
            have hargs' := transl_exprlist_charact hargs
              (map_valid_incr h₀₁ hmap)
              (alloc_regs_target_ok hmap hpr halloc)
              (regs_valid_incr h₀₁ hpr)
              (regs_valid_incr i₁ (alloc_regs_valid hmap halloc))
            exact .tr_Eload map pr chunk addr args ns nd rd first regs none
              hargs' (instr_at_incr i₂ (add_instr_at hadd))
              (.reg_map_ok_novar map rd hnotmap) hnotpr
    | Econdition cond ifso ifnot =>
        simp only [transl_expr] at htrans
        obtain ⟨nfalse, s₀, i₀, irest, hfalse, hrest⟩ :=
          bind_inversion (transl_expr map ifnot rd nd)
            (fun nfalse => RTLgen.bind (transl_expr map ifso rd nd)
              (fun ntrue => transl_condexpr map cond ntrue nfalse))
            ns s s' incr htrans
        obtain ⟨ntrue, s₁, i₁, i₂, htrue, hcond⟩ :=
          bind_inversion (transl_expr map ifso rd nd)
            (fun ntrue => transl_condexpr map cond ntrue nfalse)
            ns s₀ s' irest hrest
        cases hok with
        | target_reg_other _ _ hnotmap hnotpr =>
            have h₀₁ := state_incr_trans i₀ i₁
            have hcond' := transl_condexpr_charact hcond
              (map_valid_incr h₀₁ hmap)
              (regs_valid_incr h₀₁ hpr)
            have htrue' := transl_expr_charact htrue
              (map_valid_incr i₀ hmap)
              (target_reg_ok.target_reg_other ifso rd hnotmap hnotpr)
              (regs_valid_incr i₀ hpr) (reg_valid_incr i₀ hrd)
            have hfalse' := transl_expr_charact hfalse hmap
              (target_reg_ok.target_reg_other ifnot rd hnotmap hnotpr) hpr hrd
            exact .tr_Econdition map pr cond ifso ifnot ns nd rd ntrue nfalse
              none hcond' (tr_expr_incr i₂ htrue')
              (tr_expr_incr (state_incr_trans i₁ i₂) hfalse')
    | Elet bound body =>
        simp only [transl_expr] at htrans
        obtain ⟨r, s₀, i₀, irest, hnew, hrest⟩ :=
          bind_inversion new_reg
            (fun r => RTLgen.bind
              (transl_expr (add_letvar map r) body rd nd)
              (fun nbody => transl_expr map bound r nbody))
            ns s s' incr htrans
        obtain ⟨nbody, s₁, i₁, i₂, hbody, hbound⟩ :=
          bind_inversion (transl_expr (add_letvar map r) body rd nd)
            (fun nbody => transl_expr map bound r nbody)
            ns s₀ s' irest hrest
        cases hok with
        | target_reg_other _ _ hrdnotmap hrdnotpr =>
            have hr₀ := new_reg_valid hnew
            have hmap₀ : map_valid (add_letvar map r) s₀ :=
              add_letvar_valid (map_valid_incr i₀ hmap) hr₀
            have hrdnot : ¬reg_in_map (add_letvar map r) rd := by
              intro hin
              rcases hin with hvar | hlet
              · exact hrdnotmap (Or.inl hvar)
              · simp only [add_letvar, List.mem_cons] at hlet
                rcases hlet with heq | htail
                · subst rd
                  exact valid_fresh_absurd hrd (new_reg_fresh hnew)
                · exact hrdnotmap (Or.inr htail)
            have hbody' := transl_expr_charact hbody hmap₀
              (target_reg_ok.target_reg_other body rd hrdnot hrdnotpr)
              (regs_valid_incr i₀ hpr) (reg_valid_incr i₀ hrd)
            have h₀₁ := state_incr_trans i₀ i₁
            have hbound' := transl_expr_charact hbound
              (map_valid_incr h₀₁ hmap)
              (new_reg_target_ok hmap hpr hnew)
              (regs_valid_incr h₀₁ hpr) (reg_valid_incr i₁ hr₀)
            exact .tr_Elet map pr bound body ns nd rd nbody r none
              (new_reg_not_in_map hnew hmap) hbound'
              (tr_expr_incr i₂ hbody')
    | Eletvar idx =>
        simp only [transl_expr] at htrans
        obtain ⟨r, smid, i₁, i₂, hfind, hmove⟩ :=
          bind_inversion (find_letvar map idx) (fun r => add_move r rd nd)
            ns s s' incr htrans
        have hget := find_letvar_charact hfind
        refine .tr_Eletvar map pr idx ns nd rd r none hget ?_
          (add_move_charact hmove)
        cases hok with
        | target_reg_letvar _ _ hdst =>
            exact Or.inl ⟨Option.some.inj (hdst.symm.trans hget), rfl⟩
        | target_reg_other _ _ hnotmap hnotpr =>
            exact Or.inr ⟨.reg_map_ok_novar map rd hnotmap, hnotpr⟩
    | Ebuiltin ef args =>
        simp only [transl_expr] at htrans
        obtain ⟨regs, s₀, i₀, irest, halloc, hrest⟩ :=
          bind_inversion (alloc_regs map args)
            (fun regs => RTLgen.bind
              (add_instr (.Ibuiltin ef (regs.map .BA) (.BR rd) nd))
              (fun first => transl_exprlist map args regs first))
            ns s s' incr htrans
        obtain ⟨first, s₁, i₁, i₂, hadd, hargs⟩ :=
          bind_inversion
            (add_instr (.Ibuiltin ef (regs.map .BA) (.BR rd) nd))
            (fun first => transl_exprlist map args regs first)
            ns s₀ s' irest hrest
        cases hok with
        | target_reg_other _ _ hnotmap hnotpr =>
            have h₀₁ := state_incr_trans i₀ i₁
            have hargs' := transl_exprlist_charact hargs
              (map_valid_incr h₀₁ hmap)
              (alloc_regs_target_ok hmap hpr halloc)
              (regs_valid_incr h₀₁ hpr)
              (regs_valid_incr i₁ (alloc_regs_valid hmap halloc))
            exact .tr_Ebuiltin map pr ef args ns nd rd none first regs hargs'
              (instr_at_incr i₂ (add_instr_at hadd))
              (.reg_map_ok_novar map rd hnotmap) hnotpr
    | Eexternal id sg args =>
        simp only [transl_expr] at htrans
        obtain ⟨regs, s₀, i₀, irest, halloc, hrest⟩ :=
          bind_inversion (alloc_regs map args)
            (fun regs => RTLgen.bind
              (add_instr (.Icall sg (.inr id) regs rd nd))
              (fun first => transl_exprlist map args regs first))
            ns s s' incr htrans
        obtain ⟨first, s₁, i₁, i₂, hadd, hargs⟩ :=
          bind_inversion (add_instr (.Icall sg (.inr id) regs rd nd))
            (fun first => transl_exprlist map args regs first)
            ns s₀ s' irest hrest
        cases hok with
        | target_reg_other _ _ hnotmap hnotpr =>
            have h₀₁ := state_incr_trans i₀ i₁
            have hargs' := transl_exprlist_charact hargs
              (map_valid_incr h₀₁ hmap)
              (alloc_regs_target_ok hmap hpr halloc)
              (regs_valid_incr h₀₁ hpr)
              (regs_valid_incr i₁ (alloc_regs_valid hmap halloc))
            exact .tr_Eexternal map pr id sg args ns nd rd none first regs
              hargs' (instr_at_incr i₂ (add_instr_at hadd))
              (.reg_map_ok_novar map rd hnotmap) hnotpr

  /-- `RTLgenspec.transl_exprlist_charact`. -/
  theorem transl_exprlist_charact {al : ExprList} {map : mapping}
      {rl : List reg} {nd : node} {s s' : state} {ns : node}
      {pr : List reg} {incr : state_incr s s'}
      (htrans : transl_exprlist map al rl nd s = .OK ns s' incr)
      (hmap : map_valid map s) (hok : target_regs_ok map pr al rl)
      (hpr : regs_valid pr s) (hrl : regs_valid rl s) :
      tr_exprlist s'.st_code map pr al ns nd rl := by
    cases al with
    | Enil =>
        cases hok with
        | target_regs_nil =>
            simp only [transl_exprlist, ret] at htrans
            cases htrans
            exact .tr_Enil map pr nd
    | Econs head tail =>
        cases hok with
        | target_regs_cons _ _ _ r regs hhead htail =>
            simp only [transl_exprlist] at htrans
            obtain ⟨nrest, s₀, i₀, i₁, hrest, hheadtrans⟩ :=
              bind_inversion (transl_exprlist map tail regs nd)
                (fun nrest => transl_expr map head r nrest)
                ns s s' incr htrans
            have hr : reg_valid r s := hrl r (by simp)
            have hregs : regs_valid regs s := by
              intro x hx
              exact hrl x (by simp [hx])
            have hrest' := transl_exprlist_charact hrest hmap htail
              (regs_valid_cons hr hpr) hregs
            have hhead' := transl_expr_charact hheadtrans
              (map_valid_incr i₀ hmap) hhead (regs_valid_incr i₀ hpr)
              (reg_valid_incr i₀ hr)
            exact .tr_Econs map pr head tail ns nd r regs nrest hhead'
              (tr_exprlist_incr i₁ hrest')

  /-- `RTLgenspec.transl_condexpr_charact`. -/
  theorem transl_condexpr_charact {a : CondExpr} {map : mapping}
      {ntrue nfalse : node} {s s' : state} {ns : node} {pr : List reg}
      {incr : state_incr s s'}
      (htrans : transl_condexpr map a ntrue nfalse s = .OK ns s' incr)
      (hmap : map_valid map s) (hpr : regs_valid pr s) :
      tr_condition s'.st_code map pr a ns ntrue nfalse := by
    cases a with
    | CEcond cond args =>
        simp only [transl_condexpr] at htrans
        obtain ⟨regs, s₀, i₀, irest, halloc, hrest⟩ :=
          bind_inversion (alloc_regs map args)
            (fun regs => RTLgen.bind
              (add_instr (.Icond cond regs ntrue nfalse))
              (fun first => transl_exprlist map args regs first))
            ns s s' incr htrans
        obtain ⟨first, s₁, i₁, i₂, hadd, hargs⟩ :=
          bind_inversion (add_instr (.Icond cond regs ntrue nfalse))
            (fun first => transl_exprlist map args regs first)
            ns s₀ s' irest hrest
        have h₀₁ := state_incr_trans i₀ i₁
        have hargs' := transl_exprlist_charact hargs
          (map_valid_incr h₀₁ hmap)
          (alloc_regs_target_ok hmap hpr halloc)
          (regs_valid_incr h₀₁ hpr)
          (regs_valid_incr i₁ (alloc_regs_valid hmap halloc))
        exact .tr_CEcond map pr cond args ns ntrue nfalse first regs hargs'
          (instr_at_incr i₂ (add_instr_at hadd))
    | CEcondition cond ifso ifnot =>
        simp only [transl_condexpr] at htrans
        obtain ⟨nelse, s₀, i₀, irest, helse, hrest⟩ :=
          bind_inversion (transl_condexpr map ifnot ntrue nfalse)
            (fun nelse => RTLgen.bind
              (transl_condexpr map ifso ntrue nfalse)
              (fun nthen => transl_condexpr map cond nthen nelse))
            ns s s' incr htrans
        obtain ⟨nthen, s₁, i₁, i₂, hthen, hcond⟩ :=
          bind_inversion (transl_condexpr map ifso ntrue nfalse)
            (fun nthen => transl_condexpr map cond nthen nelse)
            ns s₀ s' irest hrest
        have hcond' := transl_condexpr_charact hcond
          (map_valid_incr (state_incr_trans i₀ i₁) hmap)
          (regs_valid_incr (state_incr_trans i₀ i₁) hpr)
        have hthen' := transl_condexpr_charact hthen
          (map_valid_incr i₀ hmap) (regs_valid_incr i₀ hpr)
        have helse' := transl_condexpr_charact helse hmap hpr
        exact .tr_CEcondition map pr cond ifso ifnot ns ntrue nfalse
          nthen nelse hcond' (tr_condition_incr i₂ hthen')
          (tr_condition_incr (state_incr_trans i₁ i₂) helse')
    | CElet bound body =>
        simp only [transl_condexpr] at htrans
        obtain ⟨r, s₀, i₀, irest, hnew, hrest⟩ :=
          bind_inversion new_reg
            (fun r => RTLgen.bind
              (transl_condexpr (add_letvar map r) body ntrue nfalse)
              (fun nbody => transl_expr map bound r nbody))
            ns s s' incr htrans
        obtain ⟨nbody, s₁, i₁, i₂, hbody, hbound⟩ :=
          bind_inversion
            (transl_condexpr (add_letvar map r) body ntrue nfalse)
            (fun nbody => transl_expr map bound r nbody)
            ns s₀ s' irest hrest
        have hr₀ := new_reg_valid hnew
        have hbody' := transl_condexpr_charact hbody
          (add_letvar_valid (map_valid_incr i₀ hmap) hr₀)
          (regs_valid_incr i₀ hpr)
        have h₀₁ := state_incr_trans i₀ i₁
        have hbound' := transl_expr_charact hbound
          (map_valid_incr h₀₁ hmap) (new_reg_target_ok hmap hpr hnew)
          (regs_valid_incr h₀₁ hpr) (reg_valid_incr i₁ hr₀)
        exact .tr_CElet map pr bound body ns ntrue nfalse r nbody
          (new_reg_not_in_map hnew hmap) hbound'
          (tr_condition_incr i₂ hbody')
end

/-- `RTLgenspec.transl_expr_assign_charact`. -/
theorem transl_expr_assign_charact {id : Ident} {a : Expr} {map : mapping}
    {rd : reg} {nd : node} {s s' : state} {ns : node}
    {incr : state_incr s s'}
    (htrans : transl_expr map a rd nd s = .OK ns s' incr)
    (hmap : map_valid map s) (hok : reg_map_ok map rd (some id)) :
    tr_expr s'.st_code map [] a ns nd rd (some id) := by
  induction a using Expr.rec
      (motive_2 := fun _ => True) (motive_3 := fun _ => True)
      generalizing map rd nd s s' ns id with
  | Evar src =>
      simp only [transl_expr] at htrans
      obtain ⟨r, smid, i₁, i₂, hfind, hmove⟩ :=
        bind_inversion (find_var map src) (fun r => add_move r rd nd)
          ns s s' incr htrans
      exact .tr_Evar map [] src ns nd r rd (some id)
        (find_var_charact hfind) (Or.inr ⟨hok, by simp⟩)
        (add_move_charact hmove)
  | Eop op args _ =>
      simp only [transl_expr] at htrans
      obtain ⟨regs, s₀, i₀, irest, halloc, hrest⟩ :=
        bind_inversion (alloc_regs map args)
          (fun regs => RTLgen.bind (add_instr (.Iop op regs rd nd))
            (fun first => transl_exprlist map args regs first))
          ns s s' incr htrans
      obtain ⟨first, s₁, i₁, i₂, hadd, hargs⟩ :=
        bind_inversion (add_instr (.Iop op regs rd nd))
          (fun first => transl_exprlist map args regs first)
          ns s₀ s' irest hrest
      have h₀₁ := state_incr_trans i₀ i₁
      have hargs' := transl_exprlist_charact hargs
        (map_valid_incr h₀₁ hmap)
        (alloc_regs_target_ok hmap (regs_valid_nil s) halloc)
        (regs_valid_nil s₁)
        (regs_valid_incr i₁ (alloc_regs_valid hmap halloc))
      exact .tr_Eop map [] op args ns nd rd first regs (some id) hargs'
        (instr_at_incr i₂ (add_instr_at hadd)) hok (by simp)
  | Eload chunk addr args _ =>
      simp only [transl_expr] at htrans
      obtain ⟨regs, s₀, i₀, irest, halloc, hrest⟩ :=
        bind_inversion (alloc_regs map args)
          (fun regs => RTLgen.bind
            (add_instr (.Iload chunk addr regs rd nd))
            (fun first => transl_exprlist map args regs first))
          ns s s' incr htrans
      obtain ⟨first, s₁, i₁, i₂, hadd, hargs⟩ :=
        bind_inversion (add_instr (.Iload chunk addr regs rd nd))
          (fun first => transl_exprlist map args regs first)
          ns s₀ s' irest hrest
      have h₀₁ := state_incr_trans i₀ i₁
      have hargs' := transl_exprlist_charact hargs
        (map_valid_incr h₀₁ hmap)
        (alloc_regs_target_ok hmap (regs_valid_nil s) halloc)
        (regs_valid_nil s₁)
        (regs_valid_incr i₁ (alloc_regs_valid hmap halloc))
      exact .tr_Eload map [] chunk addr args ns nd rd first regs (some id)
        hargs' (instr_at_incr i₂ (add_instr_at hadd)) hok (by simp)
  | Econdition cond ifso ifnot _ ihtrue ihfalse =>
      simp only [transl_expr] at htrans
      obtain ⟨nfalse, s₀, i₀, irest, hfalse, hrest⟩ :=
        bind_inversion (transl_expr map ifnot rd nd)
          (fun nfalse => RTLgen.bind (transl_expr map ifso rd nd)
            (fun ntrue => transl_condexpr map cond ntrue nfalse))
          ns s s' incr htrans
      obtain ⟨ntrue, s₁, i₁, i₂, htrue, hcond⟩ :=
        bind_inversion (transl_expr map ifso rd nd)
          (fun ntrue => transl_condexpr map cond ntrue nfalse)
          ns s₀ s' irest hrest
      have hcond' := transl_condexpr_charact hcond
        (map_valid_incr (state_incr_trans i₀ i₁) hmap)
        (regs_valid_nil s₁)
      have htrue' := ihtrue htrue (map_valid_incr i₀ hmap) hok
      have hfalse' := ihfalse hfalse hmap hok
      exact .tr_Econdition map [] cond ifso ifnot ns nd rd ntrue nfalse
        (some id) hcond' (tr_expr_incr i₂ htrue')
        (tr_expr_incr (state_incr_trans i₁ i₂) hfalse')
  | Elet bound body ihbound ihbody =>
      simp only [transl_expr] at htrans
      obtain ⟨r, s₀, i₀, irest, hnew, hrest⟩ :=
        bind_inversion new_reg
          (fun r => RTLgen.bind
            (transl_expr (add_letvar map r) body rd nd)
            (fun nbody => transl_expr map bound r nbody))
          ns s s' incr htrans
      obtain ⟨nbody, s₁, i₁, i₂, hbody, hbound⟩ :=
        bind_inversion (transl_expr (add_letvar map r) body rd nd)
          (fun nbody => transl_expr map bound r nbody)
          ns s₀ s' irest hrest
      have hr₀ := new_reg_valid hnew
      have hmap₀ : map_valid (add_letvar map r) s₀ :=
        add_letvar_valid (map_valid_incr i₀ hmap) hr₀
      have hok₀ : reg_map_ok (add_letvar map r) rd (some id) := by
        cases hok
        rename_i hget
        exact .reg_map_ok_somevar (add_letvar map r) rd id
          (by simpa [add_letvar] using hget)
      have hbody' := ihbody hbody hmap₀ hok₀
      have h₀₁ := state_incr_trans i₀ i₁
      have hbound' := transl_expr_charact hbound
        (map_valid_incr h₀₁ hmap)
        (new_reg_target_ok hmap (regs_valid_nil s) hnew)
        (regs_valid_nil s₁) (reg_valid_incr i₁ hr₀)
      exact .tr_Elet map [] bound body ns nd rd nbody r (some id)
        (new_reg_not_in_map hnew hmap) hbound'
        (tr_expr_incr i₂ hbody')
  | Eletvar idx =>
      simp only [transl_expr] at htrans
      obtain ⟨r, smid, i₁, i₂, hfind, hmove⟩ :=
        bind_inversion (find_letvar map idx) (fun r => add_move r rd nd)
          ns s s' incr htrans
      exact .tr_Eletvar map [] idx ns nd rd r (some id)
        (find_letvar_charact hfind) (Or.inr ⟨hok, by simp⟩)
        (add_move_charact hmove)
  | Ebuiltin ef args _ =>
      simp only [transl_expr] at htrans
      obtain ⟨regs, s₀, i₀, irest, halloc, hrest⟩ :=
        bind_inversion (alloc_regs map args)
          (fun regs => RTLgen.bind
            (add_instr (.Ibuiltin ef (regs.map .BA) (.BR rd) nd))
            (fun first => transl_exprlist map args regs first))
          ns s s' incr htrans
      obtain ⟨first, s₁, i₁, i₂, hadd, hargs⟩ :=
        bind_inversion
          (add_instr (.Ibuiltin ef (regs.map .BA) (.BR rd) nd))
          (fun first => transl_exprlist map args regs first)
          ns s₀ s' irest hrest
      have h₀₁ := state_incr_trans i₀ i₁
      have hargs' := transl_exprlist_charact hargs
        (map_valid_incr h₀₁ hmap)
        (alloc_regs_target_ok hmap (regs_valid_nil s) halloc)
        (regs_valid_nil s₁)
        (regs_valid_incr i₁ (alloc_regs_valid hmap halloc))
      exact .tr_Ebuiltin map [] ef args ns nd rd (some id) first regs hargs'
        (instr_at_incr i₂ (add_instr_at hadd)) hok (by simp)
  | Eexternal ext sg args _ =>
      simp only [transl_expr] at htrans
      obtain ⟨regs, s₀, i₀, irest, halloc, hrest⟩ :=
        bind_inversion (alloc_regs map args)
          (fun regs => RTLgen.bind
            (add_instr (.Icall sg (.inr ext) regs rd nd))
            (fun first => transl_exprlist map args regs first))
          ns s s' incr htrans
      obtain ⟨first, s₁, i₁, i₂, hadd, hargs⟩ :=
        bind_inversion (add_instr (.Icall sg (.inr ext) regs rd nd))
          (fun first => transl_exprlist map args regs first)
          ns s₀ s' irest hrest
      have h₀₁ := state_incr_trans i₀ i₁
      have hargs' := transl_exprlist_charact hargs
        (map_valid_incr h₀₁ hmap)
        (alloc_regs_target_ok hmap (regs_valid_nil s) halloc)
        (regs_valid_nil s₁)
        (regs_valid_incr i₁ (alloc_regs_valid hmap halloc))
      exact .tr_Eexternal map [] ext sg args ns nd rd (some id) first regs
        hargs' (instr_at_incr i₂ (add_instr_at hadd)) hok (by simp)
  | _ => trivial

/-- `RTLgenspec.alloc_optreg_map_ok`. -/
theorem alloc_optreg_map_ok {map : mapping} {optid : Option Ident}
    {s₁ s₂ : state} {r : reg} {incr : state_incr s₁ s₂}
    (hmap : map_valid map s₁)
    (halloc : alloc_optreg map optid s₁ = .OK r s₂ incr) :
    reg_map_ok map r optid := by
  cases optid with
  | some id =>
      exact .reg_map_ok_somevar map r id (find_var_charact halloc)
  | none =>
      exact .reg_map_ok_novar map r (new_reg_not_in_map halloc hmap)

/-- `RTLgenspec.tr_exitexpr_incr`. -/
theorem tr_exitexpr_incr {s₁ s₂ : state} (hincr : state_incr s₁ s₂)
    {map : mapping} {a : ExitExpr} {ns : node} {exits : List node}
    (h : tr_exitexpr s₁.st_code map a ns exits) :
    tr_exitexpr s₂.st_code map a ns exits := by
  induction h with
  | tr_XEcond map depth n exits hget =>
      exact .tr_XEcond map depth n exits hget
  | tr_XEjumptable map arg table ns exits n₁ r table' htable harg hat =>
      exact .tr_XEjumptable map arg table ns exits n₁ r table' htable
        (tr_expr_incr hincr harg) (instr_at_incr hincr hat)
  | tr_XEcondition map cond ifso ifnot ns exits ntrue nfalse
      hcond htrue hfalse ihtrue ihfalse =>
      exact .tr_XEcondition map cond ifso ifnot ns exits ntrue nfalse
        (tr_condition_incr hincr hcond) ihtrue ihfalse
  | tr_XElet map bound body ns exits r n₁ hnot hbound hbody ihbody =>
      exact .tr_XElet map bound body ns exits r n₁ hnot
        (tr_expr_incr hincr hbound) ihbody

/-- `RTLgenspec.tr_stmt_incr`. -/
theorem tr_stmt_incr {s₁ s₂ : state} (hincr : state_incr s₁ s₂)
    {map : mapping} {stmt : Stmt} {ns nd : node} {exits : List node}
    {gotos : labelmap} {nret : node} {rret : Option reg}
    (h : tr_stmt s₁.st_code map stmt ns nd exits gotos nret rret) :
    tr_stmt s₂.st_code map stmt ns nd exits gotos nret rret := by
  induction h with
  | tr_Sskip ns exits gotos nret rret =>
      exact .tr_Sskip ns exits gotos nret rret
  | tr_Sassign id rhs ns nd exits gotos nret rret r hget hrhs =>
      exact .tr_Sassign id rhs ns nd exits gotos nret rret r hget
        (tr_expr_incr hincr hrhs)
  | tr_Sstore chunk addr args rhs ns nd exits gotos nret rret src n₁ rl n₂
      hargs hrhs hat =>
      exact .tr_Sstore chunk addr args rhs ns nd exits gotos nret rret
        src n₁ rl n₂ (tr_exprlist_incr hincr hargs)
        (tr_expr_incr hincr hrhs) (instr_at_incr hincr hat)
  | tr_Scall dest sig fn args ns nd exits gotos nret rret dst n₁ rfn n₂
      rargs hfn hargs hat hdst =>
      exact .tr_Scall dest sig fn args ns nd exits gotos nret rret dst n₁
        rfn n₂ rargs (tr_expr_incr hincr hfn)
        (tr_exprlist_incr hincr hargs) (instr_at_incr hincr hat) hdst
  | tr_Scall_imm dest sig id args ns nd exits gotos nret rret dst n₂ rargs
      hargs hat hdst =>
      exact .tr_Scall_imm dest sig id args ns nd exits gotos nret rret dst n₂
        rargs (tr_exprlist_incr hincr hargs) (instr_at_incr hincr hat) hdst
  | tr_Stailcall sig fn args ns nd exits gotos nret rret n₁ rfn n₂ rargs
      hfn hargs hat =>
      exact .tr_Stailcall sig fn args ns nd exits gotos nret rret n₁ rfn n₂
        rargs (tr_expr_incr hincr hfn) (tr_exprlist_incr hincr hargs)
        (instr_at_incr hincr hat)
  | tr_Stailcall_imm sig id args ns nd exits gotos nret rret n₂ rargs
      hargs hat =>
      exact .tr_Stailcall_imm sig id args ns nd exits gotos nret rret n₂
        rargs (tr_exprlist_incr hincr hargs) (instr_at_incr hincr hat)
  | tr_Sbuiltin result ef args ns nd exits gotos nret rret result' n₁ rargs
      hargs hat hresult =>
      exact .tr_Sbuiltin result ef args ns nd exits gotos nret rret result'
        n₁ rargs (tr_exprlist_incr hincr hargs) (instr_at_incr hincr hat)
        hresult
  | tr_Sseq first second ns nd exits gotos nret rret n hsecond hfirst
      ihsecond ihfirst =>
      exact .tr_Sseq first second ns nd exits gotos nret rret n ihsecond ihfirst
  | tr_Sifthenelse cond ifso ifnot ns nd exits gotos nret rret ntrue nfalse
      htrue hfalse hcond ihtrue ihfalse =>
      exact .tr_Sifthenelse cond ifso ifnot ns nd exits gotos nret rret
        ntrue nfalse ihtrue ihfalse (tr_condition_incr hincr hcond)
  | tr_Sloop body ns nd exits gotos nret rret nloop nend hbody hstart hend
      ihbody =>
      exact .tr_Sloop body ns nd exits gotos nret rret nloop nend ihbody
        (instr_at_incr hincr hstart) (instr_at_incr hincr hend)
  | tr_Sblock body ns nd exits gotos nret rret hbody ihbody =>
      exact .tr_Sblock body ns nd exits gotos nret rret ihbody
  | tr_Sexit depth ns nd exits gotos nret rret hget =>
      exact .tr_Sexit depth ns nd exits gotos nret rret hget
  | tr_Sswitch arg ns nd exits gotos nret rret harg =>
      exact .tr_Sswitch arg ns nd exits gotos nret rret
        (tr_exitexpr_incr hincr harg)
  | tr_Sreturn_none nret nd exits gotos rret =>
      exact .tr_Sreturn_none nret nd exits gotos rret
  | tr_Sreturn_some arg ns nd exits gotos nret rret harg =>
      exact .tr_Sreturn_some arg ns nd exits gotos nret rret
        (tr_expr_incr hincr harg)
  | tr_Slabel label body ns nd exits gotos nret rret n hlabel hat hbody ihbody =>
      exact .tr_Slabel label body ns nd exits gotos nret rret n hlabel
        (instr_at_incr hincr hat) ihbody
  | tr_Sgoto label ns nd exits gotos nret rret hlabel =>
      exact .tr_Sgoto label ns nd exits gotos nret rret hlabel

/-- `RTLgenspec.transl_exit_charact`. -/
theorem transl_exit_charact {exits : List node} {depth : Nat}
    {s s' : state} {n : node} {incr : state_incr s s'}
    (htrans : transl_exit exits depth s = .OK n s' incr) :
    exits[depth]? = some n ∧ s' = s := by
  unfold transl_exit at htrans
  cases hget : exits[depth]? with
  | none => simp [hget, error] at htrans
  | some target =>
      simp only [hget, ret] at htrans
      cases htrans
      exact ⟨rfl, rfl⟩

/-- `RTLgenspec.transl_jumptable_charact`. -/
theorem transl_jumptable_charact {exits : List node} {table : List Nat}
    {s s' : state} {nodes : List node} {incr : state_incr s s'}
    (htrans : transl_jumptable exits table s = .OK nodes s' incr) :
    tr_jumptable exits table nodes ∧ s' = s := by
  induction table generalizing s s' nodes with
  | nil =>
      simp only [transl_jumptable, ret] at htrans
      cases htrans
      constructor
      · intro value action hlookup
        simp [list_nth_z] at hlookup
      · rfl
  | cons target table ih =>
      simp only [transl_jumptable] at htrans
      obtain ⟨n, s₀, i₀, irest, hexit, hrest⟩ :=
        bind_inversion (transl_exit exits target)
          (fun n => RTLgen.bind (transl_jumptable exits table)
            (fun ns => ret (n :: ns)))
          nodes s s' incr htrans
      obtain ⟨ns, s₁, i₁, i₂, htable, hret⟩ :=
        bind_inversion (transl_jumptable exits table)
          (fun ns => ret (n :: ns)) nodes s₀ s' irest hrest
      obtain ⟨hexitget, hs₀⟩ := transl_exit_charact hexit
      obtain ⟨htablerel, hs₁⟩ := ih htable
      unfold ret at hret
      cases hret
      constructor
      · intro value action hlookup
        by_cases hv : value = 0
        · subst value
          simp only [list_nth_z] at hlookup ⊢
          cases hlookup
          exact ⟨n, rfl, hexitget⟩
        · simp only [list_nth_z, if_neg hv] at hlookup ⊢
          exact htablerel (value - 1) action hlookup
      · exact hs₁.trans hs₀

/-- `RTLgenspec.transl_exitexpr_charact`. -/
theorem transl_exitexpr_charact {exits : List node} {a : ExitExpr}
    {map : mapping} {s s' : state} {ns : node}
    {incr : state_incr s s'}
    (htrans : transl_exitexpr map a exits s = .OK ns s' incr)
    (hmap : map_valid map s) :
    tr_exitexpr s'.st_code map a ns exits := by
  induction a generalizing map s s' ns with
  | XEexit depth =>
      simp only [transl_exitexpr] at htrans
      obtain ⟨hget, _⟩ := transl_exit_charact htrans
      exact .tr_XEcond map depth ns exits hget
  | XEjumptable arg table =>
      simp only [transl_exitexpr] at htrans
      obtain ⟨r, s₀, i₀, irest₀, halloc, hrest₀⟩ :=
        bind_inversion (alloc_reg map arg)
          (fun r => RTLgen.bind (transl_jumptable exits table)
            (fun table' => RTLgen.bind (add_instr (.Ijumptable r table'))
              (fun first => transl_expr map arg r first)))
          ns s s' incr htrans
      obtain ⟨table', s₁, i₁, irest₁, htable, hrest₁⟩ :=
        bind_inversion (transl_jumptable exits table)
          (fun table' => RTLgen.bind (add_instr (.Ijumptable r table'))
            (fun first => transl_expr map arg r first))
          ns s₀ s' irest₀ hrest₀
      obtain ⟨first, s₂, i₂, i₃, hadd, harg⟩ :=
        bind_inversion (add_instr (.Ijumptable r table'))
          (fun first => transl_expr map arg r first)
          ns s₁ s' irest₁ hrest₁
      obtain ⟨htablerel, _⟩ := transl_jumptable_charact htable
      have h₀₂ := state_incr_trans i₀ (state_incr_trans i₁ i₂)
      have harg' := transl_expr_charact harg (map_valid_incr h₀₂ hmap)
        (alloc_reg_target_ok hmap (regs_valid_nil s) halloc)
        (regs_valid_nil s₂)
        (reg_valid_incr (state_incr_trans i₁ i₂)
          (alloc_reg_valid hmap halloc))
      exact .tr_XEjumptable map arg table ns exits first r table' htablerel
        harg' (instr_at_incr i₃ (add_instr_at hadd))
  | XEcondition cond ifso ifnot ihtrue ihfalse =>
      simp only [transl_exitexpr] at htrans
      obtain ⟨nfalse, s₀, i₀, irest, hfalse, hrest⟩ :=
        bind_inversion (transl_exitexpr map ifnot exits)
          (fun nfalse => RTLgen.bind (transl_exitexpr map ifso exits)
            (fun ntrue => transl_condexpr map cond ntrue nfalse))
          ns s s' incr htrans
      obtain ⟨ntrue, s₁, i₁, i₂, htrue, hcond⟩ :=
        bind_inversion (transl_exitexpr map ifso exits)
          (fun ntrue => transl_condexpr map cond ntrue nfalse)
          ns s₀ s' irest hrest
      have htrue' := ihtrue htrue (map_valid_incr i₀ hmap)
      have hfalse' := ihfalse hfalse hmap
      have hcond' := transl_condexpr_charact hcond
        (map_valid_incr (state_incr_trans i₀ i₁) hmap)
        (regs_valid_nil s₁)
      exact .tr_XEcondition map cond ifso ifnot ns exits ntrue nfalse hcond'
        (tr_exitexpr_incr i₂ htrue')
        (tr_exitexpr_incr (state_incr_trans i₁ i₂) hfalse')
  | XElet bound body ihbody =>
      simp only [transl_exitexpr] at htrans
      obtain ⟨r, s₀, i₀, irest, hnew, hrest⟩ :=
        bind_inversion new_reg
          (fun r => RTLgen.bind
            (transl_exitexpr (add_letvar map r) body exits)
            (fun nbody => transl_expr map bound r nbody))
          ns s s' incr htrans
      obtain ⟨nbody, s₁, i₁, i₂, hbody, hbound⟩ :=
        bind_inversion (transl_exitexpr (add_letvar map r) body exits)
          (fun nbody => transl_expr map bound r nbody)
          ns s₀ s' irest hrest
      have hr₀ := new_reg_valid hnew
      have hbody' := ihbody hbody
        (add_letvar_valid (map_valid_incr i₀ hmap) hr₀)
      have h₀₁ := state_incr_trans i₀ i₁
      have hbound' := transl_expr_charact hbound
        (map_valid_incr h₀₁ hmap)
        (new_reg_target_ok hmap (regs_valid_nil s) hnew)
        (regs_valid_nil s₁) (reg_valid_incr i₁ hr₀)
      exact .tr_XElet map bound body ns exits r nbody
        (new_reg_not_in_map hnew hmap) hbound'
        (tr_exitexpr_incr i₂ hbody')

/-- `RTLgenspec.convert_builtin_res_charact`. -/
theorem convert_builtin_res_charact {map : mapping} {ty : Xtype}
    {result : BuiltinRes Ident} {s s' : state} {result' : BuiltinRes reg}
    {incr : state_incr s s'}
    (htrans : convert_builtin_res map ty result s = .OK result' s' incr)
    (hmap : map_valid map s) : tr_builtin_res map result result' := by
  cases result with
  | BR id =>
      simp only [convert_builtin_res] at htrans
      obtain ⟨r, smid, i₁, i₂, hfind, hret⟩ :=
        bind_inversion (find_var map id) (fun r => ret (.BR r))
          result' s s' incr htrans
      unfold ret at hret
      cases hret
      exact .tr_builtin_res_var map id r (find_var_charact hfind)
  | BR_none =>
      simp only [convert_builtin_res] at htrans
      by_cases hty : ty = .Xvoid
      · rw [if_pos hty] at htrans
        unfold ret at htrans
        cases htrans
        exact .tr_builtin_res_none map
      · rw [if_neg hty] at htrans
        obtain ⟨r, smid, i₁, i₂, hnew, hret⟩ :=
          bind_inversion new_reg (fun r => ret (.BR r))
            result' s s' incr htrans
        unfold ret at hret
        cases hret
        exact .tr_builtin_res_fresh map r (new_reg_not_in_map hnew hmap)
  | BR_splitlong hi lo =>
      simp [convert_builtin_res, error] at htrans

private theorem handle_update_success {n : node} {instr : Instruction}
    {msg : Errmsg} {s s' : state} {u : Unit} {incr : state_incr s s'}
    (h : handle_error (update_instr n instr) (error msg) s =
      .OK u s' incr) :
    update_instr n instr s = .OK u s' incr := by
  unfold handle_error at h
  cases hu : update_instr n instr s with
  | Error updateMsg => simp [hu, error] at h
  | OK value next hincr =>
      simp only [hu] at h
      cases h
      rfl

/-- `RTLgenspec.transl_stmt_charact`. -/
theorem transl_stmt_charact [BranchPredictionOracle] {map : mapping}
    {stmt : Stmt} {nd : node} {exits : List node} {gotos : labelmap}
    {nret : node} {rret : Option reg} {s s' : state} {ns : node}
    {incr : state_incr s s'}
    (htrans : transl_stmt map stmt nd exits gotos nret rret s =
      .OK ns s' incr)
    (hmap : map_valid map s) (hreturn : return_reg_ok s map rret) :
    tr_stmt s'.st_code map stmt ns nd exits gotos nret rret := by
  induction stmt generalizing map nd exits gotos nret rret s s' ns with
  | Sskip =>
      simp only [transl_stmt, ret] at htrans
      cases htrans
      exact .tr_Sskip nd exits gotos nret rret
  | Sassign id rhs =>
      simp only [transl_stmt] at htrans
      obtain ⟨r, s₀, i₀, i₁, hfind, hrhs⟩ :=
        bind_inversion (find_var map id)
          (fun r => transl_expr map rhs r nd) ns s s' incr htrans
      have hget := find_var_charact hfind
      have hrhs' := transl_expr_assign_charact hrhs
        (map_valid_incr i₀ hmap)
        (.reg_map_ok_somevar map r id hget)
      exact .tr_Sassign id rhs ns nd exits gotos nret rret r hget hrhs'
  | Sstore chunk addr args rhs =>
      simp only [transl_stmt] at htrans
      obtain ⟨regs, s₀, i₀, irest₀, hallocregs, hrest₀⟩ :=
        bind_inversion (alloc_regs map args)
          (fun regs => RTLgen.bind (alloc_reg map rhs)
            (fun src => RTLgen.bind
              (add_instr (.Istore chunk addr regs src nd))
              (fun first => RTLgen.bind (transl_expr map rhs src first)
                (fun nsrc => transl_exprlist map args regs nsrc))))
          ns s s' incr htrans
      obtain ⟨src, s₁, i₁, irest₁, hallocsrc, hrest₁⟩ :=
        bind_inversion (alloc_reg map rhs)
          (fun src => RTLgen.bind
            (add_instr (.Istore chunk addr regs src nd))
            (fun first => RTLgen.bind (transl_expr map rhs src first)
              (fun nsrc => transl_exprlist map args regs nsrc)))
          ns s₀ s' irest₀ hrest₀
      obtain ⟨first, s₂, i₂, irest₂, hadd, hrest₂⟩ :=
        bind_inversion (add_instr (.Istore chunk addr regs src nd))
          (fun first => RTLgen.bind (transl_expr map rhs src first)
            (fun nsrc => transl_exprlist map args regs nsrc))
          ns s₁ s' irest₁ hrest₁
      obtain ⟨nsrc, s₃, i₃, i₄, hrhstrans, hargstrans⟩ :=
        bind_inversion (transl_expr map rhs src first)
          (fun nsrc => transl_exprlist map args regs nsrc)
          ns s₂ s' irest₂ hrest₂
      have hregs₀ := alloc_regs_valid hmap hallocregs
      have hmap₀ := map_valid_incr i₀ hmap
      have hsrc₁ := alloc_reg_valid hmap₀ hallocsrc
      have hsrcok := alloc_reg_target_ok hmap₀ hregs₀ hallocsrc
      have h₀₂ := state_incr_trans i₀ (state_incr_trans i₁ i₂)
      have hrhs' := transl_expr_charact hrhstrans
        (map_valid_incr h₀₂ hmap) hsrcok
        (regs_valid_incr (state_incr_trans i₁ i₂) hregs₀)
        (reg_valid_incr i₂ hsrc₁)
      have h₀₃ := state_incr_trans h₀₂ i₃
      have hargs' := transl_exprlist_charact hargstrans
        (map_valid_incr h₀₃ hmap)
        (alloc_regs_target_ok hmap (regs_valid_nil s) hallocregs)
        (regs_valid_nil s₃)
        (regs_valid_incr (state_incr_trans i₁
          (state_incr_trans i₂ i₃)) hregs₀)
      exact .tr_Sstore chunk addr args rhs ns nd exits gotos nret rret src
        nsrc regs first hargs' (tr_expr_incr i₄ hrhs')
        (instr_at_incr (state_incr_trans i₃ i₄) (add_instr_at hadd))
  | Scall dest sig fn args =>
      cases fn with
      | inl fn =>
          simp only [transl_stmt] at htrans
          obtain ⟨rfn, s₀, i₀, ir₀, hallocfn, hrest₀⟩ :=
            bind_inversion (alloc_reg map fn)
              (fun rfn => RTLgen.bind (alloc_regs map args)
                (fun rargs => RTLgen.bind (alloc_optreg map dest)
                  (fun dst => RTLgen.bind
                    (add_instr (.Icall sig (.inl rfn) rargs dst nd))
                    (fun ncall => RTLgen.bind
                      (transl_exprlist map args rargs ncall)
                      (fun nargs => transl_expr map fn rfn nargs)))))
              ns s s' incr htrans
          obtain ⟨rargs, s₁, i₁, ir₁, hallocargs, hrest₁⟩ :=
            bind_inversion (alloc_regs map args)
              (fun rargs => RTLgen.bind (alloc_optreg map dest)
                (fun dst => RTLgen.bind
                  (add_instr (.Icall sig (.inl rfn) rargs dst nd))
                  (fun ncall => RTLgen.bind
                    (transl_exprlist map args rargs ncall)
                    (fun nargs => transl_expr map fn rfn nargs))))
              ns s₀ s' ir₀ hrest₀
          obtain ⟨dst, s₂, i₂, ir₂, hallocdst, hrest₂⟩ :=
            bind_inversion (alloc_optreg map dest)
              (fun dst => RTLgen.bind
                (add_instr (.Icall sig (.inl rfn) rargs dst nd))
                (fun ncall => RTLgen.bind
                  (transl_exprlist map args rargs ncall)
                  (fun nargs => transl_expr map fn rfn nargs)))
              ns s₁ s' ir₁ hrest₁
          obtain ⟨ncall, s₃, i₃, ir₃, hadd, hrest₃⟩ :=
            bind_inversion
              (add_instr (.Icall sig (.inl rfn) rargs dst nd))
              (fun ncall => RTLgen.bind
                (transl_exprlist map args rargs ncall)
                (fun nargs => transl_expr map fn rfn nargs))
              ns s₂ s' ir₂ hrest₂
          obtain ⟨nargs, s₄, i₄, i₅, hargstrans, hfntrans⟩ :=
            bind_inversion (transl_exprlist map args rargs ncall)
              (fun nargs => transl_expr map fn rfn nargs)
              ns s₃ s' ir₃ hrest₃
          have hmap₀ := map_valid_incr i₀ hmap
          have hrfn₀ := alloc_reg_valid hmap hallocfn
          have hargsok := alloc_regs_target_ok hmap₀
            (regs_valid_cons hrfn₀ (regs_valid_nil s₀)) hallocargs
          have hrargs₁ := alloc_regs_valid hmap₀ hallocargs
          have hmap₃ := map_valid_incr
            (state_incr_trans i₀
              (state_incr_trans i₁ (state_incr_trans i₂ i₃))) hmap
          have hargs' := transl_exprlist_charact hargstrans hmap₃ hargsok
            (regs_valid_cons
              (reg_valid_incr (state_incr_trans i₁
                (state_incr_trans i₂ i₃)) hrfn₀)
              (regs_valid_nil s₃))
            (regs_valid_incr (state_incr_trans i₂ i₃) hrargs₁)
          have hfn' := transl_expr_charact hfntrans
            (map_valid_incr i₄ hmap₃)
            (alloc_reg_target_ok hmap (regs_valid_nil s) hallocfn)
            (regs_valid_nil s₄)
            (reg_valid_incr (state_incr_trans i₁
              (state_incr_trans i₂ (state_incr_trans i₃ i₄))) hrfn₀)
          exact .tr_Scall dest sig fn args ns nd exits gotos nret rret dst
            nargs rfn ncall rargs hfn' (tr_exprlist_incr i₅ hargs')
            (instr_at_incr (state_incr_trans i₄ i₅) (add_instr_at hadd))
            (alloc_optreg_map_ok (map_valid_incr (state_incr_trans i₀ i₁) hmap)
              hallocdst)
      | inr callee =>
          simp only [transl_stmt] at htrans
          obtain ⟨rargs, s₀, i₀, ir₀, hallocargs, hrest₀⟩ :=
            bind_inversion (alloc_regs map args)
              (fun rargs => RTLgen.bind (alloc_optreg map dest)
                (fun dst => RTLgen.bind
                  (add_instr (.Icall sig (.inr callee) rargs dst nd))
                  (fun ncall => transl_exprlist map args rargs ncall)))
              ns s s' incr htrans
          obtain ⟨dst, s₁, i₁, ir₁, hallocdst, hrest₁⟩ :=
            bind_inversion (alloc_optreg map dest)
              (fun dst => RTLgen.bind
                (add_instr (.Icall sig (.inr callee) rargs dst nd))
                (fun ncall => transl_exprlist map args rargs ncall))
              ns s₀ s' ir₀ hrest₀
          obtain ⟨ncall, s₂, i₂, i₃, hadd, hargstrans⟩ :=
            bind_inversion (add_instr (.Icall sig (.inr callee) rargs dst nd))
              (fun ncall => transl_exprlist map args rargs ncall)
              ns s₁ s' ir₁ hrest₁
          have hmap₂ := map_valid_incr
            (state_incr_trans i₀ (state_incr_trans i₁ i₂)) hmap
          have hargs' := transl_exprlist_charact hargstrans hmap₂
            (alloc_regs_target_ok hmap (regs_valid_nil s) hallocargs)
            (regs_valid_nil s₂)
            (regs_valid_incr (state_incr_trans i₁ i₂)
              (alloc_regs_valid hmap hallocargs))
          exact .tr_Scall_imm dest sig callee args ns nd exits gotos nret rret
            dst ncall rargs hargs' (instr_at_incr i₃ (add_instr_at hadd))
            (alloc_optreg_map_ok (map_valid_incr i₀ hmap) hallocdst)
  | Stailcall sig fn args =>
      cases fn with
      | inl fn =>
          simp only [transl_stmt] at htrans
          obtain ⟨rfn, s₀, i₀, ir₀, hallocfn, hrest₀⟩ :=
            bind_inversion (alloc_reg map fn)
              (fun rfn => RTLgen.bind (alloc_regs map args)
                (fun rargs => RTLgen.bind
                  (add_instr (.Itailcall sig (.inl rfn) rargs))
                  (fun ncall => RTLgen.bind
                    (transl_exprlist map args rargs ncall)
                    (fun nargs => transl_expr map fn rfn nargs))))
              ns s s' incr htrans
          obtain ⟨rargs, s₁, i₁, ir₁, hallocargs, hrest₁⟩ :=
            bind_inversion (alloc_regs map args)
              (fun rargs => RTLgen.bind
                (add_instr (.Itailcall sig (.inl rfn) rargs))
                (fun ncall => RTLgen.bind
                  (transl_exprlist map args rargs ncall)
                  (fun nargs => transl_expr map fn rfn nargs)))
              ns s₀ s' ir₀ hrest₀
          obtain ⟨ncall, s₂, i₂, ir₂, hadd, hrest₂⟩ :=
            bind_inversion (add_instr (.Itailcall sig (.inl rfn) rargs))
              (fun ncall => RTLgen.bind
                (transl_exprlist map args rargs ncall)
                (fun nargs => transl_expr map fn rfn nargs))
              ns s₁ s' ir₁ hrest₁
          obtain ⟨nargs, s₃, i₃, i₄, hargstrans, hfntrans⟩ :=
            bind_inversion (transl_exprlist map args rargs ncall)
              (fun nargs => transl_expr map fn rfn nargs)
              ns s₂ s' ir₂ hrest₂
          have hrfn₀ := alloc_reg_valid hmap hallocfn
          have hmap₀ := map_valid_incr i₀ hmap
          have hargsok := alloc_regs_target_ok hmap₀
            (regs_valid_cons hrfn₀ (regs_valid_nil s₀)) hallocargs
          have hargs' := transl_exprlist_charact hargstrans
            (map_valid_incr (state_incr_trans i₀
              (state_incr_trans i₁ i₂)) hmap) hargsok
            (regs_valid_cons
              (reg_valid_incr (state_incr_trans i₁ i₂) hrfn₀)
              (regs_valid_nil s₂))
            (regs_valid_incr i₂ (alloc_regs_valid hmap₀ hallocargs))
          have hfn' := transl_expr_charact hfntrans
            (map_valid_incr (state_incr_trans i₀
              (state_incr_trans i₁ (state_incr_trans i₂ i₃))) hmap)
            (alloc_reg_target_ok hmap (regs_valid_nil s) hallocfn)
            (regs_valid_nil s₃)
            (reg_valid_incr (state_incr_trans i₁
              (state_incr_trans i₂ i₃)) hrfn₀)
          exact .tr_Stailcall sig fn args ns nd exits gotos nret rret nargs
            rfn ncall rargs hfn' (tr_exprlist_incr i₄ hargs')
            (instr_at_incr (state_incr_trans i₃ i₄) (add_instr_at hadd))
      | inr callee =>
          simp only [transl_stmt] at htrans
          obtain ⟨rargs, s₀, i₀, ir₀, hallocargs, hrest₀⟩ :=
            bind_inversion (alloc_regs map args)
              (fun rargs => RTLgen.bind
                (add_instr (.Itailcall sig (.inr callee) rargs))
                (fun ncall => transl_exprlist map args rargs ncall))
              ns s s' incr htrans
          obtain ⟨ncall, s₁, i₁, i₂, hadd, hargstrans⟩ :=
            bind_inversion (add_instr (.Itailcall sig (.inr callee) rargs))
              (fun ncall => transl_exprlist map args rargs ncall)
              ns s₀ s' ir₀ hrest₀
          have hargs' := transl_exprlist_charact hargstrans
            (map_valid_incr (state_incr_trans i₀ i₁) hmap)
            (alloc_regs_target_ok hmap (regs_valid_nil s) hallocargs)
            (regs_valid_nil s₁)
            (regs_valid_incr i₁ (alloc_regs_valid hmap hallocargs))
          exact .tr_Stailcall_imm sig callee args ns nd exits gotos nret rret
            ncall rargs hargs' (instr_at_incr i₂ (add_instr_at hadd))
  | Sbuiltin result ef args =>
      simp only [transl_stmt] at htrans
      let exprs := exprlist_of_expr_list (params_of_builtin_args args)
      obtain ⟨rargs, s₀, i₀, ir₀, hallocargs, hrest₀⟩ :=
        bind_inversion (alloc_regs map exprs)
          (fun rargs => RTLgen.bind
            (convert_builtin_res map (ef_sig ef).sig_res result)
            (fun result' => RTLgen.bind
              (add_instr (.Ibuiltin ef (convert_builtin_args args rargs)
                result' nd))
              (fun nbuiltin => transl_exprlist map exprs rargs nbuiltin)))
          ns s s' incr htrans
      obtain ⟨result', s₁, i₁, ir₁, hresult, hrest₁⟩ :=
        bind_inversion (convert_builtin_res map (ef_sig ef).sig_res result)
          (fun result' => RTLgen.bind
            (add_instr (.Ibuiltin ef (convert_builtin_args args rargs)
              result' nd))
            (fun nbuiltin => transl_exprlist map exprs rargs nbuiltin))
          ns s₀ s' ir₀ hrest₀
      obtain ⟨nbuiltin, s₂, i₂, i₃, hadd, hargstrans⟩ :=
        bind_inversion
          (add_instr (.Ibuiltin ef (convert_builtin_args args rargs) result' nd))
          (fun nbuiltin => transl_exprlist map exprs rargs nbuiltin)
          ns s₁ s' ir₁ hrest₁
      have hargs' := transl_exprlist_charact hargstrans
        (map_valid_incr (state_incr_trans i₀ (state_incr_trans i₁ i₂)) hmap)
        (alloc_regs_target_ok hmap (regs_valid_nil s) hallocargs)
        (regs_valid_nil s₂)
        (regs_valid_incr (state_incr_trans i₁ i₂)
          (alloc_regs_valid hmap hallocargs))
      exact .tr_Sbuiltin result ef args ns nd exits gotos nret rret result'
        nbuiltin rargs hargs' (instr_at_incr i₃ (add_instr_at hadd))
        (convert_builtin_res_charact hresult (map_valid_incr i₀ hmap))
  | Sseq first second ihfirst ihsecond =>
      simp only [transl_stmt] at htrans
      obtain ⟨nsecond, s₀, i₀, i₁, hsecond, hfirst⟩ :=
        bind_inversion (transl_stmt map second nd exits gotos nret rret)
          (fun nsecond => transl_stmt map first nsecond exits gotos nret rret)
          ns s s' incr htrans
      have hsecond' := ihsecond hsecond hmap hreturn
      have hfirst' := ihfirst hfirst (map_valid_incr i₀ hmap)
        (return_reg_ok_incr hreturn i₀)
      exact .tr_Sseq first second ns nd exits gotos nret rret nsecond
        (tr_stmt_incr i₁ hsecond') hfirst'
  | Sifthenelse cond ifso ifnot ihso ihnot =>
      simp only [transl_stmt] at htrans
      split at htrans <;> rename_i hlikely
      · obtain ⟨nfalse, s₀, i₀, ir, hfalse, hrest⟩ :=
          bind_inversion (transl_stmt map ifnot nd exits gotos nret rret)
            (fun nfalse => RTLgen.bind
              (transl_stmt map ifso nd exits gotos nret rret)
              (fun ntrue => transl_condexpr map cond ntrue nfalse))
            ns s s' incr htrans
        obtain ⟨ntrue, s₁, i₁, i₂, htrue, hcond⟩ :=
          bind_inversion (transl_stmt map ifso nd exits gotos nret rret)
            (fun ntrue => transl_condexpr map cond ntrue nfalse)
            ns s₀ s' ir hrest
        have hfalse' := ihnot hfalse hmap hreturn
        have htrue' := ihso htrue (map_valid_incr i₀ hmap)
          (return_reg_ok_incr hreturn i₀)
        have hcond' := transl_condexpr_charact hcond
          (map_valid_incr (state_incr_trans i₀ i₁) hmap)
          (regs_valid_nil s₁)
        exact .tr_Sifthenelse cond ifso ifnot ns nd exits gotos nret rret
          ntrue nfalse (tr_stmt_incr i₂ htrue')
          (tr_stmt_incr (state_incr_trans i₁ i₂) hfalse') hcond'
      · obtain ⟨ntrue, s₀, i₀, ir, htrue, hrest⟩ :=
          bind_inversion (transl_stmt map ifso nd exits gotos nret rret)
            (fun ntrue => RTLgen.bind
              (transl_stmt map ifnot nd exits gotos nret rret)
              (fun nfalse => transl_condexpr map cond ntrue nfalse))
            ns s s' incr htrans
        obtain ⟨nfalse, s₁, i₁, i₂, hfalse, hcond⟩ :=
          bind_inversion (transl_stmt map ifnot nd exits gotos nret rret)
            (fun nfalse => transl_condexpr map cond ntrue nfalse)
            ns s₀ s' ir hrest
        have htrue' := ihso htrue hmap hreturn
        have hfalse' := ihnot hfalse (map_valid_incr i₀ hmap)
          (return_reg_ok_incr hreturn i₀)
        have hcond' := transl_condexpr_charact hcond
          (map_valid_incr (state_incr_trans i₀ i₁) hmap)
          (regs_valid_nil s₁)
        exact .tr_Sifthenelse cond ifso ifnot ns nd exits gotos nret rret
          ntrue nfalse (tr_stmt_incr (state_incr_trans i₁ i₂) htrue')
          (tr_stmt_incr i₂ hfalse') hcond'
  | Sloop body ihbody =>
      simp only [transl_stmt] at htrans
      obtain ⟨loop, s₀, i₀, ir₀, hreserve, hrest₀⟩ :=
        bind_inversion reserve_instr
          (fun loop => RTLgen.bind
            (transl_stmt map body loop exits gotos nret rret)
            (fun nbody => RTLgen.bind (update_instr loop (.Inop nbody))
              (fun _ => add_instr (.Inop nbody))))
          ns s s' incr htrans
      obtain ⟨nbody, s₁, i₁, ir₁, hbody, hrest₁⟩ :=
        bind_inversion (transl_stmt map body loop exits gotos nret rret)
          (fun nbody => RTLgen.bind (update_instr loop (.Inop nbody))
            (fun _ => add_instr (.Inop nbody)))
          ns s₀ s' ir₀ hrest₀
      obtain ⟨u, s₂, i₂, i₃, hupdate, hadd⟩ :=
        bind_inversion (update_instr loop (.Inop nbody))
          (fun _ => add_instr (.Inop nbody))
          ns s₁ s' ir₁ hrest₁
      have hbody' := ihbody hbody (map_valid_incr i₀ hmap)
        (return_reg_ok_incr hreturn i₀)
      exact .tr_Sloop body ns nd exits gotos nret rret nbody loop
        (tr_stmt_incr (state_incr_trans i₂ i₃) hbody')
        (add_instr_at hadd) (instr_at_incr i₃ (update_instr_at hupdate))
  | Sblock body ihbody =>
      simp only [transl_stmt] at htrans
      exact .tr_Sblock body ns nd exits gotos nret rret
        (ihbody htrans hmap hreturn)
  | Sexit depth =>
      simp only [transl_stmt] at htrans
      obtain ⟨hget, _⟩ := transl_exit_charact htrans
      exact .tr_Sexit depth ns nd exits gotos nret rret hget
  | Sswitch arg =>
      simp only [transl_stmt] at htrans
      exact .tr_Sswitch arg ns nd exits gotos nret rret
        (transl_exitexpr_charact htrans hmap)
  | Sreturn result =>
      cases result with
      | none =>
          simp only [transl_stmt, ret] at htrans
          cases htrans
          exact .tr_Sreturn_none nret nd exits gotos rret
      | some rhs =>
          cases rret with
          | none => simp [transl_stmt, error] at htrans
          | some r =>
              simp only [transl_stmt] at htrans
              cases hreturn
              rename_i hnotmap hvalid
              exact .tr_Sreturn_some rhs ns nd exits gotos nret r
                (transl_expr_charact htrans hmap
                  (.target_reg_other rhs r hnotmap (by simp))
                  (regs_valid_nil s) hvalid)
  | Slabel label body ihbody =>
      simp only [transl_stmt] at htrans
      obtain ⟨nbody, s₀, i₀, ir, hbody, hrest⟩ :=
        bind_inversion (transl_stmt map body nd exits gotos nret rret)
          (fun nbody =>
            match PTree.get label gotos with
            | none => error [.MSG "RTLgen: unbound label"]
            | some node => RTLgen.bind
                (handle_error (update_instr node (.Inop nbody))
                  (error [.MSG "Multiply-defined label ", .CTX label]))
                (fun _ => ret nbody))
          ns s s' incr htrans
      cases hget : PTree.get label gotos with
      | none => simp [hget, error] at hrest
      | some node =>
          simp only [hget] at hrest
          obtain ⟨u, s₁, i₁, i₂, hhandled, hret⟩ :=
            bind_inversion
              (handle_error (update_instr node (.Inop nbody))
                (error [.MSG "Multiply-defined label ", .CTX label]))
              (fun _ => ret nbody) ns s₀ s' ir hrest
          have hupdate := handle_update_success hhandled
          unfold ret at hret
          cases hret
          exact .tr_Slabel label body ns nd exits gotos nret rret node
            hget (update_instr_at hupdate)
            (tr_stmt_incr i₁ (ihbody hbody hmap hreturn))
  | Sgoto label =>
      simp only [transl_stmt] at htrans
      cases hget : PTree.get label gotos with
      | none => simp [hget, error] at htrans
      | some node =>
          simp only [hget, ret] at htrans
          cases htrans
          exact .tr_Sgoto label ns nd exits gotos nret rret hget

/-- `RTLgenspec.transl_function_charact`. -/
theorem transl_function_charact [BranchPredictionOracle]
    {f : CminorSel.Function} {tf : RTL.Function}
    (htrans : transl_function f = .ok tf) : tr_function f tf := by
  unfold transl_function at htrans
  cases hfun : transl_fun f init_state with
  | Error msg => simp [hfun] at htrans
  | OK result sfinal ifinal =>
      simp only [hfun] at htrans
      cases result with
      | mk finalEntry finalParams =>
          cases htrans
          simp only [transl_fun] at hfun
          obtain ⟨labels, s₀, ilabels, ir₀, hlabels, hrest₀⟩ :=
            bind_inversion
              (reserve_labels f.fn_body (PTree.empty node))
              (fun labels => bind2 (add_vars init_mapping f.fn_params)
                (fun rparams map₁ => bind2 (add_vars map₁ f.fn_vars)
                  (fun _rvars map₂ => RTLgen.bind new_reg
                    (fun rret => RTLgen.bind
                      (add_instr (.Ireturn (ret_reg f.fn_sig rret)))
                      (fun nret => RTLgen.bind
                        (transl_stmt map₂ f.fn_body nret [] labels nret
                          (ret_reg f.fn_sig rret))
                        (fun entry => ret (entry, rparams)))))))
              (finalEntry, finalParams) init_state sfinal ifinal hfun
          obtain ⟨rparams, map₁, s₁, iparams, ir₁, hparams, hrest₁⟩ :=
            bind2_inversion (add_vars init_mapping f.fn_params)
              (fun rparams map₁ => bind2 (add_vars map₁ f.fn_vars)
                (fun _rvars map₂ => RTLgen.bind new_reg
                  (fun rret => RTLgen.bind
                    (add_instr (.Ireturn (ret_reg f.fn_sig rret)))
                    (fun nret => RTLgen.bind
                      (transl_stmt map₂ f.fn_body nret [] labels nret
                        (ret_reg f.fn_sig rret))
                      (fun entry => ret (entry, rparams))))))
              (finalEntry, finalParams) s₀ sfinal ir₀ hrest₀
          obtain ⟨rvars, map₂, s₂, ivars, ir₂, hvars, hrest₂⟩ :=
            bind2_inversion (add_vars map₁ f.fn_vars)
              (fun _rvars map₂ => RTLgen.bind new_reg
                (fun rret => RTLgen.bind
                  (add_instr (.Ireturn (ret_reg f.fn_sig rret)))
                  (fun nret => RTLgen.bind
                    (transl_stmt map₂ f.fn_body nret [] labels nret
                      (ret_reg f.fn_sig rret))
                    (fun entry => ret (entry, rparams)))))
              (finalEntry, finalParams) s₁ sfinal ir₁ hrest₁
          obtain ⟨rret, s₃, iret, ir₃, hnew, hrest₃⟩ :=
            bind_inversion new_reg
              (fun rret => RTLgen.bind
                (add_instr (.Ireturn (ret_reg f.fn_sig rret)))
                (fun nret => RTLgen.bind
                  (transl_stmt map₂ f.fn_body nret [] labels nret
                    (ret_reg f.fn_sig rret))
                  (fun entry => ret (entry, rparams))))
              (finalEntry, finalParams) s₂ sfinal ir₂ hrest₂
          obtain ⟨nret, s₄, ireturn, ir₄, hadd, hrest₄⟩ :=
            bind_inversion (add_instr (.Ireturn (ret_reg f.fn_sig rret)))
              (fun nret => RTLgen.bind
                (transl_stmt map₂ f.fn_body nret [] labels nret
                  (ret_reg f.fn_sig rret))
                (fun entry => ret (entry, rparams)))
              (finalEntry, finalParams) s₃ sfinal ir₃ hrest₃
          obtain ⟨entry, s₅, ibody, iend, hbodytrans, hend⟩ :=
            bind_inversion
              (transl_stmt map₂ f.fn_body nret [] labels nret
                (ret_reg f.fn_sig rret))
              (fun entry => ret (entry, rparams))
              (finalEntry, finalParams) s₄ sfinal ir₄ hrest₄
          unfold ret at hend
          cases hend
          obtain ⟨_, hmap₁⟩ :=
            add_vars_valid f.fn_params hparams (init_mapping_valid s₀)
          obtain ⟨_, hmap₂⟩ := add_vars_valid f.fn_vars hvars hmap₁
          have hreturn₃ := new_reg_return_ok (sig := f.fn_sig) hnew hmap₂
          have hbody := transl_stmt_charact hbodytrans
            (map_valid_incr (state_incr_trans iret ireturn) hmap₂)
            (return_reg_ok_incr hreturn₃ ireturn)
          exact .tr_function_intro f sfinal.st_code finalParams map₁ s₀ s₁
            iparams rvars map₂ s₂ ivars finalEntry labels nret rret
            (ret_reg f.fn_sig rret) hparams hvars rfl hbody
            (instr_at_incr ibody (add_instr_at hadd))

end RTLgenspec
end LCC
