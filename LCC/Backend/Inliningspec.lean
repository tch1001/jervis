/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Inliningspec.v`.

  This module gives the relational specification used to reason about the
  executable RTL inliner.
-/
import LCC.Backend.Inlining

namespace LCC
namespace Inliningspec

open RTL Inlining

/-! ## Soundness of function environments -/

/-- `Inliningspec.fenv_compat`. -/
def fenv_compat (p : program) (fenv : funenv) : Prop :=
  ∀ id f, PTree.get id fenv = some f →
    PTree.get id (prog_defmap p) = some (.Gfun (.Internal f))

/-- `Inliningspec.funenv_program_compat`. -/
theorem funenv_program_compat [InliningOracle] (p : program) :
    fenv_compat p (funenv_program p) := by
  let info := inlining_analysis p
  let P : PTree.t (Globdef fundef Unit) → funenv → Prop :=
    fun dm fe => ∀ id f, PTree.get id fe = some f →
      PTree.get id dm = some (.Gfun (.Internal f))
  have add : ∀ dm fe id gd, P dm fe →
      P (PTree.set id gd dm) (add_globdef info fe (id, gd)) := by
    intro dm fe id gd hP id' f hget
    cases gd with
    | Gvar v =>
        simp only [add_globdef] at hget
        rw [PTree.grspec] at hget
        split at hget
        · contradiction
        · rename_i hne
          rw [PTree.gso id' id (.Gvar v) dm hne]
          exact hP id' f hget
    | Gfun fd =>
        cases fd with
        | External ef =>
            simp only [add_globdef] at hget
            rw [PTree.grspec] at hget
            split at hget
            · contradiction
            · rename_i hne
              rw [PTree.gso id' id (.Gfun (.External ef)) dm hne]
              exact hP id' f hget
        | Internal fn =>
            simp only [add_globdef] at hget
            split at hget
            · rename_i hinl
              rw [PTree.gsspec] at hget
              by_cases heq : id' = id
              · subst id'
                rw [PTree.gss]
                have hfn : fn = f := by simpa using hget
                subst f
                rfl
              · rw [PTree.gso id' id (.Gfun (.Internal fn)) dm heq]
                simp only [if_neg heq] at hget
                exact hP id' f hget
            · rename_i hnot
              rw [PTree.grspec] at hget
              split at hget
              · contradiction
              · rename_i hne
                rw [PTree.gso id' id (.Gfun (.Internal fn)) dm hne]
                exact hP id' f hget
  have fold : ∀ (defs : List (Ident × Globdef fundef Unit)) dm fe, P dm fe →
      P (defs.foldl (fun m entry => PTree.set entry.1 entry.2 m) dm)
        (defs.foldl (add_globdef info) fe) := by
    intro defs
    induction defs with
    | nil => exact fun _ _ h => h
    | cons entry rest ih =>
        intro dm fe h
        simp only [List.foldl_cons]
        exact ih _ _ (add dm fe entry.1 entry.2 h)
  intro id f hget
  have hP := fold p.prog_defs (PTree.empty _) (PTree.empty _) (by
    intro id f h
    rw [PTree.gempty] at h
    contradiction)
  exact hP id f (by simpa [funenv_program, info] using hget)

/-- `Inliningspec.fenv_compat_linkorder`. -/
theorem fenv_compat_linkorder {cunit prog : program} {fe : funenv}
    (horder : linkorder cunit prog) (hcompat : fenv_compat cunit fe) :
    fenv_compat prog fe := by
  intro id f hget
  have hsource := hcompat id f hget
  obtain ⟨gd, htarget, hlink⟩ :=
    prog_defmap_linkorder cunit prog id (.Gfun (.Internal f)) horder hsource
  cases hlink with
  | fun_def hfd =>
      cases hfd with
      | refl => exact htarget

/-! ## Properties of shifting -/

/-- `Inliningspec.shiftpos_eq`, on the canonical natural embedding. -/
theorem shiftpos_eq (x n : Pos) :
    (shiftpos x n).toNat = x.toNat + n.toNat - 1 :=
  Inlining.shiftpos_toNat x n

/-- `Inliningspec.shiftpos_inj`. -/
theorem shiftpos_inj {x y n : Pos} (h : shiftpos x n = shiftpos y n) : x = y := by
  apply Pos.toNat_injective
  have hnat := congrArg Pos.toNat h
  rw [shiftpos_eq, shiftpos_eq] at hnat
  have hx := Pos.toNat_pos x
  have hy := Pos.toNat_pos y
  have hn := Pos.toNat_pos n
  omega

/-- `Inliningspec.shiftpos_diff`. -/
theorem shiftpos_diff {x y n : Pos} (hxy : x ≠ y) :
    shiftpos x n ≠ shiftpos y n := by
  intro h
  exact hxy (shiftpos_inj h)

/-- `Inliningspec.shiftpos_above`. -/
theorem shiftpos_above (x n : Pos) : Pos.le n (shiftpos x n) := by
  unfold Pos.le
  rw [shiftpos_eq]
  have hx := Pos.toNat_pos x
  omega

/-- `Inliningspec.shiftpos_not_below`. -/
theorem shiftpos_not_below {x n : Pos} (h : Pos.lt (shiftpos x n) n) : False := by
  unfold Pos.lt at h
  have habove := shiftpos_above x n
  unfold Pos.le at habove
  omega

/-- `Inliningspec.shiftpos_below`. -/
theorem shiftpos_below (x n : Pos) : Pos.lt (shiftpos x n) (posAdd x n) := by
  unfold Pos.lt
  rw [shiftpos_eq, toNat_posAdd]
  have hx := Pos.toNat_pos x
  have hn := Pos.toNat_pos n
  omega

/-- `Inliningspec.shiftpos_le`. -/
theorem shiftpos_le {x y n : Pos} (hxy : Pos.le x y) :
    Pos.le (shiftpos x n) (shiftpos y n) := by
  unfold Pos.le at hxy ⊢
  rw [shiftpos_eq, shiftpos_eq]
  have hx := Pos.toNat_pos x
  have hn := Pos.toNat_pos n
  omega

private theorem posAdd_comm (x y : Pos) : posAdd x y = posAdd y x := by
  apply Pos.toNat_injective
  rw [toNat_posAdd, toNat_posAdd]
  omega

private theorem le_posAdd_left (x y : Pos) : Pos.le x (posAdd x y) := by
  unfold Pos.le
  rw [toNat_posAdd]
  omega

private theorem posAdd_mono_right {x y n : Pos} (hxy : Pos.le x y) :
    Pos.le (posAdd n x) (posAdd n y) := by
  unfold Pos.le at hxy ⊢
  rw [toNat_posAdd, toNat_posAdd]
  omega

/-! ## Working with the state monad -/

/-- `Inliningspec.bind_inversion`. -/
theorem bind_inversion (f : Mon A) (g : A → Mon B) (y : B)
    (s₁ s₃ : Inlining.State) (i : Sincr s₁ s₃)
    (h : Inlining.bind f g s₁ = .R y s₃ i) :
    ∃ x s₂ i₁ i₂,
      f s₁ = .R x s₂ i₁ ∧ g x s₂ = .R y s₃ i₂ := by
  unfold Inlining.bind at h
  cases hf : f s₁ with
  | R x s₂ i₁ =>
      rw [hf] at h
      simp only at h
      cases hg : g x s₂ with
      | R z s₄ i₂ =>
          rw [hg] at h
          simp only at h
          cases h
          exact ⟨x, s₂, i₁, i₂, rfl, hg⟩

/-- `Inliningspec.mlist_iter2`. -/
def mlist_iter2 (f : A → B → Mon Unit) : List (A × B) → Mon Unit
  | [] => ret ()
  | (x, y) :: rest => do
      let _ ← f x y
      mlist_iter2 f rest

/-- State projection of a monotone computation. -/
private def runState (f : Mon A) (s : Inlining.State) : Inlining.State :=
  match f s with
  | .R _ s' _ => s'

/-- `Inliningspec.mlist_iter2_fold`. -/
theorem mlist_iter2_fold (f : A → B → Mon Unit)
    (l : List (A × B)) (s : Inlining.State) :
    ∃ i, mlist_iter2 f l s = .R ()
      (l.foldl (fun st p => runState (f p.1 p.2) st) s) i := by
  induction l generalizing s with
  | nil => exact ⟨sincr_refl s, rfl⟩
  | cons head tail ih =>
      obtain ⟨x, y⟩ := head
      cases hf : f x y s with
      | R u s₁ i₁ =>
          cases u
          obtain ⟨i₂, hi₂⟩ := ih s₁
          have hfold :
              ((x, y) :: tail).foldl
                  (fun st p => runState (f p.1 p.2) st) s =
                tail.foldl (fun st p => runState (f p.1 p.2) st) s₁ := by
            simp only [List.foldl_cons, runState, hf]
          rw [hfold]
          refine ⟨sincr_trans i₁ i₂, ?_⟩
          change Inlining.bind (f x y) (fun _ => mlist_iter2 f tail) s = _
          unfold Inlining.bind
          rw [hf]
          simp only
          rw [hi₂]

private theorem mlist_iter2_eq_list_mfold
    (f : Pos → A → Mon Unit) (l : List (Pos × A)) :
    mlist_iter2 f l = list_mfold f l := by
  induction l with
  | nil => rfl
  | cons head tail ih =>
      obtain ⟨key, value⟩ := head
      simp only [mlist_iter2, list_mfold]
      rw [ih]

/-- `Inliningspec.ptree_mfold_spec`. -/
theorem ptree_mfold_spec (f : Pos → A → Mon Unit) (t : PTree.t A)
    (s : Inlining.State) (x : Unit) (s' : Inlining.State) (i : Sincr s s')
    (h : ptree_mfold f t s = .R x s' i) :
    ∃ i', mlist_iter2 f (PTree.elements t) s = .R () s' i' := by
  cases x
  refine ⟨i, ?_⟩
  rw [mlist_iter2_eq_list_mfold]
  exact h

/-! ## Relational specification of move insertion -/

/-- `Inliningspec.tr_moves`. -/
inductive tr_moves (c : code) : node → List reg → List reg → node → Prop where
  | cons {pc₁ src srcs dst dsts pc₂ pc₃}
      (rest : tr_moves c pc₁ srcs dsts pc₂)
      (instr : PTree.get pc₂ c =
        some (.Iop .Omove [src] dst pc₃)) :
      tr_moves c pc₁ (src :: srcs) (dst :: dsts) pc₃
  | nil {srcs dsts pc} (done : srcs = [] ∨ dsts = []) :
      tr_moves c pc srcs dsts pc

private theorem add_instr_other {instr : Instruction} {s s' : Inlining.State}
    {x : node} {i : Sincr s s'} (h : add_instr instr s = .R x s' i)
    {pc : node} (hne : pc ≠ s.st_nextnode) :
    PTree.get pc s'.st_code = PTree.get pc s.st_code := by
  unfold add_instr at h
  cases h
  exact PTree.gso pc s.st_nextnode instr s.st_code hne

private theorem add_instr_same {instr : Instruction} {s s' : Inlining.State}
    {x : node} {i : Sincr s s'} (h : add_instr instr s = .R x s' i) :
    PTree.get s.st_nextnode s'.st_code = some instr := by
  unfold add_instr at h
  cases h
  exact PTree.gss s.st_nextnode instr s.st_code

/-- `Inliningspec.set_instr_other`. -/
theorem set_instr_other {pc : node} {instr : Instruction}
    {s s' : Inlining.State} {x : Unit} {i : Sincr s s'}
    (h : set_instr pc instr s = .R x s' i) {pc' : node}
    (hne : pc' ≠ pc) :
    PTree.get pc' s'.st_code = PTree.get pc' s.st_code := by
  unfold set_instr at h
  cases h
  exact PTree.gso pc' pc instr s.st_code hne

/-- `Inliningspec.set_instr_same`. -/
theorem set_instr_same {pc : node} {instr : Instruction}
    {s s' : Inlining.State} {x : Unit} {i : Sincr s s'}
    (h : set_instr pc instr s = .R x s' i) {c : code}
    (hcode : PTree.get pc c = PTree.get pc s'.st_code) :
    PTree.get pc c = some instr := by
  rw [hcode]
  unfold set_instr at h
  cases h
  exact PTree.gss pc instr s.st_code

/-- `Inliningspec.add_moves_unchanged`. -/
theorem add_moves_unchanged {srcs dsts : List reg} {pc₂ : node}
    {s s' : Inlining.State} {pc₁ : node} {i : Sincr s s'} {pc : node}
    (h : add_moves srcs dsts pc₂ s = .R pc₁ s' i)
    (hout : Pos.lt pc s.st_nextnode ∨ Pos.le s'.st_nextnode pc) :
    PTree.get pc s'.st_code = PTree.get pc s.st_code := by
  induction srcs generalizing dsts pc₂ s pc₁ s' i with
  | nil =>
      unfold add_moves at h
      unfold ret at h
      cases h
      rfl
  | cons src srcs ih =>
      cases dsts with
      | nil =>
          unfold add_moves at h
          unfold ret at h
          cases h
          rfl
      | cons dst dsts =>
          unfold add_moves at h
          obtain ⟨fresh, smid, i₁, i₂, hadd, hrest⟩ :=
            bind_inversion
              (add_instr (.Iop .Omove [src] dst pc₂))
              (fun fresh => add_moves srcs dsts fresh)
              pc₁ s s' i h
          have hmid :
              PTree.get pc s'.st_code = PTree.get pc smid.st_code := by
            apply ih hrest
            rcases hout with hlt | hle
            · cases i₁ with
              | intro _ hn _ => exact Or.inl (Pos.lt_le_trans hlt hn)
            · exact Or.inr hle
          calc
            PTree.get pc s'.st_code = PTree.get pc smid.st_code := hmid
            _ = PTree.get pc s.st_code := by
              apply add_instr_other hadd
              rcases hout with hlt | hle
              · intro heq
                subst pc
                exact (Pos.lt_irrefl s.st_nextnode) hlt
              · intro heq
                subst pc
                unfold add_instr at hadd
                cases hadd
                cases i₂ with
                | intro _ hn _ =>
                    unfold Pos.le at hle hn
                    simp only at hn
                    rw [Pos.toNat_succ] at hn
                    omega

/-- `Inliningspec.add_moves_spec`. -/
theorem add_moves_spec {srcs dsts : List reg} {pc₂ : node}
    {s s' : Inlining.State} {pc₁ : node} {i : Sincr s s'} {c : code}
    (h : add_moves srcs dsts pc₂ s = .R pc₁ s' i)
    (hcode : ∀ pc, Pos.le s.st_nextnode pc → Pos.lt pc s'.st_nextnode →
      PTree.get pc c = PTree.get pc s'.st_code) :
    tr_moves c pc₁ srcs dsts pc₂ := by
  induction srcs generalizing dsts pc₂ s pc₁ s' i with
  | nil =>
      unfold add_moves at h
      unfold ret at h
      cases h
      exact .nil (Or.inl rfl)
  | cons src srcs ih =>
      cases dsts with
      | nil =>
          unfold add_moves at h
          unfold ret at h
          cases h
          exact .nil (Or.inr rfl)
      | cons dst dsts =>
          unfold add_moves at h
          obtain ⟨fresh, smid, i₁, i₂, hadd, hrest⟩ :=
            bind_inversion
              (add_instr (.Iop .Omove [src] dst pc₂))
              (fun fresh => add_moves srcs dsts fresh)
              pc₁ s s' i h
          have hfresh : fresh = s.st_nextnode := by
            unfold add_instr at hadd
            cases hadd
            rfl
          apply tr_moves.cons (pc₂ := fresh) (ih hrest ?_)
          · have hleFresh : Pos.le s.st_nextnode fresh := by
              rw [hfresh]
              exact Pos.le_refl _
            have hltMid : Pos.lt fresh smid.st_nextnode := by
              unfold add_instr at hadd
              cases hadd
              exact Pos.lt_succ _
            have hltFinal : Pos.lt fresh s'.st_nextnode := by
              cases i₂ with
              | intro _ hn _ => exact Pos.lt_le_trans hltMid hn
            calc
              PTree.get fresh c = PTree.get fresh s'.st_code :=
                hcode fresh hleFresh hltFinal
              _ = PTree.get fresh smid.st_code :=
                add_moves_unchanged hrest (Or.inl hltMid)
              _ = some (.Iop .Omove [src] dst pc₂) := by
                rw [hfresh]
                exact add_instr_same hadd
          · intro pc hle hlt
            apply hcode pc
            · cases i₁ with
              | intro _ hn _ => exact Pos.le_trans hn hle
            · exact hlt

/-! ## Relational specification of CFG expansion -/

/-- `Inliningspec.context_below`. -/
def context_below (ctx₁ ctx₂ : Context) : Prop :=
  Pos.le (posAdd ctx₁.dreg ctx₁.mreg) ctx₂.dreg

/-- `Inliningspec.context_stack_call`. -/
def context_stack_call (ctx₁ ctx₂ : Context) : Prop :=
  0 ≤ ctx₁.mstk ∧ ctx₁.dstk + ctx₁.mstk ≤ ctx₂.dstk

/-- `Inliningspec.context_stack_tailcall`. -/
def context_stack_tailcall (ctx₁ : Context) (f : Function)
    (ctx₂ : Context) : Prop :=
  ctx₂.dstk = align ctx₁.dstk (min_safe_alignment f.fn_stacksize)

mutual

/-- `Inliningspec.tr_instr`. -/
inductive tr_instr (fenv : funenv) (stacksize : Int) :
    Context → node → Instruction → code → Prop where
  | nop {ctx pc c succ}
      (code : PTree.get (spc ctx pc) c = some (.Inop (spc ctx succ))) :
      tr_instr fenv stacksize ctx pc (.Inop succ) c
  | op {ctx pc c op args res succ}
      (bound : Pos.le res ctx.mreg)
      (code : PTree.get (spc ctx pc) c =
        some (.Iop (sop ctx op) (sregs ctx args) (sreg ctx res)
          (spc ctx succ))) :
      tr_instr fenv stacksize ctx pc (.Iop op args res succ) c
  | load {ctx pc c chunk addr args res succ}
      (bound : Pos.le res ctx.mreg)
      (code : PTree.get (spc ctx pc) c =
        some (.Iload chunk (saddr ctx addr) (sregs ctx args) (sreg ctx res)
          (spc ctx succ))) :
      tr_instr fenv stacksize ctx pc (.Iload chunk addr args res succ) c
  | store {ctx pc c chunk addr args src succ}
      (code : PTree.get (spc ctx pc) c =
        some (.Istore chunk (saddr ctx addr) (sregs ctx args) (sreg ctx src)
          (spc ctx succ))) :
      tr_instr fenv stacksize ctx pc (.Istore chunk addr args src succ) c
  | call {ctx pc c sig ros args res succ}
      (bound : Pos.le res ctx.mreg)
      (code : PTree.get (spc ctx pc) c =
        some (.Icall sig (sros ctx ros) (sregs ctx args) (sreg ctx res)
          (spc ctx succ))) :
      tr_instr fenv stacksize ctx pc (.Icall sig ros args res succ) c
  | call_inlined {ctx pc sig id args res succ c f pc₁ ctx'}
      (bound : Pos.le res ctx.mreg)
      (found : PTree.get id fenv = some f)
      (code : PTree.get (spc ctx pc) c = some (.Inop pc₁))
      (moves : tr_moves c pc₁ (sregs ctx args) (sregs ctx' f.fn_params)
        (spc ctx' f.fn_entrypoint))
      (body : tr_funbody fenv stacksize ctx' f c)
      (retinfo : ctx'.retinfo = some (spc ctx succ, sreg ctx res))
      (below : context_below ctx ctx')
      (stack : context_stack_call ctx ctx') :
      tr_instr fenv stacksize ctx pc
        (.Icall sig (.inr id) args res succ) c
  | tailcall {ctx pc c sig ros args}
      (code : PTree.get (spc ctx pc) c =
        some (.Itailcall sig (sros ctx ros) (sregs ctx args)))
      (retinfo : ctx.retinfo = none) :
      tr_instr fenv stacksize ctx pc (.Itailcall sig ros args) c
  | tailcall_call {ctx pc c sig ros args res succ}
      (code : PTree.get (spc ctx pc) c =
        some (.Icall sig (sros ctx ros) (sregs ctx args) res succ))
      (retinfo : ctx.retinfo = some (succ, res)) :
      tr_instr fenv stacksize ctx pc (.Itailcall sig ros args) c
  | tailcall_inlined {ctx pc sig id args c f pc₁ ctx'}
      (found : PTree.get id fenv = some f)
      (code : PTree.get (spc ctx pc) c = some (.Inop pc₁))
      (moves : tr_moves c pc₁ (sregs ctx args) (sregs ctx' f.fn_params)
        (spc ctx' f.fn_entrypoint))
      (body : tr_funbody fenv stacksize ctx' f c)
      (retinfo : ctx'.retinfo = ctx.retinfo)
      (below : context_below ctx ctx')
      (stack : context_stack_tailcall ctx f ctx') :
      tr_instr fenv stacksize ctx pc (.Itailcall sig (.inr id) args) c
  | builtin {ctx pc c ef args res succ}
      (bound : match res with
        | .BR r => Pos.le r ctx.mreg
        | _ => True)
      (code : PTree.get (spc ctx pc) c =
        some (.Ibuiltin ef (args.map (sbuiltinarg ctx)) (sbuiltinres ctx res)
          (spc ctx succ))) :
      tr_instr fenv stacksize ctx pc (.Ibuiltin ef args res succ) c
  | cond {ctx pc cond args ifso ifnot c}
      (code : PTree.get (spc ctx pc) c =
        some (.Icond cond (sregs ctx args) (spc ctx ifso) (spc ctx ifnot))) :
      tr_instr fenv stacksize ctx pc (.Icond cond args ifso ifnot) c
  | jumptable {ctx pc r table c}
      (code : PTree.get (spc ctx pc) c =
        some (.Ijumptable (sreg ctx r) (table.map (spc ctx)))) :
      tr_instr fenv stacksize ctx pc (.Ijumptable r table) c
  | return_ {ctx pc result c}
      (code : PTree.get (spc ctx pc) c =
        some (.Ireturn (result.map (sreg ctx))))
      (retinfo : ctx.retinfo = none) :
      tr_instr fenv stacksize ctx pc (.Ireturn result) c
  | return_inlined {ctx pc result c rinfo}
      (code : PTree.get (spc ctx pc) c =
        some (inline_return ctx result rinfo))
      (retinfo : ctx.retinfo = some rinfo) :
      tr_instr fenv stacksize ctx pc (.Ireturn result) c

/-- `Inliningspec.tr_funbody`. -/
inductive tr_funbody (fenv : funenv) (stacksize : Int) :
    Context → Function → code → Prop where
  | intro {ctx f c}
      (params : ∀ r, r ∈ f.fn_params → Pos.le r ctx.mreg)
      (instructions : ∀ pc instr, PTree.get pc f.fn_code = some instr →
        tr_instr fenv stacksize ctx pc instr c)
      (local_stack : ctx.mstk = max f.fn_stacksize 0)
      (aligned : min_safe_alignment f.fn_stacksize ∣ ctx.dstk)
      (nonnegative : 0 ≤ ctx.dstk)
      (stack_bound : ctx.dstk + ctx.mstk ≤ stacksize) :
      tr_funbody fenv stacksize ctx f c

end

/-- `Inliningspec.fenv_agree`. -/
def fenv_agree (fenv : funenv) (fe : funenv) : Prop :=
  ∀ id f, PTree.get id fe = some f → PTree.get id fenv = some f

/-! ## Code preservation during recursive expansion -/

section ExpansionPreservation

variable {fe : funenv}
variable {rec : ∀ fe', size_fenv fe' < size_fenv fe →
  Context → Function → Mon Unit}

variable (rec_unchanged :
  ∀ fe' (hsmall : size_fenv fe' < size_fenv fe) ctx f s x s' i pc,
    rec fe' hsmall ctx f s = .R x s' i →
    Pos.le ctx.dpc s.st_nextnode → Pos.lt pc ctx.dpc →
    PTree.get pc s'.st_code = PTree.get pc s.st_code)

private theorem reserve_nodes_code {amount : Pos} {s s' : Inlining.State}
    {x : Pos} {i : Sincr s s'} (h : reserve_nodes amount s = .R x s' i)
    (pc : node) : PTree.get pc s'.st_code = PTree.get pc s.st_code := by
  unfold reserve_nodes at h
  cases h
  rfl

private theorem reserve_nodes_value {amount : Pos} {s s' : Inlining.State}
    {x : Pos} {i : Sincr s s'} (h : reserve_nodes amount s = .R x s' i) :
    x = s.st_nextnode := by
  unfold reserve_nodes at h
  cases h
  rfl

private theorem reserve_nodes_nextnode {amount : Pos} {s s' : Inlining.State}
    {x : Pos} {i : Sincr s s'} (h : reserve_nodes amount s = .R x s' i) :
    s'.st_nextnode = posAdd s.st_nextnode amount := by
  unfold reserve_nodes at h
  cases h
  rfl

private theorem reserve_nodes_nextreg {amount : Pos} {s s' : Inlining.State}
    {x : Pos} {i : Sincr s s'} (h : reserve_nodes amount s = .R x s' i) :
    s'.st_nextreg = s.st_nextreg := by
  unfold reserve_nodes at h
  cases h
  rfl

private theorem reserve_regs_code {amount : Pos} {s s' : Inlining.State}
    {x : Pos} {i : Sincr s s'} (h : reserve_regs amount s = .R x s' i)
    (pc : node) : PTree.get pc s'.st_code = PTree.get pc s.st_code := by
  unfold reserve_regs at h
  cases h
  rfl

private theorem reserve_regs_value {amount : Pos} {s s' : Inlining.State}
    {x : Pos} {i : Sincr s s'} (h : reserve_regs amount s = .R x s' i) :
    x = s.st_nextreg := by
  unfold reserve_regs at h
  cases h
  rfl

private theorem reserve_regs_nextnode {amount : Pos} {s s' : Inlining.State}
    {x : Pos} {i : Sincr s s'} (h : reserve_regs amount s = .R x s' i) :
    s'.st_nextnode = s.st_nextnode := by
  unfold reserve_regs at h
  cases h
  rfl

private theorem reserve_regs_nextreg {amount : Pos} {s s' : Inlining.State}
    {x : Pos} {i : Sincr s s'} (h : reserve_regs amount s = .R x s' i) :
    s'.st_nextreg = posAdd s.st_nextreg amount := by
  unfold reserve_regs at h
  cases h
  rfl

include rec_unchanged in
private theorem inline_function_unchanged {ctx : Context} {id : Ident}
    {f : Function} {hfound : PTree.get id fe = some f} {args : List reg}
    {retpc : node} {retreg : reg} {s s' : Inlining.State} {entry : node}
    {i : Sincr s s'}
    (h : inline_function fe rec ctx id f hfound args retpc retreg s =
      .R entry s' i) {pc : node} (hpc : Pos.lt pc s.st_nextnode) :
    PTree.get pc s'.st_code = PTree.get pc s.st_code := by
  unfold inline_function at h
  obtain ⟨dpc, s₁, i₁, irest₁, hnodes, hrest₁⟩ :=
    bind_inversion _ _ _ _ _ _ h
  obtain ⟨dreg, s₂, i₂, irest₂, hregs, hrest₂⟩ :=
    bind_inversion _ _ _ _ _ _ hrest₁
  obtain ⟨u, s₃, i₃, i₄, hrec, hmoves⟩ :=
    bind_inversion _ _ _ _ _ _ hrest₂
  have hdpc : dpc = s.st_nextnode := reserve_nodes_value hnodes
  have hpc₃ : Pos.lt pc s₃.st_nextnode := by
    cases i₁ with
    | intro _ hn₁ _ =>
        cases i₂ with
        | intro _ hn₂ _ =>
            cases i₃ with
            | intro _ hn₃ _ =>
                exact Pos.lt_le_trans hpc
                  (Pos.le_trans hn₁ (Pos.le_trans hn₂ hn₃))
  have hctxle :
      Pos.le
        (callcontext ctx dpc dreg (max_reg_function f) f.fn_stacksize
          retpc retreg).dpc
        s₂.st_nextnode := by
    dsimp only [callcontext]
    rw [hdpc]
    cases i₁ with
    | intro _ hn₁ _ =>
        cases i₂ with
        | intro _ hn₂ _ => exact Pos.le_trans hn₁ hn₂
  have hpclt : Pos.lt pc
      (callcontext ctx dpc dreg (max_reg_function f) f.fn_stacksize
        retpc retreg).dpc := by
    dsimp only [callcontext]
    rwa [hdpc]
  calc
    PTree.get pc s'.st_code = PTree.get pc s₃.st_code :=
      add_moves_unchanged hmoves (Or.inl hpc₃)
    _ = PTree.get pc s₂.st_code :=
      rec_unchanged _ _ _ _ _ _ _ _ _ hrec hctxle hpclt
    _ = PTree.get pc s₁.st_code := reserve_regs_code hregs pc
    _ = PTree.get pc s.st_code := reserve_nodes_code hnodes pc

include rec_unchanged in
private theorem inline_tail_function_unchanged {ctx : Context} {id : Ident}
    {f : Function} {hfound : PTree.get id fe = some f} {args : List reg}
    {s s' : Inlining.State} {entry : node} {i : Sincr s s'}
    (h : inline_tail_function fe rec ctx id f hfound args s =
      .R entry s' i) {pc : node} (hpc : Pos.lt pc s.st_nextnode) :
    PTree.get pc s'.st_code = PTree.get pc s.st_code := by
  unfold inline_tail_function at h
  obtain ⟨dpc, s₁, i₁, irest₁, hnodes, hrest₁⟩ :=
    bind_inversion _ _ _ _ _ _ h
  obtain ⟨dreg, s₂, i₂, irest₂, hregs, hrest₂⟩ :=
    bind_inversion _ _ _ _ _ _ hrest₁
  obtain ⟨u, s₃, i₃, i₄, hrec, hmoves⟩ :=
    bind_inversion _ _ _ _ _ _ hrest₂
  have hdpc : dpc = s.st_nextnode := reserve_nodes_value hnodes
  have hpc₃ : Pos.lt pc s₃.st_nextnode := by
    cases i₁ with
    | intro _ hn₁ _ =>
        cases i₂ with
        | intro _ hn₂ _ =>
            cases i₃ with
            | intro _ hn₃ _ =>
                exact Pos.lt_le_trans hpc
                  (Pos.le_trans hn₁ (Pos.le_trans hn₂ hn₃))
  have hctxle :
      Pos.le
        (tailcontext ctx dpc dreg (max_reg_function f) f.fn_stacksize).dpc
        s₂.st_nextnode := by
    dsimp only [tailcontext]
    rw [hdpc]
    cases i₁ with
    | intro _ hn₁ _ =>
        cases i₂ with
        | intro _ hn₂ _ => exact Pos.le_trans hn₁ hn₂
  have hpclt : Pos.lt pc
      (tailcontext ctx dpc dreg (max_reg_function f) f.fn_stacksize).dpc := by
    dsimp only [tailcontext]
    rwa [hdpc]
  calc
    PTree.get pc s'.st_code = PTree.get pc s₃.st_code :=
      add_moves_unchanged hmoves (Or.inl hpc₃)
    _ = PTree.get pc s₂.st_code :=
      rec_unchanged _ _ _ _ _ _ _ _ _ hrec hctxle hpclt
    _ = PTree.get pc s₁.st_code := reserve_regs_code hregs pc
    _ = PTree.get pc s.st_code := reserve_nodes_code hnodes pc

include rec_unchanged in
/-- `Inliningspec.expand_instr_unchanged`. -/
theorem expand_instr_unchanged {ctx : Context} {pc : node}
    {instr : Instruction} {s s' : Inlining.State} {x : Unit}
    {i : Sincr s s'} {pc' : node}
    (h : expand_instr fe rec ctx pc instr s = .R x s' i)
    (_hctx : Pos.le ctx.dpc s.st_nextnode)
    (hpc : Pos.lt pc' s.st_nextnode)
    (hne : pc' ≠ spc ctx pc) :
    PTree.get pc' s'.st_code = PTree.get pc' s.st_code := by
  unfold expand_instr at h
  cases instr with
  | Inop succ => exact set_instr_other h hne
  | Iop op args res succ => exact set_instr_other h hne
  | Iload chunk addr args dst succ => exact set_instr_other h hne
  | Istore chunk addr args src succ => exact set_instr_other h hne
  | Icall sig ros args res succ =>
      simp only at h
      cases hcan : can_inline fe ros with
      | Cannot_inline =>
          rw [hcan] at h
          simp only at h
          exact set_instr_other h hne
      | Can_inline id f hros hfound =>
          rw [hcan] at h
          simp only at h
          obtain ⟨entry, smid, i₁, i₂, hinline, hset⟩ :=
            bind_inversion _ _ _ _ _ _ h
          calc
            PTree.get pc' s'.st_code = PTree.get pc' smid.st_code :=
              set_instr_other hset hne
            _ = PTree.get pc' s.st_code :=
              inline_function_unchanged rec_unchanged hinline hpc
  | Itailcall sig ros args =>
      simp only at h
      cases hcan : can_inline fe ros with
      | Cannot_inline =>
          rw [hcan] at h
          simp only at h
          cases hret : ctx.retinfo with
          | none =>
              rw [hret] at h
              exact set_instr_other h hne
          | some retinfo =>
              rw [hret] at h
              obtain ⟨retpc, retreg⟩ := retinfo
              exact set_instr_other h hne
      | Can_inline id f hros hfound =>
          rw [hcan] at h
          simp only at h
          obtain ⟨entry, smid, i₁, i₂, hinline, hset⟩ :=
            bind_inversion _ _ _ _ _ _ h
          calc
            PTree.get pc' s'.st_code = PTree.get pc' smid.st_code :=
              set_instr_other hset hne
            _ = PTree.get pc' s.st_code :=
              inline_tail_function_unchanged rec_unchanged hinline hpc
  | Ibuiltin ef args res succ => exact set_instr_other h hne
  | Icond cond args ifso ifnot => exact set_instr_other h hne
  | Ijumptable arg table => exact set_instr_other h hne
  | Ireturn result =>
      simp only at h
      cases hret : ctx.retinfo with
      | none =>
          rw [hret] at h
          exact set_instr_other h hne
      | some retinfo =>
          rw [hret] at h
          exact set_instr_other h hne

include rec_unchanged in
/-- `Inliningspec.iter_expand_instr_unchanged`. -/
theorem iter_expand_instr_unchanged {ctx : Context}
    {entries : List (node × Instruction)} {s s' : Inlining.State}
    {x : Unit} {i : Sincr s s'} {pc : node}
    (h : mlist_iter2 (expand_instr fe rec ctx) entries s = .R x s' i)
    (hctx : Pos.le ctx.dpc s.st_nextnode)
    (hpc : Pos.lt pc s.st_nextnode)
    (hfresh : pc ∉ entries.map (fun entry => spc ctx entry.1))
    (_hnorep : ListNorepet (entries.map Prod.fst)) :
    PTree.get pc s'.st_code = PTree.get pc s.st_code := by
  induction entries generalizing s s' x i with
  | nil =>
      unfold mlist_iter2 at h
      unfold ret at h
      cases h
      rfl
  | cons head entries ih =>
      obtain ⟨headpc, instr⟩ := head
      unfold mlist_iter2 at h
      obtain ⟨u, smid, i₁, i₂, hhead, htail⟩ :=
        bind_inversion _ _ _ _ _ _ h
      have hctx' : Pos.le ctx.dpc smid.st_nextnode := by
        cases i₁ with
        | intro _ hn _ => exact Pos.le_trans hctx hn
      have hpc' : Pos.lt pc smid.st_nextnode := by
        cases i₁ with
        | intro _ hn _ => exact Pos.lt_le_trans hpc hn
      have hfreshTail :
          pc ∉ entries.map (fun entry => spc ctx entry.1) := by
        intro hmem
        exact hfresh (List.mem_cons_of_mem _ hmem)
      have hne : pc ≠ spc ctx headpc := by
        intro heq
        apply hfresh
        rw [heq]
        exact List.Mem.head _
      have hnodupTail : ListNorepet (entries.map Prod.fst) := by
        cases _hnorep with
        | cons _ htail => exact htail
      calc
        PTree.get pc s'.st_code = PTree.get pc smid.st_code :=
          ih htail hctx' hpc' hfreshTail hnodupTail
        _ = PTree.get pc s.st_code :=
          expand_instr_unchanged rec_unchanged hhead hctx hpc hne

private theorem request_stack_code {amount : Int} {s s' : Inlining.State}
    {x : Unit} {i : Sincr s s'} (h : request_stack amount s = .R x s' i)
    (pc : node) : PTree.get pc s'.st_code = PTree.get pc s.st_code := by
  unfold request_stack at h
  cases h
  rfl

private theorem request_stack_nextnode {amount : Int} {s s' : Inlining.State}
    {x : Unit} {i : Sincr s s'} (h : request_stack amount s = .R x s' i) :
    s'.st_nextnode = s.st_nextnode := by
  unfold request_stack at h
  cases h
  rfl

private theorem request_stack_nextreg {amount : Int} {s s' : Inlining.State}
    {x : Unit} {i : Sincr s s'} (h : request_stack amount s = .R x s' i) :
    s'.st_nextreg = s.st_nextreg := by
  unfold request_stack at h
  cases h
  rfl

private theorem request_stack_bound {amount : Int} {s s' : Inlining.State}
    {x : Unit} {i : Sincr s s'} (h : request_stack amount s = .R x s' i) :
    amount ≤ s'.st_stksize := by
  unfold request_stack at h
  cases h
  exact Int.le_max_right _ _

include rec_unchanged in
/-- `Inliningspec.expand_cfg_rec_unchanged`. -/
theorem expand_cfg_rec_unchanged {ctx : Context} {f : Function}
    {s s' : Inlining.State} {x : Unit} {i : Sincr s s'} {pc : node}
    (h : expand_cfg_rec fe rec ctx f s = .R x s' i)
    (hctx : Pos.le ctx.dpc s.st_nextnode)
    (hpc : Pos.lt pc ctx.dpc) :
    PTree.get pc s'.st_code = PTree.get pc s.st_code := by
  unfold expand_cfg_rec at h
  obtain ⟨u, smid, i₁, i₂, hstack, hfold⟩ :=
    bind_inversion _ _ _ _ _ _ h
  obtain ⟨ifold, hiter⟩ := ptree_mfold_spec _ _ _ _ _ _ hfold
  have hnext : smid.st_nextnode = s.st_nextnode :=
    request_stack_nextnode hstack
  have hpcNext : Pos.lt pc smid.st_nextnode := by
    rw [hnext]
    exact Pos.lt_le_trans hpc hctx
  have hfresh :
      pc ∉ (PTree.elements f.fn_code).map
        (fun entry => spc ctx entry.1) := by
    intro hmem
    obtain ⟨entry, hentry, heq⟩ := List.mem_map.mp hmem
    obtain ⟨entrypc, instr⟩ := entry
    simp only at heq
    subst pc
    exact shiftpos_not_below hpc
  calc
    PTree.get pc s'.st_code = PTree.get pc smid.st_code :=
      iter_expand_instr_unchanged rec_unchanged hiter
        (by rwa [hnext]) hpcNext hfresh (PTree.elements_keys_norepet _)
    _ = PTree.get pc s.st_code := request_stack_code hstack pc

end ExpansionPreservation

/-- `Inliningspec.expand_cfg_unchanged`. -/
theorem expand_cfg_unchanged {fe : funenv} {ctx : Context} {f : Function}
    {s s' : Inlining.State} {x : Unit} {i : Sincr s s'} {pc : node}
    (h : expand_cfg fe ctx f s = .R x s' i)
    (hctx : Pos.le ctx.dpc s.st_nextnode)
    (hpc : Pos.lt pc ctx.dpc) :
    PTree.get pc s'.st_code = PTree.get pc s.st_code := by
  unfold expand_cfg at h
  rw [unroll_Fixm] at h
  apply expand_cfg_rec_unchanged (rec_unchanged := ?_) h hctx hpc
  intro fe' hsmall ctx' f' s₁ u s₂ i' pc' hrec hctx' hpc'
  exact expand_cfg_unchanged hrec hctx' hpc'
termination_by size_fenv fe
decreasing_by exact hsmall

/-! ## Correctness of recursive CFG expansion -/

section ExpansionSpecification

variable {fenv fe : funenv} {stacksize : Int}
variable {rec : ∀ fe', size_fenv fe' < size_fenv fe →
  Context → Function → Mon Unit}

variable (FE : fenv_agree fenv fe)
variable (rec_unchanged :
  ∀ fe' (hsmall : size_fenv fe' < size_fenv fe) ctx f s x s' i pc,
    rec fe' hsmall ctx f s = .R x s' i →
    Pos.le ctx.dpc s.st_nextnode → Pos.lt pc ctx.dpc →
    PTree.get pc s'.st_code = PTree.get pc s.st_code)
variable (rec_spec :
  ∀ fe' (hsmall : size_fenv fe' < size_fenv fe) ctx f s x s' i c,
    rec fe' hsmall ctx f s = .R x s' i →
    fenv_agree fenv fe' →
    Pos.le (posAdd ctx.dpc (max_pc_function f)) s.st_nextnode →
    ctx.mreg = max_reg_function f →
    Pos.le (posAdd ctx.dreg ctx.mreg) s.st_nextreg →
    0 ≤ ctx.mstk →
    ctx.mstk = max f.fn_stacksize 0 →
    min_safe_alignment f.fn_stacksize ∣ ctx.dstk →
    0 ≤ ctx.dstk →
    s'.st_stksize ≤ stacksize →
    (∀ pc, Pos.le ctx.dpc pc → Pos.lt pc s'.st_nextnode →
      PTree.get pc c = PTree.get pc s'.st_code) →
    tr_funbody fenv stacksize ctx f c)

private theorem fenv_agree_remove (hagrees : fenv_agree fenv fe) {id : Ident} :
    fenv_agree fenv (PTree.remove id fe) := by
  intro id' f hget
  rw [PTree.grspec] at hget
  split at hget
  · contradiction
  · exact hagrees id' f hget

include FE rec_spec in
/-- `Inliningspec.expand_instr_spec`. -/
theorem expand_instr_spec {ctx : Context} {pc : node} {instr : Instruction}
    {s s' : Inlining.State} {x : Unit} {i : Sincr s s'} {c : code}
    (h : expand_instr fe rec ctx pc instr s = .R x s' i)
    (defs : ∀ r, instr_defs instr = some r → Pos.le r ctx.mreg)
    (hpc : Pos.lt (spc ctx pc) s.st_nextnode)
    (hreg : Pos.le (posAdd ctx.dreg ctx.mreg) s.st_nextreg)
    (hmstk : 0 ≤ ctx.mstk) (hdstk : 0 ≤ ctx.dstk)
    (hstack : s'.st_stksize ≤ stacksize)
    (hnew : ∀ pc', Pos.le s.st_nextnode pc' →
      Pos.lt pc' s'.st_nextnode →
      PTree.get pc' c = PTree.get pc' s'.st_code)
    (hsame : PTree.get (spc ctx pc) c =
      PTree.get (spc ctx pc) s'.st_code) :
    tr_instr fenv stacksize ctx pc instr c := by
  unfold expand_instr at h
  cases instr with
  | Inop succ =>
      exact .nop (set_instr_same h hsame)
  | Iop op args res succ =>
      exact .op (defs res rfl) (set_instr_same h hsame)
  | Iload chunk addr args dst succ =>
      exact .load (defs dst rfl) (set_instr_same h hsame)
  | Istore chunk addr args src succ =>
      exact .store (set_instr_same h hsame)
  | Icall sig ros args res succ =>
      simp only at h
      cases hcan : can_inline fe ros with
      | Cannot_inline =>
          rw [hcan] at h
          simp only at h
          exact .call (defs res rfl) (set_instr_same h hsame)
      | Can_inline id f hros hfound =>
          subst ros
          rw [hcan] at h
          simp only at h
          obtain ⟨entry, smove, iinline, iset, hinline, hset⟩ :=
            bind_inversion _ _ _ _ _ _ h
          unfold inline_function at hinline
          obtain ⟨dpc, s₁, i₁, irest₁, hnodes, hrest₁⟩ :=
            bind_inversion _ _ _ _ _ _ hinline
          obtain ⟨dreg, s₂, i₂, irest₂, hregs, hrest₂⟩ :=
            bind_inversion _ _ _ _ _ _ hrest₁
          obtain ⟨u, srec, irec, imoves, hrec, hmoves⟩ :=
            bind_inversion _ _ _ _ _ _ hrest₂
          let ctx' := callcontext ctx dpc dreg (max_reg_function f)
            f.fn_stacksize succ res
          have hstartRec : Pos.le s.st_nextnode srec.st_nextnode := by
            cases i₁ with
            | intro _ hn₁ _ =>
                cases i₂ with
                | intro _ hn₂ _ =>
                    cases irec with
                    | intro _ hn₃ _ =>
                        exact Pos.le_trans hn₁ (Pos.le_trans hn₂ hn₃)
          have hmoveFinal : Pos.le smove.st_nextnode s'.st_nextnode := by
            cases iset with
            | intro _ hn _ => exact hn
          have holdNotNew : ∀ p, Pos.le s.st_nextnode p →
              p ≠ spc ctx pc := by
            intro p hle heq
            subst p
            unfold Pos.lt at hpc
            unfold Pos.le at hle
            omega
          refine .call_inlined (ctx' := ctx') (pc₁ := entry) (f := f)
            (defs res rfl) (FE id f hfound) (set_instr_same hset hsame) ?_ ?_
            (by rfl) ?_ ?_
          · apply add_moves_spec hmoves
            intro p hlow hupp
            calc
              PTree.get p c = PTree.get p s'.st_code :=
                hnew p (Pos.le_trans hstartRec hlow)
                  (Pos.lt_le_trans hupp hmoveFinal)
              _ = PTree.get p smove.st_code :=
                set_instr_other hset (holdNotNew p (Pos.le_trans hstartRec hlow))
          · apply rec_spec (fe' := PTree.remove id fe) (hsmall := _)
                (ctx := ctx') (f := f) (s := s₂) (x := u) (s' := srec)
                (i := irec) (c := c) hrec
            · exact fenv_agree_remove FE
            · dsimp only [ctx', callcontext]
              rw [reserve_nodes_value hnodes, reserve_regs_nextnode hregs,
                reserve_nodes_nextnode hnodes]
              exact Pos.le_refl _
            · rfl
            · dsimp only [ctx', callcontext]
              rw [reserve_regs_value hregs, reserve_regs_nextreg hregs]
              exact Pos.le_refl _
            · exact Int.le_max_right _ _
            · rfl
            · dsimp only [ctx', callcontext]
              exact align_divides _ _ (min_safe_alignment_pos _)
            · dsimp only [ctx', callcontext]
              exact Int.le_trans (by omega)
                (align_le _ _ (min_safe_alignment_pos _))
            · cases imoves with
              | intro _ _ hsMove =>
                  cases iset with
                  | intro _ _ hsSet =>
                      exact Int.le_trans hsMove (Int.le_trans hsSet hstack)
            · intro p hlow hupp
              have hleInitial : Pos.le s.st_nextnode p := by
                dsimp only [ctx', callcontext] at hlow
                rwa [reserve_nodes_value hnodes] at hlow
              have hltFinal : Pos.lt p s'.st_nextnode := by
                cases imoves with
                | intro _ hnMove _ =>
                    exact Pos.lt_le_trans hupp
                      (Pos.le_trans hnMove hmoveFinal)
              calc
                PTree.get p c = PTree.get p s'.st_code :=
                  hnew p hleInitial hltFinal
                _ = PTree.get p smove.st_code :=
                  set_instr_other hset (holdNotNew p hleInitial)
                _ = PTree.get p srec.st_code :=
                  add_moves_unchanged hmoves (Or.inl hupp)
          · unfold context_below
            dsimp only [ctx', callcontext]
            rw [reserve_regs_value hregs, reserve_nodes_nextreg hnodes]
            exact hreg
          · unfold context_stack_call
            dsimp only [ctx', callcontext]
            exact ⟨hmstk, align_le _ _ (min_safe_alignment_pos _)⟩
  | Itailcall sig ros args =>
      simp only at h
      cases hcan : can_inline fe ros with
      | Cannot_inline =>
          rw [hcan] at h
          simp only at h
          cases hret : ctx.retinfo with
          | none =>
              rw [hret] at h
              exact .tailcall (set_instr_same h hsame) hret
          | some retinfo =>
              rw [hret] at h
              obtain ⟨retpc, retreg⟩ := retinfo
              exact .tailcall_call (set_instr_same h hsame) hret
      | Can_inline id f hros hfound =>
          subst ros
          rw [hcan] at h
          simp only at h
          obtain ⟨entry, smove, iinline, iset, hinline, hset⟩ :=
            bind_inversion _ _ _ _ _ _ h
          unfold inline_tail_function at hinline
          obtain ⟨dpc, s₁, i₁, irest₁, hnodes, hrest₁⟩ :=
            bind_inversion _ _ _ _ _ _ hinline
          obtain ⟨dreg, s₂, i₂, irest₂, hregs, hrest₂⟩ :=
            bind_inversion _ _ _ _ _ _ hrest₁
          obtain ⟨u, srec, irec, imoves, hrec, hmoves⟩ :=
            bind_inversion _ _ _ _ _ _ hrest₂
          let ctx' := tailcontext ctx dpc dreg (max_reg_function f)
            f.fn_stacksize
          have hstartRec : Pos.le s.st_nextnode srec.st_nextnode := by
            cases i₁ with
            | intro _ hn₁ _ =>
                cases i₂ with
                | intro _ hn₂ _ =>
                    cases irec with
                    | intro _ hn₃ _ =>
                        exact Pos.le_trans hn₁ (Pos.le_trans hn₂ hn₃)
          have hmoveFinal : Pos.le smove.st_nextnode s'.st_nextnode := by
            cases iset with
            | intro _ hn _ => exact hn
          have holdNotNew : ∀ p, Pos.le s.st_nextnode p →
              p ≠ spc ctx pc := by
            intro p hle heq
            subst p
            unfold Pos.lt at hpc
            unfold Pos.le at hle
            omega
          refine .tailcall_inlined (ctx' := ctx') (pc₁ := entry) (f := f)
            (FE id f hfound) (set_instr_same hset hsame) ?_ ?_ (by rfl) ?_
            (by rfl)
          · apply add_moves_spec hmoves
            intro p hlow hupp
            calc
              PTree.get p c = PTree.get p s'.st_code :=
                hnew p (Pos.le_trans hstartRec hlow)
                  (Pos.lt_le_trans hupp hmoveFinal)
              _ = PTree.get p smove.st_code :=
                set_instr_other hset (holdNotNew p (Pos.le_trans hstartRec hlow))
          · apply rec_spec (fe' := PTree.remove id fe) (hsmall := _)
                (ctx := ctx') (f := f) (s := s₂) (x := u) (s' := srec)
                (i := irec) (c := c) hrec
            · exact fenv_agree_remove FE
            · dsimp only [ctx', tailcontext]
              rw [reserve_nodes_value hnodes, reserve_regs_nextnode hregs,
                reserve_nodes_nextnode hnodes]
              exact Pos.le_refl _
            · rfl
            · dsimp only [ctx', tailcontext]
              rw [reserve_regs_value hregs, reserve_regs_nextreg hregs]
              exact Pos.le_refl _
            · exact Int.le_max_right _ _
            · rfl
            · dsimp only [ctx', tailcontext]
              exact align_divides _ _ (min_safe_alignment_pos _)
            · dsimp only [ctx', tailcontext]
              exact Int.le_trans hdstk
                (align_le _ _ (min_safe_alignment_pos _))
            · cases imoves with
              | intro _ _ hsMove =>
                  cases iset with
                  | intro _ _ hsSet =>
                      exact Int.le_trans hsMove (Int.le_trans hsSet hstack)
            · intro p hlow hupp
              have hleInitial : Pos.le s.st_nextnode p := by
                dsimp only [ctx', tailcontext] at hlow
                rwa [reserve_nodes_value hnodes] at hlow
              have hltFinal : Pos.lt p s'.st_nextnode := by
                cases imoves with
                | intro _ hnMove _ =>
                    exact Pos.lt_le_trans hupp
                      (Pos.le_trans hnMove hmoveFinal)
              calc
                PTree.get p c = PTree.get p s'.st_code :=
                  hnew p hleInitial hltFinal
                _ = PTree.get p smove.st_code :=
                  set_instr_other hset (holdNotNew p hleInitial)
                _ = PTree.get p srec.st_code :=
                  add_moves_unchanged hmoves (Or.inl hupp)
          · unfold context_below
            dsimp only [ctx', tailcontext]
            rw [reserve_regs_value hregs, reserve_nodes_nextreg hnodes]
            exact hreg
  | Ibuiltin ef args res succ =>
      apply tr_instr.builtin
      · cases res with
        | BR r => exact defs r rfl
        | BR_none => trivial
        | BR_splitlong hi lo => trivial
      · exact set_instr_same h hsame
  | Icond cond args ifso ifnot =>
      exact .cond (set_instr_same h hsame)
  | Ijumptable arg table =>
      exact .jumptable (set_instr_same h hsame)
  | Ireturn result =>
      simp only at h
      cases hret : ctx.retinfo with
      | none =>
          rw [hret] at h
          exact .return_ (set_instr_same h hsame) hret
      | some rinfo =>
          rw [hret] at h
          exact .return_inlined (set_instr_same h hsame) hret

include FE rec_unchanged rec_spec in
/-- `Inliningspec.iter_expand_instr_spec`. -/
theorem iter_expand_instr_spec {ctx : Context}
    {entries : List (node × Instruction)} {s s' : Inlining.State}
    {x : Unit} {i : Sincr s s'} {c : code}
    (h : mlist_iter2 (expand_instr fe rec ctx) entries s = .R x s' i)
    (hnorep : ListNorepet (entries.map Prod.fst))
    (hdefs : ∀ pc instr r, (pc, instr) ∈ entries →
      instr_defs instr = some r → Pos.le r ctx.mreg)
    (hpcs : ∀ pc instr, (pc, instr) ∈ entries →
      Pos.lt (spc ctx pc) s.st_nextnode)
    (hreg : Pos.le (posAdd ctx.dreg ctx.mreg) s.st_nextreg)
    (hmstk : 0 ≤ ctx.mstk) (hdstk : 0 ≤ ctx.dstk)
    (hstack : s'.st_stksize ≤ stacksize)
    (hnew : ∀ pc, Pos.le s.st_nextnode pc →
      Pos.lt pc s'.st_nextnode →
      PTree.get pc c = PTree.get pc s'.st_code)
    (hsame : ∀ pc instr, (pc, instr) ∈ entries →
      PTree.get (spc ctx pc) c = PTree.get (spc ctx pc) s'.st_code) :
    ∀ pc instr, (pc, instr) ∈ entries →
      tr_instr fenv stacksize ctx pc instr c := by
  induction entries generalizing s x i with
  | nil =>
      intro pc instr hmem
      cases hmem
  | cons head entries ih =>
      obtain ⟨headpc, headinstr⟩ := head
      unfold mlist_iter2 at h
      obtain ⟨u, smid, i₁, i₂, hhead, htail⟩ :=
        bind_inversion _ _ _ _ _ _ h
      cases hnorep with
      | cons hheadNot htailNorep =>
          have hheadMem : (headpc, headinstr) ∈
              (headpc, headinstr) :: entries := List.Mem.head _
          have hheadPc := hpcs headpc headinstr hheadMem
          have hctxInitial : Pos.le ctx.dpc s.st_nextnode :=
            Pos.le_trans (shiftpos_above headpc ctx.dpc) (Pos.lt_le hheadPc)
          have hctxMid : Pos.le ctx.dpc smid.st_nextnode := by
            cases i₁ with
            | intro _ hn _ => exact Pos.le_trans hctxInitial hn
          have hheadStack : smid.st_stksize ≤ stacksize := by
            cases i₂ with
            | intro _ _ hs => exact Int.le_trans hs hstack
          have hheadNew : ∀ p, Pos.le s.st_nextnode p →
              Pos.lt p smid.st_nextnode →
              PTree.get p c = PTree.get p smid.st_code := by
            intro p hlow hupp
            have hltFinal : Pos.lt p s'.st_nextnode := by
              cases i₂ with
              | intro _ hn _ => exact Pos.lt_le_trans hupp hn
            have hfreshTail :
                p ∉ entries.map (fun entry => spc ctx entry.1) := by
              intro hmem
              obtain ⟨entry, hentry, heq⟩ := List.mem_map.mp hmem
              obtain ⟨entrypc, entryinstr⟩ := entry
              simp only at heq
              have htranslated := hpcs entrypc entryinstr
                (List.mem_cons_of_mem _ hentry)
              subst p
              unfold Pos.lt at htranslated
              unfold Pos.le at hlow
              omega
            calc
              PTree.get p c = PTree.get p s'.st_code := hnew p hlow hltFinal
              _ = PTree.get p smid.st_code :=
                iter_expand_instr_unchanged rec_unchanged htail hctxMid hupp
                  hfreshTail htailNorep
          have hheadSame : PTree.get (spc ctx headpc) c =
              PTree.get (spc ctx headpc) smid.st_code := by
            have hfreshTail :
                spc ctx headpc ∉
                  entries.map (fun entry => spc ctx entry.1) := by
              intro hmem
              obtain ⟨entry, hentry, heq⟩ := List.mem_map.mp hmem
              obtain ⟨entrypc, entryinstr⟩ := entry
              simp only at heq
              have hpceq : headpc = entrypc := shiftpos_inj heq.symm
              subst entrypc
              exact hheadNot (List.mem_map.mpr ⟨(headpc, entryinstr), hentry, rfl⟩)
            have hpcMid : Pos.lt (spc ctx headpc) smid.st_nextnode := by
              cases i₁ with
              | intro _ hn _ => exact Pos.lt_le_trans hheadPc hn
            calc
              PTree.get (spc ctx headpc) c =
                  PTree.get (spc ctx headpc) s'.st_code :=
                hsame headpc headinstr hheadMem
              _ = PTree.get (spc ctx headpc) smid.st_code :=
                iter_expand_instr_unchanged rec_unchanged htail hctxMid hpcMid
                  hfreshTail htailNorep
          have hheadSpec : tr_instr fenv stacksize ctx headpc headinstr c :=
            expand_instr_spec FE rec_spec hhead
              (fun r hdef => hdefs headpc headinstr r hheadMem hdef)
              hheadPc hreg hmstk hdstk hheadStack hheadNew hheadSame
          have htailSpec : ∀ pc instr, (pc, instr) ∈ entries →
              tr_instr fenv stacksize ctx pc instr c := by
            apply ih htail htailNorep
            · intro pc instr r hmem hdef
              exact hdefs pc instr r (List.mem_cons_of_mem _ hmem) hdef
            · intro pc instr hmem
              have hlt := hpcs pc instr (List.mem_cons_of_mem _ hmem)
              cases i₁ with
              | intro _ hn _ => exact Pos.lt_le_trans hlt hn
            · cases i₁ with
              | intro hr _ _ => exact Pos.le_trans hreg hr
            · intro p hlow hupp
              apply hnew p
              · cases i₁ with
                | intro _ hn _ => exact Pos.le_trans hn hlow
              · exact hupp
            · intro pc instr hmem
              exact hsame pc instr (List.mem_cons_of_mem _ hmem)
          intro pc instr hmem
          rcases List.mem_cons.mp hmem with heq | htailMem
          · cases heq
            exact hheadSpec
          · exact htailSpec pc instr htailMem

include FE rec_unchanged rec_spec in
/-- `Inliningspec.expand_cfg_rec_spec`. -/
theorem expand_cfg_rec_spec {ctx : Context} {f : Function}
    {s s' : Inlining.State} {x : Unit} {i : Sincr s s'} {c : code}
    (h : expand_cfg_rec fe rec ctx f s = .R x s' i)
    (hpcBound : Pos.le (posAdd ctx.dpc (max_pc_function f))
      s.st_nextnode)
    (hmreg : ctx.mreg = max_reg_function f)
    (hreg : Pos.le (posAdd ctx.dreg ctx.mreg) s.st_nextreg)
    (hmstk : 0 ≤ ctx.mstk)
    (hmstkEq : ctx.mstk = max f.fn_stacksize 0)
    (haligned : min_safe_alignment f.fn_stacksize ∣ ctx.dstk)
    (hdstk : 0 ≤ ctx.dstk)
    (hstack : s'.st_stksize ≤ stacksize)
    (hcode : ∀ pc, Pos.le ctx.dpc pc → Pos.lt pc s'.st_nextnode →
      PTree.get pc c = PTree.get pc s'.st_code) :
    tr_funbody fenv stacksize ctx f c := by
  unfold expand_cfg_rec at h
  obtain ⟨u, smid, ireq, ifold, hrequest, hfold⟩ :=
    bind_inversion _ _ _ _ _ _ h
  obtain ⟨iiter, hiter⟩ := ptree_mfold_spec _ _ _ _ _ _ hfold
  have hnext : smid.st_nextnode = s.st_nextnode :=
    request_stack_nextnode hrequest
  have hnextreg : smid.st_nextreg = s.st_nextreg :=
    request_stack_nextreg hrequest
  have translated_lt : ∀ pc instr,
      PTree.get pc f.fn_code = some instr →
      Pos.lt (spc ctx pc) smid.st_nextnode := by
    intro pc instr hlookup
    have hpcle := max_pc_function_sound f pc instr hlookup
    have hshift :
        Pos.lt (shiftpos pc ctx.dpc)
          (posAdd ctx.dpc (max_pc_function f)) := by
      apply Pos.lt_le_trans (shiftpos_below pc ctx.dpc)
      rw [posAdd_comm pc ctx.dpc]
      exact posAdd_mono_right hpcle
    change Pos.lt (shiftpos pc ctx.dpc) smid.st_nextnode
    rw [hnext]
    exact Pos.lt_le_trans hshift hpcBound
  refine .intro ?_ ?_ hmstkEq haligned hdstk ?_
  · intro r hmem
    rw [hmreg]
    exact max_reg_function_params f r hmem
  · intro pc instr hlookup
    have hspec := iter_expand_instr_spec FE rec_unchanged rec_spec hiter
      (PTree.elements_keys_norepet _)
      (fun pc instr r hmem hdef =>
        hmreg.symm ▸ max_reg_function_def f pc instr r
          (PTree.elements_complete _ _ _ hmem) hdef)
      (fun pc instr hmem =>
        translated_lt pc instr (PTree.elements_complete _ _ _ hmem))
      (by rwa [hnextreg]) hmstk hdstk hstack
      (fun p hlow hupp => hcode p
        (Pos.le_trans (le_posAdd_left ctx.dpc (max_pc_function f))
          (Pos.le_trans hpcBound (by rw [← hnext]; exact hlow)))
        hupp)
      (fun pc instr hmem => hcode (spc ctx pc)
        (shiftpos_above pc ctx.dpc)
        (by
          have hlt := translated_lt pc instr
            (PTree.elements_complete _ _ _ hmem)
          cases ifold with
          | intro _ hn _ => exact Pos.lt_le_trans hlt hn))
    exact hspec pc instr (PTree.elements_correct _ _ _ hlookup)
  · have hrequested := request_stack_bound hrequest
    cases ifold with
    | intro _ _ hs =>
        exact Int.le_trans hrequested (Int.le_trans hs hstack)

end ExpansionSpecification

/-- `Inliningspec.expand_cfg_spec`. -/
theorem expand_cfg_spec {fenv fe : funenv} {stacksize : Int}
    {ctx : Context} {f : Function} {s s' : Inlining.State}
    {x : Unit} {i : Sincr s s'} {c : code}
    (h : expand_cfg fe ctx f s = .R x s' i)
    (FE : fenv_agree fenv fe)
    (hpcBound : Pos.le (posAdd ctx.dpc (max_pc_function f))
      s.st_nextnode)
    (hmreg : ctx.mreg = max_reg_function f)
    (hreg : Pos.le (posAdd ctx.dreg ctx.mreg) s.st_nextreg)
    (hmstk : 0 ≤ ctx.mstk)
    (hmstkEq : ctx.mstk = max f.fn_stacksize 0)
    (haligned : min_safe_alignment f.fn_stacksize ∣ ctx.dstk)
    (hdstk : 0 ≤ ctx.dstk)
    (hstack : s'.st_stksize ≤ stacksize)
    (hcode : ∀ pc, Pos.le ctx.dpc pc → Pos.lt pc s'.st_nextnode →
      PTree.get pc c = PTree.get pc s'.st_code) :
    tr_funbody fenv stacksize ctx f c := by
  unfold expand_cfg at h
  rw [unroll_Fixm] at h
  apply expand_cfg_rec_spec FE ?_ ?_ h hpcBound hmreg hreg hmstk hmstkEq
    haligned hdstk hstack hcode
  · intro fe' hsmall ctx' f' s₁ u s₂ i' pc hrec hctx hpc
    exact expand_cfg_unchanged hrec hctx hpc
  · intro fe' hsmall ctx' f' s₁ u s₂ i' c' hrec FE' hpcBound'
      hmreg' hreg' hmstk' hmstkEq' haligned' hdstk' hstack' hcode'
    exact expand_cfg_spec hrec FE' hpcBound' hmreg' hreg' hmstk' hmstkEq'
      haligned' hdstk' hstack' hcode'
termination_by size_fenv fe
decreasing_by exact hsmall

/-! ## Relational specification of function translation -/

/-- `Inliningspec.tr_function`. -/
inductive tr_function : program → Function → Function → Prop where
  | intro {p fenv f f' ctx}
      (compat : fenv_compat p fenv)
      (body : tr_funbody fenv f'.fn_stacksize ctx f f'.fn_code)
      (stack_origin : ctx.dstk = 0)
      (retinfo : ctx.retinfo = none)
      (signature : f'.fn_sig = f.fn_sig)
      (params : f'.fn_params = sregs ctx f.fn_params)
      (entrypoint : f'.fn_entrypoint = spc ctx f.fn_entrypoint)
      (stack_bound : 0 ≤ f'.fn_stacksize ∧
        f'.fn_stacksize < POfs.max_unsigned) :
      tr_function p f f'

/-- `Inliningspec.tr_function_linkorder`. -/
theorem tr_function_linkorder {cunit prog : program} {f f' : Function}
    (horder : linkorder cunit prog) (htr : tr_function cunit f f') :
    tr_function prog f f' := by
  cases htr with
  | intro compat body hstack hret hsig hparams hentry hbound =>
      exact .intro (fenv_compat_linkorder horder compat) body hstack hret
        hsig hparams hentry hbound

/-- `Inliningspec.transf_function_spec`. -/
theorem transf_function_spec [InliningOracle] {cunit : program}
    {f f' : Function}
    (htrans : Inlining.transf_function (funenv_program cunit) f = .ok f') :
    tr_function cunit f f' := by
  let fenv := funenv_program cunit
  unfold Inlining.transf_function at htrans
  cases hexpand : expand_function fenv f initstate with
  | R outCtx outState outIncr =>
      rw [hexpand] at htrans
      by_cases hlt : outState.st_stksize < POfs.max_unsigned
      · simp only [if_pos hlt] at htrans
        cases htrans
        unfold expand_function at hexpand
        obtain ⟨dpc, s₁, i₁, irest₁, hnodes, hrest₁⟩ :=
          bind_inversion _ _ _ _ _ _ hexpand
        obtain ⟨dreg, s₂, i₂, irest₂, hregs, hrest₂⟩ :=
          bind_inversion _ _ _ _ _ _ hrest₁
        obtain ⟨u, scfg, icfg, iret, hcfg, hret⟩ :=
          bind_inversion _ _ _ _ _ _ hrest₂
        unfold ret at hret
        cases hret
        let ctx := initcontext dpc dreg (max_reg_function f) f.fn_stacksize
        refine .intro (fenv := fenv) (ctx := ctx)
          (funenv_program_compat cunit) ?_ (by rfl) (by rfl) (by rfl)
          (by rfl) (by rfl) ?_
        · apply expand_cfg_spec hcfg
            (fun _ _ hget => hget)
          · dsimp only [ctx, initcontext]
            rw [reserve_nodes_value hnodes, reserve_regs_nextnode hregs,
              reserve_nodes_nextnode hnodes]
            exact Pos.le_refl _
          · rfl
          · dsimp only [ctx, initcontext]
            rw [reserve_regs_value hregs, reserve_regs_nextreg hregs]
            exact Pos.le_refl _
          · exact Int.le_max_right _ _
          · rfl
          · dsimp only [ctx, initcontext]
            exact Int.dvd_zero _
          · exact Int.le_refl 0
          · exact Int.le_refl _
          · intro pc hlow hupp
            rfl
        · constructor
          · cases outIncr with
            | intro _ _ hs =>
                simpa only [initstate] using hs
          · exact hlt
      · simp only [if_neg hlt] at htrans
        cases htrans

end Inliningspec
end LCC
