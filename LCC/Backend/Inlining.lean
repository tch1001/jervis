/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Inlining.v`.

  CompCert leaves its inlining analysis and heuristic as extraction
  parameters.  Lean keeps that dependency constructive through the explicit
  `InliningOracle` typeclass below; no logical axiom is introduced.
-/
import LCC.Lib.Wfsimpl
import LCC.Backend.RTL

namespace LCC
namespace Inlining

open RTL

/-! ## Environment of inlinable functions -/

/-- `Inlining.funenv`. -/
abbrev funenv := PTree.t Function

/-- Number of bindings in a function environment.  This is
    `PTree_Properties.cardinal`, represented by the canonical element list. -/
def size_fenv (fenv : funenv) : Nat := (PTree.elements fenv).length

/-- Constructive interface replacing CompCert's extracted
    `inlining_info`, `inlining_analysis`, and `should_inline` parameters. -/
class InliningOracle : Type 1 where
  Info : Type 0
  analyze : program → Info
  shouldInline : Info → Ident → Function → Bool

/-- `Inlining.inlining_info`. -/
abbrev inlining_info [oracle : InliningOracle] := oracle.Info

/-- `Inlining.inlining_analysis`. -/
def inlining_analysis [oracle : InliningOracle] (p : program) :
    inlining_info := oracle.analyze p

/-- `Inlining.should_inline`. -/
def should_inline [oracle : InliningOracle] (info : inlining_info)
    (id : Ident) (f : Function) : Bool :=
  oracle.shouldInline info id f

/-- `Inlining.add_globdef`. -/
def add_globdef [InliningOracle] (info : inlining_info) (fenv : funenv)
    (idg : Ident × Globdef fundef Unit) : funenv :=
  match idg with
  | (id, .Gfun (.Internal f)) =>
      if should_inline info id f then PTree.set id f fenv
      else PTree.remove id fenv
  | (id, _) => PTree.remove id fenv

/-- `Inlining.funenv_program`. -/
def funenv_program [InliningOracle] (p : program) : funenv :=
  let info := inlining_analysis p
  p.prog_defs.foldl (add_globdef info) (PTree.empty Function)

private theorem size_fenv_remove_lt {fenv : funenv} {id : Ident}
    {f : Function} (hget : PTree.get id fenv = some f) :
    size_fenv (PTree.remove id fenv) < size_fenv fenv := by
  obtain ⟨before, after, hall, hremove⟩ :=
    PTree.elements_remove id f fenv hget
  unfold size_fenv
  rw [hall, hremove]
  simp only [List.length_append, List.length_cons]
  omega

/-! ## Monotone state monad -/

/-- `Inlining.state`. -/
structure State : Type where
  st_nextreg : Pos
  st_nextnode : Pos
  st_code : code
  st_stksize : Int

/-- `Inlining.sincr`: monotone evolution of inliner state. -/
inductive Sincr : State → State → Prop where
  | intro {s₁ s₂ : State}
      (nextreg : Pos.le s₁.st_nextreg s₂.st_nextreg)
      (nextnode : Pos.le s₁.st_nextnode s₂.st_nextnode)
      (stksize : s₁.st_stksize ≤ s₂.st_stksize) : Sincr s₁ s₂

/-- `Inlining.sincr_refl`. -/
theorem sincr_refl (s : State) : Sincr s s :=
  .intro (Pos.le_refl _) (Pos.le_refl _) (Int.le_refl _)

/-- `Inlining.sincr_trans`. -/
theorem sincr_trans {s₁ s₂ s₃ : State}
    (h₁₂ : Sincr s₁ s₂) (h₂₃ : Sincr s₂ s₃) : Sincr s₁ s₃ := by
  cases h₁₂ with
  | intro hr₁ hn₁ hs₁ =>
      cases h₂₃ with
      | intro hr₂ hn₂ hs₂ =>
          exact .intro (Pos.le_trans hr₁ hr₂) (Pos.le_trans hn₁ hn₂)
            (Int.le_trans hs₁ hs₂)

/-- `Inlining.res`: dependent result carrying the state-growth proof. -/
inductive MRes (A : Type u) (s : State) : Type u where
  | R (value : A) (state : State) (incr : Sincr s state)

/-- `Inlining.mon`. -/
abbrev Mon (A : Type u) : Type u := (s : State) → MRes A s

/-- `Inlining.ret`. -/
def ret (x : A) : Mon A := fun s => .R x s (sincr_refl s)

/-- `Inlining.bind`. -/
def bind (x : Mon A) (f : A → Mon B) : Mon B := fun s₁ =>
  match x s₁ with
  | .R vx s₂ h₁ =>
      match f vx s₂ with
      | .R vy s₃ h₂ => .R vy s₃ (sincr_trans h₁ h₂)

instance : Monad Mon where
  pure := ret
  bind := bind

/-- `Inlining.initstate`. -/
def initstate : State :=
  { st_nextreg := .xH
    st_nextnode := .xH
    st_code := PTree.empty Instruction
    st_stksize := 0 }

/-- Iterate positive successor. -/
private def advancePos : Nat → Pos → Pos
  | 0, p => p
  | n + 1, p => (advancePos n p).succ

/-- Positive addition, extensionally CompCert's `Pos.add`.  This operation is
    public because the relational specification states freshness bounds using
    the same addition as the executable pass. -/
def posAdd (p amount : Pos) : Pos :=
  advancePos amount.toNat p

private theorem toNat_advancePos (n : Nat) (p : Pos) :
    (advancePos n p).toNat = p.toNat + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [advancePos, Pos.toNat_succ, ih]
      omega

/-- Natural-number characterization of `posAdd`. -/
theorem toNat_posAdd (p amount : Pos) :
    (posAdd p amount).toNat = p.toNat + amount.toNat := by
  exact toNat_advancePos amount.toNat p

private theorem le_posAdd (p amount : Pos) : Pos.le p (posAdd p amount) := by
  unfold Pos.le
  rw [toNat_posAdd]
  omega

/-- Positive predecessor, extensionally CompCert's `Pos.pred` on the values
    used by this pass. -/
private def posPred (p : Pos) : Pos := Pos.ofNat (p.toNat - 1)

/-- `Inlining.set_instr`. -/
def set_instr (pc : node) (i : Instruction) : Mon Unit := fun s =>
  .R ()
    { s with st_code := PTree.set pc i s.st_code }
    (.intro (Pos.le_refl _) (Pos.le_refl _) (Int.le_refl _))

/-- `Inlining.add_instr`. -/
def add_instr (i : Instruction) : Mon node := fun s =>
  .R s.st_nextnode
    { s with
      st_nextnode := s.st_nextnode.succ
      st_code := PTree.set s.st_nextnode i s.st_code }
    (.intro (Pos.le_refl _) (Pos.le_succ _) (Int.le_refl _))

/-- `Inlining.reserve_nodes`. -/
def reserve_nodes (numnodes : Pos) : Mon Pos := fun s =>
  .R s.st_nextnode
    { s with st_nextnode := posAdd s.st_nextnode numnodes }
    (.intro (Pos.le_refl _)
      (le_posAdd s.st_nextnode numnodes) (Int.le_refl _))

/-- `Inlining.reserve_regs`. -/
def reserve_regs (numregs : Pos) : Mon Pos := fun s =>
  .R s.st_nextreg
    { s with st_nextreg := posAdd s.st_nextreg numregs }
    (.intro (le_posAdd s.st_nextreg numregs)
      (Pos.le_refl _) (Int.le_refl _))

/-- `Inlining.request_stack`. -/
def request_stack (size : Int) : Mon Unit := fun s =>
  .R ()
    { s with st_stksize := max s.st_stksize size }
    (.intro (Pos.le_refl _) (Pos.le_refl _) (Int.le_max_left _ _))

/-- Monadically traverse a canonical list of `PTree` bindings.  Kept public
    so the correctness proof can induct over the exact traversal performed by
    `ptree_mfold`. -/
def list_mfold (f : Pos → A → Mon Unit) :
    List (Pos × A) → Mon Unit
  | [] => ret ()
  | (key, value) :: rest => do
      let _ ← f key value
      list_mfold f rest

/-- `Inlining.ptree_mfold`: monadically visit trie bindings in fold order. -/
def ptree_mfold (f : Pos → A → Mon Unit) (tree : PTree.t A) : Mon Unit :=
  list_mfold f (PTree.elements tree)

/-! ## Inlining contexts and relocation -/

/-- `Inlining.context`. -/
structure Context : Type where
  dpc : Pos
  dreg : Pos
  dstk : Int
  mreg : Pos
  mstk : Int
  retinfo : Option (node × reg)

/-- `Inlining.shiftpos`. -/
def shiftpos (p amount : Pos) : Pos := posPred (posAdd p amount)

private theorem toNat_ofNat_succ (n : Nat) :
    (Pos.ofNat (n + 1)).toNat = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Pos.ofNat, Pos.toNat_succ, ih]

/-- Natural-number characterization of register and node relocation. -/
theorem shiftpos_toNat (p amount : Pos) :
    (shiftpos p amount).toNat = p.toNat + amount.toNat - 1 := by
  unfold shiftpos posPred
  rw [toNat_posAdd]
  have hp := Pos.toNat_pos p
  have ha := Pos.toNat_pos amount
  have hrepr := toNat_ofNat_succ (p.toNat + amount.toNat - 2)
  have heq : p.toNat + amount.toNat - 2 + 1 =
      p.toNat + amount.toNat - 1 := by omega
  rwa [heq] at hrepr

/-- Relocation is predecessor-of-addition, so taking its successor recovers
    the exact positive addition used by reservations. -/
theorem shiftpos_succ_eq_posAdd (p amount : Pos) :
    (shiftpos p amount).succ = posAdd p amount := by
  apply Pos.toNat_injective
  rw [Pos.toNat_succ, shiftpos_toNat, toNat_posAdd]
  have hp := Pos.toNat_pos p
  have ha := Pos.toNat_pos amount
  omega

/-- `Inlining.spc`. -/
def spc (ctx : Context) (pc : node) : node := shiftpos pc ctx.dpc

/-- `Inlining.sreg`. -/
def sreg (ctx : Context) (r : reg) : reg := shiftpos r ctx.dreg

/-- `Inlining.sregs`. -/
def sregs (ctx : Context) (regs : List reg) : List reg := regs.map (sreg ctx)

/-- `Inlining.sros`. -/
def sros (ctx : Context) : Sum reg Ident → Sum reg Ident
  | .inl r => .inl (sreg ctx r)
  | .inr id => .inr id

/-- `Inlining.sop`. -/
def sop (ctx : Context) (op : Operation) : Operation :=
  shift_stack_operation ctx.dstk op

/-- `Inlining.saddr`. -/
def saddr (ctx : Context) (addr : Addressing) : Addressing :=
  shift_stack_addressing ctx.dstk addr

/-- `Inlining.sbuiltinarg`. -/
def sbuiltinarg (ctx : Context) : BuiltinArg reg → BuiltinArg reg
  | .BA x => .BA (sreg ctx x)
  | .BA_int n => .BA_int n
  | .BA_long n => .BA_long n
  | .BA_float n => .BA_float n
  | .BA_single n => .BA_single n
  | .BA_loadstack chunk ofs =>
      .BA_loadstack chunk (POfs.add ofs (POfs.repr ctx.dstk))
  | .BA_addrstack ofs => .BA_addrstack (POfs.add ofs (POfs.repr ctx.dstk))
  | .BA_loadglobal chunk id ofs => .BA_loadglobal chunk id ofs
  | .BA_addrglobal id ofs => .BA_addrglobal id ofs
  | .BA_splitlong hi lo =>
      .BA_splitlong (sbuiltinarg ctx hi) (sbuiltinarg ctx lo)
  | .BA_addptr a₁ a₂ => .BA_addptr (sbuiltinarg ctx a₁) (sbuiltinarg ctx a₂)

/-- `Inlining.sbuiltinres`. -/
def sbuiltinres (ctx : Context) : BuiltinRes reg → BuiltinRes reg
  | .BR x => .BR (sreg ctx x)
  | _ => .BR_none

/-- `Inlining.initcontext`. -/
def initcontext (dpc dreg nreg : Pos) (size : Int) : Context :=
  { dpc := dpc
    dreg := dreg
    dstk := 0
    mreg := nreg
    mstk := max size 0
    retinfo := none }

/-- `Inlining.callcontext`. -/
def callcontext (ctx : Context) (dpc dreg nreg : Pos) (size : Int)
    (retpc : node) (retreg : reg) : Context :=
  { dpc := dpc
    dreg := dreg
    dstk := align (ctx.dstk + ctx.mstk) (min_safe_alignment size)
    mreg := nreg
    mstk := max size 0
    retinfo := some (spc ctx retpc, sreg ctx retreg) }

/-- `Inlining.tailcontext`. -/
def tailcontext (ctx : Context) (dpc dreg nreg : Pos) (size : Int) : Context :=
  { dpc := dpc
    dreg := dreg
    dstk := align ctx.dstk (min_safe_alignment size)
    mreg := nreg
    mstk := max size 0
    retinfo := ctx.retinfo }

/-! ## Recursive CFG expansion -/

/-- `Inlining.add_moves`: prepend moves that copy actual arguments into an
    inlined function's relocated parameter registers. -/
def add_moves : List reg → List reg → node → Mon node
  | src :: srcs, dst :: dsts, succ => do
      let pc ← add_instr (.Iop .Omove [src] dst succ)
      add_moves srcs dsts pc
  | _, _, succ => ret succ

/-- The recursive-call interface available while expanding an environment. -/
abbrev ExpandRec (fenv : funenv) :=
  ∀ fenv', size_fenv fenv' < size_fenv fenv →
    Context → Function → Mon Unit

/-- `Inlining.inline_decision`. -/
inductive InlineDecision (fenv : funenv) (ros : Sum reg Ident) : Type where
  | Cannot_inline : InlineDecision fenv ros
  | Can_inline (id : Ident) (f : Function)
      (ros_eq : ros = .inr id)
      (found : PTree.get id fenv = some f) : InlineDecision fenv ros

/-- `Inlining.can_inline`. -/
def can_inline (fenv : funenv) (ros : Sum reg Ident) : InlineDecision fenv ros :=
  match ros with
  | .inl _ => .Cannot_inline
  | .inr id =>
      match hget : PTree.get id fenv with
      | none => .Cannot_inline
      | some f => .Can_inline id f rfl hget

/-- `Inlining.inline_function`. -/
def inline_function (fenv : funenv) (rec : ExpandRec fenv)
    (ctx : Context) (id : Ident) (f : Function)
    (hfound : PTree.get id fenv = some f) (args : List reg)
    (retpc : node) (retreg : reg) : Mon node := do
  let npc := max_pc_function f
  let nreg := max_reg_function f
  let dpc ← reserve_nodes npc
  let dreg ← reserve_regs nreg
  let ctx' := callcontext ctx dpc dreg nreg f.fn_stacksize retpc retreg
  let _ ← rec (PTree.remove id fenv) (size_fenv_remove_lt hfound) ctx' f
  add_moves (sregs ctx args) (sregs ctx' f.fn_params) (spc ctx' f.fn_entrypoint)

/-- `Inlining.inline_tail_function`. -/
def inline_tail_function (fenv : funenv) (rec : ExpandRec fenv)
    (ctx : Context) (id : Ident) (f : Function)
    (hfound : PTree.get id fenv = some f) (args : List reg) : Mon node := do
  let npc := max_pc_function f
  let nreg := max_reg_function f
  let dpc ← reserve_nodes npc
  let dreg ← reserve_regs nreg
  let ctx' := tailcontext ctx dpc dreg nreg f.fn_stacksize
  let _ ← rec (PTree.remove id fenv) (size_fenv_remove_lt hfound) ctx' f
  add_moves (sregs ctx args) (sregs ctx' f.fn_params) (spc ctx' f.fn_entrypoint)

/-- `Inlining.inline_return`. -/
def inline_return (ctx : Context) (result : Option reg)
    (retinfo : node × reg) : Instruction :=
  match retinfo, result with
  | (retpc, retreg), some r => .Iop .Omove [sreg ctx r] retreg retpc
  | (retpc, _), none => .Inop retpc

/-- `Inlining.expand_instr`: relocate and possibly inline one instruction. -/
def expand_instr (fenv : funenv) (rec : ExpandRec fenv)
    (ctx : Context) (pc : node) (instr : Instruction) : Mon Unit :=
  match instr with
  | .Inop succ =>
      set_instr (spc ctx pc) (.Inop (spc ctx succ))
  | .Iop op args res succ =>
      set_instr (spc ctx pc)
        (.Iop (sop ctx op) (sregs ctx args) (sreg ctx res) (spc ctx succ))
  | .Iload chunk addr args dst succ =>
      set_instr (spc ctx pc)
        (.Iload chunk (saddr ctx addr) (sregs ctx args) (sreg ctx dst)
          (spc ctx succ))
  | .Istore chunk addr args src succ =>
      set_instr (spc ctx pc)
        (.Istore chunk (saddr ctx addr) (sregs ctx args) (sreg ctx src)
          (spc ctx succ))
  | .Icall sig ros args res succ =>
      match can_inline fenv ros with
      | .Cannot_inline =>
          set_instr (spc ctx pc)
            (.Icall sig (sros ctx ros) (sregs ctx args) (sreg ctx res)
              (spc ctx succ))
      | .Can_inline id f _ hfound => do
          let entry ← inline_function fenv rec ctx id f hfound args succ res
          set_instr (spc ctx pc) (.Inop entry)
  | .Itailcall sig ros args =>
      match can_inline fenv ros with
      | .Cannot_inline =>
          match ctx.retinfo with
          | none =>
              set_instr (spc ctx pc)
                (.Itailcall sig (sros ctx ros) (sregs ctx args))
          | some (retpc, retreg) =>
              set_instr (spc ctx pc)
                (.Icall sig (sros ctx ros) (sregs ctx args) retreg retpc)
      | .Can_inline id f _ hfound => do
          let entry ← inline_tail_function fenv rec ctx id f hfound args
          set_instr (spc ctx pc) (.Inop entry)
  | .Ibuiltin ef args res succ =>
      set_instr (spc ctx pc)
        (.Ibuiltin ef (args.map (sbuiltinarg ctx)) (sbuiltinres ctx res)
          (spc ctx succ))
  | .Icond cond args ifso ifnot =>
      set_instr (spc ctx pc)
        (.Icond cond (sregs ctx args) (spc ctx ifso) (spc ctx ifnot))
  | .Ijumptable r table =>
      set_instr (spc ctx pc)
        (.Ijumptable (sreg ctx r) (table.map (spc ctx)))
  | .Ireturn result =>
      match ctx.retinfo with
      | none =>
          set_instr (spc ctx pc) (.Ireturn (result.map (sreg ctx)))
      | some retinfo =>
          set_instr (spc ctx pc) (inline_return ctx result retinfo)

/-- `Inlining.expand_cfg_rec`. -/
def expand_cfg_rec (fenv : funenv) (rec : ExpandRec fenv)
    (ctx : Context) (f : Function) : Mon Unit := do
  let _ ← request_stack (ctx.dstk + ctx.mstk)
  ptree_mfold (expand_instr fenv rec ctx) f.fn_code

/-- `Inlining.expand_cfg`: well-founded recursive CFG expansion. -/
def expand_cfg (fenv : funenv) : Context → Function → Mon Unit :=
  Fixm size_fenv (fun env rec => expand_cfg_rec env rec) fenv

/-- `Inlining.expand_function`: start expansion in a fresh initial context. -/
def expand_function (fenv : funenv) (f : Function) : Mon Context := do
  let npc := max_pc_function f
  let nreg := max_reg_function f
  let dpc ← reserve_nodes npc
  let dreg ← reserve_regs nreg
  let ctx := initcontext dpc dreg nreg f.fn_stacksize
  let _ ← expand_cfg fenv ctx f
  ret ctx

/-! ## Function and program transformation -/

/-- `Inlining.transf_function`. -/
def transf_function (fenv : funenv) (f : Function) : Res Function :=
  match expand_function fenv f initstate with
  | .R ctx state _ =>
      if state.st_stksize < POfs.max_unsigned then
        .ok
          { fn_sig := f.fn_sig
            fn_params := sregs ctx f.fn_params
            fn_stacksize := state.st_stksize
            fn_code := state.st_code
            fn_entrypoint := spc ctx f.fn_entrypoint }
      else
        .error (msg "Inlining: stack too big")

/-- `Inlining.transf_fundef`. -/
def transf_fundef (fenv : funenv) (fd : fundef) : Res fundef :=
  LCC.transf_partial_fundef (transf_function fenv) fd

/-- `Inlining.transf_program`. -/
def transf_program [InliningOracle] (p : program) : Res program :=
  let fenv := funenv_program p
  transform_partial_program (transf_fundef fenv) p

end Inlining
end LCC
