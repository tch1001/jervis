/-
  LCC — Lean C Compiler
  Port of CompCert `backend/ValueDomain.v`.

  Abstract values used by the value-analysis, constant-propagation, CSE,
  and dead-code passes.
-/

import LCC.Lib.Iteration
import LCC.Lib.Zbits
import LCC.Lib.Integers
import LCC.Lib.Floats
import LCC.Lib.Lattice
import LCC.Driver.Compopts
import LCC.Common.Builtins
import LCC.Common.Events
import LCC.Backend.Registers
import LCC.Backend.RTL
import LCC.X86.Conventions1

namespace LCC
namespace ValueDomain

/-! ## Memory-block classification -/

/-- `ValueDomain.block_class`. -/
inductive block_class : Type where
  | BCinvalid
  | BCglob (id : Ident)
  | BCstack
  | BCother
  deriving DecidableEq

/-- `ValueDomain.block_class_eq`. -/
def block_class_eq (x y : block_class) : Decidable (x = y) := inferInstance

/-- `ValueDomain.block_classification`. -/
structure block_classification : Type where
  bc_img : Block → block_class
  bc_stack : ∀ b₁ b₂, bc_img b₁ = .BCstack → bc_img b₂ = .BCstack → b₁ = b₂
  bc_glob : ∀ b₁ b₂ id, bc_img b₁ = .BCglob id → bc_img b₂ = .BCglob id → b₁ = b₂

instance : CoeFun block_classification (fun _ => Block → block_class) :=
  ⟨block_classification.bc_img⟩

/-- `ValueDomain.bc_below`. -/
def bc_below (bc : block_classification) (bound : Block) : Prop :=
  ∀ b, bc b ≠ .BCinvalid → Pos.lt b bound

/-- `ValueDomain.bc_below_invalid`. -/
theorem bc_below_invalid (b : Block) (bc : block_classification) (bound : Block)
    (hnlt : ¬ Pos.lt b bound) (hbelow : bc_below bc bound) :
    bc b = .BCinvalid := by
  by_cases h : bc b = .BCinvalid
  · exact h
  · exact (hnlt (hbelow b h)).elim

/-! ## Abstract condition results -/

/-- `ValueDomain.abool`. -/
inductive abool : Type where
  | Bnone
  | Just (b : Bool)
  | Maybe (b : Bool)
  | Btop
  deriving DecidableEq

/-- `ValueDomain.cmatch`. -/
inductive cmatch : Option Bool → abool → Prop where
  | cmatch_none : cmatch none .Bnone
  | cmatch_just (b) : cmatch (some b) (.Just b)
  | cmatch_maybe_none (b) : cmatch none (.Maybe b)
  | cmatch_maybe_some (b) : cmatch (some b) (.Maybe b)
  | cmatch_top (ob) : cmatch ob .Btop

/-- `ValueDomain.club`. -/
def club : abool → abool → abool
  | .Bnone, .Bnone => .Bnone
  | .Bnone, .Just b => .Maybe b
  | .Bnone, .Maybe b => .Maybe b
  | .Just b, .Bnone => .Maybe b
  | .Maybe b, .Bnone => .Maybe b
  | x@(.Just b₁), .Just b₂ => if b₁ = b₂ then x else .Btop
  | x@(.Maybe b₁), .Maybe b₂ => if b₁ = b₂ then x else .Btop
  | x@(.Maybe b₁), .Just b₂ => if b₁ = b₂ then x else .Btop
  | .Just b₁, y@(.Maybe b₂) => if b₁ = b₂ then y else .Btop
  | _, _ => .Btop

/-- `ValueDomain.cmatch_lub_l`. -/
theorem cmatch_lub_l {ob : Option Bool} {x y : abool} (h : cmatch ob x) :
    cmatch ob (club x y) := by
  cases h <;> cases y <;> simp only [club]
  all_goals try constructor
  all_goals
    split
    · next heq => cases heq; constructor
    · constructor

/-- `ValueDomain.cmatch_lub_r`. -/
theorem cmatch_lub_r {ob : Option Bool} {x y : abool} (h : cmatch ob y) :
    cmatch ob (club x y) := by
  cases h <;> cases x <;> simp only [club]
  all_goals try constructor
  all_goals
    split
    · next heq => cases heq; constructor
    · constructor

/-- `ValueDomain.cnot`. -/
def cnot : abool → abool
  | .Just b => .Just (!b)
  | .Maybe b => .Maybe (!b)
  | x => x

/-- `ValueDomain.cnot_sound`. -/
theorem cnot_sound {ob : Option Bool} {x : abool} (h : cmatch ob x) :
    cmatch (Option.map (!·) ob) (cnot x) := by
  cases h <;> constructor

/-! ## Abstract pointers -/

/-- `ValueDomain.aptr`. -/
inductive aptr : Type where
  | Pbot
  | Gl (id : Ident) (ofs : Ptrofs)
  | Glo (id : Ident)
  | Glob
  | Stk (ofs : Ptrofs)
  | Stack
  | Nonstack
  | Ptop
  deriving DecidableEq

/-- `ValueDomain.eq_aptr`. -/
def eq_aptr (p q : aptr) : Decidable (p = q) := inferInstance

/-- `ValueDomain.pmatch`. -/
inductive pmatch (bc : block_classification) (b : Block) (ofs : Ptrofs) :
    aptr → Prop where
  | pmatch_gl (id) (h : bc b = .BCglob id) : pmatch bc b ofs (.Gl id ofs)
  | pmatch_glo (id) (h : bc b = .BCglob id) : pmatch bc b ofs (.Glo id)
  | pmatch_glob (id) (h : bc b = .BCglob id) : pmatch bc b ofs .Glob
  | pmatch_stk (h : bc b = .BCstack) : pmatch bc b ofs (.Stk ofs)
  | pmatch_stack (h : bc b = .BCstack) : pmatch bc b ofs .Stack
  | pmatch_nonstack (hstack : bc b ≠ .BCstack) (hinvalid : bc b ≠ .BCinvalid) :
      pmatch bc b ofs .Nonstack
  | pmatch_top (hinvalid : bc b ≠ .BCinvalid) : pmatch bc b ofs .Ptop

/-- `ValueDomain.pge`. -/
inductive pge : aptr → aptr → Prop where
  | pge_top (p) : pge .Ptop p
  | pge_bot (p) : pge p .Pbot
  | pge_refl (p) : pge p p
  | pge_glo_gl (id ofs) : pge (.Glo id) (.Gl id ofs)
  | pge_glob_gl (id ofs) : pge .Glob (.Gl id ofs)
  | pge_glob_glo (id) : pge .Glob (.Glo id)
  | pge_ns_gl (id ofs) : pge .Nonstack (.Gl id ofs)
  | pge_ns_glo (id) : pge .Nonstack (.Glo id)
  | pge_ns_glob : pge .Nonstack .Glob
  | pge_stack_stk (ofs) : pge .Stack (.Stk ofs)

/-- `ValueDomain.pge_trans`. -/
theorem pge_trans {p q r : aptr} (hpq : pge p q) (hqr : pge q r) : pge p r := by
  cases hpq <;> cases hqr <;> first | constructor | contradiction

/-- `ValueDomain.pmatch_ge`. -/
theorem pmatch_ge {bc : block_classification} {b : Block} {ofs : Ptrofs}
    {p q : aptr} (hpq : pge p q) (hq : pmatch bc b ofs q) :
    pmatch bc b ofs p := by
  cases hpq <;> cases hq
  all_goals
    first
    | assumption
    | exact pmatch.pmatch_glob _ (by assumption)
    | (constructor <;> simp_all)

/-- `ValueDomain.pmatch_top'`. -/
theorem pmatch_top' {bc : block_classification} {b : Block} {ofs : Ptrofs}
    {p : aptr} (h : pmatch bc b ofs p) : pmatch bc b ofs .Ptop :=
  pmatch_ge (.pge_top p) h

private def plubGl (id₁ : Ident) (ofs₁ : Ptrofs) : aptr → aptr
  | .Pbot => .Gl id₁ ofs₁
  | .Gl id₂ ofs₂ =>
      if id₁ = id₂ then if ofs₁ = ofs₂ then .Gl id₁ ofs₁ else .Glo id₁ else .Glob
  | q@(.Glo id₂) => if id₁ = id₂ then q else .Glob
  | .Glob => .Glob
  | .Nonstack => .Nonstack
  | _ => .Ptop

private def plubGlo (id₁ : Ident) : aptr → aptr
  | .Pbot => .Glo id₁
  | .Gl id₂ _ => if id₁ = id₂ then .Glo id₁ else .Glob
  | .Glo id₂ => if id₁ = id₂ then .Glo id₁ else .Glob
  | .Glob => .Glob
  | .Nonstack => .Nonstack
  | _ => .Ptop

private def plubGlob : aptr → aptr
  | .Pbot | .Gl _ _ | .Glo _ | .Glob => .Glob
  | .Nonstack => .Nonstack
  | _ => .Ptop

private def plubStk (ofs₁ : Ptrofs) : aptr → aptr
  | .Pbot => .Stk ofs₁
  | .Stk ofs₂ => if ofs₁ = ofs₂ then .Stk ofs₁ else .Stack
  | .Stack => .Stack
  | _ => .Ptop

private def plubStack : aptr → aptr
  | .Pbot | .Stk _ | .Stack => .Stack
  | _ => .Ptop

private def plubNonstack : aptr → aptr
  | .Pbot | .Gl _ _ | .Glo _ | .Glob | .Nonstack => .Nonstack
  | _ => .Ptop

/-- `ValueDomain.plub`. -/
def plub : aptr → aptr → aptr
  | .Pbot, q => q
  | .Gl id ofs, q => plubGl id ofs q
  | .Glo id, q => plubGlo id q
  | .Glob, q => plubGlob q
  | .Stk ofs, q => plubStk ofs q
  | .Stack, q => plubStack q
  | .Nonstack, q => plubNonstack q
  | .Ptop, _ => .Ptop

private theorem plub_comm_pbot (q : aptr) : plub .Pbot q = plub q .Pbot := by
  cases q <;> rfl

private theorem plub_comm_gl (id : Ident) (ofs : Ptrofs) (q : aptr) :
    plub (.Gl id ofs) q = plub q (.Gl id ofs) := by
  cases q with
  | Pbot => rfl
  | Gl id₂ ofs₂ =>
      dsimp [plub, plubGl]
      by_cases hid : id = id₂
      · subst id₂
        by_cases hofs : ofs = ofs₂
        · subst ofs₂; rfl
        · have hofs' : ofs₂ ≠ ofs := Ne.symm hofs
          simp only [if_true, if_neg hofs, if_neg hofs']
      · have hid' : id₂ ≠ id := Ne.symm hid
        simp only [if_neg hid, if_neg hid']
  | Glo id₂ =>
      dsimp [plub, plubGl, plubGlo]
      by_cases hid : id = id₂
      · subst id₂; rfl
      · have hid' : id₂ ≠ id := Ne.symm hid
        simp only [if_neg hid, if_neg hid']
  | Glob | Stk _ | Stack | Nonstack | Ptop => rfl

private theorem plub_comm_glo (id : Ident) (q : aptr) :
    plub (.Glo id) q = plub q (.Glo id) := by
  cases q with
  | Pbot => rfl
  | Gl id₂ ofs₂ =>
      dsimp [plub, plubGl, plubGlo]
      by_cases hid : id = id₂
      · subst id₂; rfl
      · have hid' : id₂ ≠ id := Ne.symm hid
        simp only [if_neg hid, if_neg hid']
  | Glo id₂ =>
      dsimp [plub, plubGlo]
      by_cases hid : id = id₂
      · subst id₂; rfl
      · have hid' : id₂ ≠ id := Ne.symm hid
        simp only [if_neg hid, if_neg hid']
  | Glob | Stk _ | Stack | Nonstack | Ptop => rfl

private theorem plub_comm_glob (q : aptr) : plub .Glob q = plub q .Glob := by
  cases q <;> rfl

private theorem plub_comm_stk (ofs : Ptrofs) (q : aptr) :
    plub (.Stk ofs) q = plub q (.Stk ofs) := by
  cases q with
  | Stk ofs₂ =>
      dsimp [plub, plubStk]
      by_cases hofs : ofs = ofs₂
      · subst ofs₂; rfl
      · have hofs' : ofs₂ ≠ ofs := Ne.symm hofs
        simp only [if_neg hofs, if_neg hofs']
  | Pbot | Gl _ _ | Glo _ | Glob | Stack | Nonstack | Ptop => rfl

private theorem plub_comm_stack (q : aptr) : plub .Stack q = plub q .Stack := by
  cases q <;> rfl

private theorem plub_comm_nonstack (q : aptr) :
    plub .Nonstack q = plub q .Nonstack := by
  cases q <;> rfl

private theorem plub_comm_ptop (q : aptr) : plub .Ptop q = plub q .Ptop := by
  cases q <;> rfl

/-- `ValueDomain.plub_comm`. -/
theorem plub_comm (p q : aptr) : plub p q = plub q p := by
  cases p with
  | Pbot => exact plub_comm_pbot q
  | Gl id ofs => exact plub_comm_gl id ofs q
  | Glo id => exact plub_comm_glo id q
  | Glob => exact plub_comm_glob q
  | Stk ofs => exact plub_comm_stk ofs q
  | Stack => exact plub_comm_stack q
  | Nonstack => exact plub_comm_nonstack q
  | Ptop => exact plub_comm_ptop q

private theorem pge_lub_l_pbot (q : aptr) : pge (plub .Pbot q) .Pbot := by
  exact .pge_bot q

private theorem pge_lub_l_gl (id : Ident) (ofs : Ptrofs) (q : aptr) :
    pge (plub (.Gl id ofs) q) (.Gl id ofs) := by
  cases q with
  | Pbot => exact .pge_refl _
  | Gl id₂ ofs₂ =>
      by_cases hid : id = id₂
      · subst id₂
        by_cases hofs : ofs = ofs₂
        · subst ofs₂
          dsimp only [plub, plubGl]
          simp only [if_true]
          exact .pge_refl _
        · dsimp only [plub, plubGl]
          simp only [if_true, if_neg hofs]
          exact .pge_glo_gl id ofs
      · dsimp only [plub, plubGl]
        simp only [if_neg hid]
        exact .pge_glob_gl id ofs
  | Glo id₂ =>
      by_cases hid : id = id₂
      · subst id₂
        dsimp only [plub, plubGl]
        simp only [if_true]
        exact .pge_glo_gl id ofs
      · dsimp only [plub, plubGl]
        simp only [if_neg hid]
        exact .pge_glob_gl id ofs
  | Glob => exact .pge_glob_gl id ofs
  | Stk _ | Stack | Ptop => exact .pge_top _
  | Nonstack => exact .pge_ns_gl id ofs

private theorem pge_lub_l_glo (id : Ident) (q : aptr) :
    pge (plub (.Glo id) q) (.Glo id) := by
  cases q with
  | Pbot => exact .pge_refl _
  | Gl id₂ _ | Glo id₂ =>
      by_cases hid : id = id₂
      · subst id₂
        dsimp only [plub, plubGlo]
        simp only [if_true]
        exact .pge_refl _
      · dsimp only [plub, plubGlo]
        simp only [if_neg hid]
        exact .pge_glob_glo id
  | Glob => exact .pge_glob_glo id
  | Stk _ | Stack | Ptop => exact .pge_top _
  | Nonstack => exact .pge_ns_glo id

private theorem pge_lub_l_glob (q : aptr) : pge (plub .Glob q) .Glob := by
  cases q with
  | Pbot | Gl _ _ | Glo _ | Glob => exact .pge_refl _
  | Nonstack => exact .pge_ns_glob
  | Stk _ | Stack | Ptop => exact .pge_top _

private theorem pge_lub_l_stk (ofs : Ptrofs) (q : aptr) :
    pge (plub (.Stk ofs) q) (.Stk ofs) := by
  cases q with
  | Pbot => exact .pge_refl _
  | Stk ofs₂ =>
      by_cases hofs : ofs = ofs₂
      · subst ofs₂
        dsimp only [plub, plubStk]
        simp only [if_true]
        exact .pge_refl _
      · dsimp only [plub, plubStk]
        simp only [if_neg hofs]
        exact .pge_stack_stk ofs
  | Stack => exact .pge_stack_stk ofs
  | Gl _ _ | Glo _ | Glob | Nonstack | Ptop => exact .pge_top _

private theorem pge_lub_l_stack (q : aptr) : pge (plub .Stack q) .Stack := by
  cases q <;> first
    | exact .pge_refl _
    | exact .pge_top _

private theorem pge_lub_l_nonstack (q : aptr) :
    pge (plub .Nonstack q) .Nonstack := by
  cases q with
  | Pbot | Gl _ _ | Glo _ | Glob | Nonstack => exact .pge_refl _
  | Stk _ | Stack | Ptop => exact .pge_top _

private theorem pge_lub_l_ptop (q : aptr) : pge (plub .Ptop q) .Ptop := by
  exact .pge_refl _

/-- `ValueDomain.pge_lub_l`. -/
theorem pge_lub_l (p q : aptr) : pge (plub p q) p := by
  cases p with
  | Pbot => exact pge_lub_l_pbot q
  | Gl id ofs => exact pge_lub_l_gl id ofs q
  | Glo id => exact pge_lub_l_glo id q
  | Glob => exact pge_lub_l_glob q
  | Stk ofs => exact pge_lub_l_stk ofs q
  | Stack => exact pge_lub_l_stack q
  | Nonstack => exact pge_lub_l_nonstack q
  | Ptop => exact pge_lub_l_ptop q

/-- `ValueDomain.pge_lub_r`. -/
theorem pge_lub_r (p q : aptr) : pge (plub p q) q := by
  rw [plub_comm]
  exact pge_lub_l q p

/-- `ValueDomain.pmatch_lub_l`. -/
theorem pmatch_lub_l {bc : block_classification} {b : Block} {ofs : Ptrofs}
    {p q : aptr} (h : pmatch bc b ofs p) : pmatch bc b ofs (plub p q) :=
  pmatch_ge (pge_lub_l p q) h

/-- `ValueDomain.pmatch_lub_r`. -/
theorem pmatch_lub_r {bc : block_classification} {b : Block} {ofs : Ptrofs}
    {p q : aptr} (h : pmatch bc b ofs q) : pmatch bc b ofs (plub p q) :=
  pmatch_ge (pge_lub_r p q) h

private theorem plub_idem : ∀ p : aptr, plub p p = p
  | .Pbot => rfl
  | .Gl id ofs => by
      dsimp only [plub, plubGl]
      simp only [if_true]
  | .Glo id => by
      dsimp only [plub, plubGlo]
      simp only [if_true]
  | .Glob => rfl
  | .Stk ofs => by
      dsimp only [plub, plubStk]
      simp only [if_true]
  | .Stack | .Nonstack | .Ptop => rfl

/-- `ValueDomain.plub_least`. -/
theorem plub_least {r p q : aptr} (hrp : pge r p) (hrq : pge r q) :
    pge r (plub p q) := by
  cases hrp <;> cases hrq
  all_goals first | constructor | skip
  next =>
    rw [plub_comm]
    exact .pge_refl _
  next =>
    rw [plub_idem]
    exact .pge_refl _
  all_goals
    dsimp only [plub, plubGl, plubGlo, plubStk]
  all_goals
    repeat' first | split
  all_goals subst_vars <;> first | contradiction | constructor

private def pinclGl (id₁ : Ident) (ofs₁ : Ptrofs) : aptr → Bool
  | .Gl id₂ ofs₂ => decide (id₁ = id₂) && decide (ofs₁ = ofs₂)
  | .Glo id₂ => decide (id₁ = id₂)
  | .Glob | .Nonstack | .Ptop => true
  | _ => false

private def pinclGlo (id₁ : Ident) : aptr → Bool
  | .Glo id₂ => decide (id₁ = id₂)
  | .Glob | .Nonstack | .Ptop => true
  | _ => false

private def pinclGlob : aptr → Bool
  | .Glob | .Nonstack | .Ptop => true
  | _ => false

private def pinclStk (ofs₁ : Ptrofs) : aptr → Bool
  | .Stk ofs₂ => decide (ofs₁ = ofs₂)
  | .Stack | .Ptop => true
  | _ => false

private def pinclStack : aptr → Bool
  | .Stack | .Ptop => true
  | _ => false

private def pinclNonstack : aptr → Bool
  | .Nonstack | .Ptop => true
  | _ => false

/-- `ValueDomain.pincl`. -/
def pincl : aptr → aptr → Bool
  | .Pbot, _ => true
  | .Gl id ofs, q => pinclGl id ofs q
  | .Glo id, q => pinclGlo id q
  | .Glob, q => pinclGlob q
  | .Stk ofs, q => pinclStk ofs q
  | .Stack, q => pinclStack q
  | .Nonstack, q => pinclNonstack q
  | .Ptop, .Ptop => true
  | .Ptop, _ => false

/-- `ValueDomain.pincl_ge`. -/
theorem pincl_ge {p q : aptr} (h : pincl p q = true) : pge q p := by
  cases p with
  | Pbot => exact .pge_bot q
  | Gl id ofs =>
      cases q with
      | Pbot | Stk _ | Stack => exact Bool.noConfusion h
      | Gl id₂ ofs₂ =>
          change (decide (id = id₂) && decide (ofs = ofs₂)) = true at h
          have hh := Bool.and_eq_true_iff.mp h
          have hid : id = id₂ := of_decide_eq_true hh.1
          have hofs : ofs = ofs₂ := of_decide_eq_true hh.2
          subst id₂; subst ofs₂
          exact .pge_refl _
      | Glo id₂ =>
          change decide (id = id₂) = true at h
          have hid : id = id₂ := of_decide_eq_true h
          subst id₂
          exact .pge_glo_gl id ofs
      | Glob => exact .pge_glob_gl id ofs
      | Nonstack => exact .pge_ns_gl id ofs
      | Ptop => exact .pge_top _
  | Glo id =>
      cases q with
      | Pbot | Gl _ _ | Stk _ | Stack => exact Bool.noConfusion h
      | Glo id₂ =>
          change decide (id = id₂) = true at h
          have hid : id = id₂ := of_decide_eq_true h
          subst id₂
          exact .pge_refl _
      | Glob => exact .pge_glob_glo id
      | Nonstack => exact .pge_ns_glo id
      | Ptop => exact .pge_top _
  | Glob =>
      cases q with
      | Glob => exact .pge_refl _
      | Nonstack => exact .pge_ns_glob
      | Ptop => exact .pge_top _
      | Pbot | Gl _ _ | Glo _ | Stk _ | Stack => exact Bool.noConfusion h
  | Stk ofs =>
      cases q with
      | Stk ofs₂ =>
          change decide (ofs = ofs₂) = true at h
          have hofs : ofs = ofs₂ := of_decide_eq_true h
          subst ofs₂
          exact .pge_refl _
      | Stack => exact .pge_stack_stk ofs
      | Ptop => exact .pge_top _
      | Pbot | Gl _ _ | Glo _ | Glob | Nonstack => exact Bool.noConfusion h
  | Stack =>
      cases q with
      | Stack => exact .pge_refl _
      | Ptop => exact .pge_top _
      | Pbot | Gl _ _ | Glo _ | Glob | Stk _ | Nonstack =>
          exact Bool.noConfusion h
  | Nonstack =>
      cases q with
      | Nonstack => exact .pge_refl _
      | Ptop => exact .pge_top _
      | Pbot | Gl _ _ | Glo _ | Glob | Stk _ | Stack =>
          exact Bool.noConfusion h
  | Ptop =>
      cases q with
      | Ptop => exact .pge_refl _
      | Pbot | Gl _ _ | Glo _ | Glob | Stk _ | Stack | Nonstack =>
          exact Bool.noConfusion h

/-- `ValueDomain.ge_pincl`. -/
theorem ge_pincl {p q : aptr} (h : pge p q) : pincl q p = true := by
  cases h with
  | pge_top => cases q <;> rfl
  | pge_bot => rfl
  | pge_refl =>
      cases p with
      | Pbot | Glob | Stack | Nonstack | Ptop => rfl
      | Gl id ofs =>
          change (decide (id = id) && decide (ofs = ofs)) = true
          exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, decide_eq_true rfl⟩
      | Glo id =>
          change decide (id = id) = true
          exact decide_eq_true rfl
      | Stk ofs =>
          change decide (ofs = ofs) = true
          exact decide_eq_true rfl
  | pge_glo_gl id ofs =>
      change decide (id = id) = true
      exact decide_eq_true rfl
  | pge_glob_gl _ _ | pge_glob_glo _ | pge_ns_gl _ _ | pge_ns_glo _ |
      pge_ns_glob | pge_stack_stk _ => rfl

/-- `ValueDomain.pincl_sound`. -/
theorem pincl_sound {bc : block_classification} {b : Block} {ofs : Ptrofs}
    {p q : aptr} (hpq : pincl p q = true) (hp : pmatch bc b ofs p) :
    pmatch bc b ofs q :=
  pmatch_ge (pincl_ge hpq) hp

/-- `ValueDomain.padd`. -/
def padd (p : aptr) (n : Ptrofs) : aptr :=
  match p with
  | .Gl id ofs => .Gl id (I64.add ofs n)
  | .Stk ofs => .Stk (I64.add ofs n)
  | _ => p

/-- `ValueDomain.padd_sound`. -/
theorem padd_sound {bc : block_classification} {b : Block} {ofs : Ptrofs}
    {p : aptr} (delta : Ptrofs) (h : pmatch bc b ofs p) :
    pmatch bc b (I64.add ofs delta) (padd p delta) := by
  cases h <;> simp only [padd] <;> constructor <;> assumption

/-- `ValueDomain.psub`. -/
def psub (p : aptr) (n : Ptrofs) : aptr :=
  match p with
  | .Gl id ofs => .Gl id (I64.sub ofs n)
  | .Stk ofs => .Stk (I64.sub ofs n)
  | _ => p

/-- `ValueDomain.psub_sound`. -/
theorem psub_sound {bc : block_classification} {b : Block} {ofs : Ptrofs}
    {p : aptr} (delta : Ptrofs) (h : pmatch bc b ofs p) :
    pmatch bc b (I64.sub ofs delta) (psub p delta) := by
  cases h <;> simp only [psub] <;> constructor <;> assumption

/-- `ValueDomain.poffset`. -/
def poffset : aptr → aptr
  | .Gl id _ => .Glo id
  | .Stk _ => .Stack
  | p => p

/-- `ValueDomain.poffset_sound`. -/
theorem poffset_sound {bc : block_classification} {b : Block} {ofs₁ ofs₂ : Ptrofs}
    {p : aptr} (h : pmatch bc b ofs₁ p) : pmatch bc b ofs₂ (poffset p) := by
  cases h <;> simp only [poffset] <;> first | constructor <;> assumption | assumption

/-! ## Abstract pointer comparisons -/

/-- `ValueDomain.cmp_different_blocks`. -/
def cmp_different_blocks [CompilerOptions] (c : Comparison) : abool :=
  match c with
  | .Ceq => .Maybe false
  | .Cne => .Maybe true
  | _ => if va_strict () then .Bnone else .Btop

/-- `ValueDomain.cmp_different_blocks_none`. -/
theorem cmp_different_blocks_none [CompilerOptions] (c : Comparison) :
    cmatch none (cmp_different_blocks c) := by
  cases c <;> simp only [cmp_different_blocks]
  all_goals first | constructor | (split <;> constructor)

/-- `ValueDomain.cmp_different_blocks_sound`. -/
theorem cmp_different_blocks_sound [CompilerOptions] (c : Comparison) :
    cmatch (Val.cmp_different_blocks c) (cmp_different_blocks c) := by
  cases c <;> simp only [Val.cmp_different_blocks, cmp_different_blocks]
  all_goals first | constructor | (split <;> constructor)

private def pcmpGl [CompilerOptions] (c : Comparison) (id₁ : Ident)
    (ofs₁ : Ptrofs) : aptr → abool
  | .Pbot => .Bnone
  | .Gl id₂ ofs₂ =>
      if id₁ = id₂ then .Maybe (I64.cmpu c ofs₁ ofs₂) else .Btop
  | .Stk _ | .Stack => cmp_different_blocks c
  | _ => .Btop

private def pcmpGlobal [CompilerOptions] (c : Comparison) : aptr → abool
  | .Pbot => .Bnone
  | .Stk _ | .Stack => cmp_different_blocks c
  | _ => .Btop

private def pcmpStk [CompilerOptions] (c : Comparison) (ofs₁ : Ptrofs) : aptr → abool
  | .Pbot => .Bnone
  | .Gl _ _ | .Glo _ | .Glob | .Nonstack => cmp_different_blocks c
  | .Stk ofs₂ => .Maybe (I64.cmpu c ofs₁ ofs₂)
  | .Stack | .Ptop => .Btop

private def pcmpStack [CompilerOptions] (c : Comparison) : aptr → abool
  | .Pbot => .Bnone
  | .Gl _ _ | .Glo _ | .Glob | .Nonstack => cmp_different_blocks c
  | _ => .Btop

private def pcmpPtop : aptr → abool
  | .Pbot => .Bnone
  | _ => .Btop

/-- `ValueDomain.pcmp`. -/
def pcmp [CompilerOptions] (c : Comparison) : aptr → aptr → abool
  | .Pbot, _ => .Bnone
  | .Gl id ofs, q => pcmpGl c id ofs q
  | .Glo _, q | .Glob, q | .Nonstack, q => pcmpGlobal c q
  | .Stk ofs, q => pcmpStk c ofs q
  | .Stack, q => pcmpStack c q
  | .Ptop, q => pcmpPtop q

/-- `ValueDomain.pcmp_none`. -/
theorem pcmp_none [CompilerOptions] (c : Comparison) (p₁ p₂ : aptr) :
    cmatch none (pcmp c p₁ p₂) := by
  cases p₁ with
  | Pbot => exact .cmatch_none
  | Gl id ofs =>
      cases p₂ with
      | Pbot => exact .cmatch_none
      | Gl _ _ =>
          dsimp only [pcmp, pcmpGl]
          split <;> constructor
      | Stk _ | Stack => exact cmp_different_blocks_none c
      | Glo _ | Glob | Nonstack | Ptop => exact .cmatch_top none
  | Glo _ | Glob | Nonstack =>
      cases p₂ with
      | Pbot => exact .cmatch_none
      | Stk _ | Stack => exact cmp_different_blocks_none c
      | Gl _ _ | Glo _ | Glob | Nonstack | Ptop => exact .cmatch_top none
  | Stk _ =>
      cases p₂ with
      | Pbot => exact .cmatch_none
      | Gl _ _ | Glo _ | Glob | Nonstack => exact cmp_different_blocks_none c
      | Stk _ => exact .cmatch_maybe_none _
      | Stack | Ptop => exact .cmatch_top none
  | Stack =>
      cases p₂ with
      | Pbot => exact .cmatch_none
      | Gl _ _ | Glo _ | Glob | Nonstack => exact cmp_different_blocks_none c
      | Stk _ | Stack | Ptop => exact .cmatch_top none
  | Ptop =>
      cases p₂ with
      | Pbot => exact .cmatch_none
      | Gl _ _ | Glo _ | Glob | Stk _ | Stack | Nonstack | Ptop =>
          exact .cmatch_top none

/-- `ValueDomain.pcmp_sound`.  In the selected 64-bit architecture,
    32-bit comparisons on pointers return `none`. -/
theorem pcmp_sound [CompilerOptions] (valid : Block → Int → Bool)
    (c : Comparison) {bc : block_classification} {b₁ b₂ : Block}
    {ofs₁ ofs₂ : Ptrofs} {p₁ p₂ : aptr}
    (_h₁ : pmatch bc b₁ ofs₁ p₁) (_h₂ : pmatch bc b₂ ofs₂ p₂) :
    cmatch (Val.cmpu_bool valid c (.Vptr b₁ ofs₁) (.Vptr b₂ ofs₂))
      (pcmp c p₁ p₂) := by
  simpa only [Val.cmpu_bool, Archi.ptr64, if_true] using pcmp_none c p₁ p₂

private theorem cmplu_ptr_diff [CompilerOptions] (valid : Block → Int → Bool)
    (c : Comparison) {b₁ b₂ : Block} {ofs₁ ofs₂ : Ptrofs} (hne : b₁ ≠ b₂) :
    cmatch (Val.cmplu_bool valid c (.Vptr b₁ ofs₁) (.Vptr b₂ ofs₂))
      (cmp_different_blocks c) := by
  simp only [Val.cmplu_bool, Archi.ptr64, Bool.not_true, Bool.false_eq_true,
    if_false, if_neg hne]
  cases hv : valid b₁ (POfs.unsigned ofs₁) && valid b₂ (POfs.unsigned ofs₂)
  · simp only [Bool.false_eq_true, if_false]
    exact cmp_different_blocks_none c
  · simp only [if_true]
    exact cmp_different_blocks_sound c

private theorem cmplu_ptr_same [CompilerOptions] (valid : Block → Int → Bool)
    (c : Comparison) {b : Block} {ofs₁ ofs₂ : Ptrofs} :
    cmatch (Val.cmplu_bool valid c (.Vptr b ofs₁) (.Vptr b ofs₂))
      (.Maybe (I64.cmpu c ofs₁ ofs₂)) := by
  simp only [Val.cmplu_bool, Archi.ptr64, Bool.not_true, Bool.false_eq_true,
    if_false, if_true]
  cases hv : Val.weak_valid_ptr valid b (POfs.unsigned ofs₁) &&
      Val.weak_valid_ptr valid b (POfs.unsigned ofs₂)
  · simp only [Bool.false_eq_true, if_false]
    exact .cmatch_maybe_none _
  · simp only [if_true]
    exact .cmatch_maybe_some _

/-- `ValueDomain.pcmp_sound_64`. -/
theorem pcmp_sound_64 [CompilerOptions] (valid : Block → Int → Bool)
    (c : Comparison) {bc : block_classification} {b₁ b₂ : Block}
    {ofs₁ ofs₂ : Ptrofs} {p₁ p₂ : aptr}
    (h₁ : pmatch bc b₁ ofs₁ p₁) (h₂ : pmatch bc b₂ ofs₂ p₂) :
    cmatch (Val.cmplu_bool valid c (.Vptr b₁ ofs₁) (.Vptr b₂ ofs₂))
      (pcmp c p₁ p₂) := by
  cases h₁ <;> cases h₂
  all_goals first | exact .cmatch_top _ | skip
  case pmatch_gl.pmatch_gl id₁ hg₁ id₂ hg₂ =>
    by_cases hid : id₁ = id₂
    · subst id₂
      have hb : b₁ = b₂ := bc.bc_glob b₁ b₂ id₁ hg₁ hg₂
      subst b₂
      dsimp only [pcmp, pcmpGl]
      simp only [if_true]
      exact cmplu_ptr_same valid c
    · dsimp only [pcmp, pcmpGl]
      simp only [if_neg hid]
      exact .cmatch_top _
  case pmatch_stk.pmatch_stk hs₁ hs₂ =>
    have hb : b₁ = b₂ := bc.bc_stack b₁ b₂ hs₁ hs₂
    subst b₂
    exact cmplu_ptr_same valid c
  all_goals
    apply cmplu_ptr_diff valid c
    intro hb
    subst b₂
    simp_all

/-! ## Abstract values -/

/-- `ValueDomain.aval`.  Bit-width parameters use `Nat`, matching the
    executable extension and bit APIs of `I32`. -/
inductive aval : Type where
  | Vbot
  | I (n : Int32)
  | IU (n : Int32)
  | Uns (p : aptr) (n : Nat)
  | Sgn (p : aptr) (n : Nat)
  | L (n : Int64)
  | F (f : Float)
  | FS (f : Float32')
  | Num (p : aptr)
  | Ptr (p : aptr)
  | Ifptr (p : aptr)
  deriving DecidableEq

/-- `ValueDomain.Vtop`. -/
def Vtop : aval := .Ifptr .Ptop

/-- `ValueDomain.eq_aval`. -/
def eq_aval (x y : aval) : Decidable (x = y) := inferInstance

/-- `ValueDomain.is_uns`. -/
def is_uns (n : Nat) (i : Int32) : Prop :=
  ∀ m, m < I32.wordsize → n ≤ m → I32.testbit i m = false

/-- `ValueDomain.is_sgn`. -/
def is_sgn (n : Nat) (i : Int32) : Prop :=
  ∀ m, m < I32.wordsize → n - 1 ≤ m →
    I32.testbit i m = I32.testbit i (I32.wordsize - 1)

/-- `ValueDomain.vmatch`. -/
inductive vmatch (bc : block_classification) : Val → aval → Prop where
  | vmatch_i (i) : vmatch bc (.Vint i) (.I i)
  | vmatch_iu (i) : vmatch bc (.Vint i) (.IU i)
  | vmatch_iu_undef (i) : vmatch bc .Vundef (.IU i)
  | vmatch_Uns (p i n) (h : is_uns n i) : vmatch bc (.Vint i) (.Uns p n)
  | vmatch_Uns_undef (p n) : vmatch bc .Vundef (.Uns p n)
  | vmatch_Sgn (p i n) (hn : 0 < n) (h : is_sgn n i) :
      vmatch bc (.Vint i) (.Sgn p n)
  | vmatch_Sgn_undef (p n) : vmatch bc .Vundef (.Sgn p n)
  | vmatch_l (i) : vmatch bc (.Vlong i) (.L i)
  | vmatch_f (f) : vmatch bc (.Vfloat f) (.F f)
  | vmatch_s (f) : vmatch bc (.Vsingle f) (.FS f)
  | vmatch_num_undef (p) : vmatch bc .Vundef (.Num p)
  | vmatch_num_i (i p) : vmatch bc (.Vint i) (.Num p)
  | vmatch_num_l (i p) : vmatch bc (.Vlong i) (.Num p)
  | vmatch_num_f (f p) : vmatch bc (.Vfloat f) (.Num p)
  | vmatch_num_s (f p) : vmatch bc (.Vsingle f) (.Num p)
  | vmatch_ptr (b ofs p) (h : pmatch bc b ofs p) : vmatch bc (.Vptr b ofs) (.Ptr p)
  | vmatch_ptr_undef (p) : vmatch bc .Vundef (.Ptr p)
  | vmatch_ifptr_undef (p) : vmatch bc .Vundef (.Ifptr p)
  | vmatch_ifptr_i (i p) : vmatch bc (.Vint i) (.Ifptr p)
  | vmatch_ifptr_l (i p) : vmatch bc (.Vlong i) (.Ifptr p)
  | vmatch_ifptr_f (f p) : vmatch bc (.Vfloat f) (.Ifptr p)
  | vmatch_ifptr_s (f p) : vmatch bc (.Vsingle f) (.Ifptr p)
  | vmatch_ifptr_p (b ofs p) (h : pmatch bc b ofs p) :
      vmatch bc (.Vptr b ofs) (.Ifptr p)

/-- `ValueDomain.vmatch_num`. -/
theorem vmatch_num {bc : block_classification} (v : Val) (p : aptr)
    (h : match v with | .Vptr _ _ => False | _ => True) :
    vmatch bc v (.Num p) := by
  cases v with
  | Vundef => exact .vmatch_num_undef p
  | Vint i => exact .vmatch_num_i i p
  | Vlong i => exact .vmatch_num_l i p
  | Vfloat f => exact .vmatch_num_f f p
  | Vsingle f => exact .vmatch_num_s f p
  | Vptr _ _ => contradiction

/-- `ValueDomain.vmatch_ifptr`. -/
theorem vmatch_ifptr {bc : block_classification} (v : Val) (p : aptr)
    (h : ∀ b ofs, v = .Vptr b ofs → pmatch bc b ofs p) :
    vmatch bc v (.Ifptr p) := by
  cases v with
  | Vundef => exact .vmatch_ifptr_undef p
  | Vint i => exact .vmatch_ifptr_i i p
  | Vlong i => exact .vmatch_ifptr_l i p
  | Vfloat f => exact .vmatch_ifptr_f f p
  | Vsingle f => exact .vmatch_ifptr_s f p
  | Vptr b ofs => exact .vmatch_ifptr_p b ofs p (h b ofs rfl)

/-- `ValueDomain.vmatch_top`. -/
theorem vmatch_top {bc : block_classification} {v : Val} {x : aval}
    (h : vmatch bc v x) : vmatch bc v Vtop := by
  apply vmatch_ifptr v .Ptop
  intro b ofs hv
  subst v
  cases h <;> first | contradiction | exact pmatch_top' (by assumption)

/-- `ValueDomain.is_uns_mon`. -/
theorem is_uns_mon {n₁ n₂ : Nat} {i : Int32} (h : is_uns n₁ i) (hle : n₁ ≤ n₂) :
    is_uns n₂ i := by
  intro m hm hn
  exact h m hm (Nat.le_trans hle hn)

/-- `ValueDomain.is_sgn_mon`. -/
theorem is_sgn_mon {n₁ n₂ : Nat} {i : Int32} (h : is_sgn n₁ i) (hle : n₁ ≤ n₂) :
    is_sgn n₂ i := by
  intro m hm hn
  apply h m hm
  omega

/-- `ValueDomain.is_uns_sgn`. -/
theorem is_uns_sgn {n₁ n₂ : Nat} {i : Int32} (h : is_uns n₁ i) (hlt : n₁ < n₂) :
    is_sgn n₂ i := by
  intro m hm hn
  rw [h m hm (by omega)]
  rw [h (I32.wordsize - 1) (by simp [I32.wordsize]) (by omega)]

/-- `ValueDomain.is_uns_zero_ext`. -/
theorem is_uns_zero_ext (n : Nat) (i : Int32) :
    is_uns n i ↔ I32.zero_ext n i = i := by
  constructor
  · intro h
    apply I32.same_bits_eq
    intro m hm
    rw [I32.bits_zero_ext]
    by_cases hmn : m < n
    · rw [if_pos hmn]
    · rw [if_neg hmn, h m hm (Nat.le_of_not_gt hmn)]
  · intro heq m hm hnm
    rw [← heq, I32.bits_zero_ext, if_neg (Nat.not_lt_of_ge hnm)]

/-- `ValueDomain.is_sgn_sign_ext`. -/
theorem is_sgn_sign_ext (n : Nat) (i : Int32) (hn : 0 < n) :
    is_sgn n i ↔ I32.sign_ext n i = i := by
  constructor
  · intro h
    by_cases hwide : I32.wordsize ≤ n
    · exact I32.sign_ext_above n i hwide
    · apply I32.same_bits_eq
      intro m hm
      rw [I32.bits_sign_ext n i m hm hn]
      by_cases hmn : m < n
      · rw [if_pos hmn]
      · rw [if_neg hmn]
        exact (h (n - 1) (by omega) (Nat.le_refl _)).trans
          (h m hm (by omega)).symm
  · intro heq m hm hnm
    by_cases hwide : I32.wordsize ≤ n
    · have : m = I32.wordsize - 1 := by omega
      subst m
      rfl
    · have htop : I32.wordsize - 1 < I32.wordsize := by
        simp [I32.wordsize]
      have htopEq : I32.testbit i (I32.wordsize - 1) = I32.testbit i (n - 1) := by
        calc
          I32.testbit i (I32.wordsize - 1) =
              I32.testbit (I32.sign_ext n i) (I32.wordsize - 1) :=
            congrArg (fun x => I32.testbit x (I32.wordsize - 1)) heq.symm
          _ = I32.testbit i (n - 1) := by
            rw [I32.bits_sign_ext n i _ htop hn, if_neg (by omega)]
      have hmEq : I32.testbit i m = I32.testbit i (n - 1) := by
        calc
          I32.testbit i m = I32.testbit (I32.sign_ext n i) m :=
            congrArg (fun x => I32.testbit x m) heq.symm
          _ = I32.testbit i (if m < n then m else n - 1) :=
            I32.bits_sign_ext n i m hm hn
          _ = I32.testbit i (n - 1) := by
            by_cases hmn : m < n
            · have : m = n - 1 := by omega
              subst m
              rw [if_pos (by omega)]
            · rw [if_neg hmn]
      exact hmEq.trans htopEq.symm

/-- `ValueDomain.is_zero_ext_uns`. -/
theorem is_zero_ext_uns (i : Int32) (n m : Nat)
    (h : is_uns m i ∨ n ≤ m) : is_uns m (I32.zero_ext n i) := by
  intro k hk hmk
  rw [I32.bits_zero_ext]
  by_cases hkn : k < n
  · rw [if_pos hkn]
    cases h with
    | inl hi => exact hi k hk hmk
    | inr hnm => omega
  · rw [if_neg hkn]

/-- `ValueDomain.is_zero_ext_sgn`. -/
theorem is_zero_ext_sgn (i : Int32) (n m : Nat) (hnm : n < m) :
    is_sgn m (I32.zero_ext n i) := by
  intro k hk hmk
  rw [I32.bits_zero_ext, I32.bits_zero_ext]
  rw [if_neg (by omega), if_neg (by omega)]

/-- `ValueDomain.is_sign_ext_uns`. -/
theorem is_sign_ext_uns (i : Int32) (n m : Nat) (hmn : m < n)
    (h : is_uns m i) : is_uns m (I32.sign_ext n i) := by
  intro k hk hmk
  rw [I32.bits_sign_ext n i k hk (by omega)]
  by_cases hkn : k < n
  · rw [if_pos hkn]
    exact h k hk hmk
  · rw [if_neg hkn]
    exact h (n - 1) (by omega) (by omega)

/-- `ValueDomain.is_sign_ext_sgn`. -/
theorem is_sign_ext_sgn (i : Int32) (n m : Nat) (hn : 0 < n) (hm : 0 < m)
    (h : is_sgn m i ∨ n ≤ m) : is_sgn m (I32.sign_ext n i) := by
  apply (is_sgn_sign_ext m (I32.sign_ext n i) hm).2
  cases h with
  | inr hnm => exact I32.sign_ext_widen i n m hn hnm
  | inl hi =>
      have him : I32.sign_ext m i = i := (is_sgn_sign_ext m i hm).1 hi
      by_cases hmn : m ≤ n
      · have hin : I32.sign_ext n i = i := by
          calc
            I32.sign_ext n i = I32.sign_ext n (I32.sign_ext m i) :=
              congrArg (I32.sign_ext n) him.symm
            _ = I32.sign_ext m i := I32.sign_ext_widen i m n hm hmn
            _ = i := him
        calc
          I32.sign_ext m (I32.sign_ext n i) = I32.sign_ext m i :=
            I32.sign_ext_narrow i m n hm hmn
          _ = i := him
          _ = I32.sign_ext n i := hin.symm
      · exact I32.sign_ext_widen i n m hn (Nat.le_of_lt (Nat.lt_of_not_ge hmn))

/-- `ValueDomain.usize` / `Int.size`, specialized to the unsigned
    interpretation of a 32-bit word. -/
def usize (i : Int32) : Nat :=
  if i.toNat = 0 then 0 else i.toNat.log2 + 1

/-- `ValueDomain.ssize`. -/
def ssize (i : Int32) : Nat :=
  usize (if I32.lt i I32.zero then I32.not i else i) + 1

/-- `ValueDomain.usize_pos` (nonnegativity is intrinsic to `Nat`). -/
theorem usize_pos (i : Int32) : 0 ≤ usize i := Nat.zero_le _

/-- `ValueDomain.ssize_pos`. -/
theorem ssize_pos (i : Int32) : 0 < ssize i := by
  simp only [ssize]
  omega

/-- `ValueDomain.is_uns_usize`. -/
theorem is_uns_usize (i : Int32) : is_uns (usize i) i := by
  intro m hm hge
  change i.toNat.testBit m = false
  by_cases hz : i.toNat = 0
  · rw [hz]
    exact Nat.zero_testBit m
  · have hsize : i.toNat < 2 ^ (i.toNat.log2 + 1) := Nat.lt_log2_self
    have husize : usize i = i.toNat.log2 + 1 := by simp only [usize, if_neg hz]
    have hpows : 2 ^ (i.toNat.log2 + 1) ≤ 2 ^ m :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hsize hpows)

/-- `ValueDomain.is_sgn_ssize`. -/
theorem is_sgn_ssize (i : Int32) : is_sgn (ssize i) i := by
  have hltmsb : I32.lt i I32.zero = i.msb := by
    change BitVec.slt i 0#32 = i.msb
    exact BitVec.slt_zero_eq_msb
  cases hneg : I32.lt i I32.zero with
  | false =>
      intro m hm hge
      have hge' : usize i ≤ m := by
        simp only [ssize, hneg, Bool.false_eq_true, if_false, Nat.add_sub_cancel] at hge
        exact hge
      have hmzero := is_uns_usize i m hm hge'
      have htopzero : I32.testbit i (I32.wordsize - 1) = false := by
        rw [hltmsb] at hneg
        simpa [I32.testbit, I32.wordsize, BitVec.msb_eq_getLsbD_last] using hneg
      rw [hmzero, htopzero]
  | true =>
      intro m hm hge
      have hge' : usize (I32.not i) ≤ m := by
        simp only [ssize, hneg, if_true, Nat.add_sub_cancel] at hge
        exact hge
      have hmnot := is_uns_usize (I32.not i) m hm hge'
      have hmone : I32.testbit i m = true := by
        rw [I32.bits_not i m hm] at hmnot
        cases hb : I32.testbit i m <;> simp_all
      have htopone : I32.testbit i (I32.wordsize - 1) = true := by
        rw [hltmsb] at hneg
        simpa [I32.testbit, I32.wordsize, BitVec.msb_eq_getLsbD_last] using hneg
      rw [hmone, htopone]

/-- `ValueDomain.is_uns_wordsize`. -/
theorem is_uns_wordsize (i : Int32) : is_uns I32.wordsize i := by
  intro m hm hge
  omega

/-- `ValueDomain.is_sgn_wordsize`. -/
theorem is_sgn_wordsize (i : Int32) : is_sgn I32.wordsize i := by
  intro m hm hge
  have hm' : m = I32.wordsize - 1 := by omega
  subst m
  rfl

/-- `ValueDomain.is_uns_0`. -/
theorem is_uns_0 {i : Int32} (h : is_uns 0 i) : i = I32.zero := by
  apply I32.same_bits_eq
  intro m hm
  rw [I32.bits_zero]
  exact h m hm (Nat.zero_le m)

/-- `ValueDomain.is_uns_1`. -/
theorem is_uns_1 {i : Int32} (h : is_uns 1 i) : i = I32.zero ∨ i = I32.one := by
  cases hb : I32.testbit i 0 with
  | false =>
      left
      apply I32.same_bits_eq
      intro m hm
      rw [I32.bits_zero]
      by_cases hm0 : m = 0
      · subst m; exact hb
      · exact h m hm (by omega)
  | true =>
      right
      apply I32.same_bits_eq
      intro m hm
      rw [I32.bits_one]
      by_cases hm0 : m = 0
      · subst m
        simpa using hb
      · rw [decide_eq_false hm0]
        exact h m hm (by omega)

/-- `ValueDomain.urange`. -/
def urange : aval → Nat
  | .I n | .IU n => usize n
  | .Uns _ n => n
  | _ => I32.wordsize

/-- `ValueDomain.srange`. -/
def srange : aval → Nat
  | .I n | .IU n => ssize n
  | .Uns _ n => n + 1
  | .Sgn _ n => n
  | _ => I32.wordsize

/-- `ValueDomain.urange_sound` (the Coq nonnegativity conjunct is
    intrinsic because ranges are natural numbers). -/
theorem urange_sound {bc : block_classification} {i : Int32} {a : aval}
    (h : vmatch bc (.Vint i) a) : is_uns (urange a) i := by
  cases h <;> simp only [urange]
  all_goals first
    | assumption
    | exact is_uns_usize _
    | exact is_uns_wordsize _

/-- `ValueDomain.srange_sound`. -/
theorem srange_sound {bc : block_classification} {i : Int32} {a : aval}
    (h : vmatch bc (.Vint i) a) : 0 < srange a ∧ is_sgn (srange a) i := by
  cases h <;> simp only [srange]
  · exact ⟨ssize_pos _, is_sgn_ssize _⟩
  · exact ⟨ssize_pos _, is_sgn_ssize _⟩
  · constructor
    · omega
    · exact is_uns_sgn (by assumption) (by omega)
  · exact ⟨by assumption, by assumption⟩
  all_goals exact ⟨by simp [I32.wordsize], is_sgn_wordsize _⟩

/-! ## Tracking pointer provenance through arithmetic -/

/-- `ValueDomain.provenance`. -/
def provenance : aval → aptr
  | .Ptr p | .Ifptr p => poffset p
  | .Uns p _ | .Sgn p _ | .Num p => p
  | _ => .Pbot

/-- `ValueDomain.ntop`. -/
def ntop : aval := .Num .Pbot

/-- `ValueDomain.ntop1`. -/
def ntop1 (x : aval) : aval := .Num (provenance x)

/-- `ValueDomain.ntop2`. -/
def ntop2 (x y : aval) : aval := .Num (plub (provenance x) (provenance y))

/-- `ValueDomain.int_provenance`. -/
def int_provenance [CompilerOptions] (i : Int32) : aptr :=
  if va_strict () || I32.eq i I32.zero then .Pbot else .Nonstack

/-- `ValueDomain.long_provenance`. -/
def long_provenance [CompilerOptions] (i : Int64) : aptr :=
  if va_strict () || I64.eq i I64.zero then .Pbot else .Nonstack

/-- `ValueDomain.uns`, adapted to natural bit widths. -/
def uns (p : aptr) (n : Nat) : aval :=
  if n = 0 then .IU I32.zero
  else if n ≤ 1 then .Uns p 1
  else if n ≤ 7 then .Uns p 7
  else if n ≤ 8 then .Uns p 8
  else if n ≤ 15 then .Uns p 15
  else if n ≤ 16 then .Uns p 16
  else .Num p

/-- `ValueDomain.sgn`, adapted to natural bit widths. -/
def sgn (p : aptr) (n : Nat) : aval :=
  if n ≤ 8 then .Sgn p 8 else if n ≤ 16 then .Sgn p 16 else .Num p

/-- `ValueDomain.vmatch_uns`. -/
theorem vmatch_uns {bc : block_classification} (p : aptr) (i : Int32) (n : Nat)
    (h : is_uns n i) : vmatch bc (.Vint i) (uns p n) := by
  by_cases h₀ : n = 0
  · subst n
    have hi : i = I32.zero := is_uns_0 h
    subst i
    simp only [uns, if_true]
    exact .vmatch_iu _
  · by_cases h₁ : n ≤ 1
    · simp only [uns, if_neg h₀, if_pos h₁]
      exact .vmatch_Uns p i 1 (is_uns_mon h h₁)
    · by_cases h₇ : n ≤ 7
      · simp only [uns, if_neg h₀, if_neg h₁, if_pos h₇]
        exact .vmatch_Uns p i 7 (is_uns_mon h h₇)
      · by_cases h₈ : n ≤ 8
        · simp only [uns, if_neg h₀, if_neg h₁, if_neg h₇, if_pos h₈]
          exact .vmatch_Uns p i 8 (is_uns_mon h h₈)
        · by_cases h₁₅ : n ≤ 15
          · simp only [uns, if_neg h₀, if_neg h₁, if_neg h₇, if_neg h₈,
              if_pos h₁₅]
            exact .vmatch_Uns p i 15 (is_uns_mon h h₁₅)
          · by_cases h₁₆ : n ≤ 16
            · simp only [uns, if_neg h₀, if_neg h₁, if_neg h₇, if_neg h₈,
                if_neg h₁₅, if_pos h₁₆]
              exact .vmatch_Uns p i 16 (is_uns_mon h h₁₆)
            · simp only [uns, if_neg h₀, if_neg h₁, if_neg h₇, if_neg h₈,
                if_neg h₁₅, if_neg h₁₆]
              exact .vmatch_num_i i p

/-- `ValueDomain.vmatch_uns_undef`. -/
theorem vmatch_uns_undef {bc : block_classification} (p : aptr) (n : Nat) :
    vmatch bc .Vundef (uns p n) := by
  unfold uns
  repeat' first | split
  all_goals constructor

/-- `ValueDomain.vmatch_sgn`. -/
theorem vmatch_sgn {bc : block_classification} (p : aptr) (i : Int32) (n : Nat)
    (h : is_sgn n i) : vmatch bc (.Vint i) (sgn p n) := by
  by_cases h₈ : n ≤ 8
  · simp only [sgn, if_pos h₈]
    exact .vmatch_Sgn p i 8 (by omega) (is_sgn_mon h h₈)
  · by_cases h₁₆ : n ≤ 16
    · simp only [sgn, if_neg h₈, if_pos h₁₆]
      exact .vmatch_Sgn p i 16 (by omega) (is_sgn_mon h h₁₆)
    · simp only [sgn, if_neg h₈, if_neg h₁₆]
      exact .vmatch_num_i i p

/-- `ValueDomain.vmatch_sgn'`. -/
theorem vmatch_sgn' {bc : block_classification} (p : aptr) (i : Int32) (n : Nat)
    (h : is_sgn (max 1 n) i) : vmatch bc (.Vint i) (sgn p n) := by
  by_cases h₈ : n ≤ 8
  · simp only [sgn, if_pos h₈]
    exact .vmatch_Sgn p i 8 (by omega) (is_sgn_mon h (by omega))
  · by_cases h₁₆ : n ≤ 16
    · simp only [sgn, if_neg h₈, if_pos h₁₆]
      exact .vmatch_Sgn p i 16 (by omega) (is_sgn_mon h (by omega))
    · simp only [sgn, if_neg h₈, if_neg h₁₆]
      exact .vmatch_num_i i p

/-- `ValueDomain.vmatch_sgn_undef`. -/
theorem vmatch_sgn_undef {bc : block_classification} (p : aptr) (n : Nat) :
    vmatch bc .Vundef (sgn p n) := by
  unfold sgn
  repeat' first | split
  all_goals constructor

private theorem is_uns_zero_one : is_uns 1 I32.zero := by
  intro m _ _
  exact I32.bits_zero m

private theorem is_uns_one_one : is_uns 1 I32.one := by
  intro m _ hm
  rw [I32.bits_one, decide_eq_false (by omega)]

/-- `ValueDomain.vmatch_norm_bool_uns`. -/
theorem vmatch_norm_bool_uns {bc : block_classification} (v : Val) (p : aptr) :
    vmatch bc (Val.norm_bool v) (.Uns p 1) := by
  rcases Val.norm_bool_cases v with hv | hv | hv
  · rw [hv]
    exact .vmatch_Uns_undef p 1
  · rw [hv]
    exact .vmatch_Uns p I32.zero 1 is_uns_zero_one
  · rw [hv]
    exact .vmatch_Uns p I32.one 1 is_uns_one_one

/-- `ValueDomain.vmatch_Uns_1`. -/
theorem vmatch_Uns_1 {bc : block_classification} {p : aptr} {v : Val}
    (h : vmatch bc v (.Uns p 1)) :
    v = .Vundef ∨ v = .Vint I32.zero ∨ v = .Vint I32.one := by
  cases h with
  | vmatch_Uns _ i _ hi =>
      right
      rcases is_uns_1 hi with hzero | hone
      · left; rw [hzero]
      · right; rw [hone]
  | vmatch_Uns_undef => exact Or.inl rfl

/-- `ValueDomain.vmatch_Uns_0`. -/
theorem vmatch_Uns_0 {bc : block_classification} {p : aptr} {v : Val}
    (h : vmatch bc v (.Uns p 0)) : v = .Vundef ∨ v = .Vint I32.zero := by
  cases h with
  | vmatch_Uns _ i _ hi =>
      right
      rw [is_uns_0 hi]
  | vmatch_Uns_undef => exact Or.inl rfl

/-! ## Ordering abstract values -/

/-- `ValueDomain.vge`.  The nonnegativity premises on unsigned widths in
    CompCert are intrinsic here because widths are natural numbers. -/
inductive vge : aval → aval → Prop where
  | vge_bot (v) : vge v .Vbot
  | vge_i (i) : vge (.I i) (.I i)
  | vge_l (i) : vge (.L i) (.L i)
  | vge_f (f) : vge (.F f) (.F f)
  | vge_s (f) : vge (.FS f) (.FS f)
  | vge_iu (i) : vge (.IU i) (.IU i)
  | vge_iu_i (i) : vge (.IU i) (.I i)
  | vge_uns_i (p n i) (hi : is_uns n i) : vge (.Uns p n) (.I i)
  | vge_uns_iu (p n i) (hi : is_uns n i) : vge (.Uns p n) (.IU i)
  | vge_uns_uns (p₁ n₁ p₂ n₂) (hn : n₂ ≤ n₁) (hp : pge p₁ p₂) :
      vge (.Uns p₁ n₁) (.Uns p₂ n₂)
  | vge_sgn_i (p n i) (hn : 0 < n) (hi : is_sgn n i) : vge (.Sgn p n) (.I i)
  | vge_sgn_iu (p n i) (hn : 0 < n) (hi : is_sgn n i) : vge (.Sgn p n) (.IU i)
  | vge_sgn_sgn (p₁ n₁ p₂ n₂) (hn : n₂ ≤ n₁) (hp : pge p₁ p₂) :
      vge (.Sgn p₁ n₁) (.Sgn p₂ n₂)
  | vge_sgn_uns (p₁ n₁ p₂ n₂) (hn : n₂ < n₁) (hp : pge p₁ p₂) :
      vge (.Sgn p₁ n₁) (.Uns p₂ n₂)
  | vge_num_i (p i) : vge (.Num p) (.I i)
  | vge_num_l (p i) : vge (.Num p) (.L i)
  | vge_num_f (p f) : vge (.Num p) (.F f)
  | vge_num_s (p f) : vge (.Num p) (.FS f)
  | vge_num_iu (p i) : vge (.Num p) (.IU i)
  | vge_num_uns (p q n) (hp : pge p q) : vge (.Num p) (.Uns q n)
  | vge_num_sgn (p q n) (hp : pge p q) : vge (.Num p) (.Sgn q n)
  | vge_num_num (p q) (hp : pge p q) : vge (.Num p) (.Num q)
  | vge_p_p (p q) (hp : pge p q) : vge (.Ptr p) (.Ptr q)
  | vge_ip_p (p q) (hp : pge p q) : vge (.Ifptr p) (.Ptr q)
  | vge_ip_ip (p q) (hp : pge p q) : vge (.Ifptr p) (.Ifptr q)
  | vge_ip_i (p i) : vge (.Ifptr p) (.I i)
  | vge_ip_l (p i) : vge (.Ifptr p) (.L i)
  | vge_ip_f (p f) : vge (.Ifptr p) (.F f)
  | vge_ip_s (p f) : vge (.Ifptr p) (.FS f)
  | vge_ip_iu (p i) : vge (.Ifptr p) (.IU i)
  | vge_ip_uns (p q n) (hp : pge p q) : vge (.Ifptr p) (.Uns q n)
  | vge_ip_sgn (p q n) (hp : pge p q) : vge (.Ifptr p) (.Sgn q n)
  | vge_ip_num (p q) (hp : pge p q) : vge (.Ifptr p) (.Num q)

/-- `ValueDomain.vge_top`. -/
theorem vge_top (x : aval) : vge Vtop x := by
  cases x with
  | Vbot => exact .vge_bot _
  | I i => exact .vge_ip_i _ i
  | IU i => exact .vge_ip_iu _ i
  | Uns p n => exact .vge_ip_uns _ p n (.pge_top _)
  | Sgn p n => exact .vge_ip_sgn _ p n (.pge_top _)
  | L i => exact .vge_ip_l _ i
  | F f => exact .vge_ip_f _ f
  | FS f => exact .vge_ip_s _ f
  | Num p => exact .vge_ip_num _ p (.pge_top _)
  | Ptr p => exact .vge_ip_p _ p (.pge_top _)
  | Ifptr p => exact .vge_ip_ip _ p (.pge_top _)

/-- `ValueDomain.vge_refl`. -/
theorem vge_refl (x : aval) : vge x x := by
  cases x with
  | Vbot => exact .vge_bot _
  | I i => exact .vge_i i
  | IU i => exact .vge_iu i
  | Uns p n => exact .vge_uns_uns p n p n (Nat.le_refl _) (.pge_refl _)
  | Sgn p n => exact .vge_sgn_sgn p n p n (Nat.le_refl _) (.pge_refl _)
  | L i => exact .vge_l i
  | F f => exact .vge_f f
  | FS f => exact .vge_s f
  | Num p => exact .vge_num_num p p (.pge_refl _)
  | Ptr p => exact .vge_p_p p p (.pge_refl _)
  | Ifptr p => exact .vge_ip_ip p p (.pge_refl _)

/-- `ValueDomain.vge_trans`. -/
theorem vge_trans {x y z : aval} (hxy : vge x y) (hyz : vge y z) : vge x z := by
  cases hyz <;> cases hxy
  all_goals first | constructor | assumption
  all_goals first
    | assumption
    | omega
    | exact pge_trans (by assumption) (by assumption)
    | exact is_uns_mon (by assumption) (by omega)
    | exact is_sgn_mon (by assumption) (by omega)
    | exact is_uns_sgn (by assumption) (by omega)

/-- `ValueDomain.vmatch_ge`. -/
theorem vmatch_ge {bc : block_classification} {v : Val} {x y : aval}
    (hxy : vge x y) (hv : vmatch bc v y) : vmatch bc v x := by
  cases hxy <;> cases hv
  all_goals first | constructor | assumption
  all_goals first
    | assumption
    | omega
    | exact is_uns_mon (by assumption) (by omega)
    | exact is_sgn_mon (by assumption) (by omega)
    | exact is_uns_sgn (by assumption) (by omega)
    | exact pmatch_ge (by assumption) (by assumption)

/-- `ValueDomain.uns1`, the join-oriented unsigned smart constructor that
    deliberately never returns `IU 0`. -/
def uns1 (p : aptr) (n : Nat) : aval :=
  if n ≤ 1 then .Uns p 1
  else if n ≤ 7 then .Uns p 7
  else if n ≤ 8 then .Uns p 8
  else if n ≤ 15 then .Uns p 15
  else if n ≤ 16 then .Uns p 16
  else .Num p

/-- `ValueDomain.vlub_int`. -/
def vlub_int (cstr : Int32 → aval) (i₁ i₂ : Int32) : aval :=
  if I32.eq i₁ i₂ then cstr i₁
  else if I32.lt i₁ I32.zero || I32.lt i₂ I32.zero then
    sgn .Pbot (max (ssize i₁) (ssize i₂))
  else
    uns1 .Pbot (max (usize i₁) (usize i₂))

/-- `ValueDomain.vlub`. -/
def vlub [CompilerOptions] : aval → aval → aval
  | .Vbot, w => w
  | v, .Vbot => v
  | .I i₁, .I i₂ => vlub_int .I i₁ i₂
  | .I i₁, .IU i₂ | .IU i₁, .I i₂ | .IU i₁, .IU i₂ => vlub_int .IU i₁ i₂
  | .I i, .Uns p n | .IU i, .Uns p n | .Uns p n, .I i | .Uns p n, .IU i =>
      if I32.lt i I32.zero then sgn p (max (ssize i) (n + 1))
      else uns1 p (max (usize i) n)
  | .I i, .Sgn p n | .IU i, .Sgn p n | .Sgn p n, .I i | .Sgn p n, .IU i =>
      sgn p (max (ssize i) n)
  | .I _, .L _ | .I _, .F _ | .I _, .FS _
  | .IU _, .L _ | .IU _, .F _ | .IU _, .FS _
  | .L _, .I _ | .F _, .I _ | .FS _, .I _
  | .L _, .IU _ | .F _, .IU _ | .FS _, .IU _ => ntop
  | .I _, .Num p | .IU _, .Num p | .Num p, .I _ | .Num p, .IU _ => .Num p
  | .I i, .Ptr p | .I i, .Ifptr p | .IU i, .Ptr p | .IU i, .Ifptr p
  | .Ptr p, .I i | .Ifptr p, .I i | .Ptr p, .IU i | .Ifptr p, .IU i =>
      .Ifptr (plub p (int_provenance i))
  | .Uns p₁ n₁, .Uns p₂ n₂ => .Uns (plub p₁ p₂) (max n₁ n₂)
  | .Uns p₁ n₁, .Sgn p₂ n₂ => sgn (plub p₁ p₂) (max (n₁ + 1) n₂)
  | .Sgn p₁ n₁, .Uns p₂ n₂ => sgn (plub p₁ p₂) (max n₁ (n₂ + 1))
  | .Sgn p₁ n₁, .Sgn p₂ n₂ => sgn (plub p₁ p₂) (max n₁ n₂)
  | .Uns p₁ _, .Num p₂ | .Sgn p₁ _, .Num p₂
  | .Num p₁, .Uns p₂ _ | .Num p₁, .Sgn p₂ _ => .Num (plub p₁ p₂)
  | .Uns p₁ _, .Ptr p₂ | .Uns p₁ _, .Ifptr p₂
  | .Sgn p₁ _, .Ptr p₂ | .Sgn p₁ _, .Ifptr p₂
  | .Ptr p₁, .Uns p₂ _ | .Ifptr p₁, .Uns p₂ _
  | .Ptr p₁, .Sgn p₂ _ | .Ifptr p₁, .Sgn p₂ _ => .Ifptr (plub p₁ p₂)
  | .Uns p _, .L _ | .Uns p _, .F _ | .Uns p _, .FS _
  | .Sgn p _, .L _ | .Sgn p _, .F _ | .Sgn p _, .FS _
  | .L _, .Uns p _ | .F _, .Uns p _ | .FS _, .Uns p _
  | .L _, .Sgn p _ | .F _, .Sgn p _ | .FS _, .Sgn p _ => .Num p
  | v@(.L i₁), .L i₂ => if I64.eq i₁ i₂ then v else ntop
  | .L _, .Num p | .Num p, .L _ => .Num p
  | .L i, .Ptr p | .L i, .Ifptr p | .Ptr p, .L i | .Ifptr p, .L i =>
      .Ifptr (plub p (long_provenance i))
  | .L _, .F _ | .L _, .FS _ | .F _, .L _ | .FS _, .L _ => ntop
  | v@(.F f₁), .F f₂ => if f₁ = f₂ then v else ntop
  | .F _, .Num p | .Num p, .F _ => .Num p
  | .F _, .Ptr p | .F _, .Ifptr p | .Ptr p, .F _ | .Ifptr p, .F _ => .Ifptr p
  | .F _, .FS _ | .FS _, .F _ => ntop
  | v@(.FS f₁), .FS f₂ => if f₁ = f₂ then v else ntop
  | .FS _, .Num p | .Num p, .FS _ => .Num p
  | .FS _, .Ptr p | .FS _, .Ifptr p | .Ptr p, .FS _ | .Ifptr p, .FS _ => .Ifptr p
  | .Num p₁, .Num p₂ => .Num (plub p₁ p₂)
  | .Num p₁, .Ptr p₂ | .Num p₁, .Ifptr p₂
  | .Ptr p₁, .Num p₂ | .Ifptr p₁, .Num p₂ => .Ifptr (plub p₁ p₂)
  | .Ptr p₁, .Ptr p₂ => .Ptr (plub p₁ p₂)
  | .Ptr p₁, .Ifptr p₂ | .Ifptr p₁, .Ptr p₂ | .Ifptr p₁, .Ifptr p₂ =>
      .Ifptr (plub p₁ p₂)

private theorem vlub_int_comm (cstr : Int32 → aval) (i j : Int32) :
    vlub_int cstr i j = vlub_int cstr j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · have hji : j ≠ i := fun h => hij h.symm
    simp only [vlub_int, I32.eq_false i j hij, I32.eq_false j i hji, Bool.false_eq_true,
      if_false, Bool.or_comm, Nat.max_comm]

/-- `ValueDomain.vlub_comm`. -/
theorem vlub_comm [CompilerOptions] (v w : aval) : vlub v w = vlub w v := by
  cases v <;> cases w <;>
    simp only [vlub, vlub_int_comm, plub_comm, Nat.max_comm, I64.eq_sym, eq_comm]
  all_goals split <;> simp_all
  exact I64.same_if_eq _ _ (by assumption)

/-- `ValueDomain.vge_uns_uns'`. -/
theorem vge_uns_uns' (p : aptr) (n : Nat) : vge (uns1 p n) (.Uns p n) := by
  by_cases h₁ : n ≤ 1
  · simp only [uns1, if_pos h₁]
    exact .vge_uns_uns p 1 p n h₁ (.pge_refl _)
  · by_cases h₇ : n ≤ 7
    · simp only [uns1, if_neg h₁, if_pos h₇]
      exact .vge_uns_uns p 7 p n h₇ (.pge_refl _)
    · by_cases h₈ : n ≤ 8
      · simp only [uns1, if_neg h₁, if_neg h₇, if_pos h₈]
        exact .vge_uns_uns p 8 p n h₈ (.pge_refl _)
      · by_cases h₁₅ : n ≤ 15
        · simp only [uns1, if_neg h₁, if_neg h₇, if_neg h₈, if_pos h₁₅]
          exact .vge_uns_uns p 15 p n h₁₅ (.pge_refl _)
        · by_cases h₁₆ : n ≤ 16
          · simp only [uns1, if_neg h₁, if_neg h₇, if_neg h₈, if_neg h₁₅,
              if_pos h₁₆]
            exact .vge_uns_uns p 16 p n h₁₆ (.pge_refl _)
          · simp only [uns1, if_neg h₁, if_neg h₇, if_neg h₈, if_neg h₁₅,
              if_neg h₁₆]
            exact .vge_num_uns p p n (.pge_refl _)

/-- `ValueDomain.vge_uns_i'`. -/
theorem vge_uns_i' (p : aptr) (n : Nat) (i : Int32) (hi : is_uns n i) :
    vge (uns1 p n) (.I i) :=
  vge_trans (vge_uns_uns' p n) (.vge_uns_i p n i hi)

/-- `ValueDomain.vge_uns_iu'`. -/
theorem vge_uns_iu' (p : aptr) (n : Nat) (i : Int32) (hi : is_uns n i) :
    vge (uns1 p n) (.IU i) :=
  vge_trans (vge_uns_uns' p n) (.vge_uns_iu p n i hi)

/-- `ValueDomain.vge_sgn_sgn'`. -/
theorem vge_sgn_sgn' (p : aptr) (n : Nat) : vge (sgn p n) (.Sgn p n) := by
  by_cases h₈ : n ≤ 8
  · simp only [sgn, if_pos h₈]
    exact .vge_sgn_sgn p 8 p n h₈ (.pge_refl _)
  · by_cases h₁₆ : n ≤ 16
    · simp only [sgn, if_neg h₈, if_pos h₁₆]
      exact .vge_sgn_sgn p 16 p n h₁₆ (.pge_refl _)
    · simp only [sgn, if_neg h₈, if_neg h₁₆]
      exact .vge_num_sgn p p n (.pge_refl _)

/-- `ValueDomain.vge_sgn_i'`. -/
theorem vge_sgn_i' (p : aptr) (n : Nat) (i : Int32) (hn : 0 < n)
    (hi : is_sgn n i) : vge (sgn p n) (.I i) :=
  vge_trans (vge_sgn_sgn' p n) (.vge_sgn_i p n i hn hi)

/-- `ValueDomain.vge_sgn_iu'`. -/
theorem vge_sgn_iu' (p : aptr) (n : Nat) (i : Int32) (hn : 0 < n)
    (hi : is_sgn n i) : vge (sgn p n) (.IU i) :=
  vge_trans (vge_sgn_sgn' p n) (.vge_sgn_iu p n i hn hi)

private theorem vge_vlub_int_i (i j : Int32) : vge (vlub_int .I i j) (.I i) := by
  by_cases heq : I32.eq i j = true
  · have hij : i = j := I32.same_if_eq i j heq
    simp only [vlub_int, heq, if_true]
    exact .vge_i i
  · simp only [vlub_int, if_neg heq]
    cases hneg : I32.lt i I32.zero || I32.lt j I32.zero
    · simp only [Bool.false_eq_true, if_false]
      exact vge_uns_i' .Pbot (max (usize i) (usize j)) i
        (is_uns_mon (is_uns_usize i) (Nat.le_max_left _ _))
    · simp only [if_true]
      exact vge_sgn_i' .Pbot (max (ssize i) (ssize j)) i
        (Nat.lt_of_lt_of_le (ssize_pos i) (Nat.le_max_left _ _))
        (is_sgn_mon (is_sgn_ssize i) (Nat.le_max_left _ _))

private theorem vge_vlub_int_iu (i j : Int32) : vge (vlub_int .IU i j) (.IU i) := by
  by_cases heq : I32.eq i j = true
  · have hij : i = j := I32.same_if_eq i j heq
    simp only [vlub_int, heq, if_true]
    exact .vge_iu i
  · simp only [vlub_int, if_neg heq]
    cases hneg : I32.lt i I32.zero || I32.lt j I32.zero
    · simp only [Bool.false_eq_true, if_false]
      exact vge_uns_iu' .Pbot (max (usize i) (usize j)) i
        (is_uns_mon (is_uns_usize i) (Nat.le_max_left _ _))
    · simp only [if_true]
      exact vge_sgn_iu' .Pbot (max (ssize i) (ssize j)) i
        (Nat.lt_of_lt_of_le (ssize_pos i) (Nat.le_max_left _ _))
        (is_sgn_mon (is_sgn_ssize i) (Nat.le_max_left _ _))

private theorem vge_vlub_int_uns_i (i : Int32) (p : aptr) (n : Nat) :
    vge (if I32.lt i I32.zero then sgn p (max (ssize i) (n + 1))
      else uns1 p (max (usize i) n)) (.I i) := by
  cases hneg : I32.lt i I32.zero
  · simp only [Bool.false_eq_true, if_false]
    exact vge_uns_i' p (max (usize i) n) i
      (is_uns_mon (is_uns_usize i) (Nat.le_max_left _ _))
  · simp only [if_true]
    exact vge_sgn_i' p (max (ssize i) (n + 1)) i
      (Nat.lt_of_lt_of_le (ssize_pos i) (Nat.le_max_left _ _))
      (is_sgn_mon (is_sgn_ssize i) (Nat.le_max_left _ _))

private theorem vge_vlub_int_uns_iu (i : Int32) (p : aptr) (n : Nat) :
    vge (if I32.lt i I32.zero then sgn p (max (ssize i) (n + 1))
      else uns1 p (max (usize i) n)) (.IU i) := by
  cases hneg : I32.lt i I32.zero
  · simp only [Bool.false_eq_true, if_false]
    exact vge_uns_iu' p (max (usize i) n) i
      (is_uns_mon (is_uns_usize i) (Nat.le_max_left _ _))
  · simp only [if_true]
    exact vge_sgn_iu' p (max (ssize i) (n + 1)) i
      (Nat.lt_of_lt_of_le (ssize_pos i) (Nat.le_max_left _ _))
      (is_sgn_mon (is_sgn_ssize i) (Nat.le_max_left _ _))

private theorem vge_vlub_int_iu_i (i j : Int32) : vge (vlub_int .IU i j) (.I i) :=
  vge_trans (vge_vlub_int_iu i j) (.vge_iu_i i)

private theorem vge_sgn_max_i (i : Int32) (p : aptr) (n : Nat) :
    vge (sgn p (max (ssize i) n)) (.I i) :=
  vge_sgn_i' p (max (ssize i) n) i
    (Nat.lt_of_lt_of_le (ssize_pos i) (Nat.le_max_left _ _))
    (is_sgn_mon (is_sgn_ssize i) (Nat.le_max_left _ _))

private theorem vge_sgn_max_iu (i : Int32) (p : aptr) (n : Nat) :
    vge (sgn p (max (ssize i) n)) (.IU i) :=
  vge_sgn_iu' p (max (ssize i) n) i
    (Nat.lt_of_lt_of_le (ssize_pos i) (Nat.le_max_left _ _))
    (is_sgn_mon (is_sgn_ssize i) (Nat.le_max_left _ _))

private theorem vge_vlub_uns_int (i : Int32) (p : aptr) (n : Nat) :
    vge (if I32.lt i I32.zero then sgn p (max (ssize i) (n + 1))
      else uns1 p (max (usize i) n)) (.Uns p n) := by
  cases hneg : I32.lt i I32.zero
  · simp only [Bool.false_eq_true, if_false]
    exact vge_trans (vge_uns_uns' p (max (usize i) n))
      (.vge_uns_uns p (max (usize i) n) p n (Nat.le_max_right _ _) (.pge_refl _))
  · simp only [if_true]
    exact vge_trans (vge_sgn_sgn' p (max (ssize i) (n + 1)))
      (.vge_sgn_uns p (max (ssize i) (n + 1)) p n (by omega) (.pge_refl _))

private theorem vge_sgn_max_sgn (p : aptr) (m n : Nat) :
    vge (sgn p (max m n)) (.Sgn p n) :=
  vge_trans (vge_sgn_sgn' p (max m n))
    (.vge_sgn_sgn p (max m n) p n (Nat.le_max_right _ _) (.pge_refl _))

private theorem vge_vlub_uns_sgn (p₁ : aptr) (n₁ : Nat) (p₂ : aptr) (n₂ : Nat) :
    vge (sgn (plub p₁ p₂) (max (n₁ + 1) n₂)) (.Uns p₁ n₁) :=
  vge_trans (vge_sgn_sgn' (plub p₁ p₂) (max (n₁ + 1) n₂))
    (.vge_sgn_uns (plub p₁ p₂) (max (n₁ + 1) n₂) p₁ n₁
      (by omega) (pge_lub_l _ _))

private theorem vge_vlub_sgn_uns (p₁ : aptr) (n₁ : Nat) (p₂ : aptr) (n₂ : Nat) :
    vge (sgn (plub p₁ p₂) (max n₁ (n₂ + 1))) (.Sgn p₁ n₁) :=
  vge_trans (vge_sgn_sgn' (plub p₁ p₂) (max n₁ (n₂ + 1)))
    (.vge_sgn_sgn (plub p₁ p₂) (max n₁ (n₂ + 1)) p₁ n₁
      (Nat.le_max_left _ _) (pge_lub_l _ _))

private theorem vge_vlub_sgn_sgn (p₁ : aptr) (n₁ : Nat) (p₂ : aptr) (n₂ : Nat) :
    vge (sgn (plub p₁ p₂) (max n₁ n₂)) (.Sgn p₁ n₁) :=
  vge_trans (vge_sgn_sgn' (plub p₁ p₂) (max n₁ n₂))
    (.vge_sgn_sgn (plub p₁ p₂) (max n₁ n₂) p₁ n₁
      (Nat.le_max_left _ _) (pge_lub_l _ _))

private theorem vge_vlub_long (i j : Int64) :
    vge (if I64.eq i j then .L i else ntop) (.L i) := by
  cases h : I64.eq i j
  · simp only [Bool.false_eq_true, if_false]
    exact .vge_num_l .Pbot i
  · simp only [if_true]
    exact .vge_l i

private theorem vge_vlub_float (f g : Float) :
    vge (if f = g then .F f else ntop) (.F f) := by
  by_cases h : f = g
  · subst g
    simp only [if_true]
    exact .vge_f f
  · simp only [if_neg h]
    exact .vge_num_f .Pbot f

private theorem vge_vlub_single (f g : Float32') :
    vge (if f = g then .FS f else ntop) (.FS f) := by
  by_cases h : f = g
  · subst g
    simp only [if_true]
    exact .vge_s f
  · simp only [if_neg h]
    exact .vge_num_s .Pbot f

/-- `ValueDomain.vge_lub_l`. -/
theorem vge_lub_l [CompilerOptions] (x y : aval) : vge (vlub x y) x := by
  cases x <;> cases y <;> simp only [vlub]
  all_goals first
    | exact vge_vlub_int_i _ _
    | exact vge_vlub_int_iu _ _
    | exact vge_vlub_int_iu_i _ _
    | exact vge_vlub_int_uns_i _ _ _
    | exact vge_vlub_int_uns_iu _ _ _
    | exact vge_sgn_max_i _ _ _
    | exact vge_sgn_max_iu _ _ _
    | exact vge_vlub_uns_int _ _ _
    | exact vge_sgn_max_sgn _ _ _
    | exact vge_vlub_uns_sgn _ _ _ _
    | exact vge_vlub_sgn_uns _ _ _ _
    | exact vge_vlub_sgn_sgn _ _ _ _
    | exact vge_vlub_long _ _
    | exact vge_vlub_float _ _
    | exact vge_vlub_single _ _
    | (try constructor)
  all_goals first
    | assumption
    | exact Nat.le_refl _
    | exact Nat.le_max_left _ _
    | exact pge_lub_l _ _
    | exact pge.pge_refl _

/-- `ValueDomain.vge_lub_r`. -/
theorem vge_lub_r [CompilerOptions] (x y : aval) : vge (vlub x y) y := by
  rw [vlub_comm]
  exact vge_lub_l y x

/-- `ValueDomain.vmatch_lub_l`. -/
theorem vmatch_lub_l [CompilerOptions] {bc : block_classification} {v : Val}
    {x : aval} (y : aval) (h : vmatch bc v x) : vmatch bc v (vlub x y) :=
  vmatch_ge (vge_lub_l x y) h

/-- `ValueDomain.vmatch_lub_r`. -/
theorem vmatch_lub_r [CompilerOptions] {bc : block_classification} {v : Val}
    (x : aval) {y : aval} (h : vmatch bc v y) : vmatch bc v (vlub x y) :=
  vmatch_ge (vge_lub_r x y) h

/-! ## Extracting and joining pointer provenance -/

/-- `ValueDomain.aptr_of_aval`. -/
def aptr_of_aval [CompilerOptions] : aval → aptr
  | .Ptr p | .Ifptr p => p
  | .Num p | .Uns p _ | .Sgn p _ => if va_strict () then .Pbot else p
  | .I i => int_provenance i
  | .L i => long_provenance i
  | _ => .Pbot

/-- `ValueDomain.match_aptr_of_aval`. -/
theorem match_aptr_of_aval [CompilerOptions] {bc : block_classification}
    {b : Block} {ofs : Ptrofs} {av : aval}
    (h : vmatch bc (.Vptr b ofs) av) : pmatch bc b ofs (aptr_of_aval av) := by
  cases h <;> assumption

/-- `ValueDomain.vplub`. -/
def vplub (v : aval) (p : aptr) : aptr :=
  match v with
  | .Ptr q | .Ifptr q => plub q p
  | _ => p

/-- `ValueDomain.vmatch_vplub_l`. -/
theorem vmatch_vplub_l {bc : block_classification} {v : Val} {x : aval}
    (p : aptr) (h : vmatch bc v x) : vmatch bc v (.Ifptr (vplub x p)) := by
  apply vmatch_ifptr
  intro b ofs hv
  subst v
  cases h with
  | vmatch_ptr _ _ q hq => exact pmatch_ge (pge_lub_l q p) hq
  | vmatch_ifptr_p _ _ q hq => exact pmatch_ge (pge_lub_l q p) hq

/-- `ValueDomain.pmatch_vplub`. -/
theorem pmatch_vplub {bc : block_classification} {b : Block} {ofs : Ptrofs}
    (x : aval) {p : aptr} (h : pmatch bc b ofs p) : pmatch bc b ofs (vplub x p) := by
  cases x <;> simp only [vplub]
  all_goals first | exact h | exact pmatch_ge (pge_lub_r _ _) h

/-- `ValueDomain.vmatch_vplub_r`. -/
theorem vmatch_vplub_r {bc : block_classification} {v : Val} (x : aval) {p : aptr}
    (h : vmatch bc v (.Ifptr p)) : vmatch bc v (.Ifptr (vplub x p)) := by
  apply vmatch_ifptr
  intro b ofs hv
  subst v
  cases h with
  | vmatch_ifptr_p _ _ _ hp => exact pmatch_vplub x hp

/-- `ValueDomain.vpincl`. -/
def vpincl : aval → aptr → Bool
  | .Ptr q, p | .Ifptr q, p | .Num q, p | .Uns q _, p | .Sgn q _, p => pincl q p
  | _, _ => true

/-- `ValueDomain.vpincl_ge`. -/
theorem vpincl_ge {x : aval} {p : aptr} (h : vpincl x p = true) :
    vge (.Ifptr p) x := by
  cases x <;> simp only [vpincl] at h
  all_goals first | constructor | exact pincl_ge h
  all_goals exact pincl_ge h

/-- `ValueDomain.vpincl_sound`. -/
theorem vpincl_sound {bc : block_classification} {v : Val} {x : aval} {p : aptr}
    (hi : vpincl x p = true) (hv : vmatch bc v x) : vmatch bc v (.Ifptr p) :=
  vmatch_ge (vpincl_ge hi) hv

/-! ## Executable inclusion -/

/-- `ValueDomain.vincl`. -/
def vincl : aval → aval → Bool
  | .Vbot, _ => true
  | .I i, .I j | .I i, .IU j | .IU i, .IU j => decide (i = j)
  | .I i, .Uns _ n | .IU i, .Uns _ n => decide (I32.zero_ext n i = i)
  | .I i, .Sgn _ n | .IU i, .Sgn _ n => decide (I32.sign_ext n i = i) && decide (0 < n)
  | .Uns p n, .Uns q m => decide (n ≤ m) && pincl p q
  | .Uns p n, .Sgn q m => decide (n < m) && pincl p q
  | .Sgn p n, .Sgn q m => decide (n ≤ m) && pincl p q
  | .L i, .L j => decide (i = j)
  | .F i, .F j => decide (i = j)
  | .FS i, .FS j => decide (i = j)
  | .I _, .Num _ | .IU _, .Num _ | .L _, .Num _ | .F _, .Num _ | .FS _, .Num _
  | .I _, .Ifptr _ | .IU _, .Ifptr _ | .L _, .Ifptr _ | .F _, .Ifptr _ | .FS _, .Ifptr _ => true
  | .Uns p _, .Num q | .Sgn p _, .Num q | .Num p, .Num q => pincl p q
  | .Ptr p, .Ptr q => pincl p q
  | .Ptr p, .Ifptr q | .Ifptr p, .Ifptr q | .Num p, .Ifptr q
  | .Uns p _, .Ifptr q | .Sgn p _, .Ifptr q => pincl p q
  | _, _ => false

/-- `ValueDomain.vincl_ge`. -/
theorem vincl_ge {v w : aval} (h : vincl v w = true) : vge w v := by
  cases v <;> cases w <;> simp only [vincl] at h
  all_goals try contradiction
  all_goals try simp_all
  all_goals try constructor
  all_goals try simp_all
  all_goals first
    | exact pincl_ge h.2
    | exact (is_sgn_sign_ext _ _ h.2).2 h.1
    | exact pincl_ge (by assumption)
    | exact (is_uns_zero_ext _ _).2 (by assumption)
    | exact (is_sgn_sign_ext _ _ (by omega)).2 (by assumption)
    | assumption

/-- `ValueDomain.ge_vincl`. -/
theorem ge_vincl {v w : aval} (h : vge v w) : vincl w v = true := by
  cases h <;> simp only [vincl]
  all_goals first
    | rfl
    | simp_all [ge_pincl, is_uns_zero_ext, is_sgn_sign_ext]

/-! ## Loading symbolic constants -/

/-- `ValueDomain.genv_match`. -/
def genv_match (bc : block_classification) (ge : RTL.genv) : Prop :=
  (∀ id b, Genv.find_symbol ge id = some b ↔ bc b = .BCglob id) ∧
  (∀ b, Pos.lt b ge.genv_next → bc b ≠ .BCinvalid ∧ bc b ≠ .BCstack)

/-- `ValueDomain.symbol_address_sound`. -/
theorem symbol_address_sound {bc : block_classification} {ge : RTL.genv}
    {id : Ident} {ofs : Ptrofs} (hge : genv_match bc ge) :
    vmatch bc (Genv.symbol_address ge id ofs) (.Ptr (.Gl id ofs)) := by
  unfold Genv.symbol_address
  cases hs : Genv.find_symbol ge id with
  | none => exact .vmatch_ptr_undef _
  | some b =>
      exact .vmatch_ptr b ofs (.Gl id ofs) (.pmatch_gl id ((hge.1 id b).1 hs))

/-- `ValueDomain.vmatch_ptr_gl`. -/
theorem vmatch_ptr_gl {bc : block_classification} {ge : RTL.genv} {v : Val}
    {id : Ident} {ofs : Ptrofs} (hge : genv_match bc ge)
    (hv : vmatch bc v (.Ptr (.Gl id ofs))) :
    Val.lessdef v (Genv.symbol_address ge id ofs) := by
  cases hv with
  | vmatch_ptr b _ _ hp =>
      cases hp with
      | pmatch_gl _ hb =>
          have hs : Genv.find_symbol ge id = some b := (hge.1 id b).2 hb
          simp only [Genv.symbol_address, hs]
          exact .lessdef_refl _
  | vmatch_ptr_undef => exact .lessdef_undef _

/-- `ValueDomain.vmatch_ptr_stk`. -/
theorem vmatch_ptr_stk {bc : block_classification} {v : Val} {ofs : Ptrofs}
    {sp : Block} (hv : vmatch bc v (.Ptr (.Stk ofs))) (hsp : bc sp = .BCstack) :
    Val.lessdef v (.Vptr sp ofs) := by
  cases hv with
  | vmatch_ptr b _ _ hp =>
      cases hp with
      | pmatch_stk hb =>
          have heq : b = sp := bc.bc_stack b sp hb hsp
          subst b
          exact .lessdef_refl _
  | vmatch_ptr_undef => exact .lessdef_undef _

/-! ## Generic constant-propagating operations -/

/-- `ValueDomain.unop_int`. -/
def unop_int (sem : Int32 → Int32) : aval → aval
  | .I n => .I (sem n)
  | .IU n => .IU (sem n)
  | x => ntop1 x

/-- `ValueDomain.unop_int_sound`. -/
theorem unop_int_sound {bc : block_classification} (sem : Int32 → Int32)
    {v : Val} {x : aval} (h : vmatch bc v x) :
    vmatch bc (match v with | .Vint i => .Vint (sem i) | _ => .Vundef)
      (unop_int sem x) := by
  cases h <;> simp only [unop_int, ntop1, provenance]
  all_goals constructor

/-- `ValueDomain.binop_int`. -/
def binop_int (sem : Int32 → Int32 → Int32) : aval → aval → aval
  | .I n, .I m => .I (sem n m)
  | .I n, .IU m | .IU n, .I m | .IU n, .IU m => .IU (sem n m)
  | x, y => ntop2 x y

/-- `ValueDomain.binop_int_sound`. -/
theorem binop_int_sound {bc : block_classification} (sem : Int32 → Int32 → Int32)
    {v w : Val} {x y : aval} (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (match v, w with
      | .Vint i, .Vint j => .Vint (sem i j)
      | _, _ => .Vundef) (binop_int sem x y) := by
  cases hx <;> cases hy <;> simp only [binop_int, ntop2, provenance, plub]
  all_goals constructor

/-- `ValueDomain.unop_long`. -/
def unop_long (sem : Int64 → Int64) : aval → aval
  | .L n => .L (sem n)
  | x => ntop1 x

/-- `ValueDomain.unop_long_sound`. -/
theorem unop_long_sound {bc : block_classification} (sem : Int64 → Int64)
    {v : Val} {x : aval} (h : vmatch bc v x) :
    vmatch bc (match v with | .Vlong i => .Vlong (sem i) | _ => .Vundef)
      (unop_long sem x) := by
  cases h <;> simp only [unop_long, ntop1, provenance]
  all_goals constructor

/-- `ValueDomain.binop_long`. -/
def binop_long (sem : Int64 → Int64 → Int64) : aval → aval → aval
  | .L n, .L m => .L (sem n m)
  | x, y => ntop2 x y

/-- `ValueDomain.binop_long_sound`. -/
theorem binop_long_sound {bc : block_classification} (sem : Int64 → Int64 → Int64)
    {v w : Val} {x y : aval} (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (match v, w with
      | .Vlong i, .Vlong j => .Vlong (sem i j)
      | _, _ => .Vundef) (binop_long sem x y) := by
  cases hx <;> cases hy <;> simp only [binop_long, ntop2, provenance, plub]
  all_goals constructor

/-- `ValueDomain.unop_float`. -/
def unop_float (sem : Float → Float) : aval → aval
  | .F n => .F (sem n)
  | x => ntop1 x

/-- `ValueDomain.unop_float_sound`. -/
theorem unop_float_sound {bc : block_classification} (sem : Float → Float)
    {v : Val} {x : aval} (h : vmatch bc v x) :
    vmatch bc (match v with | .Vfloat i => .Vfloat (sem i) | _ => .Vundef)
      (unop_float sem x) := by
  cases h <;> simp only [unop_float, ntop1, provenance]
  all_goals constructor

/-- `ValueDomain.binop_float`. -/
def binop_float (sem : Float → Float → Float) : aval → aval → aval
  | .F n, .F m => .F (sem n m)
  | x, y => ntop2 x y

/-- `ValueDomain.binop_float_sound`. -/
theorem binop_float_sound {bc : block_classification} (sem : Float → Float → Float)
    {v w : Val} {x y : aval} (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (match v, w with
      | .Vfloat i, .Vfloat j => .Vfloat (sem i j)
      | _, _ => .Vundef) (binop_float sem x y) := by
  cases hx <;> cases hy <;> simp only [binop_float, ntop2, provenance, plub]
  all_goals constructor

/-- `ValueDomain.unop_single`. -/
def unop_single (sem : Float32' → Float32') : aval → aval
  | .FS n => .FS (sem n)
  | x => ntop1 x

/-- `ValueDomain.unop_single_sound`. -/
theorem unop_single_sound {bc : block_classification} (sem : Float32' → Float32')
    {v : Val} {x : aval} (h : vmatch bc v x) :
    vmatch bc (match v with | .Vsingle i => .Vsingle (sem i) | _ => .Vundef)
      (unop_single sem x) := by
  cases h <;> simp only [unop_single, ntop1, provenance]
  all_goals constructor

/-- `ValueDomain.binop_single`. -/
def binop_single (sem : Float32' → Float32' → Float32') : aval → aval → aval
  | .FS n, .FS m => .FS (sem n m)
  | x, y => ntop2 x y

/-- `ValueDomain.binop_single_sound`. -/
theorem binop_single_sound {bc : block_classification}
    (sem : Float32' → Float32' → Float32') {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (match v, w with
      | .Vsingle i, .Vsingle j => .Vsingle (sem i j)
      | _, _ => .Vundef) (binop_single sem x y) := by
  cases hx <;> cases hy <;> simp only [binop_single, ntop2, provenance, plub]
  all_goals constructor

/-! ## Logical shifts -/

/-- `ValueDomain.shl`, with natural shift-count arithmetic. -/
def shl : aval → aval → aval
  | v, .I amount =>
      if I32.ltu amount I32.iwordsize then
        match v with
        | .I i => .I (I32.shl i amount)
        | .IU i => .IU (I32.shl i amount)
        | .Uns p n => uns p (n + amount.toNat)
        | .Sgn p n => sgn p (n + amount.toNat)
        | _ => ntop1 v
      else ntop1 v
  | v, _ => ntop1 v

private theorem shl_default_sound {bc : block_classification} {v w : Val} {x : aval}
    (hx : vmatch bc v x) : vmatch bc (Val.shl v w) (ntop1 x) := by
  cases hx <;> cases w <;> simp only [Val.shl, ntop1, provenance]
  all_goals first | constructor | (split <;> constructor)

private theorem is_uns_shl {i amount : Int32} {n : Nat} (hi : is_uns n i) :
    is_uns (n + amount.toNat) (I32.shl i amount) := by
  intro m hm hnm
  rw [I32.bits_shl i amount m hm]
  by_cases hma : m < amount.toNat
  · rw [if_pos hma]
  · rw [if_neg hma]
    exact hi (m - amount.toNat) (by omega) (by omega)

private theorem is_sgn_shl {i amount : Int32} {n : Nat}
    (hrange : amount.toNat < I32.wordsize) (hn : 0 < n) (hi : is_sgn n i) :
    is_sgn (n + amount.toNat) (I32.shl i amount) := by
  intro m hm hnm
  rw [I32.bits_shl i amount m hm,
    I32.bits_shl i amount (I32.wordsize - 1) (by simp [I32.wordsize])]
  have hma : ¬ m < amount.toNat := by omega
  have htopa : ¬ I32.wordsize - 1 < amount.toNat := by omega
  rw [if_neg hma, if_neg htopa]
  exact (hi (m - amount.toNat) (by omega) (by omega)).trans
    (hi (I32.wordsize - 1 - amount.toNat) (by omega) (by omega)).symm

/-- `ValueDomain.shl_sound`. -/
theorem shl_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.shl v w) (shl x y) := by
  cases hy with
  | vmatch_i amount =>
      cases hlt : I32.ltu amount I32.iwordsize
      · simpa [shl, Val.shl, hlt] using
          (shl_default_sound (w := .Vint amount) hx)
      · have hdefault := shl_default_sound (w := .Vint amount) hx
        have hrange := I32.ltu_iwordsize_inv amount hlt
        cases hx with
        | vmatch_i i =>
            simpa [shl, Val.shl, hlt] using
              (vmatch.vmatch_i (bc := bc) (I32.shl i amount))
        | vmatch_iu i =>
            simpa [shl, Val.shl, hlt] using
              (vmatch.vmatch_iu (bc := bc) (I32.shl i amount))
        | vmatch_Uns p i n hi =>
            simpa [shl, Val.shl, hlt] using
              (vmatch_uns (bc := bc) p _ _ (is_uns_shl hi))
        | vmatch_Sgn p i n hn hi =>
            simpa [shl, Val.shl, hlt] using
              (vmatch_sgn (bc := bc) p _ _ (is_sgn_shl hrange hn hi))
        | vmatch_iu_undef i =>
            simpa [shl, Val.shl, hlt] using
              (vmatch.vmatch_iu_undef (bc := bc) (I32.shl i amount))
        | vmatch_Uns_undef p n =>
            simpa [shl, Val.shl, hlt] using
              (vmatch_uns_undef (bc := bc) p (n + amount.toNat))
        | vmatch_Sgn_undef p n =>
            simpa [shl, Val.shl, hlt] using
              (vmatch_sgn_undef (bc := bc) p (n + amount.toNat))
        | vmatch_l | vmatch_f | vmatch_s | vmatch_num_undef | vmatch_num_i
        | vmatch_num_l | vmatch_num_f | vmatch_num_s | vmatch_ptr
        | vmatch_ptr_undef | vmatch_ifptr_undef | vmatch_ifptr_i
        | vmatch_ifptr_l | vmatch_ifptr_f | vmatch_ifptr_s | vmatch_ifptr_p =>
            simpa [shl, Val.shl, hlt] using hdefault
  | vmatch_iu | vmatch_iu_undef | vmatch_Uns | vmatch_Uns_undef
  | vmatch_Sgn | vmatch_Sgn_undef | vmatch_l | vmatch_f | vmatch_s
  | vmatch_num_undef | vmatch_num_i | vmatch_num_l | vmatch_num_f
  | vmatch_num_s | vmatch_ptr | vmatch_ptr_undef | vmatch_ifptr_undef
  | vmatch_ifptr_i | vmatch_ifptr_l | vmatch_ifptr_f | vmatch_ifptr_s
  | vmatch_ifptr_p => exact shl_default_sound hx

/-- `ValueDomain.shru`. -/
def shru : aval → aval → aval
  | v, .I amount =>
      if I32.ltu amount I32.iwordsize then
        match v with
        | .I i => .I (I32.shru i amount)
        | .IU i => .IU (I32.shru i amount)
        | .Uns p n => uns p (n - amount.toNat)
        | _ => uns (provenance v) (I32.wordsize - amount.toNat)
      else ntop1 v
  | v, _ => ntop1 v

private theorem shru_default_sound {bc : block_classification} {v w : Val} {x : aval}
    (hx : vmatch bc v x) : vmatch bc (Val.shru v w) (ntop1 x) := by
  cases hx <;> cases w <;> simp only [Val.shru, ntop1, provenance]
  all_goals first | constructor | (split <;> constructor)

private theorem is_uns_shru {i amount : Int32} {n : Nat} (hi : is_uns n i) :
    is_uns (n - amount.toNat) (I32.shru i amount) := by
  intro m hm hnm
  rw [I32.bits_shru i amount m hm]
  by_cases hma : m + amount.toNat < I32.wordsize
  · rw [if_pos hma]
    exact hi (m + amount.toNat) hma (by omega)
  · rw [if_neg hma]

private theorem is_uns_shru_word (i amount : Int32) :
    is_uns (I32.wordsize - amount.toNat) (I32.shru i amount) := by
  intro m hm hnm
  rw [I32.bits_shru i amount m hm, if_neg (by omega)]

private theorem shru_fallback_sound {bc : block_classification} {v : Val} {x : aval}
    (amount : Int32) (hx : vmatch bc v x) :
    vmatch bc (Val.shru v (.Vint amount))
      (uns (provenance x) (I32.wordsize - amount.toNat)) := by
  cases hx <;> simp only [Val.shru]
  all_goals try split
  all_goals first
    | exact vmatch_uns _ _ _ (is_uns_shru_word _ _)
    | exact vmatch_uns_undef _ _

/-- `ValueDomain.shru_sound`. -/
theorem shru_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.shru v w) (shru x y) := by
  cases hy with
  | vmatch_i amount =>
      cases hlt : I32.ltu amount I32.iwordsize
      · simpa [shru, Val.shru, hlt] using
          (shru_default_sound (w := .Vint amount) hx)
      · have hdefault := shru_fallback_sound amount hx
        cases hx with
        | vmatch_i i =>
            simpa [shru, Val.shru, hlt] using
              (vmatch.vmatch_i (bc := bc) (I32.shru i amount))
        | vmatch_iu i =>
            simpa [shru, Val.shru, hlt] using
              (vmatch.vmatch_iu (bc := bc) (I32.shru i amount))
        | vmatch_Uns p i n hi =>
            simpa [shru, Val.shru, hlt] using
              (vmatch_uns (bc := bc) p _ _ (is_uns_shru hi))
        | vmatch_iu_undef i =>
            simpa [shru, Val.shru, hlt] using
              (vmatch.vmatch_iu_undef (bc := bc) (I32.shru i amount))
        | vmatch_Uns_undef p n =>
            simpa [shru, Val.shru, hlt] using
              (vmatch_uns_undef (bc := bc) p (n - amount.toNat))
        | vmatch_Sgn | vmatch_Sgn_undef | vmatch_l | vmatch_f | vmatch_s
        | vmatch_num_undef | vmatch_num_i | vmatch_num_l | vmatch_num_f
        | vmatch_num_s | vmatch_ptr | vmatch_ptr_undef | vmatch_ifptr_undef
        | vmatch_ifptr_i | vmatch_ifptr_l | vmatch_ifptr_f | vmatch_ifptr_s
        | vmatch_ifptr_p => simpa [shru, Val.shru, hlt] using hdefault
  | vmatch_iu | vmatch_iu_undef | vmatch_Uns | vmatch_Uns_undef
  | vmatch_Sgn | vmatch_Sgn_undef | vmatch_l | vmatch_f | vmatch_s
  | vmatch_num_undef | vmatch_num_i | vmatch_num_l | vmatch_num_f
  | vmatch_num_s | vmatch_ptr | vmatch_ptr_undef | vmatch_ifptr_undef
  | vmatch_ifptr_i | vmatch_ifptr_l | vmatch_ifptr_f | vmatch_ifptr_s
  | vmatch_ifptr_p => exact shru_default_sound hx

/-- `ValueDomain.shr`. -/
def shr : aval → aval → aval
  | v, .I amount =>
      if I32.ltu amount I32.iwordsize then
        match v with
        | .I i => .I (I32.shr i amount)
        | .IU i => .IU (I32.shr i amount)
        | .Uns p n => sgn p (n + 1 - amount.toNat)
        | .Sgn p n => sgn p (n - amount.toNat)
        | _ => sgn (provenance v) (I32.wordsize - amount.toNat)
      else ntop1 v
  | v, _ => ntop1 v

private theorem shr_default_sound {bc : block_classification} {v w : Val} {x : aval}
    (hx : vmatch bc v x) : vmatch bc (Val.shr v w) (ntop1 x) := by
  cases hx <;> cases w <;> simp only [Val.shr, ntop1, provenance]
  all_goals first | constructor | (split <;> constructor)

private theorem shr_top_index (amount : Int32) :
    (if I32.wordsize - 1 + amount.toNat < I32.wordsize
      then I32.wordsize - 1 + amount.toNat else I32.wordsize - 1) =
      I32.wordsize - 1 := by
  split <;> omega

private theorem is_sgn_shr {i amount : Int32} {n : Nat} (hi : is_sgn n i) :
    is_sgn (n - amount.toNat) (I32.shr i amount) := by
  intro m hm hnm
  rw [I32.bits_shr i amount m hm,
    I32.bits_shr i amount (I32.wordsize - 1) (by simp [I32.wordsize]),
    shr_top_index]
  by_cases hma : m + amount.toNat < I32.wordsize
  · rw [if_pos hma]
    exact hi (m + amount.toNat) hma (by omega)
  · rw [if_neg hma]

private theorem is_sgn_shr_word (i amount : Int32) :
    is_sgn (I32.wordsize - amount.toNat) (I32.shr i amount) := by
  intro m hm hnm
  rw [I32.bits_shr i amount m hm,
    I32.bits_shr i amount (I32.wordsize - 1) (by simp [I32.wordsize]),
    shr_top_index]
  by_cases hma : m + amount.toNat < I32.wordsize
  · rw [if_pos hma]
    have : m + amount.toNat = I32.wordsize - 1 := by omega
    rw [this]
  · rw [if_neg hma]

private theorem shr_fallback_sound {bc : block_classification} {v : Val} {x : aval}
    (amount : Int32) (hx : vmatch bc v x) :
    vmatch bc (Val.shr v (.Vint amount))
      (sgn (provenance x) (I32.wordsize - amount.toNat)) := by
  cases hx <;> simp only [Val.shr]
  all_goals try split
  all_goals first
    | exact vmatch_sgn _ _ _ (is_sgn_shr_word _ _)
    | exact vmatch_sgn_undef _ _

/-- `ValueDomain.shr_sound`. -/
theorem shr_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.shr v w) (shr x y) := by
  cases hy with
  | vmatch_i amount =>
      cases hlt : I32.ltu amount I32.iwordsize
      · simpa [shr, Val.shr, hlt] using
          (shr_default_sound (w := .Vint amount) hx)
      · have hdefault := shr_fallback_sound amount hx
        cases hx with
        | vmatch_i i =>
            simpa [shr, Val.shr, hlt] using
              (vmatch.vmatch_i (bc := bc) (I32.shr i amount))
        | vmatch_iu i =>
            simpa [shr, Val.shr, hlt] using
              (vmatch.vmatch_iu (bc := bc) (I32.shr i amount))
        | vmatch_Uns p i n hi =>
            have hs : is_sgn (n + 1 - amount.toNat) (I32.shr i amount) :=
              is_sgn_shr (is_uns_sgn hi (Nat.lt_succ_self n))
            simpa [shr, Val.shr, hlt] using
              (vmatch_sgn (bc := bc) p _ _ hs)
        | vmatch_Sgn p i n _ hi =>
            simpa [shr, Val.shr, hlt] using
              (vmatch_sgn (bc := bc) p _ _ (is_sgn_shr hi))
        | vmatch_iu_undef i =>
            simpa [shr, Val.shr, hlt] using
              (vmatch.vmatch_iu_undef (bc := bc) (I32.shr i amount))
        | vmatch_Uns_undef p n =>
            simpa [shr, Val.shr, hlt] using
              (vmatch_sgn_undef (bc := bc) p (n + 1 - amount.toNat))
        | vmatch_Sgn_undef p n =>
            simpa [shr, Val.shr, hlt] using
              (vmatch_sgn_undef (bc := bc) p (n - amount.toNat))
        | vmatch_l | vmatch_f | vmatch_s | vmatch_num_undef | vmatch_num_i
        | vmatch_num_l | vmatch_num_f | vmatch_num_s | vmatch_ptr
        | vmatch_ptr_undef | vmatch_ifptr_undef | vmatch_ifptr_i
        | vmatch_ifptr_l | vmatch_ifptr_f | vmatch_ifptr_s | vmatch_ifptr_p =>
            simpa [shr, Val.shr, hlt] using hdefault
  | vmatch_iu | vmatch_iu_undef | vmatch_Uns | vmatch_Uns_undef
  | vmatch_Sgn | vmatch_Sgn_undef | vmatch_l | vmatch_f | vmatch_s
  | vmatch_num_undef | vmatch_num_i | vmatch_num_l | vmatch_num_f
  | vmatch_num_s | vmatch_ptr | vmatch_ptr_undef | vmatch_ifptr_undef
  | vmatch_ifptr_i | vmatch_ifptr_l | vmatch_ifptr_f | vmatch_ifptr_s
  | vmatch_ifptr_p => exact shr_default_sound hx

/-- `ValueDomain.and`. -/
def «and» : aval → aval → aval
  | .I i₁, .I i₂ => .I (I32.and i₁ i₂)
  | .I i₁, .IU i₂ | .IU i₁, .I i₂ | .IU i₁, .IU i₂ => .IU (I32.and i₁ i₂)
  | .I i, .Uns p n | .IU i, .Uns p n | .Uns p n, .I i | .Uns p n, .IU i =>
      uns p (min n (usize i))
  | .I i, x | .IU i, x => uns (provenance x) (usize i)
  | x, .I i | x, .IU i => uns (provenance x) (usize i)
  | .Uns p₁ n₁, .Uns p₂ n₂ => uns (plub p₁ p₂) (min n₁ n₂)
  | .Uns p n, w => uns (plub p (provenance w)) n
  | v, .Uns p n => uns (plub (provenance v) p) n
  | .Sgn p₁ n₁, .Sgn p₂ n₂ => sgn (plub p₁ p₂) (max n₁ n₂)
  | v, w => ntop2 v w

private theorem is_uns_and_left {i j : Int32} {n : Nat} (hi : is_uns n i) :
    is_uns n (I32.and i j) := by
  intro m hm hnm
  rw [I32.bits_and, hi m hm hnm]
  rfl

private theorem is_uns_and_right {i j : Int32} {n : Nat} (hj : is_uns n j) :
    is_uns n (I32.and i j) := by
  rw [I32.and_commut]
  exact is_uns_and_left hj

private theorem is_uns_and {i j : Int32} {n m : Nat}
    (hi : is_uns n i) (hj : is_uns m j) : is_uns (min n m) (I32.and i j) := by
  by_cases hnm : n ≤ m
  · rw [Nat.min_eq_left hnm]
    exact is_uns_and_left hi
  · rw [Nat.min_eq_right (Nat.le_of_not_ge hnm)]
    exact is_uns_and_right hj

private theorem is_uns_and_const_left (i j : Int32) {n : Nat} (hj : is_uns n j) :
    is_uns (min n (usize i)) (I32.and i j) := by
  rw [Nat.min_comm]
  exact is_uns_and (is_uns_usize i) hj

private theorem is_uns_and_const_right (i j : Int32) {n : Nat} (hi : is_uns n i) :
    is_uns (min n (usize j)) (I32.and i j) :=
  is_uns_and hi (is_uns_usize j)

private theorem is_sgn_and {i j : Int32} {n m : Nat}
    (hi : is_sgn n i) (hj : is_sgn m j) : is_sgn (max n m) (I32.and i j) := by
  intro k hk hmk
  rw [I32.bits_and, I32.bits_and,
    hi k hk (by omega), hi (I32.wordsize - 1) (by simp [I32.wordsize]) (by omega),
    hj k hk (by omega), hj (I32.wordsize - 1) (by simp [I32.wordsize]) (by omega)]

/-- `ValueDomain.and_sound`. -/
theorem and_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.and v w) («and» x y) := by
  cases hx <;> cases hy <;>
    simp only [Val.and, «and», ntop2, provenance, plub]
  all_goals first
    | exact vmatch_uns _ _ _ (is_uns_and_const_left _ _ (by assumption))
    | exact vmatch_uns _ _ _ (is_uns_and_const_right _ _ (by assumption))
    | exact vmatch_uns _ _ _ (is_uns_and (by assumption) (by assumption))
    | exact vmatch_uns _ _ _ (is_uns_and_left (by assumption))
    | exact vmatch_uns _ _ _ (is_uns_and_right (by assumption))
    | exact vmatch_uns _ _ _ (is_uns_and_left (is_uns_usize _))
    | exact vmatch_uns _ _ _ (is_uns_and_right (is_uns_usize _))
    | exact vmatch_sgn _ _ _ (is_sgn_and (by assumption) (by assumption))
    | exact vmatch_uns_undef _ _
    | exact vmatch_sgn_undef _ _
    | constructor

/-- `ValueDomain.or`. -/
def «or» : aval → aval → aval
  | .I i₁, .I i₂ => .I (I32.or i₁ i₂)
  | .I i₁, .IU i₂ | .IU i₁, .I i₂ | .IU i₁, .IU i₂ => .IU (I32.or i₁ i₂)
  | .I i, .Uns p n | .IU i, .Uns p n | .Uns p n, .I i | .Uns p n, .IU i =>
      uns p (max n (usize i))
  | .Uns p₁ n₁, .Uns p₂ n₂ => uns (plub p₁ p₂) (max n₁ n₂)
  | .Sgn p₁ n₁, .Sgn p₂ n₂ => sgn (plub p₁ p₂) (max n₁ n₂)
  | v, w => ntop2 v w

private theorem is_uns_or {i j : Int32} {n m : Nat}
    (hi : is_uns n i) (hj : is_uns m j) : is_uns (max n m) (I32.or i j) := by
  intro k hk hmk
  rw [I32.bits_or, hi k hk (by omega), hj k hk (by omega)]
  rfl

private theorem is_sgn_or {i j : Int32} {n m : Nat}
    (hi : is_sgn n i) (hj : is_sgn m j) : is_sgn (max n m) (I32.or i j) := by
  intro k hk hmk
  rw [I32.bits_or, I32.bits_or,
    hi k hk (by omega), hi (I32.wordsize - 1) (by simp [I32.wordsize]) (by omega),
    hj k hk (by omega), hj (I32.wordsize - 1) (by simp [I32.wordsize]) (by omega)]

private theorem is_uns_or_const_left (i j : Int32) {n : Nat} (hj : is_uns n j) :
    is_uns (max n (usize i)) (I32.or i j) := by
  rw [Nat.max_comm]
  exact is_uns_or (is_uns_usize i) hj

private theorem is_uns_or_const_right (i j : Int32) {n : Nat} (hi : is_uns n i) :
    is_uns (max n (usize j)) (I32.or i j) :=
  is_uns_or hi (is_uns_usize j)

/-- `ValueDomain.or_sound`. -/
theorem or_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.or v w) («or» x y) := by
  cases hx <;> cases hy <;>
    simp only [Val.or, «or», ntop2, provenance, plub]
  all_goals first
    | exact vmatch_uns _ _ _ (is_uns_or_const_left _ _ (by assumption))
    | exact vmatch_uns _ _ _ (is_uns_or_const_right _ _ (by assumption))
    | exact vmatch_uns _ _ _ (is_uns_or (by assumption) (by assumption))
    | exact vmatch_sgn _ _ _ (is_sgn_or (by assumption) (by assumption))
    | exact vmatch_uns_undef _ _
    | exact vmatch_sgn_undef _ _
    | constructor

/-- `ValueDomain.xor`. -/
def xor : aval → aval → aval
  | .I i₁, .I i₂ => .I (I32.xor i₁ i₂)
  | .I i₁, .IU i₂ | .IU i₁, .I i₂ | .IU i₁, .IU i₂ => .IU (I32.xor i₁ i₂)
  | .I i, .Uns p n | .IU i, .Uns p n | .Uns p n, .I i | .Uns p n, .IU i =>
      uns p (max n (usize i))
  | .Uns p₁ n₁, .Uns p₂ n₂ => uns (plub p₁ p₂) (max n₁ n₂)
  | .Sgn p₁ n₁, .Sgn p₂ n₂ => sgn (plub p₁ p₂) (max n₁ n₂)
  | v, w => ntop2 v w

private theorem is_uns_xor {i j : Int32} {n m : Nat}
    (hi : is_uns n i) (hj : is_uns m j) : is_uns (max n m) (I32.xor i j) := by
  intro k hk hmk
  rw [I32.bits_xor, hi k hk (by omega), hj k hk (by omega)]
  rfl

private theorem is_sgn_xor {i j : Int32} {n m : Nat}
    (hi : is_sgn n i) (hj : is_sgn m j) : is_sgn (max n m) (I32.xor i j) := by
  intro k hk hmk
  rw [I32.bits_xor, I32.bits_xor,
    hi k hk (by omega), hi (I32.wordsize - 1) (by simp [I32.wordsize]) (by omega),
    hj k hk (by omega), hj (I32.wordsize - 1) (by simp [I32.wordsize]) (by omega)]

private theorem is_uns_xor_const_left (i j : Int32) {n : Nat} (hj : is_uns n j) :
    is_uns (max n (usize i)) (I32.xor i j) := by
  rw [Nat.max_comm]
  exact is_uns_xor (is_uns_usize i) hj

private theorem is_uns_xor_const_right (i j : Int32) {n : Nat} (hi : is_uns n i) :
    is_uns (max n (usize j)) (I32.xor i j) :=
  is_uns_xor hi (is_uns_usize j)

/-- `ValueDomain.xor_sound`. -/
theorem xor_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.xor v w) (xor x y) := by
  cases hx <;> cases hy <;>
    simp only [Val.xor, xor, ntop2, provenance, plub]
  all_goals first
    | exact vmatch_uns _ _ _ (is_uns_xor_const_left _ _ (by assumption))
    | exact vmatch_uns _ _ _ (is_uns_xor_const_right _ _ (by assumption))
    | exact vmatch_uns _ _ _ (is_uns_xor (by assumption) (by assumption))
    | exact vmatch_sgn _ _ _ (is_sgn_xor (by assumption) (by assumption))
    | exact vmatch_uns_undef _ _
    | exact vmatch_sgn_undef _ _
    | constructor

/-- `ValueDomain.notint`. -/
def notint : aval → aval
  | .I i => .I (I32.not i)
  | .IU i => .IU (I32.not i)
  | .Uns p n => sgn p (n + 1)
  | .Sgn p n => .Sgn p n
  | v => ntop1 v

private theorem is_sgn_not {i : Int32} {n : Nat} (hi : is_sgn n i) :
    is_sgn n (I32.not i) := by
  intro m hm hnm
  rw [I32.bits_not i m hm, I32.bits_not i (I32.wordsize - 1) (by simp [I32.wordsize]),
    hi m hm hnm]

/-- `ValueDomain.notint_sound`. -/
theorem notint_sound {bc : block_classification} {v : Val} {x : aval}
    (h : vmatch bc v x) : vmatch bc (Val.notint v) (notint x) := by
  cases h <;> simp only [Val.notint, notint, ntop1, provenance]
  all_goals first
    | exact vmatch_sgn _ _ _ (is_sgn_not (is_uns_sgn (by assumption) (by omega)))
    | exact .vmatch_Sgn _ _ _ (by assumption) (is_sgn_not (by assumption))
    | exact vmatch_sgn_undef _ _
    | constructor

/-- `ValueDomain.rol`. -/
def rol (x y : aval) : aval :=
  match y with
  | .I amount =>
      match x with
      | .I i => .I (I32.rol i amount)
      | .IU i => .IU (I32.rol i amount)
      | .Uns p n => uns p (n + amount.toNat)
      | .Sgn p n => if n < I32.wordsize then sgn p (n + amount.toNat) else ntop1 x
      | _ => ntop1 x
  | _ => ntop1 x

private theorem rol_index (m : Nat) (amount : Int32) (hm : amount.toNat ≤ m)
    (hmw : m < I32.wordsize) :
    (m + I32.wordsize - amount.toNat % I32.wordsize) % I32.wordsize =
      m - amount.toNat := by
  have ha : amount.toNat < I32.wordsize := by omega
  rw [Nat.mod_eq_of_lt ha]
  have heq : m + I32.wordsize - amount.toNat =
      I32.wordsize + (m - amount.toNat) := by omega
  rw [heq, Nat.add_mod]
  simp only [Nat.mod_self, Nat.zero_add, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by omega)

private theorem is_uns_rol {i amount : Int32} {n : Nat} (hi : is_uns n i) :
    is_uns (n + amount.toNat) (I32.rol i amount) := by
  intro m hm hnm
  rw [I32.bits_rol i amount m hm, rol_index m amount (by omega) hm]
  exact hi (m - amount.toNat) (by omega) (by omega)

private theorem is_sgn_rol {i amount : Int32} {n : Nat} (hn : 0 < n)
    (hi : is_sgn n i) : is_sgn (n + amount.toNat) (I32.rol i amount) := by
  intro m hm hnm
  have hma : amount.toNat ≤ m := by omega
  have htopa : amount.toNat ≤ I32.wordsize - 1 := by omega
  rw [I32.bits_rol i amount m hm,
    I32.bits_rol i amount (I32.wordsize - 1) (by simp [I32.wordsize]),
    rol_index m amount hma hm,
    rol_index (I32.wordsize - 1) amount htopa (by simp [I32.wordsize])]
  exact (hi (m - amount.toNat) (by omega) (by omega)).trans
    (hi (I32.wordsize - 1 - amount.toNat) (by omega) (by omega)).symm

private theorem rol_default_sound {bc : block_classification} {v w : Val} {x : aval}
    (hx : vmatch bc v x) : vmatch bc (Val.rol v w) (ntop1 x) := by
  cases hx <;> cases w <;> simp only [Val.rol, ntop1, provenance]
  all_goals constructor

/-- `ValueDomain.rol_sound`. -/
theorem rol_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.rol v w) (rol x y) := by
  have hdefault := rol_default_sound (w := w) hx
  cases hy with
  | vmatch_i amount =>
      cases hx with
      | vmatch_i i => exact .vmatch_i _
      | vmatch_iu i => exact .vmatch_iu _
      | vmatch_iu_undef i => exact .vmatch_iu_undef _
      | vmatch_Uns p i n hi => exact vmatch_uns p _ _ (is_uns_rol hi)
      | vmatch_Uns_undef p n => exact vmatch_uns_undef p (n + amount.toNat)
      | vmatch_Sgn p i n hn hi =>
          by_cases hnwide : n < I32.wordsize
          · simp only [rol, hnwide, if_true]
            exact vmatch_sgn p _ _ (is_sgn_rol hn hi)
          · simp only [rol, hnwide, if_false]
            exact hdefault
      | vmatch_Sgn_undef p n =>
          by_cases hnwide : n < I32.wordsize
          · simp only [rol, hnwide, if_true]
            exact vmatch_sgn_undef p (n + amount.toNat)
          · simp only [rol, hnwide, if_false]
            exact hdefault
      | vmatch_l | vmatch_f | vmatch_s | vmatch_num_undef | vmatch_num_i
      | vmatch_num_l | vmatch_num_f | vmatch_num_s | vmatch_ptr
      | vmatch_ptr_undef | vmatch_ifptr_undef | vmatch_ifptr_i
      | vmatch_ifptr_l | vmatch_ifptr_f | vmatch_ifptr_s | vmatch_ifptr_p => exact hdefault
  | vmatch_iu | vmatch_iu_undef | vmatch_Uns | vmatch_Uns_undef
  | vmatch_Sgn | vmatch_Sgn_undef | vmatch_l | vmatch_f | vmatch_s
  | vmatch_num_undef | vmatch_num_i | vmatch_num_l | vmatch_num_f
  | vmatch_num_s | vmatch_ptr | vmatch_ptr_undef | vmatch_ifptr_undef
  | vmatch_ifptr_i | vmatch_ifptr_l | vmatch_ifptr_f | vmatch_ifptr_s
  | vmatch_ifptr_p => exact hdefault

/-- `ValueDomain.ror`. -/
def ror (x y : aval) : aval :=
  match y with
  | .I amount =>
      match x with
      | .I i => .I (I32.ror i amount)
      | .IU i => .IU (I32.ror i amount)
      | _ => ntop1 x
  | _ => ntop1 x

private theorem ror_default_sound {bc : block_classification} {v w : Val} {x : aval}
    (hx : vmatch bc v x) : vmatch bc (Val.ror v w) (ntop1 x) := by
  cases hx <;> cases w <;> simp only [Val.ror, ntop1, provenance]
  all_goals constructor

/-- `ValueDomain.ror_sound`. -/
theorem ror_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.ror v w) (ror x y) := by
  have hdefault := ror_default_sound (w := w) hx
  cases hy with
  | vmatch_i amount =>
      cases hx with
      | vmatch_i i => exact .vmatch_i _
      | vmatch_iu i => exact .vmatch_iu _
      | vmatch_iu_undef i => exact .vmatch_iu_undef _
      | vmatch_Uns | vmatch_Uns_undef | vmatch_Sgn | vmatch_Sgn_undef
      | vmatch_l | vmatch_f | vmatch_s | vmatch_num_undef | vmatch_num_i
      | vmatch_num_l | vmatch_num_f | vmatch_num_s | vmatch_ptr
      | vmatch_ptr_undef | vmatch_ifptr_undef | vmatch_ifptr_i
      | vmatch_ifptr_l | vmatch_ifptr_f | vmatch_ifptr_s | vmatch_ifptr_p => exact hdefault
  | vmatch_iu | vmatch_iu_undef | vmatch_Uns | vmatch_Uns_undef
  | vmatch_Sgn | vmatch_Sgn_undef | vmatch_l | vmatch_f | vmatch_s
  | vmatch_num_undef | vmatch_num_i | vmatch_num_l | vmatch_num_f
  | vmatch_num_s | vmatch_ptr | vmatch_ptr_undef | vmatch_ifptr_undef
  | vmatch_ifptr_i | vmatch_ifptr_l | vmatch_ifptr_f | vmatch_ifptr_s
  | vmatch_ifptr_p => exact hdefault

/-- `ValueDomain.rolm`. -/
def rolm (x : aval) (amount mask : Int32) : aval :=
  «and» (rol x (.I amount)) (.I mask)

/-- `ValueDomain.rolm_sound`. -/
theorem rolm_sound {bc : block_classification} {v : Val} {x : aval}
    (amount mask : Int32) (hx : vmatch bc v x) :
    vmatch bc (Val.rolm v amount mask) (rolm x amount mask) := by
  have heq : Val.rolm v amount mask =
      Val.and (Val.rol v (.Vint amount)) (.Vint mask) := by
    cases v <;> rfl
  rw [heq]
  exact and_sound (rol_sound hx (.vmatch_i amount)) (.vmatch_i mask)

/-! ## Direct long-integer and floating-point operations -/

/-- `ValueDomain.shift_long`. -/
def shift_long (sem : Int64 → Int32 → Int64) (v w : aval) : aval :=
  match w with
  | .I amount =>
      if I32.ltu amount I64.iwordsize' then
        match v with
        | .L i => .L (sem i amount)
        | _ => ntop1 v
      else ntop1 v
  | _ => ntop1 v

/-- `ValueDomain.shift_long_sound`. -/
theorem shift_long_sound {bc : block_classification} (sem : Int64 → Int32 → Int64)
    {v w : Val} {x y : aval} (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (match v, w with
      | .Vlong i, .Vint j => if I32.ltu j I64.iwordsize' then .Vlong (sem i j) else .Vundef
      | _, _ => .Vundef) (shift_long sem x y) := by
  cases hx <;> cases hy <;> simp [shift_long, ntop1, provenance]
  all_goals first | (split <;> constructor) | constructor

/-- `ValueDomain.shll`. -/
def shll := shift_long I64.shl'

/-- `ValueDomain.shll_sound`. -/
theorem shll_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.shll v w) (shll x y) := by
  cases hx <;> cases hy <;> simp [Val.shll, shll, shift_long, ntop1, provenance]
  all_goals first | (split <;> constructor) | constructor

/-- `ValueDomain.shrl`. -/
def shrl := shift_long I64.shr'

/-- `ValueDomain.shrl_sound`. -/
theorem shrl_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.shrl v w) (shrl x y) := by
  cases hx <;> cases hy <;> simp [Val.shrl, shrl, shift_long, ntop1, provenance]
  all_goals first | (split <;> constructor) | constructor

/-- `ValueDomain.shrlu`. -/
def shrlu := shift_long I64.shru'

/-- `ValueDomain.shrlu_sound`. -/
theorem shrlu_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.shrlu v w) (shrlu x y) := by
  cases hx <;> cases hy <;> simp [Val.shrlu, shrlu, shift_long, ntop1, provenance]
  all_goals first | (split <;> constructor) | constructor

/-- `ValueDomain.rotate_long`. -/
def rotate_long (sem : Int64 → Int64 → Int64) : aval → aval → aval
  | .L i, .I amount => .L (sem i (I64.repr (I32.unsigned amount)))
  | v, _ => ntop1 v

/-- `ValueDomain.rotate_long_sound`. -/
theorem rotate_long_sound {bc : block_classification} (sem : Int64 → Int64 → Int64)
    {v w : Val} {x y : aval} (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (match v, w with
      | .Vlong i, .Vint j => .Vlong (sem i (I64.repr (I32.unsigned j)))
      | _, _ => .Vundef) (rotate_long sem x y) := by
  cases hx <;> cases hy <;> simp [rotate_long, ntop1, provenance]
  all_goals constructor

/-- `ValueDomain.roll`. -/
def roll := rotate_long I64.rol

/-- `ValueDomain.roll_sound`. -/
theorem roll_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.roll v w) (roll x y) := by
  cases hx <;> cases hy <;> simp [Val.roll, roll, rotate_long, ntop1, provenance]
  all_goals constructor

/-- `ValueDomain.rorl`. -/
def rorl := rotate_long I64.ror

/-- `ValueDomain.rorl_sound`. -/
theorem rorl_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.rorl v w) (rorl x y) := by
  cases hx <;> cases hy <;> simp [Val.rorl, rorl, rotate_long, ntop1, provenance]
  all_goals constructor

/-- `ValueDomain.andl`. -/
def andl := binop_long I64.and

/-- `ValueDomain.andl_sound`. -/
theorem andl_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.andl v w) (andl x y) := by
  cases hx <;> cases hy <;> simp [Val.andl, andl, binop_long] <;> constructor

/-- `ValueDomain.orl`. -/
def orl := binop_long I64.or

/-- `ValueDomain.orl_sound`. -/
theorem orl_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.orl v w) (orl x y) := by
  cases hx <;> cases hy <;> simp [Val.orl, orl, binop_long] <;> constructor

/-- `ValueDomain.xorl`. -/
def xorl := binop_long I64.xor

/-- `ValueDomain.xorl_sound`. -/
theorem xorl_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.xorl v w) (xorl x y) := by
  cases hx <;> cases hy <;> simp [Val.xorl, xorl, binop_long] <;> constructor

/-- `ValueDomain.notl`. -/
def notl := unop_long I64.not

/-- `ValueDomain.notl_sound`. -/
theorem notl_sound {bc : block_classification} {v : Val} {x : aval}
    (h : vmatch bc v x) : vmatch bc (Val.notl v) (notl x) := by
  cases h <;> simp [Val.notl, notl, unop_long] <;> constructor

/-- `ValueDomain.negl`. -/
def negl := unop_long I64.neg

/-- `ValueDomain.negl_sound`. -/
theorem negl_sound {bc : block_classification} {v : Val} {x : aval}
    (h : vmatch bc v x) : vmatch bc (Val.negl v) (negl x) := by
  cases h <;> simp [Val.negl, negl, unop_long] <;> constructor

/-- `ValueDomain.addl`. -/
def addl : aval → aval → aval
  | .L i, .L j => .L (I64.add i j)
  | .Ptr p, .L i | .L i, .Ptr p =>
      .Ptr (if Archi.ptr64 then padd p (POfs.of_int64 i) else poffset p)
  | .Ptr p, _ | _, .Ptr p => .Ptr (poffset p)
  | .Ifptr p, .L i | .L i, .Ifptr p =>
      .Ifptr (if Archi.ptr64 then padd p (POfs.of_int64 i) else poffset p)
  | .Ifptr p, .Ifptr q => .Ifptr (plub (poffset p) (poffset q))
  | .Ifptr p, _ | _, .Ifptr p => .Ifptr (poffset p)
  | x, y => ntop2 x y

/-- `ValueDomain.addl_sound`. -/
theorem addl_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.addl v w) (addl x y) := by
  cases hptr : Archi.ptr64 <;> cases hx <;> cases hy <;>
    simp only [Val.addl, addl, ntop2, provenance, plub, hptr,
      Bool.false_eq_true, if_false, if_true]
  all_goals first
    | exact .vmatch_ptr _ _ _ (padd_sound _ (by assumption))
    | exact .vmatch_ptr _ _ _ (poffset_sound (by assumption))
    | exact .vmatch_ifptr_p _ _ _ (padd_sound _ (by assumption))
    | exact .vmatch_ifptr_p _ _ _ (poffset_sound (by assumption))
    | exact .vmatch_ifptr_p _ _ _
        (pmatch_ge (pge_lub_l _ _) (poffset_sound (by assumption)))
    | exact .vmatch_ifptr_p _ _ _
        (pmatch_ge (pge_lub_r _ _) (poffset_sound (by assumption)))
    | constructor

/-- `ValueDomain.subl`. -/
def subl : aval → aval → aval
  | .L i₁, .L i₂ => .L (I64.sub i₁ i₂)
  | .Ptr p, .L i =>
      if Archi.ptr64 then .Ptr (psub p (POfs.of_int64 i))
      else .Ifptr (poffset p)
  | .Ptr p, _ => .Ifptr (poffset p)
  | .Ifptr p, .L i =>
      if Archi.ptr64 then .Ifptr (psub p (POfs.of_int64 i))
      else .Ifptr (plub (poffset p) (provenance (.L i)))
  | .Ifptr p, y => .Ifptr (plub (poffset p) (provenance y))
  | x, y => ntop2 x y

/-- `ValueDomain.subl_sound`. -/
theorem subl_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.subl v w) (subl x y) := by
  cases hptr : Archi.ptr64 <;> cases hx <;> cases hy <;>
    simp only [Val.subl, subl, ntop2, provenance, plub, hptr,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, if_false, if_true]
  all_goals first
    | contradiction
    | exact .vmatch_ptr _ _ _ (psub_sound _ (by assumption))
    | exact .vmatch_ifptr_p _ _ _ (psub_sound _ (by assumption))
    | exact .vmatch_ifptr_p _ _ _ (poffset_sound (by assumption))
    | exact .vmatch_ifptr_p _ _ _
        (pmatch_lub_l (poffset_sound (by assumption)))
    | constructor
    | (split <;> constructor)

/-- `ValueDomain.mull`. -/
def mull := binop_long I64.mul

/-- `ValueDomain.mull_sound`. -/
theorem mull_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.mull v w) (mull x y) := by
  cases hx <;> cases hy <;> simp [Val.mull, mull, binop_long] <;> constructor

/-- `ValueDomain.mullhs`. -/
def mullhs := binop_long I64.mulhs

/-- `ValueDomain.mullhs_sound`. -/
theorem mullhs_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.mullhs v w) (mullhs x y) := by
  cases hx <;> cases hy <;> simp [Val.mullhs, mullhs, binop_long] <;> constructor

/-- `ValueDomain.mullhu`. -/
def mullhu := binop_long I64.mulhu

/-- `ValueDomain.mullhu_sound`. -/
theorem mullhu_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.mullhu v w) (mullhu x y) := by
  cases hx <;> cases hy <;> simp [Val.mullhu, mullhu, binop_long] <;> constructor

/-- `ValueDomain.divls`. -/
def divls [CompilerOptions] : aval → aval → aval
  | .L i₁, .L i₂ =>
      if I64.eq i₂ I64.zero ||
          (I64.eq i₁ (I64.repr I64.min_signed) && I64.eq i₂ I64.mone)
      then if va_strict () then .Vbot else ntop
      else .L (I64.divs i₁ i₂)
  | x, y => ntop2 x y

/-- `ValueDomain.divls_sound`. -/
theorem divls_sound [CompilerOptions] {bc : block_classification}
    {v w u : Val} {x y : aval} (hx : vmatch bc v x) (hy : vmatch bc w y)
    (hu : Val.divls v w = some u) : vmatch bc u (divls x y) := by
  cases v <;> cases w <;> simp [Val.divls] at hu
  rename_i i j
  rcases hu with ⟨hcond, hu⟩
  have hz : (I64.eq j I64.zero ||
      (I64.eq i (I64.repr I64.min_signed) && I64.eq j I64.mone)) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    rw [Bool.or_eq_true] at ht
    rcases ht with ht | ht
    · simp_all
    · rw [Bool.and_eq_true] at ht
      exact Bool.noConfusion ((hcond.2 ht.1).symm.trans ht.2)
  subst u
  cases hx <;> cases hy <;> simp [divls, hz] <;> constructor

/-- `ValueDomain.divlu`. -/
def divlu [CompilerOptions] : aval → aval → aval
  | .L i₁, .L i₂ =>
      if I64.eq i₂ I64.zero then
        if va_strict () then .Vbot else ntop
      else .L (I64.divu i₁ i₂)
  | x, y => ntop2 x y

/-- `ValueDomain.divlu_sound`. -/
theorem divlu_sound [CompilerOptions] {bc : block_classification}
    {v w u : Val} {x y : aval} (hx : vmatch bc v x) (hy : vmatch bc w y)
    (hu : Val.divlu v w = some u) : vmatch bc u (divlu x y) := by
  cases v <;> cases w <;> simp [Val.divlu] at hu
  rcases hu with ⟨hcond, hu⟩
  subst u
  cases hx <;> cases hy <;> simp [divlu, hcond] <;> constructor

/-- `ValueDomain.modls`. -/
def modls [CompilerOptions] : aval → aval → aval
  | .L i₁, .L i₂ =>
      if I64.eq i₂ I64.zero ||
          (I64.eq i₁ (I64.repr I64.min_signed) && I64.eq i₂ I64.mone)
      then if va_strict () then .Vbot else ntop
      else .L (I64.mods i₁ i₂)
  | x, y => ntop2 x y

/-- `ValueDomain.modls_sound`. -/
theorem modls_sound [CompilerOptions] {bc : block_classification}
    {v w u : Val} {x y : aval} (hx : vmatch bc v x) (hy : vmatch bc w y)
    (hu : Val.modls v w = some u) : vmatch bc u (modls x y) := by
  cases v <;> cases w <;> simp [Val.modls] at hu
  rename_i i j
  rcases hu with ⟨hcond, hu⟩
  have hz : (I64.eq j I64.zero ||
      (I64.eq i (I64.repr I64.min_signed) && I64.eq j I64.mone)) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    rw [Bool.or_eq_true] at ht
    rcases ht with ht | ht
    · simp_all
    · rw [Bool.and_eq_true] at ht
      exact Bool.noConfusion ((hcond.2 ht.1).symm.trans ht.2)
  subst u
  cases hx <;> cases hy <;> simp [modls, hz] <;> constructor

/-- `ValueDomain.modlu`. -/
def modlu [CompilerOptions] : aval → aval → aval
  | .L i₁, .L i₂ =>
      if I64.eq i₂ I64.zero then
        if va_strict () then .Vbot else ntop
      else .L (I64.modu i₁ i₂)
  | x, y => ntop2 x y

/-- `ValueDomain.modlu_sound`. -/
theorem modlu_sound [CompilerOptions] {bc : block_classification}
    {v w u : Val} {x y : aval} (hx : vmatch bc v x) (hy : vmatch bc w y)
    (hu : Val.modlu v w = some u) : vmatch bc u (modlu x y) := by
  cases v <;> cases w <;> simp [Val.modlu] at hu
  rcases hu with ⟨hcond, hu⟩
  subst u
  cases hx <;> cases hy <;> simp [modlu, hcond] <;> constructor

/-- `ValueDomain.shrxl`. -/
def shrxl : aval → aval → aval
  | .L i, .I j => if I32.ltu j (I32.repr 63) then .L (I64.shrx' i j) else ntop
  | x, _ => ntop1 x

/-- `ValueDomain.shrxl_sound`. -/
theorem shrxl_sound {bc : block_classification} {v w u : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y)
    (hu : Val.shrxl v w = some u) : vmatch bc u (shrxl x y) := by
  cases v <;> cases w <;> simp [Val.shrxl] at hu
  rcases hu with ⟨hcond, hu⟩
  subst u
  cases hx <;> cases hy <;> simp [shrxl, hcond] <;> constructor

/-- `ValueDomain.rolml`. -/
def rolml (x : aval) (amount : Int32) (mask : Int64) : aval :=
  andl (roll x (.I amount)) (.L mask)

/-- `ValueDomain.rolml_sound`. -/
theorem rolml_sound {bc : block_classification} {v : Val} {x : aval}
    (amount : Int32) (mask : Int64) (hx : vmatch bc v x) :
    vmatch bc (Val.rolml v amount mask) (rolml x amount mask) := by
  have heq : Val.rolml v amount mask =
      Val.andl (Val.roll v (.Vint amount)) (.Vlong mask) := by
    cases v <;> rfl
  rw [heq]
  exact andl_sound (roll_sound hx (.vmatch_i amount)) (.vmatch_l mask)

/-- `ValueDomain.zero_ext_l`, adapted to natural widths. -/
def zero_ext_l (n : Nat) := unop_long (I64.zero_ext n)

/-- `ValueDomain.zero_ext_l_sound`. -/
theorem zero_ext_l_sound {bc : block_classification} (n : Nat) {v : Val} {x : aval}
    (h : vmatch bc v x) : vmatch bc (Val.zero_ext_l n v) (zero_ext_l n x) := by
  cases h <;> simp [Val.zero_ext_l, zero_ext_l, unop_long] <;> constructor

/-- `ValueDomain.sign_ext_l`, adapted to natural widths. -/
def sign_ext_l (n : Nat) := unop_long (I64.sign_ext n)

/-- `ValueDomain.sign_ext_l_sound`. -/
theorem sign_ext_l_sound {bc : block_classification} (n : Nat) {v : Val} {x : aval}
    (h : vmatch bc v x) : vmatch bc (Val.sign_ext_l n v) (sign_ext_l n x) := by
  cases h <;> simp [Val.sign_ext_l, sign_ext_l, unop_long] <;> constructor

/-- `ValueDomain.negf`. -/
def negf := unop_float Float.neg

/-- `ValueDomain.negf_sound`. -/
theorem negf_sound {bc : block_classification} {v : Val} {x : aval}
    (h : vmatch bc v x) : vmatch bc (Val.negf v) (negf x) := by
  cases h <;> simp [Val.negf, negf, unop_float] <;> constructor

/-- `ValueDomain.absf`. -/
def absf := unop_float Float.abs

/-- `ValueDomain.absf_sound`. -/
theorem absf_sound {bc : block_classification} {v : Val} {x : aval}
    (h : vmatch bc v x) : vmatch bc (Val.absf v) (absf x) := by
  cases h <;> simp [Val.absf, absf, unop_float] <;> constructor

/-- `ValueDomain.addf`. -/
def addf := binop_float Float.add

/-- `ValueDomain.addf_sound`. -/
theorem addf_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.addf v w) (addf x y) := by
  cases hx <;> cases hy <;> simp [Val.addf, addf, binop_float] <;> constructor

/-- `ValueDomain.subf`. -/
def subf := binop_float Float.sub

/-- `ValueDomain.subf_sound`. -/
theorem subf_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.subf v w) (subf x y) := by
  cases hx <;> cases hy <;> simp [Val.subf, subf, binop_float] <;> constructor

/-- `ValueDomain.mulf`. -/
def mulf := binop_float Float.mul

/-- `ValueDomain.mulf_sound`. -/
theorem mulf_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.mulf v w) (mulf x y) := by
  cases hx <;> cases hy <;> simp [Val.mulf, mulf, binop_float] <;> constructor

/-- `ValueDomain.divf`. -/
def divf := binop_float Float.div

/-- `ValueDomain.divf_sound`. -/
theorem divf_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.divf v w) (divf x y) := by
  cases hx <;> cases hy <;> simp [Val.divf, divf, binop_float] <;> constructor

/-- `ValueDomain.negfs`. -/
def negfs := unop_single Float32'.neg

/-- `ValueDomain.negfs_sound`. -/
theorem negfs_sound {bc : block_classification} {v : Val} {x : aval}
    (h : vmatch bc v x) : vmatch bc (Val.negfs v) (negfs x) := by
  cases h <;> simp [Val.negfs, negfs, unop_single] <;> constructor

/-- `ValueDomain.absfs`. -/
def absfs := unop_single Float32'.abs

/-- `ValueDomain.absfs_sound`. -/
theorem absfs_sound {bc : block_classification} {v : Val} {x : aval}
    (h : vmatch bc v x) : vmatch bc (Val.absfs v) (absfs x) := by
  cases h <;> simp [Val.absfs, absfs, unop_single] <;> constructor

/-- `ValueDomain.addfs`. -/
def addfs := binop_single Float32'.add

/-- `ValueDomain.addfs_sound`. -/
theorem addfs_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.addfs v w) (addfs x y) := by
  cases hx <;> cases hy <;> simp [Val.addfs, addfs, binop_single] <;> constructor

/-- `ValueDomain.subfs`. -/
def subfs := binop_single Float32'.sub

/-- `ValueDomain.subfs_sound`. -/
theorem subfs_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.subfs v w) (subfs x y) := by
  cases hx <;> cases hy <;> simp [Val.subfs, subfs, binop_single] <;> constructor

/-- `ValueDomain.mulfs`. -/
def mulfs := binop_single Float32'.mul

/-- `ValueDomain.mulfs_sound`. -/
theorem mulfs_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.mulfs v w) (mulfs x y) := by
  cases hx <;> cases hy <;> simp [Val.mulfs, mulfs, binop_single] <;> constructor

/-- `ValueDomain.divfs`. -/
def divfs := binop_single Float32'.div

/-- `ValueDomain.divfs_sound`. -/
theorem divfs_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.divfs v w) (divfs x y) := by
  cases hx <;> cases hy <;> simp [Val.divfs, divfs, binop_single] <;> constructor

/-! ## Exact representation conversions -/

/-- `ValueDomain.longofint`. -/
def longofint : aval → aval
  | .I i => .L (I64.repr (I32.signed i))
  | v => ntop1 v

/-- `ValueDomain.longofint_sound`. -/
theorem longofint_sound {bc : block_classification} {v : Val} {x : aval}
    (h : vmatch bc v x) : vmatch bc (Val.longofint v) (longofint x) := by
  cases h <;> simp [Val.longofint, longofint, ntop1, provenance] <;> constructor

/-- `ValueDomain.longofintu`. -/
def longofintu : aval → aval
  | .I i => .L (I64.repr (I32.unsigned i))
  | v => ntop1 v

/-- `ValueDomain.longofintu_sound`. -/
theorem longofintu_sound {bc : block_classification} {v : Val} {x : aval}
    (h : vmatch bc v x) : vmatch bc (Val.longofintu v) (longofintu x) := by
  cases h <;> simp [Val.longofintu, longofintu, ntop1, provenance] <;> constructor

/-- `ValueDomain.singleoffloat`. -/
def singleoffloat : aval → aval
  | .F f => .FS (Float.to_single f)
  | v => ntop1 v

/-- `ValueDomain.singleoffloat_sound`. -/
theorem singleoffloat_sound {bc : block_classification} {v : Val} {x : aval}
    (h : vmatch bc v x) : vmatch bc (Val.singleoffloat v) (singleoffloat x) := by
  cases h <;> simp [Val.singleoffloat, singleoffloat, ntop1, provenance] <;> constructor

/-- `ValueDomain.floatofsingle`. -/
def floatofsingle : aval → aval
  | .FS f => .F (Float.of_single f)
  | v => ntop1 v

/-- `ValueDomain.floatofsingle_sound`. -/
theorem floatofsingle_sound {bc : block_classification} {v : Val} {x : aval}
    (h : vmatch bc v x) : vmatch bc (Val.floatofsingle v) (floatofsingle x) := by
  cases h <;> simp [Val.floatofsingle, floatofsingle, ntop1, provenance] <;> constructor

/-- `ValueDomain.floatofint`. -/
def floatofint : aval → aval
  | .I i => .F (Float.of_int i)
  | v => ntop1 v

/-- `ValueDomain.floatofint_sound`. -/
theorem floatofint_sound {bc : block_classification} {v w : Val} {x : aval}
    (h : vmatch bc v x) (hw : Val.floatofint v = some w) :
    vmatch bc w (floatofint x) := by
  cases h <;> simp [Val.floatofint] at hw <;> cases hw
  all_goals simp [floatofint, ntop1, provenance] <;> constructor

/-- `ValueDomain.floatofintu`. -/
def floatofintu : aval → aval
  | .I i => .F (Float.of_intu i)
  | v => ntop1 v

/-- `ValueDomain.floatofintu_sound`. -/
theorem floatofintu_sound {bc : block_classification} {v w : Val} {x : aval}
    (h : vmatch bc v x) (hw : Val.floatofintu v = some w) :
    vmatch bc w (floatofintu x) := by
  cases h <;> simp [Val.floatofintu] at hw <;> cases hw
  all_goals simp [floatofintu, ntop1, provenance] <;> constructor

/-- `ValueDomain.singleofint`. -/
def singleofint : aval → aval
  | .I i => .FS (Float32'.of_int i)
  | v => ntop1 v

/-- `ValueDomain.singleofint_sound`. -/
theorem singleofint_sound {bc : block_classification} {v w : Val} {x : aval}
    (h : vmatch bc v x) (hw : Val.singleofint v = some w) :
    vmatch bc w (singleofint x) := by
  cases h <;> simp [Val.singleofint] at hw <;> cases hw
  all_goals simp [singleofint, ntop1, provenance] <;> constructor

/-- `ValueDomain.singleofintu`. -/
def singleofintu : aval → aval
  | .I i => .FS (Float32'.of_intu i)
  | v => ntop1 v

/-- `ValueDomain.singleofintu_sound`. -/
theorem singleofintu_sound {bc : block_classification} {v w : Val} {x : aval}
    (h : vmatch bc v x) (hw : Val.singleofintu v = some w) :
    vmatch bc w (singleofintu x) := by
  cases h <;> simp [Val.singleofintu] at hw <;> cases hw
  all_goals simp [singleofintu, ntop1, provenance] <;> constructor

/-- `ValueDomain.floatoflong`. -/
def floatoflong : aval → aval
  | .L i => .F (Float.of_long i)
  | v => ntop1 v

/-- `ValueDomain.floatoflong_sound`. -/
theorem floatoflong_sound {bc : block_classification} {v w : Val} {x : aval}
    (h : vmatch bc v x) (hw : Val.floatoflong v = some w) :
    vmatch bc w (floatoflong x) := by
  cases h <;> simp [Val.floatoflong] at hw <;> cases hw
  all_goals simp [floatoflong, ntop1, provenance] <;> constructor

/-- `ValueDomain.floatoflongu`. -/
def floatoflongu : aval → aval
  | .L i => .F (Float.of_longu i)
  | v => ntop1 v

/-- `ValueDomain.floatoflongu_sound`. -/
theorem floatoflongu_sound {bc : block_classification} {v w : Val} {x : aval}
    (h : vmatch bc v x) (hw : Val.floatoflongu v = some w) :
    vmatch bc w (floatoflongu x) := by
  cases h <;> simp [Val.floatoflongu] at hw <;> cases hw
  all_goals simp [floatoflongu, ntop1, provenance] <;> constructor

/-- `ValueDomain.singleoflong`. -/
def singleoflong : aval → aval
  | .L i => .FS (Float32'.of_long i)
  | v => ntop1 v

/-- `ValueDomain.singleoflong_sound`. -/
theorem singleoflong_sound {bc : block_classification} {v w : Val} {x : aval}
    (h : vmatch bc v x) (hw : Val.singleoflong v = some w) :
    vmatch bc w (singleoflong x) := by
  cases h <;> simp [Val.singleoflong] at hw <;> cases hw
  all_goals simp [singleoflong, ntop1, provenance] <;> constructor

/-- `ValueDomain.singleoflongu`. -/
def singleoflongu : aval → aval
  | .L i => .FS (Float32'.of_longu i)
  | v => ntop1 v

/-- `ValueDomain.singleoflongu_sound`. -/
theorem singleoflongu_sound {bc : block_classification} {v w : Val} {x : aval}
    (h : vmatch bc v x) (hw : Val.singleoflongu v = some w) :
    vmatch bc w (singleoflongu x) := by
  cases h <;> simp [Val.singleoflongu] at hw <;> cases hw
  all_goals simp [singleoflongu, ntop1, provenance] <;> constructor

/-- `ValueDomain.floatofwords`. -/
def floatofwords : aval → aval → aval
  | .I hi, .I lo => .F (Float.from_words hi lo)
  | x, y => ntop2 x y

/-- `ValueDomain.floatofwords_sound`. -/
theorem floatofwords_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.floatofwords v w) (floatofwords x y) := by
  cases hx <;> cases hy <;>
    simp [Val.floatofwords, floatofwords, ntop2, provenance, plub] <;> constructor

/-- `ValueDomain.longofwords`. -/
def longofwords : aval → aval → aval
  | .I hi, .I lo => .L (I64.ofwords hi lo)
  | x, y => ntop2 x y

/-- `ValueDomain.longofwords_sound`. -/
theorem longofwords_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.longofwords v w) (longofwords x y) := by
  cases hx <;> cases hy <;>
    simp [Val.longofwords, longofwords, ntop2, provenance, plub] <;> constructor

/-- `ValueDomain.loword`. -/
def loword : aval → aval
  | .L i => .I (I64.loword i)
  | x => ntop1 x

/-- `ValueDomain.loword_sound`. -/
theorem loword_sound {bc : block_classification} {v : Val} {x : aval}
    (h : vmatch bc v x) : vmatch bc (Val.loword v) (loword x) := by
  cases h <;> simp [Val.loword, loword, ntop1, provenance] <;> constructor

/-- `ValueDomain.hiword`. -/
def hiword : aval → aval
  | .L i => .I (I64.hiword i)
  | x => ntop1 x

/-- `ValueDomain.hiword_sound`. -/
theorem hiword_sound {bc : block_classification} {v : Val} {x : aval}
    (h : vmatch bc v x) : vmatch bc (Val.hiword v) (hiword x) := by
  cases h <;> simp [Val.hiword, hiword, ntop1, provenance] <;> constructor

/-! ## Pointer operations -/

/-- `ValueDomain.offset_ptr`. -/
def offset_ptr (v : aval) (n : Ptrofs) : aval :=
  match v with
  | .Ptr p => .Ptr (padd p n)
  | .Ifptr p => .Ifptr (padd p n)
  | _ => ntop1 v

/-- `ValueDomain.offset_ptr_sound`. -/
theorem offset_ptr_sound {bc : block_classification} {v : Val} {x : aval}
    (n : Ptrofs) (h : vmatch bc v x) :
    vmatch bc (Val.offset_ptr v n) (offset_ptr x n) := by
  cases h <;> simp [Val.offset_ptr, offset_ptr, ntop1, provenance]
  all_goals constructor
  all_goals exact padd_sound n (by assumption)

/-! ## Width-changing integer conversions -/

/-- `ValueDomain.zero_ext`. -/
def zero_ext (nbits : Nat) : aval → aval
  | .I i => .I (I32.zero_ext nbits i)
  | .IU i => .IU (I32.zero_ext nbits i)
  | .Uns p n => uns p (min n nbits)
  | v => uns (provenance v) nbits

private theorem zero_ext_is_uns_min {i : Int32} {n nbits : Nat}
    (h : is_uns n i) : is_uns (min n nbits) (I32.zero_ext nbits i) := by
  by_cases hn : n ≤ nbits
  · rw [Nat.min_eq_left hn]
    exact is_zero_ext_uns i nbits n (Or.inl h)
  · have hbits : nbits ≤ n := Nat.le_of_not_ge hn
    rw [Nat.min_eq_right hbits]
    exact is_zero_ext_uns i nbits nbits (Or.inr (Nat.le_refl _))

/-- `ValueDomain.zero_ext_sound`. -/
theorem zero_ext_sound {bc : block_classification} (nbits : Nat)
    {v : Val} {x : aval} (h : vmatch bc v x) :
    vmatch bc (Val.zero_ext nbits v) (zero_ext nbits x) := by
  cases h <;> simp [Val.zero_ext, zero_ext]
  all_goals first
    | constructor
    | exact vmatch_uns_undef _ _
    | exact vmatch_uns _ _ _ (is_zero_ext_uns _ nbits nbits (Or.inr (Nat.le_refl _)))
    | exact vmatch_uns _ _ _ (zero_ext_is_uns_min (by assumption))

/-- `ValueDomain.sign_ext`.  The source's `nbits ≤ 0` test becomes
    `nbits = 0` because bit widths are natural numbers in this port. -/
def sign_ext (nbits : Nat) (v : aval) : aval :=
  if nbits = 0 then .Uns (provenance v) 0
  else
    match v with
    | .I i => .I (I32.sign_ext nbits i)
    | .IU i => .IU (I32.sign_ext nbits i)
    | .Uns p n => if n < nbits then .Uns p n else sgn p nbits
    | .Sgn p n => sgn p (min n nbits)
    | _ => sgn (provenance v) nbits

private theorem is_uns_zero_zero : is_uns 0 I32.zero := by
  intro m _ _
  exact I32.bits_zero m

/-- `ValueDomain.is_uns_range`. -/
theorem is_uns_range (z : Int) (n : Nat) (hz : 0 ≤ z)
    (hrange : z < (2 : Int) ^ n) : is_uns n (I32.repr z) := by
  apply (is_uns_zero_ext n (I32.repr z)).2
  by_cases hwide : I32.wordsize ≤ n
  · exact I32.zero_ext_above n (I32.repr z) hwide
  · have hn : n < I32.wordsize := Nat.lt_of_not_ge hwide
    have hpNat : (2 : Nat) ^ n ≤ 2 ^ I32.wordsize :=
      Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hn)
    have hpInt : (2 : Int) ^ n ≤ 2 ^ I32.wordsize := by
      exact_mod_cast hpNat
    have hzmax : z ≤ I32.max_unsigned := by
      simp only [I32.wordsize] at hpInt
      simp only [I32.max_unsigned]
      omega
    calc
      I32.zero_ext n (I32.repr z) =
          I32.repr (I32.unsigned (I32.zero_ext n (I32.repr z))) :=
        (I32.repr_unsigned _).symm
      _ = I32.repr (I32.unsigned (I32.repr z) % (2 : Int) ^ n) := by
        rw [I32.zero_ext_mod]
      _ = I32.repr (z % (2 : Int) ^ n) := by
        rw [I32.unsigned_repr z hz hzmax]
      _ = I32.repr z := by
        rw [Int.emod_eq_of_lt hz hrange]

/-- `ValueDomain.range_is_uns`. -/
theorem range_is_uns (i : Int32) (n : Nat) (h : is_uns n i) :
    0 ≤ I32.unsigned i ∧ I32.unsigned i < (2 : Int) ^ n := by
  by_cases hn : n < I32.wordsize
  · have hext : I32.zero_ext n i = i := (is_uns_zero_ext n i).1 h
    have heq : I32.unsigned i = I32.unsigned i % (2 : Int) ^ n := by
      calc
        I32.unsigned i = I32.unsigned (I32.zero_ext n i) :=
          congrArg I32.unsigned hext.symm
        _ = I32.unsigned i % (2 : Int) ^ n := I32.zero_ext_mod n i
    have hp : 0 < (2 : Int) ^ n := Int.pow_pos (by decide)
    rw [heq]
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp⟩
  · have hwide : I32.wordsize ≤ n := Nat.le_of_not_gt hn
    have hpNat : (2 : Nat) ^ I32.wordsize ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by decide) hwide
    have hpInt : (2 : Int) ^ I32.wordsize ≤ 2 ^ n := by
      exact_mod_cast hpNat
    have hu := I32.unsigned_range i
    rw [I32.modulus_power] at hu
    exact ⟨hu.1, Int.lt_of_lt_of_le hu.2 hpInt⟩

private theorem sign_ext_signed_range (i : Int32) (n : Nat)
    (hle : n ≤ I32.wordsize) :
    -(2 : Int) ^ (n - 1) ≤ I32.signed (I32.sign_ext n i) ∧
      I32.signed (I32.sign_ext n i) < (2 : Int) ^ (n - 1) := by
  change -(2 : Int) ^ (n - 1) ≤ ((i.setWidth n).signExtend 32).toInt ∧
    ((i.setWidth n).signExtend 32).toInt < (2 : Int) ^ (n - 1)
  rw [BitVec.toInt_signExtend_of_le (by simpa [I32.wordsize] using hle)]
  exact ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩

/-- `ValueDomain.range_is_sgn`. -/
theorem range_is_sgn (i : Int32) (n : Nat) (hn : 0 < n) (h : is_sgn n i) :
    -(2 : Int) ^ (n - 1) ≤ I32.signed i ∧
      I32.signed i < (2 : Int) ^ (n - 1) := by
  by_cases hlt : n < I32.wordsize
  · have hext : I32.sign_ext n i = i := (is_sgn_sign_ext n i hn).1 h
    simpa only [hext] using
      sign_ext_signed_range i n (Nat.le_of_lt hlt)
  · have hwide : I32.wordsize ≤ n := Nat.le_of_not_gt hlt
    have hexp : I32.wordsize - 1 ≤ n - 1 := by omega
    have hpNat : (2 : Nat) ^ (I32.wordsize - 1) ≤ 2 ^ (n - 1) :=
      Nat.pow_le_pow_right (by decide) hexp
    have hpInt : (2 : Int) ^ (I32.wordsize - 1) ≤ 2 ^ (n - 1) := by
      exact_mod_cast hpNat
    have hs := I32.signed_range i
    simp only [I32.wordsize] at hpInt
    simp only [I32.min_signed, I32.max_signed] at hs
    constructor <;> omega

private theorem setWidth_repr (z : Int) (n : Nat) (h : n ≤ I32.wordsize) :
    (I32.repr z).setWidth n = BitVec.ofInt n z := by
  apply BitVec.eq_of_toNat_eq
  simp only [I32.repr, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have hdNat : 2 ^ n ∣ (2 : Nat) ^ I32.wordsize := Nat.pow_dvd_pow 2 h
  have hdInt : ((2 ^ n : Nat) : Int) ∣
      (((2 : Nat) ^ I32.wordsize : Nat) : Int) := by
    exact_mod_cast hdNat
  have he := Int.emod_emod_of_dvd z hdInt
  have hne : (((2 : Nat) ^ I32.wordsize : Nat) : Int) ≠ 0 := by
    simp [I32.wordsize]
  calc
    (z % (((2 : Nat) ^ I32.wordsize : Nat) : Int)).toNat % 2 ^ n =
        ((z % (((2 : Nat) ^ I32.wordsize : Nat) : Int)) %
          (((2 : Nat) ^ n : Nat) : Int)).toNat := by
      rw [Int.toNat_emod (Int.emod_nonneg z hne) (Int.natCast_nonneg _),
        Int.toNat_natCast]
    _ = (z % (((2 : Nat) ^ n : Nat) : Int)).toNat :=
      congrArg Int.toNat he

/-- `ValueDomain.is_sgn_range`. -/
theorem is_sgn_range (z : Int) (n : Nat) (hn : 0 < n)
    (hrange : -(2 : Int) ^ (n - 1) ≤ z ∧ z < (2 : Int) ^ (n - 1)) :
    is_sgn n (I32.repr z) := by
  by_cases hwide : I32.wordsize ≤ n
  · exact is_sgn_mon (is_sgn_wordsize _) hwide
  · have hnle : n ≤ I32.wordsize := Nat.le_of_lt (Nat.lt_of_not_ge hwide)
    apply (is_sgn_sign_ext n (I32.repr z) hn).2
    rw [I32.sign_ext, setWidth_repr z n hnle]
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by simpa [I32.wordsize] using hnle),
      BitVec.toInt_ofInt]
    have hpow : (((2 : Nat) ^ n : Nat) : Int) =
        (2 : Int) ^ (n - 1) * 2 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      simp [Int.pow_succ]
    have hbmod : z.bmod ((2 : Nat) ^ n) = z := by
      apply Int.bmod_eq_of_le_mul_two
      · rw [hpow]
        omega
      · rw [hpow]
        omega
    rw [hbmod]
    have hpNat : (2 : Nat) ^ (n - 1) ≤ 2 ^ (I32.wordsize - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpInt : (2 : Int) ^ (n - 1) ≤
        (2 : Int) ^ (I32.wordsize - 1) := by
      exact_mod_cast hpNat
    have hp : (2 : Int) ^ (n - 1) ≤ 2147483648 := by
      simpa [I32.wordsize] using hpInt
    have hlo : I32.min_signed ≤ z := by
      change -2147483648 ≤ z
      omega
    have hhi : z ≤ I32.max_signed := by
      change z ≤ 2147483647
      omega
    exact (I32.signed_repr z hlo hhi).symm

private theorem sign_ext_is_sgn (i : Int32) (nbits : Nat) (hbits : 0 < nbits) :
    is_sgn nbits (I32.sign_ext nbits i) :=
  is_sign_ext_sgn i nbits nbits hbits hbits (Or.inr (Nat.le_refl _))

private theorem sign_ext_is_sgn_min {i : Int32} {n nbits : Nat}
    (hbits : 0 < nbits) (hn : 0 < n) (h : is_sgn n i) :
    is_sgn (min n nbits) (I32.sign_ext nbits i) := by
  by_cases hle : n ≤ nbits
  · rw [Nat.min_eq_left hle]
    exact is_sign_ext_sgn i nbits n hbits hn (Or.inl h)
  · have hrev : nbits ≤ n := Nat.le_of_not_ge hle
    rw [Nat.min_eq_right hrev]
    exact sign_ext_is_sgn i nbits hbits

/-- `ValueDomain.sign_ext_sound`. -/
theorem sign_ext_sound {bc : block_classification} (nbits : Nat)
    {v : Val} {x : aval} (h : vmatch bc v x) :
    vmatch bc (Val.sign_ext nbits v) (sign_ext nbits x) := by
  by_cases hzero : nbits = 0
  · subst nbits
    cases h <;> simp [Val.sign_ext, sign_ext, I32.sign_ext_below, provenance]
    all_goals constructor
    all_goals exact is_uns_zero_zero
  · have hbits : 0 < nbits := Nat.pos_of_ne_zero hzero
    cases h <;> simp [Val.sign_ext, sign_ext, hzero]
    all_goals try exact vmatch_sgn_undef _ _
    all_goals try exact vmatch_sgn _ _ _ (sign_ext_is_sgn _ nbits hbits)
    all_goals first
      | exact vmatch_sgn _ _ _
          (sign_ext_is_sgn_min hbits (by assumption) (by assumption))
      | skip
    all_goals try constructor
    all_goals try exact is_sign_ext_uns _ _ _ (by assumption) (by assumption)
    all_goals split
    all_goals try exact vmatch_sgn_undef _ _
    all_goals try exact vmatch_sgn _ _ _ (sign_ext_is_sgn _ nbits hbits)
    all_goals constructor
    all_goals exact is_sign_ext_uns _ _ _ (by assumption) (by assumption)

/-! ## Integer arithmetic operations -/

/-- `ValueDomain.neg`. -/
def neg : aval → aval
  | .I i => .I (I32.neg i)
  | .IU i => .IU (I32.neg i)
  | .Sgn p n => sgn p (n + 1)
  | x => ntop1 x

/-- `ValueDomain.add`. -/
def add : aval → aval → aval
  | .I i, .I j => .I (I32.add i j)
  | .I i, .IU j | .IU i, .I j | .IU i, .IU j => .IU (I32.add i j)
  | .I i, .Uns p n | .IU i, .Uns p n |
    .Uns p n, .I i | .Uns p n, .IU i => uns p (max n (usize i) + 1)
  | .I i, .Sgn p n | .IU i, .Sgn p n |
    .Sgn p n, .I i | .Sgn p n, .IU i => sgn p (max n (ssize i) + 1)
  | .Uns p₁ n₁, .Uns p₂ n₂ => uns (plub p₁ p₂) (max n₁ n₂ + 1)
  | .Sgn p₁ n₁, .Sgn p₂ n₂ => sgn (plub p₁ p₂) (max n₁ n₂ + 1)
  | .Uns p₁ n₁, .Sgn p₂ n₂ | .Sgn p₂ n₂, .Uns p₁ n₁ =>
      sgn (plub p₁ p₂) (max (n₁ + 1) n₂ + 1)
  | .Ptr p, .I i | .Ptr p, .IU i | .I i, .Ptr p | .IU i, .Ptr p =>
      .Ptr (if Archi.ptr64 then poffset p else padd p (POfs.of_int i))
  | .Ptr p, _ | _, .Ptr p => .Ptr (poffset p)
  | .Ifptr p, .I i | .Ifptr p, .IU i | .I i, .Ifptr p | .IU i, .Ifptr p =>
      .Ifptr (if Archi.ptr64 then poffset p else padd p (POfs.of_int i))
  | .Ifptr p, .Ifptr q => .Ifptr (plub (poffset p) (poffset q))
  | .Ifptr p, _ | _, .Ifptr p => .Ifptr (poffset p)
  | x, y => ntop2 x y

/-- `ValueDomain.sub`. -/
def sub : aval → aval → aval
  | .I i, .I j => .I (I32.sub i j)
  | .I i, .IU j | .IU i, .I j | .IU i, .IU j => .IU (I32.sub i j)
  | .I i, .Uns p n | .IU i, .Uns p n |
    .Uns p n, .I i | .Uns p n, .IU i =>
      sgn p (max (n + 1) (ssize i) + 1)
  | .I i, .Sgn p n | .IU i, .Sgn p n |
    .Sgn p n, .I i | .Sgn p n, .IU i => sgn p (max n (ssize i) + 1)
  | .Uns p₁ n₁, .Uns p₂ n₂ => sgn (plub p₁ p₂) (max n₁ n₂ + 1)
  | .Sgn p₁ n₁, .Sgn p₂ n₂ => sgn (plub p₁ p₂) (max n₁ n₂ + 1)
  | .Uns p₁ n₁, .Sgn p₂ n₂ | .Sgn p₂ n₂, .Uns p₁ n₁ =>
      sgn (plub p₁ p₂) (max (n₁ + 1) n₂ + 1)
  | .Ptr p, .I i | .Ptr p, .IU i =>
      if Archi.ptr64 then .Ifptr (poffset p)
      else .Ptr (psub p (POfs.of_int i))
  | .Ptr p, _ => .Ifptr (poffset p)
  | .Ifptr p, .I i | .Ifptr p, .IU i =>
      if Archi.ptr64 then .Ifptr (plub (poffset p) (provenance (.I i)))
      else .Ifptr (psub p (POfs.of_int i))
  | .Ifptr p, y => .Ifptr (plub (poffset p) (provenance y))
  | x, y => ntop2 x y

private theorem two_pow_mono {n m : Nat} (h : n ≤ m) :
    (2 : Int) ^ n ≤ 2 ^ m := by
  have hn : (2 : Nat) ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) h
  exact_mod_cast hn

private theorem neg_repr (i : Int32) :
    I32.neg i = I32.repr (-I32.signed i) := by
  change -i = BitVec.ofInt 32 (-i.toInt)
  rw [BitVec.ofInt_neg, BitVec.ofInt_toInt]

private theorem is_sgn_neg {i : Int32} {n : Nat} (hn : 0 < n)
    (hi : is_sgn n i) : is_sgn (n + 1) (I32.neg i) := by
  rw [neg_repr]
  apply is_sgn_range _ _ (by omega)
  have hr := range_is_sgn i n hn hi
  have hpEq : (2 : Int) ^ n = 2 ^ (n - 1) * 2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    simp [Int.pow_succ]
  have hpPos : 0 < (2 : Int) ^ (n - 1) := Int.pow_pos (by decide)
  have heq : n + 1 - 1 = n := by omega
  rw [heq, hpEq]
  omega

private theorem is_uns_add {i j : Int32} {n m : Nat}
    (hi : is_uns n i) (hj : is_uns m j) :
    is_uns (max n m + 1) (I32.add i j) := by
  rw [I32.add_unsigned]
  apply is_uns_range (I32.unsigned i + I32.unsigned j) (max n m + 1)
  · have ri := (range_is_uns i n hi).1
    have rj := (range_is_uns j m hj).1
    omega
  · have ri := range_is_uns i n hi
    have rj := range_is_uns j m hj
    have hin := two_pow_mono (show n ≤ max n m by omega)
    have him := two_pow_mono (show m ≤ max n m by omega)
    have hp : (2 : Int) ^ (max n m + 1) = 2 ^ (max n m) * 2 := by
      rw [Int.pow_succ]
    omega

private theorem is_sgn_add {i j : Int32} {n m : Nat}
    (hn : 0 < n) (hm : 0 < m) (hi : is_sgn n i) (hj : is_sgn m j) :
    is_sgn (max n m + 1) (I32.add i j) := by
  rw [I32.add_signed]
  apply is_sgn_range _ _ (by omega)
  have ri := range_is_sgn i n hn hi
  have rj := range_is_sgn j m hm hj
  have hk : 0 < max n m := by omega
  have hin := two_pow_mono (show n - 1 ≤ max n m - 1 by omega)
  have him := two_pow_mono (show m - 1 ≤ max n m - 1 by omega)
  have hp : (2 : Int) ^ (max n m) = 2 ^ (max n m - 1) * 2 := by
    calc
      (2 : Int) ^ (max n m) = 2 ^ ((max n m - 1) + 1) := by
        congr 1 <;> omega
      _ = 2 ^ (max n m - 1) * 2 := by rw [Int.pow_succ]
  have heq : max n m + 1 - 1 = max n m := by omega
  rw [heq, hp]
  omega

/-- `ValueDomain.neg_sound`. -/
theorem neg_sound {bc : block_classification} {v : Val} {x : aval}
    (h : vmatch bc v x) : vmatch bc (Val.neg v) (neg x) := by
  cases h <;> simp [Val.neg, neg, ntop1, provenance]
  all_goals first
    | constructor
    | exact vmatch_sgn_undef _ _
    | exact vmatch_sgn _ _ _ (is_sgn_neg (by assumption) (by assumption))

/-- `ValueDomain.add_sound`. -/
theorem add_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.add v w) (add x y) := by
  cases Archi.ptr64 <;> cases hx <;> cases hy <;>
    simp only [Val.add, add, ntop2, provenance, plub]
  all_goals first
    | exact vmatch_uns_undef _ _
    | exact vmatch_sgn_undef _ _
    | exact vmatch_uns _ _ _
        (by
          rw [Nat.max_comm]
          exact is_uns_add (is_uns_usize _) (by assumption))
    | exact vmatch_uns _ _ _
        (is_uns_add (by assumption) (is_uns_usize _))
    | exact vmatch_uns _ _ _ (is_uns_add (by assumption) (by assumption))
    | exact vmatch_sgn _ _ _
        (by
          rw [Nat.max_comm]
          exact is_sgn_add (ssize_pos _) (by assumption)
            (is_sgn_ssize _) (by assumption))
    | exact vmatch_sgn _ _ _
        (is_sgn_add (by assumption) (ssize_pos _)
          (by assumption) (is_sgn_ssize _))
    | exact vmatch_sgn _ _ _
        (is_sgn_add (by omega) (by omega) (by assumption) (by assumption))
    | exact vmatch_sgn _ _ _
        (is_sgn_add (by omega) (by omega)
          (is_uns_sgn (by assumption) (by omega)) (by assumption))
    | exact vmatch_sgn _ _ _
        (by
          rw [Nat.max_comm]
          exact is_sgn_add (by omega) (by omega)
            (by assumption) (is_uns_sgn (by assumption) (by omega)))
    | exact .vmatch_ptr _ _ _ (padd_sound _ (by assumption))
    | exact .vmatch_ptr _ _ _ (poffset_sound (by assumption))
    | exact .vmatch_ifptr_p _ _ _ (padd_sound _ (by assumption))
    | exact .vmatch_ifptr_p _ _ _ (poffset_sound (by assumption))
    | exact .vmatch_ifptr_p _ _ _
        (pmatch_ge (pge_lub_l _ _) (poffset_sound (by assumption)))
    | exact .vmatch_ifptr_p _ _ _
        (pmatch_ge (pge_lub_r _ _) (poffset_sound (by assumption)))
    | constructor

private theorem sub_repr32 (i j : Int32) :
    I32.sub i j = I32.repr (I32.unsigned i - I32.unsigned j) := by
  unfold I32.sub
  rw [BitVec.sub_eq_add_neg]
  simp [I32.repr, I32.unsigned, Int.sub_eq_add_neg,
    BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofNat_toNat]

private theorem is_sgn_sub_uns {i j : Int32} {n m : Nat}
    (hi : is_uns n i) (hj : is_uns m j) :
    is_sgn (max n m + 1) (I32.sub i j) := by
  rw [sub_repr32]
  apply is_sgn_range _ _ (by omega)
  have ri := range_is_uns i n hi
  have rj := range_is_uns j m hj
  have hin := two_pow_mono (show n ≤ max n m by omega)
  have him := two_pow_mono (show m ≤ max n m by omega)
  have heq : max n m + 1 - 1 = max n m := by omega
  rw [heq]
  omega

private theorem is_sgn_sub {i j : Int32} {n m : Nat}
    (hn : 0 < n) (hm : 0 < m) (hi : is_sgn n i) (hj : is_sgn m j) :
    is_sgn (max n m + 1) (I32.sub i j) := by
  rw [I32.sub_signed]
  apply is_sgn_range _ _ (by omega)
  have ri := range_is_sgn i n hn hi
  have rj := range_is_sgn j m hm hj
  have hk : 0 < max n m := by omega
  have hin := two_pow_mono (show n - 1 ≤ max n m - 1 by omega)
  have him := two_pow_mono (show m - 1 ≤ max n m - 1 by omega)
  have hp : (2 : Int) ^ (max n m) = 2 ^ (max n m - 1) * 2 := by
    calc
      (2 : Int) ^ (max n m) = 2 ^ ((max n m - 1) + 1) := by
        congr 1 <;> omega
      _ = 2 ^ (max n m - 1) * 2 := by rw [Int.pow_succ]
  have heq : max n m + 1 - 1 = max n m := by omega
  rw [heq, hp]
  omega

local macro "finish_sub_sound" : tactic =>
  `(tactic|
    (all_goals (repeat' first | split)
     all_goals first
       | contradiction
       | exact vmatch_sgn_undef _ _
       | exact vmatch_sgn _ _ _
           (by
             rw [Nat.max_comm]
             exact is_sgn_sub (ssize_pos _) (by omega)
               (is_sgn_ssize _) (is_uns_sgn (by assumption) (by omega)))
       | exact vmatch_sgn _ _ _
           (is_sgn_sub (by omega) (ssize_pos _)
             (is_uns_sgn (by assumption) (by omega)) (is_sgn_ssize _))
       | exact vmatch_sgn _ _ _
           (by
             rw [Nat.max_comm]
             exact is_sgn_sub (ssize_pos _) (by assumption)
               (is_sgn_ssize _) (by assumption))
       | exact vmatch_sgn _ _ _
           (is_sgn_sub (by assumption) (ssize_pos _)
             (by assumption) (is_sgn_ssize _))
       | exact vmatch_sgn _ _ _
           (is_sgn_sub_uns (by assumption) (by assumption))
       | exact vmatch_sgn _ _ _
           (is_sgn_sub (by omega) (by omega) (by assumption) (by assumption))
       | exact vmatch_sgn _ _ _
           (is_sgn_sub (by omega) (by omega)
             (is_uns_sgn (by assumption) (by omega)) (by assumption))
       | exact vmatch_sgn _ _ _
           (by
             rw [Nat.max_comm]
             exact is_sgn_sub (by omega) (by omega)
               (by assumption) (is_uns_sgn (by assumption) (by omega)))
       | exact .vmatch_ptr _ _ _ (psub_sound _ (by assumption))
       | exact .vmatch_ifptr_p _ _ _ (psub_sound _ (by assumption))
       | constructor))

private theorem sub_sound_rhs_undef {bc : block_classification}
    {v : Val} {x y : aval} (hx : vmatch bc v x) (hy : vmatch bc .Vundef y) :
    vmatch bc (Val.sub v .Vundef) (sub x y) := by
  cases hptr : Archi.ptr64 <;> cases x <;> cases y <;> cases hx <;> cases hy <;>
    simp only [Val.sub, sub, ntop2, provenance, plub, hptr,
      Bool.false_eq_true, if_false, if_true]
  finish_sub_sound

private theorem sub_sound_rhs_int {bc : block_classification}
    {v : Val} {x y : aval} (j : Int32) (hx : vmatch bc v x)
    (hy : vmatch bc (.Vint j) y) :
    vmatch bc (Val.sub v (.Vint j)) (sub x y) := by
  cases hptr : Archi.ptr64 <;> cases x <;> cases y <;> cases hx <;> cases hy <;>
    simp only [Val.sub, sub, ntop2, provenance, plub, hptr,
      Bool.false_eq_true, if_false, if_true]
  finish_sub_sound

private theorem sub_sound_rhs_long {bc : block_classification}
    {v : Val} {x y : aval} (j : Int64) (hx : vmatch bc v x)
    (hy : vmatch bc (.Vlong j) y) :
    vmatch bc (Val.sub v (.Vlong j)) (sub x y) := by
  cases hptr : Archi.ptr64 <;> cases x <;> cases y <;> cases hx <;> cases hy <;>
    simp only [Val.sub, sub, ntop2, provenance, plub]
  finish_sub_sound

private theorem sub_sound_rhs_float {bc : block_classification}
    {v : Val} {x y : aval} (j : Float) (hx : vmatch bc v x)
    (hy : vmatch bc (.Vfloat j) y) :
    vmatch bc (Val.sub v (.Vfloat j)) (sub x y) := by
  cases hptr : Archi.ptr64 <;> cases x <;> cases y <;> cases hx <;> cases hy <;>
    simp only [Val.sub, sub, ntop2, provenance, plub]
  finish_sub_sound

private theorem sub_sound_rhs_single {bc : block_classification}
    {v : Val} {x y : aval} (j : Float32') (hx : vmatch bc v x)
    (hy : vmatch bc (.Vsingle j) y) :
    vmatch bc (Val.sub v (.Vsingle j)) (sub x y) := by
  cases hptr : Archi.ptr64 <;> cases x <;> cases y <;> cases hx <;> cases hy <;>
    simp only [Val.sub, sub, ntop2, provenance, plub]
  finish_sub_sound

private theorem sub_sound_rhs_ptr {bc : block_classification}
    {v : Val} {x y : aval} (b : Block) (ofs : Ptrofs)
    (hx : vmatch bc v x) (hy : vmatch bc (.Vptr b ofs) y) :
    vmatch bc (Val.sub v (.Vptr b ofs)) (sub x y) := by
  cases hptr : Archi.ptr64 <;> cases x <;> cases y <;> cases hx <;> cases hy <;>
    simp only [Val.sub, sub, ntop2, provenance, plub, hptr,
      Bool.false_eq_true, if_false, if_true]
  finish_sub_sound

/-- `ValueDomain.sub_sound`. -/
theorem sub_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.sub v w) (sub x y) := by
  cases w with
  | Vundef => exact sub_sound_rhs_undef hx hy
  | Vint j => exact sub_sound_rhs_int j hx hy
  | Vlong j => exact sub_sound_rhs_long j hx hy
  | Vfloat j => exact sub_sound_rhs_float j hx hy
  | Vsingle j => exact sub_sound_rhs_single j hx hy
  | Vptr b ofs => exact sub_sound_rhs_ptr b ofs hx hy

/-- `ValueDomain.mul_base`. -/
def mul_base : aval → aval → aval
  | .Uns p n₁, .I n₂ | .Uns p n₁, .IU n₂ |
    .I n₂, .Uns p n₁ | .IU n₂, .Uns p n₁ => uns p (n₁ + usize n₂)
  | .Uns p₁ n₁, .Uns p₂ n₂ => uns (plub p₁ p₂) (n₁ + n₂)
  | .Sgn p n₁, .I n₂ | .Sgn p n₁, .IU n₂ |
    .I n₂, .Sgn p n₁ | .IU n₂, .Sgn p n₁ => sgn p (n₁ + ssize n₂)
  | .Sgn p₁ n₁, .Sgn p₂ n₂ => sgn (plub p₁ p₂) (n₁ + n₂)
  | .Uns p₁ n₁, .Sgn p₂ n₂ => sgn (plub p₁ p₂) ((n₁ + 1) + n₂)
  | .Sgn p₁ n₁, .Uns p₂ n₂ => sgn (plub p₁ p₂) (n₁ + (n₂ + 1))
  | x, y => ntop2 x y

private theorem mul_repr32 (i j : Int32) :
    I32.mul i j = I32.repr (I32.unsigned i * I32.unsigned j) := by
  simp [I32.mul, I32.repr, I32.unsigned, BitVec.ofInt_mul,
    BitVec.ofNat_toNat]

private theorem is_uns_mul {i j : Int32} {n m : Nat}
    (hi : is_uns n i) (hj : is_uns m j) :
    is_uns (n + m) (I32.mul i j) := by
  rw [mul_repr32]
  apply is_uns_range _ (n + m)
  · have ri := (range_is_uns i n hi).1
    have rj := (range_is_uns j m hj).1
    exact Int.mul_nonneg ri rj
  · have ri := range_is_uns i n hi
    have rj := range_is_uns j m hj
    rw [Int.pow_add]
    have hpn : 0 < (2 : Int) ^ n := Int.pow_pos (by decide)
    have hpm : 0 < (2 : Int) ^ m := Int.pow_pos (by decide)
    by_cases hj0 : I32.unsigned j = 0
    · rw [hj0, Int.mul_zero]
      exact Int.mul_pos hpn hpm
    · have hjpos : 0 < I32.unsigned j := by omega
      exact Int.lt_trans (Int.mul_lt_mul_of_pos_right ri.2 hjpos)
        (Int.mul_lt_mul_of_pos_left rj.2 hpn)

private theorem signed_mul_range {a b A B : Int}
    (hA : 0 < A) (hB : 0 < B)
    (ha : -A ≤ a ∧ a < A) (hb : -B ≤ b ∧ b < B) :
    -(A * B * 2) ≤ a * b ∧ a * b < A * B * 2 := by
  have hAB : 0 < A * B := Int.mul_pos hA hB
  by_cases ha0 : 0 ≤ a
  · by_cases hb0 : 0 ≤ b
    · have hab0 : 0 ≤ a * b := Int.mul_nonneg ha0 hb0
      by_cases hbz : b = 0
      · subst b
        simp
        omega
      · have hbp : 0 < b := by omega
        have h₁ : a * b < A * b := Int.mul_lt_mul_of_pos_right ha.2 hbp
        have h₂ : A * b < A * B := Int.mul_lt_mul_of_pos_left hb.2 hA
        constructor <;> omega
    · have hbnonpos : b ≤ 0 := by omega
      have habnonpos : a * b ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos ha0 hbnonpos
      have h₁ : -(A * B) ≤ A * b := by
        rw [← Int.mul_neg]
        exact Int.mul_le_mul_of_nonneg_left hb.1 (Int.le_of_lt hA)
      have h₂ : A * b ≤ a * b :=
        Int.mul_le_mul_of_nonpos_right (by omega) hbnonpos
      constructor <;> omega
  · have hanonpos : a ≤ 0 := by omega
    by_cases hb0 : 0 ≤ b
    · have habnonpos : a * b ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg hanonpos hb0
      have h₁ : -(A * B) ≤ a * B := by
        rw [← Int.neg_mul]
        exact Int.mul_le_mul_of_nonneg_right ha.1 (Int.le_of_lt hB)
      have h₂ : a * B ≤ a * b :=
        Int.mul_le_mul_of_nonpos_left hanonpos (by omega)
      constructor <;> omega
    · have hap : 0 < -a := by omega
      have hbp : 0 < -b := by omega
      have h₁ : (-a) * (-b) ≤ A * (-b) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hbp)
      have h₂ : A * (-b) ≤ A * B :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hA)
      have habpos : 0 < a * b := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
      rw [Int.neg_mul_neg] at h₁
      constructor <;> omega

private theorem is_sgn_mul {i j : Int32} {n m : Nat}
    (hn : 0 < n) (hm : 0 < m) (hi : is_sgn n i) (hj : is_sgn m j) :
    is_sgn (n + m) (I32.mul i j) := by
  rw [I32.mul_signed]
  apply is_sgn_range _ _ (by omega)
  have ri := range_is_sgn i n hn hi
  have rj := range_is_sgn j m hm hj
  have hpow : (2 : Int) ^ (n + m - 1) =
      (2 : Int) ^ (n - 1) * (2 : Int) ^ (m - 1) * 2 := by
    calc
      (2 : Int) ^ (n + m - 1) = 2 ^ ((n - 1) + (m - 1) + 1) := by
        congr 1 <;> omega
      _ = (2 : Int) ^ ((n - 1) + (m - 1)) * 2 := by
        rw [Int.pow_succ]
      _ = (2 : Int) ^ (n - 1) * 2 ^ (m - 1) * 2 := by
        rw [Int.pow_add]
  rw [hpow]
  have hpn : 0 < (2 : Int) ^ (n - 1) := Int.pow_pos (by decide)
  have hpm : 0 < (2 : Int) ^ (m - 1) := Int.pow_pos (by decide)
  exact signed_mul_range hpn hpm ri rj

/-- `ValueDomain.mul_base_sound`. -/
theorem mul_base_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.mul v w) (mul_base x y) := by
  cases hx <;> cases hy <;>
    simp only [Val.mul, mul_base, ntop2, provenance, plub]
  all_goals first
    | exact vmatch_uns_undef _ _
    | exact vmatch_sgn_undef _ _
    | exact vmatch_uns _ _ _
        (is_uns_mul (by assumption) (is_uns_usize _))
    | exact vmatch_uns _ _ _
        (by
          rw [Nat.add_comm]
          exact is_uns_mul (is_uns_usize _) (by assumption))
    | exact vmatch_uns _ _ _ (is_uns_mul (by assumption) (by assumption))
    | exact vmatch_sgn _ _ _
        (is_sgn_mul (by assumption) (ssize_pos _)
          (by assumption) (is_sgn_ssize _))
    | exact vmatch_sgn _ _ _
        (by
          rw [Nat.add_comm]
          exact is_sgn_mul (ssize_pos _) (by assumption)
            (is_sgn_ssize _) (by assumption))
    | exact vmatch_sgn _ _ _
        (is_sgn_mul (by omega) (by omega) (by assumption) (by assumption))
    | exact vmatch_sgn _ _ _
        (is_sgn_mul (by omega) (by assumption)
          (is_uns_sgn (by assumption) (by omega)) (by assumption))
    | exact vmatch_sgn _ _ _
        (is_sgn_mul (by assumption) (by omega)
          (by assumption) (is_uns_sgn (by assumption) (by omega)))
    | constructor

/-- `ValueDomain.mul`. -/
def mul : aval → aval → aval
  | .I i₁, .I i₂ => .I (I32.mul i₁ i₂)
  | .IU i₁, .I i₂ | .I i₁, .IU i₂ | .IU i₁, .IU i₂ =>
      .IU (I32.mul i₁ i₂)
  | x, y =>
      if vincl x (.Uns .Ptop 0) || vincl y (.Uns .Ptop 0)
      then .IU I32.zero
      else mul_base x y

/-- `ValueDomain.mul_sound`. -/
theorem mul_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.mul v w) (mul x y) := by
  have hzero_mul (i : Int32) : I32.mul I32.zero i = I32.zero := by
    rw [I32.mul_commut, I32.mul_zero]
  have hdefault : vmatch bc (Val.mul v w)
      (if vincl x (.Uns .Ptop 0) || vincl y (.Uns .Ptop 0)
       then .IU I32.zero else mul_base x y) := by
    split
    case isTrue hinc =>
      rw [Bool.or_eq_true] at hinc
      rcases hinc with hleft | hright
      · have hz := vmatch_Uns_0
          (vmatch_ge (vincl_ge hleft) hx : vmatch bc v (.Uns .Ptop 0))
        rcases hz with rfl | rfl
        · simp only [Val.mul]
          exact .vmatch_iu_undef _
        · cases w <;> simp [Val.mul, hzero_mul] <;> constructor
      · have hz := vmatch_Uns_0
          (vmatch_ge (vincl_ge hright) hy : vmatch bc w (.Uns .Ptop 0))
        rcases hz with rfl | rfl
        · simp only [Val.mul]
          exact .vmatch_iu_undef _
        · cases v <;> simp [Val.mul, I32.mul_zero] <;> constructor
    case isFalse => exact mul_base_sound hx hy
  cases hx <;> cases hy <;> simp only [mul]
  all_goals first | constructor | exact hdefault

private theorem nat_div_lt_pow_sub_log2 {a d n : Nat} (hd : 0 < d)
    (ha : a < 2 ^ n) : a / d < 2 ^ (n - d.log2) := by
  rw [Nat.div_lt_iff_lt_mul hd]
  by_cases hlog : d.log2 ≤ n
  · calc
      a < 2 ^ n := ha
      _ = 2 ^ (n - d.log2) * 2 ^ d.log2 := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hlog]
      _ ≤ 2 ^ (n - d.log2) * d :=
        Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt hd))
  · have hlt : n < d.log2 := Nat.lt_of_not_ge hlog
    calc
      a < 2 ^ n := ha
      _ < 2 ^ d.log2 :=
        (Nat.pow_lt_pow_iff_right (by decide)).mpr hlt
      _ ≤ d := Nat.log2_self_le (Nat.ne_of_gt hd)
      _ = 2 ^ (n - d.log2) * d := by
        simp [Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)]

private theorem signed_product_range {i j : Int32} {n m : Nat}
    (hn : 0 < n) (hm : 0 < m) (hi : is_sgn n i) (hj : is_sgn m j) :
    -(2 : Int) ^ (n + m - 1) ≤ I32.signed i * I32.signed j ∧
      I32.signed i * I32.signed j < (2 : Int) ^ (n + m - 1) := by
  have ri := range_is_sgn i n hn hi
  have rj := range_is_sgn j m hm hj
  have hpow : (2 : Int) ^ (n + m - 1) =
      (2 : Int) ^ (n - 1) * (2 : Int) ^ (m - 1) * 2 := by
    calc
      (2 : Int) ^ (n + m - 1) = 2 ^ ((n - 1) + (m - 1) + 1) := by
        congr 1 <;> omega
      _ = (2 : Int) ^ ((n - 1) + (m - 1)) * 2 := by
        rw [Int.pow_succ]
      _ = (2 : Int) ^ (n - 1) * 2 ^ (m - 1) * 2 := by
        rw [Int.pow_add]
  rw [hpow]
  exact signed_mul_range (Int.pow_pos (by decide)) (Int.pow_pos (by decide)) ri rj

private theorem signed_high_scale (s : Nat) :
    (2 : Int) ^ (s - 1) ≤
      (2 : Int) ^ (max 1 (s - I32.wordsize) - 1) * I32.modulus := by
  have hmod : I32.modulus = (2 : Int) ^ I32.wordsize := by decide
  rw [hmod]
  by_cases hlarge : I32.wordsize + 1 ≤ s
  · have hmax : max 1 (s - I32.wordsize) = s - I32.wordsize := by
      exact Nat.max_eq_right (by omega)
    rw [hmax, ← Int.pow_add]
    apply Int.le_of_eq
    congr 1 <;> omega
  · have hexp : max 1 (s - I32.wordsize) - 1 = 0 := by
      simp only [I32.wordsize] at *
      omega
    rw [hexp, Int.pow_zero, Int.one_mul]
    have hpNat : (2 : Nat) ^ (s - 1) ≤ 2 ^ I32.wordsize :=
      Nat.pow_le_pow_right (by decide) (by
        simp only [I32.wordsize] at *
        omega)
    exact_mod_cast hpNat

private theorem is_sgn_mulhs {i j : Int32} {n m : Nat}
    (hn : 0 < n) (hm : 0 < m) (hi : is_sgn n i) (hj : is_sgn m j) :
    is_sgn (max 1 (n + m - I32.wordsize)) (I32.mulhs i j) := by
  unfold I32.mulhs
  apply is_sgn_range _ _ (by omega)
  have hprod := signed_product_range hn hm hi hj
  have hscale := signed_high_scale (n + m)
  rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt I32.modulus_pos)]
  constructor
  · apply Int.le_ediv_of_mul_le I32.modulus_pos
    rw [Int.neg_mul]
    omega
  · apply Int.ediv_lt_of_lt_mul I32.modulus_pos
    exact Int.lt_of_lt_of_le hprod.2 hscale

/-- `ValueDomain.mulhs_base`. -/
def mulhs_base (v w : aval) : aval :=
  sgn (plub (provenance v) (provenance w))
    (srange v + srange w - I32.wordsize)

/-- `ValueDomain.mulhs_base_sound`. -/
theorem mulhs_base_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.mulhs v w) (mulhs_base x y) := by
  cases v <;> cases w <;> simp only [Val.mulhs, mulhs_base]
  all_goals try exact vmatch_sgn_undef _ _
  rename_i i j
  have hsx := srange_sound hx
  have hsy := srange_sound hy
  exact vmatch_sgn' _ _ _ (is_sgn_mulhs hsx.1 hsy.1 hsx.2 hsy.2)

private theorem mulhs_zero_left (i : Int32) :
    I32.mulhs I32.zero i = I32.zero := by
  unfold I32.mulhs
  rw [I32.signed_zero, Int.zero_mul, Int.zero_fdiv]
  rfl

private theorem mulhs_zero_right (i : Int32) :
    I32.mulhs i I32.zero = I32.zero := by
  unfold I32.mulhs
  rw [I32.signed_zero, Int.mul_zero, Int.zero_fdiv]
  rfl

private def mulhs_default (x y : aval) : aval :=
  if vincl x (.Uns .Ptop 0) || vincl y (.Uns .Ptop 0)
  then .IU I32.zero
  else mulhs_base x y

private theorem mulhs_default_sound {bc : block_classification}
    {v w : Val} {x y : aval} (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.mulhs v w) (mulhs_default x y) := by
  unfold mulhs_default
  split
  case isTrue hinc =>
    rw [Bool.or_eq_true] at hinc
    rcases hinc with hleft | hright
    · have hz := vmatch_Uns_0
        (vmatch_ge (vincl_ge hleft) hx : vmatch bc v (.Uns .Ptop 0))
      rcases hz with rfl | rfl
      · simp only [Val.mulhs]
        exact .vmatch_iu_undef _
      · cases w <;> simp [Val.mulhs, mulhs_zero_left] <;> constructor
    · have hz := vmatch_Uns_0
        (vmatch_ge (vincl_ge hright) hy : vmatch bc w (.Uns .Ptop 0))
      rcases hz with rfl | rfl
      · simp only [Val.mulhs]
        exact .vmatch_iu_undef _
      · cases v <;> simp [Val.mulhs, mulhs_zero_right] <;> constructor
  case isFalse => exact mulhs_base_sound hx hy

/-- `ValueDomain.mulhs`. -/
def mulhs : aval → aval → aval
  | .I i₁, .I i₂ => .I (I32.mulhs i₁ i₂)
  | .IU i₁, .I i₂ | .I i₁, .IU i₂ | .IU i₁, .IU i₂ =>
      .IU (I32.mulhs i₁ i₂)
  | x, y => mulhs_default x y

/-- `ValueDomain.mulhs_sound`. -/
theorem mulhs_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.mulhs v w) (mulhs x y) := by
  have hdefault := mulhs_default_sound hx hy
  cases x <;> try (simpa only [mulhs] using hdefault)
  all_goals cases y <;> try (simpa only [mulhs] using hdefault)
  all_goals cases hx <;> cases hy <;>
    simp only [mulhs, Val.mulhs] <;> constructor

private theorem mulhu_repr (i j : Int32) :
    I32.mulhu i j = I32.repr
      (Int.ofNat ((i.toNat * j.toNat) / (2 ^ I32.wordsize))) := by
  unfold I32.mulhu
  congr 1
  symm
  simpa [I32.unsigned, I32.modulus, I32.wordsize] using
    (Int.ofNat_fdiv (i.toNat * j.toNat) (2 ^ I32.wordsize))

private theorem is_uns_mulhu {i j : Int32} {n m : Nat}
    (hi : is_uns n i) (hj : is_uns m j) :
    is_uns (n + m - I32.wordsize) (I32.mulhu i j) := by
  rw [mulhu_repr]
  apply is_uns_range
  · exact Int.natCast_nonneg _
  · have ri := (range_is_uns i n hi).2
    have rj := (range_is_uns j m hj).2
    have rinat : i.toNat < 2 ^ n := by
      apply Int.ofNat_lt.mp
      simpa [I32.unsigned] using ri
    have rjnat : j.toNat < 2 ^ m := by
      apply Int.ofNat_lt.mp
      simpa [I32.unsigned] using rj
    have hprod : i.toNat * j.toNat < 2 ^ (n + m) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt rinat rjnat
    have hdiv := nat_div_lt_pow_sub_log2
      (a := i.toNat * j.toNat) (d := 2 ^ I32.wordsize)
      (n := n + m) (Nat.pow_pos (by decide)) hprod
    simpa [Nat.log2_two_pow] using Int.ofNat_lt.mpr hdiv

/-- `ValueDomain.mulhu_base`. -/
def mulhu_base (v w : aval) : aval :=
  uns (plub (provenance v) (provenance w))
    (urange v + urange w - I32.wordsize)

/-- `ValueDomain.mulhu_base_sound`. -/
theorem mulhu_base_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.mulhu v w) (mulhu_base x y) := by
  cases v <;> cases w <;> simp only [Val.mulhu, mulhu_base]
  all_goals try exact vmatch_uns_undef _ _
  rename_i i j
  exact vmatch_uns _ _ _ (is_uns_mulhu (urange_sound hx) (urange_sound hy))

private theorem mulhu_zero_left (i : Int32) :
    I32.mulhu I32.zero i = I32.zero := by
  unfold I32.mulhu
  rw [I32.unsigned_zero, Int.zero_mul, Int.zero_fdiv]
  rfl

private theorem mulhu_zero_right (i : Int32) :
    I32.mulhu i I32.zero = I32.zero := by
  unfold I32.mulhu
  rw [I32.unsigned_zero, Int.mul_zero, Int.zero_fdiv]
  rfl

private theorem mulhu_one_left (i : Int32) :
    I32.mulhu I32.one i = I32.zero := by
  unfold I32.mulhu
  rw [I32.unsigned_one, Int.one_mul,
    Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt I32.modulus_pos),
    Int.ediv_eq_zero_of_lt (I32.unsigned_range i).1 (I32.unsigned_range i).2]
  rfl

private theorem mulhu_one_right (i : Int32) :
    I32.mulhu i I32.one = I32.zero := by
  unfold I32.mulhu
  rw [I32.unsigned_one, Int.mul_one,
    Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt I32.modulus_pos),
    Int.ediv_eq_zero_of_lt (I32.unsigned_range i).1 (I32.unsigned_range i).2]
  rfl

private def mulhu_default (x y : aval) : aval :=
  if vincl x (.Uns .Ptop 1) || vincl y (.Uns .Ptop 1)
  then .IU I32.zero
  else mulhu_base x y

private theorem mulhu_default_sound {bc : block_classification}
    {v w : Val} {x y : aval} (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.mulhu v w) (mulhu_default x y) := by
  unfold mulhu_default
  split
  case isTrue hinc =>
    rw [Bool.or_eq_true] at hinc
    rcases hinc with hleft | hright
    · have hz := vmatch_Uns_1
        (vmatch_ge (vincl_ge hleft) hx : vmatch bc v (.Uns .Ptop 1))
      rcases hz with rfl | rfl | rfl
      · simp only [Val.mulhu]
        exact .vmatch_iu_undef _
      · cases w <;> simp [Val.mulhu, mulhu_zero_left] <;> constructor
      · cases w <;> simp [Val.mulhu, mulhu_one_left] <;> constructor
    · have hz := vmatch_Uns_1
        (vmatch_ge (vincl_ge hright) hy : vmatch bc w (.Uns .Ptop 1))
      rcases hz with rfl | rfl | rfl
      · simp only [Val.mulhu]
        exact .vmatch_iu_undef _
      · cases v <;> simp [Val.mulhu, mulhu_zero_right] <;> constructor
      · cases v <;> simp [Val.mulhu, mulhu_one_right] <;> constructor
  case isFalse => exact mulhu_base_sound hx hy

/-- `ValueDomain.mulhu`. -/
def mulhu : aval → aval → aval
  | .I i₁, .I i₂ => .I (I32.mulhu i₁ i₂)
  | .I i₁, .IU i₂ | .IU i₁, .I i₂ | .IU i₁, .IU i₂ =>
      .IU (I32.mulhu i₁ i₂)
  | x, y => mulhu_default x y

/-- `ValueDomain.mulhu_sound`. -/
theorem mulhu_sound {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.mulhu v w) (mulhu x y) := by
  have hdefault := mulhu_default_sound hx hy
  cases x <;> try (simpa only [mulhu] using hdefault)
  all_goals cases y <;> try (simpa only [mulhu] using hdefault)
  all_goals cases hx <;> cases hy <;>
    simp only [mulhu, Val.mulhu] <;> constructor

/-- `ValueDomain.shrx`. -/
def shrx : aval → aval → aval
  | .I i, .I j => if I32.ltu j (I32.repr 31) then .I (I32.shrx i j) else ntop
  | x, _ => ntop1 x

/-- `ValueDomain.shrx_sound`. -/
theorem shrx_sound {bc : block_classification} {v w u : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y)
    (hu : Val.shrx v w = some u) : vmatch bc u (shrx x y) := by
  cases v <;> cases w <;> simp [Val.shrx] at hu
  rcases hu with ⟨hcond, hu⟩
  subst u
  cases hx <;> cases hy <;> simp [shrx, hcond] <;> constructor

private theorem natAbs_signed_lt_pow (i : Int32) (n : Nat) (hn : 0 < n)
    (hi : is_sgn n i) : (I32.signed i).natAbs < 2 ^ n := by
  have hrange := range_is_sgn i n hn hi
  have hpow : (2 : Int) ^ (n - 1) < (2 : Int) ^ n := by
    have hpos : 0 < (2 : Int) ^ (n - 1) := Int.pow_pos (by decide)
    calc
      (2 : Int) ^ (n - 1) < 2 ^ (n - 1) * 2 := by omega
      _ = 2 ^ ((n - 1) + 1) := (Int.pow_succ _ _).symm
      _ = 2 ^ n := by congr 1 <;> omega
  apply Int.ofNat_lt.mp
  by_cases hnonneg : 0 ≤ I32.signed i
  · rw [Int.ofNat_natAbs_of_nonneg hnonneg]
    simpa using (show I32.signed i < (2 : Int) ^ n by omega)
  · rw [Int.ofNat_natAbs_of_nonpos (by omega)]
    simpa using (show -I32.signed i < (2 : Int) ^ n by omega)

private theorem is_sgn_divs (i j : Int32) (hj : j ≠ I32.zero) (n : Nat)
    (hn : 0 < n) (hi : is_sgn n i) :
    is_sgn (max 1 (n + 1 - (I32.signed j).natAbs.log2)) (I32.divs i j) := by
  rw [I32.divs_signed]
  apply is_sgn_range _ _ (by omega)
  have hjne : I32.signed j ≠ 0 := by
    intro hz
    apply hj
    rw [← I32.repr_signed j, hz]
    rfl
  have hjpos : 0 < (I32.signed j).natAbs := Int.natAbs_pos.mpr hjne
  have hirange := natAbs_signed_lt_pow i n hn hi
  have hdiv := nat_div_lt_pow_sub_log2 hjpos hirange
  have hdiv' : ((I32.signed i).tdiv (I32.signed j)).natAbs <
      2 ^ (n - (I32.signed j).natAbs.log2) := by
    rw [Int.natAbs_tdiv]
    change (I32.signed i).natAbs / (I32.signed j).natAbs < _
    exact hdiv
  have hexp : max 1 (n + 1 - (I32.signed j).natAbs.log2) - 1 =
      n - (I32.signed j).natAbs.log2 := by omega
  rw [hexp]
  have hdivInt :
      (Int.ofNat ((I32.signed i).tdiv (I32.signed j)).natAbs) <
        (2 : Int) ^ (n - (I32.signed j).natAbs.log2) := by
    simpa using Int.ofNat_lt.mpr hdiv'
  have hupper : (I32.signed i).tdiv (I32.signed j) ≤
      Int.ofNat ((I32.signed i).tdiv (I32.signed j)).natAbs :=
    Int.le_natAbs
  have hlower : -Int.ofNat ((I32.signed i).tdiv (I32.signed j)).natAbs ≤
      (I32.signed i).tdiv (I32.signed j) := by
    have h := Int.neg_le_neg
      (Int.le_natAbs (a := -((I32.signed i).tdiv (I32.signed j))))
    simpa using h
  constructor <;> omega

/-- `ValueDomain.divs`. -/
def divs [CompilerOptions] : aval → aval → aval
  | .I i₁, .I i₂ | .I i₁, .IU i₂ | .IU i₁, .I i₂ |
    .IU i₁, .IU i₂ =>
      if I32.eq i₂ I32.zero ||
          (I32.eq i₁ (I32.repr I32.min_signed) && I32.eq i₂ I32.mone)
      then if va_strict () then .Vbot else ntop
      else .I (I32.divs i₁ i₂)
  | x, .I i₂ | x, .IU i₂ =>
      if I32.eq i₂ I32.zero then
        if va_strict () then .Vbot else ntop
      else
        sgn (provenance x)
          (srange x + 1 - (I32.signed i₂).natAbs.log2)
  | x, y => ntop2 x y

/-- `ValueDomain.divs_sound`. -/
theorem divs_sound [CompilerOptions] {bc : block_classification}
    {v w u : Val} {x y : aval} (hx : vmatch bc v x) (hy : vmatch bc w y)
    (hu : Val.divs v w = some u) : vmatch bc u (divs x y) := by
  cases v <;> cases w <;> simp [Val.divs] at hu
  rename_i i j
  rcases hu with ⟨hcond, hu⟩
  have hzero : I32.eq j I32.zero = false := by
    exact hcond.1
  have hpair : ¬ (I32.eq i (I32.repr I32.min_signed) = true ∧
      I32.eq j I32.mone = true) := by
    intro ht
    exact Bool.noConfusion ((hcond.2 ht.1).symm.trans ht.2)
  have hj : j ≠ I32.zero := by
    intro heq
    subst j
    rw [I32.eq_true] at hzero
    contradiction
  subst u
  have hs := srange_sound hx
  have hdiv := is_sgn_divs i j hj (srange x) hs.1 hs.2
  cases hx <;> cases hy <;> simp [divs, hzero, hpair]
  all_goals first
    | constructor
    | exact vmatch_sgn' _ _ _ hdiv

private theorem is_uns_divu (i j : Int32) (hj : j ≠ I32.zero) (n : Nat)
    (hi : is_uns n i) : is_uns (n - j.toNat.log2) (I32.divu i j) := by
  rw [← I32.repr_unsigned (I32.divu i j)]
  apply is_uns_range
  · exact (I32.unsigned_range _).1
  · have hjnat : 0 < j.toNat := by
      by_cases hzero : j.toNat = 0
      · exfalso
        apply hj
        apply BitVec.eq_of_toNat_eq
        simpa [I32.zero]
      · omega
    have hirange := (range_is_uns i n hi).2
    have hinat : i.toNat < 2 ^ n := by
      apply Int.ofNat_lt.mp
      simpa [I32.unsigned] using hirange
    have hdiv := nat_div_lt_pow_sub_log2 hjnat hinat
    have hdivInt : (Int.ofNat (i.toNat / j.toNat)) <
        (2 : Int) ^ (n - j.toNat.log2) := by
      simpa using Int.ofNat_lt.mpr hdiv
    simpa [I32.divu, I32.unsigned, BitVec.toNat_udiv] using hdivInt

/-- `ValueDomain.divu`. -/
def divu [CompilerOptions] : aval → aval → aval
  | x, .I i₂ | x, .IU i₂ =>
      if I32.eq i₂ I32.zero then
        if va_strict () then .Vbot else ntop
      else
        match x with
        | .I i₁ | .IU i₁ => .I (I32.divu i₁ i₂)
        | _ => uns (provenance x) (urange x - i₂.toNat.log2)
  | x, y => ntop2 x y

/-- `ValueDomain.divu_sound`. -/
theorem divu_sound [CompilerOptions] {bc : block_classification}
    {v w u : Val} {x y : aval} (hx : vmatch bc v x) (hy : vmatch bc w y)
    (hu : Val.divu v w = some u) : vmatch bc u (divu x y) := by
  cases v <;> cases w <;> simp [Val.divu] at hu
  rename_i i j
  rcases hu with ⟨hzero, hu⟩
  have hj : j ≠ I32.zero := by
    intro heq
    subst j
    rw [I32.eq_true] at hzero
    contradiction
  subst u
  have hdiv := is_uns_divu i j hj (urange x) (urange_sound hx)
  cases hx <;> cases hy <;> simp [divu, hzero]
  all_goals first
    | constructor
    | exact vmatch_uns _ _ _ hdiv

private theorem is_uns_modu (i j : Int32) (hj : j ≠ I32.zero) :
    is_uns (usize j) (I32.modu i j) := by
  rw [← I32.repr_unsigned (I32.modu i j)]
  apply is_uns_range
  · exact (I32.unsigned_range _).1
  · have hjnat : 0 < j.toNat := by
      by_cases hzero : j.toNat = 0
      · exfalso
        apply hj
        apply BitVec.eq_of_toNat_eq
        simpa [I32.zero]
      · omega
    have hmod := Nat.mod_lt i.toNat hjnat
    have hmodInt : (Int.ofNat (i.toNat % j.toNat)) < Int.ofNat j.toNat := by
      exact Int.ofNat_lt.mpr hmod
    have hjrange := (range_is_uns j (usize j) (is_uns_usize j)).2
    have hlt : (Int.ofNat (i.toNat % j.toNat)) < (2 : Int) ^ usize j :=
      Int.lt_trans hmodInt hjrange
    simpa [I32.modu, I32.unsigned, BitVec.toNat_umod] using hlt

/-- `ValueDomain.modu`. -/
def modu [CompilerOptions] : aval → aval → aval
  | .I i₁, .I i₂ | .I i₁, .IU i₂ | .IU i₁, .I i₂ |
    .IU i₁, .IU i₂ =>
      if I32.eq i₂ I32.zero then
        if va_strict () then .Vbot else ntop
      else .I (I32.modu i₁ i₂)
  | x, .I i₂ | x, .IU i₂ => uns (provenance x) (usize i₂)
  | x, y => ntop2 x y

/-- `ValueDomain.modu_sound`. -/
theorem modu_sound [CompilerOptions] {bc : block_classification}
    {v w u : Val} {x y : aval} (hx : vmatch bc v x) (hy : vmatch bc w y)
    (hu : Val.modu v w = some u) : vmatch bc u (modu x y) := by
  cases v <;> cases w <;> simp [Val.modu] at hu
  rename_i i j
  rcases hu with ⟨hzero, hu⟩
  have hj : j ≠ I32.zero := by
    intro heq
    subst j
    rw [I32.eq_true] at hzero
    contradiction
  subst u
  cases hx <;> cases hy <;> simp [modu, hzero]
  all_goals first
    | constructor
    | exact vmatch_uns _ _ _ (is_uns_modu _ _ hj)

private theorem is_sgn_mods (i j : Int32) (hj : j ≠ I32.zero) :
    is_sgn (ssize j) (I32.mods i j) := by
  rw [← I32.repr_signed (I32.mods i j)]
  apply is_sgn_range _ _ (ssize_pos j)
  have hjrange := range_is_sgn j (ssize j) (ssize_pos j) (is_sgn_ssize j)
  have hjne : I32.signed j ≠ 0 := by
    intro hz
    apply hj
    rw [← I32.repr_signed j, hz]
    rfl
  simp only [I32.signed, I32.mods, BitVec.toInt_srem]
  by_cases hjpos : 0 < I32.signed j
  · have hlo := Int.lt_tmod_of_pos (I32.signed i) hjpos
    have hhi := Int.tmod_lt_of_pos (I32.signed i) hjpos
    simp only [I32.signed] at hjrange hjne hjpos hlo hhi
    omega
  · have hneg : 0 < -I32.signed j := by omega
    have hlo := Int.lt_tmod_of_pos (I32.signed i) hneg
    have hhi := Int.tmod_lt_of_pos (I32.signed i) hneg
    rw [Int.tmod_neg] at hlo hhi
    simp only [I32.signed] at hjrange hjne hjpos hneg hlo hhi
    omega

/-- `ValueDomain.mods`. -/
def mods [CompilerOptions] : aval → aval → aval
  | .I i₁, .I i₂ | .I i₁, .IU i₂ | .IU i₁, .I i₂ |
    .IU i₁, .IU i₂ =>
      if I32.eq i₂ I32.zero ||
          (I32.eq i₁ (I32.repr I32.min_signed) && I32.eq i₂ I32.mone)
      then if va_strict () then .Vbot else ntop
      else .I (I32.mods i₁ i₂)
  | x, .I i₂ | x, .IU i₂ => sgn (provenance x) (ssize i₂)
  | x, y => ntop2 x y

/-- `ValueDomain.mods_sound`. -/
theorem mods_sound [CompilerOptions] {bc : block_classification}
    {v w u : Val} {x y : aval} (hx : vmatch bc v x) (hy : vmatch bc w y)
    (hu : Val.mods v w = some u) : vmatch bc u (mods x y) := by
  cases v <;> cases w <;> simp [Val.mods] at hu
  rename_i i j
  rcases hu with ⟨hcond, hu⟩
  have hz : (I32.eq j I32.zero ||
      (I32.eq i (I32.repr I32.min_signed) && I32.eq j I32.mone)) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    rw [Bool.or_eq_true] at ht
    rcases ht with ht | ht
    · simp_all
    · rw [Bool.and_eq_true] at ht
      exact Bool.noConfusion ((hcond.2 ht.1).symm.trans ht.2)
  have hj : j ≠ I32.zero := by
    intro heq
    subst j
    rw [I32.eq_true] at hcond
    contradiction
  subst u
  cases hx <;> cases hy <;> simp [mods, hz]
  all_goals first
    | constructor
    | exact vmatch_sgn _ _ _ (is_sgn_mods _ _ hj)

/-! ## Partial numeric conversions -/

/-- `ValueDomain.intoffloat`. -/
def intoffloat [CompilerOptions] : aval → aval
  | .F f =>
      match Float.to_int f with
      | some i => .I i
      | none => if va_strict () then .Vbot else ntop
  | x => ntop1 x

/-- `ValueDomain.intoffloat_sound`. -/
theorem intoffloat_sound [CompilerOptions] {bc : block_classification}
    {v w : Val} {x : aval} (h : vmatch bc v x) (hw : Val.intoffloat v = some w) :
    vmatch bc w (intoffloat x) := by
  cases h <;> simp [Val.intoffloat] at hw
  all_goals simp [intoffloat, ntop1, provenance]
  all_goals
    rcases hw with ⟨i, hi, rfl⟩
  case vmatch_f =>
    simp only [hi]
    constructor
  all_goals constructor

/-- `ValueDomain.intuoffloat`. -/
def intuoffloat [CompilerOptions] : aval → aval
  | .F f =>
      match Float.to_intu f with
      | some i => .I i
      | none => if va_strict () then .Vbot else ntop
  | x => ntop1 x

/-- `ValueDomain.intuoffloat_sound`. -/
theorem intuoffloat_sound [CompilerOptions] {bc : block_classification}
    {v w : Val} {x : aval} (h : vmatch bc v x) (hw : Val.intuoffloat v = some w) :
    vmatch bc w (intuoffloat x) := by
  cases h <;> simp [Val.intuoffloat] at hw
  all_goals simp [intuoffloat, ntop1, provenance]
  all_goals rcases hw with ⟨i, hi, rfl⟩
  case vmatch_f =>
    simp only [hi]
    constructor
  all_goals constructor

/-- `ValueDomain.intofsingle`. -/
def intofsingle [CompilerOptions] : aval → aval
  | .FS f =>
      match Float32'.to_int f with
      | some i => .I i
      | none => if va_strict () then .Vbot else ntop
  | x => ntop1 x

/-- `ValueDomain.intofsingle_sound`. -/
theorem intofsingle_sound [CompilerOptions] {bc : block_classification}
    {v w : Val} {x : aval} (h : vmatch bc v x) (hw : Val.intofsingle v = some w) :
    vmatch bc w (intofsingle x) := by
  cases h <;> simp [Val.intofsingle] at hw
  all_goals simp [intofsingle, ntop1, provenance]
  all_goals rcases hw with ⟨i, hi, rfl⟩
  case vmatch_s =>
    simp only [hi]
    constructor
  all_goals constructor

/-- `ValueDomain.intuofsingle`. -/
def intuofsingle [CompilerOptions] : aval → aval
  | .FS f =>
      match Float32'.to_intu f with
      | some i => .I i
      | none => if va_strict () then .Vbot else ntop
  | x => ntop1 x

/-- `ValueDomain.intuofsingle_sound`. -/
theorem intuofsingle_sound [CompilerOptions] {bc : block_classification}
    {v w : Val} {x : aval} (h : vmatch bc v x) (hw : Val.intuofsingle v = some w) :
    vmatch bc w (intuofsingle x) := by
  cases h <;> simp [Val.intuofsingle] at hw
  all_goals simp [intuofsingle, ntop1, provenance]
  all_goals rcases hw with ⟨i, hi, rfl⟩
  case vmatch_s =>
    simp only [hi]
    constructor
  all_goals constructor

/-- `ValueDomain.longoffloat`. -/
def longoffloat [CompilerOptions] : aval → aval
  | .F f =>
      match Float.to_long f with
      | some i => .L i
      | none => if va_strict () then .Vbot else ntop
  | x => ntop1 x

/-- `ValueDomain.longoffloat_sound`. -/
theorem longoffloat_sound [CompilerOptions] {bc : block_classification}
    {v w : Val} {x : aval} (h : vmatch bc v x) (hw : Val.longoffloat v = some w) :
    vmatch bc w (longoffloat x) := by
  cases h <;> simp [Val.longoffloat] at hw
  all_goals simp [longoffloat, ntop1, provenance]
  all_goals rcases hw with ⟨i, hi, rfl⟩
  case vmatch_f =>
    simp only [hi]
    constructor
  all_goals constructor

/-- `ValueDomain.longuoffloat`. -/
def longuoffloat [CompilerOptions] : aval → aval
  | .F f =>
      match Float.to_longu f with
      | some i => .L i
      | none => if va_strict () then .Vbot else ntop
  | x => ntop1 x

/-- `ValueDomain.longuoffloat_sound`. -/
theorem longuoffloat_sound [CompilerOptions] {bc : block_classification}
    {v w : Val} {x : aval} (h : vmatch bc v x) (hw : Val.longuoffloat v = some w) :
    vmatch bc w (longuoffloat x) := by
  cases h <;> simp [Val.longuoffloat] at hw
  all_goals simp [longuoffloat, ntop1, provenance]
  all_goals rcases hw with ⟨i, hi, rfl⟩
  case vmatch_f =>
    simp only [hi]
    constructor
  all_goals constructor

/-- `ValueDomain.longofsingle`. -/
def longofsingle [CompilerOptions] : aval → aval
  | .FS f =>
      match Float32'.to_long f with
      | some i => .L i
      | none => if va_strict () then .Vbot else ntop
  | x => ntop1 x

/-- `ValueDomain.longofsingle_sound`. -/
theorem longofsingle_sound [CompilerOptions] {bc : block_classification}
    {v w : Val} {x : aval} (h : vmatch bc v x) (hw : Val.longofsingle v = some w) :
    vmatch bc w (longofsingle x) := by
  cases h <;> simp [Val.longofsingle] at hw
  all_goals simp [longofsingle, ntop1, provenance]
  all_goals rcases hw with ⟨i, hi, rfl⟩
  case vmatch_s =>
    simp only [hi]
    constructor
  all_goals constructor

/-- `ValueDomain.longuofsingle`. -/
def longuofsingle [CompilerOptions] : aval → aval
  | .FS f =>
      match Float32'.to_longu f with
      | some i => .L i
      | none => if va_strict () then .Vbot else ntop
  | x => ntop1 x

/-- `ValueDomain.longuofsingle_sound`. -/
theorem longuofsingle_sound [CompilerOptions] {bc : block_classification}
    {v w : Val} {x : aval} (h : vmatch bc v x) (hw : Val.longuofsingle v = some w) :
    vmatch bc w (longuofsingle x) := by
  cases h <;> simp [Val.longuofsingle] at hw
  all_goals simp [longuofsingle, ntop1, provenance]
  all_goals rcases hw with ⟨i, hi, rfl⟩
  case vmatch_s =>
    simp only [hi]
    constructor
  all_goals constructor

/-! ## Abstract condition results and selection -/

/-- `ValueDomain.of_optbool`. -/
def of_optbool : abool → aval
  | .Just b => .I (if b then I32.one else I32.zero)
  | .Maybe b => .IU (if b then I32.one else I32.zero)
  | _ => .Uns .Pbot 1

/-- `ValueDomain.of_optbool_sound`. -/
theorem of_optbool_sound {bc : block_classification} {ob : Option Bool} {ab : abool}
    (h : cmatch ob ab) : vmatch bc (Val.of_optbool ob) (of_optbool ab) := by
  cases h with
  | cmatch_none => exact .vmatch_Uns_undef .Pbot 1
  | cmatch_just b =>
      cases b <;> exact .vmatch_i _
  | cmatch_maybe_none b =>
      cases b <;> exact .vmatch_iu_undef _
  | cmatch_maybe_some b =>
      cases b <;> exact .vmatch_iu _
  | cmatch_top ob =>
      cases ob with
      | none => exact .vmatch_Uns_undef .Pbot 1
      | some b =>
          cases b
          · exact .vmatch_Uns .Pbot I32.zero 1 is_uns_zero_one
          · exact .vmatch_Uns .Pbot I32.one 1 is_uns_one_one

/-- `ValueDomain.resolve_branch`. -/
def resolve_branch : abool → Option Bool
  | .Just b | .Maybe b => some b
  | _ => none

/-- `ValueDomain.resolve_branch_sound`. -/
theorem resolve_branch_sound {b b' : Bool} {ab : abool}
    (hmatch : cmatch (some b) ab) (hresolve : resolve_branch ab = some b') :
    b' = b := by
  cases hmatch <;> simp_all [resolve_branch]

/-- Add the possibility that the result may be `Vundef`.  This is used by
    `select` when the condition itself may be undefined. -/
def add_undef : aval → aval
  | .Vbot => ntop
  | .I i => .IU i
  | .L _ | .F _ | .FS _ => ntop
  | x => x

/-- `ValueDomain.add_undef_sound`. -/
theorem add_undef_sound {bc : block_classification} {v : Val} {x : aval}
    (h : vmatch bc v x) : vmatch bc v (add_undef x) := by
  cases h <;> simp [add_undef, ntop] <;> constructor <;> assumption

/-- `ValueDomain.add_undef_undef`. -/
theorem add_undef_undef {bc : block_classification} (x : aval) :
    vmatch bc .Vundef (add_undef x) := by
  cases x <;> simp [add_undef, ntop] <;> constructor

private theorem add_undef_lessdef {bc : block_classification} {v v' : Val}
    {x : aval} (hless : Val.lessdef v' v) (hmatch : vmatch bc v x) :
    vmatch bc v' (add_undef x) := by
  cases hless with
  | lessdef_refl _ => exact add_undef_sound hmatch
  | lessdef_undef _ => exact add_undef_undef x

/-- `ValueDomain.vnormalize_type`. -/
def vnormalize_type : Typ → aval → aval
  | _, .Vbot => .Vbot
  | .Tint, x@(.I _) => x
  | .Tlong, x@(.L _) => x
  | .Tfloat, x@(.F _) => x
  | .Tsingle, x@(.FS _) => x
  | .Tany32, x@(.I _) => x
  | .Tany32, x@(.FS _) => x
  | .Tany64, x@(.I _) => x
  | .Tany64, x@(.L _) => x
  | .Tany64, x@(.F _) => x
  | .Tany64, x@(.FS _) => x
  | _, x => add_undef x

/-- `ValueDomain.vnormalize_type_sound`. -/
theorem vnormalize_type_sound {bc : block_classification} {v : Val} {x : aval}
    (ty : Typ) (h : vmatch bc v x) :
    vmatch bc (Val.normalize v ty) (vnormalize_type ty x) := by
  have hshape :
      (Val.has_type v ty ∧ vnormalize_type ty x = x) ∨
      vnormalize_type ty x = add_undef x := by
    cases h <;> cases ty <;>
      simp [Val.has_type, vnormalize_type, add_undef, ntop, Archi.ptr64]
  rcases hshape with ⟨htype, hx⟩ | hx
  · rw [hx, Val.normalize_idem v ty htype]
    exact h
  · rw [hx]
    exact add_undef_lessdef (Val.lessdef_normalize v ty) h

/-- `ValueDomain.select`. -/
def select [CompilerOptions] (ab : abool) (x y : aval) (ty : Typ) : aval :=
  match ab with
  | .Bnone => ntop
  | .Just b => vnormalize_type ty (if b then x else y)
  | .Maybe b => add_undef (vnormalize_type ty (if b then x else y))
  | .Btop => add_undef (vnormalize_type ty (vlub x y))

/-- `ValueDomain.select_sound`. -/
theorem select_sound [CompilerOptions] {bc : block_classification}
    {ob : Option Bool} {v w : Val} {ab : abool} {x y : aval} (ty : Typ)
    (hcond : cmatch ob ab) (hx : vmatch bc v x) (hy : vmatch bc w y) :
    vmatch bc (Val.select ob v w ty) (select ab x y ty) := by
  cases hcond with
  | cmatch_none =>
      exact .vmatch_num_undef .Pbot
  | cmatch_just b =>
      cases b
      · exact vnormalize_type_sound ty hy
      · exact vnormalize_type_sound ty hx
  | cmatch_maybe_none b =>
      exact add_undef_undef _
  | cmatch_maybe_some b =>
      apply add_undef_sound
      cases b
      · exact vnormalize_type_sound ty hy
      · exact vnormalize_type_sound ty hx
  | cmatch_top ob =>
      cases ob with
      | none => exact add_undef_undef _
      | some b =>
          apply add_undef_sound
          apply vnormalize_type_sound ty
          cases b
          · exact vmatch_lub_r x hy
          · exact vmatch_lub_l y hx

/-! ## Comparisons and variation intervals -/

/-- `ValueDomain.cmp_intv`. -/
def cmp_intv (c : Comparison) (i : Int × Int) (n : Int) : abool :=
  let (lo, hi) := i
  match c with
  | .Ceq => if decide (n < lo) || decide (hi < n) then .Maybe false else .Btop
  | .Cne => if decide (n < lo) || decide (hi < n) then .Maybe true else .Btop
  | .Clt => if decide (hi < n) then .Maybe true
      else if decide (n ≤ lo) then .Maybe false else .Btop
  | .Cle => if decide (hi ≤ n) then .Maybe true
      else if decide (n < lo) then .Maybe false else .Btop
  | .Cgt => if decide (n < lo) then .Maybe true
      else if decide (hi ≤ n) then .Maybe false else .Btop
  | .Cge => if decide (n ≤ lo) then .Maybe true
      else if decide (hi < n) then .Maybe false else .Btop

/-- `ValueDomain.zcmp`. -/
def zcmp : Comparison → Int → Int → Bool
  | .Ceq, n₁, n₂ => decide (n₁ = n₂)
  | .Cne, n₁, n₂ => !(decide (n₁ = n₂))
  | .Clt, n₁, n₂ => decide (n₁ < n₂)
  | .Cle, n₁, n₂ => decide (n₁ ≤ n₂)
  | .Cgt, n₁, n₂ => decide (n₂ < n₁)
  | .Cge, n₁, n₂ => decide (n₂ ≤ n₁)

/-- `ValueDomain.zcmp_intv_sound`. -/
theorem zcmp_intv_sound (c : Comparison) (lo hi x n : Int)
    (hrange : lo ≤ x ∧ x ≤ hi) :
    cmatch (some (zcmp c x n)) (cmp_intv c (lo, hi) n) := by
  cases c with
  | Ceq =>
      by_cases hlo : n < lo
      · have hne : x ≠ n := by omega
        simp [cmp_intv, zcmp, hlo, hne]
        constructor
      · by_cases hhi : hi < n
        · have hne : x ≠ n := by omega
          simp [cmp_intv, zcmp, hlo, hhi, hne]
          constructor
        · simp [cmp_intv, zcmp, hlo, hhi]
          constructor
  | Cne =>
      by_cases hlo : n < lo
      · have hne : x ≠ n := by omega
        simp [cmp_intv, zcmp, hlo, hne]
        constructor
      · by_cases hhi : hi < n
        · have hne : x ≠ n := by omega
          simp [cmp_intv, zcmp, hlo, hhi, hne]
          constructor
        · simp [cmp_intv, zcmp, hlo, hhi]
          constructor
  | Clt =>
      by_cases hhi : hi < n
      · have hxn : x < n := by omega
        simp [cmp_intv, zcmp, hhi, hxn]
        constructor
      · by_cases hlo : n ≤ lo
        · have hxn : ¬ x < n := by omega
          simp [cmp_intv, zcmp, hhi, hlo, hxn]
          constructor
        · simp [cmp_intv, zcmp, hhi, hlo]
          constructor
  | Cle =>
      by_cases hhi : hi ≤ n
      · have hxn : x ≤ n := by omega
        simp [cmp_intv, zcmp, hhi, hxn]
        constructor
      · by_cases hlo : n < lo
        · have hxn : ¬ x ≤ n := by omega
          simp [cmp_intv, zcmp, hhi, hlo, hxn]
          constructor
        · simp [cmp_intv, zcmp, hhi, hlo]
          constructor
  | Cgt =>
      by_cases hlo : n < lo
      · have hnx : n < x := by omega
        simp [cmp_intv, zcmp, hlo, hnx]
        constructor
      · by_cases hhi : hi ≤ n
        · have hnx : ¬ n < x := by omega
          simp [cmp_intv, zcmp, hlo, hhi, hnx]
          constructor
        · simp [cmp_intv, zcmp, hlo, hhi]
          constructor
  | Cge =>
      by_cases hlo : n ≤ lo
      · have hnx : n ≤ x := by omega
        simp [cmp_intv, zcmp, hlo, hnx]
        constructor
      · by_cases hhi : hi < n
        · have hnx : ¬ n ≤ x := by omega
          simp [cmp_intv, zcmp, hlo, hhi, hnx]
          constructor
        · simp [cmp_intv, zcmp, hlo, hhi]
          constructor

/-- `ValueDomain.cmp_intv_None`. -/
theorem cmp_intv_None (c : Comparison) (i : Int × Int) (n : Int) :
    cmatch none (cmp_intv c i n) := by
  rcases i with ⟨lo, hi⟩
  cases c <;> simp only [cmp_intv]
  all_goals repeat' split
  all_goals constructor

/-- `ValueDomain.cmp_intv_different_blocks`. -/
theorem cmp_intv_different_blocks (c : Comparison) (i : Int × Int) (n : Int) :
    cmatch (Val.cmp_different_blocks c) (cmp_intv c i n) := by
  rcases i with ⟨lo, hi⟩
  cases c <;> simp only [Val.cmp_different_blocks, cmp_intv]
  all_goals repeat' split
  all_goals constructor

/-- `ValueDomain.cmp_intv_different_blocks_2`. -/
theorem cmp_intv_different_blocks_2 (c : Comparison) (i : Int × Int) (n : Int) :
    cmatch (Val.cmp_different_blocks c)
      (cmp_intv (swapComparison c) i n) := by
  rcases i with ⟨lo, hi⟩
  cases c <;> simp only [Val.cmp_different_blocks, cmp_intv, swapComparison]
  all_goals repeat' split
  all_goals constructor

/-- `ValueDomain.uintv`. -/
def uintv : aval → Int × Int
  | .I n => (I32.unsigned n, I32.unsigned n)
  | .Uns _ n =>
      if n < I32.wordsize then (0, (2 : Int) ^ n - 1)
      else (0, I32.max_unsigned)
  | _ => (0, I32.max_unsigned)

/-- `ValueDomain.uintv_sound`. -/
theorem uintv_sound {bc : block_classification} {n : Int32} {v : aval}
    (h : vmatch bc (.Vint n) v) :
    (uintv v).1 ≤ I32.unsigned n ∧ I32.unsigned n ≤ (uintv v).2 := by
  cases h with
  | vmatch_i => simp [uintv]
  | vmatch_iu => exact I32.unsigned_range_2 _
  | vmatch_Uns p i bits hi =>
      simp only [uintv]
      by_cases hbits : bits < I32.wordsize
      · simp only [if_pos hbits]
        have hrange := range_is_uns n bits hi
        omega
      · simp only [if_neg hbits]
        exact I32.unsigned_range_2 _
  | vmatch_Sgn => exact I32.unsigned_range_2 _
  | vmatch_num_i => exact I32.unsigned_range_2 _
  | vmatch_ifptr_i => exact I32.unsigned_range_2 _

/-- `ValueDomain.sintv`. -/
def sintv : aval → Int × Int
  | .I n => (I32.signed n, I32.signed n)
  | .Uns _ n =>
      if n < I32.wordsize then (0, (2 : Int) ^ n - 1)
      else (I32.min_signed, I32.max_signed)
  | .Sgn _ n =>
      if n < I32.wordsize then
        (-((2 : Int) ^ (n - 1)), (2 : Int) ^ (n - 1) - 1)
      else (I32.min_signed, I32.max_signed)
  | _ => (I32.min_signed, I32.max_signed)

/-- `ValueDomain.sintv_sound`. -/
theorem sintv_sound {bc : block_classification} {n : Int32} {v : aval}
    (h : vmatch bc (.Vint n) v) :
    (sintv v).1 ≤ I32.signed n ∧ I32.signed n ≤ (sintv v).2 := by
  cases h with
  | vmatch_i => simp [sintv]
  | vmatch_iu => exact I32.signed_range _
  | vmatch_Uns p i bits hi =>
      simp only [sintv]
      by_cases hbits : bits < I32.wordsize
      · simp only [if_pos hbits]
        have hrange := range_is_uns n bits hi
        have hexp : bits ≤ I32.wordsize - 1 := by omega
        have hpNat : (2 : Nat) ^ bits ≤ 2 ^ (I32.wordsize - 1) :=
          Nat.pow_le_pow_right (by decide) hexp
        have hpInt : (2 : Int) ^ bits ≤ 2 ^ (I32.wordsize - 1) := by
          exact_mod_cast hpNat
        have hsigned : I32.signed n = I32.unsigned n :=
          I32.signed_eq_unsigned n (by
            simp only [I32.wordsize] at hpInt
            simp only [I32.max_signed]
            omega)
        rw [hsigned]
        omega
      · simp only [if_neg hbits]
        exact I32.signed_range _
  | vmatch_Sgn p i bits hpos hi =>
      simp only [sintv]
      by_cases hbits : bits < I32.wordsize
      · simp only [if_pos hbits]
        have hrange := range_is_sgn n bits hpos hi
        omega
      · simp only [if_neg hbits]
        exact I32.signed_range _
  | vmatch_num_i => exact I32.signed_range _
  | vmatch_ifptr_i => exact I32.signed_range _

private theorem cmpu_eq_zcmp (c : Comparison) (x y : Int32) :
    I32.cmpu c x y = zcmp c (I32.unsigned x) (I32.unsigned y) := by
  have heq : I32.eq x y = decide (I32.unsigned x = I32.unsigned y) := by
    by_cases hxy : x = y
    · subst y
      simp [I32.eq]
    · have hu : I32.unsigned x ≠ I32.unsigned y := by
        intro h
        apply hxy
        apply BitVec.eq_of_toNat_eq
        simp only [I32.unsigned] at h
        omega
      rw [I32.eq_false x y hxy]
      simp [hu]
  have hltxy : I32.ltu x y = decide (I32.unsigned x < I32.unsigned y) := by
    simp [I32.ltu, BitVec.ult_eq_decide, I32.unsigned]
  have hltyx : I32.ltu y x = decide (I32.unsigned y < I32.unsigned x) := by
    simp [I32.ltu, BitVec.ult_eq_decide, I32.unsigned]
  cases c with
  | Ceq => exact heq
  | Cne => exact congrArg (fun b => !b) heq
  | Clt => exact hltxy
  | Cle =>
      simp only [I32.cmpu, zcmp, hltyx]
      by_cases h : I32.unsigned x ≤ I32.unsigned y <;> simp [h] <;> omega
  | Cgt => exact hltyx
  | Cge =>
      simp only [I32.cmpu, zcmp, hltxy]
      by_cases h : I32.unsigned y ≤ I32.unsigned x <;> simp [h] <;> omega

/-- `ValueDomain.cmpu_intv_sound`. -/
theorem cmpu_intv_sound (valid : Block → Int → Bool) (c : Comparison)
    {bc : block_classification} {n₁ n₂ : Int32} {v₁ : aval}
    (h : vmatch bc (.Vint n₁) v₁) :
    cmatch (Val.cmpu_bool valid c (.Vint n₁) (.Vint n₂))
      (cmp_intv c (uintv v₁) (I32.unsigned n₂)) := by
  simp only [Val.cmpu_bool]
  rw [cmpu_eq_zcmp]
  exact zcmp_intv_sound c (uintv v₁).1 (uintv v₁).2
    (I32.unsigned n₁) (I32.unsigned n₂) (uintv_sound h)

/-- `ValueDomain.cmpu_intv_sound_2`. -/
theorem cmpu_intv_sound_2 (valid : Block → Int → Bool) (c : Comparison)
    {bc : block_classification} {n₁ n₂ : Int32} {v₁ : aval}
    (h : vmatch bc (.Vint n₁) v₁) :
    cmatch (Val.cmpu_bool valid c (.Vint n₂) (.Vint n₁))
      (cmp_intv (swapComparison c) (uintv v₁) (I32.unsigned n₂)) := by
  rw [← Val.swap_cmpu_bool valid c (.Vint n₁) (.Vint n₂)]
  exact cmpu_intv_sound valid (swapComparison c) h

/-- `ValueDomain.cmpu_bool`. -/
def cmpu_bool [CompilerOptions] (c : Comparison) : aval → aval → abool
  | .I i₁, .I i₂ => .Just (I32.cmpu c i₁ i₂)
  | .I i₁, .IU i₂ | .IU i₁, .I i₂ | .IU i₁, .IU i₂ =>
      .Maybe (I32.cmpu c i₁ i₂)
  | .Ptr _, .I i => if I32.eq i I32.zero then cmp_different_blocks c else .Btop
  | .I i, .Ptr _ => if I32.eq i I32.zero then cmp_different_blocks c else .Btop
  | .Ptr p₁, .Ptr p₂ => pcmp c p₁ p₂
  | v, .I i | v, .IU i => cmp_intv c (uintv v) (I32.unsigned i)
  | .I i, v | .IU i, v =>
      cmp_intv (swapComparison c) (uintv v) (I32.unsigned i)
  | _, _ => .Btop

/-- `ValueDomain.cmpu_bool_sound`. -/
theorem cmpu_bool_sound [CompilerOptions] (valid : Block → Int → Bool)
    (c : Comparison) {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    cmatch (Val.cmpu_bool valid c v w) (cmpu_bool c x y) := by
  have hx' := hx
  have hy' := hy
  cases hx <;> cases hy <;>
    simp only [cmpu_bool, Val.cmpu_bool, Archi.ptr64, if_true]
  all_goals first
    | constructor
    | exact cmpu_intv_sound valid c hx'
    | exact cmpu_intv_sound_2 valid c hy'
    | exact cmp_intv_None _ _ _
    | exact cmp_different_blocks_none c
    | exact pcmp_none c _ _
    | exact .cmatch_top _
    | skip
  all_goals split
  all_goals first
    | exact cmp_different_blocks_none c
    | exact .cmatch_top _

private theorem cmp_eq_zcmp (c : Comparison) (x y : Int32) :
    I32.cmp c x y = zcmp c (I32.signed x) (I32.signed y) := by
  have heq : I32.eq x y = decide (I32.signed x = I32.signed y) := by
    by_cases hxy : x = y
    · subst y
      simp [I32.eq]
    · have hs : I32.signed x ≠ I32.signed y := by
        intro h
        exact hxy (BitVec.toInt_inj.mp h)
      rw [I32.eq_false x y hxy]
      simp [hs]
  have hltxy : I32.lt x y = decide (I32.signed x < I32.signed y) := by
    exact BitVec.slt_eq_decide
  have hltyx : I32.lt y x = decide (I32.signed y < I32.signed x) := by
    exact BitVec.slt_eq_decide
  cases c with
  | Ceq => exact heq
  | Cne => exact congrArg (fun b => !b) heq
  | Clt => exact hltxy
  | Cle =>
      simp only [I32.cmp, zcmp, hltyx]
      by_cases h : I32.signed x ≤ I32.signed y <;> simp [h] <;> omega
  | Cgt => exact hltyx
  | Cge =>
      simp only [I32.cmp, zcmp, hltxy]
      by_cases h : I32.signed y ≤ I32.signed x <;> simp [h] <;> omega

/-- `ValueDomain.cmp_intv_sound`. -/
theorem cmp_intv_sound (c : Comparison) {bc : block_classification}
    {n₁ n₂ : Int32} {v₁ : aval} (h : vmatch bc (.Vint n₁) v₁) :
    cmatch (Val.cmp_bool c (.Vint n₁) (.Vint n₂))
      (cmp_intv c (sintv v₁) (I32.signed n₂)) := by
  simp only [Val.cmp_bool]
  rw [cmp_eq_zcmp]
  exact zcmp_intv_sound c (sintv v₁).1 (sintv v₁).2
    (I32.signed n₁) (I32.signed n₂) (sintv_sound h)

/-- `ValueDomain.cmp_intv_sound_2`. -/
theorem cmp_intv_sound_2 (c : Comparison) {bc : block_classification}
    {n₁ n₂ : Int32} {v₁ : aval} (h : vmatch bc (.Vint n₁) v₁) :
    cmatch (Val.cmp_bool c (.Vint n₂) (.Vint n₁))
      (cmp_intv (swapComparison c) (sintv v₁) (I32.signed n₂)) := by
  rw [← Val.swap_cmp_bool c (.Vint n₁) (.Vint n₂)]
  exact cmp_intv_sound (swapComparison c) h

/-- `ValueDomain.cmp_bool`. -/
def cmp_bool (c : Comparison) : aval → aval → abool
  | .I i₁, .I i₂ => .Just (I32.cmp c i₁ i₂)
  | .I i₁, .IU i₂ | .IU i₁, .I i₂ | .IU i₁, .IU i₂ =>
      .Maybe (I32.cmp c i₁ i₂)
  | v, .I i | v, .IU i => cmp_intv c (sintv v) (I32.signed i)
  | .I i, v | .IU i, v =>
      cmp_intv (swapComparison c) (sintv v) (I32.signed i)
  | _, _ => .Btop

/-- `ValueDomain.cmp_bool_sound`. -/
theorem cmp_bool_sound (c : Comparison) {bc : block_classification}
    {v w : Val} {x y : aval} (hx : vmatch bc v x) (hy : vmatch bc w y) :
    cmatch (Val.cmp_bool c v w) (cmp_bool c x y) := by
  have hx' := hx
  have hy' := hy
  cases hx <;> cases hy <;> simp only [cmp_bool, Val.cmp_bool]
  all_goals first
    | constructor
    | exact cmp_intv_sound c hx'
    | exact cmp_intv_sound_2 c hy'
    | exact cmp_intv_None _ _ _
    | exact .cmatch_top _

/-! ## Comparisons with exact operands -/

/-- `ValueDomain.cmplu_bool`. -/
def cmplu_bool [CompilerOptions] (c : Comparison) : aval → aval → abool
  | .L i₁, .L i₂ => .Just (I64.cmpu c i₁ i₂)
  | .Ptr _, .L i => if I64.eq i I64.zero then cmp_different_blocks c else .Btop
  | .L i, .Ptr _ => if I64.eq i I64.zero then cmp_different_blocks c else .Btop
  | .Ptr p₁, .Ptr p₂ => pcmp c p₁ p₂
  | _, _ => .Btop

/-- `ValueDomain.cmplu_bool_sound`. -/
theorem cmplu_bool_sound [CompilerOptions] (valid : Block → Int → Bool)
    (c : Comparison) {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    cmatch (Val.cmplu_bool valid c v w) (cmplu_bool c x y) := by
  have hLP : ∀ i b ofs,
      cmatch (Val.cmplu_bool valid c (.Vlong i) (.Vptr b ofs))
        (if I64.eq i I64.zero then cmp_different_blocks c else .Btop) := by
    intro i b ofs
    simp only [Val.cmplu_bool, Archi.ptr64, Bool.not_true, Bool.false_eq_true,
      if_false]
    cases hi : I64.eq i I64.zero
    · simp only [Bool.false_eq_true, if_false]
      exact .cmatch_top _
    · simp only [if_true, Bool.true_and]
      cases hv : Val.weak_valid_ptr valid b (POfs.unsigned ofs)
      · simp only [Bool.false_eq_true, if_false]
        exact cmp_different_blocks_none c
      · simp only [if_true]
        exact cmp_different_blocks_sound c
  have hPL : ∀ i b ofs,
      cmatch (Val.cmplu_bool valid c (.Vptr b ofs) (.Vlong i))
        (if I64.eq i I64.zero then cmp_different_blocks c else .Btop) := by
    intro i b ofs
    simp only [Val.cmplu_bool, Archi.ptr64, Bool.not_true, Bool.false_eq_true,
      if_false]
    cases hi : I64.eq i I64.zero
    · simp only [Bool.false_eq_true, if_false]
      exact .cmatch_top _
    · simp only [if_true, Bool.true_and]
      cases hv : Val.weak_valid_ptr valid b (POfs.unsigned ofs)
      · simp only [Bool.false_eq_true, if_false]
        exact cmp_different_blocks_none c
      · simp only [if_true]
        exact cmp_different_blocks_sound c
  have hnone : ∀ i,
      cmatch none
        (if I64.eq i I64.zero then cmp_different_blocks c else .Btop) := by
    intro i
    split
    · exact cmp_different_blocks_none c
    · exact .cmatch_top none
  cases hx <;> cases hy <;> simp only [cmplu_bool]
  all_goals first
    | exact hLP _ _ _
    | exact hPL _ _ _
    | exact hnone _
    | exact pcmp_sound_64 valid c (by assumption) (by assumption)
    | exact pcmp_none c _ _
    | exact .cmatch_top _
    | skip
  all_goals simp only [Val.cmplu_bool] <;> constructor

/-- `ValueDomain.cmpl_bool`. -/
def cmpl_bool (c : Comparison) : aval → aval → abool
  | .L i₁, .L i₂ => .Just (I64.cmp c i₁ i₂)
  | _, _ => .Btop

/-- `ValueDomain.cmpl_bool_sound`. -/
theorem cmpl_bool_sound {bc : block_classification} (c : Comparison)
    {v w : Val} {x y : aval} (hx : vmatch bc v x) (hy : vmatch bc w y) :
    cmatch (Val.cmpl_bool c v w) (cmpl_bool c x y) := by
  cases hx <;> cases hy <;> simp [Val.cmpl_bool, cmpl_bool] <;> constructor

/-- `ValueDomain.cmpf_bool`. -/
def cmpf_bool (c : Comparison) : aval → aval → abool
  | .F f₁, .F f₂ => .Just (Float.cmp c f₁ f₂)
  | _, _ => .Btop

/-- `ValueDomain.cmpf_bool_sound`. -/
theorem cmpf_bool_sound {bc : block_classification} (c : Comparison)
    {v w : Val} {x y : aval} (hx : vmatch bc v x) (hy : vmatch bc w y) :
    cmatch (Val.cmpf_bool c v w) (cmpf_bool c x y) := by
  cases hx <;> cases hy <;> simp [Val.cmpf_bool, cmpf_bool] <;> constructor

/-- `ValueDomain.cmpfs_bool`. -/
def cmpfs_bool (c : Comparison) : aval → aval → abool
  | .FS f₁, .FS f₂ => .Just (Float32'.cmp c f₁ f₂)
  | _, _ => .Btop

/-- `ValueDomain.cmpfs_bool_sound`. -/
theorem cmpfs_bool_sound {bc : block_classification} (c : Comparison)
    {v w : Val} {x y : aval} (hx : vmatch bc v x) (hy : vmatch bc w y) :
    cmatch (Val.cmpfs_bool c v w) (cmpfs_bool c x y) := by
  cases hx <;> cases hy <;> simp [Val.cmpfs_bool, cmpfs_bool] <;> constructor

/-! ## Testing against a bit mask -/

/-- `ValueDomain.maskzero`. -/
def maskzero (x : aval) (mask : Int32) : abool :=
  match x with
  | .I i => .Just (I32.eq (I32.and i mask) I32.zero)
  | .IU i => .Maybe (I32.eq (I32.and i mask) I32.zero)
  | .Uns _ n =>
      if I32.eq (I32.zero_ext n mask) I32.zero then .Maybe true else .Btop
  | _ => .Btop

private theorem and_eq_zero_of_is_uns_zero_ext {i mask : Int32} {n : Nat}
    (hi : is_uns n i) (hmask : I32.zero_ext n mask = I32.zero) :
    I32.and i mask = I32.zero := by
  apply I32.same_bits_eq
  intro m hm
  rw [I32.bits_and, I32.bits_zero]
  by_cases hmn : m < n
  · have hb := congrArg (fun x => I32.testbit x m) hmask
    rw [I32.bits_zero_ext, if_pos hmn, I32.bits_zero] at hb
    rw [hb]
    simp
  · rw [hi m hm (Nat.le_of_not_gt hmn)]
    simp

/-- `ValueDomain.maskzero_sound`. -/
theorem maskzero_sound {bc : block_classification} (mask : Int32)
    {v : Val} {x : aval} (h : vmatch bc v x) :
    cmatch (Val.maskzero_bool v mask) (maskzero x mask) := by
  cases h with
  | vmatch_i => exact .cmatch_just _
  | vmatch_iu => exact .cmatch_maybe_some _
  | vmatch_iu_undef => exact .cmatch_maybe_none _
  | vmatch_Uns p i n hi =>
      simp only [Val.maskzero_bool, maskzero]
      cases heq : I32.eq (I32.zero_ext n mask) I32.zero
      · simp only [Bool.false_eq_true, if_false]
        exact .cmatch_top _
      · simp only [if_true]
        have hzero : I32.zero_ext n mask = I32.zero :=
          I32.same_if_eq _ _ heq
        have hand : I32.and i mask = I32.zero :=
          and_eq_zero_of_is_uns_zero_ext hi hzero
        rw [hand, I32.eq_true]
        exact .cmatch_maybe_some true
  | vmatch_Uns_undef p n =>
      simp only [Val.maskzero_bool, maskzero]
      split
      · exact .cmatch_maybe_none true
      · exact .cmatch_top none
  | vmatch_Sgn | vmatch_Sgn_undef | vmatch_l | vmatch_f | vmatch_s
  | vmatch_num_undef | vmatch_num_i | vmatch_num_l | vmatch_num_f
  | vmatch_num_s | vmatch_ptr | vmatch_ptr_undef | vmatch_ifptr_undef
  | vmatch_ifptr_i | vmatch_ifptr_l | vmatch_ifptr_f | vmatch_ifptr_s
  | vmatch_ifptr_p => exact .cmatch_top _

/-! ## Normalization at load time -/

/-- `ValueDomain.vnormalize`. -/
def vnormalize (chunk : MemoryChunk) (v : aval) : aval :=
  match chunk, v with
  | _, .Vbot => .Vbot
  | .Mbool, .I i =>
      let j := I32.zero_ext 8 i
      if I32.eq j I32.zero || I32.eq j I32.one then .I j else .Uns .Pbot 1
  | .Mbool, .IU i =>
      let j := I32.zero_ext 8 i
      if I32.eq j I32.zero || I32.eq j I32.one then .IU j else .Uns .Pbot 1
  | .Mbool, _ => .Uns (provenance v) 1
  | .Mint8signed, .I i => .I (I32.sign_ext 8 i)
  | .Mint8signed, .IU i => .IU (I32.sign_ext 8 i)
  | .Mint8signed, .Uns _ n =>
      if n < 8 then .Uns (provenance v) n else .Sgn (provenance v) 8
  | .Mint8signed, .Sgn _ n => .Sgn (provenance v) (min n 8)
  | .Mint8signed, _ => .Sgn (provenance v) 8
  | .Mint8unsigned, .I i => .I (I32.zero_ext 8 i)
  | .Mint8unsigned, .IU i => .IU (I32.zero_ext 8 i)
  | .Mint8unsigned, .Uns _ n => .Uns (provenance v) (min n 8)
  | .Mint8unsigned, _ => .Uns (provenance v) 8
  | .Mint16signed, .I i => .I (I32.sign_ext 16 i)
  | .Mint16signed, .IU i => .IU (I32.sign_ext 16 i)
  | .Mint16signed, .Uns _ n =>
      if n < 16 then .Uns (provenance v) n else .Sgn (provenance v) 16
  | .Mint16signed, .Sgn _ n => .Sgn (provenance v) (min n 16)
  | .Mint16signed, _ => .Sgn (provenance v) 16
  | .Mint16unsigned, .I i => .I (I32.zero_ext 16 i)
  | .Mint16unsigned, .IU i => .IU (I32.zero_ext 16 i)
  | .Mint16unsigned, .Uns _ n => .Uns (provenance v) (min n 16)
  | .Mint16unsigned, _ => .Uns (provenance v) 16
  | .Mint32, .I _ => v
  | .Mint32, .IU _ => v
  | .Mint32, .Uns _ _ => v
  | .Mint32, .Sgn _ _ => v
  | .Mint32, .Num _ => v
  | .Mint32, .Ptr _ => if Archi.ptr64 then .Num (provenance v) else v
  | .Mint32, .Ifptr _ => if Archi.ptr64 then .Num (provenance v) else v
  | .Mint32, _ => .Num (provenance v)
  | .Mint64, .L _ => v
  | .Mint64, .Ptr _ => if Archi.ptr64 then v else .Num (provenance v)
  | .Mint64, .Ifptr _ => if Archi.ptr64 then v else .Num (provenance v)
  | .Mint64, _ => .Num (provenance v)
  | .Mfloat32, .FS _ => v
  | .Mfloat32, _ => .Num (provenance v)
  | .Mfloat64, .F _ => v
  | .Mfloat64, _ => .Num (provenance v)
  | .Many32, .I _ => v
  | .Many32, .IU _ => v
  | .Many32, .Uns _ _ => v
  | .Many32, .Sgn _ _ => v
  | .Many32, .FS _ => v
  | .Many32, .Ptr _ => if Archi.ptr64 then .Num (provenance v) else v
  | .Many32, .Ifptr _ => if Archi.ptr64 then .Num (provenance v) else v
  | .Many32, _ => .Num (provenance v)
  | .Many64, _ => v

private theorem vnormalize_bool_i {bc : block_classification} (i : Int32) :
    vmatch bc (Val.load_result .Mbool (.Vint i)) (vnormalize .Mbool (.I i)) := by
  let j := I32.zero_ext 8 i
  change vmatch bc (Val.norm_bool (.Vint j))
    (if I32.eq j I32.zero || I32.eq j I32.one then .I j else .Uns .Pbot 1)
  cases hzero : I32.eq j I32.zero
  · simp only [Bool.false_or]
    cases hone : I32.eq j I32.one
    · simp only [Bool.false_eq_true, if_false]
      exact vmatch_norm_bool_uns (.Vint j) .Pbot
    · have hj : j = I32.one := I32.same_if_eq _ _ hone
      rw [hj]
      simpa [Val.norm_bool, Val.is_bool, Vtrue, Vfalse] using
        (vmatch.vmatch_i (bc := bc) I32.one)
  · have hj : j = I32.zero := I32.same_if_eq _ _ hzero
    rw [hj]
    simpa [Val.norm_bool, Val.is_bool, Vtrue, Vfalse] using
      (vmatch.vmatch_i (bc := bc) I32.zero)

private theorem vnormalize_bool_iu {bc : block_classification} (i : Int32) :
    vmatch bc (Val.load_result .Mbool (.Vint i)) (vnormalize .Mbool (.IU i)) := by
  let j := I32.zero_ext 8 i
  change vmatch bc (Val.norm_bool (.Vint j))
    (if I32.eq j I32.zero || I32.eq j I32.one then .IU j else .Uns .Pbot 1)
  cases hzero : I32.eq j I32.zero
  · simp only [Bool.false_or]
    cases hone : I32.eq j I32.one
    · simp only [Bool.false_eq_true, if_false]
      exact vmatch_norm_bool_uns (.Vint j) .Pbot
    · have hj : j = I32.one := I32.same_if_eq _ _ hone
      rw [hj]
      simpa [Val.norm_bool, Val.is_bool, Vtrue, Vfalse] using
        (vmatch.vmatch_iu (bc := bc) I32.one)
  · have hj : j = I32.zero := I32.same_if_eq _ _ hzero
    rw [hj]
    simpa [Val.norm_bool, Val.is_bool, Vtrue, Vfalse] using
      (vmatch.vmatch_iu (bc := bc) I32.zero)

private theorem zero_ext_min_uns (i : Int32) (n width : Nat)
    (h : is_uns n i) : is_uns (min n width) (I32.zero_ext width i) := by
  by_cases hn : n ≤ width
  · rw [Nat.min_eq_left hn]
    exact is_zero_ext_uns i width n (Or.inl h)
  · rw [Nat.min_eq_right (Nat.le_of_not_ge hn)]
    exact is_zero_ext_uns i width width (Or.inr (Nat.le_refl _))

private theorem sign_ext_min_sgn (i : Int32) (n width : Nat)
    (hn : 0 < n) (hw : 0 < width) (h : is_sgn n i) :
    is_sgn (min n width) (I32.sign_ext width i) := by
  by_cases hnw : n ≤ width
  · rw [Nat.min_eq_left hnw]
    exact is_sign_ext_sgn i width n hw hn (Or.inl h)
  · rw [Nat.min_eq_right (Nat.le_of_not_ge hnw)]
    exact is_sign_ext_sgn i width width hw hw (Or.inr (Nat.le_refl _))

private theorem vnormalize_i_sound {bc : block_classification}
    (chunk : MemoryChunk) (i : Int32) :
    vmatch bc (Val.load_result chunk (.Vint i)) (vnormalize chunk (.I i)) := by
  cases chunk <;>
    simp only [Val.load_result, vnormalize, provenance]
  case Mbool => exact vnormalize_bool_i i
  all_goals constructor

private theorem vnormalize_iu_sound {bc : block_classification}
    (chunk : MemoryChunk) (i : Int32) :
    vmatch bc (Val.load_result chunk (.Vint i)) (vnormalize chunk (.IU i)) := by
  cases chunk <;>
    simp only [Val.load_result, vnormalize, provenance]
  case Mbool => exact vnormalize_bool_iu i
  all_goals constructor

private theorem vnormalize_iu_undef_sound {bc : block_classification}
    (chunk : MemoryChunk) (i : Int32) :
    vmatch bc (Val.load_result chunk .Vundef) (vnormalize chunk (.IU i)) := by
  cases chunk <;>
    simp only [Val.load_result, vnormalize, provenance]
  case Mbool => split <;> constructor
  all_goals constructor

private theorem vnormalize_uns_sound {bc : block_classification}
    (chunk : MemoryChunk) (p : aptr) (i : Int32) (n : Nat)
    (h : is_uns n i) :
    vmatch bc (Val.load_result chunk (.Vint i))
      (vnormalize chunk (.Uns p n)) := by
  cases chunk <;>
    simp only [Val.load_result, vnormalize, provenance]
  case Mbool => exact vmatch_norm_bool_uns (.Vint (I32.zero_ext 8 i)) p
  case Mint8signed =>
    split
    · exact .vmatch_Uns p _ n (is_sign_ext_uns i 8 n (by omega) h)
    · exact .vmatch_Sgn p _ 8 (by omega)
        (is_sign_ext_sgn i 8 8 (by omega) (by omega) (Or.inr (Nat.le_refl _)))
  case Mint8unsigned => exact .vmatch_Uns p _ _ (zero_ext_min_uns i n 8 h)
  case Mint16signed =>
    split
    · exact .vmatch_Uns p _ n (is_sign_ext_uns i 16 n (by omega) h)
    · exact .vmatch_Sgn p _ 16 (by omega)
        (is_sign_ext_sgn i 16 16 (by omega) (by omega) (Or.inr (Nat.le_refl _)))
  case Mint16unsigned => exact .vmatch_Uns p _ _ (zero_ext_min_uns i n 16 h)
  case Mint32 => exact .vmatch_Uns p i n h
  case Mint64 | Mfloat32 | Mfloat64 => exact .vmatch_num_undef p
  case Many32 | Many64 => exact .vmatch_Uns p i n h

private theorem vnormalize_uns_undef_sound {bc : block_classification}
    (chunk : MemoryChunk) (p : aptr) (n : Nat) :
    vmatch bc (Val.load_result chunk .Vundef) (vnormalize chunk (.Uns p n)) := by
  cases chunk <;>
    simp only [Val.load_result, vnormalize, provenance]
  all_goals first
    | constructor
    | (split <;> constructor)

private theorem vnormalize_sgn_sound {bc : block_classification}
    (chunk : MemoryChunk) (p : aptr) (i : Int32) (n : Nat)
    (hn : 0 < n) (h : is_sgn n i) :
    vmatch bc (Val.load_result chunk (.Vint i))
      (vnormalize chunk (.Sgn p n)) := by
  cases chunk <;>
    simp only [Val.load_result, vnormalize, provenance]
  case Mbool => exact vmatch_norm_bool_uns (.Vint (I32.zero_ext 8 i)) p
  case Mint8signed =>
    exact .vmatch_Sgn p _ _ (by omega) (sign_ext_min_sgn i n 8 hn (by omega) h)
  case Mint8unsigned =>
    exact .vmatch_Uns p _ 8
      (is_zero_ext_uns i 8 8 (Or.inr (Nat.le_refl _)))
  case Mint16signed =>
    exact .vmatch_Sgn p _ _ (by omega) (sign_ext_min_sgn i n 16 hn (by omega) h)
  case Mint16unsigned =>
    exact .vmatch_Uns p _ 16
      (is_zero_ext_uns i 16 16 (Or.inr (Nat.le_refl _)))
  case Mint32 | Many32 | Many64 => exact .vmatch_Sgn p i n hn h
  case Mint64 | Mfloat32 | Mfloat64 => exact .vmatch_num_undef p

private theorem vnormalize_sgn_undef_sound {bc : block_classification}
    (chunk : MemoryChunk) (p : aptr) (n : Nat) :
    vmatch bc (Val.load_result chunk .Vundef) (vnormalize chunk (.Sgn p n)) := by
  cases chunk <;>
    simp only [Val.load_result, vnormalize, provenance]
  all_goals constructor

private theorem vnormalize_l_sound {bc : block_classification}
    (chunk : MemoryChunk) (i : Int64) :
    vmatch bc (Val.load_result chunk (.Vlong i)) (vnormalize chunk (.L i)) := by
  cases chunk <;> simp only [Val.load_result, vnormalize, provenance]
  all_goals constructor

private theorem vnormalize_f_sound {bc : block_classification}
    (chunk : MemoryChunk) (f : Float) :
    vmatch bc (Val.load_result chunk (.Vfloat f)) (vnormalize chunk (.F f)) := by
  cases chunk <;> simp only [Val.load_result, vnormalize, provenance]
  all_goals constructor

private theorem vnormalize_s_sound {bc : block_classification}
    (chunk : MemoryChunk) (f : Float32') :
    vmatch bc (Val.load_result chunk (.Vsingle f)) (vnormalize chunk (.FS f)) := by
  cases chunk <;> simp only [Val.load_result, vnormalize, provenance]
  all_goals constructor

private theorem vnormalize_num_undef_sound {bc : block_classification}
    (chunk : MemoryChunk) (p : aptr) :
    vmatch bc (Val.load_result chunk .Vundef) (vnormalize chunk (.Num p)) := by
  cases chunk <;> simp only [Val.load_result, vnormalize, provenance]
  all_goals constructor

private theorem vnormalize_num_l_sound {bc : block_classification}
    (chunk : MemoryChunk) (i : Int64) (p : aptr) :
    vmatch bc (Val.load_result chunk (.Vlong i)) (vnormalize chunk (.Num p)) := by
  cases chunk <;> simp only [Val.load_result, vnormalize, provenance]
  all_goals constructor

private theorem vnormalize_num_f_sound {bc : block_classification}
    (chunk : MemoryChunk) (f : Float) (p : aptr) :
    vmatch bc (Val.load_result chunk (.Vfloat f)) (vnormalize chunk (.Num p)) := by
  cases chunk <;> simp only [Val.load_result, vnormalize, provenance]
  all_goals constructor

private theorem vnormalize_num_s_sound {bc : block_classification}
    (chunk : MemoryChunk) (f : Float32') (p : aptr) :
    vmatch bc (Val.load_result chunk (.Vsingle f)) (vnormalize chunk (.Num p)) := by
  cases chunk <;> simp only [Val.load_result, vnormalize, provenance]
  all_goals constructor

private theorem vnormalize_num_i_sound {bc : block_classification}
    (chunk : MemoryChunk) (i : Int32) (p : aptr) :
    vmatch bc (Val.load_result chunk (.Vint i)) (vnormalize chunk (.Num p)) := by
  cases chunk <;> simp only [Val.load_result, vnormalize, provenance]
  case Mbool => exact vmatch_norm_bool_uns (.Vint (I32.zero_ext 8 i)) p
  case Mint8signed =>
    exact .vmatch_Sgn p _ 8 (by omega)
      (is_sign_ext_sgn i 8 8 (by omega) (by omega) (Or.inr (Nat.le_refl _)))
  case Mint8unsigned =>
    exact .vmatch_Uns p _ 8 (is_zero_ext_uns i 8 8 (Or.inr (Nat.le_refl _)))
  case Mint16signed =>
    exact .vmatch_Sgn p _ 16 (by omega)
      (is_sign_ext_sgn i 16 16 (by omega) (by omega) (Or.inr (Nat.le_refl _)))
  case Mint16unsigned =>
    exact .vmatch_Uns p _ 16 (is_zero_ext_uns i 16 16 (Or.inr (Nat.le_refl _)))
  case Mint32 | Many32 | Many64 => exact .vmatch_num_i i p
  case Mint64 | Mfloat32 | Mfloat64 => exact .vmatch_num_undef p

private theorem vnormalize_ptr_undef_sound {bc : block_classification}
    (chunk : MemoryChunk) (p : aptr) :
    vmatch bc (Val.load_result chunk .Vundef) (vnormalize chunk (.Ptr p)) := by
  cases chunk <;>
    simp only [Val.load_result, vnormalize, provenance, Archi.ptr64, if_true]
  all_goals constructor

private theorem vnormalize_ptr_sound {bc : block_classification}
    (chunk : MemoryChunk) (b : Block) (ofs : Ptrofs) (p : aptr)
    (h : pmatch bc b ofs p) :
    vmatch bc (Val.load_result chunk (.Vptr b ofs)) (vnormalize chunk (.Ptr p)) := by
  cases chunk <;>
    simp only [Val.load_result, vnormalize, provenance, Archi.ptr64, if_true]
  all_goals first
    | exact .vmatch_ptr b ofs p h
    | constructor

private theorem vnormalize_ifptr_undef_sound {bc : block_classification}
    (chunk : MemoryChunk) (p : aptr) :
    vmatch bc (Val.load_result chunk .Vundef) (vnormalize chunk (.Ifptr p)) := by
  cases chunk <;>
    simp only [Val.load_result, vnormalize, provenance, Archi.ptr64, if_true]
  all_goals constructor

private theorem vnormalize_ifptr_i_sound {bc : block_classification}
    (chunk : MemoryChunk) (i : Int32) (p : aptr) :
    vmatch bc (Val.load_result chunk (.Vint i)) (vnormalize chunk (.Ifptr p)) := by
  cases chunk <;>
    simp only [Val.load_result, vnormalize, provenance, Archi.ptr64, if_true]
  case Mbool => exact vmatch_norm_bool_uns (.Vint (I32.zero_ext 8 i)) (poffset p)
  case Mint8signed =>
    exact .vmatch_Sgn (poffset p) _ 8 (by omega)
      (is_sign_ext_sgn i 8 8 (by omega) (by omega) (Or.inr (Nat.le_refl _)))
  case Mint8unsigned =>
    exact .vmatch_Uns (poffset p) _ 8
      (is_zero_ext_uns i 8 8 (Or.inr (Nat.le_refl _)))
  case Mint16signed =>
    exact .vmatch_Sgn (poffset p) _ 16 (by omega)
      (is_sign_ext_sgn i 16 16 (by omega) (by omega) (Or.inr (Nat.le_refl _)))
  case Mint16unsigned =>
    exact .vmatch_Uns (poffset p) _ 16
      (is_zero_ext_uns i 16 16 (Or.inr (Nat.le_refl _)))
  case Mint32 | Many32 => exact .vmatch_num_i i (poffset p)
  case Mint64 => exact .vmatch_ifptr_undef p
  case Mfloat32 | Mfloat64 => exact .vmatch_num_undef (poffset p)
  case Many64 => exact .vmatch_ifptr_i i p

private theorem vnormalize_ifptr_l_sound {bc : block_classification}
    (chunk : MemoryChunk) (i : Int64) (p : aptr) :
    vmatch bc (Val.load_result chunk (.Vlong i)) (vnormalize chunk (.Ifptr p)) := by
  cases chunk <;>
    simp only [Val.load_result, vnormalize, provenance, Archi.ptr64, if_true]
  all_goals constructor

private theorem vnormalize_ifptr_f_sound {bc : block_classification}
    (chunk : MemoryChunk) (f : Float) (p : aptr) :
    vmatch bc (Val.load_result chunk (.Vfloat f)) (vnormalize chunk (.Ifptr p)) := by
  cases chunk <;>
    simp only [Val.load_result, vnormalize, provenance, Archi.ptr64, if_true]
  all_goals constructor

private theorem vnormalize_ifptr_s_sound {bc : block_classification}
    (chunk : MemoryChunk) (f : Float32') (p : aptr) :
    vmatch bc (Val.load_result chunk (.Vsingle f)) (vnormalize chunk (.Ifptr p)) := by
  cases chunk <;>
    simp only [Val.load_result, vnormalize, provenance, Archi.ptr64, if_true]
  all_goals constructor

private theorem vnormalize_ifptr_p_sound {bc : block_classification}
    (chunk : MemoryChunk) (b : Block) (ofs : Ptrofs) (p : aptr)
    (h : pmatch bc b ofs p) :
    vmatch bc (Val.load_result chunk (.Vptr b ofs))
      (vnormalize chunk (.Ifptr p)) := by
  cases chunk <;>
    simp only [Val.load_result, vnormalize, provenance, Archi.ptr64, if_true]
  all_goals first
    | exact .vmatch_ifptr_p b ofs p h
    | constructor

/-- `ValueDomain.vnormalize_sound`. -/
theorem vnormalize_sound {bc : block_classification} (chunk : MemoryChunk)
    {v : Val} {x : aval} (h : vmatch bc v x) :
    vmatch bc (Val.load_result chunk v) (vnormalize chunk x) := by
  cases h with
  | vmatch_i i => exact vnormalize_i_sound chunk i
  | vmatch_iu i => exact vnormalize_iu_sound chunk i
  | vmatch_iu_undef i => exact vnormalize_iu_undef_sound chunk i
  | vmatch_Uns p i n hi => exact vnormalize_uns_sound chunk p i n hi
  | vmatch_Uns_undef p n => exact vnormalize_uns_undef_sound chunk p n
  | vmatch_Sgn p i n hn hi => exact vnormalize_sgn_sound chunk p i n hn hi
  | vmatch_Sgn_undef p n => exact vnormalize_sgn_undef_sound chunk p n
  | vmatch_l i => exact vnormalize_l_sound chunk i
  | vmatch_f f => exact vnormalize_f_sound chunk f
  | vmatch_s f => exact vnormalize_s_sound chunk f
  | vmatch_num_undef p => exact vnormalize_num_undef_sound chunk p
  | vmatch_num_i i p => exact vnormalize_num_i_sound chunk i p
  | vmatch_num_l i p => exact vnormalize_num_l_sound chunk i p
  | vmatch_num_f f p => exact vnormalize_num_f_sound chunk f p
  | vmatch_num_s f p => exact vnormalize_num_s_sound chunk f p
  | vmatch_ptr b ofs p hp => exact vnormalize_ptr_sound chunk b ofs p hp
  | vmatch_ptr_undef p => exact vnormalize_ptr_undef_sound chunk p
  | vmatch_ifptr_undef p => exact vnormalize_ifptr_undef_sound chunk p
  | vmatch_ifptr_i i p => exact vnormalize_ifptr_i_sound chunk i p
  | vmatch_ifptr_l i p => exact vnormalize_ifptr_l_sound chunk i p
  | vmatch_ifptr_f f p => exact vnormalize_ifptr_f_sound chunk f p
  | vmatch_ifptr_s f p => exact vnormalize_ifptr_s_sound chunk f p
  | vmatch_ifptr_p b ofs p hp => exact vnormalize_ifptr_p_sound chunk b ofs p hp

private theorem load_result_of_load (chunk : MemoryChunk) (m : Mem)
    (b : Block) (ofs : Int) (v : Val) (hload : Mem.load chunk m b ofs = some v) :
    Val.load_result chunk v = v := by
  have hcast := Mem.load_cast m chunk b ofs v hload
  have htype := Mem.load_type m chunk b ofs v hload
  cases chunk with
  | Mbool =>
      cases v with
      | Vundef => rfl
      | Vint i =>
          rcases Val.norm_bool_cases (.Vint i) with hv | hv | hv
          · rw [hv] at hcast
            contradiction
          · rw [hv] at hcast
            have hi : i = I32.zero := by simpa [Vfalse] using hcast
            subst i
            have hz : I32.zero_ext 8 I32.zero = I32.zero := by decide
            simp [Val.load_result, Val.norm_bool, Val.is_bool, Vtrue, Vfalse, hz]
          · rw [hv] at hcast
            have hi : i = I32.one := by simpa [Vtrue] using hcast
            subst i
            have ho : I32.zero_ext 8 I32.one = I32.one := by decide
            simp [Val.load_result, Val.norm_bool, Val.is_bool, Vtrue, Vfalse, ho]
      | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          simp [Val.norm_bool, Val.is_bool, Vtrue, Vfalse] at hcast
  | Mint8signed =>
      cases v with
      | Vundef => rfl
      | Vint _ => simpa only [Val.load_result, Val.sign_ext] using hcast.symm
      | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ => simp [Val.sign_ext] at hcast
  | Mint8unsigned =>
      cases v with
      | Vundef => rfl
      | Vint _ => simpa only [Val.load_result, Val.zero_ext] using hcast.symm
      | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ => simp [Val.zero_ext] at hcast
  | Mint16signed =>
      cases v with
      | Vundef => rfl
      | Vint _ => simpa only [Val.load_result, Val.sign_ext] using hcast.symm
      | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ => simp [Val.sign_ext] at hcast
  | Mint16unsigned =>
      cases v with
      | Vundef => rfl
      | Vint _ => simpa only [Val.load_result, Val.zero_ext] using hcast.symm
      | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ => simp [Val.zero_ext] at hcast
  | Mint32 =>
      cases v with
      | Vundef | Vint _ => rfl
      | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          simp [Val.has_type, type_of_chunk, Archi.ptr64] at htype
  | Mint64 =>
      cases v with
      | Vundef | Vlong _ => rfl
      | Vptr _ _ => simp [Val.load_result, Archi.ptr64]
      | Vint _ | Vfloat _ | Vsingle _ =>
          simp [Val.has_type, type_of_chunk] at htype
  | Mfloat32 =>
      cases v with
      | Vundef | Vsingle _ => rfl
      | Vint _ | Vlong _ | Vfloat _ | Vptr _ _ =>
          simp [Val.has_type, type_of_chunk] at htype
  | Mfloat64 =>
      cases v with
      | Vundef | Vfloat _ => rfl
      | Vint _ | Vlong _ | Vsingle _ | Vptr _ _ =>
          simp [Val.has_type, type_of_chunk] at htype
  | Many32 =>
      cases v with
      | Vundef | Vint _ | Vsingle _ => rfl
      | Vlong _ | Vfloat _ | Vptr _ _ =>
          simp [Val.has_type, type_of_chunk, Archi.ptr64] at htype
  | Many64 => cases v <;> rfl

/-- `ValueDomain.vnormalize_cast`. -/
theorem vnormalize_cast {bc : block_classification} (chunk : MemoryChunk)
    (m : Mem) (b : Block) (ofs : Int) (v : Val) (p : aptr)
    (hload : Mem.load chunk m b ofs = some v)
    (hmatch : vmatch bc v (.Ifptr p)) :
    vmatch bc v (vnormalize chunk (.Ifptr p)) := by
  have h := vnormalize_sound chunk hmatch
  rw [load_result_of_load chunk m b ofs v hload] at h
  exact h

/-- `ValueDomain.poffset_ge`. -/
theorem poffset_ge (p : aptr) : pge (poffset p) p := by
  cases p <;> simp only [poffset] <;> constructor

/-- `ValueDomain.poffset_monotone`. -/
theorem poffset_monotone {p q : aptr} (h : pge p q) :
    pge (poffset p) (poffset q) := by
  cases h <;> simp only [poffset] <;> constructor

/-- `ValueDomain.provenance_monotone`. -/
theorem provenance_monotone {x y : aval} (h : vge x y) :
    pge (provenance x) (provenance y) := by
  cases h <;> simp only [provenance]
  all_goals first
    | constructor
    | assumption
    | exact poffset_monotone (by assumption)
    | exact pge_trans (poffset_ge _) (by assumption)

/-- `ValueDomain.provenance_ifptr_ge`. -/
theorem provenance_ifptr_ge {p q : aptr} (h : pge p q) :
    pge (provenance (.Ifptr p)) q :=
  pge_trans (poffset_ge p) h

private theorem vnormalize_bool_uns_iu (p : aptr) (i : Int32) :
    vge (.Uns p 1)
      (if I32.eq i I32.zero || I32.eq i I32.one then .IU i
       else .Uns .Pbot 1) := by
  cases hzero : I32.eq i I32.zero
  · simp only [Bool.false_or]
    cases hone : I32.eq i I32.one
    · simp only [Bool.false_eq_true, if_false]
      exact .vge_uns_uns p 1 .Pbot 1 (Nat.le_refl _) (.pge_bot _)
    · have hi : i = I32.one := I32.same_if_eq _ _ hone
      rw [hi]
      exact .vge_uns_iu p 1 I32.one is_uns_one_one
  · have hi : i = I32.zero := I32.same_if_eq _ _ hzero
    rw [hi]
    exact .vge_uns_iu p 1 I32.zero is_uns_zero_one

private theorem vnormalize_bool_uns_i (p : aptr) (i : Int32) :
    vge (.Uns p 1)
      (if I32.eq i I32.zero || I32.eq i I32.one then .I i
       else .Uns .Pbot 1) := by
  exact vge_trans (vnormalize_bool_uns_iu p i) (by
    split
    · exact .vge_iu_i _
    · exact vge_refl _)

private theorem vnormalize_monotone_iu_i (chunk : MemoryChunk) (i : Int32) :
    vge (vnormalize chunk (.IU i)) (vnormalize chunk (.I i)) := by
  cases chunk with
  | Mbool =>
      simp only [vnormalize]
      split
      · constructor
      · exact .vge_uns_uns _ _ _ _ (by omega) (.pge_refl _)
  | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned
  | Mint32 | Many32 | Many64 => exact .vge_iu_i _
  | Mint64 | Mfloat32 | Mfloat64 => exact vge_refl _

private theorem vnormalize_monotone_uns_i (chunk : MemoryChunk)
    (p : aptr) (n : Nat) (i : Int32) (hi : is_uns n i) :
    vge (vnormalize chunk (.Uns p n)) (vnormalize chunk (.I i)) := by
  cases chunk with
  | Mbool => exact vnormalize_bool_uns_i p (I32.zero_ext 8 i)
  | Mint8signed =>
      simp only [vnormalize, provenance]
      by_cases hn : n < 8
      · rw [if_pos hn]
        exact .vge_uns_i p n _ (is_sign_ext_uns i 8 n hn hi)
      · rw [if_neg hn]
        exact .vge_sgn_i p 8 _ (by omega)
          (is_sign_ext_sgn i 8 8 (by omega) (by omega)
            (Or.inr (Nat.le_refl _)))
  | Mint8unsigned =>
      exact .vge_uns_i p (min n 8) _ (zero_ext_min_uns i n 8 hi)
  | Mint16signed =>
      simp only [vnormalize, provenance]
      by_cases hn : n < 16
      · rw [if_pos hn]
        exact .vge_uns_i p n _ (is_sign_ext_uns i 16 n hn hi)
      · rw [if_neg hn]
        exact .vge_sgn_i p 16 _ (by omega)
          (is_sign_ext_sgn i 16 16 (by omega) (by omega)
            (Or.inr (Nat.le_refl _)))
  | Mint16unsigned =>
      exact .vge_uns_i p (min n 16) _ (zero_ext_min_uns i n 16 hi)
  | Mint32 | Many32 | Many64 => exact .vge_uns_i p n i hi
  | Mint64 | Mfloat32 | Mfloat64 =>
      exact .vge_num_num p .Pbot (.pge_bot p)

private theorem vnormalize_monotone_uns_iu (chunk : MemoryChunk)
    (p : aptr) (n : Nat) (i : Int32) (hi : is_uns n i) :
    vge (vnormalize chunk (.Uns p n)) (vnormalize chunk (.IU i)) := by
  cases chunk with
  | Mbool => exact vnormalize_bool_uns_iu p (I32.zero_ext 8 i)
  | Mint8signed =>
      simp only [vnormalize, provenance]
      by_cases hn : n < 8
      · rw [if_pos hn]
        exact .vge_uns_iu p n _ (is_sign_ext_uns i 8 n hn hi)
      · rw [if_neg hn]
        exact .vge_sgn_iu p 8 _ (by omega)
          (is_sign_ext_sgn i 8 8 (by omega) (by omega)
            (Or.inr (Nat.le_refl _)))
  | Mint8unsigned =>
      exact .vge_uns_iu p (min n 8) _ (zero_ext_min_uns i n 8 hi)
  | Mint16signed =>
      simp only [vnormalize, provenance]
      by_cases hn : n < 16
      · rw [if_pos hn]
        exact .vge_uns_iu p n _ (is_sign_ext_uns i 16 n hn hi)
      · rw [if_neg hn]
        exact .vge_sgn_iu p 16 _ (by omega)
          (is_sign_ext_sgn i 16 16 (by omega) (by omega)
            (Or.inr (Nat.le_refl _)))
  | Mint16unsigned =>
      exact .vge_uns_iu p (min n 16) _ (zero_ext_min_uns i n 16 hi)
  | Mint32 | Many32 | Many64 => exact .vge_uns_iu p n i hi
  | Mint64 | Mfloat32 | Mfloat64 =>
      exact .vge_num_num p .Pbot (.pge_bot p)

private theorem vnormalize_monotone_uns_uns (chunk : MemoryChunk)
    (p₁ : aptr) (n₁ : Nat) (p₂ : aptr) (n₂ : Nat)
    (hn : n₂ ≤ n₁) (hp : pge p₁ p₂) :
    vge (vnormalize chunk (.Uns p₁ n₁))
      (vnormalize chunk (.Uns p₂ n₂)) := by
  cases chunk with
  | Mbool => exact .vge_uns_uns p₁ 1 p₂ 1 (Nat.le_refl _) hp
  | Mint8signed =>
      simp only [vnormalize, provenance]
      by_cases hn₁ : n₁ < 8
      · rw [if_pos hn₁, if_pos (by omega)]
        exact .vge_uns_uns p₁ n₁ p₂ n₂ hn hp
      · rw [if_neg hn₁]
        by_cases hn₂ : n₂ < 8
        · rw [if_pos hn₂]
          exact .vge_sgn_uns p₁ 8 p₂ n₂ hn₂ hp
        · rw [if_neg hn₂]
          exact .vge_sgn_sgn p₁ 8 p₂ 8 (Nat.le_refl _) hp
  | Mint8unsigned =>
      exact .vge_uns_uns p₁ (min n₁ 8) p₂ (min n₂ 8)
        (by omega) hp
  | Mint16signed =>
      simp only [vnormalize, provenance]
      by_cases hn₁ : n₁ < 16
      · rw [if_pos hn₁, if_pos (by omega)]
        exact .vge_uns_uns p₁ n₁ p₂ n₂ hn hp
      · rw [if_neg hn₁]
        by_cases hn₂ : n₂ < 16
        · rw [if_pos hn₂]
          exact .vge_sgn_uns p₁ 16 p₂ n₂ hn₂ hp
        · rw [if_neg hn₂]
          exact .vge_sgn_sgn p₁ 16 p₂ 16 (Nat.le_refl _) hp
  | Mint16unsigned =>
      exact .vge_uns_uns p₁ (min n₁ 16) p₂ (min n₂ 16)
        (by omega) hp
  | Mint32 | Many32 | Many64 =>
      exact .vge_uns_uns p₁ n₁ p₂ n₂ hn hp
  | Mint64 | Mfloat32 | Mfloat64 => exact .vge_num_num p₁ p₂ hp

private theorem vnormalize_monotone_sgn_i (chunk : MemoryChunk)
    (p : aptr) (n : Nat) (i : Int32) (hn : 0 < n) (hi : is_sgn n i) :
    vge (vnormalize chunk (.Sgn p n)) (vnormalize chunk (.I i)) := by
  cases chunk with
  | Mbool => exact vnormalize_bool_uns_i p (I32.zero_ext 8 i)
  | Mint8signed =>
      exact .vge_sgn_i p (min n 8) _ (by omega)
        (sign_ext_min_sgn i n 8 hn (by omega) hi)
  | Mint8unsigned =>
      exact .vge_uns_i p 8 _
        (is_zero_ext_uns i 8 8 (Or.inr (Nat.le_refl _)))
  | Mint16signed =>
      exact .vge_sgn_i p (min n 16) _ (by omega)
        (sign_ext_min_sgn i n 16 hn (by omega) hi)
  | Mint16unsigned =>
      exact .vge_uns_i p 16 _
        (is_zero_ext_uns i 16 16 (Or.inr (Nat.le_refl _)))
  | Mint32 | Many32 | Many64 => exact .vge_sgn_i p n i hn hi
  | Mint64 | Mfloat32 | Mfloat64 =>
      exact .vge_num_num p .Pbot (.pge_bot p)

private theorem vnormalize_monotone_sgn_iu (chunk : MemoryChunk)
    (p : aptr) (n : Nat) (i : Int32) (hn : 0 < n) (hi : is_sgn n i) :
    vge (vnormalize chunk (.Sgn p n)) (vnormalize chunk (.IU i)) := by
  cases chunk with
  | Mbool => exact vnormalize_bool_uns_iu p (I32.zero_ext 8 i)
  | Mint8signed =>
      exact .vge_sgn_iu p (min n 8) _ (by omega)
        (sign_ext_min_sgn i n 8 hn (by omega) hi)
  | Mint8unsigned =>
      exact .vge_uns_iu p 8 _
        (is_zero_ext_uns i 8 8 (Or.inr (Nat.le_refl _)))
  | Mint16signed =>
      exact .vge_sgn_iu p (min n 16) _ (by omega)
        (sign_ext_min_sgn i n 16 hn (by omega) hi)
  | Mint16unsigned =>
      exact .vge_uns_iu p 16 _
        (is_zero_ext_uns i 16 16 (Or.inr (Nat.le_refl _)))
  | Mint32 | Many32 | Many64 => exact .vge_sgn_iu p n i hn hi
  | Mint64 | Mfloat32 | Mfloat64 =>
      exact .vge_num_num p .Pbot (.pge_bot p)

private theorem vnormalize_monotone_sgn_sgn (chunk : MemoryChunk)
    (p₁ : aptr) (n₁ : Nat) (p₂ : aptr) (n₂ : Nat)
    (hn : n₂ ≤ n₁) (hp : pge p₁ p₂) :
    vge (vnormalize chunk (.Sgn p₁ n₁))
      (vnormalize chunk (.Sgn p₂ n₂)) := by
  cases chunk with
  | Mbool => exact .vge_uns_uns p₁ 1 p₂ 1 (Nat.le_refl _) hp
  | Mint8signed =>
      exact .vge_sgn_sgn p₁ (min n₁ 8) p₂ (min n₂ 8) (by omega) hp
  | Mint8unsigned => exact .vge_uns_uns p₁ 8 p₂ 8 (Nat.le_refl _) hp
  | Mint16signed =>
      exact .vge_sgn_sgn p₁ (min n₁ 16) p₂ (min n₂ 16) (by omega) hp
  | Mint16unsigned => exact .vge_uns_uns p₁ 16 p₂ 16 (Nat.le_refl _) hp
  | Mint32 | Many32 | Many64 =>
      exact .vge_sgn_sgn p₁ n₁ p₂ n₂ hn hp
  | Mint64 | Mfloat32 | Mfloat64 => exact .vge_num_num p₁ p₂ hp

private theorem vnormalize_monotone_sgn_uns (chunk : MemoryChunk)
    (p₁ : aptr) (n₁ : Nat) (p₂ : aptr) (n₂ : Nat)
    (hn : n₂ < n₁) (hp : pge p₁ p₂) :
    vge (vnormalize chunk (.Sgn p₁ n₁))
      (vnormalize chunk (.Uns p₂ n₂)) := by
  cases chunk with
  | Mbool => exact .vge_uns_uns p₁ 1 p₂ 1 (Nat.le_refl _) hp
  | Mint8signed =>
      simp only [vnormalize, provenance]
      by_cases hn₂ : n₂ < 8
      · rw [if_pos hn₂]
        exact .vge_sgn_uns p₁ (min n₁ 8) p₂ n₂ (by omega) hp
      · rw [if_neg hn₂, Nat.min_eq_right (by omega)]
        exact .vge_sgn_sgn p₁ 8 p₂ 8 (Nat.le_refl _) hp
  | Mint8unsigned =>
      exact .vge_uns_uns p₁ 8 p₂ (min n₂ 8) (by omega) hp
  | Mint16signed =>
      simp only [vnormalize, provenance]
      by_cases hn₂ : n₂ < 16
      · rw [if_pos hn₂]
        exact .vge_sgn_uns p₁ (min n₁ 16) p₂ n₂ (by omega) hp
      · rw [if_neg hn₂, Nat.min_eq_right (by omega)]
        exact .vge_sgn_sgn p₁ 16 p₂ 16 (Nat.le_refl _) hp
  | Mint16unsigned =>
      exact .vge_uns_uns p₁ 16 p₂ (min n₂ 16) (by omega) hp
  | Mint32 | Many32 | Many64 =>
      exact .vge_sgn_uns p₁ n₁ p₂ n₂ hn hp
  | Mint64 | Mfloat32 | Mfloat64 => exact .vge_num_num p₁ p₂ hp

private theorem vnormalize_monotone_num_i (chunk : MemoryChunk)
    (p : aptr) (i : Int32) :
    vge (vnormalize chunk (.Num p)) (vnormalize chunk (.I i)) := by
  cases chunk with
  | Mbool => exact vnormalize_bool_uns_i p (I32.zero_ext 8 i)
  | Mint8signed =>
      exact .vge_sgn_i p 8 _ (by omega)
        (is_sign_ext_sgn i 8 8 (by omega) (by omega) (Or.inr (Nat.le_refl _)))
  | Mint8unsigned =>
      exact .vge_uns_i p 8 _
        (is_zero_ext_uns i 8 8 (Or.inr (Nat.le_refl _)))
  | Mint16signed =>
      exact .vge_sgn_i p 16 _ (by omega)
        (is_sign_ext_sgn i 16 16 (by omega) (by omega) (Or.inr (Nat.le_refl _)))
  | Mint16unsigned =>
      exact .vge_uns_i p 16 _
        (is_zero_ext_uns i 16 16 (Or.inr (Nat.le_refl _)))
  | Mint32 | Many32 | Many64 => exact .vge_num_i p i
  | Mint64 | Mfloat32 | Mfloat64 => exact .vge_num_num p .Pbot (.pge_bot p)

private theorem vnormalize_monotone_num_iu (chunk : MemoryChunk)
    (p : aptr) (i : Int32) :
    vge (vnormalize chunk (.Num p)) (vnormalize chunk (.IU i)) := by
  cases chunk with
  | Mbool => exact vnormalize_bool_uns_iu p (I32.zero_ext 8 i)
  | Mint8signed =>
      exact .vge_sgn_iu p 8 _ (by omega)
        (is_sign_ext_sgn i 8 8 (by omega) (by omega) (Or.inr (Nat.le_refl _)))
  | Mint8unsigned =>
      exact .vge_uns_iu p 8 _
        (is_zero_ext_uns i 8 8 (Or.inr (Nat.le_refl _)))
  | Mint16signed =>
      exact .vge_sgn_iu p 16 _ (by omega)
        (is_sign_ext_sgn i 16 16 (by omega) (by omega) (Or.inr (Nat.le_refl _)))
  | Mint16unsigned =>
      exact .vge_uns_iu p 16 _
        (is_zero_ext_uns i 16 16 (Or.inr (Nat.le_refl _)))
  | Mint32 | Many32 | Many64 => exact .vge_num_iu p i
  | Mint64 | Mfloat32 | Mfloat64 => exact .vge_num_num p .Pbot (.pge_bot p)

private theorem vnormalize_monotone_num_uns (chunk : MemoryChunk)
    (p q : aptr) (n : Nat) (hp : pge p q) :
    vge (vnormalize chunk (.Num p)) (vnormalize chunk (.Uns q n)) := by
  cases chunk with
  | Mbool => exact .vge_uns_uns p 1 q 1 (Nat.le_refl _) hp
  | Mint8signed =>
      simp only [vnormalize, provenance]
      by_cases hn : n < 8
      · rw [if_pos hn]
        exact .vge_sgn_uns p 8 q n hn hp
      · rw [if_neg hn]
        exact .vge_sgn_sgn p 8 q 8 (Nat.le_refl _) hp
  | Mint8unsigned => exact .vge_uns_uns p 8 q (min n 8) (by omega) hp
  | Mint16signed =>
      simp only [vnormalize, provenance]
      by_cases hn : n < 16
      · rw [if_pos hn]
        exact .vge_sgn_uns p 16 q n hn hp
      · rw [if_neg hn]
        exact .vge_sgn_sgn p 16 q 16 (Nat.le_refl _) hp
  | Mint16unsigned => exact .vge_uns_uns p 16 q (min n 16) (by omega) hp
  | Mint32 | Many32 | Many64 => exact .vge_num_uns p q n hp
  | Mint64 | Mfloat32 | Mfloat64 => exact .vge_num_num p q hp

private theorem vnormalize_monotone_num_sgn (chunk : MemoryChunk)
    (p q : aptr) (n : Nat) (hp : pge p q) :
    vge (vnormalize chunk (.Num p)) (vnormalize chunk (.Sgn q n)) := by
  cases chunk with
  | Mbool => exact .vge_uns_uns p 1 q 1 (Nat.le_refl _) hp
  | Mint8signed => exact .vge_sgn_sgn p 8 q (min n 8) (by omega) hp
  | Mint8unsigned => exact .vge_uns_uns p 8 q 8 (Nat.le_refl _) hp
  | Mint16signed => exact .vge_sgn_sgn p 16 q (min n 16) (by omega) hp
  | Mint16unsigned => exact .vge_uns_uns p 16 q 16 (Nat.le_refl _) hp
  | Mint32 | Many32 | Many64 => exact .vge_num_sgn p q n hp
  | Mint64 | Mfloat32 | Mfloat64 => exact .vge_num_num p q hp

private theorem vnormalize_monotone_num_num (chunk : MemoryChunk)
    (p q : aptr) (hp : pge p q) :
    vge (vnormalize chunk (.Num p)) (vnormalize chunk (.Num q)) := by
  cases chunk with
  | Mbool => exact .vge_uns_uns p 1 q 1 (Nat.le_refl _) hp
  | Mint8signed => exact .vge_sgn_sgn p 8 q 8 (Nat.le_refl _) hp
  | Mint8unsigned => exact .vge_uns_uns p 8 q 8 (Nat.le_refl _) hp
  | Mint16signed => exact .vge_sgn_sgn p 16 q 16 (Nat.le_refl _) hp
  | Mint16unsigned => exact .vge_uns_uns p 16 q 16 (Nat.le_refl _) hp
  | Mint32 | Mint64 | Mfloat32 | Mfloat64 | Many32 | Many64 =>
      exact .vge_num_num p q hp

private theorem vnormalize_monotone_num_l (chunk : MemoryChunk)
    (p : aptr) (i : Int64) :
    vge (vnormalize chunk (.Num p)) (vnormalize chunk (.L i)) := by
  cases chunk with
  | Mbool => exact .vge_uns_uns p 1 .Pbot 1 (Nat.le_refl _) (.pge_bot p)
  | Mint8signed => exact .vge_sgn_sgn p 8 .Pbot 8 (Nat.le_refl _) (.pge_bot p)
  | Mint8unsigned => exact .vge_uns_uns p 8 .Pbot 8 (Nat.le_refl _) (.pge_bot p)
  | Mint16signed => exact .vge_sgn_sgn p 16 .Pbot 16 (Nat.le_refl _) (.pge_bot p)
  | Mint16unsigned => exact .vge_uns_uns p 16 .Pbot 16 (Nat.le_refl _) (.pge_bot p)
  | Mint32 | Mfloat32 | Mfloat64 | Many32 =>
      exact .vge_num_num p .Pbot (.pge_bot p)
  | Mint64 | Many64 => exact .vge_num_l p i

private theorem vnormalize_monotone_num_f (chunk : MemoryChunk)
    (p : aptr) (f : Float) :
    vge (vnormalize chunk (.Num p)) (vnormalize chunk (.F f)) := by
  cases chunk with
  | Mbool => exact .vge_uns_uns p 1 .Pbot 1 (Nat.le_refl _) (.pge_bot p)
  | Mint8signed => exact .vge_sgn_sgn p 8 .Pbot 8 (Nat.le_refl _) (.pge_bot p)
  | Mint8unsigned => exact .vge_uns_uns p 8 .Pbot 8 (Nat.le_refl _) (.pge_bot p)
  | Mint16signed => exact .vge_sgn_sgn p 16 .Pbot 16 (Nat.le_refl _) (.pge_bot p)
  | Mint16unsigned => exact .vge_uns_uns p 16 .Pbot 16 (Nat.le_refl _) (.pge_bot p)
  | Mint32 | Mint64 | Mfloat32 | Many32 =>
      exact .vge_num_num p .Pbot (.pge_bot p)
  | Mfloat64 | Many64 => exact .vge_num_f p f

private theorem vnormalize_monotone_num_s (chunk : MemoryChunk)
    (p : aptr) (f : Float32') :
    vge (vnormalize chunk (.Num p)) (vnormalize chunk (.FS f)) := by
  cases chunk with
  | Mbool => exact .vge_uns_uns p 1 .Pbot 1 (Nat.le_refl _) (.pge_bot p)
  | Mint8signed => exact .vge_sgn_sgn p 8 .Pbot 8 (Nat.le_refl _) (.pge_bot p)
  | Mint8unsigned => exact .vge_uns_uns p 8 .Pbot 8 (Nat.le_refl _) (.pge_bot p)
  | Mint16signed => exact .vge_sgn_sgn p 16 .Pbot 16 (Nat.le_refl _) (.pge_bot p)
  | Mint16unsigned => exact .vge_uns_uns p 16 .Pbot 16 (Nat.le_refl _) (.pge_bot p)
  | Mint32 | Mint64 | Mfloat64 => exact .vge_num_num p .Pbot (.pge_bot p)
  | Mfloat32 | Many32 | Many64 => exact .vge_num_s p f

private theorem vnormalize_monotone_p_p (chunk : MemoryChunk)
    (p q : aptr) (hp : pge p q) :
    vge (vnormalize chunk (.Ptr p)) (vnormalize chunk (.Ptr q)) := by
  have hpo := poffset_monotone hp
  cases chunk with
  | Mbool => exact .vge_uns_uns _ 1 _ 1 (Nat.le_refl _) hpo
  | Mint8signed => exact .vge_sgn_sgn _ 8 _ 8 (Nat.le_refl _) hpo
  | Mint8unsigned => exact .vge_uns_uns _ 8 _ 8 (Nat.le_refl _) hpo
  | Mint16signed => exact .vge_sgn_sgn _ 16 _ 16 (Nat.le_refl _) hpo
  | Mint16unsigned => exact .vge_uns_uns _ 16 _ 16 (Nat.le_refl _) hpo
  | Mint32 | Many32 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_p_p p q hp
      · exact .vge_num_num _ _ hpo
  | Mint64 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_num_num _ _ hpo
      · exact .vge_p_p p q hp
  | Mfloat32 | Mfloat64 => exact .vge_num_num _ _ hpo
  | Many64 => exact .vge_p_p p q hp

private theorem vnormalize_monotone_ip_p (chunk : MemoryChunk)
    (p q : aptr) (hp : pge p q) :
    vge (vnormalize chunk (.Ifptr p)) (vnormalize chunk (.Ptr q)) := by
  have hpo := poffset_monotone hp
  cases chunk with
  | Mbool => exact .vge_uns_uns _ 1 _ 1 (Nat.le_refl _) hpo
  | Mint8signed => exact .vge_sgn_sgn _ 8 _ 8 (Nat.le_refl _) hpo
  | Mint8unsigned => exact .vge_uns_uns _ 8 _ 8 (Nat.le_refl _) hpo
  | Mint16signed => exact .vge_sgn_sgn _ 16 _ 16 (Nat.le_refl _) hpo
  | Mint16unsigned => exact .vge_uns_uns _ 16 _ 16 (Nat.le_refl _) hpo
  | Mint32 | Many32 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_ip_p p q hp
      · exact .vge_num_num _ _ hpo
  | Mint64 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_num_num _ _ hpo
      · exact .vge_ip_p p q hp
  | Mfloat32 | Mfloat64 => exact .vge_num_num _ _ hpo
  | Many64 => exact .vge_ip_p p q hp

private theorem vnormalize_monotone_ip_ip (chunk : MemoryChunk)
    (p q : aptr) (hp : pge p q) :
    vge (vnormalize chunk (.Ifptr p)) (vnormalize chunk (.Ifptr q)) := by
  have hpo := poffset_monotone hp
  cases chunk with
  | Mbool => exact .vge_uns_uns _ 1 _ 1 (Nat.le_refl _) hpo
  | Mint8signed => exact .vge_sgn_sgn _ 8 _ 8 (Nat.le_refl _) hpo
  | Mint8unsigned => exact .vge_uns_uns _ 8 _ 8 (Nat.le_refl _) hpo
  | Mint16signed => exact .vge_sgn_sgn _ 16 _ 16 (Nat.le_refl _) hpo
  | Mint16unsigned => exact .vge_uns_uns _ 16 _ 16 (Nat.le_refl _) hpo
  | Mint32 | Many32 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_ip_ip p q hp
      · exact .vge_num_num _ _ hpo
  | Mint64 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_num_num _ _ hpo
      · exact .vge_ip_ip p q hp
  | Mfloat32 | Mfloat64 => exact .vge_num_num _ _ hpo
  | Many64 => exact .vge_ip_ip p q hp

private theorem vnormalize_monotone_ip_i (chunk : MemoryChunk)
    (p : aptr) (i : Int32) :
    vge (vnormalize chunk (.Ifptr p)) (vnormalize chunk (.I i)) := by
  cases chunk with
  | Mbool => exact vnormalize_monotone_num_i .Mbool (poffset p) i
  | Mint8signed => exact vnormalize_monotone_num_i .Mint8signed (poffset p) i
  | Mint8unsigned => exact vnormalize_monotone_num_i .Mint8unsigned (poffset p) i
  | Mint16signed => exact vnormalize_monotone_num_i .Mint16signed (poffset p) i
  | Mint16unsigned => exact vnormalize_monotone_num_i .Mint16unsigned (poffset p) i
  | Mint32 | Many32 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_ip_i p i
      · exact .vge_num_i (poffset p) i
  | Mint64 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_num_num (poffset p) .Pbot (.pge_bot _)
      · exact .vge_ip_num p .Pbot (.pge_bot _)
  | Mfloat32 | Mfloat64 => exact .vge_num_num (poffset p) .Pbot (.pge_bot _)
  | Many64 => exact .vge_ip_i p i

private theorem vnormalize_monotone_ip_iu (chunk : MemoryChunk)
    (p : aptr) (i : Int32) :
    vge (vnormalize chunk (.Ifptr p)) (vnormalize chunk (.IU i)) := by
  cases chunk with
  | Mbool => exact vnormalize_monotone_num_iu .Mbool (poffset p) i
  | Mint8signed => exact vnormalize_monotone_num_iu .Mint8signed (poffset p) i
  | Mint8unsigned => exact vnormalize_monotone_num_iu .Mint8unsigned (poffset p) i
  | Mint16signed => exact vnormalize_monotone_num_iu .Mint16signed (poffset p) i
  | Mint16unsigned => exact vnormalize_monotone_num_iu .Mint16unsigned (poffset p) i
  | Mint32 | Many32 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_ip_iu p i
      · exact .vge_num_iu (poffset p) i
  | Mint64 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_num_num (poffset p) .Pbot (.pge_bot _)
      · exact .vge_ip_num p .Pbot (.pge_bot _)
  | Mfloat32 | Mfloat64 => exact .vge_num_num (poffset p) .Pbot (.pge_bot _)
  | Many64 => exact .vge_ip_iu p i

private theorem vnormalize_monotone_ip_l (chunk : MemoryChunk)
    (p : aptr) (i : Int64) :
    vge (vnormalize chunk (.Ifptr p)) (vnormalize chunk (.L i)) := by
  cases chunk with
  | Mbool => exact vnormalize_monotone_num_l .Mbool (poffset p) i
  | Mint8signed => exact vnormalize_monotone_num_l .Mint8signed (poffset p) i
  | Mint8unsigned => exact vnormalize_monotone_num_l .Mint8unsigned (poffset p) i
  | Mint16signed => exact vnormalize_monotone_num_l .Mint16signed (poffset p) i
  | Mint16unsigned => exact vnormalize_monotone_num_l .Mint16unsigned (poffset p) i
  | Mint32 | Many32 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_ip_num p .Pbot (.pge_bot _)
      · exact .vge_num_num (poffset p) .Pbot (.pge_bot _)
  | Mint64 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_num_l (poffset p) i
      · exact .vge_ip_l p i
  | Mfloat32 | Mfloat64 => exact .vge_num_num (poffset p) .Pbot (.pge_bot _)
  | Many64 => exact .vge_ip_l p i

private theorem vnormalize_monotone_ip_f (chunk : MemoryChunk)
    (p : aptr) (f : Float) :
    vge (vnormalize chunk (.Ifptr p)) (vnormalize chunk (.F f)) := by
  cases chunk with
  | Mbool => exact vnormalize_monotone_num_f .Mbool (poffset p) f
  | Mint8signed => exact vnormalize_monotone_num_f .Mint8signed (poffset p) f
  | Mint8unsigned => exact vnormalize_monotone_num_f .Mint8unsigned (poffset p) f
  | Mint16signed => exact vnormalize_monotone_num_f .Mint16signed (poffset p) f
  | Mint16unsigned => exact vnormalize_monotone_num_f .Mint16unsigned (poffset p) f
  | Mint32 | Many32 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_ip_num p .Pbot (.pge_bot _)
      · exact .vge_num_num (poffset p) .Pbot (.pge_bot _)
  | Mint64 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_num_num (poffset p) .Pbot (.pge_bot _)
      · exact .vge_ip_num p .Pbot (.pge_bot _)
  | Mfloat32 => exact .vge_num_num (poffset p) .Pbot (.pge_bot _)
  | Mfloat64 => exact .vge_num_f (poffset p) f
  | Many64 => exact .vge_ip_f p f

private theorem vnormalize_monotone_ip_s (chunk : MemoryChunk)
    (p : aptr) (f : Float32') :
    vge (vnormalize chunk (.Ifptr p)) (vnormalize chunk (.FS f)) := by
  cases chunk with
  | Mbool => exact vnormalize_monotone_num_s .Mbool (poffset p) f
  | Mint8signed => exact vnormalize_monotone_num_s .Mint8signed (poffset p) f
  | Mint8unsigned => exact vnormalize_monotone_num_s .Mint8unsigned (poffset p) f
  | Mint16signed => exact vnormalize_monotone_num_s .Mint16signed (poffset p) f
  | Mint16unsigned => exact vnormalize_monotone_num_s .Mint16unsigned (poffset p) f
  | Mint32 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_ip_num p .Pbot (.pge_bot _)
      · exact .vge_num_num (poffset p) .Pbot (.pge_bot _)
  | Mint64 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_num_num (poffset p) .Pbot (.pge_bot _)
      · exact .vge_ip_num p .Pbot (.pge_bot _)
  | Mfloat32 => exact .vge_num_s (poffset p) f
  | Mfloat64 => exact .vge_num_num (poffset p) .Pbot (.pge_bot _)
  | Many32 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_ip_s p f
      · exact .vge_num_s (poffset p) f
  | Many64 => exact .vge_ip_s p f

private theorem vnormalize_monotone_ip_uns (chunk : MemoryChunk)
    (p q : aptr) (n : Nat) (hp : pge p q) :
    vge (vnormalize chunk (.Ifptr p)) (vnormalize chunk (.Uns q n)) := by
  have hprov := provenance_ifptr_ge hp
  cases chunk with
  | Mbool => exact .vge_uns_uns _ 1 q 1 (Nat.le_refl _) hprov
  | Mint8signed =>
      simp only [vnormalize, provenance]
      by_cases hn : n < 8
      · rw [if_pos hn]
        exact .vge_sgn_uns _ 8 q n hn hprov
      · rw [if_neg hn]
        exact .vge_sgn_sgn _ 8 q 8 (Nat.le_refl _) hprov
  | Mint8unsigned => exact .vge_uns_uns _ 8 q (min n 8) (by omega) hprov
  | Mint16signed =>
      simp only [vnormalize, provenance]
      by_cases hn : n < 16
      · rw [if_pos hn]
        exact .vge_sgn_uns _ 16 q n hn hprov
      · rw [if_neg hn]
        exact .vge_sgn_sgn _ 16 q 16 (Nat.le_refl _) hprov
  | Mint16unsigned => exact .vge_uns_uns _ 16 q (min n 16) (by omega) hprov
  | Mint32 | Many32 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_ip_uns p q n hp
      · exact .vge_num_uns (poffset p) q n hprov
  | Mint64 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_num_num (poffset p) q hprov
      · exact .vge_ip_num p q hp
  | Mfloat32 | Mfloat64 => exact .vge_num_num (poffset p) q hprov
  | Many64 => exact .vge_ip_uns p q n hp

private theorem vnormalize_monotone_ip_sgn (chunk : MemoryChunk)
    (p q : aptr) (n : Nat) (hp : pge p q) :
    vge (vnormalize chunk (.Ifptr p)) (vnormalize chunk (.Sgn q n)) := by
  have hprov := provenance_ifptr_ge hp
  cases chunk with
  | Mbool => exact .vge_uns_uns _ 1 q 1 (Nat.le_refl _) hprov
  | Mint8signed => exact .vge_sgn_sgn _ 8 q (min n 8) (by omega) hprov
  | Mint8unsigned => exact .vge_uns_uns _ 8 q 8 (Nat.le_refl _) hprov
  | Mint16signed => exact .vge_sgn_sgn _ 16 q (min n 16) (by omega) hprov
  | Mint16unsigned => exact .vge_uns_uns _ 16 q 16 (Nat.le_refl _) hprov
  | Mint32 | Many32 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_ip_sgn p q n hp
      · exact .vge_num_sgn (poffset p) q n hprov
  | Mint64 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_num_num (poffset p) q hprov
      · exact .vge_ip_num p q hp
  | Mfloat32 | Mfloat64 => exact .vge_num_num (poffset p) q hprov
  | Many64 => exact .vge_ip_sgn p q n hp

private theorem vnormalize_monotone_ip_num (chunk : MemoryChunk)
    (p q : aptr) (hp : pge p q) :
    vge (vnormalize chunk (.Ifptr p)) (vnormalize chunk (.Num q)) := by
  have hprov := provenance_ifptr_ge hp
  cases chunk with
  | Mbool => exact .vge_uns_uns _ 1 q 1 (Nat.le_refl _) hprov
  | Mint8signed => exact .vge_sgn_sgn _ 8 q 8 (Nat.le_refl _) hprov
  | Mint8unsigned => exact .vge_uns_uns _ 8 q 8 (Nat.le_refl _) hprov
  | Mint16signed => exact .vge_sgn_sgn _ 16 q 16 (Nat.le_refl _) hprov
  | Mint16unsigned => exact .vge_uns_uns _ 16 q 16 (Nat.le_refl _) hprov
  | Mint32 | Many32 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_ip_num p q hp
      · exact .vge_num_num (poffset p) q hprov
  | Mint64 =>
      cases hptr : Archi.ptr64 <;> simp [vnormalize, provenance, hptr]
      · exact .vge_num_num (poffset p) q hprov
      · exact .vge_ip_num p q hp
  | Mfloat32 | Mfloat64 => exact .vge_num_num (poffset p) q hprov
  | Many64 => exact .vge_ip_num p q hp

/-- `ValueDomain.vnormalize_monotone`. -/
theorem vnormalize_monotone (chunk : MemoryChunk) {x y : aval}
    (h : vge x y) : vge (vnormalize chunk x) (vnormalize chunk y) := by
  cases h with
  | vge_bot v => exact .vge_bot _
  | vge_i i | vge_l i | vge_f i | vge_s i | vge_iu i => exact vge_refl _
  | vge_iu_i i => exact vnormalize_monotone_iu_i chunk i
  | vge_uns_i p n i hi => exact vnormalize_monotone_uns_i chunk p n i hi
  | vge_uns_iu p n i hi => exact vnormalize_monotone_uns_iu chunk p n i hi
  | vge_uns_uns p₁ n₁ p₂ n₂ hn hp =>
      exact vnormalize_monotone_uns_uns chunk p₁ n₁ p₂ n₂ hn hp
  | vge_sgn_i p n i hn hi => exact vnormalize_monotone_sgn_i chunk p n i hn hi
  | vge_sgn_iu p n i hn hi => exact vnormalize_monotone_sgn_iu chunk p n i hn hi
  | vge_sgn_sgn p₁ n₁ p₂ n₂ hn hp =>
      exact vnormalize_monotone_sgn_sgn chunk p₁ n₁ p₂ n₂ hn hp
  | vge_sgn_uns p₁ n₁ p₂ n₂ hn hp =>
      exact vnormalize_monotone_sgn_uns chunk p₁ n₁ p₂ n₂ hn hp
  | vge_num_i p i => exact vnormalize_monotone_num_i chunk p i
  | vge_num_l p i => exact vnormalize_monotone_num_l chunk p i
  | vge_num_f p f => exact vnormalize_monotone_num_f chunk p f
  | vge_num_s p f => exact vnormalize_monotone_num_s chunk p f
  | vge_num_iu p i => exact vnormalize_monotone_num_iu chunk p i
  | vge_num_uns p q n hp => exact vnormalize_monotone_num_uns chunk p q n hp
  | vge_num_sgn p q n hp => exact vnormalize_monotone_num_sgn chunk p q n hp
  | vge_num_num p q hp => exact vnormalize_monotone_num_num chunk p q hp
  | vge_p_p p q hp => exact vnormalize_monotone_p_p chunk p q hp
  | vge_ip_p p q hp => exact vnormalize_monotone_ip_p chunk p q hp
  | vge_ip_ip p q hp => exact vnormalize_monotone_ip_ip chunk p q hp
  | vge_ip_i p i => exact vnormalize_monotone_ip_i chunk p i
  | vge_ip_l p i => exact vnormalize_monotone_ip_l chunk p i
  | vge_ip_f p f => exact vnormalize_monotone_ip_f chunk p f
  | vge_ip_s p f => exact vnormalize_monotone_ip_s chunk p f
  | vge_ip_iu p i => exact vnormalize_monotone_ip_iu chunk p i
  | vge_ip_uns p q n hp => exact vnormalize_monotone_ip_uns chunk p q n hp
  | vge_ip_sgn p q n hp => exact vnormalize_monotone_ip_sgn chunk p q n hp
  | vge_ip_num p q hp => exact vnormalize_monotone_ip_num chunk p q hp

/-! ## Partial trees over integer offsets -/

namespace ZTree

abbrev t (A : Type u) := PTree.t A
def empty (A : Type u) : t A := PTree.empty A
def get (i : Int) (m : t A) : Option A := PTree.get (ZIndexed.index i) m
def set (i : Int) (x : A) (m : t A) : t A :=
  PTree.set (ZIndexed.index i) x m
def remove (i : Int) (m : t A) : t A := PTree.remove (ZIndexed.index i) m
def beq (f : A → A → Bool) (m₁ m₂ : t A) : Bool := PTree.beq f m₁ m₂
def combine (f : Option A → Option B → Option C) (m₁ : t A) (m₂ : t B) : t C :=
  PTree.combine f m₁ m₂

@[simp] theorem gempty (i : Int) : get i (empty A) = none := PTree.gempty ..
theorem gss (i : Int) (x : A) (m : t A) : get i (set i x m) = some x :=
  PTree.gss ..
theorem gso (i j : Int) (x : A) (m : t A) (h : i ≠ j) :
    get i (set j x m) = get i m := by
  apply PTree.gso
  exact fun e => h (ZIndexed.index_injective e)
theorem gsspec (i j : Int) (x : A) (m : t A) :
    get i (set j x m) = if i = j then some x else get i m := by
  by_cases h : i = j
  · subst j
    simp [gss]
  · simp [h, gso i j x m h]
theorem grs (i : Int) (m : t A) : get i (remove i m) = none := PTree.grs ..
theorem gro (i j : Int) (m : t A) (h : i ≠ j) :
    get i (remove j m) = get i m := by
  apply PTree.gro
  exact fun e => h (ZIndexed.index_injective e)
theorem grspec (i j : Int) (m : t A) :
    get i (remove j m) = if i = j then none else get i m := by
  by_cases h : i = j
  · subst j
    simp [grs]
  · simp [h, gro i j m h]
theorem beq_sound (f : A → A → Bool) (m₁ m₂ : t A)
    (h : beq f m₁ m₂ = true) (i : Int) :
    match get i m₁, get i m₂ with
    | none, none => True
    | some x₁, some x₂ => f x₁ x₂ = true
    | _, _ => False :=
  (PTree.beq_correct f m₁ m₂).mp h (ZIndexed.index i)
theorem gcombine (f : Option A → Option B → Option C)
    (hf : f none none = none) (m₁ : t A) (m₂ : t B) (i : Int) :
    get i (combine f m₁ m₂) = f (get i m₁) (get i m₂) :=
  PTree.gcombine f hf m₁ m₂ (ZIndexed.index i)

end ZTree

/-! ## Abstracting memory blocks -/

/-- `ValueDomain.acontent`. -/
inductive acontent : Type where
  | ACval (chunk : MemoryChunk) (av : aval)
  deriving DecidableEq

/-- `ValueDomain.eq_acontent`. -/
def eq_acontent (c₁ c₂ : acontent) : Decidable (c₁ = c₂) := inferInstance

/-- `ValueDomain.ablock`. -/
structure ablock : Type where
  ab_contents : ZTree.t acontent
  ab_summary : aptr

/-- `ValueDomain.ablock_init`. -/
def ablock_init (p : aptr) : ablock := ⟨ZTree.empty acontent, p⟩

/-- `ValueDomain.chunk_compat`. -/
def chunk_compat : MemoryChunk → MemoryChunk → Bool
  | .Mint8signed, .Mint8signed | .Mint8signed, .Mint8unsigned
  | .Mint8unsigned, .Mint8signed | .Mint8unsigned, .Mint8unsigned
  | .Mint16signed, .Mint16signed | .Mint16signed, .Mint16unsigned
  | .Mint16unsigned, .Mint16signed | .Mint16unsigned, .Mint16unsigned
  | .Mint32, .Mint32 | .Mfloat32, .Mfloat32 | .Mint64, .Mint64
  | .Mfloat64, .Mfloat64 | .Many32, .Many32 | .Many64, .Many64 => true
  | _, _ => false

/-- `ValueDomain.ablock_load`. -/
def ablock_load (chunk : MemoryChunk) (ab : ablock) (i : Int) : aval :=
  match ZTree.get i ab.ab_contents with
  | none => vnormalize chunk (.Ifptr ab.ab_summary)
  | some (.ACval chunk' av) =>
      if chunk_compat chunk chunk' then vnormalize chunk av
      else vnormalize chunk (.Ifptr ab.ab_summary)

/-- `ValueDomain.ablock_load_anywhere`. -/
def ablock_load_anywhere (chunk : MemoryChunk) (ab : ablock) : aval :=
  vnormalize chunk (.Ifptr ab.ab_summary)

/-- `ValueDomain.inval_after`. -/
def inval_after (lo hi : Int) (c : ZTree.t acontent) : ZTree.t acontent :=
  CountedLoop.up (fun i c' => ZTree.remove i c') lo hi c

/-- `ValueDomain.inval_if`. -/
def inval_if (hi lo : Int) (c : ZTree.t acontent) : ZTree.t acontent :=
  match ZTree.get lo c with
  | none => c
  | some (.ACval chunk _) =>
      if lo + size_chunk chunk ≤ hi then c else ZTree.remove lo c

/-- `ValueDomain.inval_before`. -/
def inval_before (hi lo : Int) (c : ZTree.t acontent) : ZTree.t acontent :=
  CountedLoop.up (inval_if hi) lo hi c

/-- `ValueDomain.ablock_store`. -/
def ablock_store (chunk : MemoryChunk) (ab : ablock) (i : Int) (av : aval) :
    ablock :=
  ⟨ZTree.set i (.ACval chunk av)
      (inval_before i (i - 7)
        (inval_after (i + 1) (i + size_chunk chunk) ab.ab_contents)),
    vplub av ab.ab_summary⟩

/-- `ValueDomain.ablock_store_anywhere`. -/
def ablock_store_anywhere (_chunk : MemoryChunk) (ab : ablock) (av : aval) :
    ablock :=
  ablock_init (vplub av ab.ab_summary)

/-- `ValueDomain.ablock_loadbytes`. -/
def ablock_loadbytes (ab : ablock) : aptr := ab.ab_summary

/-- `ValueDomain.ablock_storebytes`. -/
def ablock_storebytes (ab : ablock) (p : aptr) (ofs sz : Int) : ablock :=
  ⟨inval_before ofs (ofs - 7)
      (inval_after ofs (ofs + sz) ab.ab_contents),
    plub p ab.ab_summary⟩

/-- `ValueDomain.ablock_storebytes_anywhere`. -/
def ablock_storebytes_anywhere (ab : ablock) (p : aptr) : ablock :=
  ablock_init (plub p ab.ab_summary)

/-- `ValueDomain.smatch`. -/
def smatch (bc : block_classification) (m : Mem) (b : Block) (p : aptr) : Prop :=
  (∀ chunk ofs v, Mem.load chunk m b ofs = some v →
    vmatch bc v (.Ifptr p)) ∧
  (∀ ofs b' ofs' q i,
    Mem.loadbytes m b ofs 1 = some [.Fragment (.Vptr b' ofs') q i] →
    pmatch bc b' ofs' p)

/-- `ValueDomain.loadbytes_load_ext`. -/
theorem loadbytes_load_ext (b : Block) (m m' : Mem)
    (hbytes : ∀ ofs n bytes,
      Mem.loadbytes m' b ofs n = some bytes → 0 ≤ n →
      Mem.loadbytes m b ofs n = some bytes)
    (chunk : MemoryChunk) (ofs : Int) (v : Val)
    (hload : Mem.load chunk m' b ofs = some v) :
    Mem.load chunk m b ofs = some v := by
  rcases Mem.load_loadbytes chunk m' b ofs v hload with
    ⟨bytes, hbs, hv⟩
  have hva := Mem.load_valid_access m' chunk b ofs v hload
  rw [hv]
  exact Mem.loadbytes_load chunk m b ofs bytes
    (hbytes ofs (size_chunk chunk) bytes hbs (by have := size_chunk_pos chunk; omega))
    hva.2

/-- `ValueDomain.smatch_ext`. -/
theorem smatch_ext {bc : block_classification} {m : Mem} {b : Block}
    {p : aptr} {m' : Mem} (h : smatch bc m b p)
    (hext : ∀ ofs n bytes,
      Mem.loadbytes m' b ofs n = some bytes → 0 ≤ n →
      Mem.loadbytes m b ofs n = some bytes) :
    smatch bc m' b p := by
  constructor
  · intro chunk ofs v hload
    exact h.1 chunk ofs v (loadbytes_load_ext b m m' hext chunk ofs v hload)
  · intro ofs b' ofs' qty i hload
    exact h.2 ofs b' ofs' qty i (hext ofs 1 _ hload (by omega))

/-- `ValueDomain.smatch_inv`. -/
theorem smatch_inv {bc : block_classification} {m : Mem} {b : Block}
    {p : aptr} {m' : Mem} (h : smatch bc m b p)
    (heq : ∀ ofs n, 0 ≤ n →
      Mem.loadbytes m' b ofs n = Mem.loadbytes m b ofs n) :
    smatch bc m' b p := by
  apply smatch_ext h
  intro ofs n bytes hload hn
  rwa [heq ofs n hn] at hload

/-- `ValueDomain.smatch_ge`. -/
theorem smatch_ge {bc : block_classification} {m : Mem} {b : Block}
    {p q : aptr} (h : smatch bc m b p) (hpq : pge q p) :
    smatch bc m b q := by
  constructor
  · intro chunk ofs v hload
    exact vmatch_ge (.vge_ip_ip q p hpq) (h.1 chunk ofs v hload)
  · intro ofs b' ofs' qty i hload
    exact pmatch_ge hpq (h.2 ofs b' ofs' qty i hload)

/-- `ValueDomain.In_loadbytes`. -/
theorem In_loadbytes (m : Mem) (b : Block) (byte : Memval) (n ofs : Int)
    (bytes : List Memval) (hload : Mem.loadbytes m b ofs n = some bytes)
    (hmem : byte ∈ bytes) :
    ∃ ofs', ofs ≤ ofs' ∧ ofs' < ofs + n ∧
      Mem.loadbytes m b ofs' 1 = some [byte] := by
  by_cases hn : n ≤ 0
  · have he := Mem.loadbytes_empty m b ofs n hn
    rw [he] at hload
    injection hload with hb
    subst bytes
    contradiction
  · have hsplit : Mem.loadbytes m b ofs (1 + (n - 1)) = some bytes := by
      simpa [show 1 + (n - 1) = n by omega] using hload
    rcases Mem.loadbytes_split m b ofs 1 (n - 1) bytes hsplit (by omega)
      (by omega) with ⟨bytes₁, bytes₂, hload₁, hload₂, hcat⟩
    have hlen := Mem.loadbytes_length m b ofs 1 bytes₁ hload₁
    have hshape : ∃ byte₁, bytes₁ = [byte₁] := by
      cases bytes₁ with
      | nil => simp at hlen
      | cons byte₁ tail =>
          cases tail with
          | nil => exact ⟨byte₁, rfl⟩
          | cons _ _ => simp at hlen
    rcases hshape with ⟨byte₁, rfl⟩
    subst bytes
    simp only [List.singleton_append, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact ⟨ofs, by omega, by omega, hload₁⟩
    · rcases In_loadbytes m b byte (n - 1) (ofs + 1) bytes₂ hload₂ hmem with
        ⟨ofs', hlo, hhi, hone⟩
      exact ⟨ofs', by omega, by omega, hone⟩
termination_by n.toNat
decreasing_by omega

/-- `ValueDomain.smatch_loadbytes`. -/
theorem smatch_loadbytes {bc : block_classification} {m : Mem} {b : Block}
    {p : aptr} {b' : Block} {ofs' : Ptrofs} {q : Quantity} {i : Nat}
    {n ofs : Int} {bytes : List Memval}
    (hload : Mem.loadbytes m b ofs n = some bytes) (hsm : smatch bc m b p)
    (hmem : Memval.Fragment (.Vptr b' ofs') q i ∈ bytes) :
    pmatch bc b' ofs' p := by
  rcases In_loadbytes m b (.Fragment (.Vptr b' ofs') q i) n ofs bytes hload hmem with
    ⟨ofs₁, _, _, hone⟩
  exact hsm.2 ofs₁ b' ofs' q i hone

/-- `ValueDomain.loadbytes_provenance`. -/
theorem loadbytes_provenance (m : Mem) (b : Block) (ofs' : Int)
    (byte : Memval) (n ofs : Int) (bytes : List Memval)
    (hload : Mem.loadbytes m b ofs n = some bytes)
    (hone : Mem.loadbytes m b ofs' 1 = some [byte])
    (hrange : ofs ≤ ofs' ∧ ofs' < ofs + n) : byte ∈ bytes := by
  have hn : 0 < n := by omega
  have hsplit : Mem.loadbytes m b ofs (1 + (n - 1)) = some bytes := by
    simpa [show 1 + (n - 1) = n by omega] using hload
  rcases Mem.loadbytes_split m b ofs 1 (n - 1) bytes hsplit (by omega)
    (by omega) with ⟨bytes₁, bytes₂, hload₁, hload₂, hcat⟩
  have hlen := Mem.loadbytes_length m b ofs 1 bytes₁ hload₁
  have hshape : ∃ byte₁, bytes₁ = [byte₁] := by
    cases bytes₁ with
    | nil => simp at hlen
    | cons byte₁ tail =>
        cases tail with
        | nil => exact ⟨byte₁, rfl⟩
        | cons _ _ => simp at hlen
  rcases hshape with ⟨byte₁, rfl⟩
  subst bytes
  simp only [List.singleton_append, List.mem_cons]
  by_cases heq : ofs = ofs'
  · subst ofs'
    rw [hload₁] at hone
    injection hone with hb
    exact Or.inl (List.cons.inj hb).1.symm
  · exact Or.inr (loadbytes_provenance m b ofs' byte (n - 1) (ofs + 1)
      bytes₂ hload₂ hone (by omega))
termination_by n.toNat
decreasing_by omega

/-- `ValueDomain.storebytes_provenance`. -/
theorem storebytes_provenance {m : Mem} {b : Block} {ofs : Int}
    {bytes : List Memval} {m' : Mem} {b' : Block} {ofs' : Int}
    {byte : Memval} (hstore : Mem.storebytes m b ofs bytes = some m')
    (hload : Mem.loadbytes m' b' ofs' 1 = some [byte]) :
    byte ∈ bytes ∨ Mem.loadbytes m b' ofs' 1 = some [byte] := by
  by_cases hb : b' = b
  · subst b'
    by_cases hleft : ofs' + 1 ≤ ofs
    · right
      rw [← hload]
      exact (Mem.loadbytes_storebytes_other m b ofs bytes m' hstore b ofs' 1
        (by omega) (Or.inr (Or.inl hleft))).symm
    · by_cases hright : ofs + bytes.length ≤ ofs'
      · right
        rw [← hload]
        exact (Mem.loadbytes_storebytes_other m b ofs bytes m' hstore b ofs' 1
          (by omega) (Or.inr (Or.inr hright))).symm
      · left
        exact loadbytes_provenance m' b ofs' byte (bytes.length : Int) ofs bytes
          (Mem.loadbytes_storebytes_same m b ofs bytes m' hstore) hload (by omega)
  · right
    rw [← hload]
    exact (Mem.loadbytes_storebytes_other m b ofs bytes m' hstore b' ofs' 1
      (by omega) (Or.inl hb)).symm

/-- `ValueDomain.store_provenance`. -/
theorem store_provenance {chunk : MemoryChunk} {m : Mem} {b : Block}
    {ofs : Int} {v : Val} {m' : Mem} {b' : Block} {ofs' : Int}
    {b'' : Block} {ofs'' : Ptrofs} {q : Quantity} {i : Nat}
    (hstore : Mem.store chunk m b ofs v = some m')
    (hload : Mem.loadbytes m' b' ofs' 1 =
      some [.Fragment (.Vptr b'' ofs'') q i]) :
    (v = .Vptr b'' ofs'' ∧
      (chunk = .Mint32 ∨ chunk = .Many32 ∨ chunk = .Mint64 ∨
        chunk = .Many64)) ∨
    Mem.loadbytes m b' ofs' 1 = some [.Fragment (.Vptr b'' ofs'') q i] := by
  have hsb := Mem.store_storebytes m b ofs chunk v m' hstore
  rcases storebytes_provenance hsb hload with hin | hold
  · left
    have hshape := encode_val_shape chunk v
    generalize henc : encode_val chunk v = encoded at hin hshape
    cases hshape with
    | f qty j mvl hchunks hqty hsize hrest =>
        simp only [List.mem_cons] at hin
        rcases hin with hhead | htail
        · have hv : v = .Vptr b'' ofs'' := by
            obtain ⟨hv, _, _⟩ := Memval.Fragment.inj hhead
            exact hv.symm
          exact ⟨hv, hchunks⟩
        · obtain ⟨k, hfrag, _⟩ := hrest _ htail
          have hv : v = .Vptr b'' ofs'' := by
            obtain ⟨hv, _, _⟩ := Memval.Fragment.inj hfrag
            exact hv.symm
          exact ⟨hv, hchunks⟩
    | b byte mvl hv hrest =>
        simp only [List.mem_cons] at hin
        rcases hin with hhead | htail
        · exact Memval.noConfusion hhead
        · obtain ⟨byte', hbyte⟩ := hrest _ htail
          exact Memval.noConfusion hbyte
    | u mvl hrest =>
        simp only [List.mem_cons] at hin
        rcases hin with hhead | htail
        · exact Memval.noConfusion hhead
        · exact Memval.noConfusion (hrest _ htail)
  · exact Or.inr hold

/-- `ValueDomain.smatch_store`. -/
theorem smatch_store {bc : block_classification} {chunk : MemoryChunk}
    {m : Mem} {b : Block} {ofs : Int} {v : Val} {m' : Mem} {b' : Block}
    {p : aptr} {av : aval} (hstore : Mem.store chunk m b ofs v = some m')
    (hsm : smatch bc m b' p) (hv : vmatch bc v av) :
    smatch bc m' b' (vplub av p) := by
  constructor
  · intro chunk' ofs' v' hload
    apply vmatch_ifptr v' (vplub av p)
    intro bx ofsx heq
    subst v'
    rcases Mem.load_pointer_store chunk m b ofs v m' chunk' b' ofs' bx ofsx
      hstore hload with hsame | hother
    · rw [hsame.1] at hv
      cases vmatch_vplub_l p hv with
      | vmatch_ifptr_p _ _ _ hp => exact hp
    · have hold : Mem.load chunk' m b' ofs' = some (.Vptr bx ofsx) := by
        rw [← hload]
        exact (Mem.load_store_other chunk m b ofs v m' hstore chunk' b' ofs'
          hother).symm
      cases hsm.1 chunk' ofs' (.Vptr bx ofsx) hold with
      | vmatch_ifptr_p _ _ _ hp => exact pmatch_vplub av hp
  · intro ofs' bx ofsx qty i hload
    rcases store_provenance hstore hload with hnew | hold
    · rw [hnew.1] at hv
      cases vmatch_vplub_l p hv with
      | vmatch_ifptr_p _ _ _ hp => exact hp
    · exact pmatch_vplub av (hsm.2 ofs' bx ofsx qty i hold)

private theorem load_result_ptr_inv (chunk : MemoryChunk) (v : Val)
    (bx : Block) (ofsx : Ptrofs)
    (hchunks : chunk = .Mint32 ∨ chunk = .Many32 ∨ chunk = .Mint64 ∨
      chunk = .Many64)
    (h : Val.load_result chunk v = .Vptr bx ofsx) : v = .Vptr bx ofsx := by
  rcases hchunks with rfl | rfl | rfl | rfl <;>
    cases v <;> simp [Val.load_result, Archi.ptr64] at h ⊢
  all_goals exact h

private theorem fragment_mem_of_load_pointer (chunk : MemoryChunk) (m : Mem)
    (b : Block) (ofs : Int) (bx : Block) (ofsx : Ptrofs)
    (hload : Mem.load chunk m b ofs = some (.Vptr bx ofsx)) :
    ∃ bytes qty i, Mem.loadbytes m b ofs (size_chunk chunk) = some bytes ∧
      Memval.Fragment (.Vptr bx ofsx) qty i ∈ bytes := by
  rcases Mem.load_loadbytes chunk m b ofs (.Vptr bx ofsx) hload with
    ⟨bytes, hbytes, hdec⟩
  cases bytes with
  | nil =>
      have hlen := Mem.loadbytes_length m b ofs (size_chunk chunk) [] hbytes
      have hpos := size_chunk_pos chunk
      simp at hlen
      omega
  | cons byte rest =>
      have hshape := decode_val_shape chunk byte rest
      generalize hres : decode_val chunk (byte :: rest) = result at hshape hdec
      cases hshape with
      | f val qty i mvl hchunks hqty hsize hrest =>
          have hval : Val.load_result chunk val = .Vptr bx ofsx := hdec.symm
          have hv : val = .Vptr bx ofsx :=
            load_result_ptr_inv chunk val bx ofsx hchunks hval
          subst val
          exact ⟨_, _, _, hbytes, List.mem_cons_self⟩
      | b =>
          subst result
          contradiction
      | u mvl => exact Val.noConfusion hdec

/-- `ValueDomain.smatch_storebytes`. -/
theorem smatch_storebytes {bc : block_classification} {m : Mem} {b : Block}
    {ofs : Int} {bytes : List Memval} {m' : Mem} {b' : Block}
    {p p' : aptr} (hstore : Mem.storebytes m b ofs bytes = some m')
    (hsm : smatch bc m b' p)
    (hp : ∀ bx ofsx qty i,
      Memval.Fragment (.Vptr bx ofsx) qty i ∈ bytes →
      pmatch bc bx ofsx p') :
    smatch bc m' b' (plub p' p) := by
  constructor
  · intro chunk ofs' v hload
    apply vmatch_ifptr v (plub p' p)
    intro bx ofsx heq
    subst v
    rcases fragment_mem_of_load_pointer chunk m' b' ofs' bx ofsx hload with
      ⟨loaded, qty, i, hloaded, hin⟩
    rcases In_loadbytes m' b' (.Fragment (.Vptr bx ofsx) qty i)
      (size_chunk chunk) ofs' loaded hloaded hin with ⟨loc, _, _, hone⟩
    rcases storebytes_provenance hstore hone with hnew | hold
    · exact pmatch_ge (pge_lub_l p' p) (hp bx ofsx qty i hnew)
    · exact pmatch_ge (pge_lub_r p' p) (hsm.2 loc bx ofsx qty i hold)
  · intro loc bx ofsx qty i hone
    rcases storebytes_provenance hstore hone with hnew | hold
    · exact pmatch_ge (pge_lub_l p' p) (hp bx ofsx qty i hnew)
    · exact pmatch_ge (pge_lub_r p' p) (hsm.2 loc bx ofsx qty i hold)

/-- `ValueDomain.bmatch`. -/
def bmatch (bc : block_classification) (m : Mem) (b : Block) (ab : ablock) : Prop :=
  smatch bc m b ab.ab_summary ∧
  ∀ chunk ofs v, Mem.load chunk m b ofs = some v →
    vmatch bc v (ablock_load chunk ab ofs)

/-- `ValueDomain.ablock_load_sound`. -/
theorem ablock_load_sound {bc : block_classification} {m : Mem} {b : Block}
    {ab : ablock} (h : bmatch bc m b ab) (chunk : MemoryChunk)
    (ofs : Int) (v : Val) (hload : Mem.load chunk m b ofs = some v) :
    vmatch bc v (ablock_load chunk ab ofs) :=
  h.2 chunk ofs v hload

/-- `ValueDomain.ablock_load_anywhere_sound`. -/
theorem ablock_load_anywhere_sound {bc : block_classification} {m : Mem}
    {b : Block} {ab : ablock} (h : bmatch bc m b ab)
    (chunk : MemoryChunk) (ofs : Int) (v : Val)
    (hload : Mem.load chunk m b ofs = some v) :
    vmatch bc v (ablock_load_anywhere chunk ab) :=
  vnormalize_cast chunk m b ofs v ab.ab_summary hload
    (h.1.1 chunk ofs v hload)

/-- `ValueDomain.ablock_init_sound`. -/
theorem ablock_init_sound {bc : block_classification} {m : Mem} {b : Block}
    {p : aptr} (h : smatch bc m b p) : bmatch bc m b (ablock_init p) := by
  constructor
  · exact h
  · intro chunk ofs v hload
    simp only [ablock_load, ablock_init, ZTree.gempty]
    exact vnormalize_cast chunk m b ofs v p hload (h.1 chunk ofs v hload)

/-- `ValueDomain.bmatch_ext`. -/
theorem bmatch_ext {bc : block_classification} {m : Mem} {b : Block}
    {ab : ablock} {m' : Mem} (h : bmatch bc m b ab)
    (hext : ∀ ofs n bytes,
      Mem.loadbytes m' b ofs n = some bytes → 0 ≤ n →
      Mem.loadbytes m b ofs n = some bytes) :
    bmatch bc m' b ab := by
  constructor
  · exact smatch_ext h.1 hext
  · intro chunk ofs v hload
    exact h.2 chunk ofs v (loadbytes_load_ext b m m' hext chunk ofs v hload)

/-- `ValueDomain.bmatch_inv`. -/
theorem bmatch_inv {bc : block_classification} {m : Mem} {b : Block}
    {ab : ablock} {m' : Mem} (h : bmatch bc m b ab)
    (heq : ∀ ofs n, 0 ≤ n →
      Mem.loadbytes m' b ofs n = Mem.loadbytes m b ofs n) :
    bmatch bc m' b ab := by
  apply bmatch_ext h
  intro ofs n bytes hload hn
  rwa [heq ofs n hn] at hload

/-- `ValueDomain.ablock_store_anywhere_sound`. -/
theorem ablock_store_anywhere_sound {bc : block_classification}
    {chunk : MemoryChunk} {m : Mem} {b : Block} {ofs : Int} {v : Val}
    {m' : Mem} {ab : ablock} {av : aval}
    (hstore : Mem.store chunk m b ofs v = some m') (h : bmatch bc m b ab)
    (hv : vmatch bc v av) :
    bmatch bc m' b (ablock_store_anywhere chunk ab av) := by
  exact ablock_init_sound (smatch_store hstore h.1 hv)

/-- `ValueDomain.inval_after_contents`. -/
theorem inval_after_contents {chunk : MemoryChunk} {av : aval}
    {i lo hi : Int} {c : ZTree.t acontent}
    (h : ZTree.get i (inval_after lo hi c) = some (.ACval chunk av)) :
    ZTree.get i c = some (.ACval chunk av) ∧ (i < lo ∨ hi ≤ i) := by
  let P := fun (hi' : Int) (c' : ZTree.t acontent) =>
    ZTree.get i c' = some (.ACval chunk av) →
      ZTree.get i c = some (.ACval chunk av) ∧ (i < lo ∨ hi' ≤ i)
  have hP : P hi (inval_after lo hi c) := by
    unfold inval_after
    apply CountedLoop.up_induction
    · intro j c' hj hrec hget
      rw [ZTree.grspec] at hget
      by_cases heq : i = j
      · simp [heq] at hget
      · rw [if_neg heq] at hget
        rcases hrec hget with ⟨hbase, houtside⟩
        exact ⟨hbase, houtside.elim Or.inl (fun hji => Or.inr (by omega))⟩
    · intro hget
      refine ⟨hget, ?_⟩
      have hmin : min lo hi ≤ lo := Int.min_le_left lo hi
      by_cases hil : i < lo
      · exact Or.inl hil
      · exact Or.inr (by omega)
  exact hP h

/-- `ValueDomain.inval_before_outside`. -/
theorem inval_before_outside {i hi lo : Int} {c : ZTree.t acontent}
    (houtside : i < lo ∨ hi ≤ i) :
    ZTree.get i (inval_before hi lo c) = ZTree.get i c := by
  let P := fun (_j : Int) (c' : ZTree.t acontent) =>
    ZTree.get i c' = ZTree.get i c
  have hP : P hi (inval_before hi lo c) := by
    unfold inval_before
    apply CountedLoop.up_induction
    · intro j c' hj hrec
      have hne : i ≠ j := by
        intro heq
        subst j
        rcases houtside with hlt | hge <;> omega
      cases hget : ZTree.get j c' with
      | none => simp [inval_if, hget, P, hrec]
      | some x =>
          cases x with
          | ACval chunk av =>
              by_cases hfit : j + size_chunk chunk ≤ hi
              · simp [inval_if, hget, hfit, P, hrec]
              · simp [inval_if, hget, hfit, P, ZTree.gro i j c' hne, hrec]
    · rfl
  exact hP

/-- `ValueDomain.inval_before_contents_1`. -/
theorem inval_before_contents_1 {i : Int} {chunk : MemoryChunk} {av : aval}
    {lo hi : Int} {c : ZTree.t acontent} (hrange : lo ≤ i ∧ i < hi)
    (h : ZTree.get i (inval_before hi lo c) = some (.ACval chunk av)) :
    ZTree.get i c = some (.ACval chunk av) ∧ i + size_chunk chunk ≤ hi := by
  let P := fun (hi' : Int) (c' : ZTree.t acontent) =>
    ZTree.get i c' = some (.ACval chunk av) →
      ZTree.get i c = some (.ACval chunk av) ∧
        (lo ≤ i ∧ i < hi' → i + size_chunk chunk ≤ hi)
  have hP : P hi (inval_before hi lo c) := by
    unfold inval_before
    apply CountedLoop.up_induction
    · intro j c' hj hrec hget
      have hstep :
          ZTree.get i c' = some (.ACval chunk av) ∧
            (i = j → i + size_chunk chunk ≤ hi) := by
        cases hgetj : ZTree.get j c' with
        | none =>
            simp only [inval_if, hgetj] at hget
            refine ⟨hget, ?_⟩
            intro heq
            subst j
            rw [hgetj] at hget
            contradiction
        | some x =>
            cases x with
            | ACval chunk' av' =>
                by_cases hfit : j + size_chunk chunk' ≤ hi
                · simp [inval_if, hgetj, hfit] at hget
                  refine ⟨hget, ?_⟩
                  intro heq
                  subst j
                  rw [hgetj] at hget
                  cases hget
                  exact hfit
                · simp [inval_if, hgetj, hfit] at hget
                  rw [ZTree.grspec] at hget
                  by_cases heq : i = j
                  · simp [heq] at hget
                  · rw [if_neg heq] at hget
                    exact ⟨hget, fun hij => (heq hij).elim⟩
      rcases hrec hstep.1 with ⟨hbase, hbound⟩
      refine ⟨hbase, ?_⟩
      intro hirange
      by_cases heq : i = j
      · exact hstep.2 heq
      · exact hbound ⟨hirange.1, by omega⟩
    · intro hget
      refine ⟨hget, ?_⟩
      intro himpossible
      have hmin : min lo hi ≤ lo := Int.min_le_left lo hi
      omega
  exact ⟨(hP h).1, (hP h).2 hrange⟩

/-- `ValueDomain.max_size_chunk`. -/
theorem max_size_chunk (chunk : MemoryChunk) : size_chunk chunk ≤ 8 := by
  cases chunk <;> decide

/-- `ValueDomain.inval_before_contents`. -/
theorem inval_before_contents {i : Int} {c : ZTree.t acontent}
    {chunk' : MemoryChunk} {av' : aval} {j : Int}
    (h : ZTree.get j (inval_before i (i - 7) c) =
      some (.ACval chunk' av')) :
    ZTree.get j c = some (.ACval chunk' av') ∧
      (j + size_chunk chunk' ≤ i ∨ i ≤ j) := by
  by_cases hlow : j < i - 7
  · have hout := inval_before_outside (c := c) (i := j) (hi := i)
      (lo := i - 7) (Or.inl hlow)
    rw [hout] at h
    exact ⟨h, Or.inl (by have := max_size_chunk chunk'; omega)⟩
  · by_cases hhigh : j < i
    · rcases inval_before_contents_1 (c := c) (i := j) (chunk := chunk')
        (av := av') (lo := i - 7) (hi := i) ⟨by omega, hhigh⟩ h with
        ⟨hc, hbound⟩
      exact ⟨hc, Or.inl hbound⟩
    · have hge : i ≤ j := by omega
      have hout := inval_before_outside (c := c) (i := j) (hi := i)
        (lo := i - 7) (Or.inr hge)
      rw [hout] at h
      exact ⟨h, Or.inr hge⟩

/-- `ValueDomain.ablock_store_contents`. -/
theorem ablock_store_contents {chunk : MemoryChunk} {ab : ablock}
    {i : Int} {av : aval} {j : Int} {chunk' : MemoryChunk} {av' : aval}
    (h : ZTree.get j (ablock_store chunk ab i av).ab_contents =
      some (.ACval chunk' av')) :
    (i = j ∧ chunk' = chunk ∧ av' = av) ∨
      (ZTree.get j ab.ab_contents = some (.ACval chunk' av') ∧
        (j + size_chunk chunk' ≤ i ∨ i + size_chunk chunk ≤ j)) := by
  simp only [ablock_store] at h
  by_cases heq : i = j
  · subst j
    rw [ZTree.gss] at h
    cases h
    exact Or.inl ⟨rfl, rfl, rfl⟩
  · rw [ZTree.gso j i _ _ (Ne.symm heq)] at h
    rcases inval_before_contents h with ⟨hbefore, hside⟩
    rcases inval_after_contents hbefore with ⟨hbase, hafter⟩
    refine Or.inr ⟨hbase, ?_⟩
    rcases hside with hleft | hright
    · exact Or.inl hleft
    · rcases hafter with hnear | hfar
      · exfalso
        omega
      · exact Or.inr hfar

/-- `ValueDomain.chunk_compat_true`. -/
theorem chunk_compat_true {c c' : MemoryChunk} (h : chunk_compat c c' = true) :
    size_chunk c = size_chunk c' ∧ align_chunk c ≤ align_chunk c' ∧
      type_of_chunk c = type_of_chunk c' := by
  cases c <;> cases c' <;>
    simp [chunk_compat, size_chunk, align_chunk, type_of_chunk] at h ⊢

/-- `ValueDomain.ablock_store_sound`. -/
theorem ablock_store_sound {bc : block_classification}
    {chunk : MemoryChunk} {m : Mem} {b : Block} {ofs : Int} {v : Val}
    {m' : Mem} {ab : ablock} {av : aval}
    (hstore : Mem.store chunk m b ofs v = some m')
    (h : bmatch bc m b ab) (hv : vmatch bc v av) :
    bmatch bc m' b (ablock_store chunk ab ofs av) := by
  constructor
  · exact smatch_store hstore h.1 hv
  · intro chunk' ofs' v' hload
    have hsummary :
        vmatch bc v' (vnormalize chunk' (.Ifptr (vplub av ab.ab_summary))) := by
      have hsm := smatch_store hstore h.1 hv
      exact vnormalize_cast chunk' m' b ofs' v' (vplub av ab.ab_summary)
        hload (hsm.1 chunk' ofs' v' hload)
    cases hentry : ZTree.get ofs' (ablock_store chunk ab ofs av).ab_contents with
    | none =>
        rw [ablock_load, hentry]
        simpa [ablock_store] using hsummary
    | some entry =>
        cases entry with
        | ACval chunk₁ av₁ =>
            by_cases hcompat : chunk_compat chunk' chunk₁ = true
            · rcases chunk_compat_true hcompat with ⟨hsize, halign, htype⟩
              rcases ablock_store_contents hentry with hsame | hold
              · rcases hsame with ⟨hofs, hchunk, hav⟩
                subst ofs'
                subst chunk₁
                subst av₁
                have hsame := Mem.load_store_similar_2 chunk m b ofs v m' hstore
                  chunk' hsize halign htype
                have heq : v' = Val.load_result chunk' v :=
                  Option.some.inj (hload.symm.trans hsame)
                subst v'
                simp only [ablock_load, hentry, hcompat, if_pos]
                exact vnormalize_sound chunk' hv
              · rcases hold with ⟨holdentry, hdisjoint⟩
                rw [← hsize] at hdisjoint
                have heqload := Mem.load_store_other chunk m b ofs v m' hstore
                  chunk' b ofs' (Or.inr hdisjoint)
                have holdload : Mem.load chunk' m b ofs' = some v' :=
                  heqload.symm.trans hload
                have holdmatch := h.2 chunk' ofs' v' holdload
                simp only [ablock_load, holdentry, hcompat, if_pos] at holdmatch
                simp only [ablock_load, hentry, hcompat, if_pos]
                exact holdmatch
            · simp only [ablock_load, hentry, hcompat]
              simpa [ablock_store] using hsummary

/-- `ValueDomain.ablock_loadbytes_sound`. -/
theorem ablock_loadbytes_sound {bc : block_classification}
    {m : Mem} {b : Block} {ab : ablock} {b' : Block} {ofs' : Ptrofs}
    {q : Quantity} {i : Nat} {n ofs : Int} {bytes : List Memval}
    (hload : Mem.loadbytes m b ofs n = some bytes)
    (h : bmatch bc m b ab)
    (hmem : Memval.Fragment (.Vptr b' ofs') q i ∈ bytes) :
    pmatch bc b' ofs' (ablock_loadbytes ab) :=
  smatch_loadbytes hload h.1 hmem

/-- `ValueDomain.ablock_storebytes_anywhere_sound`. -/
theorem ablock_storebytes_anywhere_sound {bc : block_classification}
    {m : Mem} {b : Block} {ofs : Int} {bytes : List Memval} {m' : Mem}
    {b' : Block} {ab : ablock} {p : aptr}
    (hstore : Mem.storebytes m b ofs bytes = some m')
    (h : bmatch bc m b' ab)
    (hp : ∀ bx ofsx qty i,
      Memval.Fragment (.Vptr bx ofsx) qty i ∈ bytes →
      pmatch bc bx ofsx p) :
    bmatch bc m' b' (ablock_storebytes_anywhere ab p) := by
  exact ablock_init_sound (smatch_storebytes hstore h.1 hp)

/-- `ValueDomain.ablock_storebytes_contents`. -/
theorem ablock_storebytes_contents {ab : ablock} {p : aptr}
    {i sz j : Int} {chunk' : MemoryChunk} {av' : aval}
    (h : ZTree.get j (ablock_storebytes ab p i sz).ab_contents =
      some (.ACval chunk' av')) :
    ZTree.get j ab.ab_contents = some (.ACval chunk' av') ∧
      (j + size_chunk chunk' ≤ i ∨ i + max sz 0 ≤ j) := by
  simp only [ablock_storebytes] at h
  rcases inval_before_contents h with ⟨hbefore, hside⟩
  rcases inval_after_contents hbefore with ⟨hbase, hafter⟩
  refine ⟨hbase, ?_⟩
  rcases hside with hleft | hright
  · exact Or.inl hleft
  · rcases hafter with hnear | hfar
    · exfalso
      omega
    · by_cases hsz : 0 ≤ sz
      · rw [Int.max_eq_left hsz]
        exact Or.inr hfar
      · rw [Int.max_eq_right (by omega)]
        exact Or.inr (by omega)

/-- `ValueDomain.ablock_storebytes_sound`. -/
theorem ablock_storebytes_sound {bc : block_classification}
    {m : Mem} {b : Block} {ofs : Int} {bytes : List Memval} {m' : Mem}
    {p : aptr} {ab : ablock} {sz : Int}
    (hstore : Mem.storebytes m b ofs bytes = some m')
    (hlength : bytes.length = sz.toNat)
    (hp : ∀ b' ofs' q i,
      Memval.Fragment (.Vptr b' ofs') q i ∈ bytes →
      pmatch bc b' ofs' p)
    (h : bmatch bc m b ab) :
    bmatch bc m' b (ablock_storebytes ab p ofs sz) := by
  have hbyteslen : (bytes.length : Int) = max sz 0 := by
    rw [hlength]
    by_cases hsz : 0 ≤ sz
    · simp [Int.toNat_of_nonneg hsz, Int.max_eq_left hsz]
    · have hn : sz ≤ 0 := by omega
      simp [Int.toNat_of_nonpos hn, Int.max_eq_right hn]
  constructor
  · exact smatch_storebytes hstore h.1 hp
  · intro chunk' ofs' v' hload
    have hsummary :
        vmatch bc v' (vnormalize chunk' (.Ifptr (plub p ab.ab_summary))) := by
      have hsm := smatch_storebytes hstore h.1 hp
      exact vnormalize_cast chunk' m' b ofs' v' (plub p ab.ab_summary)
        hload (hsm.1 chunk' ofs' v' hload)
    cases hentry :
        ZTree.get ofs' (ablock_storebytes ab p ofs sz).ab_contents with
    | none =>
        rw [ablock_load, hentry]
        simpa [ablock_storebytes] using hsummary
    | some entry =>
        cases entry with
        | ACval chunk₁ av₁ =>
            by_cases hcompat : chunk_compat chunk' chunk₁ = true
            · rcases chunk_compat_true hcompat with ⟨hsize, _, _⟩
              rcases ablock_storebytes_contents hentry with
                ⟨holdentry, hdisjoint⟩
              rw [← hsize] at hdisjoint
              have hdisjoint' :
                  ofs' + size_chunk chunk' ≤ ofs ∨
                    ofs + (bytes.length : Int) ≤ ofs' := by
                rcases hdisjoint with hleft | hright
                · exact Or.inl hleft
                · rw [hbyteslen]
                  exact Or.inr hright
              have heqload := Mem.load_storebytes_other m b ofs bytes m' hstore
                chunk' b ofs' (Or.inr hdisjoint')
              have holdload : Mem.load chunk' m b ofs' = some v' :=
                heqload.symm.trans hload
              have holdmatch := h.2 chunk' ofs' v' holdload
              simp only [ablock_load, holdentry, hcompat, if_pos] at holdmatch
              simp only [ablock_load, hentry, hcompat, if_pos]
              exact holdmatch
            · simp only [ablock_load, hentry, hcompat]
              simpa [ablock_storebytes] using hsummary

/-! ## Boolean equality for abstract blocks -/

/-- `ValueDomain.bbeq`. -/
def bbeq (ab₁ ab₂ : ablock) : Bool :=
  decide (ab₁.ab_summary = ab₂.ab_summary) &&
    ZTree.beq (fun c₁ c₂ => decide (c₁ = c₂))
      ab₁.ab_contents ab₂.ab_contents

/-- `ValueDomain.bbeq_load`. -/
theorem bbeq_load {ab₁ ab₂ : ablock} (h : bbeq ab₁ ab₂ = true) :
    ab₁.ab_summary = ab₂.ab_summary ∧
      ∀ chunk i, ablock_load chunk ab₁ i = ablock_load chunk ab₂ i := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hsummary, hcontents⟩
  have hsummary' : ab₁.ab_summary = ab₂.ab_summary := of_decide_eq_true hsummary
  refine ⟨hsummary', ?_⟩
  intro chunk i
  have hget : ZTree.get i ab₁.ab_contents = ZTree.get i ab₂.ab_contents := by
    have hp := ZTree.beq_sound (fun c₁ c₂ : acontent => decide (c₁ = c₂))
      ab₁.ab_contents ab₂.ab_contents hcontents i
    cases h₁ : ZTree.get i ab₁.ab_contents with
    | none =>
        cases h₂ : ZTree.get i ab₂.ab_contents with
        | none => rfl
        | some c₂ => simp [h₁, h₂] at hp
    | some c₁ =>
        cases h₂ : ZTree.get i ab₂.ab_contents with
        | none => simp [h₁, h₂] at hp
        | some c₂ =>
            simp [h₁, h₂] at hp
            subst c₂
            rfl
  simp [ablock_load, hget, hsummary']

/-- `ValueDomain.bbeq_sound`. -/
theorem bbeq_sound {ab₁ ab₂ : ablock} (h : bbeq ab₁ ab₂ = true)
    (bc : block_classification) (m : Mem) (b : Block) :
    bmatch bc m b ab₁ ↔ bmatch bc m b ab₂ := by
  rcases bbeq_load h with ⟨hsummary, hload⟩
  constructor
  · intro hm
    constructor
    · simpa [hsummary] using hm.1
    · intro chunk i v hv
      rw [← hload chunk i]
      exact hm.2 chunk i v hv
  · intro hm
    constructor
    · simpa [hsummary] using hm.1
    · intro chunk i v hv
      rw [hload chunk i]
      exact hm.2 chunk i v hv

/-! ## Least upper bounds for abstract blocks -/

/-- `ValueDomain.combine_acontents`. -/
def combine_acontents [CompilerOptions] :
    Option acontent → Option acontent → Option acontent
  | some (.ACval chunk₁ v₁), some (.ACval chunk₂ v₂) =>
      if chunk₁ = chunk₂ then some (.ACval chunk₁ (vlub v₁ v₂)) else none
  | _, _ => none

/-- `ValueDomain.blub`. -/
def blub [CompilerOptions] (ab₁ ab₂ : ablock) : ablock :=
  ⟨ZTree.combine combine_acontents ab₁.ab_contents ab₂.ab_contents,
    plub ab₁.ab_summary ab₂.ab_summary⟩

/-- `ValueDomain.smatch_lub_l`. -/
theorem smatch_lub_l [CompilerOptions] {bc : block_classification}
    {m : Mem} {b : Block} {p q : aptr} (h : smatch bc m b p) :
    smatch bc m b (plub p q) := by
  constructor
  · intro chunk ofs v hload
    change vmatch bc v (vlub (.Ifptr p) (.Ifptr q))
    exact vmatch_lub_l (.Ifptr q) (h.1 chunk ofs v hload)
  · intro ofs b' ofs' qty i hload
    exact pmatch_ge (pge_lub_l p q) (h.2 ofs b' ofs' qty i hload)

/-- `ValueDomain.smatch_lub_r`. -/
theorem smatch_lub_r [CompilerOptions] {bc : block_classification}
    {m : Mem} {b : Block} {p q : aptr} (h : smatch bc m b q) :
    smatch bc m b (plub p q) := by
  constructor
  · intro chunk ofs v hload
    change vmatch bc v (vlub (.Ifptr p) (.Ifptr q))
    exact vmatch_lub_r (.Ifptr p) (h.1 chunk ofs v hload)
  · intro ofs b' ofs' qty i hload
    exact pmatch_ge (pge_lub_r p q) (h.2 ofs b' ofs' qty i hload)

/-- `ValueDomain.bmatch_lub_l`. -/
theorem bmatch_lub_l [CompilerOptions] {bc : block_classification}
    {m : Mem} {b : Block} {x y : ablock} (h : bmatch bc m b x) :
    bmatch bc m b (blub x y) := by
  constructor
  · exact smatch_lub_l h.1
  · intro chunk ofs v hload
    have hsummary :
        vmatch bc v
          (vnormalize chunk (.Ifptr (plub x.ab_summary y.ab_summary))) := by
      have hsm : smatch bc m b (plub x.ab_summary y.ab_summary) :=
        smatch_lub_l h.1
      exact vnormalize_cast chunk m b ofs v _ hload
        (hsm.1 chunk ofs v hload)
    have hget : ZTree.get ofs (blub x y).ab_contents =
        combine_acontents (ZTree.get ofs x.ab_contents)
          (ZTree.get ofs y.ab_contents) := by
      exact ZTree.gcombine combine_acontents rfl x.ab_contents y.ab_contents ofs
    cases hx : ZTree.get ofs x.ab_contents with
    | none =>
        cases hy : ZTree.get ofs y.ab_contents <;> rw [ablock_load, hget] <;>
          simpa [combine_acontents, hx, hy, blub] using hsummary
    | some cx =>
        cases cx with
        | ACval chunkx avx =>
            cases hy : ZTree.get ofs y.ab_contents with
            | none =>
                rw [ablock_load, hget]
                simpa [combine_acontents, hx, hy, blub] using hsummary
            | some cy =>
                cases cy with
                | ACval chunky avy =>
                    by_cases hchunks : chunkx = chunky
                    · subst chunky
                      by_cases hcompat : chunk_compat chunk chunkx = true
                      · have hold := h.2 chunk ofs v hload
                        simp only [ablock_load, hx, hcompat, if_pos] at hold
                        have hmono := vmatch_ge
                          (vnormalize_monotone chunk (vge_lub_l avx avy)) hold
                        rw [ablock_load, hget]
                        simpa [combine_acontents, hx, hy, hcompat, blub] using hmono
                      · rw [ablock_load, hget]
                        simpa [combine_acontents, hx, hy, hcompat, blub]
                          using hsummary
                    · rw [ablock_load, hget]
                      simpa [combine_acontents, hx, hy, hchunks, blub]
                        using hsummary

/-- `ValueDomain.bmatch_lub_r`. -/
theorem bmatch_lub_r [CompilerOptions] {bc : block_classification}
    {m : Mem} {b : Block} {x y : ablock} (h : bmatch bc m b y) :
    bmatch bc m b (blub x y) := by
  constructor
  · exact smatch_lub_r h.1
  · intro chunk ofs v hload
    have hsummary :
        vmatch bc v
          (vnormalize chunk (.Ifptr (plub x.ab_summary y.ab_summary))) := by
      have hsm : smatch bc m b (plub x.ab_summary y.ab_summary) :=
        smatch_lub_r h.1
      exact vnormalize_cast chunk m b ofs v _ hload
        (hsm.1 chunk ofs v hload)
    have hget : ZTree.get ofs (blub x y).ab_contents =
        combine_acontents (ZTree.get ofs x.ab_contents)
          (ZTree.get ofs y.ab_contents) := by
      exact ZTree.gcombine combine_acontents rfl x.ab_contents y.ab_contents ofs
    cases hy : ZTree.get ofs y.ab_contents with
    | none =>
        cases hx : ZTree.get ofs x.ab_contents <;> rw [ablock_load, hget] <;>
          simpa [combine_acontents, hx, hy, blub] using hsummary
    | some cy =>
        cases cy with
        | ACval chunky avy =>
            cases hx : ZTree.get ofs x.ab_contents with
            | none =>
                rw [ablock_load, hget]
                simpa [combine_acontents, hx, hy, blub] using hsummary
            | some cx =>
                cases cx with
                | ACval chunkx avx =>
                    by_cases hchunks : chunkx = chunky
                    · subst chunky
                      by_cases hcompat : chunk_compat chunk chunkx = true
                      · have hold := h.2 chunk ofs v hload
                        simp only [ablock_load, hy, hcompat, if_pos] at hold
                        have hmono := vmatch_ge
                          (vnormalize_monotone chunk (vge_lub_r avx avy)) hold
                        rw [ablock_load, hget]
                        simpa [combine_acontents, hx, hy, hcompat, blub] using hmono
                      · rw [ablock_load, hget]
                        simpa [combine_acontents, hx, hy, hcompat, blub]
                          using hsummary
                    · rw [ablock_load, hget]
                      simpa [combine_acontents, hx, hy, hchunks, blub]
                        using hsummary

/-! ## Abstracting read-only global variables -/

/-- `ValueDomain.romem`. -/
abbrev romem := PTree.t ablock

/-- `ValueDomain.romatch`. -/
def romatch (bc : block_classification) (m : Mem) (rm : romem) : Prop :=
  ∀ b id ab, bc b = .BCglob id → PTree.get id rm = some ab →
    pge .Glob ab.ab_summary ∧ bmatch bc m b ab ∧
      ∀ ofs, ¬ Mem.perm m b ofs .Max .Writable

/-- `ValueDomain.romatch_store`. -/
theorem romatch_store {bc : block_classification}
    {chunk : MemoryChunk} {m : Mem} {b : Block} {ofs : Int} {v : Val}
    {m' : Mem} {rm : romem} (hstore : Mem.store chunk m b ofs v = some m')
    (hrom : romatch bc m rm) : romatch bc m' rm := by
  intro bg id ab hglob hrm
  rcases hrom bg id ab hglob hrm with ⟨hp, hbm, hreadonly⟩
  have hva := Mem.store_valid_access_3 chunk m b ofs v m' hstore
  have hne : bg ≠ b := by
    intro heq
    subst bg
    exact hreadonly ofs (Mem.perm_cur_max m b ofs .Writable
      (hva.1 ofs ⟨Int.le_refl _, by have := size_chunk_pos chunk; omega⟩))
  refine ⟨hp, bmatch_inv hbm ?_, ?_⟩
  · intro ofs' n hn
    exact Mem.loadbytes_store_other chunk m b ofs v m' hstore bg ofs' n
      (Or.inl hne)
  · intro ofs' hperm
    exact hreadonly ofs'
      (Mem.perm_store_2 chunk m b ofs v m' hstore bg ofs' .Max .Writable hperm)

/-- `ValueDomain.romatch_storebytes`. -/
theorem romatch_storebytes {bc : block_classification}
    {m : Mem} {b : Block} {ofs : Int} {bytes : List Memval}
    {m' : Mem} {rm : romem}
    (hstore : Mem.storebytes m b ofs bytes = some m')
    (hrom : romatch bc m rm) : romatch bc m' rm := by
  intro bg id ab hglob hrm
  rcases hrom bg id ab hglob hrm with ⟨hp, hbm, hreadonly⟩
  refine ⟨hp, bmatch_inv hbm ?_, ?_⟩
  · intro ofs' n hn
    apply Mem.loadbytes_storebytes_disjoint m b ofs bytes m' hstore bg ofs' n hn
    by_cases hne : bg ≠ b
    · exact Or.inl hne
    · right
      have heq : bg = b := Classical.byContradiction hne
      subst bg
      intro x _ hx
      exact hreadonly x (Mem.perm_cur_max m b x .Writable
        (Mem.storebytes_range_perm m b ofs bytes m' hstore x hx))
  · intro ofs' hperm
    exact hreadonly ofs'
      (Mem.perm_storebytes_2 m b ofs bytes m' hstore bg ofs' .Max .Writable hperm)

/-- `ValueDomain.romatch_ext`. -/
theorem romatch_ext {bc : block_classification} {m : Mem} {rm : romem}
    {m' : Mem} (hrom : romatch bc m rm)
    (hload : ∀ b id ofs n bytes, bc b = .BCglob id →
      Mem.loadbytes m' b ofs n = some bytes →
      Mem.loadbytes m b ofs n = some bytes)
    (hperm : ∀ b id ofs p, bc b = .BCglob id →
      Mem.perm m' b ofs .Max p → Mem.perm m b ofs .Max p) :
    romatch bc m' rm := by
  intro b id ab hglob hrm
  rcases hrom b id ab hglob hrm with ⟨hp, hbm, hreadonly⟩
  refine ⟨hp, bmatch_ext hbm ?_, ?_⟩
  · intro ofs n bytes hbytes _
    exact hload b id ofs n bytes hglob hbytes
  · intro ofs hwrite
    exact hreadonly ofs (hperm b id ofs .Writable hglob hwrite)

/-- `ValueDomain.romatch_free`. -/
theorem romatch_free {bc : block_classification}
    {m : Mem} {b : Block} {lo hi : Int} {m' : Mem} {rm : romem}
    (hfree : Mem.free m b lo hi = some m') (hrom : romatch bc m rm) :
    romatch bc m' rm := by
  apply romatch_ext hrom
  · intro bg id ofs n bytes _ hload
    exact Mem.loadbytes_free_2 m b lo hi m' hfree bg ofs n bytes hload
  · intro bg id ofs p _ hperm
    exact Mem.perm_free_3 m b lo hi m' hfree bg ofs .Max p hperm

/-- `ValueDomain.romatch_alloc`. -/
theorem romatch_alloc {bc : block_classification}
    {m : Mem} {b : Block} {lo hi : Int} {m' : Mem} {rm : romem}
    (halloc : Mem.alloc m lo hi = (m', b))
    (hbelow : bc_below bc m.nextblock) (hrom : romatch bc m rm) :
    romatch bc m' rm := by
  apply romatch_ext hrom
  · intro bg id ofs n bytes hglob hload
    have hvalid : Mem.valid_block m bg := hbelow bg (by
      intro hinvalid
      rw [hinvalid] at hglob
      contradiction)
    have heq := Mem.loadbytes_alloc_unchanged m lo hi m' b halloc bg ofs n hvalid
    rwa [heq] at hload
  · intro bg id ofs p hglob hperm
    have hvalid : Mem.valid_block m bg := hbelow bg (by
      intro hinvalid
      rw [hinvalid] at hglob
      contradiction)
    have hne := Mem.valid_not_valid_diff m bg b hvalid
      (Mem.fresh_block_alloc m lo hi m' b halloc)
    exact Mem.perm_alloc_4 m lo hi m' b halloc bg ofs .Max p hperm hne

/-! ## Abstracting memory states -/

/-- `ValueDomain.amem`. -/
structure amem : Type where
  am_stack : ablock
  am_glob : PTree.t ablock
  am_nonstack : aptr
  am_top : aptr

/-- `ValueDomain.mmatch`. -/
structure mmatch (bc : block_classification) (m : Mem) (am : amem) : Prop where
  mmatch_stack : ∀ b, bc b = .BCstack → bmatch bc m b am.am_stack
  mmatch_glob : ∀ id ab b, bc b = .BCglob id →
    PTree.get id am.am_glob = some ab → bmatch bc m b ab
  mmatch_nonstack : ∀ b, bc b ≠ .BCstack → bc b ≠ .BCinvalid →
    smatch bc m b am.am_nonstack
  mmatch_top : ∀ b, bc b ≠ .BCinvalid → smatch bc m b am.am_top
  mmatch_below : bc_below bc m.nextblock

/-- `ValueDomain.minit`. -/
def minit (p : aptr) : amem :=
  ⟨ablock_init p, PTree.empty ablock, p, p⟩

/-- `ValueDomain.mbot`. -/
def mbot : amem := minit .Pbot

/-- `ValueDomain.mtop`. -/
def mtop : amem := minit .Ptop

/-- `ValueDomain.load`. -/
def load [CompilerOptions] (chunk : MemoryChunk) (rm : romem)
    (m : amem) (p : aptr) : aval :=
  match p with
  | .Pbot => if va_strict () then .Vbot else Vtop
  | .Gl id ofs =>
      match PTree.get id rm with
      | some ab => ablock_load chunk ab (POfs.unsigned ofs)
      | none =>
          match PTree.get id m.am_glob with
          | some ab => ablock_load chunk ab (POfs.unsigned ofs)
          | none => vnormalize chunk (.Ifptr m.am_nonstack)
  | .Glo id =>
      match PTree.get id rm with
      | some ab => ablock_load_anywhere chunk ab
      | none =>
          match PTree.get id m.am_glob with
          | some ab => ablock_load_anywhere chunk ab
          | none => vnormalize chunk (.Ifptr m.am_nonstack)
  | .Stk ofs => ablock_load chunk m.am_stack (POfs.unsigned ofs)
  | .Stack => ablock_load_anywhere chunk m.am_stack
  | .Glob | .Nonstack => vnormalize chunk (.Ifptr m.am_nonstack)
  | .Ptop => vnormalize chunk (.Ifptr m.am_top)

/-- `ValueDomain.loadv`. -/
def loadv [CompilerOptions] (chunk : MemoryChunk) (rm : romem)
    (m : amem) (addr : aval) : aval :=
  load chunk rm m (aptr_of_aval addr)

/-- `ValueDomain.store`. -/
def store (chunk : MemoryChunk) (m : amem) (p : aptr) (av : aval) : amem :=
  { am_stack :=
      match p with
      | .Stk ofs => ablock_store chunk m.am_stack (POfs.unsigned ofs) av
      | .Stack | .Ptop => ablock_store_anywhere chunk m.am_stack av
      | _ => m.am_stack
    am_glob :=
      match p with
      | .Gl id ofs =>
          let ab := (PTree.get id m.am_glob).getD (ablock_init m.am_nonstack)
          PTree.set id (ablock_store chunk ab (POfs.unsigned ofs) av) m.am_glob
      | .Glo id =>
          let ab := (PTree.get id m.am_glob).getD (ablock_init m.am_nonstack)
          PTree.set id (ablock_store_anywhere chunk ab av) m.am_glob
      | .Glob | .Nonstack | .Ptop => PTree.empty ablock
      | _ => m.am_glob
    am_nonstack :=
      match p with
      | .Gl _ _ | .Glo _ | .Glob | .Nonstack | .Ptop => vplub av m.am_nonstack
      | _ => m.am_nonstack
    am_top := vplub av m.am_top }

/-- `ValueDomain.storev`. -/
def storev [CompilerOptions] (chunk : MemoryChunk) (m : amem)
    (addr v : aval) : amem :=
  store chunk m (aptr_of_aval addr) v

/-- `ValueDomain.loadbytes`. -/
def loadbytes [CompilerOptions] (m : amem) (rm : romem) (p : aptr) : aptr :=
  match p with
  | .Pbot => if va_strict () then .Pbot else .Ptop
  | .Gl id _ | .Glo id =>
      match PTree.get id rm with
      | some ab => ablock_loadbytes ab
      | none =>
          match PTree.get id m.am_glob with
          | some ab => ablock_loadbytes ab
          | none => m.am_nonstack
  | .Stk _ | .Stack => ablock_loadbytes m.am_stack
  | .Glob | .Nonstack => m.am_nonstack
  | .Ptop => m.am_top

/-- `ValueDomain.storebytes`. -/
def storebytes (m : amem) (dst : aptr) (sz : Int) (p : aptr) : amem :=
  { am_stack :=
      match dst with
      | .Stk ofs =>
          ablock_storebytes m.am_stack p (POfs.unsigned ofs) sz
      | .Stack | .Ptop => ablock_storebytes_anywhere m.am_stack p
      | _ => m.am_stack
    am_glob :=
      match dst with
      | .Gl id ofs =>
          let ab := (PTree.get id m.am_glob).getD (ablock_init m.am_nonstack)
          PTree.set id
            (ablock_storebytes ab p (POfs.unsigned ofs) sz) m.am_glob
      | .Glo id =>
          let ab := (PTree.get id m.am_glob).getD (ablock_init m.am_nonstack)
          PTree.set id (ablock_storebytes_anywhere ab p) m.am_glob
      | .Glob | .Nonstack | .Ptop => PTree.empty ablock
      | _ => m.am_glob
    am_nonstack :=
      match dst with
      | .Gl _ _ | .Glo _ | .Glob | .Nonstack | .Ptop => plub p m.am_nonstack
      | _ => m.am_nonstack
    am_top := plub p m.am_top }

/-- `ValueDomain.load_sound`. -/
theorem load_sound [CompilerOptions] {bc : block_classification}
    {chunk : MemoryChunk} {m : Mem} {b : Block} {ofs : Ptrofs} {v : Val}
    {rm : romem} {am : amem} {p : aptr}
    (hload : Mem.load chunk m b (POfs.unsigned ofs) = some v)
    (hrom : romatch bc m rm) (hmatch : mmatch bc m am)
    (hp : pmatch bc b ofs p) : vmatch bc v (load chunk rm am p) := by
  cases hp with
  | pmatch_gl id hglob =>
      simp only [load]
      cases hrm : PTree.get id rm with
      | some ab =>
          exact ablock_load_sound (hrom b id ab hglob hrm).2.1 chunk
            (POfs.unsigned ofs) v hload
      | none =>
          cases ham : PTree.get id am.am_glob with
          | some ab =>
              exact ablock_load_sound (hmatch.mmatch_glob id ab b hglob ham)
                chunk (POfs.unsigned ofs) v hload
          | none =>
              apply vnormalize_cast chunk m b (POfs.unsigned ofs) v
                am.am_nonstack hload
              exact (hmatch.mmatch_nonstack b (by
                intro hs; rw [hs] at hglob; contradiction) (by
                intro hi; rw [hi] at hglob; contradiction)).1
                chunk (POfs.unsigned ofs) v hload
  | pmatch_glo id hglob =>
      simp only [load]
      cases hrm : PTree.get id rm with
      | some ab =>
          exact ablock_load_anywhere_sound (hrom b id ab hglob hrm).2.1
            chunk (POfs.unsigned ofs) v hload
      | none =>
          cases ham : PTree.get id am.am_glob with
          | some ab =>
              exact ablock_load_anywhere_sound
                (hmatch.mmatch_glob id ab b hglob ham) chunk
                (POfs.unsigned ofs) v hload
          | none =>
              apply vnormalize_cast chunk m b (POfs.unsigned ofs) v
                am.am_nonstack hload
              exact (hmatch.mmatch_nonstack b (by
                intro hs; rw [hs] at hglob; contradiction) (by
                intro hi; rw [hi] at hglob; contradiction)).1
                chunk (POfs.unsigned ofs) v hload
  | pmatch_glob id hglob =>
      simp only [load]
      apply vnormalize_cast chunk m b (POfs.unsigned ofs) v am.am_nonstack hload
      exact (hmatch.mmatch_nonstack b (by
        intro hs; rw [hs] at hglob; contradiction) (by
        intro hi; rw [hi] at hglob; contradiction)).1
        chunk (POfs.unsigned ofs) v hload
  | pmatch_stk hstack =>
      exact ablock_load_sound (hmatch.mmatch_stack b hstack) chunk
        (POfs.unsigned ofs) v hload
  | pmatch_stack hstack =>
      exact ablock_load_anywhere_sound (hmatch.mmatch_stack b hstack) chunk
        (POfs.unsigned ofs) v hload
  | pmatch_nonstack hstack hinvalid =>
      apply vnormalize_cast chunk m b (POfs.unsigned ofs) v am.am_nonstack hload
      exact (hmatch.mmatch_nonstack b hstack hinvalid).1 chunk
        (POfs.unsigned ofs) v hload
  | pmatch_top hinvalid =>
      apply vnormalize_cast chunk m b (POfs.unsigned ofs) v am.am_top hload
      exact (hmatch.mmatch_top b hinvalid).1 chunk (POfs.unsigned ofs) v hload

/-- `ValueDomain.loadv_sound`. -/
theorem loadv_sound [CompilerOptions] {bc : block_classification}
    {chunk : MemoryChunk} {m : Mem} {addr v : Val} {rm : romem} {am : amem}
    {aaddr : aval} (hload : Mem.loadv chunk m addr = some v)
    (hrom : romatch bc m rm) (hmatch : mmatch bc m am)
    (haddr : vmatch bc addr aaddr) :
    vmatch bc v (loadv chunk rm am aaddr) := by
  cases addr with
  | Vptr b ofs =>
      by_cases hbound : POfs.unsigned ofs + size_chunk chunk ≤ I64.modulus
      · simp only [Mem.loadv, hbound, if_pos] at hload
        exact load_sound hload hrom hmatch (match_aptr_of_aval haddr)
      · simp [Mem.loadv, hbound] at hload
  | Vundef | Vint | Vlong | Vfloat | Vsingle => simp [Mem.loadv] at hload

/-- `ValueDomain.loadbytes_sound`. -/
theorem loadbytes_sound [CompilerOptions] {bc : block_classification}
    {m : Mem} {b : Block} {ofs : Ptrofs} {sz : Int}
    {bytes : List Memval} {am : amem} {rm : romem} {p : aptr}
    (hload : Mem.loadbytes m b (POfs.unsigned ofs) sz = some bytes)
    (hrom : romatch bc m rm) (hmatch : mmatch bc m am)
    (hp : pmatch bc b ofs p) {b' : Block} {ofs' : Ptrofs}
    {q : Quantity} {i : Nat}
    (hmem : Memval.Fragment (.Vptr b' ofs') q i ∈ bytes) :
    pmatch bc b' ofs' (loadbytes am rm p) := by
  cases hp with
  | pmatch_gl id hglob =>
      simp only [loadbytes]
      cases hrm : PTree.get id rm with
      | some ab =>
          exact ablock_loadbytes_sound hload (hrom b id ab hglob hrm).2.1 hmem
      | none =>
          cases ham : PTree.get id am.am_glob with
          | some ab =>
              exact ablock_loadbytes_sound hload
                (hmatch.mmatch_glob id ab b hglob ham) hmem
          | none =>
              exact smatch_loadbytes hload (hmatch.mmatch_nonstack b (by
                intro hs; rw [hs] at hglob; contradiction) (by
                intro hi; rw [hi] at hglob; contradiction)) hmem
  | pmatch_glo id hglob =>
      simp only [loadbytes]
      cases hrm : PTree.get id rm with
      | some ab =>
          exact ablock_loadbytes_sound hload (hrom b id ab hglob hrm).2.1 hmem
      | none =>
          cases ham : PTree.get id am.am_glob with
          | some ab =>
              exact ablock_loadbytes_sound hload
                (hmatch.mmatch_glob id ab b hglob ham) hmem
          | none =>
              exact smatch_loadbytes hload (hmatch.mmatch_nonstack b (by
                intro hs; rw [hs] at hglob; contradiction) (by
                intro hi; rw [hi] at hglob; contradiction)) hmem
  | pmatch_glob id hglob =>
      exact smatch_loadbytes hload (hmatch.mmatch_nonstack b (by
        intro hs; rw [hs] at hglob; contradiction) (by
        intro hi; rw [hi] at hglob; contradiction)) hmem
  | pmatch_stk hstack =>
      exact ablock_loadbytes_sound hload (hmatch.mmatch_stack b hstack) hmem
  | pmatch_stack hstack =>
      exact ablock_loadbytes_sound hload (hmatch.mmatch_stack b hstack) hmem
  | pmatch_nonstack hstack hinvalid =>
      exact smatch_loadbytes hload (hmatch.mmatch_nonstack b hstack hinvalid) hmem
  | pmatch_top hinvalid =>
      exact smatch_loadbytes hload (hmatch.mmatch_top b hinvalid) hmem

private theorem store_stack_match {bc : block_classification}
    {chunk : MemoryChunk} {m : Mem} {b : Block} {ofs : Ptrofs} {v : Val}
    {m' : Mem} {am : amem} {p : aptr} {av : aval}
    (hstore : Mem.store chunk m b (POfs.unsigned ofs) v = some m')
    (hmatch : mmatch bc m am) (hp : pmatch bc b ofs p)
    (hv : vmatch bc v av) (bg : Block) (hstack : bc bg = .BCstack) :
    bmatch bc m' bg (store chunk am p av).am_stack := by
  have hinvariant (hnot : bc b ≠ .BCstack) : bmatch bc m' bg am.am_stack := by
    apply bmatch_inv (hmatch.mmatch_stack bg hstack)
    intro ofs' n _
    apply Mem.loadbytes_store_other chunk m b (POfs.unsigned ofs) v m' hstore
    left
    intro heq
    subst bg
    exact hnot hstack
  cases hp with
  | pmatch_gl id hglob =>
      change bmatch bc m' bg am.am_stack
      exact hinvariant (by
        intro hs; rw [hs] at hglob; contradiction)
  | pmatch_glo id hglob =>
      change bmatch bc m' bg am.am_stack
      exact hinvariant (by
        intro hs; rw [hs] at hglob; contradiction)
  | pmatch_glob id hglob =>
      change bmatch bc m' bg am.am_stack
      exact hinvariant (by
        intro hs; rw [hs] at hglob; contradiction)
  | pmatch_stk hactual =>
      have heq : bg = b := bc.bc_stack bg b hstack hactual
      subst bg
      change bmatch bc m' b
        (ablock_store chunk am.am_stack (POfs.unsigned ofs) av)
      exact ablock_store_sound hstore (hmatch.mmatch_stack b hactual) hv
  | pmatch_stack hactual =>
      have heq : bg = b := bc.bc_stack bg b hstack hactual
      subst bg
      change bmatch bc m' b (ablock_store_anywhere chunk am.am_stack av)
      exact ablock_store_anywhere_sound hstore (hmatch.mmatch_stack b hactual) hv
  | pmatch_nonstack hnot _ =>
      change bmatch bc m' bg am.am_stack
      exact hinvariant hnot
  | pmatch_top _ =>
      change bmatch bc m' bg (ablock_store_anywhere chunk am.am_stack av)
      by_cases hactual : bc b = .BCstack
      · have heq : bg = b := bc.bc_stack bg b hstack hactual
        subst bg
        exact ablock_store_anywhere_sound hstore
          (hmatch.mmatch_stack b hactual) hv
      · apply ablock_init_sound
        have hold := (hinvariant hactual).1
        constructor
        · intro chunk' ofs' v' hload
          exact vmatch_vplub_r av (hold.1 chunk' ofs' v' hload)
        · intro ofs' bx ofsx qty i hload
          exact pmatch_vplub av (hold.2 ofs' bx ofsx qty i hload)

private theorem store_glob_match {bc : block_classification}
    {chunk : MemoryChunk} {m : Mem} {b : Block} {ofs : Ptrofs} {v : Val}
    {m' : Mem} {am : amem} {p : aptr} {av : aval}
    (hstore : Mem.store chunk m b (POfs.unsigned ofs) v = some m')
    (hmatch : mmatch bc m am) (hp : pmatch bc b ofs p)
    (hv : vmatch bc v av) (id : Ident) (ab : ablock) (bg : Block)
    (hglob : bc bg = .BCglob id)
    (hget : PTree.get id (store chunk am p av).am_glob = some ab) :
    bmatch bc m' bg ab := by
  have hinvariant (hnot : bc b ≠ .BCglob id)
      (hold : PTree.get id am.am_glob = some ab) : bmatch bc m' bg ab := by
    apply bmatch_inv (hmatch.mmatch_glob id ab bg hglob hold)
    intro ofs' n _
    apply Mem.loadbytes_store_other chunk m b (POfs.unsigned ofs) v m' hstore
    left
    intro heq
    subst bg
    exact hnot hglob
  cases hp with
  | pmatch_gl id' hactual =>
      change PTree.get id
        (PTree.set id'
          (ablock_store chunk
            ((PTree.get id' am.am_glob).getD (ablock_init am.am_nonstack))
            (POfs.unsigned ofs) av)
          am.am_glob) = some ab at hget
      by_cases hid : id = id'
      · subst id'
        rw [PTree.gss] at hget
        injection hget with hab
        subst ab
        have heq : bg = b := bc.bc_glob bg b id hglob hactual
        subst bg
        cases hold : PTree.get id am.am_glob with
        | some ab₀ =>
            exact ablock_store_sound hstore
              (hmatch.mmatch_glob id ab₀ b hactual hold) hv
        | none =>
            apply ablock_store_sound hstore _ hv
            apply ablock_init_sound
            exact hmatch.mmatch_nonstack b (by
              intro hs; rw [hs] at hactual; contradiction) (by
              intro hi; rw [hi] at hactual; contradiction)
      · rw [PTree.gso id id' _ _ hid] at hget
        apply hinvariant _ hget
        intro hsame
        rw [hsame] at hactual
        injection hactual with heq
        exact hid heq
  | pmatch_glo id' hactual =>
      change PTree.get id
        (PTree.set id'
          (ablock_store_anywhere chunk
            ((PTree.get id' am.am_glob).getD (ablock_init am.am_nonstack)) av)
          am.am_glob) = some ab at hget
      by_cases hid : id = id'
      · subst id'
        rw [PTree.gss] at hget
        injection hget with hab
        subst ab
        have heq : bg = b := bc.bc_glob bg b id hglob hactual
        subst bg
        cases hold : PTree.get id am.am_glob with
        | some ab₀ =>
            exact ablock_store_anywhere_sound hstore
              (hmatch.mmatch_glob id ab₀ b hactual hold) hv
        | none =>
            apply ablock_store_anywhere_sound hstore _ hv
            apply ablock_init_sound
            exact hmatch.mmatch_nonstack b (by
              intro hs; rw [hs] at hactual; contradiction) (by
              intro hi; rw [hi] at hactual; contradiction)
      · rw [PTree.gso id id' _ _ hid] at hget
        apply hinvariant _ hget
        intro hsame
        rw [hsame] at hactual
        injection hactual with heq
        exact hid heq
  | pmatch_glob id' hactual =>
      change PTree.get id (PTree.empty ablock) = some ab at hget
      rw [PTree.gempty] at hget
      contradiction
  | pmatch_stk hactual =>
      change PTree.get id am.am_glob = some ab at hget
      apply hinvariant _ hget
      intro hsame
      rw [hsame] at hactual
      contradiction
  | pmatch_stack hactual =>
      change PTree.get id am.am_glob = some ab at hget
      apply hinvariant _ hget
      intro hsame
      rw [hsame] at hactual
      contradiction
  | pmatch_nonstack _ _ =>
      change PTree.get id (PTree.empty ablock) = some ab at hget
      rw [PTree.gempty] at hget
      contradiction
  | pmatch_top _ =>
      change PTree.get id (PTree.empty ablock) = some ab at hget
      rw [PTree.gempty] at hget
      contradiction

private theorem store_nonstack_match {bc : block_classification}
    {chunk : MemoryChunk} {m : Mem} {b : Block} {ofs : Ptrofs} {v : Val}
    {m' : Mem} {am : amem} {p : aptr} {av : aval}
    (hstore : Mem.store chunk m b (POfs.unsigned ofs) v = some m')
    (hmatch : mmatch bc m am) (hp : pmatch bc b ofs p)
    (hv : vmatch bc v av) (bg : Block)
    (hbgstack : bc bg ≠ .BCstack) (hbgvalid : bc bg ≠ .BCinvalid) :
    smatch bc m' bg (store chunk am p av).am_nonstack := by
  have hupdated : smatch bc m' bg (vplub av am.am_nonstack) :=
    smatch_store hstore (hmatch.mmatch_nonstack bg hbgstack hbgvalid) hv
  have hinvariant (hactual : bc b = .BCstack) :
      smatch bc m' bg am.am_nonstack := by
    apply smatch_inv (hmatch.mmatch_nonstack bg hbgstack hbgvalid)
    intro ofs' n _
    apply Mem.loadbytes_store_other chunk m b (POfs.unsigned ofs) v m' hstore
    left
    intro heq
    subst bg
    exact hbgstack hactual
  cases hp with
  | pmatch_gl _ _ =>
      change smatch bc m' bg (vplub av am.am_nonstack)
      exact hupdated
  | pmatch_glo _ _ =>
      change smatch bc m' bg (vplub av am.am_nonstack)
      exact hupdated
  | pmatch_glob _ _ =>
      change smatch bc m' bg (vplub av am.am_nonstack)
      exact hupdated
  | pmatch_stk hactual =>
      change smatch bc m' bg am.am_nonstack
      exact hinvariant hactual
  | pmatch_stack hactual =>
      change smatch bc m' bg am.am_nonstack
      exact hinvariant hactual
  | pmatch_nonstack _ _ =>
      change smatch bc m' bg (vplub av am.am_nonstack)
      exact hupdated
  | pmatch_top _ =>
      change smatch bc m' bg (vplub av am.am_nonstack)
      exact hupdated

/-- `ValueDomain.store_sound`. -/
theorem store_sound {bc : block_classification}
    {chunk : MemoryChunk} {m : Mem} {b : Block} {ofs : Ptrofs} {v : Val}
    {m' : Mem} {am : amem} {p : aptr} {av : aval}
    (hstore : Mem.store chunk m b (POfs.unsigned ofs) v = some m')
    (hmatch : mmatch bc m am) (hp : pmatch bc b ofs p)
    (hv : vmatch bc v av) : mmatch bc m' (store chunk am p av) := by
  constructor
  · intro bg hstack
    exact store_stack_match hstore hmatch hp hv bg hstack
  · intro id ab bg hglob hget
    exact store_glob_match hstore hmatch hp hv id ab bg hglob hget
  · intro bg hstack hinvalid
    exact store_nonstack_match hstore hmatch hp hv bg hstack hinvalid
  · intro bg hinvalid
    change smatch bc m' bg (vplub av am.am_top)
    exact smatch_store hstore (hmatch.mmatch_top bg hinvalid) hv
  · rw [Mem.nextblock_store chunk m b (POfs.unsigned ofs) v m' hstore]
    exact hmatch.mmatch_below

/-- `ValueDomain.storev_sound`. -/
theorem storev_sound [CompilerOptions] {bc : block_classification}
    {chunk : MemoryChunk} {m : Mem} {addr v : Val} {m' : Mem}
    {am : amem} {aaddr av : aval}
    (hstore : Mem.storev chunk m addr v = some m')
    (hmatch : mmatch bc m am) (haddr : vmatch bc addr aaddr)
    (hv : vmatch bc v av) : mmatch bc m' (storev chunk am aaddr av) := by
  cases addr with
  | Vptr b ofs =>
      unfold storev
      exact store_sound (Mem.storev_store chunk b ofs v m m' hstore)
        hmatch (match_aptr_of_aval haddr) hv
  | _ => simp [Mem.storev] at hstore

private theorem storebytes_stack_match {bc : block_classification}
    {m : Mem} {b : Block} {ofs : Ptrofs} {bytes : List Memval} {m' : Mem}
    {am : amem} {dst q : aptr} {sz : Int}
    (hstore : Mem.storebytes m b (POfs.unsigned ofs) bytes = some m')
    (hmatch : mmatch bc m am) (hp : pmatch bc b ofs dst)
    (hlength : bytes.length = sz.toNat)
    (hbytes : ∀ b' ofs' qty i,
      Memval.Fragment (.Vptr b' ofs') qty i ∈ bytes →
      pmatch bc b' ofs' q)
    (bg : Block) (hstack : bc bg = .BCstack) :
    bmatch bc m' bg (storebytes am dst sz q).am_stack := by
  have hinvariant (hnot : bc b ≠ .BCstack) : bmatch bc m' bg am.am_stack := by
    apply bmatch_inv (hmatch.mmatch_stack bg hstack)
    intro ofs' n hn
    apply Mem.loadbytes_storebytes_other m b (POfs.unsigned ofs) bytes m'
      hstore bg ofs' n hn
    left
    intro heq
    subst bg
    exact hnot hstack
  cases hp with
  | pmatch_gl id hglob =>
      change bmatch bc m' bg am.am_stack
      exact hinvariant (by intro hs; rw [hs] at hglob; contradiction)
  | pmatch_glo id hglob =>
      change bmatch bc m' bg am.am_stack
      exact hinvariant (by intro hs; rw [hs] at hglob; contradiction)
  | pmatch_glob id hglob =>
      change bmatch bc m' bg am.am_stack
      exact hinvariant (by intro hs; rw [hs] at hglob; contradiction)
  | pmatch_stk hactual =>
      have heq : bg = b := bc.bc_stack bg b hstack hactual
      subst bg
      change bmatch bc m' b
        (ablock_storebytes am.am_stack q (POfs.unsigned ofs) sz)
      exact ablock_storebytes_sound hstore hlength hbytes
        (hmatch.mmatch_stack b hactual)
  | pmatch_stack hactual =>
      have heq : bg = b := bc.bc_stack bg b hstack hactual
      subst bg
      change bmatch bc m' b (ablock_storebytes_anywhere am.am_stack q)
      exact ablock_storebytes_anywhere_sound hstore
        (hmatch.mmatch_stack b hactual) hbytes
  | pmatch_nonstack hnot _ =>
      change bmatch bc m' bg am.am_stack
      exact hinvariant hnot
  | pmatch_top _ =>
      change bmatch bc m' bg (ablock_storebytes_anywhere am.am_stack q)
      by_cases hactual : bc b = .BCstack
      · have heq : bg = b := bc.bc_stack bg b hstack hactual
        subst bg
        exact ablock_storebytes_anywhere_sound hstore
          (hmatch.mmatch_stack b hactual) hbytes
      · apply ablock_init_sound
        exact smatch_ge (hinvariant hactual).1
          (pge_lub_r q am.am_stack.ab_summary)

private theorem storebytes_glob_match {bc : block_classification}
    {m : Mem} {b : Block} {ofs : Ptrofs} {bytes : List Memval} {m' : Mem}
    {am : amem} {dst q : aptr} {sz : Int}
    (hstore : Mem.storebytes m b (POfs.unsigned ofs) bytes = some m')
    (hmatch : mmatch bc m am) (hp : pmatch bc b ofs dst)
    (hlength : bytes.length = sz.toNat)
    (hbytes : ∀ b' ofs' qty i,
      Memval.Fragment (.Vptr b' ofs') qty i ∈ bytes →
      pmatch bc b' ofs' q)
    (id : Ident) (ab : ablock) (bg : Block)
    (hglob : bc bg = .BCglob id)
    (hget : PTree.get id (storebytes am dst sz q).am_glob = some ab) :
    bmatch bc m' bg ab := by
  have hinvariant (hnot : bc b ≠ .BCglob id)
      (hold : PTree.get id am.am_glob = some ab) : bmatch bc m' bg ab := by
    apply bmatch_inv (hmatch.mmatch_glob id ab bg hglob hold)
    intro ofs' n hn
    apply Mem.loadbytes_storebytes_other m b (POfs.unsigned ofs) bytes m'
      hstore bg ofs' n hn
    left
    intro heq
    subst bg
    exact hnot hglob
  cases hp with
  | pmatch_gl id' hactual =>
      change PTree.get id
        (PTree.set id'
          (ablock_storebytes
            ((PTree.get id' am.am_glob).getD (ablock_init am.am_nonstack)) q
            (POfs.unsigned ofs) sz)
          am.am_glob) = some ab at hget
      by_cases hid : id = id'
      · subst id'
        rw [PTree.gss] at hget
        injection hget with hab
        subst ab
        have heq : bg = b := bc.bc_glob bg b id hglob hactual
        subst bg
        cases hold : PTree.get id am.am_glob with
        | some ab₀ =>
            exact ablock_storebytes_sound hstore hlength hbytes
              (hmatch.mmatch_glob id ab₀ b hactual hold)
        | none =>
            apply ablock_storebytes_sound hstore hlength hbytes
            apply ablock_init_sound
            exact hmatch.mmatch_nonstack b (by
              intro hs; rw [hs] at hactual; contradiction) (by
              intro hi; rw [hi] at hactual; contradiction)
      · rw [PTree.gso id id' _ _ hid] at hget
        apply hinvariant _ hget
        intro hsame
        rw [hsame] at hactual
        injection hactual with heq
        exact hid heq
  | pmatch_glo id' hactual =>
      change PTree.get id
        (PTree.set id'
          (ablock_storebytes_anywhere
            ((PTree.get id' am.am_glob).getD (ablock_init am.am_nonstack)) q)
          am.am_glob) = some ab at hget
      by_cases hid : id = id'
      · subst id'
        rw [PTree.gss] at hget
        injection hget with hab
        subst ab
        have heq : bg = b := bc.bc_glob bg b id hglob hactual
        subst bg
        cases hold : PTree.get id am.am_glob with
        | some ab₀ =>
            exact ablock_storebytes_anywhere_sound hstore
              (hmatch.mmatch_glob id ab₀ b hactual hold) hbytes
        | none =>
            apply ablock_storebytes_anywhere_sound hstore _ hbytes
            apply ablock_init_sound
            exact hmatch.mmatch_nonstack b (by
              intro hs; rw [hs] at hactual; contradiction) (by
              intro hi; rw [hi] at hactual; contradiction)
      · rw [PTree.gso id id' _ _ hid] at hget
        apply hinvariant _ hget
        intro hsame
        rw [hsame] at hactual
        injection hactual with heq
        exact hid heq
  | pmatch_glob _ _ =>
      change PTree.get id (PTree.empty ablock) = some ab at hget
      rw [PTree.gempty] at hget
      contradiction
  | pmatch_stk hactual =>
      change PTree.get id am.am_glob = some ab at hget
      apply hinvariant _ hget
      intro hsame
      rw [hsame] at hactual
      contradiction
  | pmatch_stack hactual =>
      change PTree.get id am.am_glob = some ab at hget
      apply hinvariant _ hget
      intro hsame
      rw [hsame] at hactual
      contradiction
  | pmatch_nonstack _ _ =>
      change PTree.get id (PTree.empty ablock) = some ab at hget
      rw [PTree.gempty] at hget
      contradiction
  | pmatch_top _ =>
      change PTree.get id (PTree.empty ablock) = some ab at hget
      rw [PTree.gempty] at hget
      contradiction

private theorem storebytes_nonstack_match {bc : block_classification}
    {m : Mem} {b : Block} {ofs : Ptrofs} {bytes : List Memval} {m' : Mem}
    {am : amem} {dst q : aptr} {sz : Int}
    (hstore : Mem.storebytes m b (POfs.unsigned ofs) bytes = some m')
    (hmatch : mmatch bc m am) (hp : pmatch bc b ofs dst)
    (hbytes : ∀ b' ofs' qty i,
      Memval.Fragment (.Vptr b' ofs') qty i ∈ bytes →
      pmatch bc b' ofs' q)
    (bg : Block) (hbgstack : bc bg ≠ .BCstack)
    (hbgvalid : bc bg ≠ .BCinvalid) :
    smatch bc m' bg (storebytes am dst sz q).am_nonstack := by
  have hupdated : smatch bc m' bg (plub q am.am_nonstack) :=
    smatch_storebytes hstore
      (hmatch.mmatch_nonstack bg hbgstack hbgvalid) hbytes
  have hinvariant (hactual : bc b = .BCstack) :
      smatch bc m' bg am.am_nonstack := by
    apply smatch_inv (hmatch.mmatch_nonstack bg hbgstack hbgvalid)
    intro ofs' n hn
    apply Mem.loadbytes_storebytes_other m b (POfs.unsigned ofs) bytes m'
      hstore bg ofs' n hn
    left
    intro heq
    subst bg
    exact hbgstack hactual
  cases hp with
  | pmatch_gl _ _ =>
      change smatch bc m' bg (plub q am.am_nonstack)
      exact hupdated
  | pmatch_glo _ _ =>
      change smatch bc m' bg (plub q am.am_nonstack)
      exact hupdated
  | pmatch_glob _ _ =>
      change smatch bc m' bg (plub q am.am_nonstack)
      exact hupdated
  | pmatch_stk hactual =>
      change smatch bc m' bg am.am_nonstack
      exact hinvariant hactual
  | pmatch_stack hactual =>
      change smatch bc m' bg am.am_nonstack
      exact hinvariant hactual
  | pmatch_nonstack _ _ =>
      change smatch bc m' bg (plub q am.am_nonstack)
      exact hupdated
  | pmatch_top _ =>
      change smatch bc m' bg (plub q am.am_nonstack)
      exact hupdated

/-- `ValueDomain.storebytes_sound`. -/
theorem storebytes_sound {bc : block_classification}
    {m : Mem} {b : Block} {ofs : Ptrofs} {bytes : List Memval} {m' : Mem}
    {am : amem} {dst q : aptr} {sz : Int}
    (hstore : Mem.storebytes m b (POfs.unsigned ofs) bytes = some m')
    (hmatch : mmatch bc m am) (hp : pmatch bc b ofs dst)
    (hlength : bytes.length = sz.toNat)
    (hbytes : ∀ b' ofs' qty i,
      Memval.Fragment (.Vptr b' ofs') qty i ∈ bytes →
      pmatch bc b' ofs' q) :
    mmatch bc m' (storebytes am dst sz q) := by
  constructor
  · intro bg hstack
    exact storebytes_stack_match hstore hmatch hp hlength hbytes bg hstack
  · intro id ab bg hglob hget
    exact storebytes_glob_match hstore hmatch hp hlength hbytes
      id ab bg hglob hget
  · intro bg hstack hinvalid
    exact storebytes_nonstack_match hstore hmatch hp hbytes
      bg hstack hinvalid
  · intro bg hinvalid
    change smatch bc m' bg (plub q am.am_top)
    exact smatch_storebytes hstore (hmatch.mmatch_top bg hinvalid) hbytes
  · rw [Mem.nextblock_storebytes m b (POfs.unsigned ofs) bytes m' hstore]
    exact hmatch.mmatch_below

/-- `ValueDomain.mmatch_ext`. -/
theorem mmatch_ext {bc : block_classification} {m : Mem} {am : amem}
    {m' : Mem} (hmatch : mmatch bc m am)
    (hext : ∀ b ofs n bytes, bc b ≠ .BCinvalid → 0 ≤ n →
      Mem.loadbytes m' b ofs n = some bytes →
      Mem.loadbytes m b ofs n = some bytes)
    (hnext : Pos.le m.nextblock m'.nextblock) : mmatch bc m' am := by
  constructor
  · intro b hstack
    apply bmatch_ext (hmatch.mmatch_stack b hstack)
    intro ofs n bytes hload hn
    exact hext b ofs n bytes (by
      intro hi; rw [hi] at hstack; contradiction) hn hload
  · intro id ab b hglob hget
    apply bmatch_ext (hmatch.mmatch_glob id ab b hglob hget)
    intro ofs n bytes hload hn
    exact hext b ofs n bytes (by
      intro hi; rw [hi] at hglob; contradiction) hn hload
  · intro b hstack hinvalid
    apply smatch_ext (hmatch.mmatch_nonstack b hstack hinvalid)
    intro ofs n bytes hload hn
    exact hext b ofs n bytes hinvalid hn hload
  · intro b hinvalid
    apply smatch_ext (hmatch.mmatch_top b hinvalid)
    intro ofs n bytes hload hn
    exact hext b ofs n bytes hinvalid hn hload
  · intro b hinvalid
    exact Pos.lt_le_trans (hmatch.mmatch_below b hinvalid) hnext

/-- `ValueDomain.mmatch_free`. -/
theorem mmatch_free {bc : block_classification} {m : Mem} {b : Block}
    {lo hi : Int} {m' : Mem} {am : amem}
    (hfree : Mem.free m b lo hi = some m') (hmatch : mmatch bc m am) :
    mmatch bc m' am := by
  apply mmatch_ext hmatch
  · intro b' ofs n bytes _ _ hload
    exact Mem.loadbytes_free_2 m b lo hi m' hfree b' ofs n bytes hload
  · rw [Mem.nextblock_free m b lo hi m' hfree]
    exact Pos.le_refl _

/-- `ValueDomain.mmatch_top'`. -/
theorem mmatch_top' {bc : block_classification} {m : Mem} {am : amem}
    (hmatch : mmatch bc m am) : mmatch bc m mtop := by
  constructor
  · intro b hstack
    change bmatch bc m b (ablock_init .Ptop)
    apply ablock_init_sound
    exact smatch_ge (hmatch.mmatch_stack b hstack).1 (.pge_top _)
  · intro id ab b hglob hget
    change PTree.get id (PTree.empty ablock) = some ab at hget
    rw [PTree.gempty] at hget
    contradiction
  · intro b hstack hinvalid
    change smatch bc m b .Ptop
    exact smatch_ge (hmatch.mmatch_nonstack b hstack hinvalid) (.pge_top _)
  · intro b hinvalid
    change smatch bc m b .Ptop
    exact smatch_ge (hmatch.mmatch_top b hinvalid) (.pge_top _)
  · exact hmatch.mmatch_below

/-! ## Boolean equality for abstract memories -/

/-- `ValueDomain.mbeq`. -/
def mbeq (m₁ m₂ : amem) : Bool :=
  decide (m₁.am_top = m₂.am_top) &&
    decide (m₁.am_nonstack = m₂.am_nonstack) &&
    bbeq m₁.am_stack m₂.am_stack &&
    PTree.beq bbeq m₁.am_glob m₂.am_glob

/-- `ValueDomain.mbeq_sound`. -/
theorem mbeq_sound {m₁ m₂ : amem} (h : mbeq m₁ m₂ = true)
    (bc : block_classification) (m : Mem) :
    mmatch bc m m₁ ↔ mmatch bc m m₂ := by
  unfold mbeq at h
  rcases Bool.and_eq_true_iff.mp h with ⟨hrest, hglob⟩
  rcases Bool.and_eq_true_iff.mp hrest with ⟨hrest, hstack⟩
  rcases Bool.and_eq_true_iff.mp hrest with ⟨htop, hnonstack⟩
  have htop' : m₁.am_top = m₂.am_top := of_decide_eq_true htop
  have hnonstack' : m₁.am_nonstack = m₂.am_nonstack :=
    of_decide_eq_true hnonstack
  have hglobs := (PTree.beq_correct bbeq m₁.am_glob m₂.am_glob).mp hglob
  constructor
  · intro hmatch
    constructor
    · intro b hb
      exact (bbeq_sound hstack bc m b).mp (hmatch.mmatch_stack b hb)
    · intro id ab b hb hget
      have hi := hglobs id
      cases h₁ : PTree.get id m₁.am_glob with
      | none =>
          rw [h₁, hget] at hi
          contradiction
      | some ab₁ =>
          rw [h₁, hget] at hi
          exact (bbeq_sound hi bc m b).mp
            (hmatch.mmatch_glob id ab₁ b hb h₁)
    · intro b hstack' hinvalid
      rw [← hnonstack']
      exact hmatch.mmatch_nonstack b hstack' hinvalid
    · intro b hinvalid
      rw [← htop']
      exact hmatch.mmatch_top b hinvalid
    · exact hmatch.mmatch_below
  · intro hmatch
    constructor
    · intro b hb
      exact (bbeq_sound hstack bc m b).mpr (hmatch.mmatch_stack b hb)
    · intro id ab b hb hget
      have hi := hglobs id
      cases h₂ : PTree.get id m₂.am_glob with
      | none =>
          rw [hget, h₂] at hi
          contradiction
      | some ab₂ =>
          rw [hget, h₂] at hi
          exact (bbeq_sound hi bc m b).mpr
            (hmatch.mmatch_glob id ab₂ b hb h₂)
    · intro b hstack' hinvalid
      rw [hnonstack']
      exact hmatch.mmatch_nonstack b hstack' hinvalid
    · intro b hinvalid
      rw [htop']
      exact hmatch.mmatch_top b hinvalid
    · exact hmatch.mmatch_below

/-! ## Least upper bounds for abstract memories -/

/-- `ValueDomain.combine_ablock`. -/
def combine_ablock [CompilerOptions] :
    Option ablock → Option ablock → Option ablock
  | some b₁, some b₂ => some (blub b₁ b₂)
  | _, _ => none

/-- `ValueDomain.mlub`. -/
def mlub [CompilerOptions] (m₁ m₂ : amem) : amem :=
  { am_stack := blub m₁.am_stack m₂.am_stack
    am_glob := PTree.combine combine_ablock m₁.am_glob m₂.am_glob
    am_nonstack := plub m₁.am_nonstack m₂.am_nonstack
    am_top := plub m₁.am_top m₂.am_top }

/-- `ValueDomain.mmatch_lub_l`. -/
theorem mmatch_lub_l [CompilerOptions] {bc : block_classification}
    {m : Mem} {x y : amem} (hmatch : mmatch bc m x) :
    mmatch bc m (mlub x y) := by
  constructor
  · intro b hstack
    change bmatch bc m b (blub x.am_stack y.am_stack)
    exact bmatch_lub_l (hmatch.mmatch_stack b hstack)
  · intro id ab b hglob hget
    change PTree.get id
      (PTree.combine combine_ablock x.am_glob y.am_glob) = some ab at hget
    rw [PTree.gcombine combine_ablock rfl] at hget
    cases hx : PTree.get id x.am_glob with
    | none => simp [combine_ablock, hx] at hget
    | some abx =>
        cases hy : PTree.get id y.am_glob with
        | none => simp [combine_ablock, hx, hy] at hget
        | some aby =>
            simp only [hx, hy, combine_ablock] at hget
            injection hget with hab
            subst ab
            exact bmatch_lub_l (hmatch.mmatch_glob id abx b hglob hx)
  · intro b hstack hinvalid
    change smatch bc m b (plub x.am_nonstack y.am_nonstack)
    exact smatch_lub_l (hmatch.mmatch_nonstack b hstack hinvalid)
  · intro b hinvalid
    change smatch bc m b (plub x.am_top y.am_top)
    exact smatch_lub_l (hmatch.mmatch_top b hinvalid)
  · exact hmatch.mmatch_below

/-- `ValueDomain.mmatch_lub_r`. -/
theorem mmatch_lub_r [CompilerOptions] {bc : block_classification}
    {m : Mem} {x y : amem} (hmatch : mmatch bc m y) :
    mmatch bc m (mlub x y) := by
  constructor
  · intro b hstack
    change bmatch bc m b (blub x.am_stack y.am_stack)
    exact bmatch_lub_r (hmatch.mmatch_stack b hstack)
  · intro id ab b hglob hget
    change PTree.get id
      (PTree.combine combine_ablock x.am_glob y.am_glob) = some ab at hget
    rw [PTree.gcombine combine_ablock rfl] at hget
    cases hx : PTree.get id x.am_glob with
    | none => simp [combine_ablock, hx] at hget
    | some abx =>
        cases hy : PTree.get id y.am_glob with
        | none => simp [combine_ablock, hx, hy] at hget
        | some aby =>
            simp only [hx, hy, combine_ablock] at hget
            injection hget with hab
            subst ab
            exact bmatch_lub_r (hmatch.mmatch_glob id aby b hglob hy)
  · intro b hstack hinvalid
    change smatch bc m b (plub x.am_nonstack y.am_nonstack)
    exact smatch_lub_r (hmatch.mmatch_nonstack b hstack hinvalid)
  · intro b hinvalid
    change smatch bc m b (plub x.am_top y.am_top)
    exact smatch_lub_r (hmatch.mmatch_top b hinvalid)
  · exact hmatch.mmatch_below

/-! ## Known built-in results -/

/-- `ValueDomain.val_of_aval`. -/
def val_of_aval : aval → Val
  | .I n => .Vint n
  | .L n => .Vlong n
  | .F f => .Vfloat f
  | .FS f => .Vsingle f
  | _ => .Vundef

/-- `ValueDomain.aval_of_val`. -/
def aval_of_val : Val → Option aval
  | .Vint n => some (.I n)
  | .Vlong n => some (.L n)
  | .Vfloat f => some (.F f)
  | .Vsingle f => some (.FS f)
  | _ => none

/-- `ValueDomain.val_of_aval_sound`. -/
theorem val_of_aval_sound {bc : block_classification} {v : Val} {a : aval}
    (h : vmatch bc v a) : Val.lessdef (val_of_aval a) v := by
  cases h <;> simp [val_of_aval] <;> constructor

/-- `ValueDomain.list_val_of_aval_sound`. -/
theorem list_val_of_aval_sound {bc : block_classification} {vl : List Val}
    {al : List aval} (h : ListForall2 (vmatch bc) vl al) :
    Val.lessdef_list (al.map val_of_aval) vl := by
  induction h with
  | nil => exact .lessdef_list_nil
  | cons hv _ ih => exact .lessdef_list_cons (val_of_aval_sound hv) ih

/-- `ValueDomain.aval_of_val_sound`. -/
theorem aval_of_val_sound {bc : block_classification} {v : Val} {a : aval}
    (h : aval_of_val v = some a) : vmatch bc v a := by
  cases v <;> simp [aval_of_val] at h <;> cases h <;> constructor

/-! ## Lifting extended types -/

/-- `ValueDomain.of_xtype`. -/
def of_xtype : Xtype → aptr → aval
  | .Xbool, p => .Uns p 1
  | .Xint8signed, p => .Sgn p 8
  | .Xint8unsigned, p => .Uns p 8
  | .Xint16signed, p => .Sgn p 16
  | .Xint16unsigned, p => .Uns p 16
  | _, p => .Ifptr p

/-- `ValueDomain.of_xtype_arg_sound`. -/
theorem of_xtype_arg_sound {bc : block_classification} {v : Val}
    (x : Xtype) (p : aptr) (htype : Val.has_argtype v x)
    (hmatch : vmatch bc v (.Ifptr p)) : vmatch bc v (of_xtype x p) := by
  cases x <;> cases v <;> simp [Val.has_argtype, of_xtype] at htype ⊢
  all_goals first | exact hmatch | contradiction | skip
  · rcases htype with hzero | hone
    · subst_vars
      exact .vmatch_Uns p I32.zero 1 is_uns_zero_one
    · subst_vars
      exact .vmatch_Uns p I32.one 1 is_uns_one_one
  · exact .vmatch_Sgn p _ 8 (by omega)
      ((is_sgn_sign_ext 8 _ (by omega)).2 htype.symm)
  · exact .vmatch_Uns p _ 8 ((is_uns_zero_ext 8 _).2 htype.symm)
  · exact .vmatch_Sgn p _ 16 (by omega)
      ((is_sgn_sign_ext 16 _ (by omega)).2 htype.symm)
  · exact .vmatch_Uns p _ 16 ((is_uns_zero_ext 16 _).2 htype.symm)


/-! ## Nonaliasing tests -/


private def pdisjointZle (x y : Int) : Bool := decide (x ≤ y)

private def pdisjointIdentEq (x y : Ident) : Bool := decide (x = y)

private def pdisjointAuxGl (id₁ : Ident) (ofs₁ : Ptrofs) (sz₁ : Int)
    (p₂ : aptr) (sz₂ : Int) : Bool :=
  match p₂ with
  | .Pbot => true
  | .Gl id₂ ofs₂ =>
      if id₁ = id₂ then
        pdisjointZle (POfs.unsigned ofs₁ + sz₁) (POfs.unsigned ofs₂) ||
          pdisjointZle (POfs.unsigned ofs₂ + sz₂) (POfs.unsigned ofs₁)
      else true
  | .Glo id₂ => !(pdisjointIdentEq id₁ id₂)
  | .Stk _ | .Stack => true
  | _ => false

private def pdisjointAuxGlo (id₁ : Ident) (p₂ : aptr) : Bool :=
  match p₂ with
  | .Pbot => true
  | .Gl id₂ _ | .Glo id₂ => !(pdisjointIdentEq id₁ id₂)
  | .Stk _ | .Stack => true
  | _ => false

private def pdisjointAuxGlob (p₂ : aptr) : Bool :=
  match p₂ with
  | .Pbot | .Stk _ | .Stack => true
  | _ => false

private def pdisjointAuxStk (ofs₁ : Ptrofs) (sz₁ : Int) (p₂ : aptr)
    (sz₂ : Int) : Bool :=
  match p₂ with
  | .Pbot | .Gl _ _ | .Glo _ | .Glob | .Nonstack => true
  | .Stk ofs₂ =>
      pdisjointZle (POfs.unsigned ofs₁ + sz₁) (POfs.unsigned ofs₂) ||
        pdisjointZle (POfs.unsigned ofs₂ + sz₂) (POfs.unsigned ofs₁)
  | _ => false

private def pdisjointAuxStack (p₂ : aptr) : Bool :=
  match p₂ with
  | .Pbot | .Gl _ _ | .Glo _ | .Glob | .Nonstack => true
  | _ => false

private def pdisjointAuxNonstack (p₂ : aptr) : Bool :=
  match p₂ with
  | .Pbot | .Stk _ | .Stack => true
  | _ => false

def pdisjoint (p₁ : aptr) (sz₁ : Int) (p₂ : aptr)
    (sz₂ : Int) : Bool :=
  match p₁ with
  | .Pbot => true
  | .Gl id₁ ofs₁ => pdisjointAuxGl id₁ ofs₁ sz₁ p₂ sz₂
  | .Glo id₁ => pdisjointAuxGlo id₁ p₂
  | .Glob => pdisjointAuxGlob p₂
  | .Stk ofs₁ => pdisjointAuxStk ofs₁ sz₁ p₂ sz₂
  | .Stack => pdisjointAuxStack p₂
  | .Nonstack => pdisjointAuxNonstack p₂
  | .Ptop => p₂ == .Pbot

private theorem pdisjointAuxGl_gl (id₁ id₂ : Ident) (ofs₁ ofs₂ : Ptrofs)
    (sz₁ sz₂ : Int) :
    pdisjointAuxGl id₁ ofs₁ sz₁ (.Gl id₂ ofs₂) sz₂ =
      if id₁ = id₂ then
        pdisjointZle (POfs.unsigned ofs₁ + sz₁) (POfs.unsigned ofs₂) ||
          pdisjointZle (POfs.unsigned ofs₂ + sz₂) (POfs.unsigned ofs₁)
      else true := rfl

private theorem pdisjointAuxGl_glo (id₁ id₂ : Ident) (ofs₁ : Ptrofs)
    (sz₁ sz₂ : Int) :
    pdisjointAuxGl id₁ ofs₁ sz₁ (.Glo id₂) sz₂ =
      !pdisjointIdentEq id₁ id₂ := rfl

private theorem pdisjointAuxGlo_gl (id₁ id₂ : Ident) (ofs₂ : Ptrofs) :
    pdisjointAuxGlo id₁ (.Gl id₂ ofs₂) = !pdisjointIdentEq id₁ id₂ := rfl

private theorem pdisjointAuxGlo_glo (id₁ id₂ : Ident) :
    pdisjointAuxGlo id₁ (.Glo id₂) = !pdisjointIdentEq id₁ id₂ := rfl

private theorem pdisjointAuxStk_stk (ofs₁ ofs₂ : Ptrofs) (sz₁ sz₂ : Int) :
    pdisjointAuxStk ofs₁ sz₁ (.Stk ofs₂) sz₂ =
      (pdisjointZle (POfs.unsigned ofs₁ + sz₁) (POfs.unsigned ofs₂) ||
        pdisjointZle (POfs.unsigned ofs₂ + sz₂) (POfs.unsigned ofs₁)) := rfl

private theorem pdisjoint_gl (id : Ident) (ofs : Ptrofs)
    (sz₁ : Int) (p₂ : aptr) (sz₂ : Int) :
    pdisjoint (.Gl id ofs) sz₁ p₂ sz₂ =
      pdisjointAuxGl id ofs sz₁ p₂ sz₂ := rfl

private theorem pdisjoint_glo (id : Ident) (sz₁ : Int)
    (p₂ : aptr) (sz₂ : Int) :
    pdisjoint (.Glo id) sz₁ p₂ sz₂ = pdisjointAuxGlo id p₂ := rfl

private theorem pdisjoint_stk (ofs : Ptrofs) (sz₁ : Int)
    (p₂ : aptr) (sz₂ : Int) :
    pdisjoint (.Stk ofs) sz₁ p₂ sz₂ =
      pdisjointAuxStk ofs sz₁ p₂ sz₂ := rfl

theorem pdisjoint_sound {bc : block_classification} {sz₁ sz₂ : Int}
    {b₁ b₂ : Block} {ofs₁ ofs₂ : Ptrofs} {p₁ p₂ : aptr}
    (hdisjoint : pdisjoint p₁ sz₁ p₂ sz₂ = true)
    (hmatch₁ : pmatch bc b₁ ofs₁ p₁)
    (hmatch₂ : pmatch bc b₂ ofs₂ p₂) :
    b₁ ≠ b₂ ∨ POfs.unsigned ofs₁ + sz₁ ≤ POfs.unsigned ofs₂ ∨
      POfs.unsigned ofs₂ + sz₂ ≤ POfs.unsigned ofs₁ := by
  cases hmatch₁ <;> cases hmatch₂
  all_goals try
    solve
    | apply Or.inl
      intro heq
      subst b₂
      clear hdisjoint
      simp_all
  all_goals try
    solve
    | change false = true at hdisjoint
      contradiction
  case pmatch_gl.pmatch_gl id₁ h₁ id₂ h₂ =>
    by_cases hid : id₁ = id₂
    · subst id₂
      right
      rw [pdisjoint_gl, pdisjointAuxGl_gl, if_pos rfl] at hdisjoint
      simpa [Bool.or_eq_true, pdisjointZle] using hdisjoint
    · left
      intro hb
      subst b₂
      apply hid
      simp_all
  case pmatch_gl.pmatch_glo id₁ h₁ id₂ h₂ =>
    left
    intro hb
    subst b₂
    have hid : id₁ ≠ id₂ := by
      rw [pdisjoint_gl, pdisjointAuxGl_glo] at hdisjoint
      simpa [pdisjointIdentEq] using hdisjoint
    apply hid
    simp_all
  case pmatch_glo.pmatch_gl id₁ h₁ id₂ h₂ =>
    left
    intro hb
    subst b₂
    have hid : id₁ ≠ id₂ := by
      rw [pdisjoint_glo, pdisjointAuxGlo_gl] at hdisjoint
      simpa [pdisjointIdentEq] using hdisjoint
    apply hid
    simp_all
  case pmatch_glo.pmatch_glo id₁ h₁ id₂ h₂ =>
    left
    intro hb
    subst b₂
    have hid : id₁ ≠ id₂ := by
      rw [pdisjoint_glo, pdisjointAuxGlo_glo] at hdisjoint
      simpa [pdisjointIdentEq] using hdisjoint
    apply hid
    simp_all
  case pmatch_stk.pmatch_stk h₁ h₂ =>
    right
    rw [pdisjoint_stk, pdisjointAuxStk_stk] at hdisjoint
    simpa [Bool.or_eq_true, pdisjointZle] using hdisjoint

theorem pdisjoint_sound_strong {sz₁ sz₂ : Int} {b₁ b₂ : Block}
    {ofs₁ ofs₂ : Ptrofs} {bc₁ bc₂ : block_classification} {p₁ p₂ : aptr}
    {ge : RTL.genv} {sp : Block}
    (hdisjoint : pdisjoint p₁ sz₁ p₂ sz₂ = true)
    (hmatch₁ : pmatch bc₁ b₁ ofs₁ p₁) (hmatch₂ : pmatch bc₂ b₂ ofs₂ p₂)
    (hge₁ : genv_match bc₁ ge) (hsp₁ : bc₁ sp = .BCstack)
    (hge₂ : genv_match bc₂ ge) (hsp₂ : bc₂ sp = .BCstack) :
    b₁ ≠ b₂ ∨ POfs.unsigned ofs₁ + sz₁ ≤ POfs.unsigned ofs₂ ∨
      POfs.unsigned ofs₂ + sz₂ ≤ POfs.unsigned ofs₁ := by
  have globGlob : ∀ {bcg₁ bcg₂ : block_classification} {bg₁ bg₂ : Block}
      {id₁ id₂ : Ident}, genv_match bcg₁ ge → genv_match bcg₂ ge →
      bcg₁ bg₁ = .BCglob id₁ → bcg₂ bg₂ = .BCglob id₂ →
      id₁ ≠ id₂ → bg₁ ≠ bg₂ := by
    intro bcg₁ bcg₂ bg₁ bg₂ id₁ id₂ hgeG₁ hgeG₂ hg₁ hg₂ hid hblocks
    subst bg₂
    have hs₁ : Genv.find_symbol ge id₁ = some bg₁ := (hgeG₁.1 id₁ bg₁).2 hg₁
    have hs₂ : Genv.find_symbol ge id₂ = some bg₁ := (hgeG₂.1 id₂ bg₁).2 hg₂
    have hi₁ := Genv.find_invert_symbol hs₁
    have hi₂ := Genv.find_invert_symbol hs₂
    rw [hi₁] at hi₂
    exact hid (Option.some.inj hi₂)
  have globStack : ∀ {bcg bcs : block_classification} {bg bs : Block}
      {id : Ident}, genv_match bcg ge → bcg sp = .BCstack →
      bcs sp = .BCstack → bcg bg = .BCglob id → bcs bs = .BCstack →
      bg ≠ bs := by
    intro bcg bcs bg bs id hgeG hspG hspS hglob hstack hblocks
    subst bs
    have hs : Genv.find_symbol ge id = some bg := (hgeG.1 id bg).2 hglob
    have hnotStack : bcg bg ≠ .BCstack := (hgeG.2 bg (ge.genv_symb_range hs)).2
    have hbg : bg = sp := bcs.bc_stack bg sp hstack hspS
    subst bg
    exact hnotStack hspG
  have stackOther : ∀ {bcs bco : block_classification} {bs bo : Block},
      bcs sp = .BCstack → bco sp = .BCstack → bcs bs = .BCstack →
      bco bo ≠ .BCstack → bs ≠ bo := by
    intro bcs bco bs bo hspS hspO hstack hother hblocks
    subst bo
    have hbs : bs = sp := bcs.bc_stack bs sp hstack hspS
    subst bs
    exact hother hspO
  cases hmatch₁ <;> cases hmatch₂
  all_goals try
    solve
    | change false = true at hdisjoint
      contradiction
  all_goals first
    | exact Or.inl (globStack hge₁ hsp₁ hsp₂ (by assumption) (by assumption))
    | exact Or.inl ((globStack hge₂ hsp₂ hsp₁
        (by assumption) (by assumption)).symm)
    | exact Or.inl (stackOther hsp₁ hsp₂ (by assumption) (by assumption))
    | exact Or.inl ((stackOther hsp₂ hsp₁
        (by assumption) (by assumption)).symm)
    | skip
  case pmatch_gl.pmatch_gl id₁ h₁ id₂ h₂ =>
    by_cases hid : id₁ = id₂
    · subst id₂
      right
      rw [pdisjoint_gl, pdisjointAuxGl_gl, if_pos rfl] at hdisjoint
      simpa [Bool.or_eq_true, pdisjointZle] using hdisjoint
    · exact Or.inl (globGlob hge₁ hge₂ h₁ h₂ hid)
  case pmatch_gl.pmatch_glo id₁ h₁ id₂ h₂ =>
    left
    apply globGlob hge₁ hge₂ h₁ h₂
    rw [pdisjoint_gl, pdisjointAuxGl_glo] at hdisjoint
    simpa [pdisjointIdentEq] using hdisjoint
  case pmatch_glo.pmatch_gl id₁ h₁ id₂ h₂ =>
    left
    apply globGlob hge₁ hge₂ h₁ h₂
    rw [pdisjoint_glo, pdisjointAuxGlo_gl] at hdisjoint
    simpa [pdisjointIdentEq] using hdisjoint
  case pmatch_glo.pmatch_glo id₁ h₁ id₂ h₂ =>
    left
    apply globGlob hge₁ hge₂ h₁ h₂
    rw [pdisjoint_glo, pdisjointAuxGlo_glo] at hdisjoint
    simpa [pdisjointIdentEq] using hdisjoint
  case pmatch_stk.pmatch_stk h₁ h₂ =>
    right
    rw [pdisjoint_stk, pdisjointAuxStk_stk] at hdisjoint
    simpa [Bool.or_eq_true, pdisjointZle] using hdisjoint




/-! ## Classification extension and monotonicity -/

theorem genv_match_exten (ge : RTL.genv)
    (bc₁ bc₂ : block_classification) (hmatch : genv_match bc₁ ge)
    (hglob : ∀ b id, bc₁ b = .BCglob id ↔ bc₂ b = .BCglob id)
    (hother : ∀ b, bc₁ b = .BCother → bc₂ b = .BCother) :
    genv_match bc₂ ge := by
  constructor
  · intro id b
    exact (hmatch.1 id b).trans (hglob b id)
  · intro b hvalid
    obtain ⟨hinvalid, hstack⟩ := hmatch.2 b hvalid
    cases hbc₁ : bc₁ b with
    | BCinvalid => contradiction
    | BCglob id =>
        have hbc₂ := (hglob b id).mp hbc₁
        simp [hbc₂]
    | BCstack => contradiction
    | BCother =>
        have hbc₂ := hother b hbc₁
        simp [hbc₂]

theorem romatch_exten {bc₁ bc₂ : block_classification} {m : Mem}
    {rm : romem} (hmatch : romatch bc₁ m rm)
    (hglob : ∀ b id, bc₂ b = .BCglob id ↔ bc₁ b = .BCglob id) :
    romatch bc₂ m rm := by
  intro b id ab hbc₂ hget
  have hbc₁ : bc₁ b = .BCglob id := (hglob b id).mp hbc₂
  obtain ⟨hsummary, hblock, hreadonly⟩ :=
    hmatch b id ab hbc₁ hget
  have pm : ∀ {block ofs p}, pmatch bc₁ block ofs p →
      pmatch bc₁ block ofs ab.ab_summary →
      pmatch bc₂ block ofs p := by
    intro block ofs p hp hab
    have hglobal : pmatch bc₁ block ofs .Glob :=
      pmatch_ge hsummary hab
    cases hglobal with
    | pmatch_glob globalId hglobal₁ =>
        have hglobal₂ : bc₂ block = .BCglob globalId :=
          (hglob block globalId).mpr hglobal₁
        cases hp with
        | pmatch_gl sourceId hsource =>
            have hid : sourceId = globalId := by
              injection hsource.symm.trans hglobal₁
            subst sourceId
            exact .pmatch_gl globalId hglobal₂
        | pmatch_glo sourceId hsource =>
            have hid : sourceId = globalId := by
              injection hsource.symm.trans hglobal₁
            subst sourceId
            exact .pmatch_glo globalId hglobal₂
        | pmatch_glob sourceId hsource =>
            have hid : sourceId = globalId := by
              injection hsource.symm.trans hglobal₁
            subst sourceId
            exact .pmatch_glob globalId hglobal₂
        | pmatch_stk hstack => rw [hglobal₁] at hstack; contradiction
        | pmatch_stack hstack => rw [hglobal₁] at hstack; contradiction
        | pmatch_nonstack _ _ =>
            exact .pmatch_nonstack (by simp [hglobal₂])
              (by simp [hglobal₂])
        | pmatch_top _ => exact .pmatch_top (by simp [hglobal₂])
  have vm : ∀ {v x}, vmatch bc₁ v x →
      vmatch bc₁ v (.Ifptr ab.ab_summary) → vmatch bc₂ v x := by
    intro v x hv hab
    cases hv <;> constructor <;> try assumption
    all_goals
      cases hab with
      | vmatch_ifptr_p _ _ _ hp => exact pm (by assumption) hp
  refine ⟨hsummary, ?_, hreadonly⟩
  constructor
  · constructor
    · intro chunk ofs value hload
      exact vm (hblock.1.1 chunk ofs value hload)
        (hblock.1.1 chunk ofs value hload)
    · intro ofs block ofs' quantity index hload
      exact pm (hblock.1.2 ofs block ofs' quantity index hload)
        (hblock.1.2 ofs block ofs' quantity index hload)
  · intro chunk ofs value hload
    exact vm (hblock.2 chunk ofs value hload)
      (hblock.1.1 chunk ofs value hload)

def bc_incr (bc₁ bc₂ : block_classification) : Prop :=
  ∀ b, bc₁ b ≠ .BCinvalid → bc₂ b = bc₁ b

theorem pmatch_incr {bc₁ bc₂ : block_classification}
    (hincr : bc_incr bc₁ bc₂) {b : Block} {ofs : Ptrofs} {p : aptr}
    (hmatch : pmatch bc₁ b ofs p) : pmatch bc₂ b ofs p := by
  cases hmatch with
  | pmatch_gl id hbc =>
      exact .pmatch_gl id ((hincr b (by simp [hbc])).trans hbc)
  | pmatch_glo id hbc =>
      exact .pmatch_glo id ((hincr b (by simp [hbc])).trans hbc)
  | pmatch_glob id hbc =>
      exact .pmatch_glob id ((hincr b (by simp [hbc])).trans hbc)
  | pmatch_stk hbc =>
      exact .pmatch_stk ((hincr b (by simp [hbc])).trans hbc)
  | pmatch_stack hbc =>
      exact .pmatch_stack ((hincr b (by simp [hbc])).trans hbc)
  | pmatch_nonstack hstack hinvalid =>
      have heq := hincr b hinvalid
      exact .pmatch_nonstack (by rwa [heq]) (by rwa [heq])
  | pmatch_top hinvalid =>
      have heq := hincr b hinvalid
      exact .pmatch_top (by rwa [heq])

theorem vmatch_incr {bc₁ bc₂ : block_classification}
    (hincr : bc_incr bc₁ bc₂) {v : Val} {x : aval}
    (hmatch : vmatch bc₁ v x) : vmatch bc₂ v x := by
  cases hmatch <;> constructor <;> first
    | assumption
    | exact pmatch_incr hincr (by assumption)

theorem smatch_incr {bc₁ bc₂ : block_classification}
    (hincr : bc_incr bc₁ bc₂) {m : Mem} {b : Block} {p : aptr}
    (hmatch : smatch bc₁ m b p) : smatch bc₂ m b p := by
  constructor
  · intro chunk ofs value hload
    exact vmatch_incr hincr (hmatch.1 chunk ofs value hload)
  · intro ofs block ofs' quantity index hload
    exact pmatch_incr hincr (hmatch.2 ofs block ofs' quantity index hload)

theorem bmatch_incr {bc₁ bc₂ : block_classification}
    (hincr : bc_incr bc₁ bc₂) {m : Mem} {b : Block} {ab : ablock}
    (hmatch : bmatch bc₁ m b ab) : bmatch bc₂ m b ab := by
  constructor
  · exact smatch_incr hincr hmatch.1
  · intro chunk ofs value hload
    exact vmatch_incr hincr (hmatch.2 chunk ofs value hload)

/-! ## Classification-induced memory injection -/

def inj_of_bc (bc : block_classification) : Val.Meminj := fun b =>
  match bc b with
  | .BCinvalid => none
  | _ => some (b, 0)

theorem inj_of_bc_valid (bc : block_classification) (b : Block)
    (hvalid : bc b ≠ .BCinvalid) : inj_of_bc bc b = some (b, 0) := by
  unfold inj_of_bc
  cases hbc : bc b <;> simp_all

theorem inj_of_bc_inv (bc : block_classification) {b b' : Block}
    {delta : Int} (hinj : inj_of_bc bc b = some (b', delta)) :
    bc b ≠ .BCinvalid ∧ b' = b ∧ delta = 0 := by
  unfold inj_of_bc at hinj
  cases hbc : bc b <;> simp_all

theorem pmatch_inj {bc : block_classification} {b : Block} {ofs : Ptrofs}
    {p : aptr} (hmatch : pmatch bc b ofs p) :
    inj_of_bc bc b = some (b, 0) := by
  apply inj_of_bc_valid
  cases hmatch <;> simp_all

theorem vmatch_inj {bc : block_classification} {v : Val} {x : aval}
    (hmatch : vmatch bc v x) : Val.inject (inj_of_bc bc) v v := by
  cases hmatch <;> constructor
  all_goals try exact pmatch_inj (by assumption)
  all_goals
    rw [show POfs.repr 0 = POfs.zero by decide, POfs.add_zero]

theorem vmatch_list_inj {bc : block_classification} {values : List Val}
    {abstractValues : List aval}
    (hmatch : ListForall2 (vmatch bc) values abstractValues) :
    Val.inject_list (inj_of_bc bc) values values := by
  induction hmatch with
  | nil => exact .inject_list_nil
  | cons hvalue _ ih => exact .inject_list_cons (vmatch_inj hvalue) ih

theorem mmatch_inj {bc : block_classification} {m : Mem} {am : amem}
    (hmatch : mmatch bc m am) (hbelow : bc_below bc m.nextblock) :
    Mem.inject (inj_of_bc bc) m m := by
  constructor
  · constructor
    · intro b₁ b₂ delta ofs kind permission hmap hperm
      obtain ⟨_, rfl, rfl⟩ := inj_of_bc_inv bc hmap
      simpa using hperm
    · intro b₁ b₂ delta ofs size permission hmap _ _
      obtain ⟨_, rfl, rfl⟩ := inj_of_bc_inv bc hmap
      exact Int.dvd_zero _
    · intro b₁ ofs b₂ delta hmap hread
      obtain ⟨hvalid, rfl, rfl⟩ := inj_of_bc_inv bc hmap
      simp only [Int.add_zero]
      generalize hcell :
        ZMap.get ofs (PMap.get b₂ m.mem_contents) = cell
      cases cell with
      | Undef => exact .undef _
      | Byte byte => exact .byte byte
      | Fragment value quantity index =>
          apply memval_inject.frag
          cases value with
          | Vundef => exact .val_inject_undef _
          | Vint value => exact .inject_int value
          | Vlong value => exact .inject_long value
          | Vfloat value => exact .inject_float value
          | Vsingle value => exact .inject_single value
          | Vptr block ptrOfs =>
              apply Val.inject.inject_ptr block ptrOfs block ptrOfs 0
              · apply inj_of_bc_valid
                have hload : Mem.loadbytes m b₂ ofs 1 =
                    some [.Fragment (.Vptr block ptrOfs) quantity index] := by
                  unfold Mem.loadbytes
                  rw [if_pos]
                  · simpa [Mem.getN] using congrArg (fun x => [x]) hcell
                  · intro ofs' hrange
                    have heq : ofs' = ofs := by omega
                    subst ofs'
                    exact hread
                have hp := (hmatch.mmatch_top b₂ hvalid).2 ofs block ptrOfs
                  quantity index hload
                cases pmatch_top' hp with
                | pmatch_top hinvalid => exact hinvalid
              · rw [show POfs.repr 0 = POfs.zero by decide,
                  POfs.add_zero]
  · intro b hnotValid
    unfold inj_of_bc
    rw [bc_below_invalid b bc m.nextblock hnotValid hbelow]
  · intro b b' delta hmap
    obtain ⟨hvalid, rfl, rfl⟩ := inj_of_bc_inv bc hmap
    exact hbelow b' hvalid
  · intro b₁ b₁' delta₁ b₂ b₂' delta₂ ofs₁ ofs₂ hne hmap₁
      hmap₂ _ _
    obtain ⟨_, rfl, rfl⟩ := inj_of_bc_inv bc hmap₁
    obtain ⟨_, rfl, rfl⟩ := inj_of_bc_inv bc hmap₂
    exact Or.inl hne
  · intro b b' delta ofs hmap _
    obtain ⟨_, rfl, rfl⟩ := inj_of_bc_inv bc hmap
    constructor
    · omega
    · simpa [POfs.unsigned, POfs.max_unsigned] using
        I64.unsigned_range_2 ofs
  · intro b₁ ofs b₂ delta kind permission hmap hperm
    obtain ⟨_, rfl, rfl⟩ := inj_of_bc_inv bc hmap
    left
    simpa using hperm

theorem inj_of_bc_preserves_globals (bc : block_classification)
    (ge : RTL.genv) (hmatch : genv_match bc ge) :
    meminj_preserves_globals ge (inj_of_bc bc) := by
  constructor
  · intro id b hsymbol
    apply inj_of_bc_valid
    have hglob : bc b = .BCglob id := (hmatch.1 id b).mp hsymbol
    simp [hglob]
  · constructor
    · intro b gv hvar
      apply inj_of_bc_valid
      exact (hmatch.2 b
        (ge.genv_defs_range (Genv.find_var_info_iff.mp hvar))).1
    · intro b₁ b₂ delta gv _ hmap
      exact (inj_of_bc_inv bc hmap).2.1

theorem pmatch_inj_top {bc : block_classification} {b b' : Block}
    {delta : Int} {ofs : Ptrofs}
    (hmap : inj_of_bc bc b = some (b', delta)) :
    pmatch bc b ofs .Ptop := by
  exact .pmatch_top (inj_of_bc_inv bc hmap).1

theorem vmatch_inj_top {bc : block_classification} {v v' : Val}
    (hinj : Val.inject (inj_of_bc bc) v v') : vmatch bc v Vtop := by
  cases hinj <;> constructor
  exact pmatch_inj_top (by assumption)

theorem mmatch_inj_top {bc : block_classification} {m m' : Mem}
    (hinj : Mem.inject (inj_of_bc bc) m m') : mmatch bc m mtop := by
  have sm : ∀ b, bc b ≠ .BCinvalid → smatch bc m b .Ptop := by
    intro b hvalid
    constructor
    · intro chunk ofs value hload
      obtain ⟨value', _, hvalue⟩ :=
        Mem.load_inject hinj hload (inj_of_bc_valid bc b hvalid)
      exact vmatch_inj_top hvalue
    · intro ofs block ptrOfs quantity index hload
      obtain ⟨bytes', _, hbytes⟩ :=
        Mem.loadbytes_inject hinj hload (inj_of_bc_valid bc b hvalid)
      cases hbytes with
      | cons hhead htail =>
          cases hhead with
          | frag _ _ _ _ hvalue =>
              cases hvalue with
              | inject_ptr _ _ _ _ _ hmap _ => exact pmatch_inj_top hmap
  constructor
  · intro b hstack
    change bmatch bc m b (ablock_init .Ptop)
    exact ablock_init_sound (sm b (by simp [hstack]))
  · intro id ab b hglob hget
    change PTree.get id (PTree.empty ablock) = some ab at hget
    rw [PTree.gempty] at hget
    contradiction
  · intro b hstack hinvalid
    exact sm b hinvalid
  · intro b hinvalid
    exact sm b hinvalid
  · intro b hinvalid
    exact Mem.valid_block_inject_1 (inj_of_bc_valid bc b hinvalid) hinj



/-! ## Abstract-value lattice -/

namespace AVal

abbrev t := aval

def eq (x y : t) : Prop := x = y
def beq (x y : t) : Bool := decide (x = y)
def ge : t → t → Prop := vge
def bot : t := .Vbot
def top : t := Vtop
def lub [CompilerOptions] : t → t → t := vlub

theorem eq_refl (x : t) : eq x x := rfl
theorem eq_sym {x y : t} (h : eq x y) : eq y x := h.symm
theorem eq_trans {x y z : t} (hxy : eq x y) (hyz : eq y z) : eq x z :=
  hxy.trans hyz
theorem beq_correct {x y : t} (h : beq x y = true) : eq x y := by
  simpa [beq, eq] using h
theorem ge_refl {x y : t} (h : eq x y) : ge x y := by
  subst y
  exact vge_refl x
theorem ge_trans {x y z : t} (hxy : ge x y) (hyz : ge y z) : ge x z :=
  vge_trans hxy hyz
theorem ge_bot (x : t) : ge x bot := .vge_bot x
theorem ge_top (x : t) : ge top x := vge_top x
theorem ge_lub_left [CompilerOptions] (x y : t) : ge (lub x y) x :=
  vge_lub_l x y
theorem ge_lub_right [CompilerOptions] (x y : t) : ge (lub x y) y :=
  vge_lub_r x y

instance instSemiLatticeWithTop [CompilerOptions] : SemiLatticeWithTop t where
  eq := eq
  eq_refl := eq_refl
  eq_sym _ _ := eq_sym
  eq_trans _ _ _ := eq_trans
  beq := beq
  beq_correct _ _ := beq_correct
  ge := ge
  ge_refl _ _ := ge_refl
  ge_trans _ _ _ := ge_trans
  bot := bot
  ge_bot := ge_bot
  lub := lub
  ge_lub_left := ge_lub_left
  ge_lub_right := ge_lub_right
  top := top
  ge_top := ge_top

end AVal

/-! ## Abstract register environments -/

abbrev aenv := LPMap aval

namespace AE

abbrev t := aenv

def get [CompilerOptions] (r : reg) (ae : t) : aval := LPMap.get r ae
def set [CompilerOptions] (r : reg) (v : aval) (ae : t) : t :=
  LPMap.set r v ae
def eq [CompilerOptions] (x y : t) : Prop := SemiLattice.eq x y
def beq [CompilerOptions] (x y : t) : Bool := SemiLattice.beq x y
def ge [CompilerOptions] (x y : t) : Prop := SemiLattice.ge x y
def bot [CompilerOptions] : t := SemiLattice.bot
def top [CompilerOptions] : t := SemiLatticeWithTop.top
def lub [CompilerOptions] (x y : t) : t := SemiLattice.lub x y

theorem get_bot [CompilerOptions] (r : reg) : get r bot = AVal.bot :=
  LPMap.get_bot r

theorem get_top [CompilerOptions] (r : reg) : get r top = AVal.top :=
  LPMap.get_top r

theorem gsspec [CompilerOptions] (r : reg) (v : aval) (ae : t) (r' : reg)
    (hae : ae ≠ .Bot) (hv : v ≠ .Vbot) :
    get r' (set r v ae) = if r' = r then v else get r' ae := by
  exact LPMap.gsspec r v ae r' hae hv

theorem eq_refl [CompilerOptions] (x : t) : eq x x :=
  SemiLattice.eq_refl x
theorem eq_sym [CompilerOptions] {x y : t} (h : eq x y) : eq y x :=
  SemiLattice.eq_sym x y h
theorem eq_trans [CompilerOptions] {x y z : t} (hxy : eq x y)
    (hyz : eq y z) : eq x z := SemiLattice.eq_trans x y z hxy hyz
theorem beq_correct [CompilerOptions] {x y : t} (h : beq x y = true) :
    eq x y := SemiLattice.beq_correct x y h
theorem ge_refl [CompilerOptions] {x y : t} (h : eq x y) : ge x y :=
  SemiLattice.ge_refl x y h
theorem ge_trans [CompilerOptions] {x y z : t} (hxy : ge x y)
    (hyz : ge y z) : ge x z := SemiLattice.ge_trans x y z hxy hyz
theorem ge_bot [CompilerOptions] (x : t) : ge x bot := SemiLattice.ge_bot x
theorem ge_top [CompilerOptions] (x : t) : ge top x :=
  SemiLatticeWithTop.ge_top x
theorem ge_lub_left [CompilerOptions] (x y : t) : ge (lub x y) x :=
  SemiLattice.ge_lub_left x y
theorem ge_lub_right [CompilerOptions] (x y : t) : ge (lub x y) y :=
  SemiLattice.ge_lub_right x y

end AE

section MatchEnv

variable [CompilerOptions]

/-- `ValueDomain.ematch`. -/
def ematch (bc : block_classification) (e : RTL.regset) (ae : aenv) : Prop :=
  ∀ r, vmatch bc (Regmap.get r e) (AE.get r ae)

theorem ematch_ge {bc : block_classification} {e : RTL.regset}
    {ae₁ ae₂ : aenv} (hmatch : ematch bc e ae₁) (hge : AE.ge ae₂ ae₁) :
    ematch bc e ae₂ := by
  intro r
  exact vmatch_ge (hge r) (hmatch r)

private theorem ematch_ne_bot {bc : block_classification} {e : RTL.regset}
    {ae : aenv} (hmatch : ematch bc e ae) : ae ≠ .Bot := by
  intro heq
  subst ae
  have h := hmatch Pos.xH
  change vmatch bc _ (.Vbot) at h
  generalize hv : Regmap.get Pos.xH e = v at h
  cases h

omit [CompilerOptions] in
private theorem vmatch_ne_bot {bc : block_classification} {v : Val}
    {av : aval} (hmatch : vmatch bc v av) : av ≠ .Vbot := by
  intro heq
  subst av
  cases hmatch

theorem ematch_update {bc : block_classification} {e : RTL.regset}
    {ae : aenv} {v : Val} {av : aval} {r : reg}
    (henv : ematch bc e ae) (hval : vmatch bc v av) :
    ematch bc (Regmap.set r v e) (AE.set r av ae) := by
  intro r'
  rw [Regmap.gsspec,
    AE.gsspec r av ae r' (ematch_ne_bot henv) (vmatch_ne_bot hval)]
  by_cases heq : r' = r
  · simpa [heq] using hval
  · simpa [heq] using henv r'

/-- `ValueDomain.einit_regs`. -/
def einit_regs : List reg → List Xtype → aenv
  | [], _ => AE.top
  | r :: rs, t :: ts =>
      let av :=
        if parameter_needs_normalization t then
          aval.Ifptr aptr.Nonstack
        else
          of_xtype t aptr.Nonstack
      AE.set r av (einit_regs rs ts)
  | r :: rs, [] => AE.set r (.Ifptr .Nonstack) (einit_regs rs [])

theorem ematch_init {bc : block_classification} (rl : List reg)
    (values : List Val) (types : List Xtype)
    (htypes : Val.has_argtype_list values types)
    (hvalues : ∀ v, v ∈ values → vmatch bc v (.Ifptr .Nonstack)) :
    ematch bc (RTL.init_regs values rl) (einit_regs rl types) := by
  induction rl generalizing values types with
  | nil =>
      intro r
      simp only [RTL.init_regs, einit_regs, Regmap.gi, AE.get_top, AVal.top,
        Vtop]
      exact .vmatch_ifptr_undef .Ptop
  | cons r rs ih =>
      cases values with
      | nil =>
          cases types with
          | nil =>
              have hrec : ematch bc (RTL.init_regs [] rs)
                  (einit_regs rs []) :=
                ih [] [] (.nil) (by simp)
              intro r'
              simp only [RTL.init_regs, einit_regs, Regmap.gi]
              rw [AE.gsspec r (.Ifptr .Nonstack) (einit_regs rs []) r'
                (ematch_ne_bot hrec) (by simp)]
              by_cases heq : r' = r
              · simp only [if_pos heq]
                exact .vmatch_ifptr_undef .Nonstack
              · simp only [if_neg heq]
                cases rs <;> simpa [RTL.init_regs, Regmap.gi] using hrec r'
          | cons t ts => cases htypes
      | cons v vs =>
          cases types with
          | nil => cases htypes
          | cons t ts =>
              cases htypes with
              | cons htype htail =>
                  have hrec : ematch bc (RTL.init_regs vs rs)
                      (einit_regs rs ts) :=
                    ih vs ts htail (by
                      intro w hw
                      exact hvalues w (List.mem_cons_of_mem v hw))
                  have hv : vmatch bc v (of_xtype t .Nonstack) :=
                    of_xtype_arg_sound t .Nonstack htype
                      (hvalues v (List.mem_cons_self))
                  simpa [RTL.init_regs, einit_regs,
                    parameter_needs_normalization] using
                    (ematch_update hrec hv)

/-- `ValueDomain.eforget`. -/
def eforget : List reg → aenv → aenv
  | [], ae => ae
  | r :: rs, ae => eforget rs (AE.set r Vtop ae)

theorem eforget_ge (rl : List reg) (ae : aenv) : AE.ge (eforget rl ae) ae := by
  induction rl generalizing ae with
  | nil => exact AE.ge_refl (AE.eq_refl ae)
  | cons r rs ih =>
      simp only [eforget]
      apply AE.ge_trans (ih (AE.set r Vtop ae))
      intro r'
      cases ae with
      | Bot => exact AVal.ge_bot _
      | Top_except entries =>
          change AVal.ge
            (AE.get r' (AE.set r Vtop (.Top_except entries)))
            (AE.get r' (.Top_except entries))
          rw [AE.gsspec r Vtop (.Top_except entries) r' (by simp)
            (by simp [Vtop])]
          by_cases heq : r' = r
          · simp only [if_pos heq]
            exact AVal.ge_top _
          · simp only [if_neg heq]
            exact AVal.ge_refl rfl

theorem ematch_forget {bc : block_classification} {e : RTL.regset}
    (rl : List reg) {ae : aenv} (hmatch : ematch bc e ae) :
    ematch bc e (eforget rl ae) :=
  ematch_ge hmatch (eforget_ge rl ae)

end MatchEnv

section MatchIncr

variable [CompilerOptions]

theorem ematch_incr {bc₁ bc₂ : block_classification} {e : RTL.regset}
    {ae : aenv} (hmatch : ematch bc₁ e ae) (hincr : bc_incr bc₁ bc₂) :
    ematch bc₂ e ae := by
  intro r
  exact vmatch_incr hincr (hmatch r)

end MatchIncr

/-! ## Product lattice for value analysis -/

namespace VA

inductive t : Type where
  | Bot
  | State (ae : aenv) (am : amem)

variable [CompilerOptions]

def eq : t → t → Prop
  | .Bot, .Bot => True
  | .State ae₁ am₁, .State ae₂ am₂ =>
      AE.eq ae₁ ae₂ ∧
        ∀ bc m, mmatch bc m am₁ ↔ mmatch bc m am₂
  | _, _ => False

def beq : t → t → Bool
  | .Bot, .Bot => true
  | .State ae₁ am₁, .State ae₂ am₂ =>
      AE.beq ae₁ ae₂ && mbeq am₁ am₂
  | _, _ => false

def ge : t → t → Prop
  | _, .Bot => True
  | .Bot, .State _ _ => False
  | .State ae₁ am₁, .State ae₂ am₂ =>
      AE.ge ae₁ ae₂ ∧
        ∀ bc m, mmatch bc m am₂ → mmatch bc m am₁

def bot : t := .Bot

def lub : t → t → t
  | .Bot, y => y
  | x, .Bot => x
  | .State ae₁ am₁, .State ae₂ am₂ =>
      .State (AE.lub ae₁ ae₂) (mlub am₁ am₂)

theorem eq_refl (x : t) : eq x x := by
  cases x with
  | Bot => trivial
  | State ae am => exact ⟨AE.eq_refl ae, fun _ _ => Iff.rfl⟩

theorem eq_sym {x y : t} (h : eq x y) : eq y x := by
  cases x <;> cases y
  · trivial
  · exact h.elim
  · exact h.elim
  · rename_i ae₁ am₁ ae₂ am₂
    exact ⟨AE.eq_sym h.1, fun bc m => (h.2 bc m).symm⟩

theorem eq_trans {x y z : t} (hxy : eq x y) (hyz : eq y z) : eq x z := by
  cases x <;> cases y <;> cases z
  all_goals try trivial
  all_goals try contradiction
  next ae₁ am₁ ae₂ am₂ ae₃ am₃ =>
    exact ⟨AE.eq_trans hxy.1 hyz.1,
      fun bc m => (hxy.2 bc m).trans (hyz.2 bc m)⟩

theorem beq_correct {x y : t} (h : beq x y = true) : eq x y := by
  cases x <;> cases y
  · trivial
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · rename_i ae₁ am₁ ae₂ am₂
    simp only [beq, Bool.and_eq_true] at h
    exact ⟨AE.beq_correct h.1, fun bc m => mbeq_sound h.2 bc m⟩

theorem ge_refl {x y : t} (h : eq x y) : ge x y := by
  cases x <;> cases y
  · trivial
  · exact h.elim
  · trivial
  · rename_i ae₁ am₁ ae₂ am₂
    exact ⟨AE.ge_refl h.1, fun bc m hm => (h.2 bc m).mpr hm⟩

theorem ge_trans {x y z : t} (hxy : ge x y) (hyz : ge y z) : ge x z := by
  cases x <;> cases y <;> cases z
  all_goals try trivial
  all_goals try contradiction
  next ae₁ am₁ ae₂ am₂ ae₃ am₃ =>
    exact ⟨AE.ge_trans hxy.1 hyz.1,
      fun bc m hm => hxy.2 bc m (hyz.2 bc m hm)⟩

theorem ge_bot (x : t) : ge x bot := by
  cases x <;> trivial

theorem ge_lub_left (x y : t) : ge (lub x y) x := by
  cases x with
  | Bot =>
      cases y
      · exact ge_refl (eq_refl .Bot)
      · trivial
  | State ae₁ am₁ =>
      cases y with
      | Bot => exact ge_refl (eq_refl (.State ae₁ am₁))
      | State ae₂ am₂ =>
          exact ⟨AE.ge_lub_left ae₁ ae₂,
            fun _ _ hm => mmatch_lub_l hm⟩

theorem ge_lub_right (x y : t) : ge (lub x y) y := by
  cases x with
  | Bot => exact ge_refl (eq_refl y)
  | State ae₁ am₁ =>
      cases y with
      | Bot => trivial
      | State ae₂ am₂ =>
          exact ⟨AE.ge_lub_right ae₁ ae₂,
            fun _ _ hm => mmatch_lub_r hm⟩

instance instSemiLattice : SemiLattice t where
  eq := eq
  eq_refl := eq_refl
  eq_sym _ _ := eq_sym
  eq_trans _ _ _ := eq_trans
  beq := beq
  beq_correct _ _ := beq_correct
  ge := ge
  ge_refl _ _ := ge_refl
  ge_trans _ _ _ := ge_trans
  bot := bot
  ge_bot := ge_bot
  lub := lub
  ge_lub_left := ge_lub_left
  ge_lub_right := ge_lub_right

end VA

end ValueDomain
end LCC
