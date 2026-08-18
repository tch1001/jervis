/-
  LCC — Lean C Compiler
  Port of CompCert `backend/CSEdomain.v`.

  The global-environment invariant is shared with `ValueDomain`.
-/

import LCC.Backend.ValueDomain

namespace LCC
namespace CSEdomain

open ValueDomain

/-! ## Equations over value numbers -/

/-- `CSEdomain.valnum`. -/
abbrev valnum := Pos

/-- `CSEdomain.rhs`. -/
inductive rhs : Type where
  | Op (op : Operation) (vl : List valnum)
  | Load (chunk : MemoryChunk) (addr : Addressing) (vl : List valnum)
      (p : aptr)
  | Builtin (bf : builtin_function) (args : List (BuiltinArg valnum))

/-- `CSEdomain.equation`. -/
inductive equation : Type where
  | Eq (v : valnum) (strict : Bool) (r : rhs)

/-- `CSEdomain.eq_valnum`. -/
def eq_valnum (x y : valnum) : Decidable (x = y) := inferInstance

/-- `CSEdomain.eq_list_valnum`. -/
def eq_list_valnum (x y : List valnum) : Decidable (x = y) := inferInstance

/-- Equality of right-hand sides, ignoring the abstract regions attached to
    load equations.  This is `CSEdomain.rhs_compat`. -/
inductive rhs_compat : rhs → rhs → Prop where
  | rhs_compat_op (op vl) : rhs_compat (.Op op vl) (.Op op vl)
  | rhs_compat_load (chunk addr vl p₁ p₂) :
      rhs_compat (.Load chunk addr vl p₁) (.Load chunk addr vl p₂)
  | rhs_compat_builtin (bf args) :
      rhs_compat (.Builtin bf args) (.Builtin bf args)

/-- `CSEdomain.rhs_compat_sym`. -/
theorem rhs_compat_sym {rh₁ rh₂ : rhs} (h : rhs_compat rh₁ rh₂) :
    rhs_compat rh₂ rh₁ := by
  cases h <;> constructor

/-- `CSEdomain.compat_rhs`. -/
def compat_rhs : rhs → rhs → Bool
  | .Op op₁ vl₁, .Op op₂ vl₂ =>
      decide (op₁ = op₂) && decide (vl₁ = vl₂)
  | .Load chunk₁ addr₁ vl₁ _, .Load chunk₂ addr₂ vl₂ _ =>
      decide (chunk₁ = chunk₂) && decide (addr₁ = addr₂) &&
        decide (vl₁ = vl₂)
  | .Builtin bf₁ args₁, .Builtin bf₂ args₂ =>
      decide (bf₁ = bf₂) && decide (args₁ = args₂)
  | _, _ => false

/-- `CSEdomain.compat_rhs_sound`. -/
theorem compat_rhs_sound {r₁ r₂ : rhs} (h : compat_rhs r₁ r₂ = true) :
    rhs_compat r₁ r₂ := by
  cases r₁ <;> cases r₂ <;> simp only [compat_rhs, Bool.false_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at h
  · obtain ⟨rfl, rfl⟩ := h
    constructor
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    constructor
  · obtain ⟨rfl, rfl⟩ := h
    constructor

/-! ## Numberings and well-formedness -/

/-- `CSEdomain.numbering`. -/
structure numbering : Type where
  num_next : valnum
  num_eqs : List equation
  num_reg : PTree.t valnum
  num_val : PMap.t (List reg)

/-- `CSEdomain.empty_numbering`. -/
def empty_numbering : numbering where
  num_next := .xH
  num_eqs := []
  num_reg := PTree.empty valnum
  num_val := PMap.init []

/-- `CSEdomain.valnums_rhs`. -/
def valnums_rhs : rhs → List valnum
  | .Op _ vl => vl
  | .Load _ _ vl _ => vl
  | .Builtin _ args => params_of_builtin_args args

/-- `CSEdomain.wf_rhs`. -/
def wf_rhs (next : valnum) (r : rhs) : Prop :=
  ∀ v, v ∈ valnums_rhs r → Pos.lt v next

/-- `CSEdomain.wf_equation`. -/
def wf_equation (next : valnum) : equation → Prop
  | .Eq l _ r => Pos.lt l next ∧ wf_rhs next r

/-- `CSEdomain.wf_numbering`. -/
structure wf_numbering (n : numbering) : Prop where
  wf_num_eqs : ∀ e, e ∈ n.num_eqs → wf_equation n.num_next e
  wf_num_reg : ∀ r v, PTree.get r n.num_reg = some v → Pos.lt v n.num_next
  wf_num_val : ∀ r v, r ∈ PMap.get v n.num_val →
    PTree.get r n.num_reg = some v

/-! ## Concrete satisfaction -/

/-- `CSEdomain.valuation`. -/
abbrev valuation := valnum → Val

/-- `CSEdomain.rhs_eval_to`. -/
inductive rhs_eval_to (valu : valuation) (ge : RTL.genv) (sp : Val) (m : Mem) :
    rhs → Val → Prop where
  | op_eval_to (op vl v)
      (heval : eval_operation ge sp op (vl.map valu) m = some v) :
      rhs_eval_to valu ge sp m (.Op op vl) v
  | load_eval_to (chunk addr vl a v p)
      (haddr : eval_addressing ge sp addr (vl.map valu) = some a)
      (hload : Mem.loadv chunk m a = some v) :
      rhs_eval_to valu ge sp m (.Load chunk addr vl p) v
  | builtin_eval_to (bf args vargs v)
      (hargs : EvalBuiltinArgs (Genv.to_senv ge) valu sp m args vargs)
      (hsem : builtin_function_sem bf vargs = some v) :
      rhs_eval_to valu ge sp m (.Builtin bf args) v

/-- `CSEdomain.rhs_eval_to_compat`. -/
theorem rhs_eval_to_compat {valu : valuation} {ge : RTL.genv} {sp : Val}
    {m : Mem} {rh rh' : rhs} {v : Val}
    (heval : rhs_eval_to valu ge sp m rh v) (hcompat : rhs_compat rh rh') :
    rhs_eval_to valu ge sp m rh' v := by
  cases hcompat with
  | rhs_compat_op =>
      cases heval with
      | op_eval_to _ _ _ h => exact .op_eval_to _ _ _ h
  | rhs_compat_load =>
      cases heval with
      | load_eval_to _ _ _ _ _ _ ha hl => exact .load_eval_to _ _ _ _ _ _ ha hl
  | rhs_compat_builtin =>
      cases heval with
      | builtin_eval_to _ _ _ _ ha hs => exact .builtin_eval_to _ _ _ _ ha hs

/-- Shared `ValueDomain.genv_match`, re-exported at the source module's
    unqualified use site. -/
abbrev genv_match := ValueDomain.genv_match

/-- `CSEdomain.rhs_valid`. -/
inductive rhs_valid (valu : valuation) (ge : RTL.genv) : Val → rhs → Prop where
  | op_valid (sp op vl) : rhs_valid valu ge sp (.Op op vl)
  | load_valid (sp chunk addr vl p b ofs bc)
      (haddr : eval_addressing ge (.Vptr sp POfs.zero) addr (vl.map valu) =
        some (.Vptr b ofs))
      (hmatch : pmatch bc b ofs p)
      (hgenv : genv_match bc ge)
      (hstack : bc sp = .BCstack) :
      rhs_valid valu ge (.Vptr sp POfs.zero) (.Load chunk addr vl p)
  | builtin_valid (sp bf args) : rhs_valid valu ge sp (.Builtin bf args)

/-- `CSEdomain.equation_holds`. -/
inductive equation_holds (valu : valuation) (ge : RTL.genv) (sp : Val)
    (m : Mem) : equation → Prop where
  | eq_holds_strict (l r)
      (heval : rhs_eval_to valu ge sp m r (valu l))
      (hvalid : rhs_valid valu ge sp r) :
      equation_holds valu ge sp m (.Eq l true r)
  | eq_holds_lessdef (l r v)
      (heval : rhs_eval_to valu ge sp m r v)
      (hlessdef : Val.lessdef v (valu l))
      (hvalid : rhs_valid valu ge sp r) :
      equation_holds valu ge sp m (.Eq l false r)

/-- `CSEdomain.numbering_holds`. -/
structure numbering_holds (valu : valuation) (ge : RTL.genv) (sp : Val)
    (rs : RTL.regset) (m : Mem) (n : numbering) : Prop where
  num_holds_wf : wf_numbering n
  num_holds_eq : ∀ eq, eq ∈ n.num_eqs → equation_holds valu ge sp m eq
  num_holds_reg : ∀ r v, PTree.get r n.num_reg = some v → rs # r = valu v

/-- `CSEdomain.empty_numbering_holds`. -/
theorem empty_numbering_holds (valu : valuation) (ge : RTL.genv) (sp : Val)
    (rs : RTL.regset) (m : Mem) :
    numbering_holds valu ge sp rs m empty_numbering := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro e h
      cases h
    · intro r v h
      simp only [empty_numbering, PTree.gempty] at h
      cases h
    · intro r v h
      simp only [empty_numbering, PMap.gi, List.not_mem_nil] at h
  · intro eq h
    cases h
  · intro r v h
    simp only [empty_numbering, PTree.gempty] at h
    cases h

/-! ## Comparison simplification -/

/-- `CSEdomain.combine_comparison`. -/
def combine_comparison (c : Comparison) (x y : valnum) : Option Bool :=
  if x = y then
    some (match c with
      | .Ceq | .Cle | .Cge => true
      | .Cne | .Clt | .Cgt => false)
  else none

/-- `CSEdomain.combine_comparison_cmp_sound`. -/
theorem combine_comparison_cmp_sound (valu : valnum → Val)
    (c : Comparison) (x y : valnum) (res res' : Bool)
    (hcombine : combine_comparison c x y = some res')
    (hcmp : Val.cmp_bool c (valu x) (valu y) = some res) :
    res = res' := by
  unfold combine_comparison at hcombine
  split at hcombine
  · rename_i hxy
    subst y
    cases c <;> cases hv : valu x <;>
      simp_all [Val.cmp_bool, I32.cmp, I32.eq, I32.lt,
        BitVec.slt_eq_decide]
  · simp_all

/-- `CSEdomain.combine_comparison_cmpu_sound`. -/
theorem combine_comparison_cmpu_sound (valu : valnum → Val) (m : Mem)
    (c : Comparison) (x y : valnum) (res res' : Bool)
    (hcombine : combine_comparison c x y = some res')
    (hcmp : Val.cmpu_bool (Mem.valid_pointer m) c (valu x) (valu y) =
      some res) :
    res = res' := by
  unfold combine_comparison at hcombine
  split at hcombine
  · rename_i hxy
    subst y
    cases c <;> cases hv : valu x <;>
      simp_all [Val.cmpu_bool, Archi.ptr64, I32.cmpu, I32.eq, I32.ltu,
        BitVec.ult_eq_decide]
  · simp_all

/-- `CSEdomain.combine_comparison_cmpl_sound`. -/
theorem combine_comparison_cmpl_sound (valu : valnum → Val)
    (c : Comparison) (x y : valnum) (res res' : Bool)
    (hcombine : combine_comparison c x y = some res')
    (hcmp : Val.cmpl_bool c (valu x) (valu y) = some res) :
    res = res' := by
  unfold combine_comparison at hcombine
  split at hcombine
  · rename_i hxy
    subst y
    cases c <;> cases hv : valu x <;>
      simp_all [Val.cmpl_bool, I64.cmp, I64.eq, I64.lt,
        BitVec.slt_eq_decide]
  · simp_all

/-- `CSEdomain.combine_comparison_cmplu_sound`. -/
theorem combine_comparison_cmplu_sound (valu : valnum → Val) (m : Mem)
    (c : Comparison) (x y : valnum) (res res' : Bool)
    (hcombine : combine_comparison c x y = some res')
    (hcmp : Val.cmplu_bool (Mem.valid_pointer m) c (valu x) (valu y) =
      some res) :
    res = res' := by
  unfold combine_comparison at hcombine
  split at hcombine
  · rename_i hxy
    subst y
    cases hv : valu x with
    | Vlong n =>
        cases c <;>
          simp_all [Val.cmplu_bool, I64.cmpu, I64.eq, I64.ltu,
            BitVec.ult_eq_decide]
    | Vptr b ofs =>
        rw [hv] at hcmp
        simp [Val.cmplu_bool, Archi.ptr64] at hcmp
        obtain ⟨_, hcmp⟩ := hcmp
        cases c <;>
          simp_all [POfs.cmpu, I64.cmpu, I64.eq, I64.ltu,
            BitVec.ult_eq_decide]
    | Vundef | Vint _ | Vfloat _ | Vsingle _ =>
        rw [hv] at hcmp
        simp [Val.cmplu_bool] at hcmp
  · simp_all

end CSEdomain
end LCC
