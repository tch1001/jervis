/-
  LCC — Lean C Compiler
  Port of CompCert `x86/NeedOp.v`.

  Neededness analysis for x86-64 operators.
-/
import LCC.Backend.NeedDomain

namespace LCC
namespace NeedOp

open NeedDomain

/-- A singleton need list. -/
def op1 (nv : nval) : List nval := [nv]

/-- A two-element need list with equal needs. -/
def op2 (nv : nval) : List nval := [nv, nv]

/-- `NeedOp.needs_of_condition`. -/
def needs_of_condition : Condition → List nval
  | .Cmaskzero n | .Cmasknotzero n => op1 (maskzero n)
  | _ => []

/-- `NeedOp.needs_of_addressing`. -/
def needs_of_addressing : Addressing → nval → List nval
  | .Aindexed _, nv => op1 (modarith nv)
  | .Aindexed2 _, nv => op2 (modarith nv)
  | .Ascaled _ _, nv => op1 (modarith (modarith nv))
  | .Aindexed2scaled _ _, nv => op2 (modarith nv)
  | .Aglobal _ _, _ => []
  | .Abased _ _, nv => op1 (modarith nv)
  | .Abasedscaled _ _ _, nv => op1 (modarith (modarith nv))
  | .Ainstack _, _ => []

/-- `NeedOp.needs_of_operation`. -/
def needs_of_operation : Operation → nval → List nval
  | .Omove, nv => op1 nv
  | .Ointconst _, _ => []
  | .Olongconst _, _ => []
  | .Ofloatconst _, _ => []
  | .Osingleconst _, _ => []
  | .Oindirectsymbol _, _ => []
  | .Ocast8signed, nv => op1 (sign_ext 8 nv)
  | .Ocast8unsigned, nv => op1 (zero_ext 8 nv)
  | .Ocast16signed, nv => op1 (sign_ext 16 nv)
  | .Ocast16unsigned, nv => op1 (zero_ext 16 nv)
  | .Oneg, nv => op1 (modarith nv)
  | .Osub, nv => op2 (NeedDomain.default nv)
  | .Omul, nv => op2 (modarith nv)
  | .Omulimm _, nv => op1 (modarith nv)
  | .Omulhs, nv | .Omulhu, nv | .Odiv, nv | .Odivu, nv
  | .Omod, nv | .Omodu, nv => op2 (NeedDomain.default nv)
  | .Oand, nv => op2 (bitwise nv)
  | .Oandimm n, nv => op1 (andimm nv n)
  | .Oor, nv => op2 (bitwise nv)
  | .Oorimm n, nv => op1 (orimm nv n)
  | .Oxor, nv => op2 (bitwise nv)
  | .Oxorimm _, nv => op1 (bitwise nv)
  | .Onot, nv => op1 (bitwise nv)
  | .Oshl, nv => op2 (NeedDomain.default nv)
  | .Oshlimm n, nv => op1 (shlimm nv n)
  | .Oshr, nv => op2 (NeedDomain.default nv)
  | .Oshrimm n, nv => op1 (shrimm nv n)
  | .Oshrximm _, nv => op1 (NeedDomain.default nv)
  | .Oshru, nv => op2 (NeedDomain.default nv)
  | .Oshruimm n, nv => op1 (shruimm nv n)
  | .Ororimm n, nv => op1 (ror nv n)
  | .Oshldimm _, nv => op1 (NeedDomain.default nv)
  | .Olea addr, nv => needs_of_addressing addr nv
  | .Omakelong, nv => [makelong_hi nv, makelong_lo nv]
  | .Olowlong, nv => op1 (loword nv)
  | .Ohighlong, nv => op1 (hiword nv)
  | .Ocast32signed, nv => op1 (longofint nv)
  | .Ocast32unsigned, nv => op1 (longofintu nv)
  | .Onegl, nv => op1 (modarith nv)
  | .Oaddlimm _, nv => op1 (modarith nv)
  | .Osubl, nv => op2 (NeedDomain.default nv)
  | .Omull, nv => op2 (modarith nv)
  | .Omullimm _, nv => op1 (modarith nv)
  | .Omullhs, nv | .Omullhu, nv | .Odivl, nv | .Odivlu, nv
  | .Omodl, nv | .Omodlu, nv => op2 (NeedDomain.default nv)
  | .Oandl, nv => op2 (bitwise nv)
  | .Oandlimm n, nv => op1 (andlimm nv n)
  | .Oorl, nv => op2 (bitwise nv)
  | .Oorlimm n, nv => op1 (orlimm nv n)
  | .Oxorl, nv => op2 (bitwise nv)
  | .Oxorlimm _, nv => op1 (bitwise nv)
  | .Onotl, nv => op1 (bitwise nv)
  | .Oshll, nv => op2 (NeedDomain.default nv)
  | .Oshllimm n, nv => op1 (shllimm nv n)
  | .Oshrl, nv => op2 (NeedDomain.default nv)
  | .Oshrlimm n, nv => op1 (shrlimm nv n)
  | .Oshrxlimm _, nv => op1 (NeedDomain.default nv)
  | .Oshrlu, nv => op2 (NeedDomain.default nv)
  | .Oshrluimm n, nv => op1 (shrluimm nv n)
  | .Ororlimm n, nv => op1 (rorl nv n)
  | .Oleal addr, nv => needs_of_addressing addr nv
  | .Onegf, nv | .Oabsf, nv => op1 (NeedDomain.default nv)
  | .Oaddf, nv | .Osubf, nv | .Omulf, nv | .Odivf, nv
  | .Omaxf, nv | .Ominf, nv => op2 (NeedDomain.default nv)
  | .Onegfs, nv | .Oabsfs, nv => op1 (NeedDomain.default nv)
  | .Oaddfs, nv | .Osubfs, nv | .Omulfs, nv | .Odivfs, nv =>
      op2 (NeedDomain.default nv)
  | .Osingleoffloat, nv | .Ofloatofsingle, nv => op1 (NeedDomain.default nv)
  | .Ointoffloat, nv | .Ofloatofint, nv | .Ointofsingle, nv
  | .Osingleofint, nv => op1 (NeedDomain.default nv)
  | .Olongoffloat, nv | .Ofloatoflong, nv | .Olongofsingle, nv
  | .Osingleoflong, nv => op1 (NeedDomain.default nv)
  | .Ocmp c, _ => needs_of_condition c
  | .Osel c _, nv => nv :: nv :: needs_of_condition c

/-- `NeedOp.operation_is_redundant`. -/
def operation_is_redundant : Operation → nval → Bool
  | .Ocast8signed, nv => sign_ext_redundant 8 nv
  | .Ocast8unsigned, nv => zero_ext_redundant 8 nv
  | .Ocast16signed, nv => sign_ext_redundant 16 nv
  | .Ocast16unsigned, nv => zero_ext_redundant 16 nv
  | .Oandimm n, nv => andimm_redundant nv n
  | .Oorimm n, nv => orimm_redundant nv n
  | .Oandlimm n, nv => andlimm_redundant nv n
  | .Oorlimm n, nv => orlimm_redundant nv n
  | _, _ => false

private theorem vagree_list_one_inv {v : Val} {args' : List Val} {nv : nval}
    (h : vagree_list [v] args' [nv]) :
    ∃ w, args' = [w] ∧ vagree v w nv := by
  cases h with
  | cons hhead htail =>
      cases htail
      exact ⟨_, rfl, hhead⟩

private theorem vagree_list_two_inv {v₁ v₂ : Val} {args' : List Val}
    {nv₁ nv₂ : nval} (h : vagree_list [v₁, v₂] args' [nv₁, nv₂]) :
    ∃ w₁ w₂, args' = [w₁, w₂] ∧ vagree v₁ w₁ nv₁ ∧
      vagree v₂ w₂ nv₂ := by
  cases h with
  | cons hhead₁ htail₁ =>
      cases htail₁ with
      | cons hhead₂ htail₂ =>
          cases htail₂
          exact ⟨_, _, rfl, hhead₁, hhead₂⟩

private theorem vagree_list_two_prefix_inv {v₁ v₂ : Val}
    {args args' : List Val} {nv₁ nv₂ : nval} {needs : List nval}
    (h : vagree_list (v₁ :: v₂ :: args) args' (nv₁ :: nv₂ :: needs)) :
    ∃ w₁ w₂ args'', args' = w₁ :: w₂ :: args'' ∧
      vagree v₁ w₁ nv₁ ∧ vagree v₂ w₂ nv₂ ∧
      vagree_list args args'' needs := by
  cases h with
  | cons hhead₁ htail₁ =>
      cases htail₁ with
      | cons hhead₂ htail₂ =>
          exact ⟨_, _, _, rfl, hhead₁, hhead₂, htail₂⟩

private def eval_unary_total (f : Val → Val) : List Val → Option Val
  | [v] => some (f v)
  | _ => none

private def eval_binary_total (f : Val → Val → Val) : List Val → Option Val
  | [v₁, v₂] => some (f v₁ v₂)
  | _ => none

local macro "solve_total_eval" : tactic =>
  `(tactic|
    (intro xs _
     cases xs with
     | nil => rfl
     | cons _ tail =>
         cases tail with
         | nil => rfl
         | cons _ tail => cases tail <;> rfl))

private theorem eval_unary_total_sound (f : Val → Val)
    (need nv : nval) (args args' : List Val) (v : Val)
    (heval : eval_unary_total f args = some v)
    (hargs : vagree_list args args' [need])
    (hsound : ∀ v w, vagree v w need → vagree (f v) (f w) nv) :
    ∃ v', eval_unary_total f args' = some v' ∧ vagree v v' nv := by
  cases args with
  | nil => simp [eval_unary_total] at heval
  | cons a tail =>
      cases tail with
      | nil =>
          obtain ⟨a', rfl, ha⟩ := vagree_list_one_inv hargs
          have hv : f a = v := Option.some.inj heval
          subst v
          exact ⟨f a', rfl, hsound a a' ha⟩
      | cons _ _ => simp [eval_unary_total] at heval

private theorem eval_binary_total_sound (f : Val → Val → Val)
    (need₁ need₂ nv : nval) (args args' : List Val) (v : Val)
    (heval : eval_binary_total f args = some v)
    (hargs : vagree_list args args' [need₁, need₂])
    (hsound : ∀ v₁ w₁ v₂ w₂, vagree v₁ w₁ need₁ →
      vagree v₂ w₂ need₂ → vagree (f v₁ v₂) (f w₁ w₂) nv) :
    ∃ v', eval_binary_total f args' = some v' ∧ vagree v v' nv := by
  cases args with
  | nil => simp [eval_binary_total] at heval
  | cons a₁ tail =>
      cases tail with
      | nil => simp [eval_binary_total] at heval
      | cons a₂ tail =>
          cases tail with
          | nil =>
              obtain ⟨a₁', a₂', rfl, ha₁, ha₂⟩ := vagree_list_two_inv hargs
              have hv : f a₁ a₂ = v := Option.some.inj heval
              subst v
              exact ⟨f a₁' a₂', rfl, hsound a₁ a₁' a₂ a₂' ha₁ ha₂⟩
          | cons _ _ => simp [eval_binary_total] at heval

private theorem unary_operation_sound (ge : RTL.genv) (stack : Val)
    (m m' : Mem) (op : Operation) (f : Val → Val) (need nv : nval)
    (args args' : List Val) (v : Val)
    (hop : ∀ xs mem, eval_operation ge stack op xs mem = eval_unary_total f xs)
    (heval : eval_operation ge stack op args m = some v)
    (hargs : vagree_list args args' [need])
    (hsound : ∀ v w, vagree v w need → vagree (f v) (f w) nv) :
    ∃ v', eval_operation ge stack op args' m' = some v' ∧ vagree v v' nv := by
  rw [hop args m] at heval
  rw [hop args' m']
  exact eval_unary_total_sound f need nv args args' v heval hargs hsound

private theorem binary_operation_sound (ge : RTL.genv) (stack : Val)
    (m m' : Mem) (op : Operation) (f : Val → Val → Val)
    (need₁ need₂ nv : nval) (args args' : List Val) (v : Val)
    (hop : ∀ xs mem, eval_operation ge stack op xs mem = eval_binary_total f xs)
    (heval : eval_operation ge stack op args m = some v)
    (hargs : vagree_list args args' [need₁, need₂])
    (hsound : ∀ v₁ w₁ v₂ w₂, vagree v₁ w₁ need₁ →
      vagree v₂ w₂ need₂ → vagree (f v₁ v₂) (f w₁ w₂) nv) :
    ∃ v', eval_operation ge stack op args' m' = some v' ∧ vagree v v' nv := by
  rw [hop args m] at heval
  rw [hop args' m']
  exact eval_binary_total_sound f need₁ need₂ nv args args' v heval hargs hsound

private theorem unary_operation_redundant_sound (ge : RTL.genv) (stack : Val)
    (m : Mem) (op : Operation) (f : Val → Val) (need nv : nval)
    (arg arg' : Val) (args args' : List Val) (v : Val)
    (hop : ∀ xs mem, eval_operation ge stack op xs mem = eval_unary_total f xs)
    (heval : eval_operation ge stack op (arg :: args) m = some v)
    (hargs : vagree_list (arg :: args) (arg' :: args') [need])
    (hsound : vagree arg arg' need → vagree (f arg) arg' nv) :
    vagree v arg' nv := by
  cases hargs with
  | cons hhead _ =>
      rw [hop (arg :: args) m] at heval
      cases args with
      | nil =>
          have hv : f arg = v := Option.some.inj heval
          subst v
          exact hsound hhead
      | cons _ _ => simp [eval_unary_total] at heval

section Soundness

variable (ge : RTL.genv) (sp : Block) (m m' : Mem)
variable (perm : ∀ b ofs k p, Mem.perm m b ofs k p → Mem.perm m' b ofs k p)

include perm

/-- `NeedOp.needs_of_condition_sound`. -/
theorem needs_of_condition_sound (cond : Condition) (args : List Val) (b : Bool)
    (args' : List Val) (heval : eval_condition cond args m = some b)
    (hargs : vagree_list args args' (needs_of_condition cond)) :
    eval_condition cond args' m' = some b := by
  cases cond with
  | Cmaskzero n =>
      cases args with
      | nil => simp [eval_condition] at heval
      | cons v tail =>
          cases tail with
          | nil =>
              obtain ⟨w, rfl, hw⟩ := vagree_list_one_inv hargs
              exact maskzero_sound hw heval
          | cons v₂ tail =>
              cases tail <;> simp [eval_condition] at heval
  | Cmasknotzero n =>
      cases args with
      | nil => simp [eval_condition] at heval
      | cons v tail =>
          cases tail with
          | nil =>
              obtain ⟨w, rfl, hw⟩ := vagree_list_one_inv hargs
              cases hv : Val.maskzero_bool v n with
              | none => simp [eval_condition, hv] at heval
              | some c =>
                  have hw' := maskzero_sound hw hv
                  simpa [eval_condition, hv, hw'] using heval
          | cons v₂ tail =>
              cases tail <;> simp [eval_condition] at heval
  | Ccomp _ | Ccompu _ | Ccompimm _ _ | Ccompuimm _ _
  | Ccompl _ | Ccomplu _ | Ccomplimm _ _ | Ccompluimm _ _
  | Ccompf _ | Cnotcompf _ | Ccompfs _ | Cnotcompfs _ =>
      exact default_needs_of_condition_sound m m' perm heval hargs

omit perm in
private theorem vagree_modarith_idem {v w : Val} {nv : nval}
    (h : vagree v w (modarith nv)) :
    vagree v w (modarith (modarith nv)) := by
  simpa only [modarith_idem] using h

omit perm in
/-- `NeedOp.needs_of_addressing_32_sound`. -/
theorem needs_of_addressing_32_sound (sp₀ : Block) (addr : Addressing)
    (args : List Val) (v : Val) (nv : nval) (args' : List Val)
    (heval : eval_addressing32 ge (.Vptr sp₀ POfs.zero) addr args = some v)
    (hargs : vagree_list args args' (needs_of_addressing addr nv)) :
    ∃ v', eval_addressing32 ge (.Vptr sp₀ POfs.zero) addr args' = some v' ∧
      vagree v v' nv := by
  cases addr with
  | Aindexed ofs =>
      cases args with
      | nil => simp [eval_addressing32] at heval
      | cons v₁ tail =>
          cases tail with
          | nil =>
              obtain ⟨w₁, rfl, h₁⟩ := vagree_list_one_inv hargs
              have hv : Val.add v₁ (.Vint (I32.repr ofs)) = v :=
                Option.some.inj heval
              subst v
              exact ⟨_, rfl, add_sound h₁ (vagree_same _ _)⟩
          | cons _ tail =>
              cases tail <;> simp [eval_addressing32] at heval
  | Aindexed2 ofs =>
      cases args with
      | nil => simp [eval_addressing32] at heval
      | cons v₁ tail =>
          cases tail with
          | nil => simp [eval_addressing32] at heval
          | cons v₂ tail =>
              cases tail with
              | nil =>
                  obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ :=
                    vagree_list_two_inv hargs
                  have hv : Val.add (Val.add v₁ v₂) (.Vint (I32.repr ofs)) = v :=
                    Option.some.inj heval
                  subst v
                  have hi : vagree (Val.add v₁ v₂) (Val.add w₁ w₂)
                      (modarith nv) :=
                    add_sound (vagree_modarith_idem h₁)
                      (vagree_modarith_idem h₂)
                  exact ⟨_, rfl, add_sound hi (vagree_same _ _)⟩
              | cons _ _ => simp [eval_addressing32] at heval
  | Ascaled sc ofs =>
      cases args with
      | nil => simp [eval_addressing32] at heval
      | cons v₁ tail =>
          cases tail with
          | nil =>
              obtain ⟨w₁, rfl, h₁⟩ := vagree_list_one_inv hargs
              have hv : Val.add (Val.mul v₁ (.Vint (I32.repr sc)))
                  (.Vint (I32.repr ofs)) = v := Option.some.inj heval
              subst v
              have hm : vagree (Val.mul v₁ (.Vint (I32.repr sc)))
                  (Val.mul w₁ (.Vint (I32.repr sc))) (modarith nv) :=
                mul_sound h₁ (vagree_same _ _)
              exact ⟨_, rfl, add_sound hm (vagree_same _ _)⟩
          | cons _ tail =>
              cases tail <;> simp [eval_addressing32] at heval
  | Aindexed2scaled sc ofs =>
      cases args with
      | nil => simp [eval_addressing32] at heval
      | cons v₁ tail =>
          cases tail with
          | nil => simp [eval_addressing32] at heval
          | cons v₂ tail =>
              cases tail with
              | nil =>
                  obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ :=
                    vagree_list_two_inv hargs
                  have hv : Val.add v₁
                      (Val.add (Val.mul v₂ (.Vint (I32.repr sc)))
                        (.Vint (I32.repr ofs))) = v := Option.some.inj heval
                  subst v
                  have h₂''' : vagree v₂ w₂
                      (modarith (modarith (modarith nv))) := by
                    simpa only [modarith_idem] using h₂
                  have hm : vagree (Val.mul v₂ (.Vint (I32.repr sc)))
                      (Val.mul w₂ (.Vint (I32.repr sc)))
                      (modarith (modarith nv)) :=
                    mul_sound h₂''' (vagree_same _ _)
                  have hi : vagree
                      (Val.add (Val.mul v₂ (.Vint (I32.repr sc)))
                        (.Vint (I32.repr ofs)))
                      (Val.add (Val.mul w₂ (.Vint (I32.repr sc)))
                        (.Vint (I32.repr ofs))) (modarith nv) :=
                    add_sound hm (vagree_same _ _)
                  exact ⟨_, rfl, add_sound h₁ hi⟩
              | cons _ _ => simp [eval_addressing32] at heval
  | Aglobal _ _ | Abased _ _ | Abasedscaled _ _ _ | Ainstack _ =>
      cases args with
      | nil => simp [eval_addressing32, Archi.ptr64] at heval
      | cons _ tail =>
          cases tail with
          | nil => simp [eval_addressing32, Archi.ptr64] at heval
          | cons _ _ => simp [eval_addressing32] at heval

omit perm in
/-- `NeedOp.needs_of_addressing_64_sound`. -/
theorem needs_of_addressing_64_sound (sp₀ : Block) (addr : Addressing)
    (args : List Val) (v : Val) (nv : nval) (args' : List Val)
    (heval : eval_addressing64 ge (.Vptr sp₀ POfs.zero) addr args = some v)
    (hargs : vagree_list args args' (needs_of_addressing addr nv)) :
    ∃ v', eval_addressing64 ge (.Vptr sp₀ POfs.zero) addr args' = some v' ∧
      vagree v v' nv := by
  cases addr with
  | Aindexed ofs =>
      cases args with
      | nil => simp [eval_addressing64] at heval
      | cons v₁ tail =>
          cases tail with
          | nil =>
              obtain ⟨w₁, rfl, h₁⟩ := vagree_list_one_inv hargs
              have hv : Val.addl v₁ (.Vlong (I64.repr ofs)) = v :=
                Option.some.inj heval
              subst v
              exact ⟨_, rfl, addl_sound h₁ (vagree_same _ _)⟩
          | cons _ tail =>
              cases tail <;> simp [eval_addressing64] at heval
  | Aindexed2 ofs =>
      cases args with
      | nil => simp [eval_addressing64] at heval
      | cons v₁ tail =>
          cases tail with
          | nil => simp [eval_addressing64] at heval
          | cons v₂ tail =>
              cases tail with
              | nil =>
                  obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ :=
                    vagree_list_two_inv hargs
                  have hv : Val.addl (Val.addl v₁ v₂) (.Vlong (I64.repr ofs)) = v :=
                    Option.some.inj heval
                  subst v
                  have hi : vagree (Val.addl v₁ v₂) (Val.addl w₁ w₂)
                      (modarith nv) :=
                    addl_sound (vagree_modarith_idem h₁)
                      (vagree_modarith_idem h₂)
                  exact ⟨_, rfl, addl_sound hi (vagree_same _ _)⟩
              | cons _ _ => simp [eval_addressing64] at heval
  | Ascaled sc ofs =>
      cases args with
      | nil => simp [eval_addressing64] at heval
      | cons v₁ tail =>
          cases tail with
          | nil =>
              obtain ⟨w₁, rfl, h₁⟩ := vagree_list_one_inv hargs
              have hv : Val.addl (Val.mull v₁ (.Vlong (I64.repr sc)))
                  (.Vlong (I64.repr ofs)) = v := Option.some.inj heval
              subst v
              have hm : vagree (Val.mull v₁ (.Vlong (I64.repr sc)))
                  (Val.mull w₁ (.Vlong (I64.repr sc))) (modarith nv) :=
                mull_sound h₁ (vagree_same _ _)
              exact ⟨_, rfl, addl_sound hm (vagree_same _ _)⟩
          | cons _ tail =>
              cases tail <;> simp [eval_addressing64] at heval
  | Aindexed2scaled sc ofs =>
      cases args with
      | nil => simp [eval_addressing64] at heval
      | cons v₁ tail =>
          cases tail with
          | nil => simp [eval_addressing64] at heval
          | cons v₂ tail =>
              cases tail with
              | nil =>
                  obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ :=
                    vagree_list_two_inv hargs
                  have hv : Val.addl v₁
                      (Val.addl (Val.mull v₂ (.Vlong (I64.repr sc)))
                        (.Vlong (I64.repr ofs))) = v := Option.some.inj heval
                  subst v
                  have h₂''' : vagree v₂ w₂
                      (modarith (modarith (modarith nv))) := by
                    simpa only [modarith_idem] using h₂
                  have hm : vagree (Val.mull v₂ (.Vlong (I64.repr sc)))
                      (Val.mull w₂ (.Vlong (I64.repr sc)))
                      (modarith (modarith nv)) :=
                    mull_sound h₂''' (vagree_same _ _)
                  have hi : vagree
                      (Val.addl (Val.mull v₂ (.Vlong (I64.repr sc)))
                        (.Vlong (I64.repr ofs)))
                      (Val.addl (Val.mull w₂ (.Vlong (I64.repr sc)))
                        (.Vlong (I64.repr ofs))) (modarith nv) :=
                    addl_sound hm (vagree_same _ _)
                  exact ⟨_, rfl, addl_sound h₁ hi⟩
              | cons _ _ => simp [eval_addressing64] at heval
  | Aglobal id ofs =>
      cases args with
      | nil =>
          cases hargs
          have hv : Genv.symbol_address ge id ofs = v := by
            simpa [eval_addressing64, Archi.ptr64] using Option.some.inj heval
          subst v
          exact ⟨_, by simp [eval_addressing64, Archi.ptr64], vagree_same _ _⟩
      | cons _ _ => simp [eval_addressing64] at heval
  | Abased _ _ | Abasedscaled _ _ _ =>
      simp [eval_addressing64] at heval
  | Ainstack ofs =>
      cases args with
      | nil =>
          cases hargs
          have hv : Val.offset_ptr (.Vptr sp₀ POfs.zero) ofs = v := by
            simpa [eval_addressing64, Archi.ptr64] using Option.some.inj heval
          subst v
          exact ⟨_, by simp [eval_addressing64, Archi.ptr64], vagree_same _ _⟩
      | cons _ _ => simp [eval_addressing64] at heval

include perm in
/-- `NeedOp.needs_of_operation_sound`. -/
theorem needs_of_operation_sound (op : Operation) (args : List Val) (v : Val)
    (nv : nval) (args' : List Val)
    (heval : eval_operation ge (.Vptr sp POfs.zero) op args m = some v)
    (hargs : vagree_list args args' (needs_of_operation op nv))
    (hnv : nv ≠ .Nothing) :
    ∃ v', eval_operation ge (.Vptr sp POfs.zero) op args' m' = some v' ∧
      vagree v v' nv := by
  cases op with
  | Omove =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' .Omove id
        nv nv args args' v (by solve_total_eval) heval hargs
        (by intro _ _ h; exact h)
  | Ointconst _ | Olongconst _ | Ofloatconst _ | Osingleconst _
  | Oindirectsymbol _ =>
      exact default_needs_of_operation_sound ge sp m m' perm heval
        (Or.inl hargs) hnv
  | Ocast8signed =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' .Ocast8signed
        (Val.sign_ext 8) (sign_ext 8 nv) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact sign_ext_sound 8 h (by decide))
  | Ocast8unsigned =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' .Ocast8unsigned
        (Val.zero_ext 8) (zero_ext 8 nv) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact zero_ext_sound 8 h)
  | Ocast16signed =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' .Ocast16signed
        (Val.sign_ext 16) (sign_ext 16 nv) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact sign_ext_sound 16 h (by decide))
  | Ocast16unsigned =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' .Ocast16unsigned
        (Val.zero_ext 16) (zero_ext 16 nv) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact zero_ext_sound 16 h)
  | Oneg =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' .Oneg Val.neg
        (modarith nv) nv args args' v (by solve_total_eval) heval hargs
        (by intro _ _ h; exact neg_sound h)
  | Osub | Omulhs | Omulhu | Odiv | Odivu | Omod | Omodu
  | Oshl | Oshr | Oshru | Osubl | Omullhs | Omullhu | Odivl | Odivlu
  | Omodl | Omodlu | Oshll | Oshrl | Oshrlu
  | Oaddf | Osubf | Omulf | Odivf | Omaxf | Ominf
  | Oaddfs | Osubfs | Omulfs | Odivfs =>
      exact default_needs_of_operation_sound ge sp m m' perm heval
        (Or.inr (Or.inr (Or.inl hargs))) hnv
  | Omul =>
      exact binary_operation_sound ge (.Vptr sp POfs.zero) m m' .Omul Val.mul
        (modarith nv) (modarith nv) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ _ _ h₁ h₂; exact mul_sound h₁ h₂)
  | Omulimm n =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' (.Omulimm n)
        (fun x => Val.mul x (.Vint n)) (modarith nv) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact mul_sound h (vagree_same _ _))
  | Oand =>
      exact binary_operation_sound ge (.Vptr sp POfs.zero) m m' .Oand Val.and
        (bitwise nv) (bitwise nv) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ _ _ h₁ h₂; exact and_sound h₁ h₂)
  | Oandimm n =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' (.Oandimm n)
        (fun x => Val.and x (.Vint n)) (andimm nv n) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact andimm_sound h)
  | Oor =>
      exact binary_operation_sound ge (.Vptr sp POfs.zero) m m' .Oor Val.or
        (bitwise nv) (bitwise nv) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ _ _ h₁ h₂; exact or_sound h₁ h₂)
  | Oorimm n =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' (.Oorimm n)
        (fun x => Val.or x (.Vint n)) (orimm nv n) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact orimm_sound h)
  | Oxor =>
      exact binary_operation_sound ge (.Vptr sp POfs.zero) m m' .Oxor Val.xor
        (bitwise nv) (bitwise nv) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ _ _ h₁ h₂; exact xor_sound h₁ h₂)
  | Oxorimm n =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' (.Oxorimm n)
        (fun x => Val.xor x (.Vint n)) (bitwise nv) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact xor_sound h (vagree_same _ _))
  | Onot =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' .Onot Val.notint
        (bitwise nv) nv args args' v (by solve_total_eval) heval hargs
        (by intro _ _ h; exact notint_sound h)
  | Oshlimm n =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' (.Oshlimm n)
        (fun x => Val.shl x (.Vint n)) (shlimm nv n) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact shlimm_sound h)
  | Oshrimm n =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' (.Oshrimm n)
        (fun x => Val.shr x (.Vint n)) (shrimm nv n) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact shrimm_sound h)
  | Oshrximm _ | Oshldimm _ | Oshrxlimm _
  | Onegf | Oabsf | Onegfs | Oabsfs | Osingleoffloat | Ofloatofsingle
  | Ointoffloat | Ofloatofint | Ointofsingle | Osingleofint
  | Olongoffloat | Ofloatoflong | Olongofsingle | Osingleoflong =>
      exact default_needs_of_operation_sound ge sp m m' perm heval
        (Or.inr (Or.inl hargs)) hnv
  | Oshruimm n =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' (.Oshruimm n)
        (fun x => Val.shru x (.Vint n)) (shruimm nv n) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact shruimm_sound h)
  | Ororimm n =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' (.Ororimm n)
        (fun x => Val.ror x (.Vint n)) (ror nv n) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact ror_sound h)
  | Olea addr =>
      exact needs_of_addressing_32_sound ge sp addr args v nv args' heval hargs
  | Omakelong =>
      exact binary_operation_sound ge (.Vptr sp POfs.zero) m m' .Omakelong
        Val.longofwords (makelong_hi nv) (makelong_lo nv) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ _ _ h₁ h₂; exact makelong_sound h₁ h₂)
  | Olowlong =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' .Olowlong
        Val.loword (loword nv) nv args args' v (by solve_total_eval) heval hargs
        (by intro _ _ h; exact loword_sound h)
  | Ohighlong =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' .Ohighlong
        Val.hiword (hiword nv) nv args args' v (by solve_total_eval) heval hargs
        (by intro _ _ h; exact hiword_sound h)
  | Ocast32signed =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' .Ocast32signed
        Val.longofint (longofint nv) nv args args' v (by solve_total_eval)
        heval hargs (by intro _ _ h; exact longofint_sound h)
  | Ocast32unsigned =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' .Ocast32unsigned
        Val.longofintu (longofintu nv) nv args args' v (by solve_total_eval)
        heval hargs (by intro _ _ h; exact longofintu_sound h)
  | Onegl =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' .Onegl Val.negl
        (modarith nv) nv args args' v (by solve_total_eval) heval hargs
        (by intro _ _ h; exact negl_sound h)
  | Oaddlimm n =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' (.Oaddlimm n)
        (fun x => Val.addl x (.Vlong n)) (modarith nv) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact addl_sound h (vagree_same _ _))
  | Omull =>
      exact binary_operation_sound ge (.Vptr sp POfs.zero) m m' .Omull Val.mull
        (modarith nv) (modarith nv) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ _ _ h₁ h₂; exact mull_sound h₁ h₂)
  | Omullimm n =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' (.Omullimm n)
        (fun x => Val.mull x (.Vlong n)) (modarith nv) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact mull_sound h (vagree_same _ _))
  | Oandl =>
      exact binary_operation_sound ge (.Vptr sp POfs.zero) m m' .Oandl Val.andl
        (bitwise nv) (bitwise nv) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ _ _ h₁ h₂; exact andl_sound h₁ h₂)
  | Oandlimm n =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' (.Oandlimm n)
        (fun x => Val.andl x (.Vlong n)) (andlimm nv n) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact andlimm_sound h)
  | Oorl =>
      exact binary_operation_sound ge (.Vptr sp POfs.zero) m m' .Oorl Val.orl
        (bitwise nv) (bitwise nv) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ _ _ h₁ h₂; exact orl_sound h₁ h₂)
  | Oorlimm n =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' (.Oorlimm n)
        (fun x => Val.orl x (.Vlong n)) (orlimm nv n) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact orlimm_sound h)
  | Oxorl =>
      exact binary_operation_sound ge (.Vptr sp POfs.zero) m m' .Oxorl Val.xorl
        (bitwise nv) (bitwise nv) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ _ _ h₁ h₂; exact xorl_sound h₁ h₂)
  | Oxorlimm n =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' (.Oxorlimm n)
        (fun x => Val.xorl x (.Vlong n)) (bitwise nv) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact xorl_sound h (vagree_same _ _))
  | Onotl =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' .Onotl Val.notl
        (bitwise nv) nv args args' v (by solve_total_eval) heval hargs
        (by intro _ _ h; exact notl_sound h)
  | Oshllimm n =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' (.Oshllimm n)
        (fun x => Val.shll x (.Vint n)) (shllimm nv n) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact shllimm_sound h)
  | Oshrlimm n =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' (.Oshrlimm n)
        (fun x => Val.shrl x (.Vint n)) (shrlimm nv n) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact shrlimm_sound h)
  | Oshrluimm n =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' (.Oshrluimm n)
        (fun x => Val.shrlu x (.Vint n)) (shrluimm nv n) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact shrluimm_sound h)
  | Ororlimm n =>
      exact unary_operation_sound ge (.Vptr sp POfs.zero) m m' (.Ororlimm n)
        (fun x => Val.rorl x (.Vint n)) (rorl nv n) nv args args' v
        (by solve_total_eval) heval hargs
        (by intro _ _ h; exact rorl_sound h)
  | Oleal addr =>
      exact needs_of_addressing_64_sound ge sp addr args v nv args' heval hargs
  | Ocmp cond =>
      change some (Val.of_optbool (eval_condition cond args m)) = some v at heval
      have hv : Val.of_optbool (eval_condition cond args m) = v := Option.some.inj heval
      subst v
      refine ⟨Val.of_optbool (eval_condition cond args' m'), rfl, ?_⟩
      cases hc : eval_condition cond args m with
      | none =>
          change vagree .Vundef _ nv
          exact vagree_lessdef nv (.lessdef_undef _)
      | some b =>
          have hc' := needs_of_condition_sound m m' perm cond args b args' hc hargs
          rw [hc']
          exact vagree_same _ _
  | Osel cond ty =>
      cases args with
      | nil =>
          change none = some v at heval
          contradiction
      | cons v₁ tail =>
          cases tail with
          | nil =>
              change none = some v at heval
              contradiction
          | cons v₂ rest =>
              obtain ⟨w₁, w₂, rest', rfl, h₁, h₂, hrest⟩ :=
                vagree_list_two_prefix_inv hargs
              change some (Val.select (eval_condition cond rest m) v₁ v₂ ty) =
                some v at heval
              have hv : Val.select (eval_condition cond rest m) v₁ v₂ ty = v :=
                Option.some.inj heval
              subst v
              refine ⟨Val.select (eval_condition cond rest' m') w₁ w₂ ty, rfl, ?_⟩
              cases hc : eval_condition cond rest m with
              | none =>
                  change vagree .Vundef _ nv
                  exact vagree_lessdef nv (.lessdef_undef _)
              | some b =>
                  have hc' := needs_of_condition_sound m m' perm cond rest b rest' hc hrest
                  rw [hc']
                  exact select_sound (some b) ty h₁ h₂

omit perm in
/-- `NeedOp.operation_is_redundant_sound`. -/
theorem operation_is_redundant_sound (op : Operation) (nv : nval)
    (arg₁ : Val) (args : List Val) (v arg₁' : Val) (args' : List Val)
    (hredundant : operation_is_redundant op nv = true)
    (heval : eval_operation ge (.Vptr sp POfs.zero) op (arg₁ :: args) m = some v)
    (hargs : vagree_list (arg₁ :: args) (arg₁' :: args')
      (needs_of_operation op nv)) :
    vagree v arg₁' nv := by
  cases op with
  | Ocast8signed =>
      exact unary_operation_redundant_sound ge (.Vptr sp POfs.zero) m
        .Ocast8signed (Val.sign_ext 8) (sign_ext 8 nv) nv
        arg₁ arg₁' args args' v (by solve_total_eval) heval hargs
        (by intro h; exact sign_ext_redundant_sound hredundant h (by decide))
  | Ocast8unsigned =>
      exact unary_operation_redundant_sound ge (.Vptr sp POfs.zero) m
        .Ocast8unsigned (Val.zero_ext 8) (zero_ext 8 nv) nv
        arg₁ arg₁' args args' v (by solve_total_eval) heval hargs
        (by intro h; exact zero_ext_redundant_sound hredundant h)
  | Ocast16signed =>
      exact unary_operation_redundant_sound ge (.Vptr sp POfs.zero) m
        .Ocast16signed (Val.sign_ext 16) (sign_ext 16 nv) nv
        arg₁ arg₁' args args' v (by solve_total_eval) heval hargs
        (by intro h; exact sign_ext_redundant_sound hredundant h (by decide))
  | Ocast16unsigned =>
      exact unary_operation_redundant_sound ge (.Vptr sp POfs.zero) m
        .Ocast16unsigned (Val.zero_ext 16) (zero_ext 16 nv) nv
        arg₁ arg₁' args args' v (by solve_total_eval) heval hargs
        (by intro h; exact zero_ext_redundant_sound hredundant h)
  | Oandimm n =>
      exact unary_operation_redundant_sound ge (.Vptr sp POfs.zero) m
        (.Oandimm n) (fun x => Val.and x (.Vint n)) (andimm nv n) nv
        arg₁ arg₁' args args' v (by solve_total_eval) heval hargs
        (by intro h; exact andimm_redundant_sound hredundant h)
  | Oorimm n =>
      exact unary_operation_redundant_sound ge (.Vptr sp POfs.zero) m
        (.Oorimm n) (fun x => Val.or x (.Vint n)) (orimm nv n) nv
        arg₁ arg₁' args args' v (by solve_total_eval) heval hargs
        (by intro h; exact orimm_redundant_sound hredundant h)
  | Oandlimm n =>
      exact unary_operation_redundant_sound ge (.Vptr sp POfs.zero) m
        (.Oandlimm n) (fun x => Val.andl x (.Vlong n)) (andlimm nv n) nv
        arg₁ arg₁' args args' v (by solve_total_eval) heval hargs
        (by intro h; exact andlimm_redundant_sound hredundant h)
  | Oorlimm n =>
      exact unary_operation_redundant_sound ge (.Vptr sp POfs.zero) m
        (.Oorlimm n) (fun x => Val.orl x (.Vlong n)) (orlimm nv n) nv
        arg₁ arg₁' args args' v (by solve_total_eval) heval hargs
        (by intro h; exact orlimm_redundant_sound hredundant h)
  | _ => contradiction

end Soundness

end NeedOp
end LCC
