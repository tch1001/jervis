/-
  LCC — Lean C Compiler
  Port of CompCert `x86/ValueAOp.v`.

  Value analysis for x86-64 operators.
-/
import LCC.Backend.ValueDomain

namespace LCC
namespace ValueAOp

open ValueDomain

/-- `ValueAOp.eval_static_condition`. -/
def eval_static_condition [CompilerOptions] : Condition → List aval → abool
  | .Ccomp c, [v₁, v₂] => cmp_bool c v₁ v₂
  | .Ccompu c, [v₁, v₂] => cmpu_bool c v₁ v₂
  | .Ccompimm c n, [v₁] => cmp_bool c v₁ (.I n)
  | .Ccompuimm c n, [v₁] => cmpu_bool c v₁ (.I n)
  | .Ccompl c, [v₁, v₂] => cmpl_bool c v₁ v₂
  | .Ccomplu c, [v₁, v₂] => cmplu_bool c v₁ v₂
  | .Ccomplimm c n, [v₁] => cmpl_bool c v₁ (.L n)
  | .Ccompluimm c n, [v₁] => cmplu_bool c v₁ (.L n)
  | .Ccompf c, [v₁, v₂] => cmpf_bool c v₁ v₂
  | .Cnotcompf c, [v₁, v₂] => cnot (cmpf_bool c v₁ v₂)
  | .Ccompfs c, [v₁, v₂] => cmpfs_bool c v₁ v₂
  | .Cnotcompfs c, [v₁, v₂] => cnot (cmpfs_bool c v₁ v₂)
  | .Cmaskzero n, [v₁] => maskzero v₁ n
  | .Cmasknotzero n, [v₁] => cnot (maskzero v₁ n)
  | _, _ => .Bnone

/-- `ValueAOp.eval_static_addressing_32`. -/
def eval_static_addressing_32 : Addressing → List aval → aval
  | .Aindexed n, [v₁] => add v₁ (.I (I32.repr n))
  | .Aindexed2 n, [v₁, v₂] => add (add v₁ v₂) (.I (I32.repr n))
  | .Ascaled sc ofs, [v₁] =>
      add (mul v₁ (.I (I32.repr sc))) (.I (I32.repr ofs))
  | .Aindexed2scaled sc ofs, [v₁, v₂] =>
      add v₁ (add (mul v₂ (.I (I32.repr sc))) (.I (I32.repr ofs)))
  | .Aglobal id ofs, [] => .Ptr (.Gl id ofs)
  | .Abased id ofs, [v₁] => add (.Ptr (.Gl id ofs)) v₁
  | .Abasedscaled sc id ofs, [v₁] =>
      add (.Ptr (.Gl id ofs)) (mul v₁ (.I (I32.repr sc)))
  | .Ainstack ofs, [] => .Ptr (.Stk ofs)
  | _, _ => .Vbot

/-- `ValueAOp.eval_static_addressing_64`. -/
def eval_static_addressing_64 : Addressing → List aval → aval
  | .Aindexed n, [v₁] => addl v₁ (.L (I64.repr n))
  | .Aindexed2 n, [v₁, v₂] => addl (addl v₁ v₂) (.L (I64.repr n))
  | .Ascaled sc ofs, [v₁] =>
      addl (mull v₁ (.L (I64.repr sc))) (.L (I64.repr ofs))
  | .Aindexed2scaled sc ofs, [v₁, v₂] =>
      addl v₁ (addl (mull v₂ (.L (I64.repr sc))) (.L (I64.repr ofs)))
  | .Aglobal id ofs, [] => .Ptr (.Gl id ofs)
  | .Abased id ofs, [v₁] => addl (.Ptr (.Gl id ofs)) v₁
  | .Abasedscaled sc id ofs, [v₁] =>
      addl (.Ptr (.Gl id ofs)) (mull v₁ (.L (I64.repr sc)))
  | .Ainstack ofs, [] => .Ptr (.Stk ofs)
  | _, _ => .Vbot

/-- `ValueAOp.eval_static_addressing`. -/
def eval_static_addressing (addr : Addressing) (vl : List aval) : aval :=
  if Archi.ptr64 then eval_static_addressing_64 addr vl
  else eval_static_addressing_32 addr vl

private def static_op0 (x : aval) : List aval → aval
  | [] => x
  | _ => .Vbot

private def static_op1 (f : aval → aval) : List aval → aval
  | [v] => f v
  | _ => .Vbot

private def static_op2 (f : aval → aval → aval) : List aval → aval
  | [v₁, v₂] => f v₁ v₂
  | _ => .Vbot

/-- `ValueAOp.eval_static_operation`. -/
def eval_static_operation [CompilerOptions] (op : Operation) (vl : List aval) : aval :=
  match op with
  | .Omove => static_op1 id vl
  | .Ointconst n => static_op0 (.I n) vl
  | .Olongconst n => static_op0 (.L n) vl
  | .Ofloatconst n =>
      static_op0 (if propagate_float_constants () then .F n else ntop) vl
  | .Osingleconst n =>
      static_op0 (if propagate_float_constants () then .FS n else ntop) vl
  | .Oindirectsymbol id => static_op0 (.Ifptr (.Gl id POfs.zero)) vl
  | .Ocast8signed => static_op1 (sign_ext 8) vl
  | .Ocast8unsigned => static_op1 (zero_ext 8) vl
  | .Ocast16signed => static_op1 (sign_ext 16) vl
  | .Ocast16unsigned => static_op1 (zero_ext 16) vl
  | .Oneg => static_op1 neg vl
  | .Osub => static_op2 sub vl
  | .Omul => static_op2 mul vl
  | .Omulimm n => static_op1 (fun v => mul v (.I n)) vl
  | .Omulhs => static_op2 mulhs vl
  | .Omulhu => static_op2 mulhu vl
  | .Odiv => static_op2 divs vl
  | .Odivu => static_op2 divu vl
  | .Omod => static_op2 mods vl
  | .Omodu => static_op2 modu vl
  | .Oand => static_op2 and vl
  | .Oandimm n => static_op1 (fun v => and v (.I n)) vl
  | .Oor => static_op2 or vl
  | .Oorimm n => static_op1 (fun v => or v (.I n)) vl
  | .Oxor => static_op2 xor vl
  | .Oxorimm n => static_op1 (fun v => xor v (.I n)) vl
  | .Onot => static_op1 notint vl
  | .Oshl => static_op2 shl vl
  | .Oshlimm n => static_op1 (fun v => shl v (.I n)) vl
  | .Oshr => static_op2 shr vl
  | .Oshrimm n => static_op1 (fun v => shr v (.I n)) vl
  | .Oshrximm n => static_op1 (fun v => shrx v (.I n)) vl
  | .Oshru => static_op2 shru vl
  | .Oshruimm n => static_op1 (fun v => shru v (.I n)) vl
  | .Ororimm n => static_op1 (fun v => ror v (.I n)) vl
  | .Oshldimm n =>
      static_op2 (fun v₁ v₂ =>
        or (shl v₁ (.I n)) (shru v₂ (.I (I32.sub I32.iwordsize n)))) vl
  | .Olea addr => eval_static_addressing_32 addr vl
  | .Omakelong => static_op2 longofwords vl
  | .Olowlong => static_op1 loword vl
  | .Ohighlong => static_op1 hiword vl
  | .Ocast32signed => static_op1 longofint vl
  | .Ocast32unsigned => static_op1 longofintu vl
  | .Onegl => static_op1 negl vl
  | .Oaddlimm n => static_op1 (fun v => addl v (.L n)) vl
  | .Osubl => static_op2 subl vl
  | .Omull => static_op2 mull vl
  | .Omullimm n => static_op1 (fun v => mull v (.L n)) vl
  | .Omullhs => static_op2 mullhs vl
  | .Omullhu => static_op2 mullhu vl
  | .Odivl => static_op2 divls vl
  | .Odivlu => static_op2 divlu vl
  | .Omodl => static_op2 modls vl
  | .Omodlu => static_op2 modlu vl
  | .Oandl => static_op2 andl vl
  | .Oandlimm n => static_op1 (fun v => andl v (.L n)) vl
  | .Oorl => static_op2 orl vl
  | .Oorlimm n => static_op1 (fun v => orl v (.L n)) vl
  | .Oxorl => static_op2 xorl vl
  | .Oxorlimm n => static_op1 (fun v => xorl v (.L n)) vl
  | .Onotl => static_op1 notl vl
  | .Oshll => static_op2 shll vl
  | .Oshllimm n => static_op1 (fun v => shll v (.I n)) vl
  | .Oshrl => static_op2 shrl vl
  | .Oshrlimm n => static_op1 (fun v => shrl v (.I n)) vl
  | .Oshrxlimm n => static_op1 (fun v => shrxl v (.I n)) vl
  | .Oshrlu => static_op2 shrlu vl
  | .Oshrluimm n => static_op1 (fun v => shrlu v (.I n)) vl
  | .Ororlimm n => static_op1 (fun v => rorl v (.I n)) vl
  | .Oleal addr => eval_static_addressing_64 addr vl
  | .Onegf => static_op1 negf vl
  | .Oabsf => static_op1 absf vl
  | .Oaddf => static_op2 addf vl
  | .Osubf => static_op2 subf vl
  | .Omulf => static_op2 mulf vl
  | .Odivf => static_op2 divf vl
  | .Omaxf => static_op2 (binop_float float_max) vl
  | .Ominf => static_op2 (binop_float float_min) vl
  | .Onegfs => static_op1 negfs vl
  | .Oabsfs => static_op1 absfs vl
  | .Oaddfs => static_op2 addfs vl
  | .Osubfs => static_op2 subfs vl
  | .Omulfs => static_op2 mulfs vl
  | .Odivfs => static_op2 divfs vl
  | .Osingleoffloat => static_op1 singleoffloat vl
  | .Ofloatofsingle => static_op1 floatofsingle vl
  | .Ointoffloat => static_op1 intoffloat vl
  | .Ofloatofint => static_op1 floatofint vl
  | .Ointofsingle => static_op1 intofsingle vl
  | .Osingleofint => static_op1 singleofint vl
  | .Olongoffloat => static_op1 longoffloat vl
  | .Ofloatoflong => static_op1 floatoflong vl
  | .Olongofsingle => static_op1 longofsingle vl
  | .Osingleoflong => static_op1 singleoflong vl
  | .Ocmp c => of_optbool (eval_static_condition c vl)
  | .Osel c ty =>
      match vl with
      | v₁ :: v₂ :: args => select (eval_static_condition c args) v₁ v₂ ty
      | _ => .Vbot

section Soundness

variable [CompilerOptions]
variable (bc : block_classification) (ge : RTL.genv)
variable (GENV : genv_match bc ge)
variable (sp : Block) (STACK : bc sp = .BCstack)

/-- `ValueAOp.eval_static_condition_sound`. -/
theorem eval_static_condition_sound (cond : Condition) (vargs : List Val)
    (m : Mem) (aargs : List aval)
    (VM : ListForall2 (vmatch bc) vargs aargs) :
    cmatch (eval_condition cond vargs m) (eval_static_condition cond aargs) := by
  cases VM with
  | nil => cases cond <;> exact .cmatch_none
  | cons hv₁ ht₁ =>
      cases ht₁ with
      | nil =>
          cases cond with
          | Ccomp => exact .cmatch_none
          | Ccompu => exact .cmatch_none
          | Ccompimm c n => exact cmp_bool_sound c hv₁ (.vmatch_i n)
          | Ccompuimm c n =>
              exact cmpu_bool_sound (Mem.valid_pointer m) c hv₁ (.vmatch_i n)
          | Ccompl => exact .cmatch_none
          | Ccomplu => exact .cmatch_none
          | Ccomplimm c n => exact cmpl_bool_sound c hv₁ (.vmatch_l n)
          | Ccompluimm c n =>
              exact cmplu_bool_sound (Mem.valid_pointer m) c hv₁ (.vmatch_l n)
          | Ccompf => exact .cmatch_none
          | Cnotcompf => exact .cmatch_none
          | Ccompfs => exact .cmatch_none
          | Cnotcompfs => exact .cmatch_none
          | Cmaskzero n => exact maskzero_sound n hv₁
          | Cmasknotzero n => exact cnot_sound (maskzero_sound n hv₁)
      | cons hv₂ ht₂ =>
          cases ht₂ with
          | nil =>
              cases cond with
              | Ccomp c => exact cmp_bool_sound c hv₁ hv₂
              | Ccompu c =>
                  exact cmpu_bool_sound (Mem.valid_pointer m) c hv₁ hv₂
              | Ccompl c => exact cmpl_bool_sound c hv₁ hv₂
              | Ccomplu c =>
                  exact cmplu_bool_sound (Mem.valid_pointer m) c hv₁ hv₂
              | Ccompf c => exact cmpf_bool_sound c hv₁ hv₂
              | Cnotcompf c => exact cnot_sound (cmpf_bool_sound c hv₁ hv₂)
              | Ccompfs c => exact cmpfs_bool_sound c hv₁ hv₂
              | Cnotcompfs c => exact cnot_sound (cmpfs_bool_sound c hv₁ hv₂)
              | Ccompimm | Ccompuimm | Ccomplimm | Ccompluimm
              | Cmaskzero | Cmasknotzero => exact .cmatch_none
          | cons _ _ => cases cond <;> exact .cmatch_none

include GENV
omit [CompilerOptions] in
/-- `ValueAOp.symbol_address_sound`. -/
theorem symbol_address_sound (id : Ident) (ofs : Ptrofs) :
    vmatch bc (Genv.symbol_address ge id ofs) (.Ptr (.Gl id ofs)) :=
  ValueDomain.symbol_address_sound GENV

omit [CompilerOptions] in
/-- `ValueAOp.symbol_address_sound_2`. -/
theorem symbol_address_sound_2 (id : Ident) (ofs : Ptrofs) :
    vmatch bc (Genv.symbol_address ge id ofs) (.Ifptr (.Gl id ofs)) := by
  unfold Genv.symbol_address
  cases hs : Genv.find_symbol ge id with
  | none => exact .vmatch_ifptr_undef _
  | some b =>
      exact .vmatch_ifptr_p b ofs (.Gl id ofs)
        (.pmatch_gl id ((GENV.1 id b).1 hs))

omit [CompilerOptions] GENV STACK in
/-- `ValueAOp.eval_static_addressing_32_sound`. -/
theorem eval_static_addressing_32_sound (addr : Addressing)
    (vargs : List Val) (vres : Val) (aargs : List aval)
    (HEVAL : eval_addressing32 ge (.Vptr sp POfs.zero) addr vargs = some vres)
    (VM : ListForall2 (vmatch bc) vargs aargs) :
    vmatch bc vres (eval_static_addressing_32 addr aargs) := by
  cases VM with
  | nil => cases addr <;> simp [eval_addressing32, Archi.ptr64] at HEVAL
  | cons hv₁ ht₁ =>
      cases ht₁ with
      | nil =>
          cases addr with
          | Aindexed n =>
              simp only [eval_addressing32, Option.some.injEq] at HEVAL
              subst vres
              exact add_sound hv₁ (.vmatch_i (I32.repr n))
          | Ascaled sc ofs =>
              simp only [eval_addressing32, Option.some.injEq] at HEVAL
              subst vres
              exact add_sound (mul_sound hv₁ (.vmatch_i (I32.repr sc)))
                (.vmatch_i (I32.repr ofs))
          | Aindexed2 | Aindexed2scaled =>
              simp [eval_addressing32] at HEVAL
          | Aglobal | Abased | Abasedscaled | Ainstack =>
              simp [eval_addressing32, Archi.ptr64] at HEVAL
      | cons hv₂ ht₂ =>
          cases ht₂ with
          | nil =>
              cases addr with
              | Aindexed2 n =>
                  simp only [eval_addressing32, Option.some.injEq] at HEVAL
                  subst vres
                  exact add_sound (add_sound hv₁ hv₂) (.vmatch_i (I32.repr n))
              | Aindexed2scaled sc ofs =>
                  simp only [eval_addressing32, Option.some.injEq] at HEVAL
                  subst vres
                  exact add_sound hv₁
                    (add_sound (mul_sound hv₂ (.vmatch_i (I32.repr sc)))
                      (.vmatch_i (I32.repr ofs)))
              | Aindexed | Ascaled | Aglobal | Abased | Abasedscaled | Ainstack =>
                  simp [eval_addressing32] at HEVAL
          | cons _ _ => cases addr <;> simp [eval_addressing32] at HEVAL

include GENV STACK in
omit [CompilerOptions] in
/-- `ValueAOp.eval_static_addressing_64_sound`. -/
theorem eval_static_addressing_64_sound (addr : Addressing)
    (vargs : List Val) (vres : Val) (aargs : List aval)
    (HEVAL : eval_addressing64 ge (.Vptr sp POfs.zero) addr vargs = some vres)
    (VM : ListForall2 (vmatch bc) vargs aargs) :
    vmatch bc vres (eval_static_addressing_64 addr aargs) := by
  cases VM with
  | nil =>
      cases addr with
      | Aglobal id ofs =>
          simp only [eval_addressing64, Archi.ptr64, if_true,
            Option.some.injEq] at HEVAL
          subst vres
          exact symbol_address_sound bc ge GENV id ofs
      | Ainstack ofs =>
          simp only [eval_addressing64, Archi.ptr64, if_true,
            Val.offset_ptr, Option.some.injEq] at HEVAL
          have hoff : POfs.add POfs.zero ofs = ofs := by
            rw [POfs.add_commut, POfs.add_zero]
          rw [hoff] at HEVAL
          subst vres
          exact .vmatch_ptr sp ofs (.Stk ofs) (.pmatch_stk STACK)
      | Aindexed | Aindexed2 | Ascaled | Aindexed2scaled | Abased
      | Abasedscaled => simp [eval_addressing64] at HEVAL
  | cons hv₁ ht₁ =>
      cases ht₁ with
      | nil =>
          cases addr with
          | Aindexed n =>
              simp only [eval_addressing64, Option.some.injEq] at HEVAL
              subst vres
              exact addl_sound hv₁ (.vmatch_l (I64.repr n))
          | Ascaled sc ofs =>
              simp only [eval_addressing64, Option.some.injEq] at HEVAL
              subst vres
              exact addl_sound (mull_sound hv₁ (.vmatch_l (I64.repr sc)))
                (.vmatch_l (I64.repr ofs))
          | Aindexed2 | Aindexed2scaled | Aglobal | Abased | Abasedscaled
          | Ainstack => simp [eval_addressing64] at HEVAL
      | cons hv₂ ht₂ =>
          cases ht₂ with
          | nil =>
              cases addr with
              | Aindexed2 n =>
                  simp only [eval_addressing64, Option.some.injEq] at HEVAL
                  subst vres
                  exact addl_sound (addl_sound hv₁ hv₂) (.vmatch_l (I64.repr n))
              | Aindexed2scaled sc ofs =>
                  simp only [eval_addressing64, Option.some.injEq] at HEVAL
                  subst vres
                  exact addl_sound hv₁
                    (addl_sound (mull_sound hv₂ (.vmatch_l (I64.repr sc)))
                      (.vmatch_l (I64.repr ofs)))
              | Aindexed | Ascaled | Aglobal | Abased | Abasedscaled | Ainstack =>
                  simp [eval_addressing64] at HEVAL
          | cons _ _ => cases addr <;> simp [eval_addressing64] at HEVAL

include GENV STACK in
omit [CompilerOptions] in
/-- `ValueAOp.eval_static_addressing_sound`. -/
theorem eval_static_addressing_sound (addr : Addressing)
    (vargs : List Val) (vres : Val) (aargs : List aval)
    (HEVAL : eval_addressing ge (.Vptr sp POfs.zero) addr vargs = some vres)
    (VM : ListForall2 (vmatch bc) vargs aargs) :
    vmatch bc vres (eval_static_addressing addr aargs) := by
  simpa [eval_addressing, eval_static_addressing, Archi.ptr64] using
    eval_static_addressing_64_sound bc ge GENV sp STACK addr vargs vres aargs HEVAL VM

private structure OperationSoundConclusion [CompilerOptions]
    (bc : block_classification) (vres : Val) (op : Operation)
    (aargs : List aval) : Prop where
  proof : vmatch bc vres (eval_static_operation op aargs)

private structure OperationEvaluation (ge : RTL.genv) (stack : Val)
    (op : Operation) (vargs : List Val) (m : Mem) (vres : Val) : Prop where
  proof : eval_operation ge stack op vargs m = some vres

omit GENV STACK in
private theorem operation_total_sound (op : Operation) (vargs : List Val)
    (aargs : List aval) (m : Mem) (vres result : Val) (aresult : aval)
    (HEVALW : OperationEvaluation ge (.Vptr sp POfs.zero) op vargs m vres)
    (hop : eval_operation ge (.Vptr sp POfs.zero) op vargs m = some result)
    (hstatic : eval_static_operation op aargs = aresult)
    (hsound : vmatch bc result aresult) :
    OperationSoundConclusion bc vres op aargs := by
  constructor
  rw [hstatic]
  have HEVAL := HEVALW.proof
  rw [hop] at HEVAL
  simp only [Option.some.injEq] at HEVAL
  subst vres
  exact hsound

omit GENV STACK in
private theorem operation_partial_sound (op : Operation) (vargs : List Val)
    (aargs : List aval) (m : Mem) (vres : Val) (result : Option Val)
    (aresult : aval)
    (HEVALW : OperationEvaluation ge (.Vptr sp POfs.zero) op vargs m vres)
    (hop : eval_operation ge (.Vptr sp POfs.zero) op vargs m = result)
    (hstatic : eval_static_operation op aargs = aresult)
    (hsound : result = some vres → vmatch bc vres aresult) :
    OperationSoundConclusion bc vres op aargs := by
  constructor
  rw [hstatic]
  exact hsound (hop.symm.trans HEVALW.proof)

include GENV STACK in
private theorem eval_static_operation_nil_sound
    (op : Operation) (m : Mem) (vres : Val)
    (HEVAL : eval_operation ge (.Vptr sp POfs.zero) op [] m = some vres) :
    OperationSoundConclusion bc vres op [] := by
  let HEVALW : OperationEvaluation ge (.Vptr sp POfs.zero) op [] m vres := ⟨HEVAL⟩
  clear_value HEVALW
  clear HEVAL
  cases op with
  | Ointconst n =>
      constructor
      have hstatic : eval_static_operation (.Ointconst n) [] = .I n := rfl
      rw [hstatic]
      have hop : eval_operation ge (.Vptr sp POfs.zero) (.Ointconst n) [] m =
          some (.Vint n) := rfl
      have HEVAL := HEVALW.proof
      rw [hop] at HEVAL
      simp only [Option.some.injEq] at HEVAL
      have hvres : .Vint n = vres := HEVAL
      subst vres
      exact .vmatch_i n
  | Olongconst n =>
      constructor
      have hstatic : eval_static_operation (.Olongconst n) [] = .L n := rfl
      rw [hstatic]
      have hop : eval_operation ge (.Vptr sp POfs.zero) (.Olongconst n) [] m =
          some (.Vlong n) := rfl
      have HEVAL := HEVALW.proof
      rw [hop] at HEVAL
      simp only [Option.some.injEq] at HEVAL
      subst vres
      exact .vmatch_l n
  | Ofloatconst n =>
      constructor
      have hstatic : eval_static_operation (.Ofloatconst n) [] =
          if propagate_float_constants () then .F n else ntop := rfl
      rw [hstatic]
      have hop : eval_operation ge (.Vptr sp POfs.zero) (.Ofloatconst n) [] m =
          some (.Vfloat n) := rfl
      have HEVAL := HEVALW.proof
      rw [hop] at HEVAL
      simp only [Option.some.injEq] at HEVAL
      subst vres
      split <;> constructor
  | Osingleconst n =>
      constructor
      have hstatic : eval_static_operation (.Osingleconst n) [] =
          if propagate_float_constants () then .FS n else ntop := rfl
      rw [hstatic]
      have hop : eval_operation ge (.Vptr sp POfs.zero) (.Osingleconst n) [] m =
          some (.Vsingle n) := rfl
      have HEVAL := HEVALW.proof
      rw [hop] at HEVAL
      simp only [Option.some.injEq] at HEVAL
      subst vres
      split <;> constructor
  | Oindirectsymbol id =>
      constructor
      have hstatic : eval_static_operation (.Oindirectsymbol id) [] =
          .Ifptr (.Gl id POfs.zero) := rfl
      rw [hstatic]
      have hop : eval_operation ge (.Vptr sp POfs.zero) (.Oindirectsymbol id) [] m =
          some (Genv.symbol_address ge id POfs.zero) := rfl
      have HEVAL := HEVALW.proof
      rw [hop] at HEVAL
      simp only [Option.some.injEq] at HEVAL
      subst vres
      exact symbol_address_sound_2 bc ge GENV id POfs.zero
  | Olea addr =>
      constructor
      have hstatic : eval_static_operation (.Olea addr) [] =
          eval_static_addressing_32 addr [] := rfl
      rw [hstatic]
      have hop : eval_operation ge (.Vptr sp POfs.zero) (.Olea addr) [] m =
          eval_addressing32 ge (.Vptr sp POfs.zero) addr [] := rfl
      have HEVAL := HEVALW.proof
      rw [hop] at HEVAL
      exact eval_static_addressing_32_sound bc ge sp addr [] vres []
        HEVAL .nil
  | Oleal addr =>
      constructor
      have hstatic : eval_static_operation (.Oleal addr) [] =
          eval_static_addressing_64 addr [] := rfl
      rw [hstatic]
      have hop : eval_operation ge (.Vptr sp POfs.zero) (.Oleal addr) [] m =
          eval_addressing64 ge (.Vptr sp POfs.zero) addr [] := rfl
      have HEVAL := HEVALW.proof
      rw [hop] at HEVAL
      exact eval_static_addressing_64_sound bc ge GENV sp STACK addr [] vres []
        HEVAL .nil
  | Ocmp c =>
      constructor
      have hstatic : eval_static_operation (.Ocmp c) [] =
          of_optbool (eval_static_condition c []) := rfl
      rw [hstatic]
      have hop : eval_operation ge (.Vptr sp POfs.zero) (.Ocmp c) [] m =
          some (Val.of_optbool (eval_condition c [] m)) := rfl
      have HEVAL := HEVALW.proof
      rw [hop] at HEVAL
      simp only [Option.some.injEq] at HEVAL
      subst vres
      exact of_optbool_sound
        (eval_static_condition_sound bc c [] m [] .nil)
  | Omove | Ocast8signed | Ocast8unsigned | Ocast16signed | Ocast16unsigned
  | Oneg | Osub | Omul | Omulimm | Omulhs | Omulhu | Odiv | Odivu | Omod
  | Omodu | Oand | Oandimm | Oor | Oorimm | Oxor | Oxorimm | Onot | Oshl
  | Oshlimm | Oshr | Oshrimm | Oshrximm | Oshru | Oshruimm | Ororimm
  | Oshldimm | Omakelong | Olowlong | Ohighlong | Ocast32signed
  | Ocast32unsigned | Onegl | Oaddlimm | Osubl | Omull | Omullimm | Omullhs
  | Omullhu | Odivl | Odivlu | Omodl | Omodlu | Oandl | Oandlimm | Oorl
  | Oorlimm | Oxorl | Oxorlimm | Onotl | Oshll | Oshllimm | Oshrl | Oshrlimm
  | Oshrxlimm | Oshrlu | Oshrluimm | Ororlimm | Onegf | Oabsf | Oaddf
  | Osubf | Omulf | Odivf | Omaxf | Ominf | Onegfs | Oabsfs | Oaddfs
  | Osubfs | Omulfs | Odivfs | Osingleoffloat | Ofloatofsingle | Ointoffloat
  | Ofloatofint | Ointofsingle | Osingleofint | Olongoffloat | Ofloatoflong
  | Olongofsingle | Osingleoflong | Osel =>
      have HEVAL := HEVALW.proof
      change none = some vres at HEVAL
      contradiction

omit [CompilerOptions] GENV STACK in
private theorem maxf_vmatch {v₁ v₂ : Val} {a₁ a₂ : aval}
    (hv₁ : vmatch bc v₁ a₁) (hv₂ : vmatch bc v₂ a₂) :
    vmatch bc (maxf v₁ v₂) (binop_float float_max a₁ a₂) := by
  cases hv₁ <;> cases hv₂ <;>
    simp only [maxf, binop_float, ntop2, provenance, plub]
  all_goals constructor

omit [CompilerOptions] GENV STACK in
private theorem minf_vmatch {v₁ v₂ : Val} {a₁ a₂ : aval}
    (hv₁ : vmatch bc v₁ a₁) (hv₂ : vmatch bc v₂ a₂) :
    vmatch bc (minf v₁ v₂) (binop_float float_min a₁ a₂) := by
  cases hv₁ <;> cases hv₂ <;>
    simp only [minf, binop_float, ntop2, provenance, plub]
  all_goals constructor

local macro "unary_total" bc:ident ge:ident sp:ident v:ident a:ident m:ident
    vres:ident HEVALW:ident hsound:term : tactic =>
  `(tactic|
    exact operation_total_sound $bc:ident $ge:ident $sp:ident _
      [$v:ident] [$a:ident] $m:ident $vres:ident _ _
      $HEVALW:ident rfl rfl $hsound)

local macro "unary_partial" bc:ident ge:ident sp:ident v:ident a:ident m:ident
    vres:ident HEVALW:ident hsound:term : tactic =>
  `(tactic|
    exact operation_partial_sound $bc:ident $ge:ident $sp:ident _
      [$v:ident] [$a:ident] $m:ident $vres:ident _ _
      $HEVALW:ident rfl rfl $hsound)

include GENV STACK in
private theorem eval_static_operation_singleton_sound
    (op : Operation) (v : Val) (a : aval) (m : Mem) (vres : Val)
    (hv : vmatch bc v a)
    (HEVAL : eval_operation ge (.Vptr sp POfs.zero) op [v] m = some vres) :
    OperationSoundConclusion bc vres op [a] := by
  let HEVALW : OperationEvaluation ge (.Vptr sp POfs.zero) op [v] m vres := ⟨HEVAL⟩
  clear_value HEVALW
  clear HEVAL
  cases op with
  | Omove => unary_total bc ge sp v a m vres HEVALW (hv)
  | Ocast8signed =>
      unary_total bc ge sp v a m vres HEVALW
        (sign_ext_sound 8 hv)
  | Ocast8unsigned =>
      unary_total bc ge sp v a m vres HEVALW
        (zero_ext_sound 8 hv)
  | Ocast16signed =>
      unary_total bc ge sp v a m vres HEVALW
        (sign_ext_sound 16 hv)
  | Ocast16unsigned =>
      unary_total bc ge sp v a m vres HEVALW
        (zero_ext_sound 16 hv)
  | Oneg =>
      unary_total bc ge sp v a m vres HEVALW
        (neg_sound hv)
  | Omulimm n =>
      unary_total bc ge sp v a m vres HEVALW
        (mul_sound hv (.vmatch_i n))
  | Oandimm n =>
      unary_total bc ge sp v a m vres HEVALW
        (and_sound hv (.vmatch_i n))
  | Oorimm n =>
      unary_total bc ge sp v a m vres HEVALW
        (or_sound hv (.vmatch_i n))
  | Oxorimm n =>
      unary_total bc ge sp v a m vres HEVALW
        (xor_sound hv (.vmatch_i n))
  | Onot =>
      unary_total bc ge sp v a m vres HEVALW
        (notint_sound hv)
  | Oshlimm n =>
      unary_total bc ge sp v a m vres HEVALW
        (shl_sound hv (.vmatch_i n))
  | Oshrimm n =>
      unary_total bc ge sp v a m vres HEVALW
        (shr_sound hv (.vmatch_i n))
  | Oshrximm n =>
      unary_partial bc ge sp v a m vres HEVALW
        (shrx_sound hv (.vmatch_i n))
  | Oshruimm n =>
      unary_total bc ge sp v a m vres HEVALW
        (shru_sound hv (.vmatch_i n))
  | Ororimm n =>
      unary_total bc ge sp v a m vres HEVALW
        (ror_sound hv (.vmatch_i n))
  | Olea addr =>
      constructor
      have hstatic : eval_static_operation (.Olea addr) [a] =
          eval_static_addressing_32 addr [a] := rfl
      rw [hstatic]
      have hop : eval_operation ge (.Vptr sp POfs.zero) (.Olea addr) [v] m =
          eval_addressing32 ge (.Vptr sp POfs.zero) addr [v] := rfl
      have HEVAL := HEVALW.proof
      rw [hop] at HEVAL
      exact eval_static_addressing_32_sound bc ge sp addr [v] vres [a]
        HEVAL (.cons hv .nil)
  | Olowlong =>
      unary_total bc ge sp v a m vres HEVALW
        (loword_sound hv)
  | Ohighlong =>
      unary_total bc ge sp v a m vres HEVALW
        (hiword_sound hv)
  | Ocast32signed =>
      unary_total bc ge sp v a m vres HEVALW
        (longofint_sound hv)
  | Ocast32unsigned =>
      unary_total bc ge sp v a m vres HEVALW
        (longofintu_sound hv)
  | Onegl =>
      unary_total bc ge sp v a m vres HEVALW
        (negl_sound hv)
  | Oaddlimm n =>
      unary_total bc ge sp v a m vres HEVALW
        (addl_sound hv (.vmatch_l n))
  | Omullimm n =>
      unary_total bc ge sp v a m vres HEVALW
        (mull_sound hv (.vmatch_l n))
  | Oandlimm n =>
      unary_total bc ge sp v a m vres HEVALW
        (andl_sound hv (.vmatch_l n))
  | Oorlimm n =>
      unary_total bc ge sp v a m vres HEVALW
        (orl_sound hv (.vmatch_l n))
  | Oxorlimm n =>
      unary_total bc ge sp v a m vres HEVALW
        (xorl_sound hv (.vmatch_l n))
  | Onotl =>
      unary_total bc ge sp v a m vres HEVALW
        (notl_sound hv)
  | Oshllimm n =>
      unary_total bc ge sp v a m vres HEVALW
        (shll_sound hv (.vmatch_i n))
  | Oshrlimm n =>
      unary_total bc ge sp v a m vres HEVALW
        (shrl_sound hv (.vmatch_i n))
  | Oshrxlimm n =>
      unary_partial bc ge sp v a m vres HEVALW
        (shrxl_sound hv (.vmatch_i n))
  | Oshrluimm n =>
      unary_total bc ge sp v a m vres HEVALW
        (shrlu_sound hv (.vmatch_i n))
  | Ororlimm n =>
      unary_total bc ge sp v a m vres HEVALW
        (rorl_sound hv (.vmatch_i n))
  | Oleal addr =>
      constructor
      have hstatic : eval_static_operation (.Oleal addr) [a] =
          eval_static_addressing_64 addr [a] := rfl
      rw [hstatic]
      have hop : eval_operation ge (.Vptr sp POfs.zero) (.Oleal addr) [v] m =
          eval_addressing64 ge (.Vptr sp POfs.zero) addr [v] := rfl
      have HEVAL := HEVALW.proof
      rw [hop] at HEVAL
      exact eval_static_addressing_64_sound bc ge GENV sp STACK addr [v] vres [a]
        HEVAL (.cons hv .nil)
  | Onegf =>
      unary_total bc ge sp v a m vres HEVALW
        (negf_sound hv)
  | Oabsf =>
      unary_total bc ge sp v a m vres HEVALW
        (absf_sound hv)
  | Onegfs =>
      unary_total bc ge sp v a m vres HEVALW
        (negfs_sound hv)
  | Oabsfs =>
      unary_total bc ge sp v a m vres HEVALW
        (absfs_sound hv)
  | Osingleoffloat =>
      unary_total bc ge sp v a m vres HEVALW
        (singleoffloat_sound hv)
  | Ofloatofsingle =>
      unary_total bc ge sp v a m vres HEVALW
        (floatofsingle_sound hv)
  | Ointoffloat =>
      unary_partial bc ge sp v a m vres HEVALW
        (intoffloat_sound hv)
  | Ofloatofint =>
      unary_partial bc ge sp v a m vres HEVALW
        (floatofint_sound hv)
  | Ointofsingle =>
      unary_partial bc ge sp v a m vres HEVALW
        (intofsingle_sound hv)
  | Osingleofint =>
      unary_partial bc ge sp v a m vres HEVALW
        (singleofint_sound hv)
  | Olongoffloat =>
      unary_partial bc ge sp v a m vres HEVALW
        (longoffloat_sound hv)
  | Ofloatoflong =>
      unary_partial bc ge sp v a m vres HEVALW
        (floatoflong_sound hv)
  | Olongofsingle =>
      unary_partial bc ge sp v a m vres HEVALW
        (longofsingle_sound hv)
  | Osingleoflong =>
      unary_partial bc ge sp v a m vres HEVALW
        (singleoflong_sound hv)
  | Ocmp c =>
      constructor
      have hstatic : eval_static_operation (.Ocmp c) [a] =
          of_optbool (eval_static_condition c [a]) := rfl
      rw [hstatic]
      have hop : eval_operation ge (.Vptr sp POfs.zero) (.Ocmp c) [v] m =
          some (Val.of_optbool (eval_condition c [v] m)) := rfl
      have HEVAL := HEVALW.proof
      rw [hop] at HEVAL
      simp only [Option.some.injEq] at HEVAL
      subst vres
      exact of_optbool_sound
        (eval_static_condition_sound bc c [v] m [a] (.cons hv .nil))
  | Ointconst | Olongconst | Ofloatconst | Osingleconst | Oindirectsymbol
  | Osub | Omul | Omulhs | Omulhu | Odiv | Odivu | Omod | Omodu | Oand
  | Oor | Oxor | Oshl | Oshr | Oshru | Oshldimm | Omakelong | Osubl | Omull
  | Omullhs | Omullhu | Odivl | Odivlu | Omodl | Omodlu | Oandl | Oorl
  | Oxorl | Oshll | Oshrl | Oshrlu | Oaddf | Osubf | Omulf | Odivf | Omaxf
  | Ominf | Oaddfs | Osubfs | Omulfs | Odivfs | Osel =>
      have HEVAL := HEVALW.proof
      change none = some vres at HEVAL
      contradiction

local macro "binary_total" bc:ident ge:ident sp:ident v₁:ident v₂:ident
    a₁:ident a₂:ident m:ident vres:ident HEVALW:ident hsound:term : tactic =>
  `(tactic|
    exact operation_total_sound $bc:ident $ge:ident $sp:ident _
      [$v₁:ident, $v₂:ident] [$a₁:ident, $a₂:ident] $m:ident $vres:ident _ _
      $HEVALW:ident rfl rfl $hsound)

local macro "binary_partial" bc:ident ge:ident sp:ident v₁:ident v₂:ident
    a₁:ident a₂:ident m:ident vres:ident HEVALW:ident hsound:term : tactic =>
  `(tactic|
    exact operation_partial_sound $bc:ident $ge:ident $sp:ident _
      [$v₁:ident, $v₂:ident] [$a₁:ident, $a₂:ident] $m:ident $vres:ident _ _
      $HEVALW:ident rfl rfl $hsound)

include GENV STACK in
private theorem eval_static_operation_pair_sound
    (op : Operation) (v₁ v₂ : Val) (a₁ a₂ : aval) (m : Mem) (vres : Val)
    (hv₁ : vmatch bc v₁ a₁) (hv₂ : vmatch bc v₂ a₂)
    (HEVAL : eval_operation ge (.Vptr sp POfs.zero) op [v₁, v₂] m =
      some vres) :
    OperationSoundConclusion bc vres op [a₁, a₂] := by
  let HEVALW : OperationEvaluation ge (.Vptr sp POfs.zero) op [v₁, v₂]
      m vres := ⟨HEVAL⟩
  clear_value HEVALW
  clear HEVAL
  cases op with
  | Osub =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (sub_sound hv₁ hv₂)
  | Omul =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (mul_sound hv₁ hv₂)
  | Omulhs =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (mulhs_sound hv₁ hv₂)
  | Omulhu =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (mulhu_sound hv₁ hv₂)
  | Odiv =>
      binary_partial bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (divs_sound hv₁ hv₂)
  | Odivu =>
      binary_partial bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (divu_sound hv₁ hv₂)
  | Omod =>
      binary_partial bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (mods_sound hv₁ hv₂)
  | Omodu =>
      binary_partial bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (modu_sound hv₁ hv₂)
  | Oand =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (and_sound hv₁ hv₂)
  | Oor =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (or_sound hv₁ hv₂)
  | Oxor =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (xor_sound hv₁ hv₂)
  | Oshl =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (shl_sound hv₁ hv₂)
  | Oshr =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (shr_sound hv₁ hv₂)
  | Oshru =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (shru_sound hv₁ hv₂)
  | Oshldimm n =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW
        (or_sound (shl_sound hv₁ (.vmatch_i n))
          (shru_sound hv₂ (.vmatch_i (I32.sub I32.iwordsize n))))
  | Olea addr =>
      constructor
      have hstatic : eval_static_operation (.Olea addr) [a₁, a₂] =
          eval_static_addressing_32 addr [a₁, a₂] := rfl
      rw [hstatic]
      have hop : eval_operation ge (.Vptr sp POfs.zero) (.Olea addr) [v₁, v₂] m =
          eval_addressing32 ge (.Vptr sp POfs.zero) addr [v₁, v₂] := rfl
      have HEVAL := HEVALW.proof
      rw [hop] at HEVAL
      exact eval_static_addressing_32_sound bc ge sp addr [v₁, v₂] vres
        [a₁, a₂] HEVAL (.cons hv₁ (.cons hv₂ .nil))
  | Omakelong =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW
        (longofwords_sound hv₁ hv₂)
  | Osubl =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (subl_sound hv₁ hv₂)
  | Omull =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (mull_sound hv₁ hv₂)
  | Omullhs =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (mullhs_sound hv₁ hv₂)
  | Omullhu =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (mullhu_sound hv₁ hv₂)
  | Odivl =>
      binary_partial bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (divls_sound hv₁ hv₂)
  | Odivlu =>
      binary_partial bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (divlu_sound hv₁ hv₂)
  | Omodl =>
      binary_partial bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (modls_sound hv₁ hv₂)
  | Omodlu =>
      binary_partial bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (modlu_sound hv₁ hv₂)
  | Oandl =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (andl_sound hv₁ hv₂)
  | Oorl =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (orl_sound hv₁ hv₂)
  | Oxorl =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (xorl_sound hv₁ hv₂)
  | Oshll =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (shll_sound hv₁ hv₂)
  | Oshrl =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (shrl_sound hv₁ hv₂)
  | Oshrlu =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (shrlu_sound hv₁ hv₂)
  | Oleal addr =>
      constructor
      have hstatic : eval_static_operation (.Oleal addr) [a₁, a₂] =
          eval_static_addressing_64 addr [a₁, a₂] := rfl
      rw [hstatic]
      have hop : eval_operation ge (.Vptr sp POfs.zero) (.Oleal addr) [v₁, v₂] m =
          eval_addressing64 ge (.Vptr sp POfs.zero) addr [v₁, v₂] := rfl
      have HEVAL := HEVALW.proof
      rw [hop] at HEVAL
      exact eval_static_addressing_64_sound bc ge GENV sp STACK addr [v₁, v₂]
        vres [a₁, a₂] HEVAL (.cons hv₁ (.cons hv₂ .nil))
  | Oaddf =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (addf_sound hv₁ hv₂)
  | Osubf =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (subf_sound hv₁ hv₂)
  | Omulf =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (mulf_sound hv₁ hv₂)
  | Odivf =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (divf_sound hv₁ hv₂)
  | Omaxf =>
      exact operation_total_sound bc ge sp .Omaxf [v₁, v₂] [a₁, a₂]
        m vres (maxf v₁ v₂) (binop_float float_max a₁ a₂)
        HEVALW rfl rfl (maxf_vmatch bc hv₁ hv₂)
  | Ominf =>
      exact operation_total_sound bc ge sp .Ominf [v₁, v₂] [a₁, a₂]
        m vres (minf v₁ v₂) (binop_float float_min a₁ a₂)
        HEVALW rfl rfl (minf_vmatch bc hv₁ hv₂)
  | Oaddfs =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (addfs_sound hv₁ hv₂)
  | Osubfs =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (subfs_sound hv₁ hv₂)
  | Omulfs =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (mulfs_sound hv₁ hv₂)
  | Odivfs =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW (divfs_sound hv₁ hv₂)
  | Ocmp c =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW
        (of_optbool_sound (eval_static_condition_sound bc c [v₁, v₂] m
          [a₁, a₂] (.cons hv₁ (.cons hv₂ .nil))))
  | Osel c ty =>
      binary_total bc ge sp v₁ v₂ a₁ a₂ m vres HEVALW
        (select_sound ty (eval_static_condition_sound bc c [] m [] .nil) hv₁ hv₂)
  | Omove | Ointconst | Olongconst | Ofloatconst | Osingleconst | Oindirectsymbol
  | Ocast8signed | Ocast8unsigned | Ocast16signed | Ocast16unsigned | Oneg
  | Omulimm | Oandimm | Oorimm | Oxorimm | Onot | Oshlimm | Oshrimm
  | Oshrximm | Oshruimm | Ororimm | Olowlong | Ohighlong | Ocast32signed
  | Ocast32unsigned | Onegl | Oaddlimm | Omullimm | Oandlimm | Oorlimm
  | Oxorlimm | Onotl | Oshllimm | Oshrlimm | Oshrxlimm | Oshrluimm
  | Ororlimm | Onegf | Oabsf | Onegfs | Oabsfs | Osingleoffloat
  | Ofloatofsingle | Ointoffloat | Ofloatofint | Ointofsingle | Osingleofint
  | Olongoffloat | Ofloatoflong | Olongofsingle | Osingleoflong =>
      have HEVAL := HEVALW.proof
      change none = some vres at HEVAL
      contradiction

include GENV STACK in
private theorem eval_static_operation_many_sound
    (op : Operation) (v₁ v₂ v₃ : Val) (vrest : List Val)
    (a₁ a₂ a₃ : aval) (arest : List aval) (m : Mem) (vres : Val)
    (hv₁ : vmatch bc v₁ a₁) (hv₂ : vmatch bc v₂ a₂)
    (hv₃ : vmatch bc v₃ a₃)
    (hrest : ListForall2 (vmatch bc) vrest arest)
    (HEVAL : eval_operation ge (.Vptr sp POfs.zero) op
      (v₁ :: v₂ :: v₃ :: vrest) m = some vres) :
    OperationSoundConclusion bc vres op (a₁ :: a₂ :: a₃ :: arest) := by
  let HEVALW : OperationEvaluation ge (.Vptr sp POfs.zero) op
      (v₁ :: v₂ :: v₃ :: vrest) m vres := ⟨HEVAL⟩
  clear_value HEVALW
  clear HEVAL
  have VM : ListForall2 (vmatch bc) (v₁ :: v₂ :: v₃ :: vrest)
      (a₁ :: a₂ :: a₃ :: arest) :=
    .cons hv₁ (.cons hv₂ (.cons hv₃ hrest))
  cases op with
  | Olea addr =>
      constructor
      have hstatic :
          eval_static_operation (.Olea addr) (a₁ :: a₂ :: a₃ :: arest) =
            eval_static_addressing_32 addr (a₁ :: a₂ :: a₃ :: arest) := rfl
      rw [hstatic]
      have hop : eval_operation ge (.Vptr sp POfs.zero) (.Olea addr)
          (v₁ :: v₂ :: v₃ :: vrest) m =
            eval_addressing32 ge (.Vptr sp POfs.zero) addr
              (v₁ :: v₂ :: v₃ :: vrest) := rfl
      have HEVAL := HEVALW.proof
      rw [hop] at HEVAL
      exact eval_static_addressing_32_sound bc ge sp addr
        (v₁ :: v₂ :: v₃ :: vrest) vres (a₁ :: a₂ :: a₃ :: arest)
        HEVAL VM
  | Oleal addr =>
      constructor
      have hstatic :
          eval_static_operation (.Oleal addr) (a₁ :: a₂ :: a₃ :: arest) =
            eval_static_addressing_64 addr (a₁ :: a₂ :: a₃ :: arest) := rfl
      rw [hstatic]
      have hop : eval_operation ge (.Vptr sp POfs.zero) (.Oleal addr)
          (v₁ :: v₂ :: v₃ :: vrest) m =
            eval_addressing64 ge (.Vptr sp POfs.zero) addr
              (v₁ :: v₂ :: v₃ :: vrest) := rfl
      have HEVAL := HEVALW.proof
      rw [hop] at HEVAL
      exact eval_static_addressing_64_sound bc ge GENV sp STACK addr
        (v₁ :: v₂ :: v₃ :: vrest) vres (a₁ :: a₂ :: a₃ :: arest)
        HEVAL VM
  | Ocmp c =>
      exact operation_total_sound bc ge sp (.Ocmp c)
        (v₁ :: v₂ :: v₃ :: vrest) (a₁ :: a₂ :: a₃ :: arest)
        m vres _ _ HEVALW rfl rfl
        (of_optbool_sound (eval_static_condition_sound bc c
          (v₁ :: v₂ :: v₃ :: vrest) m (a₁ :: a₂ :: a₃ :: arest) VM))
  | Osel c ty =>
      exact operation_total_sound bc ge sp (.Osel c ty)
        (v₁ :: v₂ :: v₃ :: vrest) (a₁ :: a₂ :: a₃ :: arest)
        m vres _ _ HEVALW rfl rfl
        (select_sound ty (eval_static_condition_sound bc c (v₃ :: vrest) m
          (a₃ :: arest) (.cons hv₃ hrest)) hv₁ hv₂)
  | Omove | Ointconst | Olongconst | Ofloatconst | Osingleconst | Oindirectsymbol
  | Ocast8signed | Ocast8unsigned | Ocast16signed | Ocast16unsigned | Oneg
  | Osub | Omul | Omulimm | Omulhs | Omulhu | Odiv | Odivu | Omod | Omodu
  | Oand | Oandimm | Oor | Oorimm | Oxor | Oxorimm | Onot | Oshl | Oshlimm
  | Oshr | Oshrimm | Oshrximm | Oshru | Oshruimm | Ororimm | Oshldimm
  | Omakelong | Olowlong | Ohighlong | Ocast32signed | Ocast32unsigned | Onegl
  | Oaddlimm | Osubl | Omull | Omullimm | Omullhs | Omullhu | Odivl | Odivlu
  | Omodl | Omodlu | Oandl | Oandlimm | Oorl | Oorlimm | Oxorl | Oxorlimm
  | Onotl | Oshll | Oshllimm | Oshrl | Oshrlimm | Oshrxlimm | Oshrlu
  | Oshrluimm | Ororlimm | Onegf | Oabsf | Oaddf | Osubf | Omulf | Odivf
  | Omaxf | Ominf | Onegfs | Oabsfs | Oaddfs | Osubfs | Omulfs | Odivfs
  | Osingleoffloat | Ofloatofsingle | Ointoffloat | Ofloatofint | Ointofsingle
  | Osingleofint | Olongoffloat | Ofloatoflong | Olongofsingle | Osingleoflong =>
      have HEVAL := HEVALW.proof
      change none = some vres at HEVAL
      contradiction

include GENV STACK in
/-- `ValueAOp.eval_static_operation_sound`. -/
theorem eval_static_operation_sound (op : Operation) (vargs : List Val)
    (m : Mem) (vres : Val) (aargs : List aval)
    (HEVAL : eval_operation ge (.Vptr sp POfs.zero) op vargs m = some vres)
    (VM : ListForall2 (vmatch bc) vargs aargs) :
    vmatch bc vres (eval_static_operation op aargs) := by
  cases VM with
  | nil =>
      exact (eval_static_operation_nil_sound bc ge GENV sp STACK op m vres HEVAL).proof
  | cons hv ht =>
      cases ht with
      | nil =>
          exact (eval_static_operation_singleton_sound bc ge GENV sp STACK
            op _ _ m vres hv HEVAL).proof
      | cons hv₂ ht₂ =>
          cases ht₂ with
          | nil =>
              exact (eval_static_operation_pair_sound bc ge GENV sp STACK
                op _ _ _ _ m vres hv hv₂ HEVAL).proof
          | cons hv₃ ht₃ =>
              exact (eval_static_operation_many_sound bc ge GENV sp STACK
                op _ _ _ _ _ _ _ _ m vres hv hv₂ hv₃ ht₃ HEVAL).proof

end Soundness

end ValueAOp
end LCC
