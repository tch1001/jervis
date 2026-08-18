/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Constpropproof.v`.
-/
import LCC.Backend.Constprop
import LCC.X86.ConstpropOpproof

namespace LCC
namespace Constpropproof

open RTL ValueDomain ValueAOp ValueAnalysis Constprop ConstpropOp

private theorem id_valid_pointer {m₁ m₂ : Mem} (hext : Mem.extends m₁ m₂) :
    ∀ b₁ ofs b₂ delta, inject_id b₁ = some (b₂, delta) →
      Mem.valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      Mem.valid_pointer m₂ b₂
        (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true := by
  intro b₁ ofs b₂ delta hf hp
  simp [inject_id] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have hz : POfs.repr (0 : Int) = POfs.zero := rfl
  rw [hz, POfs.add_zero]
  exact Mem.valid_pointer_extends hext hp

private theorem id_weak_pointer {m₁ m₂ : Mem} (hext : Mem.extends m₁ m₂) :
    ∀ b₁ ofs b₂ delta, inject_id b₁ = some (b₂, delta) →
      Mem.weak_valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      Mem.weak_valid_pointer m₂ b₂
        (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true := by
  intro b₁ ofs b₂ delta hf hp
  simp [inject_id] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have hz : POfs.repr (0 : Int) = POfs.zero := rfl
  rw [hz, POfs.add_zero]
  exact Mem.weak_valid_pointer_extends hext hp

private theorem id_no_overflow {m : Mem} :
    ∀ b₁ ofs b₂ delta, inject_id b₁ = some (b₂, delta) →
      Mem.weak_valid_pointer m b₁ (POfs.unsigned ofs) = true →
      0 ≤ POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ∧
      POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ≤
        POfs.max_unsigned := by
  intro b₁ ofs b₂ delta hf _
  simp [inject_id] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have hz : POfs.repr (0 : Int) = POfs.zero := rfl
  rw [hz]
  have hu : POfs.unsigned POfs.zero = 0 := rfl
  rw [hu]
  simpa [POfs.unsigned, POfs.max_unsigned] using I64.unsigned_range_2 ofs

private theorem id_different_pointers {m : Mem} :
    ∀ b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂,
      b₁ ≠ b₂ →
      Mem.valid_pointer m b₁ (POfs.unsigned ofs₁) = true →
      Mem.valid_pointer m b₂ (POfs.unsigned ofs₂) = true →
      inject_id b₁ = some (b₁', delta₁) →
      inject_id b₂ = some (b₂', delta₂) →
      b₁' ≠ b₂' ∨
        POfs.unsigned (POfs.add ofs₁ (POfs.repr delta₁)) ≠
          POfs.unsigned (POfs.add ofs₂ (POfs.repr delta₂)) := by
  intro b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂ hne _ _ hf₁ hf₂
  simp [inject_id] at hf₁ hf₂
  obtain ⟨rfl, rfl⟩ := hf₁
  obtain ⟨rfl, rfl⟩ := hf₂
  exact Or.inl hne

private theorem eval_operation_lessdef {F V : Type u}
    {ge : Genv.T F V} {sp : Val} {op : Operation}
    {vl₁ vl₂ : List Val} {v₁ : Val} {m₁ m₂ : Mem}
    (hvals : Val.lessdef_list vl₁ vl₂) (hext : Mem.extends m₁ m₂)
    (heval : eval_operation ge sp op vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge sp op vl₂ m₂ = some v₂ ∧
      Val.lessdef v₁ v₂ := by
  obtain ⟨v₂, heval₂, hinj⟩ := eval_operation_inj ge ge
    (id_valid_pointer hext) (id_weak_pointer hext) id_no_overflow
    id_different_pointers
    (fun _ _ _ => (val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_list_lessdef _ _).mp hvals) heval
  exact ⟨v₂, heval₂, (val_inject_lessdef _ _).mpr hinj⟩

private theorem eval_addressing_lessdef {F V : Type u}
    {ge : Genv.T F V} {sp : Val} {addr : Addressing}
    {vl₁ vl₂ : List Val} {v₁ : Val}
    (hvals : Val.lessdef_list vl₁ vl₂)
    (heval : eval_addressing ge sp addr vl₁ = some v₁) :
    ∃ v₂, eval_addressing ge sp addr vl₂ = some v₂ ∧
      Val.lessdef v₁ v₂ := by
  obtain ⟨v₂, heval₂, hinj⟩ := eval_addressing_inj ge ge
    (fun _ _ _ => (val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_list_lessdef _ _).mp hvals) heval
  exact ⟨v₂, heval₂, (val_inject_lessdef _ _).mpr hinj⟩

private theorem eval_condition_lessdef {cond : Condition}
    {vl₁ vl₂ : List Val} {b : Bool} {m₁ m₂ : Mem}
    (hvals : Val.lessdef_list vl₁ vl₂) (hext : Mem.extends m₁ m₂)
    (heval : eval_condition cond vl₁ m₁ = some b) :
    eval_condition cond vl₂ m₂ = some b := by
  exact eval_condition_inj (id_valid_pointer hext) (id_weak_pointer hext)
    id_no_overflow id_different_pointers
    ((val_inject_list_lessdef _ _).mp hvals) heval

private theorem lessdef_eq_of_ne_undef {v v' : Val} (hne : v ≠ .Vundef)
    (hless : Val.lessdef v v') : v = v' := by
  cases hless with
  | lessdef_refl => rfl
  | lessdef_undef => exact (hne rfl).elim

/-- `Constpropproof.match_prog`. -/
def match_prog [CompilerOptions] [SelectOp.SymbolRelocationOracle]
    (prog tprog : RTL.program) : Prop :=
  match_program
    (fun cu f tf => tf = Constprop.transf_fundef (romem_for cu) f)
    Eq prog tprog

/-- `Constpropproof.transf_program_match`. -/
theorem transf_program_match [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] (prog : RTL.program) :
    match_prog prog (Constprop.transf_program prog) := by
  unfold match_prog Constprop.transf_program
  exact match_transform_program_contextual
    (fun cu f tf => tf = Constprop.transf_fundef (romem_for cu) f)
    (Constprop.transf_fundef (romem_for prog)) prog (fun _ => rfl)

section Preservation

variable [CompilerOptions] [SelectOp.SymbolRelocationOracle]
variable (prog tprog : RTL.program)
variable (TRANSL : match_prog prog tprog)
include TRANSL

private abbrev ge := Genv.globalenv prog
private abbrev tge := Genv.globalenv tprog

/-- `Constpropproof.symbols_preserved`. -/
theorem symbols_preserved (id : Ident) :
    Genv.find_symbol (tge tprog) id = Genv.find_symbol (ge prog) id := by
  exact (Genv.globalenvs_match
    (fun cu f tf => tf = Constprop.transf_fundef (romem_for cu) f)
    Eq prog prog tprog TRANSL).mge_symb id

/-- `Constpropproof.senv_preserved`. -/
theorem senv_preserved :
    Senv.equiv (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog)) := by
  exact Genv.senv_match
    (fun cu f tf => tf = Constprop.transf_fundef (romem_for cu) f)
    Eq prog prog tprog TRANSL

/-- `Constpropproof.functions_translated`. -/
theorem functions_translated {v : Val} {f : RTL.fundef}
    (hfind : Genv.find_funct (ge prog) v = some f) :
    ∃ cunit,
      Genv.find_funct (tge tprog) v =
        some (Constprop.transf_fundef (romem_for cunit) f) ∧
      linkorder cunit prog := by
  obtain ⟨cunit, tf, hfind', htf, hlink⟩ :=
    Genv.find_funct_match
      (fun cu f tf => tf = Constprop.transf_fundef (romem_for cu) f)
      Eq prog TRANSL hfind
  subst tf
  exact ⟨cunit, hfind', hlink⟩

/-- `Constpropproof.function_ptr_translated`. -/
theorem function_ptr_translated {b : Block} {f : RTL.fundef}
    (hfind : Genv.find_funct_ptr (ge prog) b = some f) :
    ∃ cunit,
      Genv.find_funct_ptr (tge tprog) b =
        some (Constprop.transf_fundef (romem_for cunit) f) ∧
      linkorder cunit prog := by
  obtain ⟨cunit, tf, hfind', htf, hlink⟩ :=
    Genv.find_funct_ptr_match
      (fun cu f tf => tf = Constprop.transf_fundef (romem_for cu) f)
      Eq prog TRANSL hfind
  subst tf
  exact ⟨cunit, hfind', hlink⟩

omit TRANSL in
/-- `Constpropproof.sig_function_translated`. -/
theorem sig_function_translated (rm : romem) (f : RTL.fundef) :
    RTL.funsig (Constprop.transf_fundef rm f) = RTL.funsig f := by
  cases f <;> rfl

omit TRANSL [CompilerOptions] [SelectOp.SymbolRelocationOracle] in
/-- `Constpropproof.init_regs_lessdef`. -/
theorem init_regs_lessdef (rl : List reg) {vl₁ vl₂ : List Val}
    (hvals : Val.lessdef_list vl₁ vl₂) :
    regs_lessdef (RTL.init_regs vl₁ rl) (RTL.init_regs vl₂ rl) := by
  induction rl generalizing vl₁ vl₂ with
  | nil =>
      intro r
      simp only [RTL.init_regs, Regmap.gi]
      exact .lessdef_refl _
  | cons r rl ih =>
      cases hvals with
      | lessdef_list_nil =>
          intro r'
          simp only [RTL.init_regs, Regmap.gi]
          exact .lessdef_refl _
      | lessdef_list_cons hval htail =>
          exact set_reg_lessdef r _ _ _ _ hval (ih htail)

omit TRANSL [CompilerOptions] [SelectOp.SymbolRelocationOracle] in
private theorem find_funct_lessdef_eq {F V : Type} {g : Genv.T F V}
    {v v' : Val} {f : F} (hfind : Genv.find_funct g v = some f)
    (hless : Val.lessdef v v') : v' = v := by
  obtain ⟨b, hptr⟩ := Genv.find_funct_inv hfind
  subst v
  generalize hv' : v' = w at hless ⊢
  cases hless
  rfl

/-- `Constpropproof.transf_ros_correct`. -/
theorem transf_ros_correct (bc : block_classification) (rs : regset)
    (ae : aenv) (ros : Sum reg Ident) (f : RTL.fundef) (rs' : regset)
    (hgenv : genv_match bc (ge prog))
    (henv : ematch bc rs ae)
    (hfind : RTL.find_function (ge prog) ros rs = some f)
    (hregs : regs_lessdef rs rs') :
    ∃ cunit,
      RTL.find_function (tge tprog) (Constprop.transf_ros ae ros) rs' =
        some (Constprop.transf_fundef (romem_for cunit) f) ∧
      linkorder cunit prog := by
  cases ros with
  | inr id =>
      simp only [RTL.find_function, Constprop.transf_ros] at hfind ⊢
      rw [symbols_preserved prog tprog TRANSL id]
      cases hs : Genv.find_symbol (ge prog) id with
      | none => simp [hs] at hfind
      | some b =>
          simp only [hs] at hfind ⊢
          exact function_ptr_translated prog tprog TRANSL hfind
  | inl r =>
      have hsrc : Genv.find_funct (ge prog) (rs # r) = some f := hfind
      have hdefault :
          ∃ cunit,
            RTL.find_function (tge tprog) (.inl r) rs' =
              some (Constprop.transf_fundef (romem_for cunit) f) ∧
            linkorder cunit prog := by
        have heq : rs' # r = rs # r :=
          find_funct_lessdef_eq hsrc (hregs r)
        simp only [RTL.find_function]
        rw [heq]
        exact functions_translated prog tprog TRANSL hsrc
      cases ha : areg ae r
      all_goals try
        simpa [Constprop.transf_ros, ha] using hdefault
      case Ptr p =>
        cases p
        all_goals try
          simpa [Constprop.transf_ros, ha] using hdefault
        case Gl id ofs =>
          by_cases hofs : ofs = POfs.zero
          · subst ofs
            have hget : AE.get r ae = .Ptr (.Gl id POfs.zero) := by
              simpa only [areg] using ha
            have hless := ConstpropOpproof.match_G bc (ge prog) hgenv ae rs
              henv r id POfs.zero hget
            have heq : Genv.symbol_address (ge prog) id POfs.zero = rs # r :=
              find_funct_lessdef_eq hsrc hless
            obtain ⟨b, hptrval⟩ := Genv.find_funct_inv hsrc
            rw [hptrval] at heq
            cases hs : Genv.find_symbol (ge prog) id with
            | none => simp [Genv.symbol_address, hs] at heq
            | some b' =>
                simp only [Genv.symbol_address, hs] at heq
                injection heq with hb
                subst b'
                have hptr : Genv.find_funct_ptr (ge prog) b = some f := by
                  simpa only [hptrval,
                    Genv.find_funct_find_funct_ptr] using hsrc
                obtain ⟨cunit, hptr', hlink⟩ :=
                  function_ptr_translated prog tprog TRANSL hptr
                refine ⟨cunit, ?_, hlink⟩
                have heqzero : POfs.eq POfs.zero POfs.zero = true := by
                  native_decide
                simp only [Constprop.transf_ros, ha, heqzero,
                  if_true, RTL.find_function,
                  symbols_preserved prog tprog TRANSL id, hs]
                exact hptr'
          · have heq : POfs.eq ofs POfs.zero = false :=
              I64.eq_false ofs POfs.zero hofs
            simpa [Constprop.transf_ros, ha, heq] using hdefault

/-- `Constpropproof.const_for_result_correct`. -/
theorem const_for_result_correct (a : aval) (op : Operation)
    (bc : block_classification) (v : Val) (sp : Block) (m : Mem)
    (hconst : const_for_result a = some op)
    (hmatch : vmatch bc v a) (hstack : bc sp = .BCstack)
    (hgenv : genv_match bc (ge prog)) :
    ∃ v', eval_operation (tge tprog) (.Vptr sp POfs.zero) op [] m = some v' ∧
      Val.lessdef v v' := by
  obtain ⟨v', heval, hless⟩ :=
    ConstpropOpproof.const_for_result_correct bc (ge prog) hgenv sp hstack
      m a op v hconst hmatch
  refine ⟨v', ?_, hless⟩
  rw [eval_operation_preserved (ge prog) (tge tprog)
    (symbols_preserved prog tprog TRANSL)]
  exact heval

/-- `Constpropproof.match_pc`. -/
inductive match_pc (f : RTL.Function) (rs : regset) (m : Mem) :
    Nat → node → node → Prop where
  | match_pc_base (n : Nat) (pc : node) : match_pc f rs m n pc pc
  | match_pc_nop (n : Nat) (pc s pcx : node)
      (hcode : PTree.get pc f.fn_code = some (.Inop s))
      (hmatch : match_pc f rs m n s pcx) :
      match_pc f rs m (n + 1) pc pcx
  | match_pc_cond (n : Nat) (pc : node) (cond : Condition)
      (args : List reg) (s₁ s₂ pcx : node)
      (hcode : PTree.get pc f.fn_code = some (.Icond cond args s₁ s₂))
      (hmatch : ∀ b,
        eval_condition cond (rs ## args) m = some b →
        match_pc f rs m n (if b then s₁ else s₂) pcx) :
      match_pc f rs m (n + 1) pc pcx

omit TRANSL [SelectOp.SymbolRelocationOracle] in
/-- `Constpropproof.match_successor_rec`. -/
theorem match_successor_rec (f : RTL.Function) (rs : regset) (m : Mem)
    (bc : block_classification) (ae : aenv)
    (henv : ematch bc rs ae) :
    ∀ n pc, match_pc f rs m n pc (Constprop.successor_rec n f ae pc) := by
  intro n
  induction n with
  | zero =>
      intro pc
      exact .match_pc_base 0 pc
  | succ n ih =>
      intro pc
      simp only [Constprop.successor_rec]
      cases hcode : PTree.get pc f.fn_code with
      | none => exact .match_pc_base (n + 1) pc
      | some instr =>
          cases instr with
          | Inop succ =>
              exact .match_pc_nop n pc succ
                (Constprop.successor_rec n f ae succ) hcode (ih succ)
          | Icond cond args s₁ s₂ =>
              cases hresolve : resolve_branch
                  (eval_static_condition cond (aregs ae args)) with
              | none =>
                  simpa only [hresolve] using
                    (match_pc.match_pc_base (f := f) (rs := rs) (m := m)
                      (n + 1) pc)
              | some b =>
                  have hbranch : ∀ b',
                      eval_condition cond (rs ## args) m = some b' →
                      match_pc f rs m n (if b' then s₁ else s₂)
                        (Constprop.successor_rec n f ae
                          (if b then s₁ else s₂)) := by
                    intro b' heval
                    have hstatic :
                        cmatch (some b')
                          (eval_static_condition cond (aregs ae args)) := by
                      rw [← heval]
                      exact eval_static_condition_sound bc cond (rs ## args) m
                        (aregs ae args) (aregs_sound args henv)
                    have hb : b = b' := resolve_branch_sound hstatic hresolve
                    subst b'
                    exact ih (if b then s₁ else s₂)
                  simpa only [hresolve] using
                    (match_pc.match_pc_cond n pc cond args s₁ s₂
                      (Constprop.successor_rec n f ae
                        (if b then s₁ else s₂)) hcode hbranch)
          | Iop op args res succ =>
              exact .match_pc_base (n + 1) pc
          | Iload chunk addr args dst succ =>
              exact .match_pc_base (n + 1) pc
          | Istore chunk addr args src succ =>
              exact .match_pc_base (n + 1) pc
          | Icall sig ros args res succ =>
              exact .match_pc_base (n + 1) pc
          | Itailcall sig ros args =>
              exact .match_pc_base (n + 1) pc
          | Ibuiltin ef args res succ =>
              exact .match_pc_base (n + 1) pc
          | Ijumptable arg table =>
              exact .match_pc_base (n + 1) pc
          | Ireturn res =>
              exact .match_pc_base (n + 1) pc

omit TRANSL [SelectOp.SymbolRelocationOracle] in
/-- `Constpropproof.match_successor`. -/
theorem match_successor (f : RTL.Function) (rs : regset) (m : Mem)
    (bc : block_classification) (ae : aenv) (pc : node)
    (henv : ematch bc rs ae) :
    match_pc f rs m Constprop.num_iter pc (Constprop.successor f ae pc) := by
  exact match_successor_rec f rs m bc ae henv Constprop.num_iter pc

omit TRANSL [CompilerOptions] [SelectOp.SymbolRelocationOracle] in
private theorem vmatch_I_eq {bc : block_classification} {v : Val} {n : Int32}
    (h : vmatch bc v (.I n)) : v = .Vint n := by
  cases h
  rfl

omit TRANSL [CompilerOptions] [SelectOp.SymbolRelocationOracle] in
private theorem vmatch_L_eq {bc : block_classification} {v : Val} {n : Int64}
    (h : vmatch bc v (.L n)) : v = .Vlong n := by
  cases h
  rfl

omit TRANSL [CompilerOptions] [SelectOp.SymbolRelocationOracle] in
private theorem vmatch_F_eq {bc : block_classification} {v : Val} {n : Float}
    (h : vmatch bc v (.F n)) : v = .Vfloat n := by
  cases h
  rfl

omit TRANSL [CompilerOptions] [SelectOp.SymbolRelocationOracle] in
private theorem vmatch_FS_eq {bc : block_classification} {v : Val}
    {n : Float32'} (h : vmatch bc v (.FS n)) : v = .Vsingle n := by
  cases h
  rfl

omit TRANSL [SelectOp.SymbolRelocationOracle] in
/-- `Constpropproof.builtin_arg_reduction_correct`. -/
theorem builtin_arg_reduction_correct (bc : block_classification)
    (sp : Block) (m : Mem) (rs : regset) (ae : aenv)
    (henv : ematch bc rs ae) {a : BuiltinArg reg} {v : Val}
    (heval : EvalBuiltinArg (Genv.to_senv (ge prog))
      (fun r => rs # r) (.Vptr sp POfs.zero) m a v) :
    EvalBuiltinArg (Genv.to_senv (ge prog))
      (fun r => rs # r) (.Vptr sp POfs.zero) m
      (Constprop.builtin_arg_reduction ae a) v := by
  induction heval with
  | eval_BA x =>
      have hmatch := henv x
      change vmatch bc (rs # x) (areg ae x) at hmatch
      cases ha : areg ae x
      all_goals try
        simpa [Constprop.builtin_arg_reduction, ha] using
          (EvalBuiltinArg.eval_BA (ge := Genv.to_senv (ge prog))
            (e := fun r => rs # r) (sp := .Vptr sp POfs.zero) (m := m) x)
      case I n =>
          have hv : rs # x = .Vint n :=
            vmatch_I_eq (bc := bc) (by simpa only [ha] using hmatch)
          rw [hv]
          simp only [Constprop.builtin_arg_reduction, ha]
          exact .eval_BA_int n
      case L n =>
          have hv : rs # x = .Vlong n :=
            vmatch_L_eq (bc := bc) (by simpa only [ha] using hmatch)
          rw [hv]
          simp only [Constprop.builtin_arg_reduction, ha]
          exact .eval_BA_long n
      case F n =>
          cases hgen : generate_float_constants ()
          · simpa [Constprop.builtin_arg_reduction, ha, hgen] using
              (EvalBuiltinArg.eval_BA (ge := Genv.to_senv (ge prog))
                (e := fun r => rs # r) (sp := .Vptr sp POfs.zero) (m := m) x)
          · have hv : rs # x = .Vfloat n :=
              vmatch_F_eq (bc := bc) (by simpa only [ha] using hmatch)
            rw [hv]
            simp only [Constprop.builtin_arg_reduction, ha, hgen, if_true]
            exact .eval_BA_float n
      case FS n =>
          cases hgen : generate_float_constants ()
          · simpa [Constprop.builtin_arg_reduction, ha, hgen] using
              (EvalBuiltinArg.eval_BA (ge := Genv.to_senv (ge prog))
                (e := fun r => rs # r) (sp := .Vptr sp POfs.zero) (m := m) x)
          · have hv : rs # x = .Vsingle n :=
              vmatch_FS_eq (bc := bc) (by simpa only [ha] using hmatch)
            rw [hv]
            simp only [Constprop.builtin_arg_reduction, ha, hgen, if_true]
            exact .eval_BA_single n
  | eval_BA_int n => exact .eval_BA_int n
  | eval_BA_long n => exact .eval_BA_long n
  | eval_BA_float n => exact .eval_BA_float n
  | eval_BA_single n => exact .eval_BA_single n
  | eval_BA_loadstack chunk ofs value hload =>
      exact .eval_BA_loadstack chunk ofs value hload
  | eval_BA_addrstack ofs => exact .eval_BA_addrstack ofs
  | eval_BA_loadglobal chunk id ofs value hload =>
      exact .eval_BA_loadglobal chunk id ofs value hload
  | eval_BA_addrglobal id ofs => exact .eval_BA_addrglobal id ofs
  | eval_BA_addptr a₁ a₂ v₁ v₂ h₁ h₂ ih₁ ih₂ =>
      exact .eval_BA_addptr _ _ _ _ ih₁ ih₂
  | eval_BA_splitlong hi lo vhi vlo hhi hlo ihhi ihlo =>
      simp only [Constprop.builtin_arg_reduction]
      generalize hredhi : Constprop.builtin_arg_reduction ae hi = hi' at ihhi
      generalize hredlo : Constprop.builtin_arg_reduction ae lo = lo' at ihlo
      cases hi' <;> cases lo'
      all_goals first
        | (rename_i nhi nlo
           cases ihhi
           cases ihlo
           exact .eval_BA_long (I64.ofwords nhi nlo))
        | exact .eval_BA_splitlong _ _ _ _ ihhi ihlo

omit TRANSL [SelectOp.SymbolRelocationOracle] in
/-- `Constpropproof.builtin_arg_strength_reduction_correct`. -/
theorem builtin_arg_strength_reduction_correct (bc : block_classification)
    (sp : Block) (m : Mem) (rs : regset) (ae : aenv)
    (a : BuiltinArg reg) (v : Val) (c : BuiltinArgConstraint)
    (henv : ematch bc rs ae)
    (heval : EvalBuiltinArg (Genv.to_senv (ge prog))
      (fun r => rs # r) (.Vptr sp POfs.zero) m a v) :
    EvalBuiltinArg (Genv.to_senv (ge prog))
      (fun r => rs # r) (.Vptr sp POfs.zero) m
      (Constprop.builtin_arg_strength_reduction ae a c) v := by
  unfold Constprop.builtin_arg_strength_reduction
  cases hok : builtin_arg_ok (Constprop.builtin_arg_reduction ae a) c
  · simp only [hok, Bool.false_eq_true, if_false]
    exact heval
  · simp only [hok, if_true]
    exact builtin_arg_reduction_correct prog bc sp m rs ae henv heval

omit TRANSL [SelectOp.SymbolRelocationOracle] in
/-- `Constpropproof.builtin_args_strength_reduction_correct`. -/
theorem builtin_args_strength_reduction_correct (bc : block_classification)
    (sp : Block) (m : Mem) (rs : regset) (ae : aenv)
    (henv : ematch bc rs ae) {al : List (BuiltinArg reg)} {vl : List Val}
    (heval : EvalBuiltinArgs (Genv.to_senv (ge prog))
      (fun r => rs # r) (.Vptr sp POfs.zero) m al vl) (cl : List BuiltinArgConstraint) :
    EvalBuiltinArgs (Genv.to_senv (ge prog))
      (fun r => rs # r) (.Vptr sp POfs.zero) m
      (Constprop.builtin_args_strength_reduction ae al cl) vl := by
  induction heval generalizing cl with
  | nil => exact .nil
  | cons ha ht ih =>
      exact .cons
        (builtin_arg_strength_reduction_correct prog bc sp m rs ae
          _ _ (cl.headD .OK_default) henv ha)
        (ih cl.tail)

omit TRANSL [SelectOp.SymbolRelocationOracle] in
/-- `Constpropproof.debug_strength_reduction_correct`. -/
theorem debug_strength_reduction_correct (bc : block_classification)
    (sp : Block) (m : Mem) (rs : regset) (ae : aenv)
    (henv : ematch bc rs ae) {al : List (BuiltinArg reg)} {vl : List Val}
    (heval : EvalBuiltinArgs (Genv.to_senv (ge prog))
      (fun r => rs # r) (.Vptr sp POfs.zero) m al vl) :
    ∃ vl', EvalBuiltinArgs (Genv.to_senv (ge prog))
      (fun r => rs # r) (.Vptr sp POfs.zero) m
      (Constprop.debug_strength_reduction ae al) vl' := by
  induction heval with
  | nil => exact ⟨[], .nil⟩
  | @cons a v al vl ha ht ih =>
      obtain ⟨vl', ht'⟩ := ih
      have hred := builtin_arg_reduction_correct prog bc sp m rs ae henv ha
      generalize harg : Constprop.builtin_arg_reduction ae a = a' at hred
      simp only [Constprop.debug_strength_reduction]
      rw [harg]
      cases a <;> cases a'
      all_goals first
        | exact ⟨v :: v :: vl', .cons hred (.cons ha ht')⟩
        | exact ⟨v :: vl', .cons ha ht'⟩

omit TRANSL [SelectOp.SymbolRelocationOracle] in
/-- `Constpropproof.builtin_strength_reduction_correct`. -/
theorem builtin_strength_reduction_correct [ExternalCalls]
    (sp : Block) (bc : block_classification) (ae : aenv) (rs : regset)
    (ef : ExternalFunction) (args : List (BuiltinArg reg))
    (vargs : List Val) (m : Mem) (t : Trace) (vres : Val) (m' : Mem)
    (henv : ematch bc rs ae)
    (hargs : EvalBuiltinArgs (Genv.to_senv (ge prog))
      (fun r => rs # r) (.Vptr sp POfs.zero) m args vargs)
    (hcall : external_call ef (Genv.to_senv (ge prog))
      vargs m t vres m') :
    ∃ vargs',
      EvalBuiltinArgs (Genv.to_senv (ge prog))
        (fun r => rs # r) (.Vptr sp POfs.zero) m
        (Constprop.builtin_strength_reduction ae ef args) vargs' ∧
      external_call ef (Genv.to_senv (ge prog)) vargs' m t vres m' := by
  have hdefault : ∀ cl,
      ∃ vargs',
        EvalBuiltinArgs (Genv.to_senv (ge prog))
          (fun r => rs # r) (.Vptr sp POfs.zero) m
          (Constprop.builtin_args_strength_reduction ae args cl) vargs' ∧
        external_call ef (Genv.to_senv (ge prog)) vargs' m t vres m' := by
    intro cl
    exact ⟨vargs,
      builtin_args_strength_reduction_correct prog bc sp m rs ae henv hargs cl,
      hcall⟩
  unfold Constprop.builtin_strength_reduction
  cases ef
  all_goals try exact hdefault _
  case EF_debug kind text targs =>
      obtain ⟨vargs', hargs'⟩ :=
        debug_strength_reduction_correct prog bc sp m rs ae henv hargs
      refine ⟨vargs', hargs', ?_⟩
      cases hcall
      exact .intro vargs' m

omit TRANSL in
/-- `Constpropproof.match_stackframes`. -/
inductive match_stackframes : RTL.Stackframe → RTL.Stackframe → Prop where
  | match_stackframe_intro (res : reg) (sp : Val) (pc : node)
      (rs : regset) (f : RTL.Function) (rs' : regset) (cunit : RTL.program)
      (hlink : linkorder cunit prog)
      (hregs : regs_lessdef rs rs') :
      match_stackframes (.Stackframe res f sp pc rs)
        (.Stackframe res
          (Constprop.transf_function (romem_for cunit) f) sp pc rs')

omit TRANSL in
/-- `Constpropproof.match_states`. -/
inductive match_states : Nat → RTL.State → RTL.State → Prop where
  | match_states_intro (s : List RTL.Stackframe) (sp : Val) (pc : node)
      (rs : regset) (m : Mem) (f : RTL.Function)
      (s' : List RTL.Stackframe) (pc' : node) (rs' : regset) (m' : Mem)
      (cunit : RTL.program) (n : Nat)
      (hlink : linkorder cunit prog)
      (hstacks : ListForall2 (match_stackframes prog) s s')
      (hpc : match_pc f rs m n pc pc')
      (hregs : regs_lessdef rs rs')
      (hmem : Mem.extends m m') :
      match_states n (.State s f sp pc rs m)
        (.State s' (Constprop.transf_function (romem_for cunit) f)
          sp pc' rs' m')
  | match_states_call (s : List RTL.Stackframe) (f : RTL.fundef)
      (args : List Val) (m : Mem) (s' : List RTL.Stackframe)
      (args' : List Val) (m' : Mem) (cunit : RTL.program)
      (hlink : linkorder cunit prog)
      (hstacks : ListForall2 (match_stackframes prog) s s')
      (hargs : Val.lessdef_list args args')
      (hmem : Mem.extends m m') :
      match_states 0 (.Callstate s f args m)
        (.Callstate s' (Constprop.transf_fundef (romem_for cunit) f) args' m')
  | match_states_return (s : List RTL.Stackframe) (v : Val) (m : Mem)
      (s' : List RTL.Stackframe) (v' : Val) (m' : Mem)
      (hstacks : ListForall2 (match_stackframes prog) s s')
      (hres : Val.lessdef v v')
      (hmem : Mem.extends m m')
      (hstacks' : ListForall2 (match_stackframes prog) s s') :
      match_states 0 (.Returnstate s v m) (.Returnstate s' v' m')

omit TRANSL in
/-- `Constpropproof.match_states_succ`. -/
theorem match_states_succ (s : List RTL.Stackframe) (f : RTL.Function)
    (sp : Val) (pc : node) (rs : regset) (m : Mem)
    (s' : List RTL.Stackframe) (rs' : regset) (m' : Mem)
    (cunit : RTL.program) (hlink : linkorder cunit prog)
    (hstacks : ListForall2 (match_stackframes prog) s s')
    (hregs : regs_lessdef rs rs') (hmem : Mem.extends m m') :
    match_states prog 0 (.State s f sp pc rs m)
      (.State s' (Constprop.transf_function (romem_for cunit) f)
        sp pc rs' m') := by
  exact .match_states_intro s sp pc rs m f s' pc rs' m' cunit 0 hlink
    hstacks (.match_pc_base 0 pc) hregs hmem

omit TRANSL in
/-- `Constpropproof.transf_instr_at`. -/
theorem transf_instr_at (rm : romem) (f : RTL.Function) (pc : node)
    (i : RTL.Instruction) (hcode : PTree.get pc f.fn_code = some i) :
    PTree.get pc (Constprop.transf_function rm f).fn_code =
      some (Constprop.transf_instr f (ValueAnalysis.analyze rm f) rm pc i) := by
  change PTree.get pc
    (PTree.map (Constprop.transf_instr f (ValueAnalysis.analyze rm f) rm)
      f.fn_code) = _
  rw [PTree.gmap, hcode]
  rfl

/-- `Constpropproof.transf_step_correct`. -/
theorem transf_step_correct [ExternalCalls]
    {s₁ s₂ : RTL.State} {t : Trace}
    (hstep : RTL.Step (Genv.globalenv prog) s₁ t s₂) :
    ∀ (n₁ : Nat) (s₁' : RTL.State),
      sound_state prog s₁ →
      match_states prog n₁ s₁ s₁' →
      (∃ n₂ s₂', RTL.Step (Genv.globalenv tprog) s₁' t s₂' ∧
        match_states prog n₂ s₂ s₂') ∨
      (∃ n₂, n₂ < n₁ ∧ t = E0 ∧ match_states prog n₂ s₂ s₁') := by
  intro n₁ s₁' hsound hmatch
  cases hstep <;> cases hmatch
  case exec_Inop.match_states_intro =>
    rename_i n s f sp pc rs m succ hcode s' pc' rs' m' cunit hlink
      hstacks hregs hmem hpc
    cases hpc with
    | match_pc_base =>
        have htcode := transf_instr_at (romem_for cunit) f pc (.Inop succ) hcode
        have htcode' : PTree.get pc
            (Constprop.transf_function (romem_for cunit) f).fn_code =
              some (.Inop succ) := by
          cases han : PMap.get pc (analyze (romem_for cunit) f) <;>
            simpa [Constprop.transf_instr, han] using htcode
        exact .inl ⟨0,
          .State s' (Constprop.transf_function (romem_for cunit) f) sp succ rs' m',
          .exec_Inop _ _ _ _ _ _ _ htcode',
          match_states_succ prog s f sp succ rs m s' rs' m' cunit hlink
            hstacks hregs hmem⟩
    | match_pc_nop n pc s pcx hcode' hpc' =>
        have hs : s = succ := by simp_all
        subst s
        exact .inr ⟨n, by omega, rfl,
          .match_states_intro _ _ _ _ _ _ _ _ _ _ _ _ hlink hstacks hpc'
            hregs hmem⟩
    | match_pc_cond => simp_all
  case exec_Iop.match_states_intro =>
    rename_i n s f sp pc rs m op args res succ v hcode heval s' pc' rs' m'
      cunit hlink hstacks hregs hmem hpc
    have hsbase := sound_state_inv prog _ cunit hsound hlink
    cases hsbase with
    | sound_regular_state _ _ stackBlock _ _ _ ae am bc hstack han henv hrom
        hmm hgenv hstackBlock =>
      cases hpc with
      | match_pc_base =>
          let a := eval_static_operation op (aregs ae args)
          let ae' := AE.set res a ae
          have hvmatch : vmatch bc v a :=
            eval_static_operation_sound bc (Genv.globalenv prog) hgenv
              stackBlock hstackBlock op (rs ## args) m v (aregs ae args)
              heval (aregs_sound args henv)
          have henv' : ematch bc (rs # res <- v) ae' :=
            ematch_update henv hvmatch
          have htcode := transf_instr_at (romem_for cunit) f pc
            (.Iop op args res succ) hcode
          simp only [Constprop.transf_instr, han] at htcode
          cases hconst : const_for_result a with
          | some cop =>
              have htcode' : PTree.get pc
                  (Constprop.transf_function (romem_for cunit) f).fn_code =
                    some (.Iop cop [] res (Constprop.successor f ae' succ)) := by
                simpa [a, ae', hconst] using htcode
              obtain ⟨v', heval', hval⟩ := const_for_result_correct
                prog tprog TRANSL a cop bc v stackBlock m hconst hvmatch
                  hstackBlock hgenv
              obtain ⟨v'', heval'', hval'⟩ := eval_operation_lessdef
                (.lessdef_list_nil) hmem heval'
              apply Or.inl
              refine ⟨Constprop.num_iter,
                .State s' (Constprop.transf_function (romem_for cunit) f)
                  (.Vptr stackBlock POfs.zero) (Constprop.successor f ae' succ)
                  (rs' # res <- v'') m', ?_, ?_⟩
              · exact .exec_Iop s' _ _ pc rs' m' cop [] res _ v'' htcode'
                  heval''
              · exact .match_states_intro s (.Vptr stackBlock POfs.zero) succ
                  (rs # res <- v) m f s' (Constprop.successor f ae' succ)
                  (rs' # res <- v'') m' cunit Constprop.num_iter hlink hstacks
                  (match_successor f (rs # res <- v) m bc ae' succ henv')
                  (set_reg_lessdef res v v'' rs rs'
                    (Val.lessdef_trans v v' v'' hval hval') hregs) hmem
          | none =>
              have hstrength := ConstpropOpproof.op_strength_reduction_correct
                bc (Genv.globalenv prog) hgenv stackBlock hstackBlock ae rs m henv
                  op args (aregs ae args) v rfl heval
              cases hred : op_strength_reduction op args (aregs ae args) with
              | mk op' args' =>
                rw [hred] at hstrength
                obtain ⟨v', heval', hval⟩ := hstrength
                obtain ⟨v'', heval'', hval'⟩ := eval_operation_lessdef
                  (regs_lessdef_regs rs rs' hregs args') hmem heval'
                have hevalTarget : eval_operation (Genv.globalenv tprog)
                    (.Vptr stackBlock POfs.zero) op' (rs' ## args') m' =
                      some v'' := by
                  rw [eval_operation_preserved (Genv.globalenv prog)
                    (Genv.globalenv tprog)
                    (symbols_preserved prog tprog TRANSL)]
                  exact heval''
                have htcode' : PTree.get pc
                    (Constprop.transf_function (romem_for cunit) f).fn_code =
                      some (.Iop op' args' res
                        (Constprop.successor f ae' succ)) := by
                  simpa [a, ae', hconst, hred] using htcode
                apply Or.inl
                refine ⟨Constprop.num_iter,
                  .State s' (Constprop.transf_function (romem_for cunit) f)
                    (.Vptr stackBlock POfs.zero) (Constprop.successor f ae' succ)
                    (rs' # res <- v'') m', ?_, ?_⟩
                · exact .exec_Iop s' _ _ pc rs' m' op' args' res _ v''
                    htcode' hevalTarget
                · exact .match_states_intro s (.Vptr stackBlock POfs.zero)
                    succ (rs # res <- v) m f s'
                    (Constprop.successor f ae' succ) (rs' # res <- v'') m'
                    cunit Constprop.num_iter hlink hstacks
                    (match_successor f (rs # res <- v) m bc ae' succ henv')
                    (set_reg_lessdef res v v'' rs rs'
                      (Val.lessdef_trans v v' v'' hval hval') hregs) hmem
      | match_pc_nop => simp_all
      | match_pc_cond => simp_all
  case exec_Iload.match_states_intro =>
    rename_i n s f sp pc rs m chunk addr args dst succ a v hcode haddr hload
      s' pc' rs' m' cunit hlink hstacks hregs hmem hpc
    have hsbase := sound_state_inv prog _ cunit hsound hlink
    cases hsbase with
    | sound_regular_state _ _ stackBlock _ _ _ ae am bc hstack han henv hrom
        hmm hgenv hstackBlock =>
      cases hpc with
      | match_pc_base =>
          let aa := eval_static_addressing addr (aregs ae args)
          have ha : vmatch bc a aa :=
            eval_static_addressing_sound bc (Genv.globalenv prog) hgenv
              stackBlock hstackBlock addr (rs ## args) a (aregs ae args)
              haddr (aregs_sound args henv)
          let av := ValueDomain.loadv chunk (romem_for cunit) am aa
          have hv : vmatch bc v av := loadv_sound hload hrom hmm ha
          have htcode := transf_instr_at (romem_for cunit) f pc
            (.Iload chunk addr args dst succ) hcode
          simp only [Constprop.transf_instr, han] at htcode
          cases hconst : const_for_result av with
          | some cop =>
              have htcode' : PTree.get pc
                  (Constprop.transf_function (romem_for cunit) f).fn_code =
                    some (.Iop cop [] dst succ) := by
                simpa [aa, av, hconst] using htcode
              obtain ⟨v', heval', hval⟩ := const_for_result_correct
                prog tprog TRANSL av cop bc v stackBlock m hconst hv
                  hstackBlock hgenv
              obtain ⟨v'', heval'', hval'⟩ := eval_operation_lessdef
                (.lessdef_list_nil) hmem heval'
              apply Or.inl
              refine ⟨0,
                .State s' (Constprop.transf_function (romem_for cunit) f)
                  (.Vptr stackBlock POfs.zero) succ (rs' # dst <- v'') m',
                ?_, ?_⟩
              · exact .exec_Iop s' _ _ pc rs' m' cop [] dst succ v'' htcode'
                  heval''
              · exact match_states_succ prog s f (.Vptr stackBlock POfs.zero)
                  succ (rs # dst <- v) m s' (rs' # dst <- v'') m' cunit hlink
                  hstacks (set_reg_lessdef dst v v'' rs rs'
                    (Val.lessdef_trans v v' v'' hval hval') hregs) hmem
          | none =>
              have hstrength :=
                ConstpropOpproof.addr_strength_reduction_correct bc
                  (Genv.globalenv prog) hgenv stackBlock hstackBlock ae rs henv
                  addr args (aregs ae args) a rfl haddr
              cases hred : addr_strength_reduction addr args (aregs ae args) with
              | mk addr' args' =>
                rw [hred] at hstrength
                obtain ⟨a', haddr', hadd⟩ := hstrength
                obtain ⟨a'', haddr'', hadd'⟩ := eval_addressing_lessdef
                  (regs_lessdef_regs rs rs' hregs args') haddr'
                have haddrTarget : eval_addressing (Genv.globalenv tprog)
                    (.Vptr stackBlock POfs.zero) addr' (rs' ## args') =
                      some a'' := by
                  rw [eval_addressing_preserved (Genv.globalenv prog)
                    (Genv.globalenv tprog)
                    (symbols_preserved prog tprog TRANSL)]
                  exact haddr''
                obtain ⟨v', hload', hval⟩ := Mem.loadv_extends hmem hload
                  (Val.lessdef_trans a a' a'' hadd hadd')
                have htcode' : PTree.get pc
                    (Constprop.transf_function (romem_for cunit) f).fn_code =
                      some (.Iload chunk addr' args' dst succ) := by
                  simpa [aa, av, hconst, hred] using htcode
                apply Or.inl
                refine ⟨0,
                  .State s' (Constprop.transf_function (romem_for cunit) f)
                    (.Vptr stackBlock POfs.zero) succ (rs' # dst <- v') m',
                  ?_, ?_⟩
                · exact .exec_Iload s' _ _ pc rs' m' chunk addr' args' dst
                    succ a'' v' htcode' haddrTarget hload'
                · exact match_states_succ prog s f
                    (.Vptr stackBlock POfs.zero) succ (rs # dst <- v) m s'
                    (rs' # dst <- v') m' cunit hlink hstacks
                    (set_reg_lessdef dst v v' rs rs' hval hregs) hmem
      | match_pc_nop => simp_all
      | match_pc_cond => simp_all
  case exec_Istore.match_states_intro =>
    rename_i n s f sp pc rs m chunk addr args src succ a m₂ hcode haddr
      hstore s' pc' rs' m' cunit hlink hstacks hregs hmem hpc
    have hsbase := sound_state_inv prog _ cunit hsound hlink
    cases hsbase with
    | sound_regular_state _ _ stackBlock _ _ _ ae am bc hstack han henv hrom
        hmm hgenv hstackBlock =>
      cases hpc with
      | match_pc_base =>
          have hstrength :=
            ConstpropOpproof.addr_strength_reduction_correct bc
              (Genv.globalenv prog) hgenv stackBlock hstackBlock ae rs henv
              addr args (aregs ae args) a rfl haddr
          cases hred : addr_strength_reduction addr args (aregs ae args) with
          | mk addr' args' =>
            rw [hred] at hstrength
            obtain ⟨a', haddr', hadd⟩ := hstrength
            obtain ⟨a'', haddr'', hadd'⟩ := eval_addressing_lessdef
              (regs_lessdef_regs rs rs' hregs args') haddr'
            have haddrTarget : eval_addressing (Genv.globalenv tprog)
                (.Vptr stackBlock POfs.zero) addr' (rs' ## args') =
                  some a'' := by
              rw [eval_addressing_preserved (Genv.globalenv prog)
                (Genv.globalenv tprog)
                (symbols_preserved prog tprog TRANSL)]
              exact haddr''
            obtain ⟨m₂', hstore', hmem'⟩ := Mem.storev_extends hmem hstore
              (Val.lessdef_trans a a' a'' hadd hadd') (hregs src)
            have htcode := transf_instr_at (romem_for cunit) f pc
              (.Istore chunk addr args src succ) hcode
            have htcode' : PTree.get pc
                (Constprop.transf_function (romem_for cunit) f).fn_code =
                  some (.Istore chunk addr' args' src succ) := by
              simpa [Constprop.transf_instr, han, hred] using htcode
            apply Or.inl
            refine ⟨0,
              .State s' (Constprop.transf_function (romem_for cunit) f)
                (.Vptr stackBlock POfs.zero) succ rs' m₂', ?_, ?_⟩
            · exact .exec_Istore s' _ _ pc rs' m' chunk addr' args' src succ
                a'' m₂' htcode' haddrTarget hstore'
            · exact match_states_succ prog s f (.Vptr stackBlock POfs.zero)
                succ rs m₂ s' rs' m₂' cunit hlink hstacks hregs hmem'
      | match_pc_nop => simp_all
      | match_pc_cond => simp_all
  case exec_Icall.match_states_intro =>
    rename_i n s f sp pc rs m sig ros args res succ fd hcode hfind hsig s'
      pc' rs' m' cunit hlink hstacks hregs hmem hpc
    have hsbase := sound_state_inv prog _ cunit hsound hlink
    cases hsbase with
    | sound_regular_state _ _ stackBlock _ _ _ ae am bc hstack han henv hrom
        hmm hgenv hstackBlock =>
      cases hpc with
      | match_pc_base =>
          obtain ⟨cunit', hfind', hlink'⟩ := transf_ros_correct
            prog tprog TRANSL bc rs ae ros fd rs' hgenv henv hfind hregs
          have htcode := transf_instr_at (romem_for cunit) f pc
            (.Icall sig ros args res succ) hcode
          have htcode' : PTree.get pc
              (Constprop.transf_function (romem_for cunit) f).fn_code =
                some (.Icall sig (Constprop.transf_ros ae ros) args res succ) := by
            simpa [Constprop.transf_instr, han] using htcode
          apply Or.inl
          refine ⟨0,
            .Callstate
              (.Stackframe res (Constprop.transf_function (romem_for cunit) f)
                (.Vptr stackBlock POfs.zero) succ rs' :: s')
              (Constprop.transf_fundef (romem_for cunit') fd) (rs' ## args) m',
            ?_, ?_⟩
          · exact .exec_Icall s' _ (.Vptr stackBlock POfs.zero) pc rs' m'
              sig (Constprop.transf_ros ae ros) args res succ _ htcode' hfind'
              ((sig_function_translated (romem_for cunit') fd).trans hsig)
          · exact .match_states_call
              (.Stackframe res f (.Vptr stackBlock POfs.zero) succ rs :: s)
              fd (rs ## args) m
              (.Stackframe res (Constprop.transf_function (romem_for cunit) f)
                (.Vptr stackBlock POfs.zero) succ rs' :: s')
              (rs' ## args) m' cunit' hlink'
              (.cons (.match_stackframe_intro res (.Vptr stackBlock POfs.zero)
                succ rs f rs' cunit hlink hregs) hstacks)
              (regs_lessdef_regs rs rs' hregs args) hmem
      | match_pc_nop => simp_all
      | match_pc_cond => simp_all
  case exec_Itailcall.match_states_intro =>
    rename_i n s f stackBlock pc rs m sig ros args fd m₂ hcode hfind hsig
      hfree s' pc' rs' m' cunit hlink hstacks hregs hmem hpc
    have hsbase := sound_state_inv prog _ cunit hsound hlink
    cases hsbase with
    | sound_regular_state _ _ _ _ _ _ ae am bc hstack han henv hrom hmm
        hgenv hstackBlock =>
      cases hpc with
      | match_pc_base =>
          obtain ⟨m₂', hfree', hmem'⟩ := Mem.free_parallel_extends hmem hfree
          obtain ⟨cunit', hfind', hlink'⟩ := transf_ros_correct
            prog tprog TRANSL bc rs ae ros fd rs' hgenv henv hfind hregs
          have htcode := transf_instr_at (romem_for cunit) f pc
            (.Itailcall sig ros args) hcode
          have htcode' : PTree.get pc
              (Constprop.transf_function (romem_for cunit) f).fn_code =
                some (.Itailcall sig (Constprop.transf_ros ae ros) args) := by
            simpa [Constprop.transf_instr, han] using htcode
          apply Or.inl
          refine ⟨0,
            .Callstate s' (Constprop.transf_fundef (romem_for cunit') fd)
              (rs' ## args) m₂', ?_, ?_⟩
          · exact .exec_Itailcall s' _ stackBlock pc rs' m' sig
              (Constprop.transf_ros ae ros) args _ m₂' htcode' hfind'
              ((sig_function_translated (romem_for cunit') fd).trans hsig)
              hfree'
          · exact .match_states_call s fd (rs ## args) m₂ s' (rs' ## args)
              m₂' cunit' hlink' hstacks
              (regs_lessdef_regs rs rs' hregs args) hmem'
      | match_pc_nop => simp_all
      | match_pc_cond => simp_all
  case exec_Ibuiltin.match_states_intro =>
    rename_i oracle ext s f sp pc rs m ef args res succ vargs vres m₂ hcode
      hargs hext s' pc' rs' m' cunit hlink hstacks hregs hmem hpc
    have hsbase := sound_state_inv prog _ cunit hsound hlink
    cases hsbase with
    | sound_regular_state _ _ stackBlock _ _ _ ae am bc hstack han henv hrom
        hmm hgenv hstackBlock =>
      cases hpc with
      | match_pc_base =>
          have htcode := transf_instr_at (romem_for cunit) f pc
            (.Ibuiltin ef args res succ) hcode
          have hdefault
              (htcodeDefault : PTree.get pc
                (Constprop.transf_function (romem_for cunit) f).fn_code =
                  some (.Ibuiltin ef
                    (Constprop.builtin_strength_reduction ae ef args) res succ)) :
              (∃ n₂ s₂', RTL.Step (Genv.globalenv tprog)
                  (.State s' (Constprop.transf_function (romem_for cunit) f)
                    (.Vptr stackBlock POfs.zero) pc rs' m') t s₂' ∧
                match_states prog n₂
                  (.State s f (.Vptr stackBlock POfs.zero) succ
                    (regmap_setres res vres rs) m₂) s₂') := by
            obtain ⟨vargs', hargs', hext'⟩ :=
              builtin_strength_reduction_correct prog stackBlock bc ae rs ef
                args vargs m t vres m₂ henv hargs hext
            obtain ⟨vargs'', hargs'', hargsLess⟩ :=
              eval_builtin_args_lessdef hregs hmem hargs'
            obtain ⟨vres', m₂', hext'', hres, hmem', _⟩ :=
              external_call_mem_extends ef
                (Genv.to_senv (Genv.globalenv prog)) vargs' m t vres m₂
                m' vargs'' hext' hmem hargsLess
            have hargsTarget : EvalBuiltinArgs
                (Genv.to_senv (Genv.globalenv tprog)) (fun r => rs' # r)
                (.Vptr stackBlock POfs.zero) m'
                (Constprop.builtin_strength_reduction ae ef args) vargs'' :=
              eval_builtin_args_preserved
                (symbols_preserved prog tprog TRANSL) hargs''
            have hextTarget : external_call ef
                (Genv.to_senv (Genv.globalenv tprog)) vargs'' m' t vres'
                  m₂' :=
              external_call_symbols_preserved ef _ _ _ _ _ _ _
                (senv_preserved prog tprog TRANSL) hext''
            refine ⟨0,
              .State s' (Constprop.transf_function (romem_for cunit) f)
                (.Vptr stackBlock POfs.zero) succ
                (regmap_setres res vres' rs') m₂', ?_, ?_⟩
            · exact .exec_Ibuiltin s' _ (.Vptr stackBlock POfs.zero) pc rs'
                m' ef (Constprop.builtin_strength_reduction ae ef args) res
                succ vargs'' t vres' m₂' htcodeDefault hargsTarget
                hextTarget
            · exact match_states_succ prog s f (.Vptr stackBlock POfs.zero)
                succ (regmap_setres res vres rs) m₂ s'
                (regmap_setres res vres' rs') m₂' cunit hlink hstacks
                (set_res_lessdef res vres vres' rs rs' hres hregs) hmem'
          cases ef <;> try
            exact .inl (hdefault (by
              simpa [Constprop.transf_instr, han] using htcode))
          case EF_builtin name sig =>
            cases res <;> try
              exact .inl (hdefault (by
                simpa [Constprop.transf_instr, han] using htcode))
            case BR dst =>
              cases hlk : lookup_builtin_function name sig with
              | none =>
                  exact .inl (hdefault (by
                    simpa [Constprop.transf_instr, han, hlk] using htcode))
              | some bf =>
                  cases hstatic : eval_static_builtin_function ae am
                      (romem_for cunit) bf args with
                  | none =>
                      exact .inl (hdefault (by
                        simpa [Constprop.transf_instr, han, hlk, hstatic]
                          using htcode))
                  | some av =>
                      cases hconst : const_for_result av with
                      | none =>
                          exact .inl (hdefault (by
                            simpa [Constprop.transf_instr, han, hlk, hstatic,
                              hconst] using htcode))
                      | some cop =>
                          have htcode' : PTree.get pc
                              (Constprop.transf_function
                                (romem_for cunit) f).fn_code =
                                some (.Iop cop [] dst succ) := by
                            simpa [Constprop.transf_instr, han, hlk, hstatic,
                              hconst] using htcode
                          change builtin_or_external_sem name sig
                            (Genv.to_senv (Genv.globalenv prog)) vargs m t
                              vres m₂ at hext
                          simp only [builtin_or_external_sem, hlk] at hext
                          cases hext
                          rename_i hsem
                          have hv : vmatch bc vres av :=
                            eval_static_builtin_function_sound bf henv hrom hmm
                              hgenv hstackBlock hargs hstatic hsem
                          obtain ⟨v', heval', hval⟩ := const_for_result_correct
                            prog tprog TRANSL av cop bc vres stackBlock m hconst
                              hv hstackBlock hgenv
                          obtain ⟨v'', heval'', hval'⟩ :=
                            eval_operation_lessdef (.lessdef_list_nil) hmem
                              heval'
                          apply Or.inl
                          refine ⟨0,
                            .State s'
                              (Constprop.transf_function (romem_for cunit) f)
                              (.Vptr stackBlock POfs.zero) succ
                              (rs' # dst <- v'') m', ?_, ?_⟩
                          · exact .exec_Iop s' _ _ pc rs' m' cop [] dst succ
                              v'' htcode' heval''
                          · exact match_states_succ prog s f
                              (.Vptr stackBlock POfs.zero) succ
                              (rs # dst <- vres) m s' (rs' # dst <- v'') m'
                              cunit hlink hstacks
                              (set_reg_lessdef dst vres v'' rs rs'
                                (Val.lessdef_trans vres v' v'' hval hval')
                                hregs) hmem
      | match_pc_nop => simp_all
      | match_pc_cond => simp_all
  case exec_Icond.match_states_intro =>
    rename_i n s f sp pc rs m cond args ifso ifnot b next hcode heval hnext
      s' pc' rs' m' cunit hlink hstacks hregs hmem hpc
    have hsbase := sound_state_inv prog _ cunit hsound hlink
    cases hsbase with
    | sound_regular_state _ _ stackBlock _ _ _ ae am bc hstack han henv hrom
        hmm hgenv hstackBlock =>
      cases hpc with
      | match_pc_base =>
          subst next
          let ac := eval_static_condition cond (aregs ae args)
          have hcmatch : cmatch (some b) ac := by
            rw [← heval]
            exact eval_static_condition_sound bc cond (rs ## args) m
              (aregs ae args) (aregs_sound args henv)
          have hstrength := ConstpropOpproof.cond_strength_reduction_correct
            bc ae rs m henv cond args (aregs ae args) rfl
          cases hred : cond_strength_reduction cond args (aregs ae args) with
          | mk cond' args' =>
            rw [hred] at hstrength
            have htcode := transf_instr_at (romem_for cunit) f pc
              (.Icond cond args ifso ifnot) hcode
            cases hresolve : resolve_branch ac with
            | some b' =>
                have hb : b' = b := resolve_branch_sound hcmatch hresolve
                subst b'
                have htcode' : PTree.get pc
                    (Constprop.transf_function (romem_for cunit) f).fn_code =
                      some (.Inop (if b then ifso else ifnot)) := by
                  have htcode'' : PTree.get pc
                      (Constprop.transf_function (romem_for cunit) f).fn_code =
                        some (if b then .Inop ifso else .Inop ifnot) := by
                    simpa [Constprop.transf_instr, han, ac, hresolve]
                      using htcode
                  have hinstr : (if b then Instruction.Inop ifso
                      else .Inop ifnot) =
                        .Inop (if b then ifso else ifnot) := by
                    cases b <;> rfl
                  rw [hinstr] at htcode''
                  exact htcode''
                apply Or.inl
                refine ⟨0,
                  .State s' (Constprop.transf_function (romem_for cunit) f)
                    (.Vptr stackBlock POfs.zero) (if b then ifso else ifnot)
                    rs' m', ?_, ?_⟩
                · exact .exec_Inop s' _ _ pc rs' m' _ htcode'
                · exact match_states_succ prog s f
                    (.Vptr stackBlock POfs.zero) (if b then ifso else ifnot)
                    rs m s' rs' m' cunit hlink hstacks hregs hmem
            | none =>
                have hevalReduced : eval_condition cond' (rs ## args') m =
                    some b := by
                  rw [hstrength, heval]
                have hevalTarget : eval_condition cond' (rs' ## args') m' =
                    some b := eval_condition_lessdef
                      (regs_lessdef_regs rs rs' hregs args') hmem hevalReduced
                have htcode' : PTree.get pc
                    (Constprop.transf_function (romem_for cunit) f).fn_code =
                      some (.Icond cond' args' ifso ifnot) := by
                  simpa [Constprop.transf_instr, han, ac, hresolve, hred]
                    using htcode
                apply Or.inl
                refine ⟨0,
                  .State s' (Constprop.transf_function (romem_for cunit) f)
                    (.Vptr stackBlock POfs.zero) (if b then ifso else ifnot)
                    rs' m', ?_, ?_⟩
                · exact .exec_Icond s' _ _ pc rs' m' cond' args' ifso ifnot
                    b (if b then ifso else ifnot) htcode' hevalTarget rfl
                · exact match_states_succ prog s f
                    (.Vptr stackBlock POfs.zero) (if b then ifso else ifnot)
                    rs m s' rs' m' cunit hlink hstacks hregs hmem
      | match_pc_nop => simp_all
      | match_pc_cond n pc₀ cond₀ args₀ ifso₀ ifnot₀ pcx hcode' hbranches =>
          have hi : Instruction.Icond cond args ifso ifnot =
              .Icond cond₀ args₀ ifso₀ ifnot₀ := by
            exact Option.some.inj (hcode.symm.trans hcode')
          injection hi with hc ha hs hn
          subst cond₀
          subst args₀
          subst ifso₀
          subst ifnot₀
          subst next
          exact .inr ⟨n, by omega, rfl,
            .match_states_intro s (.Vptr stackBlock POfs.zero)
              (if b then ifso else ifnot) rs m f s' pc' rs' m' cunit n hlink
              hstacks (hbranches b heval) hregs hmem⟩
  case exec_Ijumptable.match_states_intro =>
    rename_i dummy s f sp pc rs m arg table n next hcode harg hnth s' pc' rs'
      m' cunit hlink hstacks hregs hmem hpc
    have hsbase := sound_state_inv prog _ cunit hsound hlink
    cases hsbase with
    | sound_regular_state _ _ stackBlock _ _ _ ae am bc hstack han henv hrom
        hmm hgenv hstackBlock =>
      cases hpc with
      | match_pc_base =>
          have harg' : rs' # arg = .Vint n := by
            have hless := hregs arg
            rw [harg] at hless
            exact (lessdef_eq_of_ne_undef (by simp) hless).symm
          have htcode := transf_instr_at (romem_for cunit) f pc
            (.Ijumptable arg table) hcode
          have hdefault
              (htcodeDefault : PTree.get pc
                (Constprop.transf_function (romem_for cunit) f).fn_code =
                  some (.Ijumptable arg table)) :
              (∃ n₂ s₂', RTL.Step (Genv.globalenv tprog)
                  (.State s' (Constprop.transf_function (romem_for cunit) f)
                    (.Vptr stackBlock POfs.zero) pc rs' m') E0 s₂' ∧
                match_states prog n₂
                  (.State s f (.Vptr stackBlock POfs.zero) next rs m) s₂') := by
            refine ⟨0,
              .State s' (Constprop.transf_function (romem_for cunit) f)
                (.Vptr stackBlock POfs.zero) next rs' m', ?_, ?_⟩
            · exact .exec_Ijumptable s' _ _ pc rs' m' arg table n next
                htcodeDefault harg' hnth
            · exact match_states_succ prog s f (.Vptr stackBlock POfs.zero)
                next rs m s' rs' m' cunit hlink hstacks hregs hmem
          cases haval : areg ae arg <;> try
            exact .inl (hdefault (by
              simpa [Constprop.transf_instr, han, haval] using htcode))
          case I k =>
            have hv := henv arg
            change vmatch bc (rs # arg) (areg ae arg) at hv
            rw [harg, haval] at hv
            cases hv
            cases hlookup : list_nth_z table (I32.unsigned n) with
            | none => simp_all
            | some next' =>
                have hnext' : next' = next := by simp_all
                subst next'
                have htcode' : PTree.get pc
                    (Constprop.transf_function (romem_for cunit) f).fn_code =
                      some (.Inop next) := by
                  simpa [Constprop.transf_instr, han, haval, hlookup]
                    using htcode
                exact .inl ⟨0,
                  .State s' (Constprop.transf_function (romem_for cunit) f)
                    (.Vptr stackBlock POfs.zero) next rs' m',
                  .exec_Inop s' _ _ pc rs' m' next htcode',
                  match_states_succ prog s f (.Vptr stackBlock POfs.zero)
                    next rs m s' rs' m' cunit hlink hstacks hregs hmem⟩
      | match_pc_nop => simp_all
      | match_pc_cond => simp_all
  case exec_Ireturn.match_states_intro =>
    rename_i dummy s f stackBlock pc rs m result m₂ hcode hfree s' pc' rs'
      m' cunit hlink hstacks hregs hmem hpc
    have hsbase := sound_state_inv prog _ cunit hsound hlink
    cases hsbase with
    | sound_regular_state _ _ _ _ _ _ ae am bc hstack han henv hrom hmm
        hgenv hstackBlock =>
      cases hpc with
      | match_pc_base =>
          obtain ⟨m₂', hfree', hmem'⟩ := Mem.free_parallel_extends hmem hfree
          have htcode := transf_instr_at (romem_for cunit) f pc
            (.Ireturn result) hcode
          have htcode' : PTree.get pc
              (Constprop.transf_function (romem_for cunit) f).fn_code =
                some (.Ireturn result) := by
            simpa [Constprop.transf_instr, han] using htcode
          have hres : Val.lessdef (regmap_optget result .Vundef rs)
              (regmap_optget result .Vundef rs') := by
            cases result with
            | none => exact .lessdef_refl _
            | some r => exact hregs r
          apply Or.inl
          refine ⟨0,
            .Returnstate s' (regmap_optget result .Vundef rs') m₂', ?_, ?_⟩
          · exact .exec_Ireturn s' _ stackBlock pc rs' m' result m₂'
              htcode' hfree'
          · exact .match_states_return s (regmap_optget result .Vundef rs)
              m₂ s' (regmap_optget result .Vundef rs') m₂' hstacks hres
              hmem' hstacks
      | match_pc_nop => simp_all
      | match_pc_cond => simp_all
  case exec_function_internal.match_states_call =>
    rename_i oracle ext s f args m m₁ stackBlock hargsSrc halloc s' args' m'
      cunit hlink hstacks hargs hmem
    obtain ⟨m₂', halloc', hmem'⟩ := Mem.alloc_extends hmem halloc
      (lo₂ := 0) (hi₂ := f.fn_stacksize) (by omega) (by omega)
    have hargs' : Val.has_argtype_list args'
        (Constprop.transf_function (romem_for cunit) f).fn_sig.sig_args := by
      change Val.has_argtype_list args' f.fn_sig.sig_args
      exact Val.has_argtype_list_lessdef args f.fn_sig.sig_args args'
        hargsSrc hargs
    apply Or.inl
    refine ⟨0, .State s' (Constprop.transf_function (romem_for cunit) f)
      (.Vptr stackBlock POfs.zero) f.fn_entrypoint
      (RTL.init_regs args' f.fn_params) m₂', ?_, ?_⟩
    · simpa [Constprop.transf_fundef, LCC.transf_fundef,
          Constprop.transf_function] using
        (RTL.Step.exec_function_internal (ge := Genv.globalenv tprog)
          s' (Constprop.transf_function (romem_for cunit) f) args'
          m' m₂' stackBlock hargs' halloc')
    · exact .match_states_intro s (.Vptr stackBlock POfs.zero)
        f.fn_entrypoint (RTL.init_regs args f.fn_params) m₁ f s'
        f.fn_entrypoint (RTL.init_regs args' f.fn_params) m₂' cunit 0
        hlink hstacks (.match_pc_base 0 f.fn_entrypoint)
        (init_regs_lessdef f.fn_params hargs) hmem'
  case exec_function_external.match_states_call =>
    rename_i oracle ext s ef args res m m₁ hext s' args' m' cunit hlink
      hstacks hargs hmem
    obtain ⟨res', m₂', hext', hval, hmem', _⟩ :=
      external_call_mem_extends ef (Genv.to_senv (Genv.globalenv prog))
        args m t res m₁ m' args' hext hmem hargs
    have hext'' : external_call ef
        (Genv.to_senv (Genv.globalenv tprog)) args' m' t res' m₂' :=
      external_call_symbols_preserved ef _ _ _ _ _ _ _
        (senv_preserved prog tprog TRANSL) hext'
    apply Or.inl
    refine ⟨0, .Returnstate s' res' m₂', ?_, ?_⟩
    · simpa [Constprop.transf_fundef, LCC.transf_fundef] using
        (RTL.Step.exec_function_external (ge := Genv.globalenv tprog)
          s' ef args' res' t m' m₂' hext'')
    · exact .match_states_return s res m₁ s' res' m₂' hstacks hval
        hmem' hstacks
  case exec_return.match_states_return =>
    rename_i oracle ext res f sp pc rs s vres m s' vres' m' hstacks
      hstacksDup hval hmem
    cases hstacks with
    | @cons _ targetFrame _ targetStack hframe hstacksTail =>
      cases hframe with
      | match_stackframe_intro _ _ _ rs₀ _ rs₀' cunit hlink hregs =>
          apply Or.inl
          refine ⟨0,
            .State targetStack
              (Constprop.transf_function (romem_for cunit) f) sp pc
              (rs₀' # res <- vres') m', ?_, ?_⟩
          · exact RTL.Step.exec_return (ge := Genv.globalenv tprog) res
              (Constprop.transf_function (romem_for cunit) f) sp pc rs₀'
              targetStack vres' m'
          · exact .match_states_intro s sp pc (rs # res <- vres) m f
              targetStack pc (rs₀' # res <- vres') m' cunit 0 hlink
              hstacksTail (.match_pc_base 0 pc)
              (set_reg_lessdef res _ _ _ _ hval hregs) hmem

/-- `Constpropproof.transf_initial_states`. -/
theorem transf_initial_states {S₁ : RTL.State}
    (hinit : RTL.InitialState prog S₁) :
    ∃ n S₂, RTL.InitialState tprog S₂ ∧ match_states prog n S₁ S₂ := by
  cases hinit with
  | initial_state_intro b f m₀ hmem hsymbol hfun hsig =>
      obtain ⟨cunit, hfun', hlink⟩ :=
        function_ptr_translated prog tprog TRANSL hfun
      refine ⟨0, .Callstate []
        (Constprop.transf_fundef (romem_for cunit) f) [] m₀, ?_, ?_⟩
      · apply RTL.InitialState.initial_state_intro b
          (Constprop.transf_fundef (romem_for cunit) f) m₀
        · exact Genv.init_mem_match
            (fun cu f tf => tf = Constprop.transf_fundef (romem_for cu) f)
            Eq prog TRANSL hmem
        · rw [match_program_main TRANSL,
              symbols_preserved prog tprog TRANSL]
          exact hsymbol
        · exact hfun'
        · exact (sig_function_translated (romem_for cunit) f).trans hsig
      · exact .match_states_call [] f [] m₀ [] [] m₀ cunit hlink
          .nil .lessdef_list_nil (Mem.extends_refl m₀)

omit TRANSL in
/-- `Constpropproof.transf_final_states`. -/
theorem transf_final_states {n : Nat} {S₁ S₂ : RTL.State} {r : Int32}
    (hmatch : match_states prog n S₁ S₂)
    (hfinal : RTL.FinalState S₁ r) : RTL.FinalState S₂ r := by
  cases hfinal
  cases hmatch with
  | match_states_return _ _ _ _ _ _ hstacks hres _ _ =>
      cases hstacks
      cases hres
      exact .final_state_intro _ _

/-- `Constpropproof.transf_program_correct`. -/
theorem transf_program_correct [ExternalCalls] :
    Smallstep.ForwardSimulation (RTL.semantics prog) (RTL.semantics tprog) := by
  apply Smallstep.ForwardSimulation.intro Nat (fun n₂ n₁ => n₂ < n₁)
    (fun n S₁ S₂ =>
      sound_state prog S₁ ∧ match_states prog n S₁ S₂)
  constructor
  · exact Nat.lt_wfRel.wf
  · intro S₁ hinit
    obtain ⟨n, S₂, hinit', hmatch⟩ :=
      transf_initial_states prog tprog TRANSL hinit
    exact ⟨n, S₂, hinit', sound_initial prog S₁ hinit, hmatch⟩
  · intro n S₁ S₂ r hmatch hfinal
    exact transf_final_states prog hmatch.2 hfinal
  · intro S₁ t S₂ hstep n₁ S₁' hmatch
    have hsound₂ := sound_step prog S₁ t S₂ hstep hmatch.1
    rcases transf_step_correct prog tprog TRANSL hstep n₁ S₁'
        hmatch.1 hmatch.2 with
      htarget | ⟨n₂, hlt, ht, hmatch₂⟩
    · obtain ⟨n₂, S₂', htargetStep, hmatch₂⟩ := htarget
      exact ⟨n₂, S₂', Or.inl (Smallstep.plus_one _ htargetStep),
        hsound₂, hmatch₂⟩
    · subst t
      exact ⟨n₂, S₁', Or.inr ⟨.refl S₁', hlt⟩,
        hsound₂, hmatch₂⟩
  · exact (senv_preserved prog tprog TRANSL).2.1

end Preservation
end Constpropproof
end LCC
