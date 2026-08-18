/-
  LCC — Lean C Compiler
  Port of CompCert `backend/ValueAnalysis.v`.

  Forward value analysis for RTL programs.
-/
import LCC.X86.ValueAOp
import LCC.Backend.Liveness

namespace LCC
namespace ValueAnalysis

open ValueDomain ValueAOp RTL

/-! ## The dataflow analysis -/

/-- `ValueAnalysis.areg`. -/
def areg [CompilerOptions] (ae : aenv) (r : reg) : aval := AE.get r ae

/-- `ValueAnalysis.aregs`. -/
def aregs [CompilerOptions] (ae : aenv) (rl : List reg) : List aval :=
  rl.map (areg ae)

/-! ### Function calls -/

/-- `ValueAnalysis.mafter_public_call`. -/
def mafter_public_call : amem := mtop

/-- `ValueAnalysis.mafter_private_call`. -/
def mafter_private_call (amBefore : amem) : amem :=
  { am_stack := amBefore.am_stack
    am_glob := PTree.empty ablock
    am_nonstack := .Nonstack
    am_top := plub amBefore.am_stack.ab_summary .Nonstack }

/-- `ValueAnalysis.analyze_call`. -/
def analyze_call [CompilerOptions] (am : amem) (aargs : List aval) : aval × amem :=
  if pincl am.am_nonstack .Nonstack &&
      aargs.all (fun av => vpincl av .Nonstack) then
    (.Ifptr .Nonstack, mafter_private_call am)
  else (Vtop, mafter_public_call)

/-- `ValueAnalysis.transfer_call`. -/
def transfer_call [CompilerOptions] (ae : aenv) (am : amem)
    (args : List reg) (res : reg) : VA.t :=
  let (av, am') := analyze_call am (aregs ae args)
  .State (AE.set res av ae) am'

/-! ### Built-in calls -/

/-- `ValueAnalysis.abuiltin_arg`. -/
def abuiltin_arg [CompilerOptions] (ae : aenv) (am : amem) (rm : romem) :
    BuiltinArg reg → aval
  | .BA r => areg ae r
  | .BA_int n => .I n
  | .BA_long n => .L n
  | .BA_float n => .F n
  | .BA_single n => .FS n
  | .BA_loadstack chunk ofs => loadv chunk rm am (.Ptr (.Stk ofs))
  | .BA_addrstack ofs => .Ptr (.Stk ofs)
  | .BA_loadglobal chunk id ofs => loadv chunk rm am (.Ptr (.Gl id ofs))
  | .BA_addrglobal id ofs => .Ptr (.Gl id ofs)
  | .BA_splitlong hi lo =>
      longofwords (abuiltin_arg ae am rm hi) (abuiltin_arg ae am rm lo)
  | .BA_addptr ba₁ ba₂ =>
      let v₁ := abuiltin_arg ae am rm ba₁
      let v₂ := abuiltin_arg ae am rm ba₂
      if Archi.ptr64 then addl v₁ v₂ else add v₁ v₂

/-- `ValueAnalysis.set_builtin_res`. -/
def set_builtin_res [CompilerOptions] (br : BuiltinRes reg) (av : aval)
    (ae : aenv) : aenv :=
  match br with
  | .BR r => AE.set r av ae
  | _ => ae

/-- `ValueAnalysis.transfer_builtin_default`. -/
def transfer_builtin_default [CompilerOptions]
    (ae : aenv) (am : amem) (rm : romem)
    (args : List (BuiltinArg reg)) (res : BuiltinRes reg) : VA.t :=
  let (av, am') := analyze_call am (args.map (abuiltin_arg ae am rm))
  .State (set_builtin_res res av ae) am'

/-- `ValueAnalysis.eval_static_builtin_function`. -/
def eval_static_builtin_function [CompilerOptions]
    (ae : aenv) (am : amem) (rm : romem)
    (bf : builtin_function) (args : List (BuiltinArg reg)) : Option aval :=
  match builtin_function_sem bf
      ((args.map (abuiltin_arg ae am rm)).map val_of_aval) with
  | some v => aval_of_val v
  | none => none

/-- `ValueAnalysis.transfer_builtin`. -/
def transfer_builtin [CompilerOptions]
    (ae : aenv) (am : amem) (rm : romem) (ef : ExternalFunction)
    (args : List (BuiltinArg reg)) (res : BuiltinRes reg) : VA.t :=
  match ef, args with
  | .EF_vload chunk, [addr] =>
      let aaddr := abuiltin_arg ae am rm addr
      let a :=
        if va_strict () then
          vlub (loadv chunk rm am aaddr) (vnormalize chunk (.Ifptr .Glob))
        else vnormalize chunk Vtop
      .State (set_builtin_res res a ae) am
  | .EF_vstore chunk, [addr, v] =>
      let aaddr := abuiltin_arg ae am rm addr
      let av := abuiltin_arg ae am rm v
      let am' := storev chunk am aaddr av
      .State (set_builtin_res res ntop ae) (mlub am am')
  | .EF_memcpy sz _al, [dst, src] =>
      let adst := abuiltin_arg ae am rm dst
      let asrc := abuiltin_arg ae am rm src
      let p := loadbytes am rm (aptr_of_aval asrc)
      let am' := storebytes am (aptr_of_aval adst) sz p
      .State (set_builtin_res res ntop ae) am'
  | .EF_annot _ _ _, _ | .EF_debug _ _ _, _ =>
      .State (set_builtin_res res ntop ae) am
  | .EF_annot_val _ _ _, [v] =>
      let av := abuiltin_arg ae am rm v
      .State (set_builtin_res res av ae) am
  | .EF_builtin name sg, _ =>
      match lookup_builtin_function name sg with
      | some bf =>
          match eval_static_builtin_function ae am rm bf args with
          | some av => .State (set_builtin_res res av ae) am
          | none => transfer_builtin_default ae am rm args res
      | none => transfer_builtin_default ae am rm args res
  | _, _ => transfer_builtin_default ae am rm args res

/-! ### Instruction transfer -/

/-- `ValueAnalysis.transfer`. -/
def transfer [CompilerOptions] (f : RTL.Function) (rm : romem) (pc : node)
    (ae : aenv) (am : amem) : VA.t :=
  match PTree.get pc f.fn_code with
  | none => .Bot
  | some (.Inop _) => .State ae am
  | some (.Iop op args res _) =>
      let a := eval_static_operation op (aregs ae args)
      .State (AE.set res a ae) am
  | some (.Iload chunk addr args dst _) =>
      let a := loadv chunk rm am (eval_static_addressing addr (aregs ae args))
      .State (AE.set dst a ae) am
  | some (.Istore chunk addr args src _) =>
      let am' := storev chunk am (eval_static_addressing addr (aregs ae args))
        (areg ae src)
      .State ae am'
  | some (.Icall _ _ args res _) => transfer_call ae am args res
  | some (.Itailcall _ _ _) => .Bot
  | some (.Ibuiltin ef args res _) => transfer_builtin ae am rm ef args res
  | some (.Icond _ _ _ _) => .State ae am
  | some (.Ijumptable _ _) => .State ae am
  | some (.Ireturn _) => .Bot

/-- `ValueAnalysis.transfer'`. -/
def transfer' [CompilerOptions] (f : RTL.Function)
    (lastuses : PTree.t (List reg)) (rm : romem)
    (pc : node) (before : VA.t) : VA.t :=
  match before with
  | .Bot => .Bot
  | .State ae am =>
      match transfer f rm pc ae am with
      | .Bot => .Bot
      | .State ae' am' =>
          let ae'' :=
            match PTree.get pc lastuses with
            | none => ae'
            | some regs => eforget regs ae'
          .State ae'' am'

/-! ### Forward solver -/

/-- `ValueAnalysis.mfunction_entry`. -/
def mfunction_entry : amem :=
  { am_stack := ablock_init .Pbot
    am_glob := PTree.empty ablock
    am_nonstack := .Nonstack
    am_top := .Nonstack }

/-- `ValueAnalysis.analyze`. -/
def analyze [CompilerOptions] (rm : romem) (f : RTL.Function) : PMap.t VA.t :=
  let lu := Liveness.last_uses f
  let entry := .State (einit_regs f.fn_params f.fn_sig.sig_args) mfunction_entry
  match DataflowSolver.fixpoint (σ := NodeSetForward)
      f.fn_code successors_instr (transfer' f lu rm) f.fn_entrypoint entry with
  | none => PMap.init (.State AE.top mtop)
  | some result => result

/-! ## Properties of the dataflow solution -/

/-- `ValueAnalysis.analyze_entrypoint`. -/
theorem analyze_entrypoint [CompilerOptions] {rm : romem} {f : RTL.Function}
    {vl : List Val} {m : Mem} {bc : block_classification}
    (hvalues : ∀ v, v ∈ vl → vmatch bc v (.Ifptr .Nonstack))
    (htypes : Val.has_argtype_list vl f.fn_sig.sig_args)
    (hmem : mmatch bc m mfunction_entry) :
    ∃ ae am,
      PMap.get f.fn_entrypoint (analyze rm f) = .State ae am ∧
      ematch bc (RTL.init_regs vl f.fn_params) ae ∧
      mmatch bc m am := by
  unfold analyze
  dsimp only
  cases hfix : DataflowSolver.fixpoint (σ := NodeSetForward)
      f.fn_code successors_instr (transfer' f (Liveness.last_uses f) rm)
      f.fn_entrypoint
      (.State (einit_regs f.fn_params f.fn_sig.sig_args) mfunction_entry) with
  | none =>
      simp only
      refine ⟨AE.top, mtop, PMap.gi f.fn_entrypoint _, ?_, mmatch_top' hmem⟩
      exact ematch_ge
        (ematch_init f.fn_params vl f.fn_sig.sig_args htypes hvalues)
        (AE.ge_top _)
  | some res =>
      have hge := DataflowSolver.fixpoint_entry
        f.fn_code successors_instr (transfer' f (Liveness.last_uses f) rm)
        f.fn_entrypoint
        (.State (einit_regs f.fn_params f.fn_sig.sig_args) mfunction_entry)
        res hfix
      cases hres : PMap.get f.fn_entrypoint res with
      | Bot =>
          rw [hres] at hge
          change False at hge
          contradiction
      | State ae am =>
          rw [hres] at hge
          change AE.ge ae (einit_regs f.fn_params f.fn_sig.sig_args) ∧
            (∀ bc m, mmatch bc m mfunction_entry → mmatch bc m am) at hge
          refine ⟨ae, am, rfl, ?_, ?_⟩
          · exact ematch_ge
              (ematch_init f.fn_params vl f.fn_sig.sig_args htypes hvalues)
              hge.1
          · exact hge.2 bc m hmem

/-- `ValueAnalysis.analyze_successor`. -/
theorem analyze_successor [CompilerOptions]
    {f : RTL.Function} {n : node} {ae : aenv} {am : amem}
    {instr : RTL.Instruction} {s : node} {rm : romem}
    {ae' : aenv} {am' : amem}
    (hstate : PMap.get n (analyze rm f) = .State ae am)
    (hcode : PTree.get n f.fn_code = some instr)
    (hsucc : s ∈ successors_instr instr)
    (htrans : transfer f rm n ae am = .State ae' am') :
    VA.ge (PMap.get s (analyze rm f)) (transfer f rm n ae am) := by
  unfold analyze at hstate ⊢
  dsimp only at hstate ⊢
  cases hfix : DataflowSolver.fixpoint (σ := NodeSetForward)
      f.fn_code successors_instr
      (transfer' f (Liveness.last_uses f) rm) f.fn_entrypoint
      (.State (einit_regs f.fn_params f.fn_sig.sig_args) mfunction_entry) with
  | none =>
      rw [hfix] at hstate
      simp only at hstate ⊢
      rw [htrans]
      exact ⟨AE.ge_top _, fun _ _ hm => mmatch_top' hm⟩
  | some res =>
      rw [hfix] at hstate
      simp only at hstate ⊢
      have hge := DataflowSolver.fixpoint_solution
        f.fn_code successors_instr
        (transfer' f (Liveness.last_uses f) rm)
        f.fn_entrypoint
        (.State (einit_regs f.fn_params f.fn_sig.sig_args) mfunction_entry)
        res n instr s hfix hcode hsucc (by
          intro pc
          change VA.eq (.Bot) (.Bot)
          trivial)
      rw [hstate] at hge
      unfold transfer' at hge
      simp only at hge
      rw [htrans] at hge
      rw [htrans]
      dsimp only at hge
      cases htarget : PMap.get s res with
      | Bot =>
          rw [htarget] at hge
          cases hlast : PTree.get n (Liveness.last_uses f) <;>
            simp only [hlast] at hge <;>
            change False at hge <;> contradiction
      | State aes ams =>
          rw [htarget] at hge
          cases hlast : PTree.get n (Liveness.last_uses f) with
          | none =>
              simp only [hlast] at hge
              change AE.ge aes ae' ∧
                (∀ bc m, mmatch bc m am' → mmatch bc m ams) at hge
              exact hge
          | some regs =>
              simp only [hlast] at hge
              change AE.ge aes (eforget regs ae') ∧
                (∀ bc m, mmatch bc m am' → mmatch bc m ams) at hge
              exact ⟨AE.ge_trans hge.1 (eforget_ge regs ae'), hge.2⟩

/-- `ValueAnalysis.analyze_succ`. -/
theorem analyze_succ [CompilerOptions]
    {e : RTL.regset} {m : Mem} {rm : romem}
    {f : RTL.Function} {n : node} {ae : aenv} {am : amem}
    {instr : RTL.Instruction} {s : node} {ae' : aenv} {am' : amem}
    {bc : block_classification}
    (hstate : PMap.get n (analyze rm f) = .State ae am)
    (hcode : PTree.get n f.fn_code = some instr)
    (hsucc : s ∈ successors_instr instr)
    (htrans : transfer f rm n ae am = .State ae' am')
    (henv : ematch bc e ae') (hmem : mmatch bc m am') :
    ∃ ae'' am'',
      PMap.get s (analyze rm f) = .State ae'' am'' ∧
      ematch bc e ae'' ∧ mmatch bc m am'' := by
  have hge := analyze_successor hstate hcode hsucc htrans
  rw [htrans] at hge
  cases hsuccState : PMap.get s (analyze rm f) with
  | Bot =>
      rw [hsuccState] at hge
      change False at hge
      contradiction
  | State ae'' am'' =>
      rw [hsuccState] at hge
      refine ⟨ae'', am'', rfl, ematch_ge henv hge.1, hge.2 bc m hmem⟩

/-! ## Constructing the approximation of read-only globals -/

/-- `ValueAnalysis.store_init_data`. -/
def store_init_data [CompilerOptions] (ab : ablock) (p : Int)
    (id : InitData) : ablock :=
  match id with
  | .Init_int8 n => ablock_store .Mint8unsigned ab p (.I n)
  | .Init_int16 n => ablock_store .Mint16unsigned ab p (.I n)
  | .Init_int32 n => ablock_store .Mint32 ab p (.I n)
  | .Init_int64 n => ablock_store .Mint64 ab p (.L n)
  | .Init_float32 n =>
      ablock_store .Mfloat32 ab p
        (if propagate_float_constants () then .FS n else ntop)
  | .Init_float64 n =>
      ablock_store .Mfloat64 ab p
        (if propagate_float_constants () then .F n else ntop)
  | .Init_addrof id ofs => ablock_store Mptr ab p (.Ptr (.Gl id ofs))
  | .Init_space _ => ab

/-- `ValueAnalysis.store_init_data_list`. -/
def store_init_data_list [CompilerOptions] : ablock → Int → List InitData → ablock
  | ab, _, [] => ab
  | ab, p, id :: ids =>
      store_init_data_list (store_init_data ab p id) (p + init_data_size id) ids

/-- `ValueAnalysis.definitive_initializer`. -/
def definitive_initializer : List InitData → Bool
  | [] => false
  | [.Init_space _] => false
  | _ => true

/-- `ValueAnalysis.alloc_global`. -/
def alloc_global [CompilerOptions] (rm : romem)
    (idg : Ident × Globdef RTL.fundef Unit) : romem :=
  match idg with
  | (id, .Gfun _) => PTree.remove id rm
  | (id, .Gvar v) =>
      if v.gvar_readonly && !v.gvar_volatile &&
          definitive_initializer v.gvar_init then
        PTree.set id
          (store_init_data_list (ablock_init .Pbot) 0 v.gvar_init) rm
      else PTree.remove id rm

/-- `ValueAnalysis.romem_for`. -/
def romem_for [CompilerOptions] (p : RTL.program) : romem :=
  p.prog_defs.foldl alloc_global (PTree.empty ablock)

/-- `ValueAnalysis.store_init_data_summary`. -/
theorem store_init_data_summary [CompilerOptions]
    {ab : ablock} {p : Int} {id : InitData}
    (hsummary : pge .Glob ab.ab_summary) :
    pge .Glob (store_init_data ab p id).ab_summary := by
  have dfl (chunk : MemoryChunk) (av : aval)
      (hav : vge (.Ifptr .Glob) av) :
      pge .Glob (ablock_store chunk ab p av).ab_summary := by
    change pge .Glob (vplub av ab.ab_summary)
    cases hav <;> simp only [vplub]
    all_goals first
      | exact hsummary
      | exact plub_least (by assumption) hsummary
  cases id with
  | Init_int8 n => exact dfl .Mint8unsigned (.I n) (.vge_ip_i .Glob n)
  | Init_int16 n => exact dfl .Mint16unsigned (.I n) (.vge_ip_i .Glob n)
  | Init_int32 n => exact dfl .Mint32 (.I n) (.vge_ip_i .Glob n)
  | Init_int64 n => exact dfl .Mint64 (.L n) (.vge_ip_l .Glob n)
  | Init_float32 n =>
      simp only [store_init_data]
      split
      · exact dfl .Mfloat32 (.FS n) (.vge_ip_s .Glob n)
      · exact dfl .Mfloat32 ntop (.vge_ip_num .Glob .Pbot (.pge_bot .Glob))
  | Init_float64 n =>
      simp only [store_init_data]
      split
      · exact dfl .Mfloat64 (.F n) (.vge_ip_f .Glob n)
      · exact dfl .Mfloat64 ntop (.vge_ip_num .Glob .Pbot (.pge_bot .Glob))
  | Init_addrof id ofs =>
      exact dfl Mptr (.Ptr (.Gl id ofs))
        (.vge_ip_p .Glob (.Gl id ofs) (.pge_glob_gl id ofs))
  | Init_space _ => exact hsummary

/-- `ValueAnalysis.store_init_data_list_summary`. -/
theorem store_init_data_list_summary [CompilerOptions]
    (idl : List InitData) {ab : ablock} {p : Int}
    (hsummary : pge .Glob ab.ab_summary) :
    pge .Glob (store_init_data_list ab p idl).ab_summary := by
  induction idl generalizing ab p with
  | nil => exact hsummary
  | cons id ids ih =>
      exact ih (store_init_data_summary hsummary)

/-- `ValueAnalysis.store_init_data_sound`. -/
theorem store_init_data_sound [CompilerOptions]
    {bc : block_classification} {ge : RTL.genv}
    (hgenv : genv_match bc ge) {m m' : Mem} {b : Block} {p : Int}
    {id : InitData} {ab : ablock}
    (hstore : Genv.store_init_data ge m b p id = some m')
    (hmatch : bmatch bc m b ab) :
    bmatch bc m' b (store_init_data ab p id) := by
  cases id with
  | Init_int8 n =>
      exact ablock_store_sound hstore hmatch (.vmatch_i n)
  | Init_int16 n =>
      exact ablock_store_sound hstore hmatch (.vmatch_i n)
  | Init_int32 n =>
      exact ablock_store_sound hstore hmatch (.vmatch_i n)
  | Init_int64 n =>
      exact ablock_store_sound hstore hmatch (.vmatch_l n)
  | Init_float32 n =>
      cases hprop : propagate_float_constants () with
      | false =>
          simp only [store_init_data, hprop, Bool.false_eq_true, if_false]
          exact ablock_store_sound hstore hmatch (.vmatch_num_s n .Pbot)
      | true =>
          simp only [store_init_data, hprop, if_true]
          exact ablock_store_sound hstore hmatch (.vmatch_s n)
  | Init_float64 n =>
      cases hprop : propagate_float_constants () with
      | false =>
          simp only [store_init_data, hprop, Bool.false_eq_true, if_false]
          exact ablock_store_sound hstore hmatch (.vmatch_num_f n .Pbot)
      | true =>
          simp only [store_init_data, hprop, if_true]
          exact ablock_store_sound hstore hmatch (.vmatch_f n)
  | Init_addrof id ofs =>
      simp only [Genv.store_init_data] at hstore
      cases hfind : Genv.find_symbol ge id with
      | none =>
          simp only [hfind] at hstore
          contradiction
      | some b' =>
          simp only [hfind] at hstore
          exact ablock_store_sound hstore hmatch
            (.vmatch_ptr b' ofs (.Gl id ofs)
              (.pmatch_gl id ((hgenv.1 id b').1 hfind)))
  | Init_space n =>
      simp only [Genv.store_init_data] at hstore
      cases hstore
      exact hmatch

/-- `ValueAnalysis.store_init_data_list_sound`. -/
theorem store_init_data_list_sound [CompilerOptions]
    {bc : block_classification} {ge : RTL.genv}
    (hgenv : genv_match bc ge) (idl : List InitData)
    {m m' : Mem} {b : Block} {p : Int} {ab : ablock}
    (hstore : Genv.store_init_data_list ge b m p idl = some m')
    (hmatch : bmatch bc m b ab) :
    bmatch bc m' b (store_init_data_list ab p idl) := by
  induction idl generalizing m p ab with
  | nil =>
      simp only [Genv.store_init_data_list] at hstore
      cases hstore
      exact hmatch
  | cons id ids ih =>
      simp only [Genv.store_init_data_list] at hstore
      cases hfirst : Genv.store_init_data ge m b p id with
      | none =>
          simp only [hfirst] at hstore
          contradiction
      | some m₁ =>
          simp only [hfirst] at hstore
          exact ih hstore (store_init_data_sound hgenv hfirst hmatch)

/-- `ValueAnalysis.store_init_data_other`. -/
theorem store_init_data_other [CompilerOptions]
    {bc : block_classification} {ge : RTL.genv}
    {m m' : Mem} {b b' : Block} {p : Int} {id : InitData} {ab : ablock}
    (hstore : Genv.store_init_data ge m b p id = some m')
    (hne : b' ≠ b) (hmatch : bmatch bc m b' ab) :
    bmatch bc m' b' ab := by
  apply bmatch_inv hmatch
  intro ofs n _
  cases id with
  | Init_int8 v =>
      exact Mem.loadbytes_store_other .Mint8unsigned m b p (.Vint v) m'
        hstore b' ofs n (Or.inl hne)
  | Init_int16 v =>
      exact Mem.loadbytes_store_other .Mint16unsigned m b p (.Vint v) m'
        hstore b' ofs n (Or.inl hne)
  | Init_int32 v =>
      exact Mem.loadbytes_store_other .Mint32 m b p (.Vint v) m'
        hstore b' ofs n (Or.inl hne)
  | Init_int64 v =>
      exact Mem.loadbytes_store_other .Mint64 m b p (.Vlong v) m'
        hstore b' ofs n (Or.inl hne)
  | Init_float32 v =>
      exact Mem.loadbytes_store_other .Mfloat32 m b p (.Vsingle v) m'
        hstore b' ofs n (Or.inl hne)
  | Init_float64 v =>
      exact Mem.loadbytes_store_other .Mfloat64 m b p (.Vfloat v) m'
        hstore b' ofs n (Or.inl hne)
  | Init_addrof id ptrOfs =>
      simp only [Genv.store_init_data] at hstore
      cases hfind : Genv.find_symbol ge id with
      | none =>
          simp only [hfind] at hstore
          contradiction
      | some target =>
          simp only [hfind] at hstore
          exact Mem.loadbytes_store_other Mptr m b p (.Vptr target ptrOfs) m'
            hstore b' ofs n (Or.inl hne)
  | Init_space _ =>
      simp only [Genv.store_init_data] at hstore
      cases hstore
      rfl

/-- `ValueAnalysis.store_init_data_list_other`. -/
theorem store_init_data_list_other [CompilerOptions]
    {bc : block_classification} {ge : RTL.genv}
    {b b' : Block} {ab : ablock} (idl : List InitData)
    {m m' : Mem} {p : Int}
    (hstore : Genv.store_init_data_list ge b m p idl = some m')
    (hne : b' ≠ b) (hmatch : bmatch bc m b' ab) :
    bmatch bc m' b' ab := by
  induction idl generalizing m p with
  | nil =>
      simp only [Genv.store_init_data_list] at hstore
      cases hstore
      exact hmatch
  | cons id ids ih =>
      simp only [Genv.store_init_data_list] at hstore
      cases hfirst : Genv.store_init_data ge m b p id with
      | none =>
          simp only [hfirst] at hstore
          contradiction
      | some m₁ =>
          simp only [hfirst] at hstore
          exact ih hstore (store_init_data_other hfirst hne hmatch)

/-! ## Basic register and result soundness -/

/-- `ValueAnalysis.areg_sound`. -/
theorem areg_sound [CompilerOptions] {bc : block_classification}
    {e : RTL.regset} {ae : aenv} (r : reg) (hmatch : ematch bc e ae) :
    vmatch bc (Regmap.get r e) (areg ae r) :=
  hmatch r

/-- `ValueAnalysis.aregs_sound`. -/
theorem aregs_sound [CompilerOptions] {bc : block_classification}
    {e : RTL.regset} {ae : aenv} (rl : List reg) (hmatch : ematch bc e ae) :
    ListForall2 (vmatch bc) (e ## rl) (aregs ae rl) := by
  induction rl with
  | nil => exact .nil
  | cons r rs ih => exact .cons (hmatch r) ih

/-- `ValueAnalysis.abuiltin_arg_sound`. -/
theorem abuiltin_arg_sound [CompilerOptions]
    {bc : block_classification} {ge : RTL.genv} {rs : RTL.regset}
    {sp : Block} {m : Mem} {ae : aenv} {rm : romem} {am : amem}
    (henv : ematch bc rs ae) (hrom : romatch bc m rm)
    (hmem : mmatch bc m am) (hgenv : genv_match bc ge)
    (hsp : bc sp = .BCstack) {a : BuiltinArg reg} {v : Val}
    (heval : EvalBuiltinArg (Genv.to_senv ge)
      (fun r => Regmap.get r rs) (.Vptr sp POfs.zero) m a v) :
    vmatch bc v (abuiltin_arg ae am rm a) := by
  induction heval with
  | eval_BA r => exact henv r
  | eval_BA_int n => exact .vmatch_i n
  | eval_BA_long n => exact .vmatch_l n
  | eval_BA_float n => exact .vmatch_f n
  | eval_BA_single n => exact .vmatch_s n
  | eval_BA_loadstack chunk ofs v hload =>
      apply ValueDomain.loadv_sound _ hrom hmem
        (.vmatch_ptr sp ofs (.Stk ofs) (.pmatch_stk hsp))
      simpa [Val.offset_ptr, POfs.add_commut, POfs.add_zero] using hload
  | eval_BA_addrstack ofs =>
      simpa [abuiltin_arg, Val.offset_ptr, POfs.add_commut, POfs.add_zero] using
        (vmatch.vmatch_ptr sp ofs (.Stk ofs) (.pmatch_stk hsp))
  | eval_BA_loadglobal chunk id ofs v hload =>
      apply ValueDomain.loadv_sound _ hrom hmem
        (ValueDomain.symbol_address_sound hgenv)
      simpa [Genv.symbol_address, Senv.symbol_address, Genv.to_senv] using hload
  | eval_BA_addrglobal id ofs =>
      simpa [abuiltin_arg, Genv.symbol_address, Senv.symbol_address,
        Genv.to_senv] using
        (ValueDomain.symbol_address_sound (id := id) (ofs := ofs) hgenv)
  | eval_BA_splitlong hi lo vhi vlo _ _ ihhi ihlo =>
      exact ValueDomain.longofwords_sound ihhi ihlo
  | eval_BA_addptr a₁ a₂ v₁ v₂ _ _ ih₁ ih₂ =>
      simp only [abuiltin_arg]
      split
      · exact ValueDomain.addl_sound ih₁ ih₂
      · exact ValueDomain.add_sound ih₁ ih₂

/-- `ValueAnalysis.abuiltin_args_sound`. -/
theorem abuiltin_args_sound [CompilerOptions]
    {bc : block_classification} {ge : RTL.genv} {rs : RTL.regset}
    {sp : Block} {m : Mem} {ae : aenv} {rm : romem} {am : amem}
    (henv : ematch bc rs ae) (hrom : romatch bc m rm)
    (hmem : mmatch bc m am) (hgenv : genv_match bc ge)
    (hsp : bc sp = .BCstack) {al : List (BuiltinArg reg)} {vl : List Val}
    (heval : EvalBuiltinArgs (Genv.to_senv ge)
      (fun r => Regmap.get r rs) (.Vptr sp POfs.zero) m al vl) :
    ListForall2 (vmatch bc) vl (al.map (abuiltin_arg ae am rm)) := by
  induction heval with
  | nil => exact .nil
  | cons harg hargs ih =>
      exact .cons (abuiltin_arg_sound henv hrom hmem hgenv hsp harg) ih

/-- `ValueAnalysis.set_builtin_res_sound`. -/
theorem set_builtin_res_sound [CompilerOptions]
    {bc : block_classification} {rs : RTL.regset} {ae : aenv}
    {v : Val} {av : aval} (res : BuiltinRes reg)
    (henv : ematch bc rs ae) (hval : vmatch bc v av) :
    ematch bc (regmap_setres res v rs) (set_builtin_res res av ae) := by
  cases res with
  | BR r => exact ematch_update henv hval
  | BR_none => exact henv
  | BR_splitlong _ _ => exact henv

/-- `ValueAnalysis.eval_static_builtin_function_sound`. -/
theorem eval_static_builtin_function_sound [CompilerOptions]
    {bc : block_classification} {ge : RTL.genv} {rs : RTL.regset}
    {sp : Block} {m : Mem} {ae : aenv} {rm : romem} {am : amem}
    (bf : builtin_function) {al : List (BuiltinArg reg)} {vl : List Val}
    {v : Val} {va : aval}
    (henv : ematch bc rs ae) (hrom : romatch bc m rm)
    (hmem : mmatch bc m am) (hgenv : genv_match bc ge)
    (hsp : bc sp = .BCstack)
    (hargs : EvalBuiltinArgs (Genv.to_senv ge)
      (fun r => Regmap.get r rs) (.Vptr sp POfs.zero) m al vl)
    (hstatic : eval_static_builtin_function ae am rm bf al = some va)
    (hsem : builtin_function_sem bf vl = some v) :
    vmatch bc v va := by
  have hargsMatch := abuiltin_args_sound henv hrom hmem hgenv hsp hargs
  have hless : Val.lessdef_list
      ((al.map (abuiltin_arg ae am rm)).map val_of_aval) vl :=
    list_val_of_aval_sound hargsMatch
  unfold eval_static_builtin_function at hstatic
  cases hknown : builtin_function_sem bf
      ((al.map (abuiltin_arg ae am rm)).map val_of_aval) with
  | none =>
      simp only [hknown] at hstatic
      contradiction
  | some v₀ =>
      simp only [hknown] at hstatic
      cases hav : aval_of_val v₀ with
      | none =>
          simp only [hav] at hstatic
          contradiction
      | some a₀ =>
          simp only [hav] at hstatic
          cases hstatic
          obtain ⟨v', hsem', hld⟩ :=
            builtin_function_sem_lessdef bf _ v₀ vl hknown hless
          rw [hsem] at hsem'
          injection hsem' with hv'
          subst v'
          cases hld with
          | lessdef_refl _ => exact aval_of_val_sound hav
          | lessdef_undef _ => simp [aval_of_val] at hav

/-! ## Classification and initialization predicates -/

/-- `ValueAnalysis.bc_nostack`. -/
def bc_nostack (bc : block_classification) : Prop :=
  ∀ b, bc b ≠ .BCstack

private def allocateClassification (bc : block_classification) (sp : Block)
    (hnostack : bc_nostack bc) : block_classification where
  bc_img b := if b = sp then .BCstack else bc b
  bc_stack := by
    intro b₁ b₂ h₁ h₂
    have eq_sp : ∀ b, (if b = sp then .BCstack else bc b) = .BCstack → b = sp := by
      intro b hb
      by_cases heq : b = sp
      · exact heq
      · simp only [if_neg heq] at hb
        exact (hnostack b hb).elim
    exact (eq_sp b₁ h₁).trans (eq_sp b₂ h₂).symm
  bc_glob := by
    intro b₁ b₂ id h₁ h₂
    by_cases hb₁ : b₁ = sp
    · simp [hb₁] at h₁
    · by_cases hb₂ : b₂ = sp
      · simp [hb₂] at h₂
      · exact bc.bc_glob b₁ b₂ id
          (by simpa [hb₁] using h₁) (by simpa [hb₂] using h₂)

private def replaceClassification (bc : block_classification) (sp : Block)
    (replacement : block_class)
    (hstack : replacement ≠ .BCstack)
    (hglob : ∀ id, replacement ≠ .BCglob id) : block_classification where
  bc_img b := if b = sp then replacement else bc b
  bc_stack := by
    intro b₁ b₂ h₁ h₂
    by_cases hb₁ : b₁ = sp
    · subst b₁
      rw [if_pos rfl] at h₁
      exact absurd h₁ hstack
    · by_cases hb₂ : b₂ = sp
      · subst b₂
        rw [if_pos rfl] at h₂
        exact absurd h₂ hstack
      · exact bc.bc_stack b₁ b₂
          (by simpa [hb₁] using h₁) (by simpa [hb₂] using h₂)
  bc_glob := by
    intro b₁ b₂ id h₁ h₂
    by_cases hb₁ : b₁ = sp
    · subst b₁
      rw [if_pos rfl] at h₁
      exact absurd h₁ (hglob id)
    · by_cases hb₂ : b₂ = sp
      · subst b₂
        rw [if_pos rfl] at h₂
        exact absurd h₂ (hglob id)
      · exact bc.bc_glob b₁ b₂ id
          (by simpa [hb₁] using h₁) (by simpa [hb₂] using h₂)

/-- `ValueAnalysis.pmatch_no_stack`. -/
theorem pmatch_no_stack {bc : block_classification} (hnostack : bc_nostack bc)
    {b : Block} {ofs : Ptrofs} {p : aptr} (hmatch : pmatch bc b ofs p) :
    pmatch bc b ofs .Nonstack := by
  cases hmatch with
  | pmatch_gl id hglob =>
      exact .pmatch_nonstack (hnostack b) (by
        intro hinvalid
        rw [hinvalid] at hglob
        contradiction)
  | pmatch_glo id hglob =>
      exact .pmatch_nonstack (hnostack b) (by
        intro hinvalid
        rw [hinvalid] at hglob
        contradiction)
  | pmatch_glob id hglob =>
      exact .pmatch_nonstack (hnostack b) (by
        intro hinvalid
        rw [hinvalid] at hglob
        contradiction)
  | pmatch_stk hstack => exact absurd hstack (hnostack b)
  | pmatch_stack hstack => exact absurd hstack (hnostack b)
  | pmatch_nonstack _ hinvalid => exact .pmatch_nonstack (hnostack b) hinvalid
  | pmatch_top hinvalid => exact .pmatch_nonstack (hnostack b) hinvalid

/-- `ValueAnalysis.vmatch_no_stack`. -/
theorem vmatch_no_stack {bc : block_classification} (hnostack : bc_nostack bc)
    {v : Val} {x : aval} (hmatch : vmatch bc v x) :
    vmatch bc v (.Ifptr .Nonstack) := by
  cases hmatch with
  | vmatch_i i => exact .vmatch_ifptr_i i .Nonstack
  | vmatch_iu i => exact .vmatch_ifptr_i i .Nonstack
  | vmatch_iu_undef _ => exact .vmatch_ifptr_undef .Nonstack
  | vmatch_Uns _ i _ _ => exact .vmatch_ifptr_i i .Nonstack
  | vmatch_Uns_undef _ _ => exact .vmatch_ifptr_undef .Nonstack
  | vmatch_Sgn _ i _ _ _ => exact .vmatch_ifptr_i i .Nonstack
  | vmatch_Sgn_undef _ _ => exact .vmatch_ifptr_undef .Nonstack
  | vmatch_l i => exact .vmatch_ifptr_l i .Nonstack
  | vmatch_f f => exact .vmatch_ifptr_f f .Nonstack
  | vmatch_s f => exact .vmatch_ifptr_s f .Nonstack
  | vmatch_num_undef _ => exact .vmatch_ifptr_undef .Nonstack
  | vmatch_num_i i _ => exact .vmatch_ifptr_i i .Nonstack
  | vmatch_num_l i _ => exact .vmatch_ifptr_l i .Nonstack
  | vmatch_num_f f _ => exact .vmatch_ifptr_f f .Nonstack
  | vmatch_num_s f _ => exact .vmatch_ifptr_s f .Nonstack
  | vmatch_ptr b ofs _ hp =>
      exact .vmatch_ifptr_p b ofs .Nonstack (pmatch_no_stack hnostack hp)
  | vmatch_ptr_undef _ => exact .vmatch_ifptr_undef .Nonstack
  | vmatch_ifptr_undef _ => exact .vmatch_ifptr_undef .Nonstack
  | vmatch_ifptr_i i _ => exact .vmatch_ifptr_i i .Nonstack
  | vmatch_ifptr_l i _ => exact .vmatch_ifptr_l i .Nonstack
  | vmatch_ifptr_f f _ => exact .vmatch_ifptr_f f .Nonstack
  | vmatch_ifptr_s f _ => exact .vmatch_ifptr_s f .Nonstack
  | vmatch_ifptr_p b ofs _ hp =>
      exact .vmatch_ifptr_p b ofs .Nonstack (pmatch_no_stack hnostack hp)

/-- `ValueAnalysis.smatch_no_stack`. -/
theorem smatch_no_stack {bc : block_classification} (hnostack : bc_nostack bc)
    {m : Mem} {b : Block} {p : aptr} (hmatch : smatch bc m b p) :
    smatch bc m b .Nonstack := by
  constructor
  · intro chunk ofs v hload
    exact vmatch_no_stack hnostack (hmatch.1 chunk ofs v hload)
  · intro ofs b' ofs' q i hload
    exact pmatch_no_stack hnostack (hmatch.2 ofs b' ofs' q i hload)

/-- `ValueAnalysis.mmatch_no_stack`. -/
theorem mmatch_no_stack {bc : block_classification} (hnostack : bc_nostack bc)
    {m : Mem} {am : amem} (astk : ablock) (hmatch : mmatch bc m am) :
    mmatch bc m
      { am_stack := astk
        am_glob := PTree.empty ablock
        am_nonstack := .Nonstack
        am_top := .Nonstack } := by
  constructor
  · intro b hstack
    exact absurd hstack (hnostack b)
  · intro id ab b _ hget
    simp only [PTree.gempty] at hget
    contradiction
  · intro b hstack hinvalid
    exact smatch_no_stack hnostack
      (hmatch.mmatch_nonstack b hstack hinvalid)
  · intro b hinvalid
    exact smatch_no_stack hnostack (hmatch.mmatch_top b hinvalid)
  · exact hmatch.mmatch_below

/-- `ValueAnalysis.allocate_stack`. -/
theorem allocate_stack (m : Mem) (sz : Int) (m' : Mem) (sp : Block)
    (bc : block_classification) (ge : RTL.genv) (rm : romem) (am : amem)
    (ALLOC : Mem.alloc m 0 sz = (m', sp))
    (GENV : genv_match bc ge) (RO : romatch bc m rm) (MM : mmatch bc m am)
    (NOSTACK : bc_nostack bc) :
    ∃ bc',
      bc_incr bc bc' ∧
      bc' sp = .BCstack ∧
      genv_match bc' ge ∧
      romatch bc' m' rm ∧
      mmatch bc' m' mfunction_entry ∧
      (∀ b, Pos.lt b sp → bc' b = bc b) ∧
      (∀ v x, vmatch bc v x → vmatch bc' v (.Ifptr .Nonstack)) := by
  have NB : m'.nextblock = m.nextblock.succ :=
    Mem.nextblock_alloc m 0 sz m' sp ALLOC
  have SPRES : sp = m.nextblock := Mem.alloc_result m 0 sz m' sp ALLOC
  have SPINVALID : bc sp = .BCinvalid := by
    apply bc_below_invalid sp bc m.nextblock
    · rw [SPRES]
      exact Pos.lt_irrefl _
    · exact MM.mmatch_below
  let bc' := allocateClassification bc sp NOSTACK
  have INCR : bc_incr bc bc' := by
    intro b hvalid
    by_cases hb : b = sp
    · subst b
      exact (hvalid SPINVALID).elim
    · simp [bc', allocateClassification, hb]
  have BCSP : bc' sp = .BCstack := by
    simp [bc', allocateClassification]
  have SM : ∀ {b p}, bc b ≠ .BCinvalid →
      smatch bc m b p → smatch bc' m' b .Nonstack := by
    intro b p hvalid hs
    apply smatch_incr INCR
    apply smatch_inv (smatch_no_stack NOSTACK hs)
    intro ofs n _
    exact Mem.loadbytes_alloc_unchanged m 0 sz m' sp ALLOC b ofs n
      (MM.mmatch_below b hvalid)
  have SMSTACK : smatch bc' m' sp .Pbot := by
    constructor
    · intro chunk ofs v hload
      have hv := Mem.load_alloc_same m 0 sz m' sp ALLOC chunk ofs v hload
      subst v
      exact .vmatch_ifptr_undef .Pbot
    · intro ofs b ofs' q i hload
      have hu := Mem.loadbytes_alloc_same m 0 sz m' sp ALLOC 1 ofs
        [.Fragment (.Vptr b ofs') q i] (.Fragment (.Vptr b ofs') q i)
        hload (by simp)
      contradiction
  refine ⟨bc', INCR, BCSP, ?_, ?_, ?_, ?_, ?_⟩
  · apply genv_match_exten ge bc bc' GENV
    · intro b id
      by_cases hb : b = sp
      · subst b
        simp [bc', allocateClassification, SPINVALID]
      · simp [bc', allocateClassification, hb]
    · intro b hother
      by_cases hb : b = sp
      · subst b
        rw [SPINVALID] at hother
        contradiction
      · simpa [bc', allocateClassification, hb] using hother
  · apply romatch_exten (romatch_alloc ALLOC MM.mmatch_below RO)
    intro b id
    by_cases hb : b = sp
    · subst b
      simp [bc', allocateClassification, SPINVALID]
    · simp [bc', allocateClassification, hb]
  · constructor
    · intro b hstack
      have hb : b = sp := bc'.bc_stack b sp hstack BCSP
      subst b
      exact ablock_init_sound SMSTACK
    · intro id ab b _ hget
      change PTree.get id (PTree.empty ablock) = some ab at hget
      rw [PTree.gempty] at hget
      contradiction
    · intro b hstack hinvalid
      change smatch bc' m' b .Nonstack
      have hb : b ≠ sp := by
        intro heq
        subst b
        exact hstack BCSP
      have heq : bc' b = bc b := by
        simp [bc', allocateClassification, hb]
      have hbcstack : bc b ≠ .BCstack := by
        intro h
        exact hstack (heq.trans h)
      have hbcinvalid : bc b ≠ .BCinvalid := by
        intro h
        exact hinvalid (heq.trans h)
      exact SM hbcinvalid (MM.mmatch_nonstack b hbcstack hbcinvalid)
    · intro b hinvalid
      change smatch bc' m' b .Nonstack
      by_cases hb : b = sp
      · subst b
        exact smatch_ge SMSTACK (.pge_bot .Nonstack)
      · have heq : bc' b = bc b := by
          simp [bc', allocateClassification, hb]
        have hbcinvalid : bc b ≠ .BCinvalid := by
          intro h
          exact hinvalid (heq.trans h)
        exact SM hbcinvalid (MM.mmatch_top b hbcinvalid)
    · intro b hinvalid
      rw [NB]
      by_cases hb : b = sp
      · subst b
        rw [SPRES]
        exact Pos.lt_succ _
      · have heq : bc' b = bc b := by
          simp [bc', allocateClassification, hb]
        have hbcinvalid : bc b ≠ .BCinvalid := by
          intro h
          exact hinvalid (heq.trans h)
        exact Pos.lt_trans (MM.mmatch_below b hbcinvalid) (Pos.lt_succ _)
  · intro b hlt
    have hb : b ≠ sp := by
      intro heq
      subst b
      exact (Pos.lt_irrefl sp hlt)
    simp [bc', allocateClassification, hb]
  · intro v x hv
    exact vmatch_incr INCR (vmatch_no_stack NOSTACK hv)

/-- `ValueAnalysis.anonymize_stack`. -/
theorem anonymize_stack (m : Mem) (sp : Block) (bc : block_classification)
    (ge : RTL.genv) (rm : romem) (am : amem)
    (GENV : genv_match bc ge) (RO : romatch bc m rm) (MM : mmatch bc m am)
    (SP : bc sp = .BCstack) :
    ∃ bc',
      bc_nostack bc' ∧
      bc' sp = .BCother ∧
      (∀ b, b ≠ sp → bc' b = bc b) ∧
      (∀ v x, vmatch bc v x → vmatch bc' v Vtop) ∧
      genv_match bc' ge ∧
      romatch bc' m rm ∧
      mmatch bc' m mtop := by
  let bc' := replaceClassification bc sp .BCother (by simp) (by intro; simp)
  have NOSTACK : bc_nostack bc' := by
    intro b hstack
    by_cases hb : b = sp
    · subst b
      simp [bc', replaceClassification] at hstack
    · have hbc : bc b = .BCstack := by
        simpa [bc', replaceClassification, hb] using hstack
      exact hb (bc.bc_stack b sp hbc SP)
  have PM : ∀ {b ofs p}, pmatch bc b ofs p → pmatch bc' b ofs .Ptop := by
    intro b ofs p hp
    have hvalid : bc b ≠ .BCinvalid := by
      cases pmatch_top' hp with
      | pmatch_top h => exact h
    apply pmatch.pmatch_top
    by_cases hb : b = sp
    · subst b
      simp [bc', replaceClassification]
    · simpa [bc', replaceClassification, hb] using hvalid
  have VM : ∀ {v x}, vmatch bc v x → vmatch bc' v Vtop := by
    intro v x hv
    cases hv <;> constructor <;> first
      | assumption
      | exact PM (by assumption)
  have SM : ∀ {b p}, smatch bc m b p → smatch bc' m b .Ptop := by
    intro b p hs
    constructor
    · intro chunk ofs v hload
      exact VM (hs.1 chunk ofs v hload)
    · intro ofs b' ofs' q i hload
      exact PM (hs.2 ofs b' ofs' q i hload)
  refine ⟨bc', NOSTACK, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bc', replaceClassification]
  · intro b hb
    simp [bc', replaceClassification, hb]
  · intro v x hv
    exact VM hv
  · apply genv_match_exten ge bc bc' GENV
    · intro b id
      by_cases hb : b = sp
      · subst b
        simp [bc', replaceClassification, SP]
      · simp [bc', replaceClassification, hb]
    · intro b hother
      by_cases hb : b = sp
      · subst b
        rw [SP] at hother
        contradiction
      · simpa [bc', replaceClassification, hb] using hother
  · apply romatch_exten RO
    intro b id
    by_cases hb : b = sp
    · subst b
      simp [bc', replaceClassification, SP]
    · simp [bc', replaceClassification, hb]
  · constructor
    · intro b hstack
      exact (NOSTACK b hstack).elim
    · intro id ab b _ hget
      change PTree.get id (PTree.empty ablock) = some ab at hget
      rw [PTree.gempty] at hget
      contradiction
    · intro b _ hinvalid
      change smatch bc' m b .Ptop
      by_cases hb : b = sp
      · subst b
        exact SM (MM.mmatch_stack sp SP).1
      · have hbcstack : bc b ≠ .BCstack := by
          intro hstack
          exact hb (bc.bc_stack b sp hstack SP)
        have hbcinvalid : bc b ≠ .BCinvalid := by
          simpa [bc', replaceClassification, hb] using hinvalid
        exact SM (MM.mmatch_nonstack b hbcstack hbcinvalid)
    · intro b hinvalid
      change smatch bc' m b .Ptop
      by_cases hb : b = sp
      · subst b
        exact SM (MM.mmatch_stack sp SP).1
      · have hbcinvalid : bc b ≠ .BCinvalid := by
          simpa [bc', replaceClassification, hb] using hinvalid
        exact SM (MM.mmatch_top b hbcinvalid)
    · intro b hinvalid
      by_cases hb : b = sp
      · subst b
        exact MM.mmatch_below sp (by simp [SP])
      · apply MM.mmatch_below b
        simpa [bc', replaceClassification, hb] using hinvalid

/-- `ValueAnalysis.hide_stack`. -/
theorem hide_stack (m : Mem) (sp : Block) (bc : block_classification)
    (ge : RTL.genv) (rm : romem) (am : amem)
    (GENV : genv_match bc ge) (RO : romatch bc m rm) (MM : mmatch bc m am)
    (SP : bc sp = .BCstack) (NOLEAK : pge .Nonstack am.am_nonstack) :
    ∃ bc',
      bc_nostack bc' ∧
      bc' sp = .BCinvalid ∧
      (∀ b, b ≠ sp → bc' b = bc b) ∧
      (∀ v x, vge (.Ifptr .Nonstack) x →
        vmatch bc v x → vmatch bc' v Vtop) ∧
      genv_match bc' ge ∧
      romatch bc' m rm ∧
      mmatch bc' m mtop := by
  let bc' := replaceClassification bc sp .BCinvalid (by simp) (by intro; simp)
  have NOSTACK : bc_nostack bc' := by
    intro b hstack
    by_cases hb : b = sp
    · subst b
      simp [bc', replaceClassification] at hstack
    · have hbc : bc b = .BCstack := by
        simpa [bc', replaceClassification, hb] using hstack
      exact hb (bc.bc_stack b sp hbc SP)
  have PM : ∀ {b ofs p}, pge .Nonstack p →
      pmatch bc b ofs p → pmatch bc' b ofs .Ptop := by
    intro b ofs p hpge hp
    have hns : pmatch bc b ofs .Nonstack := pmatch_ge hpge hp
    cases hns with
    | pmatch_nonstack hstack hinvalid =>
        have hb : b ≠ sp := by
          intro heq
          subst b
          exact hstack SP
        apply pmatch.pmatch_top
        simpa [bc', replaceClassification, hb] using hinvalid
  have VM : ∀ {v x}, vge (.Ifptr .Nonstack) x →
      vmatch bc v x → vmatch bc' v Vtop := by
    intro v x hge hv
    have hns : vmatch bc v (.Ifptr .Nonstack) := vmatch_ge hge hv
    cases hns <;> constructor <;> first
      | assumption
      | exact PM (.pge_refl _) (by assumption)
  have SM : ∀ {b p}, pge .Nonstack p →
      smatch bc m b p → smatch bc' m b .Ptop := by
    intro b p hpge hs
    constructor
    · intro chunk ofs v hload
      exact VM (.vge_ip_ip .Nonstack p hpge) (hs.1 chunk ofs v hload)
    · intro ofs b' ofs' q i hload
      exact PM hpge (hs.2 ofs b' ofs' q i hload)
  refine ⟨bc', NOSTACK, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bc', replaceClassification]
  · intro b hb
    simp [bc', replaceClassification, hb]
  · intro v x hge hv
    exact VM hge hv
  · apply genv_match_exten ge bc bc' GENV
    · intro b id
      by_cases hb : b = sp
      · subst b
        simp [bc', replaceClassification, SP]
      · simp [bc', replaceClassification, hb]
    · intro b hother
      by_cases hb : b = sp
      · subst b
        rw [SP] at hother
        contradiction
      · simpa [bc', replaceClassification, hb] using hother
  · apply romatch_exten RO
    intro b id
    by_cases hb : b = sp
    · subst b
      simp [bc', replaceClassification, SP]
    · simp [bc', replaceClassification, hb]
  · constructor
    · intro b hstack
      exact (NOSTACK b hstack).elim
    · intro id ab b _ hget
      change PTree.get id (PTree.empty ablock) = some ab at hget
      rw [PTree.gempty] at hget
      contradiction
    · intro b _ hinvalid
      change smatch bc' m b .Ptop
      have hb : b ≠ sp := by
        intro heq
        subst b
        exact hinvalid (by simp [bc', replaceClassification])
      have hbcstack : bc b ≠ .BCstack := by
        intro hstack
        exact hb (bc.bc_stack b sp hstack SP)
      have hbcinvalid : bc b ≠ .BCinvalid := by
        simpa [bc', replaceClassification, hb] using hinvalid
      exact SM NOLEAK (MM.mmatch_nonstack b hbcstack hbcinvalid)
    · intro b hinvalid
      change smatch bc' m b .Ptop
      have hb : b ≠ sp := by
        intro heq
        subst b
        exact hinvalid (by simp [bc', replaceClassification])
      have hbcstack : bc b ≠ .BCstack := by
        intro hstack
        exact hb (bc.bc_stack b sp hstack SP)
      have hbcinvalid : bc b ≠ .BCinvalid := by
        simpa [bc', replaceClassification, hb] using hinvalid
      exact SM NOLEAK (MM.mmatch_nonstack b hbcstack hbcinvalid)
    · intro b hinvalid
      have hb : b ≠ sp := by
        intro heq
        subst b
        exact hinvalid (by simp [bc', replaceClassification])
      apply MM.mmatch_below b
      simpa [bc', replaceClassification, hb] using hinvalid

private def externalClassification (bc : block_classification) (bound : Block)
    (j : Meminj) : block_classification where
  bc_img b :=
    if Pos.lt b bound then bc b
    else match j b with
      | none => .BCinvalid
      | some _ => .BCother
  bc_stack := by
    intro b₁ b₂ h₁ h₂
    have oldStack : ∀ b,
        (if Pos.lt b bound then bc b
          else match j b with
            | none => .BCinvalid
            | some _ => .BCother) = .BCstack →
        bc b = .BCstack := by
      intro b hb
      by_cases hlt : Pos.lt b bound
      · simpa [hlt] using hb
      · simp only [if_neg hlt] at hb
        cases hj : j b <;> simp [hj] at hb
    exact bc.bc_stack b₁ b₂ (oldStack b₁ h₁) (oldStack b₂ h₂)
  bc_glob := by
    intro b₁ b₂ id h₁ h₂
    have oldGlob : ∀ b,
        (if Pos.lt b bound then bc b
          else match j b with
            | none => .BCinvalid
            | some _ => .BCother) = .BCglob id →
        bc b = .BCglob id := by
      intro b hb
      by_cases hlt : Pos.lt b bound
      · simpa [hlt] using hb
      · simp only [if_neg hlt] at hb
        cases hj : j b <;> simp [hj] at hb
    exact bc.bc_glob b₁ b₂ id (oldGlob b₁ h₁) (oldGlob b₂ h₂)

/-- `ValueAnalysis.return_from_public_call`. -/
theorem return_from_public_call [CompilerOptions]
    (caller callee : block_classification) (bound sp : Block)
    (ge : RTL.genv) (e : RTL.regset) (ae : aenv) (v : Val) (m : Mem)
    (rm : romem)
    (BELOW : bc_below caller bound)
    (SP₁ : callee sp = .BCother) (SP₂ : caller sp = .BCstack)
    (SAME : ∀ b, Pos.lt b bound → b ≠ sp → caller b = callee b)
    (GE₁ : genv_match caller ge) (EM : ematch caller e ae)
    (BOUND : Pos.le bound m.nextblock) (RESM : vmatch callee v Vtop)
    (RM : romatch callee m rm) (MM : mmatch callee m mtop)
    (GE₂ : genv_match callee ge) (NOSTACK : bc_nostack callee) :
    ∃ bc,
      vmatch bc v Vtop ∧
      ematch bc e ae ∧
      romatch bc m rm ∧
      mmatch bc m mafter_public_call ∧
      genv_match bc ge ∧
      bc sp = .BCstack ∧
      (∀ b, Pos.lt b sp → bc b = caller b) := by
  let bc := allocateClassification callee sp NOSTACK
  have BCSP : bc sp = .BCstack := by
    simp [bc, allocateClassification]
  have INCR : bc_incr caller bc := by
    intro b hvalid
    by_cases hb : b = sp
    · subst b
      simp [bc, allocateClassification, SP₂]
    · have hlt : Pos.lt b bound := BELOW b hvalid
      simpa [bc, allocateClassification, hb] using (SAME b hlt hb).symm
  have PM : ∀ {b ofs p}, pmatch callee b ofs p →
      pmatch bc b ofs .Ptop := by
    intro b ofs p hp
    have hvalid : callee b ≠ .BCinvalid := by
      cases pmatch_top' hp with
      | pmatch_top h => exact h
    apply pmatch.pmatch_top
    by_cases hb : b = sp
    · subst b
      simp [bc, allocateClassification]
    · simpa [bc, allocateClassification, hb] using hvalid
  have VM : ∀ {w x}, vmatch callee w x → vmatch bc w Vtop := by
    intro w x hw
    cases hw <;> constructor <;> first
      | assumption
      | exact PM (by assumption)
  have SM : ∀ {b p}, smatch callee m b p → smatch bc m b .Ptop := by
    intro b p hs
    constructor
    · intro chunk ofs w hload
      exact VM (hs.1 chunk ofs w hload)
    · intro ofs b' ofs' q i hload
      exact PM (hs.2 ofs b' ofs' q i hload)
  refine ⟨bc, VM RESM, ematch_incr EM INCR, ?_, ?_, ?_, BCSP, ?_⟩
  · apply romatch_exten RM
    intro b id
    by_cases hb : b = sp
    · subst b
      simp [bc, allocateClassification, SP₁]
    · simp [bc, allocateClassification, hb]
  · change mmatch bc m mtop
    constructor
    · intro b hstack
      have hb : b = sp := bc.bc_stack b sp hstack BCSP
      subst b
      apply ablock_init_sound
      exact SM (MM.mmatch_nonstack sp (by simp [SP₁]) (by simp [SP₁]))
    · intro id ab b _ hget
      change PTree.get id (PTree.empty ablock) = some ab at hget
      rw [PTree.gempty] at hget
      contradiction
    · intro b hstack hinvalid
      have hb : b ≠ sp := by
        intro heq
        subst b
        exact hstack BCSP
      have hcalleeInvalid : callee b ≠ .BCinvalid := by
        simpa [bc, allocateClassification, hb] using hinvalid
      exact SM (MM.mmatch_nonstack b (NOSTACK b) hcalleeInvalid)
    · intro b hinvalid
      have hcalleeInvalid : callee b ≠ .BCinvalid := by
        by_cases hb : b = sp
        · subst b
          simp [SP₁]
        · simpa [bc, allocateClassification, hb] using hinvalid
      exact SM (MM.mmatch_top b hcalleeInvalid)
    · intro b hinvalid
      by_cases hb : b = sp
      · subst b
        exact Pos.lt_le_trans (BELOW sp (by simp [SP₂])) BOUND
      · apply MM.mmatch_below b
        simpa [bc, allocateClassification, hb] using hinvalid
  · apply genv_match_exten ge caller bc GE₁
    · intro b id
      constructor
      · intro hcaller
        have hb : b ≠ sp := by
          intro heq
          subst b
          rw [SP₂] at hcaller
          contradiction
        have hlt : Pos.lt b bound := BELOW b (by simp [hcaller])
        simpa [bc, allocateClassification, hb] using
          (SAME b hlt hb).symm.trans hcaller
      · intro hbc
        have hb : b ≠ sp := by
          intro heq
          subst b
          simp [bc, allocateClassification] at hbc
        have hcallee : callee b = .BCglob id := by
          simpa [bc, allocateClassification, hb] using hbc
        exact (GE₁.1 id b).mp ((GE₂.1 id b).mpr hcallee)
    · intro b hother
      have hb : b ≠ sp := by
        intro heq
        subst b
        rw [SP₂] at hother
        contradiction
      have hlt : Pos.lt b bound := BELOW b (by simp [hother])
      simpa [bc, allocateClassification, hb] using (SAME b hlt hb).symm.trans hother
  · intro b hlt
    have hb : b ≠ sp := Pos.lt_ne hlt
    have hspBound : Pos.lt sp bound := BELOW sp (by simp [SP₂])
    have hbBound : Pos.lt b bound := Pos.lt_trans hlt hspBound
    simpa [bc, allocateClassification, hb] using (SAME b hbBound hb).symm

/-- `ValueAnalysis.return_from_private_call`. -/
theorem return_from_private_call [CompilerOptions]
    (caller callee : block_classification) (bound sp : Block)
    (ge : RTL.genv) (e : RTL.regset) (ae : aenv) (v : Val) (m : Mem)
    (rm : romem) (am : amem)
    (BELOW : bc_below caller bound)
    (SP₁ : callee sp = .BCinvalid) (SP₂ : caller sp = .BCstack)
    (SAME : ∀ b, Pos.lt b bound → b ≠ sp → caller b = callee b)
    (GE₁ : genv_match caller ge) (EM : ematch caller e ae)
    (CONTENTS : bmatch caller m sp am.am_stack)
    (BOUND : Pos.le bound m.nextblock) (RESM : vmatch callee v Vtop)
    (RM : romatch callee m rm) (MM : mmatch callee m mtop)
    (GE₂ : genv_match callee ge) (NOSTACK : bc_nostack callee) :
    ∃ bc,
      vmatch bc v (.Ifptr .Nonstack) ∧
      ematch bc e ae ∧
      romatch bc m rm ∧
      mmatch bc m (mafter_private_call am) ∧
      genv_match bc ge ∧
      bc sp = .BCstack ∧
      (∀ b, Pos.lt b sp → bc b = caller b) := by
  let bc := allocateClassification callee sp NOSTACK
  have BCSP : bc sp = .BCstack := by
    simp [bc, allocateClassification]
  have INCR₁ : bc_incr caller bc := by
    intro b hvalid
    by_cases hb : b = sp
    · subst b
      simp [bc, allocateClassification, SP₂]
    · have hlt : Pos.lt b bound := BELOW b hvalid
      simpa [bc, allocateClassification, hb] using (SAME b hlt hb).symm
  have INCR₂ : bc_incr callee bc := by
    intro b hvalid
    by_cases hb : b = sp
    · subst b
      exact (hvalid SP₁).elim
    · simp [bc, allocateClassification, hb]
  have PM : ∀ {b ofs p}, pmatch callee b ofs p →
      pmatch bc b ofs .Nonstack := by
    intro b ofs p hp
    have htop : pmatch callee b ofs .Ptop := pmatch_top' hp
    cases htop with
    | pmatch_top hvalid =>
        have hb : b ≠ sp := by
          intro heq
          subst b
          exact hvalid SP₁
        apply pmatch.pmatch_nonstack
        · simpa [bc, allocateClassification, hb] using NOSTACK b
        · simpa [bc, allocateClassification, hb] using hvalid
  have VM : ∀ {w x}, vmatch callee w x →
      vmatch bc w (.Ifptr .Nonstack) := by
    intro w x hw
    have htop : vmatch callee w Vtop := vmatch_top hw
    cases htop <;> constructor <;> first
      | assumption
      | exact PM (by assumption)
  have SM : ∀ {b p}, smatch callee m b p →
      smatch bc m b .Nonstack := by
    intro b p hs
    constructor
    · intro chunk ofs w hload
      exact VM (hs.1 chunk ofs w hload)
    · intro ofs b' ofs' q i hload
      exact PM (hs.2 ofs b' ofs' q i hload)
  have BSTK : bmatch bc m sp am.am_stack := bmatch_incr INCR₁ CONTENTS
  refine ⟨bc, VM RESM, ematch_incr EM INCR₁, ?_, ?_, ?_, BCSP, ?_⟩
  · apply romatch_exten RM
    intro b id
    by_cases hb : b = sp
    · subst b
      simp [bc, allocateClassification, SP₁]
    · simp [bc, allocateClassification, hb]
  · constructor
    · intro b hstack
      have hb : b = sp := bc.bc_stack b sp hstack BCSP
      subst b
      exact BSTK
    · intro id ab' b _ hget
      change PTree.get id (PTree.empty ablock) = some ab' at hget
      rw [PTree.gempty] at hget
      contradiction
    · intro b hstack hinvalid
      have hb : b ≠ sp := by
        intro heq
        subst b
        exact hstack BCSP
      have hcalleeInvalid : callee b ≠ .BCinvalid := by
        simpa [bc, allocateClassification, hb] using hinvalid
      exact SM (MM.mmatch_nonstack b (NOSTACK b) hcalleeInvalid)
    · intro b hinvalid
      by_cases hb : b = sp
      · subst b
        exact smatch_ge BSTK.1 (pge_lub_l am.am_stack.ab_summary .Nonstack)
      · have hcalleeInvalid : callee b ≠ .BCinvalid := by
          simpa [bc, allocateClassification, hb] using hinvalid
        exact smatch_ge (SM (MM.mmatch_top b hcalleeInvalid))
          (pge_lub_r am.am_stack.ab_summary .Nonstack)
    · intro b hinvalid
      by_cases hb : b = sp
      · subst b
        exact Pos.lt_le_trans (BELOW sp (by simp [SP₂])) BOUND
      · apply MM.mmatch_below b
        simpa [bc, allocateClassification, hb] using hinvalid
  · apply genv_match_exten ge caller bc GE₁
    · intro b id
      constructor
      · intro hcaller
        have hb : b ≠ sp := by
          intro heq
          subst b
          rw [SP₂] at hcaller
          contradiction
        have hlt : Pos.lt b bound := BELOW b (by simp [hcaller])
        simpa [bc, allocateClassification, hb] using
          (SAME b hlt hb).symm.trans hcaller
      · intro hbc
        have hb : b ≠ sp := by
          intro heq
          subst b
          simp [bc, allocateClassification] at hbc
        have hcallee : callee b = .BCglob id := by
          simpa [bc, allocateClassification, hb] using hbc
        exact (GE₁.1 id b).mp ((GE₂.1 id b).mpr hcallee)
    · intro b hother
      have hb : b ≠ sp := by
        intro heq
        subst b
        rw [SP₂] at hother
        contradiction
      have hlt : Pos.lt b bound := BELOW b (by simp [hother])
      simpa [bc, allocateClassification, hb] using (SAME b hlt hb).symm.trans hother
  · intro b hlt
    have hb : b ≠ sp := Pos.lt_ne hlt
    have hspBound : Pos.lt sp bound := BELOW sp (by simp [SP₂])
    have hbBound : Pos.lt b bound := Pos.lt_trans hlt hspBound
    simpa [bc, allocateClassification, hb] using (SAME b hbBound hb).symm

/-- `ValueAnalysis.external_call_match`. -/
theorem external_call_match [ExternalCalls]
    (ef : ExternalFunction) (ge : RTL.genv) (vargs : List Val)
    (m : Mem) (t : Trace) (vres : Val) (m' : Mem)
    (bc : block_classification) (rm : romem) (am : amem)
    (EC : external_call ef (Genv.to_senv ge) vargs m t vres m')
    (GENV : genv_match bc ge)
    (ARGS : ∀ v, v ∈ vargs → vmatch bc v Vtop)
    (RO : romatch bc m rm) (MM : mmatch bc m am)
    (NOSTACK : bc_nostack bc) :
    ∃ bc',
      bc_incr bc bc' ∧
      (∀ b, Pos.lt b m.nextblock → bc' b = bc b) ∧
      vmatch bc' vres Vtop ∧
      genv_match bc' ge ∧
      romatch bc' m' rm ∧
      mmatch bc' m' mtop ∧
      bc_nostack bc' ∧
      (∀ b ofs n, Mem.valid_block m b → bc b = .BCinvalid →
        Mem.loadbytes m' b ofs n = Mem.loadbytes m b ofs n) := by
  have ARGSINJ : Val.inject_list (inj_of_bc bc) vargs vargs := by
    have build : ∀ xs : List Val,
        (∀ w, w ∈ xs → vmatch bc w Vtop) →
        Val.inject_list (inj_of_bc bc) xs xs := by
      intro xs hmatch
      induction xs with
      | nil => exact .inject_list_nil
      | cons w ws ih =>
          exact .inject_list_cons
            (vmatch_inj (hmatch w List.mem_cons_self))
            (ih (fun z hz => hmatch z (List.mem_cons_of_mem w hz)))
    exact build vargs ARGS
  obtain ⟨j', vres', m'', EC', IRES, IMEM, UNCH₁, UNCH₂, IINCR, ISEP⟩ :=
    external_call_mem_inject (inj_of_bc_preserves_globals bc ge GENV)
      EC (mmatch_inj MM MM.mmatch_below) ARGSINJ
  have JBELOW : ∀ b, Pos.lt b m.nextblock → j' b = inj_of_bc bc b := by
    intro b hlt
    cases hbase : inj_of_bc bc b with
    | none =>
        cases hj : j' b with
        | none => rfl
        | some target =>
            rcases target with ⟨b', delta⟩
            have hsourceInvalid := (ISEP b b' delta hbase hj).1
            exact (hsourceInvalid hlt).elim
    | some target =>
        rcases target with ⟨b', delta⟩
        exact IINCR b b' delta hbase
  let bc' := externalClassification bc m.nextblock j'
  have INCR : bc_incr bc bc' := by
    intro b hvalid
    have hlt : Pos.lt b m.nextblock := MM.mmatch_below b hvalid
    simp [bc', externalClassification, hlt]
  have SAME : ∀ b, Pos.lt b m.nextblock → bc' b = bc b := by
    intro b hlt
    simp [bc', externalClassification, hlt]
  have BC'INV : ∀ b, bc' b ≠ .BCinvalid →
      ∃ b' delta, j' b = some (b', delta) := by
    intro b hvalid
    by_cases hlt : Pos.lt b m.nextblock
    · have hbcValid : bc b ≠ .BCinvalid := by
        simpa [bc', externalClassification, hlt] using hvalid
      refine ⟨b, 0, ?_⟩
      rw [JBELOW b hlt]
      exact inj_of_bc_valid bc b hbcValid
    · cases hj : j' b with
      | none =>
          have : bc' b = .BCinvalid := by
            simp [bc', externalClassification, hlt, hj]
          exact (hvalid this).elim
      | some target =>
          rcases target with ⟨b', delta⟩
          exact ⟨b', delta, rfl⟩
  have PMTOP : ∀ {b b' delta ofs}, j' b = some (b', delta) →
      pmatch bc' b ofs .Ptop := by
    intro b b' delta ofs hmap
    apply pmatch.pmatch_top
    by_cases hlt : Pos.lt b m.nextblock
    · have hbase : inj_of_bc bc b = some (b', delta) :=
        (JBELOW b hlt).symm.trans hmap
      have hvalid : bc b ≠ .BCinvalid := (inj_of_bc_inv bc hbase).1
      simpa [bc', externalClassification, hlt] using hvalid
    · simp [bc', externalClassification, hlt, hmap]
  have VMTOP : ∀ {w w'}, Val.inject j' w w' → vmatch bc' w Vtop := by
    intro w w' hinj
    cases hinj <;> constructor
    exact PMTOP (by assumption)
  have SMTOP : ∀ b, bc' b ≠ .BCinvalid → smatch bc' m' b .Ptop := by
    intro b hvalid
    constructor
    · intro chunk ofs w hload
      obtain ⟨b', delta, hmap⟩ := BC'INV b hvalid
      obtain ⟨w', _, hvalue⟩ := Mem.load_inject IMEM hload hmap
      exact VMTOP hvalue
    · intro ofs block ptrOfs quantity index hload
      obtain ⟨b', delta, hmap⟩ := BC'INV b hvalid
      obtain ⟨bytes', _, hbytes⟩ := Mem.loadbytes_inject IMEM hload hmap
      cases hbytes with
      | cons hhead htail =>
          cases hhead with
          | frag _ _ _ _ hvalue =>
              cases hvalue with
              | inject_ptr _ _ _ _ _ hptr _ => exact PMTOP hptr
  refine ⟨bc', INCR, SAME, VMTOP IRES, ?_, ?_, ?_, ?_, ?_⟩
  · apply genv_match_exten ge bc bc' GENV
    · intro b id
      constructor
      · intro hglob
        have hlt : Pos.lt b m.nextblock := MM.mmatch_below b (by simp [hglob])
        simpa [bc', externalClassification, hlt] using hglob
      · intro hglob
        by_cases hlt : Pos.lt b m.nextblock
        · simpa [bc', externalClassification, hlt] using hglob
        · cases hj : j' b <;>
            simp [bc', externalClassification, hlt, hj] at hglob
    · intro b hother
      have hlt : Pos.lt b m.nextblock := MM.mmatch_below b (by simp [hother])
      simpa [bc', externalClassification, hlt] using hother
  · intro b id ab hglob hget
    have hlt : Pos.lt b m.nextblock := by
      by_cases hlt : Pos.lt b m.nextblock
      · exact hlt
      · cases hj : j' b <;>
          simp [bc', externalClassification, hlt, hj] at hglob
    have hbcGlob : bc b = .BCglob id := by
      simpa [bc', externalClassification, hlt] using hglob
    obtain ⟨hsummary, hblock, hreadonly⟩ := RO b id ab hbcGlob hget
    have hvalid : Mem.valid_block m b := MM.mmatch_below b (by simp [hbcGlob])
    refine ⟨hsummary, ?_, ?_⟩
    · apply bmatch_ext (bmatch_incr INCR hblock)
      intro ofs n bytes hload _
      exact external_call_readonly ef (Genv.to_senv ge) vargs m t vres m'
        b ofs n bytes EC hvalid hload (by
          intro i _
          exact hreadonly i)
    · intro ofs hperm
      apply hreadonly ofs
      exact external_call_max_perm ef (Genv.to_senv ge) vargs m t vres m'
        b ofs .Writable EC hvalid hperm
  · change mmatch bc' m' mtop
    constructor
    · intro b hstack
      change bmatch bc' m' b (ablock_init .Ptop)
      exact ablock_init_sound (SMTOP b (by simp [hstack]))
    · intro id ab b _ hget
      change PTree.get id (PTree.empty ablock) = some ab at hget
      rw [PTree.gempty] at hget
      contradiction
    · intro b _ hinvalid
      exact SMTOP b hinvalid
    · intro b hinvalid
      exact SMTOP b hinvalid
    · intro b hinvalid
      by_cases hlt : Pos.lt b m.nextblock
      · exact Pos.lt_le_trans hlt (external_call_nextblock EC)
      · obtain ⟨b', delta, hmap⟩ := BC'INV b hinvalid
        exact Mem.valid_block_inject_1 hmap IMEM
  · intro b hstack
    by_cases hlt : Pos.lt b m.nextblock
    · apply NOSTACK b
      simpa [bc', externalClassification, hlt] using hstack
    · cases hj : j' b <;>
        simp [bc', externalClassification, hlt, hj] at hstack
  · intro b ofs n hvalid hinvalid
    apply Mem.loadbytes_unchanged_on_1 UNCH₁ hvalid
    intro i _ _
    simp [loc_unmapped, inj_of_bc, hinvalid]

/-! ## Semantic invariant -/

section Soundness

variable [CompilerOptions]
variable (prog : RTL.program) (ge : RTL.genv)

/-- `ValueAnalysis.sound_stack`. -/
inductive sound_stack :
    block_classification → List RTL.Stackframe → Mem → Block → Prop where
  | sound_stack_nil (bc : block_classification) (m : Mem) (bound : Block) :
      sound_stack bc [] m bound
  | sound_stack_public_call
      (bc : block_classification) (res : reg) (f : RTL.Function)
      (sp : Block) (pc : node) (e : RTL.regset)
      (stk : List RTL.Stackframe) (m : Mem) (bound : Block)
      (bc' : block_classification) (bound' : Block) (ae : aenv)
      (STK : sound_stack bc' stk m sp)
      (INCR : Pos.le bound' bound)
      (BELOW : bc_below bc' bound')
      (SP : bc sp = .BCother)
      (SP' : bc' sp = .BCstack)
      (SAME : ∀ b, Pos.lt b bound' → b ≠ sp → bc b = bc' b)
      (GE : genv_match bc' ge)
      (AN : VA.ge (PMap.get pc (analyze (romem_for prog) f))
        (.State (AE.set res Vtop ae) mafter_public_call))
      (EM : ematch bc' e ae) :
      sound_stack bc
        (.Stackframe res f (.Vptr sp POfs.zero) pc e :: stk) m bound
  | sound_stack_private_call
      (bc : block_classification) (res : reg) (f : RTL.Function)
      (sp : Block) (pc : node) (e : RTL.regset)
      (stk : List RTL.Stackframe) (m : Mem) (bound : Block)
      (bc' : block_classification) (bound' : Block) (ae : aenv) (am : amem)
      (STK : sound_stack bc' stk m sp)
      (INCR : Pos.le bound' bound)
      (BELOW : bc_below bc' bound')
      (SP : bc sp = .BCinvalid)
      (SP' : bc' sp = .BCstack)
      (SAME : ∀ b, Pos.lt b bound' → b ≠ sp → bc b = bc' b)
      (GE : genv_match bc' ge)
      (AN : VA.ge (PMap.get pc (analyze (romem_for prog) f))
        (.State (AE.set res (.Ifptr .Nonstack) ae) (mafter_private_call am)))
      (EM : ematch bc' e ae)
      (CONTENTS : bmatch bc' m sp am.am_stack) :
      sound_stack bc
        (.Stackframe res f (.Vptr sp POfs.zero) pc e :: stk) m bound

/-- `ValueAnalysis.sound_state_base`. -/
inductive sound_state_base : RTL.State → Prop where
  | sound_regular_state
      (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block)
      (pc : node) (e : RTL.regset) (m : Mem) (ae : aenv) (am : amem)
      (bc : block_classification)
      (STK : sound_stack prog ge bc s m sp)
      (AN : PMap.get pc (analyze (romem_for prog) f) = .State ae am)
      (EM : ematch bc e ae)
      (RO : romatch bc m (romem_for prog))
      (MM : mmatch bc m am)
      (GE : genv_match bc ge)
      (SP : bc sp = .BCstack) :
      sound_state_base (.State s f (.Vptr sp POfs.zero) pc e m)
  | sound_call_state
      (s : List RTL.Stackframe) (fd : RTL.fundef) (args : List Val)
      (m : Mem) (bc : block_classification)
      (STK : sound_stack prog ge bc s m m.nextblock)
      (ARGS : ∀ v, v ∈ args → vmatch bc v Vtop)
      (RO : romatch bc m (romem_for prog))
      (MM : mmatch bc m mtop)
      (GE : genv_match bc ge)
      (NOSTK : bc_nostack bc) :
      sound_state_base (.Callstate s fd args m)
  | sound_return_state
      (s : List RTL.Stackframe) (v : Val) (m : Mem)
      (bc : block_classification)
      (STK : sound_stack prog ge bc s m m.nextblock)
      (RES : vmatch bc v Vtop)
      (RO : romatch bc m (romem_for prog))
      (MM : mmatch bc m mtop)
      (GE : genv_match bc ge)
      (NOSTK : bc_nostack bc) :
      sound_state_base (.Returnstate s v m)

end Soundness

/-- `ValueAnalysis.sound_stack_ext`. -/
theorem sound_stack_ext [CompilerOptions]
    (prog : RTL.program) (ge : RTL.genv) (m' : Mem)
    (bc : block_classification) (stk : List RTL.Stackframe)
    (m : Mem) (bound : Block)
    (hstack : sound_stack prog ge bc stk m bound)
    (INV : ∀ b ofs n bytes,
      Pos.lt b bound → bc b = .BCinvalid → n ≥ 0 →
      Mem.loadbytes m' b ofs n = some bytes →
      Mem.loadbytes m b ofs n = some bytes) :
    sound_stack prog ge bc stk m' bound := by
  induction hstack generalizing m' with
  | sound_stack_nil bc m bound =>
      exact .sound_stack_nil bc m' bound
  | sound_stack_public_call bc res f sp pc e stk m bound bc' bound' ae
      STK INCR BELOW SP SP' SAME GE AN EM IH =>
      have hspLt : Pos.lt sp bound' := BELOW sp (by simp [SP'])
      refine .sound_stack_public_call bc res f sp pc e stk m' bound bc' bound' ae
        (?_) INCR BELOW SP SP' SAME GE AN EM
      apply IH
      intro b ofs n bytes hlt hinvalid hn hload
      apply INV b ofs n bytes
      · exact Pos.lt_le_trans (Pos.lt_trans hlt hspLt) INCR
      · exact (SAME b (Pos.lt_trans hlt hspLt) (Pos.lt_ne hlt)).trans hinvalid
      · exact hn
      · exact hload
  | sound_stack_private_call bc res f sp pc e stk m bound bc' bound' ae am
      STK INCR BELOW SP SP' SAME GE AN EM CONTENTS IH =>
      have hspLt : Pos.lt sp bound' := BELOW sp (by simp [SP'])
      refine .sound_stack_private_call bc res f sp pc e stk m' bound bc'
        bound' ae am (?_) INCR BELOW SP SP' SAME GE AN EM ?_
      · apply IH
        intro b ofs n bytes hlt hinvalid hn hload
        apply INV b ofs n bytes
        · exact Pos.lt_le_trans (Pos.lt_trans hlt hspLt) INCR
        · exact (SAME b (Pos.lt_trans hlt hspLt) (Pos.lt_ne hlt)).trans hinvalid
        · exact hn
        · exact hload
      · apply bmatch_ext CONTENTS
        intro ofs n bytes hload hn
        exact INV sp ofs n bytes (Pos.lt_le_trans hspLt INCR) SP hn hload

/-- `ValueAnalysis.sound_stack_inv`. -/
theorem sound_stack_inv [CompilerOptions]
    (prog : RTL.program) (ge : RTL.genv) (m' : Mem)
    (bc : block_classification) (stk : List RTL.Stackframe)
    (m : Mem) (bound : Block)
    (hstack : sound_stack prog ge bc stk m bound)
    (INV : ∀ b ofs n, Pos.lt b bound → bc b = .BCinvalid → n ≥ 0 →
      Mem.loadbytes m' b ofs n = Mem.loadbytes m b ofs n) :
    sound_stack prog ge bc stk m' bound := by
  apply sound_stack_ext prog ge m' bc stk m bound hstack
  intro b ofs n bytes hlt hinvalid hn hload
  rwa [INV b ofs n hlt hinvalid hn] at hload

/-- `ValueAnalysis.sound_stack_storev`. -/
theorem sound_stack_storev [CompilerOptions]
    (prog : RTL.program) (ge : RTL.genv) (chunk : MemoryChunk)
    (m : Mem) (addr v : Val) (m' : Mem) (bc : block_classification)
    (aaddr : aval) (stk : List RTL.Stackframe) (bound : Block)
    (hstore : Mem.storev chunk m addr v = some m')
    (hmatch : vmatch bc addr aaddr)
    (hstack : sound_stack prog ge bc stk m bound) :
    sound_stack prog ge bc stk m' bound := by
  cases addr with
  | Vundef => simp [Mem.storev] at hstore
  | Vint _ => simp [Mem.storev] at hstore
  | Vlong _ => simp [Mem.storev] at hstore
  | Vfloat _ => simp [Mem.storev] at hstore
  | Vsingle _ => simp [Mem.storev] at hstore
  | Vptr b ofs =>
      have hstore' : Mem.store chunk m b (POfs.unsigned ofs) v = some m' :=
        Mem.storev_store chunk b ofs v m m' hstore
      have hp : pmatch bc b ofs .Ptop := by
        have htop : vmatch bc (.Vptr b ofs) Vtop := vmatch_top hmatch
        cases htop with
        | vmatch_ifptr_p _ _ _ hp => exact hp
      cases hp with
      | pmatch_top hvalid =>
          apply sound_stack_inv prog ge m' bc stk m bound hstack
          intro b' ofs' n _ hinvalid _
          apply Mem.loadbytes_store_other chunk m b (POfs.unsigned ofs) v m'
            hstore' b' ofs' n
          left
          intro heq
          subst b'
          exact hvalid hinvalid

/-- `ValueAnalysis.sound_stack_storebytes`. -/
theorem sound_stack_storebytes [CompilerOptions]
    (prog : RTL.program) (ge : RTL.genv) (m : Mem) (b : Block)
    (ofs : Ptrofs) (bytes : List Memval) (m' : Mem)
    (bc : block_classification) (aaddr : aval)
    (stk : List RTL.Stackframe) (bound : Block)
    (hstore : Mem.storebytes m b (POfs.unsigned ofs) bytes = some m')
    (hmatch : vmatch bc (.Vptr b ofs) aaddr)
    (hstack : sound_stack prog ge bc stk m bound) :
    sound_stack prog ge bc stk m' bound := by
  have hp : pmatch bc b ofs .Ptop := by
    have htop : vmatch bc (.Vptr b ofs) Vtop := vmatch_top hmatch
    cases htop with
    | vmatch_ifptr_p _ _ _ hp => exact hp
  cases hp with
  | pmatch_top hvalid =>
      apply sound_stack_inv prog ge m' bc stk m bound hstack
      intro b' ofs' n _ hinvalid hn
      apply Mem.loadbytes_storebytes_other m b (POfs.unsigned ofs) bytes m'
        hstore b' ofs' n hn
      left
      intro heq
      subst b'
      exact hvalid hinvalid

/-- `ValueAnalysis.sound_stack_free`. -/
theorem sound_stack_free [CompilerOptions]
    (prog : RTL.program) (ge : RTL.genv) (m : Mem) (b : Block)
    (lo hi : Int) (m' : Mem) (bc : block_classification)
    (stk : List RTL.Stackframe) (bound : Block)
    (hfree : Mem.free m b lo hi = some m')
    (hstack : sound_stack prog ge bc stk m bound) :
    sound_stack prog ge bc stk m' bound := by
  apply sound_stack_ext prog ge m' bc stk m bound hstack
  intro b' ofs n bytes _ _ _ hload
  exact Mem.loadbytes_free_2 m b lo hi m' hfree b' ofs n bytes hload

/-- `ValueAnalysis.sound_stack_new_bound`. -/
theorem sound_stack_new_bound [CompilerOptions]
    (prog : RTL.program) (ge : RTL.genv) (bc : block_classification)
    (stk : List RTL.Stackframe) (m : Mem) (bound bound' : Block)
    (hstack : sound_stack prog ge bc stk m bound)
    (hbound : Pos.le bound bound') :
    sound_stack prog ge bc stk m bound' := by
  cases hstack with
  | sound_stack_nil bc m bound =>
      exact .sound_stack_nil bc m bound'
  | sound_stack_public_call bc res f sp pc e stk m bound bc' savedBound ae
      STK INCR BELOW SP SP' SAME GE AN EM =>
      exact .sound_stack_public_call bc res f sp pc e stk m bound' bc'
        savedBound ae STK (Pos.le_trans INCR hbound) BELOW SP SP' SAME GE AN EM
  | sound_stack_private_call bc res f sp pc e stk m bound bc' savedBound ae am
      STK INCR BELOW SP SP' SAME GE AN EM CONTENTS =>
      exact .sound_stack_private_call bc res f sp pc e stk m bound' bc'
        savedBound ae am STK (Pos.le_trans INCR hbound) BELOW SP SP' SAME GE AN
        EM CONTENTS

/-- `ValueAnalysis.sound_stack_exten`. -/
theorem sound_stack_exten [CompilerOptions]
    (prog : RTL.program) (ge : RTL.genv) (bc : block_classification)
    (stk : List RTL.Stackframe) (m : Mem) (bound : Block)
    (bc₁ : block_classification)
    (hstack : sound_stack prog ge bc stk m bound)
    (hsame : ∀ b, Pos.lt b bound → bc₁ b = bc b) :
    sound_stack prog ge bc₁ stk m bound := by
  cases hstack with
  | sound_stack_nil bc m bound =>
      exact .sound_stack_nil bc₁ m bound
  | sound_stack_public_call bc res f sp pc e stk m bound bc' savedBound ae
      STK INCR BELOW SP SP' SAME GE AN EM =>
      have hspSaved : Pos.lt sp savedBound := BELOW sp (by simp [SP'])
      have hspBound : Pos.lt sp bound := Pos.lt_le_trans hspSaved INCR
      refine .sound_stack_public_call bc₁ res f sp pc e stk m bound bc'
        savedBound ae STK INCR BELOW ?_ SP' ?_ GE AN EM
      · exact (hsame sp hspBound).trans SP
      · intro b hlt hne
        exact (hsame b (Pos.lt_le_trans hlt INCR)).trans (SAME b hlt hne)
  | sound_stack_private_call bc res f sp pc e stk m bound bc' savedBound ae am
      STK INCR BELOW SP SP' SAME GE AN EM CONTENTS =>
      have hspSaved : Pos.lt sp savedBound := BELOW sp (by simp [SP'])
      have hspBound : Pos.lt sp bound := Pos.lt_le_trans hspSaved INCR
      refine .sound_stack_private_call bc₁ res f sp pc e stk m bound bc'
        savedBound ae am STK INCR BELOW ?_ SP' ?_ GE AN EM CONTENTS
      · exact (hsame sp hspBound).trans SP
      · intro b hlt hne
        exact (hsame b (Pos.lt_le_trans hlt INCR)).trans (SAME b hlt hne)

/-- `ValueAnalysis.sound_succ_state`. -/
theorem sound_succ_state [CompilerOptions]
    (prog : RTL.program) (ge : RTL.genv)
    (bc : block_classification) (pc : node) (ae : aenv) (am : amem)
    (instr : RTL.Instruction) (ae' : aenv) (am' : amem)
    (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block)
    (pc' : node) (e' : RTL.regset) (m' : Mem)
    (hstate : PMap.get pc (analyze (romem_for prog) f) = .State ae am)
    (hcode : PTree.get pc f.fn_code = some instr)
    (hsucc : pc' ∈ successors_instr instr)
    (htrans : transfer f (romem_for prog) pc ae am = .State ae' am')
    (henv : ematch bc e' ae') (hmem : mmatch bc m' am')
    (hrom : romatch bc m' (romem_for prog))
    (hgenv : genv_match bc ge) (hsp : bc sp = .BCstack)
    (hstack : sound_stack prog ge bc s m' sp) :
    sound_state_base prog ge
      (.State s f (.Vptr sp POfs.zero) pc' e' m') := by
  obtain ⟨ae'', am'', hanalyze, henv', hmem'⟩ :=
    analyze_succ hstate hcode hsucc htrans henv hmem
  exact .sound_regular_state s f sp pc' e' m' ae'' am'' bc hstack
    hanalyze henv' hrom hmem' hgenv hsp

/-- `ValueAnalysis.sound_step_base`. -/
theorem sound_step_base [CompilerOptions] [ExternalCalls]
    (prog : RTL.program) (ge : RTL.genv)
    (st : RTL.State) (t : Trace) (st' : RTL.State)
    (hstep : RTL.Step ge st t st')
    (hsound : sound_state_base prog ge st) :
    sound_state_base prog ge st' := by
  cases hstep <;> cases hsound
  case exec_Inop.sound_regular_state =>
    rename_i s f pc rs m pc' hcode sp ae am bc hgenv hsp hanalyze henv hrom
      hmem hstack
    exact sound_succ_state prog ge bc pc ae am (.Inop pc') ae am s f sp pc' rs m
      hanalyze hcode (by simp [successors_instr])
      (by simp [transfer, hcode]) henv hmem hrom hgenv hsp hstack
  case exec_Iop.sound_regular_state =>
    rename_i s f pc rs m op args res pc' v hcode sp ae am bc hgenv hsp heval
      hanalyze henv hrom hmem hstack
    have hv : vmatch bc v (eval_static_operation op (aregs ae args)) :=
      ValueAOp.eval_static_operation_sound bc ge hgenv sp hsp op
        (rs ## args) m v (aregs ae args) heval (aregs_sound args henv)
    exact sound_succ_state prog ge bc pc ae am (.Iop op args res pc')
      (AE.set res (eval_static_operation op (aregs ae args)) ae) am
      s f sp pc' (rs # res <- v) m
      hanalyze hcode (by simp [successors_instr])
      (by simp [transfer, hcode]) (ematch_update henv hv) hmem hrom hgenv hsp
      hstack
  case exec_Iload.sound_regular_state =>
    rename_i s f pc rs m chunk addr args dst pc' a v hcode hload sp ae am bc
      hgenv hsp haddr hanalyze henv hrom hmem hstack
    have ha : vmatch bc a (eval_static_addressing addr (aregs ae args)) :=
      ValueAOp.eval_static_addressing_sound bc ge hgenv sp hsp addr
        (rs ## args) a (aregs ae args) haddr (aregs_sound args henv)
    have hv : vmatch bc v
        (loadv chunk (romem_for prog) am
          (eval_static_addressing addr (aregs ae args))) :=
      loadv_sound hload hrom hmem ha
    exact sound_succ_state prog ge bc pc ae am (.Iload chunk addr args dst pc')
      (AE.set dst
        (loadv chunk (romem_for prog) am
          (eval_static_addressing addr (aregs ae args))) ae) am
      s f sp pc' (rs # dst <- v) m
      hanalyze hcode (by simp [successors_instr])
      (by simp [transfer, hcode]) (ematch_update henv hv) hmem hrom hgenv hsp
      hstack
  case exec_Istore.sound_regular_state =>
    rename_i s f pc rs m chunk addr args src pc' a m' hcode hstore sp ae am bc
      hgenv hsp haddr hanalyze henv hrom hmem hstack
    have ha : vmatch bc a (eval_static_addressing addr (aregs ae args)) :=
      ValueAOp.eval_static_addressing_sound bc ge hgenv sp hsp addr
        (rs ## args) a (aregs ae args) haddr (aregs_sound args henv)
    have hm' : mmatch bc m'
        (storev chunk am (eval_static_addressing addr (aregs ae args))
          (areg ae src)) :=
      storev_sound hstore hmem ha (areg_sound src henv)
    have hrom' : romatch bc m' (romem_for prog) := by
      cases a with
      | Vptr b ofs =>
          exact romatch_store
            (Mem.storev_store chunk b ofs (rs # src) m m' hstore) hrom
      | _ => simp [Mem.storev] at hstore
    have hstack' : sound_stack prog ge bc s m' sp :=
      sound_stack_storev prog ge chunk m a (rs # src) m' bc
        (eval_static_addressing addr (aregs ae args)) s sp hstore ha hstack
    exact sound_succ_state prog ge bc pc ae am (.Istore chunk addr args src pc')
      ae
      (storev chunk am (eval_static_addressing addr (aregs ae args))
        (areg ae src))
      s f sp pc' rs m' hanalyze hcode (by simp [successors_instr])
      (by simp [transfer, hcode]) henv hm' hrom' hgenv hsp hstack'
  case exec_Icall.sound_regular_state =>
    rename_i s f pc rs m sig ros args res pc' fd hcode hfind hsig sp ae am bc
      hgenv hsp hanalyze henv hrom hmem hstack
    cases hguard :
        (pincl am.am_nonstack .Nonstack &&
          (aregs ae args).all (fun av => vpincl av .Nonstack)) with
    | false =>
        have htrans : transfer f (romem_for prog) pc ae am =
            .State (AE.set res Vtop ae) mafter_public_call := by
          simp [transfer, hcode, transfer_call, analyze_call, hguard]
        have hsucc := analyze_successor (s := pc') hanalyze hcode
          (by simp [successors_instr]) htrans
        rw [htrans] at hsucc
        obtain ⟨bc', hnostack, hsp', hsame, hvmatch, hgenv', hrom', hmem'⟩ :=
          anonymize_stack m sp bc ge (romem_for prog) am hgenv hrom hmem hsp
        have hstack' : sound_stack prog ge bc'
            (.Stackframe res f (.Vptr sp POfs.zero) pc' rs :: s) m
            m.nextblock :=
          .sound_stack_public_call bc' res f sp pc' rs s m m.nextblock bc
            m.nextblock ae hstack (Pos.le_refl _) hmem.mmatch_below hsp' hsp
            (fun b _ hb => hsame b hb) hgenv hsucc henv
        apply sound_state_base.sound_call_state
          (.Stackframe res f (.Vptr sp POfs.zero) pc' rs :: s) fd
          ((rs ## args)) m bc' hstack'
        · intro v hv
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
          exact hvmatch (rs # r) (areg ae r) (areg_sound r henv)
        · exact hrom'
        · exact hmem'
        · exact hgenv'
        · exact hnostack
    | true =>
        have hparts := Bool.and_eq_true_iff.mp hguard
        have htrans : transfer f (romem_for prog) pc ae am =
            .State (AE.set res (.Ifptr .Nonstack) ae)
              (mafter_private_call am) := by
          simp [transfer, hcode, transfer_call, analyze_call, hguard]
        have hsucc := analyze_successor (s := pc') hanalyze hcode
          (by simp [successors_instr]) htrans
        rw [htrans] at hsucc
        obtain ⟨bc', hnostack, hsp', hsame, hvmatch, hgenv', hrom', hmem'⟩ :=
          hide_stack m sp bc ge (romem_for prog) am hgenv hrom hmem hsp
            (pincl_ge hparts.1)
        have hstack' : sound_stack prog ge bc'
            (.Stackframe res f (.Vptr sp POfs.zero) pc' rs :: s) m
            m.nextblock :=
          .sound_stack_private_call bc' res f sp pc' rs s m m.nextblock bc
            m.nextblock ae am hstack (Pos.le_refl _) hmem.mmatch_below hsp' hsp
            (fun b _ hb => hsame b hb) hgenv hsucc henv
            (hmem.mmatch_stack sp hsp)
        apply sound_state_base.sound_call_state
          (.Stackframe res f (.Vptr sp POfs.zero) pc' rs :: s) fd
          ((rs ## args)) m bc' hstack'
        · intro v hv
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
          apply hvmatch (rs # r) (areg ae r)
          · apply vpincl_ge
            exact (List.all_eq_true.mp hparts.2) (areg ae r)
              (by exact List.mem_map.mpr ⟨r, hr, rfl⟩)
          · exact areg_sound r henv
        · exact hrom'
        · exact hmem'
        · exact hgenv'
        · exact hnostack
  case exec_Itailcall.sound_regular_state =>
    rename_i s f stackBlock pc rs m sig ros args fd m' hcode hfind hsig hfree
      ae am bc hgenv hsp hanalyze henv hrom hmem hstack
    obtain ⟨bc', hnostack, hsp', hsame, hvmatch, hgenv', hrom', hmem'⟩ :=
      anonymize_stack m stackBlock bc ge (romem_for prog) am hgenv hrom hmem
        hsp
    have hstackFree : sound_stack prog ge bc s m' stackBlock :=
      sound_stack_free prog ge m stackBlock 0 f.fn_stacksize m' bc s stackBlock
        hfree hstack
    have hstackClass : sound_stack prog ge bc' s m' stackBlock :=
      sound_stack_exten prog ge bc s m' stackBlock bc' hstackFree
        (fun b hlt => hsame b (Pos.lt_ne hlt))
    have hbound : Pos.le stackBlock m.nextblock :=
      Pos.lt_le (hmem.mmatch_below stackBlock (by simp [hsp]))
    have hstackBound : sound_stack prog ge bc' s m' m'.nextblock := by
      rw [Mem.nextblock_free m stackBlock 0 f.fn_stacksize m' hfree]
      exact sound_stack_new_bound prog ge bc' s m' stackBlock m.nextblock
        hstackClass hbound
    apply sound_state_base.sound_call_state s fd (rs ## args) m' bc' hstackBound
    · intro v hv
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
      exact hvmatch (rs # r) (areg ae r) (areg_sound r henv)
    · exact romatch_free hfree hrom'
    · exact mmatch_free hfree hmem'
    · exact hgenv'
    · exact hnostack
  case exec_Ibuiltin.sound_regular_state =>
    rename_i t s f pc rs m ef args res pc' vargs vres m' hcode hext sp ae am bc
      hgenv hsp hargs hanalyze henv hrom hmem hstack
    have hspValid : Pos.lt sp m.nextblock :=
      hmem.mmatch_below sp (by simp [hsp])
    have htransfer : transfer f (romem_for prog) pc ae am =
        transfer_builtin ae am (romem_for prog) ef args res := by
      simp [transfer, hcode]
    have defaultSound
        (hdefault : transfer f (romem_for prog) pc ae am =
          transfer_builtin_default ae am (romem_for prog) args res) :
        sound_state_base prog ge
          (.State s f (.Vptr sp POfs.zero) pc'
            (regmap_setres res vres rs) m') := by
      let aargs := args.map (abuiltin_arg ae am (romem_for prog))
      have hargsMatch : ListForall2 (vmatch bc) vargs aargs := by
        simpa [aargs] using
          (abuiltin_args_sound henv hrom hmem hgenv hsp hargs)
      cases hguard :
          (pincl am.am_nonstack .Nonstack &&
            aargs.all (fun av => vpincl av .Nonstack)) with
      | false =>
          have hguard' :
              (pincl am.am_nonstack .Nonstack &&
                (args.map (abuiltin_arg ae am (romem_for prog))).all
                  (fun av => vpincl av .Nonstack)) = false := by
            simpa [aargs] using hguard
          have hcall :
              analyze_call am
                  (args.map (abuiltin_arg ae am (romem_for prog))) =
                (Vtop, mafter_public_call) := by
            unfold analyze_call
            rw [hguard']
            simp
          have htrans : transfer f (romem_for prog) pc ae am =
              .State (set_builtin_res res Vtop ae) mafter_public_call := by
            rw [hdefault]
            unfold transfer_builtin_default
            rw [hcall]
          obtain ⟨bc1, hnostack1, hsp1, hsame1, hvmatch1, hgenv1, hrom1,
              hmem1⟩ :=
            anonymize_stack m sp bc ge (romem_for prog) am hgenv hrom hmem hsp
          have hcallArgs : ∀ v, v ∈ vargs → vmatch bc1 v Vtop := by
            intro v hv
            obtain ⟨av, hav, hmatch⟩ := ListForall2.in_left hargsMatch hv
            exact hvmatch1 v av hmatch
          obtain ⟨bc2, hincr12, hsame12, hres2, hgenv2, hrom2, hmem2,
              hnostack2, hunchanged⟩ :=
            external_call_match ef ge vargs m t vres m' bc1
              (romem_for prog) mtop hext hgenv1 hcallArgs hrom1 hmem1 hnostack1
          have hsp2 : bc2 sp = .BCother := by
            exact (hsame12 sp hspValid).trans hsp1
          have hsameCaller : ∀ b, Pos.lt b m.nextblock → b ≠ sp →
              bc b = bc2 b := by
            intro b hlt hne
            exact (hsame1 b hne).symm.trans (hsame12 b hlt).symm
          obtain ⟨bc3, hres3, henv3, hrom3, hmem3, hgenv3, hsp3, hsame3⟩ :=
            return_from_public_call bc bc2 m.nextblock sp ge rs ae vres m'
              (romem_for prog) hmem.mmatch_below hsp2 hsp hsameCaller hgenv
              henv (external_call_nextblock hext) hres2 hrom2 hmem2 hgenv2
              hnostack2
          have hstackMem : sound_stack prog ge bc s m' sp :=
            sound_stack_inv prog ge m' bc s m sp hstack
              (fun b ofs n hlt hinvalid _ =>
                hunchanged b ofs n (Pos.lt_trans hlt hspValid)
                  ((hsame1 b (Pos.lt_ne hlt)).trans hinvalid))
          have hstack3 : sound_stack prog ge bc3 s m' sp :=
            sound_stack_exten prog ge bc s m' sp bc3 hstackMem hsame3
          exact sound_succ_state prog ge bc3 pc ae am
            (.Ibuiltin ef args res pc') (set_builtin_res res Vtop ae)
            mafter_public_call s f sp pc' (regmap_setres res vres rs) m'
            hanalyze hcode (by simp [successors_instr]) htrans
            (set_builtin_res_sound res henv3 hres3) hmem3 hrom3 hgenv3 hsp3
            hstack3
      | true =>
          have hparts := Bool.and_eq_true_iff.mp hguard
          have hguard' :
              (pincl am.am_nonstack .Nonstack &&
                (args.map (abuiltin_arg ae am (romem_for prog))).all
                  (fun av => vpincl av .Nonstack)) = true := by
            simpa [aargs] using hguard
          have hcall :
              analyze_call am
                  (args.map (abuiltin_arg ae am (romem_for prog))) =
                (.Ifptr .Nonstack, mafter_private_call am) := by
            unfold analyze_call
            rw [hguard']
            simp
          have htrans : transfer f (romem_for prog) pc ae am =
              .State (set_builtin_res res (.Ifptr .Nonstack) ae)
                (mafter_private_call am) := by
            rw [hdefault]
            unfold transfer_builtin_default
            rw [hcall]
          obtain ⟨bc1, hnostack1, hsp1, hsame1, hvmatch1, hgenv1, hrom1,
              hmem1⟩ :=
            hide_stack m sp bc ge (romem_for prog) am hgenv hrom hmem hsp
              (pincl_ge hparts.1)
          have hcallArgs : ∀ v, v ∈ vargs → vmatch bc1 v Vtop := by
            intro v hv
            obtain ⟨av, hav, hmatch⟩ := ListForall2.in_left hargsMatch hv
            apply hvmatch1 v av
            · apply vpincl_ge
              exact (List.all_eq_true.mp hparts.2) av hav
            · exact hmatch
          obtain ⟨bc2, hincr12, hsame12, hres2, hgenv2, hrom2, hmem2,
              hnostack2, hunchanged⟩ :=
            external_call_match ef ge vargs m t vres m' bc1
              (romem_for prog) mtop hext hgenv1 hcallArgs hrom1 hmem1 hnostack1
          have hsp2 : bc2 sp = .BCinvalid := by
            exact (hsame12 sp hspValid).trans hsp1
          have hsameCaller : ∀ b, Pos.lt b m.nextblock → b ≠ sp →
              bc b = bc2 b := by
            intro b hlt hne
            exact (hsame1 b hne).symm.trans (hsame12 b hlt).symm
          have hcontents : bmatch bc m' sp am.am_stack := by
            apply bmatch_inv (hmem.mmatch_stack sp hsp)
            intro ofs n _
            exact hunchanged sp ofs n hspValid hsp1
          obtain ⟨bc3, hres3, henv3, hrom3, hmem3, hgenv3, hsp3, hsame3⟩ :=
            return_from_private_call bc bc2 m.nextblock sp ge rs ae vres m'
              (romem_for prog) am hmem.mmatch_below hsp2 hsp hsameCaller hgenv
              henv hcontents (external_call_nextblock hext)
              hres2 hrom2 hmem2 hgenv2 hnostack2
          have hstackMem : sound_stack prog ge bc s m' sp :=
            sound_stack_inv prog ge m' bc s m sp hstack
              (fun b ofs n hlt hinvalid _ =>
                hunchanged b ofs n (Pos.lt_trans hlt hspValid)
                  ((hsame1 b (Pos.lt_ne hlt)).trans hinvalid))
          have hstack3 : sound_stack prog ge bc3 s m' sp :=
            sound_stack_exten prog ge bc s m' sp bc3 hstackMem hsame3
          exact sound_succ_state prog ge bc3 pc ae am
            (.Ibuiltin ef args res pc')
            (set_builtin_res res (.Ifptr .Nonstack) ae)
            (mafter_private_call am) s f sp pc'
            (regmap_setres res vres rs) m' hanalyze hcode
            (by simp [successors_instr]) htrans
            (set_builtin_res_sound res henv3 hres3) hmem3 hrom3 hgenv3 hsp3
            hstack3
    cases ef with
    | EF_external name sig =>
        exact defaultSound (by simpa [transfer_builtin] using htransfer)
    | EF_runtime name sig =>
        exact defaultSound (by simpa [transfer_builtin] using htransfer)
    | EF_malloc =>
        exact defaultSound (by simpa [transfer_builtin] using htransfer)
    | EF_free =>
        exact defaultSound (by simpa [transfer_builtin] using htransfer)
    | EF_inline_asm text sig clobbers =>
        exact defaultSound (by simpa [transfer_builtin] using htransfer)
    | EF_builtin name sig =>
        cases hlk : lookup_builtin_function name sig with
        | none =>
            exact defaultSound
              (by simpa [transfer_builtin, hlk] using htransfer)
        | some bf =>
            cases hstatic :
                eval_static_builtin_function ae am (romem_for prog) bf args with
            | none =>
                exact defaultSound
                  (by simpa [transfer_builtin, hlk, hstatic] using htransfer)
            | some av =>
                change builtin_or_external_sem name sig (Genv.to_senv ge)
                  vargs m t vres m' at hext
                simp only [builtin_or_external_sem, hlk] at hext
                cases hext
                rename_i hsem
                have hv := eval_static_builtin_function_sound bf henv hrom hmem
                  hgenv hsp hargs hstatic hsem
                have htrans : transfer f (romem_for prog) pc ae am =
                    .State (set_builtin_res res av ae) am := by
                  simpa [transfer_builtin, hlk, hstatic] using htransfer
                exact sound_succ_state prog ge bc pc ae am
                  (.Ibuiltin (.EF_builtin name sig) args res pc')
                  (set_builtin_res res av ae) am s f sp pc'
                  (regmap_setres res vres rs) m hanalyze hcode
                  (by simp [successors_instr]) htrans
                  (set_builtin_res_sound res henv hv) hmem hrom hgenv hsp hstack
    | EF_vload chunk =>
        cases args with
        | nil =>
            exact defaultSound
              (by simpa [transfer_builtin] using htransfer)
        | cons addr rest =>
            cases rest with
            | nil =>
                change VolatileLoadSem chunk (Genv.to_senv ge) vargs m t vres m'
                  at hext
                cases hext with
                | intro b ofs _ _ _ hvload =>
                    cases hargs with
                    | cons harg htail =>
                        cases htail
                        have haddr :=
                          abuiltin_arg_sound henv hrom hmem hgenv hsp harg
                        have htrans : transfer f (romem_for prog) pc ae am =
                            .State
                              (set_builtin_res res
                                (if va_strict () then
                                  vlub
                                    (loadv chunk (romem_for prog) am
                                      (abuiltin_arg ae am (romem_for prog) addr))
                                    (vnormalize chunk (.Ifptr .Glob))
                                else vnormalize chunk Vtop) ae)
                              am := by
                          simpa [transfer_builtin] using htransfer
                        have hv : vmatch bc vres
                            (if va_strict () then
                              vlub
                                (loadv chunk (romem_for prog) am
                                  (abuiltin_arg ae am (romem_for prog) addr))
                                (vnormalize chunk (.Ifptr .Glob))
                            else vnormalize chunk Vtop) := by
                          cases hvload with
                          | volatile_load_vol id ev v hvol hfind hmatch =>
                              have hglobal : vmatch bc v (.Ifptr .Glob) := by
                                cases chunk <;> cases hmatch
                                all_goals first
                                  | exact .vmatch_ifptr_i _ .Glob
                                  | exact .vmatch_ifptr_l _ .Glob
                                  | exact .vmatch_ifptr_f _ .Glob
                                  | exact .vmatch_ifptr_s _ .Glob
                                  | (apply vmatch.vmatch_ifptr_p _ _ .Glob
                                     apply pmatch.pmatch_glob _
                                     apply (hgenv.1 _ _).mp
                                     simpa [Genv.to_senv] using ‹_›)
                              cases va_strict () with
                              | false =>
                                  simp only [Bool.false_eq_true, ↓reduceIte]
                                  exact vnormalize_sound chunk
                                    (vmatch_top hglobal)
                              | true =>
                                  simp only [↓reduceIte]
                                  exact vmatch_lub_r _
                                    (vnormalize_sound chunk hglobal)
                          | volatile_load_nonvol _ hvol hload =>
                              have hloaded := loadv_sound hload hrom hmem haddr
                              cases va_strict () with
                              | false =>
                                  simp only [Bool.false_eq_true, ↓reduceIte]
                                  exact vnormalize_cast chunk m b
                                    (POfs.unsigned ofs) vres .Ptop
                                    (Mem.loadv_load chunk b ofs vres m hload)
                                    (vmatch_top hloaded)
                              | true =>
                                  simp only [↓reduceIte]
                                  exact vmatch_lub_l _ hloaded
                        exact sound_succ_state prog ge bc pc ae am
                          (.Ibuiltin (.EF_vload chunk) [addr] res pc')
                          (set_builtin_res res
                            (if va_strict () then
                              vlub
                                (loadv chunk (romem_for prog) am
                                  (abuiltin_arg ae am (romem_for prog) addr))
                                (vnormalize chunk (.Ifptr .Glob))
                            else vnormalize chunk Vtop) ae)
                          am s f sp pc' (regmap_setres res vres rs) m hanalyze
                          hcode (by simp [successors_instr]) htrans
                          (set_builtin_res_sound res henv hv) hmem hrom hgenv hsp
                          hstack
            | cons extra tail =>
                exact defaultSound
                  (by simpa [transfer_builtin] using htransfer)
    | EF_vstore chunk =>
        cases args with
        | nil =>
            exact defaultSound
              (by simpa [transfer_builtin] using htransfer)
        | cons addr rest =>
            cases rest with
            | nil =>
                exact defaultSound
                  (by simpa [transfer_builtin] using htransfer)
            | cons value tail =>
                cases tail with
                | cons extra tail =>
                    exact defaultSound
                      (by simpa [transfer_builtin] using htransfer)
                | nil =>
                    change VolatileStoreSem chunk (Genv.to_senv ge) vargs m t
                      vres m' at hext
                    cases hext with
                    | intro b ofs _ v _ _ hvstore =>
                        cases hargs with
                        | cons hargAddr hargsTail =>
                            cases hargsTail with
                            | cons hargValue hargsNil =>
                                cases hargsNil
                                have haddr := abuiltin_arg_sound henv hrom hmem
                                  hgenv hsp hargAddr
                                have hvalue := abuiltin_arg_sound henv hrom hmem
                                  hgenv hsp hargValue
                                have hv : vmatch bc .Vundef ntop :=
                                  .vmatch_num_undef .Pbot
                                have htrans :
                                    transfer f (romem_for prog) pc ae am =
                                      .State (set_builtin_res res ntop ae)
                                        (mlub am
                                          (storev chunk am
                                            (abuiltin_arg ae am
                                              (romem_for prog) addr)
                                            (abuiltin_arg ae am
                                              (romem_for prog) value))) := by
                                  simpa [transfer_builtin] using htransfer
                                cases hvstore with
                                | volatile_store_vol id ev v hvol hfind hmatch =>
                                    exact sound_succ_state prog ge bc pc ae am
                                      (.Ibuiltin (.EF_vstore chunk)
                                        [addr, value] res pc')
                                      (set_builtin_res res ntop ae)
                                      (mlub am
                                        (storev chunk am
                                          (abuiltin_arg ae am
                                            (romem_for prog) addr)
                                          (abuiltin_arg ae am
                                            (romem_for prog) value)))
                                      s f sp pc' (regmap_setres res .Vundef rs) m
                                      hanalyze hcode (by simp [successors_instr])
                                      htrans (set_builtin_res_sound res henv hv)
                                      (mmatch_lub_l hmem) hrom hgenv hsp hstack
                                | volatile_store_nonvol v m' hvol hstore =>
                                    have hmem' : mmatch bc m'
                                        (mlub am
                                          (storev chunk am
                                            (abuiltin_arg ae am
                                              (romem_for prog) addr)
                                            (abuiltin_arg ae am
                                              (romem_for prog) value))) :=
                                      mmatch_lub_r
                                        (storev_sound hstore hmem haddr hvalue)
                                    have hrom' : romatch bc m'
                                        (romem_for prog) :=
                                      romatch_store
                                        (Mem.storev_store chunk b ofs v m m'
                                          hstore) hrom
                                    have hstack' : sound_stack prog ge bc s m' sp :=
                                      sound_stack_storev prog ge chunk m
                                        (.Vptr b ofs) v m' bc
                                        (abuiltin_arg ae am (romem_for prog) addr)
                                        s sp hstore haddr hstack
                                    exact sound_succ_state prog ge bc pc ae am
                                      (.Ibuiltin (.EF_vstore chunk)
                                        [addr, value] res pc')
                                      (set_builtin_res res ntop ae)
                                      (mlub am
                                        (storev chunk am
                                          (abuiltin_arg ae am
                                            (romem_for prog) addr)
                                          (abuiltin_arg ae am
                                            (romem_for prog) value)))
                                      s f sp pc' (regmap_setres res .Vundef rs)
                                      m' hanalyze hcode
                                      (by simp [successors_instr]) htrans
                                      (set_builtin_res_sound res henv hv) hmem'
                                      hrom' hgenv hsp hstack'
    | EF_memcpy sz al =>
        cases args with
        | nil =>
            exact defaultSound
              (by simpa [transfer_builtin] using htransfer)
        | cons dst rest =>
            cases rest with
            | nil =>
                exact defaultSound
                  (by simpa [transfer_builtin] using htransfer)
            | cons src tail =>
                cases tail with
                | cons extra tail =>
                    exact defaultSound
                      (by simpa [transfer_builtin] using htransfer)
                | nil =>
                    change ExtcallMemcpySem sz al (Genv.to_senv ge) vargs m t
                      vres m' at hext
                    cases hext with
                    | intro bdst odst bsrc osrc _ bytes _ halign hsize
                        halignSize hsrcAlign hdstAlign hsep hload hstore =>
                        cases hargs with
                        | cons hargDst hargsTail =>
                            cases hargsTail with
                            | cons hargSrc hargsNil =>
                                cases hargsNil
                                have hdst := abuiltin_arg_sound henv hrom hmem
                                  hgenv hsp hargDst
                                have hsrc := abuiltin_arg_sound henv hrom hmem
                                  hgenv hsp hargSrc
                                have hv : vmatch bc .Vundef ntop :=
                                  .vmatch_num_undef .Pbot
                                have hmem' : mmatch bc m'
                                    (storebytes am
                                      (aptr_of_aval
                                        (abuiltin_arg ae am (romem_for prog) dst))
                                      sz
                                      (loadbytes am (romem_for prog)
                                        (aptr_of_aval
                                          (abuiltin_arg ae am
                                            (romem_for prog) src)))) := by
                                  apply storebytes_sound hstore hmem
                                    (match_aptr_of_aval hdst)
                                    (Mem.loadbytes_length m bsrc
                                      (POfs.unsigned osrc) sz bytes hload)
                                  intro b' ofs' qty i hfragment
                                  exact loadbytes_sound hload hrom hmem
                                    (match_aptr_of_aval hsrc) hfragment
                                have hrom' : romatch bc m'
                                    (romem_for prog) :=
                                  romatch_storebytes hstore hrom
                                have hstack' : sound_stack prog ge bc s m' sp :=
                                  sound_stack_storebytes prog ge m bdst odst bytes
                                    m' bc
                                    (abuiltin_arg ae am (romem_for prog) dst)
                                    s sp hstore hdst hstack
                                have htrans :
                                    transfer f (romem_for prog) pc ae am =
                                      .State (set_builtin_res res ntop ae)
                                        (storebytes am
                                          (aptr_of_aval
                                            (abuiltin_arg ae am
                                              (romem_for prog) dst))
                                          sz
                                          (loadbytes am (romem_for prog)
                                            (aptr_of_aval
                                              (abuiltin_arg ae am
                                                (romem_for prog) src)))) := by
                                  simpa [transfer_builtin] using htransfer
                                exact sound_succ_state prog ge bc pc ae am
                                  (.Ibuiltin (.EF_memcpy sz al) [dst, src] res pc')
                                  (set_builtin_res res ntop ae)
                                  (storebytes am
                                    (aptr_of_aval
                                      (abuiltin_arg ae am (romem_for prog) dst))
                                    sz
                                    (loadbytes am (romem_for prog)
                                      (aptr_of_aval
                                        (abuiltin_arg ae am
                                          (romem_for prog) src))))
                                  s f sp pc' (regmap_setres res .Vundef rs) m'
                                  hanalyze hcode (by simp [successors_instr])
                                  htrans (set_builtin_res_sound res henv hv) hmem'
                                  hrom' hgenv hsp hstack'
    | EF_annot kind text targs =>
        change ExtcallAnnotSem text targs (Genv.to_senv ge) vargs m t vres m'
          at hext
        cases hext
        rename_i eventArgs hmatch
        have hv : vmatch bc .Vundef ntop := .vmatch_num_undef .Pbot
        have htrans : transfer f (romem_for prog) pc ae am =
            .State (set_builtin_res res ntop ae) am := by
          simpa [transfer_builtin] using htransfer
        exact sound_succ_state prog ge bc pc ae am
          (.Ibuiltin (.EF_annot kind text targs) args res pc')
          (set_builtin_res res ntop ae) am s f sp pc'
          (regmap_setres res .Vundef rs) m hanalyze hcode
          (by simp [successors_instr]) htrans
          (set_builtin_res_sound res henv hv) hmem hrom hgenv hsp hstack
    | EF_annot_val kind text targ =>
        cases args with
        | nil =>
            exact defaultSound
              (by simpa [transfer_builtin] using htransfer)
        | cons arg rest =>
            cases rest with
            | cons extra tail =>
                exact defaultSound
                  (by simpa [transfer_builtin] using htransfer)
            | nil =>
                change ExtcallAnnotValSem text targ (Genv.to_senv ge) vargs m t
                  vres m' at hext
                cases hext
                rename_i eventArg hmatch
                cases hargs with
                | cons harg htail =>
                    cases htail
                    have hv :=
                      abuiltin_arg_sound henv hrom hmem hgenv hsp harg
                    have htrans : transfer f (romem_for prog) pc ae am =
                        .State
                          (set_builtin_res res
                            (abuiltin_arg ae am (romem_for prog) arg) ae) am := by
                      simpa [transfer_builtin] using htransfer
                    exact sound_succ_state prog ge bc pc ae am
                      (.Ibuiltin (.EF_annot_val kind text targ) [arg] res pc')
                      (set_builtin_res res
                        (abuiltin_arg ae am (romem_for prog) arg) ae) am
                      s f sp pc' (regmap_setres res vres rs) m hanalyze hcode
                      (by simp [successors_instr]) htrans
                      (set_builtin_res_sound res henv hv) hmem hrom hgenv hsp
                      hstack
    | EF_debug kind text targs =>
        change ExtcallDebugSem (Genv.to_senv ge) vargs m t vres m' at hext
        cases hext
        have hv : vmatch bc .Vundef ntop := .vmatch_num_undef .Pbot
        have htrans : transfer f (romem_for prog) pc ae am =
            .State (set_builtin_res res ntop ae) am := by
          simpa [transfer_builtin] using htransfer
        exact sound_succ_state prog ge bc pc ae am
          (.Ibuiltin (.EF_debug kind text targs) args res pc')
          (set_builtin_res res ntop ae) am s f sp pc'
          (regmap_setres res .Vundef rs) m hanalyze hcode
          (by simp [successors_instr]) htrans
          (set_builtin_res_sound res henv hv) hmem hrom hgenv hsp hstack
  case exec_Icond.sound_regular_state =>
    rename_i s f pc rs m cond args ifso ifnot b pc' hcode heval hpc sp ae am bc
      hgenv hsp hanalyze henv hrom hmem hstack
    subst pc'
    exact sound_succ_state prog ge bc pc ae am
      (.Icond cond args ifso ifnot) ae am s f sp
      (if b = true then ifso else ifnot) rs m hanalyze hcode
      (by cases b <;> simp [successors_instr])
      (by simp [transfer, hcode]) henv hmem hrom hgenv hsp hstack
  case exec_Ijumptable.sound_regular_state =>
    rename_i s f pc rs m arg table n pc' hcode harg hnth sp ae am bc hgenv hsp
      hanalyze henv hrom hmem hstack
    exact sound_succ_state prog ge bc pc ae am (.Ijumptable arg table) ae am
      s f sp pc' rs m hanalyze hcode
      (by simpa [successors_instr] using list_nth_z_in hnth)
      (by simp [transfer, hcode]) henv hmem hrom hgenv hsp hstack
  case exec_Ireturn.sound_regular_state =>
    rename_i s f stackBlock pc rs m result m' hcode hfree ae am bc hgenv hsp
      hanalyze henv hrom hmem hstack
    obtain ⟨bc', hnostack, hsp', hsame, hvmatch, hgenv', hrom', hmem'⟩ :=
      anonymize_stack m stackBlock bc ge (romem_for prog) am hgenv hrom hmem
        hsp
    have hstackFree : sound_stack prog ge bc s m' stackBlock :=
      sound_stack_free prog ge m stackBlock 0 f.fn_stacksize m' bc s stackBlock
        hfree hstack
    have hstackClass : sound_stack prog ge bc' s m' stackBlock :=
      sound_stack_exten prog ge bc s m' stackBlock bc' hstackFree
        (fun b hlt => hsame b (Pos.lt_ne hlt))
    have hbound : Pos.le stackBlock m.nextblock :=
      Pos.lt_le (hmem.mmatch_below stackBlock (by simp [hsp]))
    have hstackBound : sound_stack prog ge bc' s m' m'.nextblock := by
      rw [Mem.nextblock_free m stackBlock 0 f.fn_stacksize m' hfree]
      exact sound_stack_new_bound prog ge bc' s m' stackBlock m.nextblock
        hstackClass hbound
    apply sound_state_base.sound_return_state s
      (regmap_optget result .Vundef rs) m' bc' hstackBound
    · cases result with
      | none => exact .vmatch_ifptr_undef .Ptop
      | some r =>
          exact hvmatch (rs # r) (areg ae r) (areg_sound r henv)
    · exact romatch_free hfree hrom'
    · exact mmatch_free hfree hmem'
    · exact hgenv'
    · exact hnostack
  case exec_function_internal.sound_call_state =>
    rename_i s f args m m' stackBlock hargs halloc bc hgenv hnostack hargmatch
      hrom hmem hstack
    obtain ⟨bc', hincr, hsp', hgenv', hrom', hentryMem, hsame, hvmatch⟩ :=
      allocate_stack m f.fn_stacksize m' stackBlock bc ge (romem_for prog) mtop
        halloc hgenv hrom hmem hnostack
    have hargmatch' : ∀ v, v ∈ args → vmatch bc' v (.Ifptr .Nonstack) := by
      intro v hv
      exact hvmatch v Vtop (hargmatch v hv)
    obtain ⟨ae', am', hanalyze', henv', hmem'⟩ :=
      analyze_entrypoint hargmatch' hargs hentryMem
    have hstackMem : sound_stack prog ge bc s m' m.nextblock :=
      sound_stack_inv prog ge m' bc s m m.nextblock hstack
        (fun b ofs n hlt _ _ =>
          Mem.loadbytes_alloc_unchanged m 0 f.fn_stacksize m' stackBlock halloc
            b ofs n hlt)
    have hstackClass : sound_stack prog ge bc' s m' m.nextblock :=
      sound_stack_exten prog ge bc s m' m.nextblock bc' hstackMem
        (fun b hlt => hsame b (by
          rw [Mem.alloc_result m 0 f.fn_stacksize m' stackBlock halloc]
          exact hlt))
    have hstack' : sound_stack prog ge bc' s m' stackBlock := by
      rw [Mem.alloc_result m 0 f.fn_stacksize m' stackBlock halloc]
      exact hstackClass
    exact .sound_regular_state s f stackBlock f.fn_entrypoint
      (init_regs args f.fn_params) m' ae' am' bc' hstack' hanalyze' henv' hrom'
      hmem' hgenv' hsp'
  case exec_function_external.sound_call_state =>
    rename_i t s ef args res m m' hext bc hgenv hnostack hargmatch hrom hmem
      hstack
    obtain ⟨bc', hincr, hsame, hres, hgenv', hrom', hmem', hnostack',
        hunchanged⟩ :=
      external_call_match ef ge args m t res m' bc (romem_for prog) mtop hext
        hgenv hargmatch hrom hmem hnostack
    have hstackMem : sound_stack prog ge bc s m' m.nextblock :=
      sound_stack_inv prog ge m' bc s m m.nextblock hstack
        (fun b ofs n hlt hinvalid _ => hunchanged b ofs n hlt hinvalid)
    have hstackClass : sound_stack prog ge bc' s m' m.nextblock :=
      sound_stack_exten prog ge bc s m' m.nextblock bc' hstackMem hsame
    have hstack' : sound_stack prog ge bc' s m' m'.nextblock :=
      sound_stack_new_bound prog ge bc' s m' m.nextblock m'.nextblock
        hstackClass (external_call_nextblock hext)
    exact .sound_return_state s res m' bc' hstack' hres hrom' hmem' hgenv'
      hnostack'
  case exec_return.sound_return_state =>
    rename_i res f sp pc rs s vres m bc hgenv hnostack hres hrom hmem hstack
    cases hstack with
    | sound_stack_public_call =>
        rename_i stackBlock caller bound ae hbelow hcallerSp hcallerGenv
          hcalleeSp hsame hanalyze henv hcallerStack hbound
        obtain ⟨bc', hres', henv', hrom', hmem', hgenv', hsp', hsame'⟩ :=
          return_from_public_call caller bc bound stackBlock ge rs ae vres m
            (romem_for prog) hbelow hcalleeSp hcallerSp
            (fun b hlt hne => (hsame b hlt hne).symm) hcallerGenv henv hbound
            hres hrom hmem hgenv hnostack
        have hstack' : sound_stack prog ge bc' s m stackBlock :=
          sound_stack_exten prog ge caller s m stackBlock bc' hcallerStack
            hsame'
        cases hpoint : PMap.get pc (analyze (romem_for prog) f) with
        | Bot =>
            rw [hpoint] at hanalyze
            contradiction
        | State ae' am' =>
            rw [hpoint] at hanalyze
            exact .sound_regular_state s f stackBlock pc (rs # res <- vres) m
              ae' am' bc' hstack' hpoint
              (ematch_ge (ematch_update henv' hres') hanalyze.1) hrom'
              (hanalyze.2 bc' m hmem') hgenv' hsp'
    | sound_stack_private_call =>
        rename_i stackBlock caller bound ae am hbelow hcallerSp hcallerGenv
          hcalleeSp hsame hanalyze henv hcontents hcallerStack hbound
        obtain ⟨bc', hres', henv', hrom', hmem', hgenv', hsp', hsame'⟩ :=
          return_from_private_call caller bc bound stackBlock ge rs ae vres m
            (romem_for prog) am hbelow hcalleeSp hcallerSp
            (fun b hlt hne => (hsame b hlt hne).symm) hcallerGenv henv
            hcontents hbound hres hrom hmem hgenv hnostack
        have hstack' : sound_stack prog ge bc' s m stackBlock :=
          sound_stack_exten prog ge caller s m stackBlock bc' hcallerStack
            hsame'
        cases hpoint : PMap.get pc (analyze (romem_for prog) f) with
        | Bot =>
            rw [hpoint] at hanalyze
            contradiction
        | State ae' am' =>
            rw [hpoint] at hanalyze
            exact .sound_regular_state s f stackBlock pc (rs # res <- vres) m
              ae' am' bc' hstack' hpoint
              (ematch_ge (ematch_update henv' hres') hanalyze.1) hrom'
              (hanalyze.2 bc' m hmem') hgenv' hsp'

/-- `ValueAnalysis.sound_state`. -/
inductive sound_state [CompilerOptions] (prog : RTL.program) : RTL.State → Prop where
  | sound_state_intro (st : RTL.State)
      (SOUND : ∀ cunit, linkorder cunit prog →
        sound_state_base cunit (Genv.globalenv prog) st) :
      sound_state prog st

/-- `ValueAnalysis.sound_step`. -/
theorem sound_step [CompilerOptions] [ExternalCalls]
    (prog : RTL.program) (st : RTL.State) (t : Trace) (st' : RTL.State)
    (hstep : RTL.Step (Genv.globalenv prog) st t st')
    (hsound : sound_state prog st) :
    sound_state prog st' := by
  cases hsound with
  | sound_state_intro hs =>
      apply sound_state.sound_state_intro st'
      intro cunit hlink
      exact sound_step_base cunit (Genv.globalenv prog) st t st' hstep
        (hs cunit hlink)

/-- `ValueAnalysis.sound_state_inv`. -/
theorem sound_state_inv [CompilerOptions]
    (prog : RTL.program) (st : RTL.State) (cunit : RTL.program)
    (hsound : sound_state prog st) (hlink : linkorder cunit prog) :
    sound_state_base cunit (Genv.globalenv prog) st := by
  cases hsound with
  | sound_state_intro hs => exact hs cunit hlink

/-- `ValueAnalysis.initial_block_classification`. -/
theorem initial_block_classification [CompilerOptions]
    (prog : RTL.program) {m : Mem}
    (hinit : Genv.init_mem prog = some m) :
    ∃ bc : block_classification,
      genv_match bc (Genv.globalenv prog) ∧
      bc_below bc m.nextblock ∧
      bc_nostack bc ∧
      (∀ b id, bc b = .BCglob id →
        Genv.find_symbol (Genv.globalenv prog) id = some b) ∧
      (∀ b, Mem.valid_block m b → bc b ≠ .BCinvalid) := by
  let ge := Genv.globalenv prog
  let f : Block → block_class := fun b =>
    if Pos.lt b ge.genv_next then
      match Genv.invert_symbol ge b with
      | none => .BCother
      | some id => .BCglob id
    else .BCinvalid
  have f_ne_stack (b : Block) : f b ≠ .BCstack := by
    unfold f
    split
    · split <;> simp
    · simp
  have f_glob_inv {b : Block} {id : Ident} (h : f b = .BCglob id) :
      Genv.invert_symbol ge b = some id := by
    unfold f at h
    split at h
    · cases hinv : Genv.invert_symbol ge b with
      | none =>
          simp only [hinv] at h
          contradiction
      | some id' =>
          simp only [hinv] at h
          injection h with hid
          subst id'
          rfl
    · contradiction
  have f_stack : ∀ b₁ b₂,
      f b₁ = .BCstack → f b₂ = .BCstack → b₁ = b₂ := by
    intro b₁ b₂ h₁ _
    exact (f_ne_stack b₁ h₁).elim
  have f_glob : ∀ b₁ b₂ id,
      f b₁ = .BCglob id → f b₂ = .BCglob id → b₁ = b₂ := by
    intro b₁ b₂ id h₁ h₂
    have hs₁ := Genv.invert_find_symbol (f_glob_inv h₁)
    have hs₂ := Genv.invert_find_symbol (f_glob_inv h₂)
    rw [hs₁] at hs₂
    injection hs₂
  let bc : block_classification :=
    { bc_img := f
      bc_stack := f_stack
      bc_glob := f_glob }
  refine ⟨bc, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro id b
      constructor
      · intro hs
        change Genv.find_symbol ge id = some b at hs
        have hlt : Pos.lt b ge.genv_next := ge.genv_symb_range hs
        have hi := Genv.find_invert_symbol hs
        change f b = .BCglob id
        simp only [f, if_pos hlt, hi]
      · intro hb
        change f b = .BCglob id at hb
        exact Genv.invert_find_symbol (f_glob_inv hb)
    · intro b hlt
      change f b ≠ .BCinvalid ∧ f b ≠ .BCstack
      constructor
      · unfold f
        rw [if_pos hlt]
        cases Genv.invert_symbol ge b <;> intro h <;> contradiction
      · exact f_ne_stack b
  · intro b hb
    have hnext : ge.genv_next = m.nextblock :=
      Genv.init_mem_genv_next prog hinit
    by_cases hlt : Pos.lt b ge.genv_next
    · rwa [hnext] at hlt
    · exfalso
      apply hb
      change f b = .BCinvalid
      simp only [f, if_neg hlt]
  · intro b
    change f b ≠ .BCstack
    exact f_ne_stack b
  · intro b id hb
    change f b = .BCglob id at hb
    exact Genv.invert_find_symbol (f_glob_inv hb)
  · intro b hvalid
    change f b ≠ .BCinvalid
    have hnext : ge.genv_next = m.nextblock :=
      Genv.init_mem_genv_next prog hinit
    have hlt : Pos.lt b ge.genv_next := by
      rw [hnext]
      exact hvalid
    unfold f
    rw [if_pos hlt]
    cases Genv.invert_symbol ge b <;> intro h <;> contradiction

/-- `ValueAnalysis.store_zeros_same`. -/
theorem store_zeros_same [CompilerOptions]
    (bc : block_classification) (p : aptr) (m : Mem) (b : Block)
    (pos n : Int) (m' : Mem)
    (hstore : Genv.store_zeros m b pos n = some m')
    (hmatch : smatch bc m b p) :
    smatch bc m' b p := by
  have preserveFragment (q : Int) (b' : Block) (ofs' : Ptrofs)
      (qty : Quantity) (i : Nat)
      (hload : Mem.loadbytes m' b q 1 =
        some [.Fragment (.Vptr b' ofs') qty i]) :
      Mem.loadbytes m b q 1 = some [.Fragment (.Vptr b' ofs') qty i] := by
    by_cases hinside : pos ≤ q ∧ q < pos + n
    · have hz : Mem.loadbytes m' b q 1 = some [.Byte 0#8] := by
        simpa using Genv.store_zeros_loadbytes hstore q 1 hinside.1 (by omega)
      rw [hload] at hz
      simp at hz
    · have hu := Genv.store_zeros_unchanged
          (fun bx ofs => bx = b ∧ ofs = q) hstore (by
            intro ofs hlo hhi hp
            rcases hp with ⟨_, hq⟩
            subst ofs
            exact hinside ⟨hlo, hhi⟩)
      have hr := Mem.loadbytes_range_perm m' b q 1
        [.Fragment (.Vptr b' ofs') qty i] hload
      have hvalid' : Mem.valid_block m' b :=
        Mem.perm_valid_block m' b q .Cur .Readable
          (hr q (by constructor <;> omega))
      have hvalid : Mem.valid_block m b := by
        unfold Mem.valid_block at hvalid' ⊢
        rw [Genv.store_zeros_nextblock hstore] at hvalid'
        exact hvalid'
      rw [← Mem.loadbytes_unchanged_on_1 hu hvalid]
      · exact hload
      · intro ofs hlo hhi
        exact ⟨rfl, by omega⟩
  have fragmentOfPointer (chunk : MemoryChunk) (q : Int)
      (b' : Block) (ofs' : Ptrofs)
      (hload : Mem.load chunk m' b q = some (.Vptr b' ofs')) :
      ∃ bytes qty i,
        Mem.loadbytes m' b q (size_chunk chunk) = some bytes ∧
          Memval.Fragment (.Vptr b' ofs') qty i ∈ bytes := by
    rcases Mem.load_loadbytes chunk m' b q (.Vptr b' ofs') hload with
      ⟨bytes, hbytes, hdecode⟩
    cases bytes with
    | nil =>
        have hlen := Mem.loadbytes_length m' b q (size_chunk chunk) [] hbytes
        have hpos := size_chunk_pos chunk
        simp at hlen
        omega
    | cons byte rest =>
        have hshape := decode_val_shape chunk byte rest
        generalize heq : decode_val chunk (byte :: rest) = result at hshape hdecode
        cases hshape with
        | f val qty i tail hchunks hqty hsize hrest =>
            have hval : Val.load_result chunk val = .Vptr b' ofs' :=
              hdecode.symm
            have hv : val = .Vptr b' ofs' := by
              rcases hchunks with rfl | rfl | rfl | rfl <;>
                cases val <;> simp [Val.load_result, Archi.ptr64] at hval ⊢
              all_goals exact hval
            subst val
            exact ⟨_, qty, i, hbytes, List.mem_cons_self⟩
        | b =>
            subst result
            contradiction
        | u tail => exact Val.noConfusion hdecode
  constructor
  · intro chunk q v hload
    apply vmatch_ifptr v p
    intro b' ofs' heq
    subst v
    obtain ⟨bytes, qty, i, hbytes, hmem⟩ :=
      fragmentOfPointer chunk q b' ofs' hload
    obtain ⟨loc, _, _, hfragment⟩ :=
      In_loadbytes m' b (.Fragment (.Vptr b' ofs') qty i)
        (size_chunk chunk) q bytes hbytes hmem
    exact hmatch.2 loc b' ofs' qty i
      (preserveFragment loc b' ofs' qty i hfragment)
  · intro q b' ofs' qty i hload
    exact hmatch.2 q b' ofs' qty i
      (preserveFragment q b' ofs' qty i hload)

/-- `ValueAnalysis.store_zeros_other`. -/
theorem store_zeros_other [CompilerOptions]
    (bc : block_classification) (b' : Block) (ab : ablock)
    (m : Mem) (b : Block) (pos n : Int) (m' : Mem)
    (hstore : Genv.store_zeros m b pos n = some m')
    (hne : b' ≠ b) (hmatch : bmatch bc m b' ab) :
    bmatch bc m' b' ab := by
  apply bmatch_ext hmatch
  intro ofs len bytes hload hlen
  by_cases hzero : len = 0
  · subst len
    have hbytesLen := Mem.loadbytes_length m' b' ofs 0 bytes hload
    simp at hbytesLen
    subst bytes
    exact Mem.loadbytes_empty m b' ofs 0 (by omega)
  · have hr := Mem.loadbytes_range_perm m' b' ofs len bytes hload
    have hpositive : 0 < len := by omega
    have hvalid' : Mem.valid_block m' b' :=
      Mem.perm_valid_block m' b' ofs .Cur .Readable
        (hr ofs (by constructor <;> omega))
    have hvalid : Mem.valid_block m b' := by
      unfold Mem.valid_block at hvalid' ⊢
      rw [Genv.store_zeros_nextblock hstore] at hvalid'
      exact hvalid'
    have hu := Genv.store_zeros_unchanged
      (fun bx _ => bx = b') hstore (by
        intro q hlo hhi heq
        exact hne heq.symm)
    rw [← Mem.loadbytes_unchanged_on_1 hu hvalid]
    · exact hload
    · intro q hlo hhi
      rfl

/-- `ValueAnalysis.initial_mem_match`. -/
def initial_mem_match [CompilerOptions] (bc : block_classification)
    (m : Mem) (g : RTL.genv) : Prop :=
  ∀ id b v, Genv.find_symbol g id = some b →
    Genv.find_var_info g b = some v →
    v.gvar_volatile = false → v.gvar_readonly = true →
    bmatch bc m b
      (store_init_data_list (ablock_init .Pbot) 0 v.gvar_init)

/-- `ValueAnalysis.alloc_global_match`. -/
theorem alloc_global_match [CompilerOptions]
    (bc : block_classification) (ge : RTL.genv)
    (hgenv : genv_match bc ge)
    (m : Mem) (g : RTL.genv)
    (idg : Ident × Globdef RTL.fundef Unit) (m' : Mem)
    (hnext : g.genv_next = m.nextblock)
    (hmatch : initial_mem_match bc m g)
    (halloc : Genv.alloc_global ge m idg = some m') :
    initial_mem_match bc m' (Genv.add_global g idg) := by
  rcases idg with ⟨id₁, gd⟩
  unfold initial_mem_match at hmatch ⊢
  intro id b v hsymbol hvar hvolatile hreadonly
  cases gd with
  | Gfun f =>
      by_cases hid : id = id₁
      · subst id
        change PTree.get id₁ (PTree.set id₁ g.genv_next g.genv_symb) =
          some b at hsymbol
        rw [PTree.gss] at hsymbol
        injection hsymbol with hb
        subst b
        simp only [Genv.add_global, Genv.find_var_info, Genv.find_def] at hvar
        rw [PTree.gss] at hvar
        contradiction
      · change PTree.get id (PTree.set id₁ g.genv_next g.genv_symb) =
          some b at hsymbol
        rw [PTree.gso id id₁ g.genv_next g.genv_symb hid] at hsymbol
        have hlt : Pos.lt b g.genv_next := g.genv_symb_range hsymbol
        have hbnext : b ≠ g.genv_next := Pos.lt_ne hlt
        simp only [Genv.add_global, Genv.find_var_info, Genv.find_def] at hvar
        rw [PTree.gso b g.genv_next (.Gfun f) g.genv_defs hbnext] at hvar
        change Genv.find_var_info g b = some v at hvar
        have hvalid : Mem.valid_block m b := by
          unfold Mem.valid_block
          rw [← hnext]
          exact hlt
        apply bmatch_inv (hmatch id b v hsymbol hvar hvolatile hreadonly)
        intro ofs n _
        apply Mem.loadbytes_unchanged_on_1
          (Genv.alloc_global_unchanged ge (fun bx _ => bx = b) halloc)
          hvalid
        intro q _ _
        rfl
  | Gvar gv =>
      by_cases hid : id = id₁
      · subst id
        change PTree.get id₁ (PTree.set id₁ g.genv_next g.genv_symb) =
          some b at hsymbol
        rw [PTree.gss] at hsymbol
        injection hsymbol with hb
        subst b
        simp only [Genv.add_global, Genv.find_var_info, Genv.find_def] at hvar
        rw [PTree.gss] at hvar
        injection hvar with hv
        subst v
        simp only [Genv.alloc_global] at halloc
        cases ha : Mem.alloc m 0 (init_data_list_size gv.gvar_init) with
        | mk m₁ b₁ =>
            simp only [ha] at halloc
            cases hz : Genv.store_zeros m₁ b₁ 0
                (init_data_list_size gv.gvar_init) with
            | none => simp [hz] at halloc
            | some m₂ =>
                simp only [hz] at halloc
                cases hi : Genv.store_init_data_list ge b₁ m₂ 0
                    gv.gvar_init with
                | none => simp [hi] at halloc
                | some m₃ =>
                    have hdrop : Mem.drop_perm m₃ b₁ 0
                        (init_data_list_size gv.gvar_init)
                        (Genv.perm_globvar gv) = some m' := by
                      simpa [hi] using halloc
                    have hb : g.genv_next = b₁ := by
                      rw [hnext, Mem.alloc_result m 0
                        (init_data_list_size gv.gvar_init) m₁ b₁ ha]
                    subst b₁
                    apply bmatch_inv
                      (store_init_data_list_sound hgenv gv.gvar_init hi
                        (ablock_init_sound
                          (store_zeros_same bc .Pbot m₁ g.genv_next 0
                            (init_data_list_size gv.gvar_init) m₂ hz (by
                            constructor
                            · intro chunk ofs val hload
                              have hv := Mem.load_alloc_same m 0
                                (init_data_list_size gv.gvar_init) m₁
                                g.genv_next ha chunk ofs val hload
                              subst val
                              exact .vmatch_ifptr_undef .Pbot
                            · intro ofs bx ptrOfs qty i hload
                              have hu := Mem.loadbytes_alloc_same m 0
                                (init_data_list_size gv.gvar_init) m₁
                                g.genv_next ha 1 ofs
                                [.Fragment (.Vptr bx ptrOfs) qty i]
                                (.Fragment (.Vptr bx ptrOfs) qty i) hload
                                (by simp)
                              contradiction))))
                    intro ofs n _
                    exact Mem.loadbytes_drop m₃ g.genv_next 0
                      (init_data_list_size gv.gvar_init)
                      (Genv.perm_globvar gv) m' hdrop g.genv_next ofs n
                      (Or.inr (Or.inr (Or.inr (by
                        rw [Genv.perm_globvar, hvolatile, hreadonly]
                        exact .perm_refl .Readable))))
      · change PTree.get id (PTree.set id₁ g.genv_next g.genv_symb) =
          some b at hsymbol
        rw [PTree.gso id id₁ g.genv_next g.genv_symb hid] at hsymbol
        have hlt : Pos.lt b g.genv_next := g.genv_symb_range hsymbol
        have hbnext : b ≠ g.genv_next := Pos.lt_ne hlt
        simp only [Genv.add_global, Genv.find_var_info, Genv.find_def] at hvar
        rw [PTree.gso b g.genv_next (.Gvar gv) g.genv_defs hbnext] at hvar
        change Genv.find_var_info g b = some v at hvar
        have hvalid : Mem.valid_block m b := by
          unfold Mem.valid_block
          rw [← hnext]
          exact hlt
        apply bmatch_inv (hmatch id b v hsymbol hvar hvolatile hreadonly)
        intro ofs n _
        apply Mem.loadbytes_unchanged_on_1
          (Genv.alloc_global_unchanged ge (fun bx _ => bx = b) halloc)
          hvalid
        intro q _ _
        rfl

/-- `ValueAnalysis.alloc_globals_match`. -/
theorem alloc_globals_match [CompilerOptions]
    (bc : block_classification) (ge : RTL.genv)
    (hgenv : genv_match bc ge)
    (gl : List (Ident × Globdef RTL.fundef Unit))
    (m : Mem) (g : RTL.genv) (m' : Mem)
    (hnext : g.genv_next = m.nextblock)
    (hmatch : initial_mem_match bc m g)
    (halloc : Genv.alloc_globals ge m gl = some m') :
    initial_mem_match bc m' (Genv.add_globals g gl) := by
  induction gl generalizing m g with
  | nil =>
      simp only [Genv.alloc_globals] at halloc
      cases halloc
      exact hmatch
  | cons idg gl ih =>
      simp only [Genv.alloc_globals] at halloc
      cases ha : Genv.alloc_global ge m idg with
      | none => simp [ha] at halloc
      | some m₁ =>
          simp only [ha] at halloc
          apply ih m₁ (Genv.add_global g idg)
          · change g.genv_next.succ = m₁.nextblock
            rw [Genv.alloc_global_nextblock ge ha, hnext]
          · exact alloc_global_match bc ge hgenv m g idg m₁ hnext hmatch ha
          · exact halloc

/-- `ValueAnalysis.romem_consistent`. -/
def romem_consistent [CompilerOptions]
    (defmap : PTree.t (Globdef RTL.fundef Unit)) (rm : romem) : Prop :=
  ∀ id ab, PTree.get id rm = some ab →
    ∃ v, PTree.get id defmap = some (.Gvar v) ∧
      v.gvar_readonly = true ∧
      v.gvar_volatile = false ∧
      definitive_initializer v.gvar_init = true ∧
      ab = store_init_data_list (ablock_init .Pbot) 0 v.gvar_init

/-- `ValueAnalysis.alloc_global_consistent`. -/
theorem alloc_global_consistent [CompilerOptions]
    (dm : PTree.t (Globdef RTL.fundef Unit)) (rm : romem)
    (idg : Ident × Globdef RTL.fundef Unit)
    (hconsistent : romem_consistent dm rm) :
    romem_consistent (PTree.set idg.1 idg.2 dm)
      (alloc_global rm idg) := by
  intro id ab hget
  rcases idg with ⟨id₁, gd₁⟩
  cases gd₁ with
  | Gfun f₁ =>
      simp only [alloc_global] at hget
      rw [PTree.grspec] at hget
      split at hget
      · contradiction
      · rename_i hne
        obtain ⟨v, hdm, hro, hvol, hdef, hab⟩ :=
          hconsistent id ab hget
        refine ⟨v, ?_, hro, hvol, hdef, hab⟩
        rw [PTree.gso id id₁ (.Gfun f₁) dm hne]
        exact hdm
  | Gvar v₁ =>
      simp only [alloc_global] at hget
      split at hget
      · rename_i hflags
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hflags
        by_cases heq : id = id₁
        · subst id
          rw [PTree.gss] at hget
          cases hget
          exact ⟨v₁, PTree.gss id₁ (.Gvar v₁) dm,
            hflags.1.1, hflags.1.2, hflags.2, rfl⟩
        · rw [PTree.gso id id₁ _ _ heq] at hget
          obtain ⟨v, hdm, hro, hvol, hdef, hab⟩ :=
            hconsistent id ab hget
          refine ⟨v, ?_, hro, hvol, hdef, hab⟩
          rw [PTree.gso id id₁ (.Gvar v₁) dm heq]
          exact hdm
      · rename_i hflags
        rw [PTree.grspec] at hget
        split at hget
        · contradiction
        · rename_i hne
          obtain ⟨v, hdm, hro, hvol, hdef, hab⟩ :=
            hconsistent id ab hget
          refine ⟨v, ?_, hro, hvol, hdef, hab⟩
          rw [PTree.gso id id₁ (.Gvar v₁) dm hne]
          exact hdm

/-- `ValueAnalysis.romem_for_consistent`. -/
theorem romem_for_consistent [CompilerOptions] (cunit : RTL.program) :
    romem_consistent (prog_defmap cunit) (romem_for cunit) := by
  have hrec : ∀ (l : List (Ident × Globdef RTL.fundef Unit)) dm rm,
      romem_consistent dm rm →
      romem_consistent
        (l.foldl (fun m idg => PTree.set idg.1 idg.2 m) dm)
        (l.foldl alloc_global rm) := by
    intro l
    induction l with
    | nil =>
        intro dm rm hconsistent
        exact hconsistent
    | cons idg l ih =>
        intro dm rm hconsistent
        simp only [List.foldl_cons]
        exact ih _ _ (alloc_global_consistent dm rm idg hconsistent)
  unfold prog_defmap PTree.of_list romem_for
  apply hrec cunit.prog_defs (PTree.empty _) (PTree.empty _)
  intro id ab hget
  rw [PTree.gempty] at hget
  contradiction

/-- `ValueAnalysis.romem_for_consistent_2`. -/
theorem romem_for_consistent_2 [CompilerOptions]
    (prog cunit : RTL.program) (hlink : linkorder cunit prog) :
    romem_consistent (prog_defmap prog) (romem_for cunit) := by
  intro id ab hget
  obtain ⟨v, hdm, hro, hvol, hdef, hab⟩ :=
    romem_for_consistent cunit id ab hget
  obtain ⟨gd, hgd, horder⟩ :=
    prog_defmap_linkorder cunit prog id (.Gvar v) hlink hdm
  have heq : gd = .Gvar v := by
    cases horder with
    | var_def hv =>
        cases hv with
        | intro hinfo hinit =>
            cases hinit with
            | refl init =>
                congr
            | extern init =>
                simp [definitive_initializer] at hdef
            | common sz init hne hsize =>
                simp [definitive_initializer] at hdef
  subst gd
  exact ⟨v, hgd, hro, hvol, hdef, hab⟩

/-- `ValueAnalysis.initial_mem_matches`. -/
theorem initial_mem_matches [CompilerOptions]
    (prog : RTL.program) {m : Mem}
    (hinit : Genv.init_mem prog = some m) :
    ∃ bc : block_classification,
      genv_match bc (Genv.globalenv prog) ∧
      bc_below bc m.nextblock ∧
      bc_nostack bc ∧
      (∀ cunit, linkorder cunit prog →
        romatch bc m (romem_for cunit)) ∧
      (∀ b, Mem.valid_block m b → bc b ≠ .BCinvalid) := by
  obtain ⟨bc, hgenv, hbelow, hnostack, hinvert, hvalid⟩ :=
    initial_block_classification prog hinit
  refine ⟨bc, hgenv, hbelow, hnostack, ?_, hvalid⟩
  intro cunit hlink
  have hinitial : initial_mem_match bc m (Genv.globalenv prog) := by
    have hbase : initial_mem_match bc Mem.empty
        (Genv.empty_genv prog.prog_public) := by
      intro id b v hsymbol
      simp [Genv.find_symbol, Genv.empty_genv] at hsymbol
    have halloc := alloc_globals_match bc (Genv.globalenv prog) hgenv
      prog.prog_defs Mem.empty (Genv.empty_genv prog.prog_public) m
      (by rfl) hbase hinit
    simpa only [Genv.globalenv] using halloc
  have hconsistent :
      romem_consistent (prog_defmap prog) (romem_for cunit) :=
    romem_for_consistent_2 prog cunit hlink
  intro b id ab hglob hget
  obtain ⟨v, hdefmap, hreadonly, hvolatile, hdefinitive, hab⟩ :=
    hconsistent id ab hget
  obtain ⟨b₁, hsymbol, hdef⟩ :=
    (Genv.find_def_symbol prog).mp hdefmap
  have hvar : Genv.find_var_info (Genv.globalenv prog) b₁ = some v :=
    Genv.find_var_info_iff.mpr hdef
  have hb : b₁ = b := by
    apply bc.bc_glob b₁ b id
    · exact (hgenv.1 id b₁).mp hsymbol
    · exact hglob
  subst b₁
  subst ab
  refine ⟨store_init_data_list_summary v.gvar_init (.pge_bot .Glob),
    hinitial id b v hsymbol hvar hvolatile hreadonly, ?_⟩
  intro ofs hperm
  have horder :=
    (Genv.init_mem_characterization prog hvar hinit).2.1
      ofs .Max .Writable hperm
  have hbad : perm_order .Readable .Writable := by
    simpa [Genv.perm_globvar, hvolatile, hreadonly] using horder.2.2
  cases hbad

/-- `ValueAnalysis.sound_initial`. -/
theorem sound_initial [CompilerOptions]
    (prog : RTL.program) (st : RTL.State)
    (hinitial : RTL.InitialState prog st) :
    sound_state prog st := by
  cases hinitial with
  | initial_state_intro b f m hmem hsymbol hfun hsig =>
      obtain ⟨bc, hgenv, hbelow, hnostack, hrom, hvalid⟩ :=
        initial_mem_matches prog hmem
      apply sound_state.sound_state_intro
      intro cunit hlink
      apply sound_state_base.sound_call_state [] f [] m bc
      · exact .sound_stack_nil bc m m.nextblock
      · simp
      · exact hrom cunit hlink
      · apply mmatch_inj_top
        have hinjEq : inj_of_bc bc = Mem.flat_inj m.nextblock := by
          funext x
          by_cases hlt : Pos.lt x m.nextblock
          · rw [inj_of_bc_valid bc x (hvalid x hlt)]
            simp [Mem.flat_inj, hlt]
          · unfold inj_of_bc
            rw [bc_below_invalid x bc m.nextblock hlt hbelow]
            simp [Mem.flat_inj, hlt]
        rw [hinjEq]
        exact Genv.initmem_inject prog hmem
      · exact hgenv
      · exact hnostack

/-! ## Interface with other optimizations -/

/-- `ValueAnalysis.avalue`. -/
def avalue [CompilerOptions] (a : VA.t) (r : reg) : aval :=
  match a with
  | .Bot => .Vbot
  | .State ae _ => AE.get r ae

/-- `ValueAnalysis.avalue_sound`. -/
theorem avalue_sound [CompilerOptions]
    (cunit prog : RTL.program) (s : List RTL.Stackframe)
    (f : RTL.Function) (sp : Block) (pc : node)
    (e : RTL.regset) (m : Mem) (r : reg)
    (hsound : sound_state prog
      (.State s f (.Vptr sp POfs.zero) pc e m))
    (hlink : linkorder cunit prog) :
    ∃ bc : block_classification,
      vmatch bc (Regmap.get r e)
        (avalue (PMap.get pc (analyze (romem_for cunit) f)) r) ∧
      genv_match bc (Genv.globalenv prog) ∧
      bc sp = .BCstack := by
  cases sound_state_inv prog
      (.State s f (.Vptr sp POfs.zero) pc e m) cunit hsound hlink with
  | sound_regular_state s f sp pc e m ae am bc hstack hanalyze henv hrom
      hmem hgenv hsp =>
      refine ⟨bc, ?_, hgenv, hsp⟩
      rw [hanalyze]
      exact henv r

/-- `ValueAnalysis.aaddr`. -/
def aaddr [CompilerOptions] (a : VA.t) (r : reg) : aptr :=
  match a with
  | .Bot => .Pbot
  | .State ae _ => aptr_of_aval (AE.get r ae)

/-- `ValueAnalysis.aaddr_sound`. -/
theorem aaddr_sound [CompilerOptions]
    (cunit prog : RTL.program) (s : List RTL.Stackframe)
    (f : RTL.Function) (sp : Block) (pc : node)
    (e : RTL.regset) (m : Mem) (r : reg) (b : Block) (ofs : Ptrofs)
    (hsound : sound_state prog
      (.State s f (.Vptr sp POfs.zero) pc e m))
    (hlink : linkorder cunit prog)
    (hvalue : Regmap.get r e = .Vptr b ofs) :
    ∃ bc : block_classification,
      pmatch bc b ofs
        (aaddr (PMap.get pc (analyze (romem_for cunit) f)) r) ∧
      genv_match bc (Genv.globalenv prog) ∧
      bc sp = .BCstack := by
  cases sound_state_inv prog
      (.State s f (.Vptr sp POfs.zero) pc e m) cunit hsound hlink with
  | sound_regular_state s f sp pc e m ae am bc hstack hanalyze henv hrom
      hmem hgenv hsp =>
      refine ⟨bc, ?_, hgenv, hsp⟩
      rw [hanalyze]
      apply match_aptr_of_aval
      simpa only [hvalue] using henv r

/-- `ValueAnalysis.aaddressing`. -/
def aaddressing [CompilerOptions] (a : VA.t) (addr : Addressing)
    (args : List reg) : aptr :=
  match a with
  | .Bot => .Pbot
  | .State ae _ => aptr_of_aval (eval_static_addressing addr (aregs ae args))

/-- `ValueAnalysis.aaddressing_sound`. -/
theorem aaddressing_sound [CompilerOptions]
    (cunit prog : RTL.program) (s : List RTL.Stackframe)
    (f : RTL.Function) (sp : Block) (pc : node)
    (e : RTL.regset) (m : Mem) (addr : Addressing) (args : List reg)
    (b : Block) (ofs : Ptrofs)
    (hsound : sound_state prog
      (.State s f (.Vptr sp POfs.zero) pc e m))
    (hlink : linkorder cunit prog)
    (heval : eval_addressing (Genv.globalenv prog) (.Vptr sp POfs.zero)
      addr (e ## args) = some (.Vptr b ofs)) :
    ∃ bc : block_classification,
      pmatch bc b ofs
        (aaddressing (PMap.get pc (analyze (romem_for cunit) f)) addr args) ∧
      genv_match bc (Genv.globalenv prog) ∧
      bc sp = .BCstack := by
  cases sound_state_inv prog
      (.State s f (.Vptr sp POfs.zero) pc e m) cunit hsound hlink with
  | sound_regular_state s f sp pc e m ae am bc hstack hanalyze henv hrom
      hmem hgenv hsp =>
      refine ⟨bc, ?_, hgenv, hsp⟩
      rw [hanalyze]
      apply match_aptr_of_aval
      exact ValueAOp.eval_static_addressing_sound bc (Genv.globalenv prog)
        hgenv sp hsp addr (e ## args) (.Vptr b ofs) (aregs ae args)
        heval (aregs_sound args henv)

/-- `ValueAnalysis.aaddr_arg`. -/
def aaddr_arg [CompilerOptions] (a : VA.t) (ba : BuiltinArg reg) : aptr :=
  match a with
  | .Bot => .Pbot
  | .State ae _ =>
      match ba with
      | .BA r => aptr_of_aval (AE.get r ae)
      | .BA_addrstack ofs => .Stk ofs
      | .BA_addrglobal id ofs => .Gl id ofs
      | _ => .Ptop

/-- `ValueAnalysis.aaddr_arg_sound_1`. -/
theorem aaddr_arg_sound_1 [CompilerOptions]
    (bc : block_classification) (rs : RTL.regset) (ae : aenv)
    (m : Mem) (rm : romem) (am : amem) (ge : RTL.genv) (sp : Block)
    (a : BuiltinArg reg) (b : Block) (ofs : Ptrofs)
    (henv : ematch bc rs ae) (hrom : romatch bc m rm)
    (hmem : mmatch bc m am) (hgenv : genv_match bc ge)
    (hsp : bc sp = .BCstack)
    (heval : EvalBuiltinArg (Genv.to_senv ge)
      (fun r => Regmap.get r rs) (.Vptr sp POfs.zero) m a (.Vptr b ofs)) :
    pmatch bc b ofs (aaddr_arg (.State ae am) a) := by
  apply pmatch_ge (q := aptr_of_aval (abuiltin_arg ae am rm a))
  · cases a <;> simp only [aaddr_arg]
    all_goals first
      | exact .pge_refl _
      | exact .pge_top _
  · apply match_aptr_of_aval
    exact abuiltin_arg_sound henv hrom hmem hgenv hsp heval

/-- `ValueAnalysis.aaddr_arg_sound`. -/
theorem aaddr_arg_sound [CompilerOptions]
    (cunit prog : RTL.program) (s : List RTL.Stackframe)
    (f : RTL.Function) (sp : Block) (pc : node) (e : RTL.regset)
    (m : Mem) (a : BuiltinArg reg) (b : Block) (ofs : Ptrofs)
    (hsound : sound_state prog
      (.State s f (.Vptr sp POfs.zero) pc e m))
    (hlink : linkorder cunit prog)
    (heval : EvalBuiltinArg (Genv.to_senv (Genv.globalenv prog))
      (fun r => Regmap.get r e) (.Vptr sp POfs.zero) m a (.Vptr b ofs)) :
    ∃ bc : block_classification,
      pmatch bc b ofs
        (aaddr_arg (PMap.get pc (analyze (romem_for cunit) f)) a) ∧
      genv_match bc (Genv.globalenv prog) ∧
      bc sp = .BCstack := by
  have hinv := sound_state_inv prog
    (.State s f (.Vptr sp POfs.zero) pc e m) cunit hsound hlink
  cases hinv with
  | sound_regular_state _ _ _ _ _ _ ae am bc hstack hanalyze henv hrom hmem hgenv hsp =>
      refine ⟨bc, ?_, hgenv, hsp⟩
      rw [hanalyze]
      exact aaddr_arg_sound_1 bc e ae m (romem_for cunit) am
        (Genv.globalenv prog) sp a b ofs henv hrom hmem hgenv hsp heval

end ValueAnalysis
end LCC
