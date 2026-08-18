/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/SimplLocalsproof.v`.
-/
import LCC.Cfrontend.SimplLocals

namespace LCC
namespace SimplLocalsproof

open Ctypes Cop Clight SimplLocals

/-- `SimplLocalsproof.match_prog`. -/
def match_prog [CompilerOptions] (p tp : Clight.program) : Prop :=
  match_program
      (fun _ f tf => SimplLocals.transf_fundef f = .ok tf)
      Eq (Ctypes.program_of_program p) (Ctypes.program_of_program tp) ∧
    tp.prog_types = p.prog_types

/-- `SimplLocalsproof.match_transf_program`. -/
theorem match_transf_program [CompilerOptions] {p tp : Clight.program}
    (htrans : SimplLocals.transf_program p = .ok tp) :
    match_prog p tp := by
  unfold SimplLocals.transf_program at htrans
  cases hpartial : transform_partial_program SimplLocals.transf_fundef
      (Ctypes.program_of_program p) with
  | error msg => simp [hpartial] at htrans
  | ok p₁ =>
      simp only [hpartial, Res.bind_def, Res.bind] at htrans
      cases htrans
      refine ⟨?_, rfl⟩
      exact match_transform_partial_program SimplLocals.transf_fundef
        (Ctypes.program_of_program p) p₁ hpartial

section Preservation

variable [CompilerOptions]
variable (prog tprog : Clight.program)
variable (TRANSF : match_prog prog tprog)
include TRANSF

private abbrev ge := Clight.globalenv prog
private abbrev tge := Clight.globalenv tprog

/-- `SimplLocalsproof.comp_env_preserved`. -/
theorem comp_env_preserved :
    (tge tprog).genv_cenv = (ge prog).genv_cenv := by
  change tprog.prog_comp_env = prog.prog_comp_env
  have hbuild := tprog.prog_comp_env_eq
  rw [TRANSF.2, prog.prog_comp_env_eq] at hbuild
  exact (Res.ok.inj hbuild).symm

/-- `SimplLocalsproof.symbols_preserved`. -/
theorem symbols_preserved (id : Ident) :
    Genv.find_symbol (tge tprog).genv_genv id =
      Genv.find_symbol (ge prog).genv_genv id :=
  Genv.find_symbol_transf_partial SimplLocals.transf_fundef TRANSF.1 id

/-- `SimplLocalsproof.senv_preserved`. -/
theorem senv_preserved :
    Senv.equiv (Genv.to_senv (ge prog).genv_genv)
      (Genv.to_senv (tge tprog).genv_genv) :=
  Genv.senv_transf_partial SimplLocals.transf_fundef TRANSF.1

/-- `SimplLocalsproof.functions_translated`. -/
theorem functions_translated {v : Val} {fd : Clight.fundef}
    (hfind : Genv.find_funct (ge prog).genv_genv v = some fd) :
    ∃ tfd, Genv.find_funct (tge tprog).genv_genv v = some tfd ∧
      SimplLocals.transf_fundef fd = .ok tfd :=
  Genv.find_funct_transf_partial SimplLocals.transf_fundef TRANSF.1 hfind

/-- `SimplLocalsproof.function_ptr_translated`. -/
theorem function_ptr_translated {b : Block} {fd : Clight.fundef}
    (hfind : Genv.find_funct_ptr (ge prog).genv_genv b = some fd) :
    ∃ tfd, Genv.find_funct_ptr (tge tprog).genv_genv b = some tfd ∧
      SimplLocals.transf_fundef fd = .ok tfd :=
  Genv.find_funct_ptr_transf_partial SimplLocals.transf_fundef TRANSF.1 hfind

omit TRANSF in
/-- `SimplLocalsproof.type_of_fundef_preserved`. -/
theorem type_of_fundef_preserved {fd tfd : Clight.fundef}
    (htrans : SimplLocals.transf_fundef fd = .ok tfd) :
    Clight.type_of_fundef tfd = Clight.type_of_fundef fd := by
  cases fd with
  | External ef args res cc =>
      simp [SimplLocals.transf_fundef] at htrans
      cases htrans
      rfl
  | Internal fn =>
      simp only [SimplLocals.transf_fundef] at htrans
      cases hfn : SimplLocals.transf_function fn with
      | error msg => simp [hfn] at htrans
      | ok tfn =>
          simp only [hfn, Res.bind_def, Res.bind] at htrans
          cases htrans
          simp only [Clight.type_of_fundef, Clight.type_of_function]
          unfold SimplLocals.transf_function at hfn
          split at hfn
          · simp [Res.assertionFailed] at hfn
          · cases hbody : SimplLocals.simpl_stmt (SimplLocals.cenv_for fn)
                fn.fn_body with
            | error msg => simp [hbody] at hfn
            | ok body =>
                simp only [hbody, Res.bind_def, Res.bind] at hfn
                cases hfn
                rfl

/-! ## Matching local environments -/

/-- `SimplLocalsproof.match_var`. -/
inductive match_var (f : Meminj) (cenv : compilenv)
    (e : Clight.env) (m : Mem) (te : Clight.env)
    (tle : Clight.temp_env) (id : Ident) : Prop where
  | lifted (b : Block) (ty : Ctypes.type) (chunk : MemoryChunk)
      (v tv : Val)
      (henv : PTree.get id e = some (b, ty))
      (htenv : PTree.get id te = none)
      (hlifted : VSet.mem id cenv = true)
      (hmapped : f b = none)
      (hmode : access_mode ty = .By_value chunk)
      (hload : Mem.load chunk m b 0 = some v)
      (htle : PTree.get id tle = some tv)
      (hinj : Val.inject f v tv) :
      match_var f cenv e m te tle id
  | not_lifted (b : Block) (ty : Ctypes.type) (b' : Block)
      (henv : PTree.get id e = some (b, ty))
      (htenv : PTree.get id te = some (b', ty))
      (hlifted : VSet.mem id cenv = false)
      (hmapped : f b = some (b', 0)) :
      match_var f cenv e m te tle id
  | not_local
      (henv : PTree.get id e = none)
      (htenv : PTree.get id te = none)
      (hlifted : VSet.mem id cenv = false) :
      match_var f cenv e m te tle id

/-- `SimplLocalsproof.match_envs`. -/
structure match_envs (f : Meminj) (cenv : compilenv)
    (e : Clight.env) (le : Clight.temp_env) (m : Mem) (lo hi : Block)
    (te : Clight.env) (tle : Clight.temp_env) (tlo thi : Block) : Prop where
  me_vars : ∀ id, match_var f cenv e m te tle id
  me_temps : ∀ id v, PTree.get id le = some v →
    (∃ tv, PTree.get id tle = some tv ∧ Val.inject f v tv) ∧
      (VSet.mem id cenv = true → v = .Vundef)
  me_inj : ∀ id₁ b₁ ty₁ id₂ b₂ ty₂,
    PTree.get id₁ e = some (b₁, ty₁) →
    PTree.get id₂ e = some (b₂, ty₂) → id₁ ≠ id₂ → b₁ ≠ b₂
  me_range : ∀ id b ty, PTree.get id e = some (b, ty) →
    Pos.le lo b ∧ Pos.lt b hi
  me_trange : ∀ id b ty, PTree.get id te = some (b, ty) →
    Pos.le tlo b ∧ Pos.lt b thi
  me_mapped : ∀ id b' ty, PTree.get id te = some (b', ty) →
    ∃ b, f b = some (b', 0) ∧ PTree.get id e = some (b, ty)
  me_flat : ∀ id b' ty b delta,
    PTree.get id te = some (b', ty) → f b = some (b', delta) →
      PTree.get id e = some (b, ty) ∧ delta = 0
  me_incr : Pos.le lo hi
  me_tincr : Pos.le tlo thi

omit [CompilerOptions] TRANSF in
/-- `SimplLocalsproof.match_envs_invariant`. -/
theorem match_envs_invariant {f : Meminj} {cenv : compilenv}
    {e : Clight.env} {le : Clight.temp_env} {m : Mem} {lo hi : Block}
    {te : Clight.env} {tle : Clight.temp_env} {tlo thi : Block}
    {f' : Meminj} {m' : Mem}
    (hmatch : match_envs f cenv e le m lo hi te tle tlo thi)
    (hload : ∀ b chunk v, f b = none → Pos.le lo b ∧ Pos.lt b hi →
      Mem.load chunk m b 0 = some v → Mem.load chunk m' b 0 = some v)
    (hincr : inject_incr f f')
    (hsource : ∀ b, Pos.le lo b ∧ Pos.lt b hi → f' b = f b)
    (htarget : ∀ b b' delta, f' b = some (b', delta) →
      Pos.le tlo b' ∧ Pos.lt b' thi → f' b = f b) :
    match_envs f' cenv e le m' lo hi te tle tlo thi := by
  refine
    { me_vars := ?_
      me_temps := ?_
      me_inj := hmatch.me_inj
      me_range := hmatch.me_range
      me_trange := hmatch.me_trange
      me_mapped := ?_
      me_flat := ?_
      me_incr := hmatch.me_incr
      me_tincr := hmatch.me_tincr }
  · intro id
    cases hvar : hmatch.me_vars id with
    | lifted b ty chunk v tv henv htenv hlifted hmapped hmode hmem htle hinj =>
        apply match_var.lifted b ty chunk v tv henv htenv hlifted
        · rw [hsource b (hmatch.me_range id b ty henv)]
          exact hmapped
        · exact hmode
        · exact hload b chunk v hmapped (hmatch.me_range id b ty henv) hmem
        · exact htle
        · exact val_inject_incr f f' v tv hincr hinj
    | not_lifted b ty b' henv htenv hlifted hmapped =>
        exact match_var.not_lifted b ty b' henv htenv hlifted
          (hincr b b' 0 hmapped)
    | not_local henv htenv hlifted =>
        exact match_var.not_local henv htenv hlifted
  · intro id v hget
    obtain ⟨⟨tv, htget, hvinj⟩, hlifted⟩ := hmatch.me_temps id v hget
    exact ⟨⟨tv, htget, val_inject_incr f f' v tv hincr hvinj⟩, hlifted⟩
  · intro id b' ty hget
    obtain ⟨b, hmap, henv⟩ := hmatch.me_mapped id b' ty hget
    exact ⟨b, hincr b b' 0 hmap, henv⟩
  · intro id b' ty b delta hget hmap
    apply hmatch.me_flat id b' ty b delta hget
    rw [← htarget b b' delta hmap (hmatch.me_trange id b' ty hget)]
    exact hmap

omit [CompilerOptions] TRANSF in
private theorem inject_incr_separated_source {f f' : Meminj} {m tm : Mem}
    (hincr : inject_incr f f') (hsep : inject_separated f f' m tm)
    {b : Block} (hvalid : Mem.valid_block m b) : f' b = f b := by
  cases h₁ : f b with
  | some pair =>
      rcases pair with ⟨b', delta⟩
      exact hincr b b' delta h₁
  | none =>
      cases h₂ : f' b with
      | none => rfl
      | some pair =>
          rcases pair with ⟨b', delta⟩
          exact False.elim ((hsep b b' delta h₁ h₂).1 hvalid)

omit [CompilerOptions] TRANSF in
private theorem inject_incr_separated_target {f f' : Meminj} {m tm : Mem}
    (hincr : inject_incr f f') (hsep : inject_separated f f' m tm)
    {b b' : Block} {delta : Int} (hmap : f' b = some (b', delta))
    (hvalid : Mem.valid_block tm b') : f b = some (b', delta) := by
  cases h₁ : f b with
  | none => exact False.elim ((hsep b b' delta h₁ hmap).2 hvalid)
  | some pair =>
      rcases pair with ⟨tb, d⟩
      have hmap' := hincr b tb d h₁
      rw [hmap] at hmap'
      cases hmap'
      rfl

omit [CompilerOptions] TRANSF in
/-- `SimplLocalsproof.match_envs_extcall`. -/
theorem match_envs_extcall {f : Meminj} {cenv : compilenv}
    {e : Clight.env} {le : Clight.temp_env} {m : Mem} {lo hi : Block}
    {te : Clight.env} {tle : Clight.temp_env} {tlo thi : Block}
    {tm : Mem} {f' : Meminj} {m' : Mem}
    (hmatch : match_envs f cenv e le m lo hi te tle tlo thi)
    (hunchanged : Mem.unchanged_on (loc_unmapped f) m m')
    (hincr : inject_incr f f')
    (hsep : inject_separated f f' m tm)
    (hhi : Pos.le hi m.nextblock) (hthi : Pos.le thi tm.nextblock) :
    match_envs f' cenv e le m' lo hi te tle tlo thi := by
  apply match_envs_invariant hmatch
  · intro b chunk v hunmapped hrange hload
    apply Mem.load_unchanged_on hunchanged _ hload
    intro ofs hlo hlt
    exact hunmapped
  · exact hincr
  · intro b hrange
    apply inject_incr_separated_source hincr hsep
    exact Pos.lt_le_trans hrange.2 hhi
  · intro b b' delta hmap hrange
    exact hmap.trans (inject_incr_separated_target hincr hsep hmap
      (Pos.lt_le_trans hrange.2 hthi)).symm

omit [CompilerOptions] TRANSF in
/-- `SimplLocalsproof.val_casted_load_result`. -/
theorem val_casted_load_result {v : Val} {ty : Ctypes.type}
    {chunk : MemoryChunk} (hcast : val_casted v ty)
    (hmode : access_mode ty = .By_value chunk) :
    Val.load_result chunk v = v := by
  cases hcast with
  | val_casted_int sz si a n hnorm =>
      cases sz with
      | I8 =>
          cases si <;> simp [access_mode] at hmode <;> subst chunk
          · exact congrArg Val.Vint hnorm
          · exact congrArg Val.Vint hnorm
      | I16 =>
          cases si <;> simp [access_mode] at hmode <;> subst chunk
          · exact congrArg Val.Vint hnorm
          · exact congrArg Val.Vint hnorm
      | I32 =>
          cases si <;> simp [access_mode] at hmode <;> subst chunk <;> rfl
      | IBool =>
          cases si <;> simp [access_mode] at hmode <;> subst chunk
          all_goals
            cases hzero : I32.eq n I32.zero <;>
              simp [cast_int_int, hzero] at hnorm <;> subst n <;> decide
  | val_casted_float => simp [access_mode] at hmode; subst chunk; rfl
  | val_casted_single => simp [access_mode] at hmode; subst chunk; rfl
  | val_casted_long => simp [access_mode] at hmode; subst chunk; rfl
  | val_casted_ptr_ptr b ofs ty a =>
      simp [access_mode] at hmode
      subst chunk
      cases hptr : Archi.ptr64 <;> simp [Mptr, hptr, Val.load_result]
  | val_casted_int_ptr n ty a hptr =>
      simp [access_mode] at hmode
      subst chunk
      simp [Mptr, hptr, Val.load_result]
  | val_casted_ptr_int b ofs si a hptr =>
      simp [access_mode] at hmode
      subst chunk
      simp [Val.load_result, hptr]
  | val_casted_long_ptr n ty a hptr =>
      simp [access_mode] at hmode
      subst chunk
      simp [Mptr, hptr, Val.load_result]
  | val_casted_ptr_long b ofs si a hptr =>
      simp [access_mode] at hmode
      subst chunk
      simp [Val.load_result, hptr]
  | val_casted_struct => simp [access_mode] at hmode
  | val_casted_union => simp [access_mode] at hmode
  | val_casted_void => simp [access_mode] at hmode

omit [CompilerOptions] TRANSF in
/-- `SimplLocalsproof.val_casted_inject`. -/
theorem val_casted_inject {f : Meminj} {v v' : Val} {ty : Ctypes.type}
    (hinj : Val.inject f v v') (hcast : val_casted v ty) :
    val_casted v' ty := by
  cases hinj <;> cases hcast <;> constructor <;> assumption

omit [CompilerOptions] TRANSF in
/-- `SimplLocalsproof.forall2_val_casted_inject`. -/
theorem forall2_val_casted_inject {f : Meminj} {vl vl' : List Val}
    (hinj : Val.inject_list f vl vl') {tyl : List Ctypes.type}
    (hcast : ListForall2 val_casted vl tyl) :
    ListForall2 val_casted vl' tyl := by
  induction hinj generalizing tyl with
  | inject_list_nil => cases hcast; exact .nil
  | inject_list_cons hv hvs ih =>
      cases hcast with
      | cons hhead htail =>
          exact .cons (val_casted_inject hv hhead) (ih htail)

omit [CompilerOptions] TRANSF in
/-- `SimplLocalsproof.val_casted_list`. -/
inductive val_casted_list : List Val → List Ctypes.type → Prop where
  | nil : val_casted_list [] []
  | cons (v : Val) (vl : List Val) (ty : Ctypes.type)
      (tyl : List Ctypes.type) (hhead : val_casted v ty)
      (htail : val_casted_list vl tyl) :
      val_casted_list (v :: vl) (ty :: tyl)

omit [CompilerOptions] TRANSF in
/-- `SimplLocalsproof.val_casted_list_params`. -/
theorem val_casted_list_params {params : List (Ident × Ctypes.type)}
    {vl : List Val}
    (hcast : val_casted_list vl (type_of_params params)) :
    ListForall2 val_casted vl (params.map Prod.snd) := by
  induction params generalizing vl with
  | nil =>
      cases hcast
      exact .nil
  | cons param params ih =>
      rcases param with ⟨id, ty⟩
      cases hcast with
      | cons v vl ty' tyl hhead htail =>
          exact .cons hhead (ih htail)

omit [CompilerOptions] TRANSF in
/-- `SimplLocalsproof.make_cast_correct`. -/
theorem make_cast_correct {e : Clight.env} {le : Clight.temp_env} {m : Mem}
    {a : Clight.expr} {v₁ : Val} {tto : Ctypes.type} {v₂ : Val}
    (heval : eval_expr (tge tprog) e le m a v₁)
    (hcast : sem_cast v₁ (typeof a) tto m = some v₂) :
    eval_expr (tge tprog) e le m (SimplLocals.make_cast a tto) v₂ := by
  have hdfl : eval_expr (tge tprog) e le m (.Ecast a tto) v₂ :=
    .eval_Ecast a tto v₁ v₂ heval hcast
  unfold SimplLocals.make_cast
  cases hc : classify_cast (typeof a) tto with
  | cast_case_pointer =>
      unfold sem_cast at hcast
      rw [hc] at hcast
      cases v₁ <;> cases hp : Archi.ptr64 <;> simp_all
  | cast_case_i2i sz si =>
      cases sz <;> try exact hdfl
      unfold sem_cast at hcast
      rw [hc] at hcast
      cases v₁ <;> simp_all [cast_int_int]
  | cast_case_f2f =>
      unfold sem_cast at hcast
      rw [hc] at hcast
      cases v₁ <;> simp_all
  | cast_case_s2s =>
      unfold sem_cast at hcast
      rw [hc] at hcast
      cases v₁ <;> simp_all
  | cast_case_l2l =>
      unfold sem_cast at hcast
      rw [hc] at hcast
      cases v₁ <;> simp_all
  | cast_case_struct id₁ id₂ =>
      unfold sem_cast at hcast
      rw [hc] at hcast
      cases v₁ <;> simp_all
  | cast_case_union id₁ id₂ =>
      unfold sem_cast at hcast
      rw [hc] at hcast
      cases v₁ <;> simp_all
  | cast_case_void =>
      unfold sem_cast at hcast
      rw [hc] at hcast
      cases hcast
      exact heval
  | cast_case_default => exact hdfl
  | cast_case_s2f => exact hdfl
  | cast_case_f2s => exact hdfl
  | cast_case_i2f si => exact hdfl
  | cast_case_i2s si => exact hdfl
  | cast_case_f2i sz si => exact hdfl
  | cast_case_s2i sz si => exact hdfl
  | cast_case_i2bool => exact hdfl
  | cast_case_l2bool => exact hdfl
  | cast_case_f2bool => exact hdfl
  | cast_case_s2bool => exact hdfl
  | cast_case_i2l si => exact hdfl
  | cast_case_l2i sz si => exact hdfl
  | cast_case_l2f si => exact hdfl
  | cast_case_l2s si => exact hdfl
  | cast_case_f2l si => exact hdfl
  | cast_case_s2l si => exact hdfl

omit [CompilerOptions] TRANSF in
/-- `SimplLocalsproof.cast_typeconv`. -/
theorem cast_typeconv {v : Val} {ty : Ctypes.type} {m : Mem}
    (hcast : val_casted v ty) :
    sem_cast v ty (typeconv ty) m = some v := by
  cases hcast with
  | val_casted_int sz si a n hnorm =>
      cases sz <;> cases si <;>
        simp_all [sem_cast, classify_cast, Ctypes.typeconv,
          Ctypes.type_int32s, Ctypes.remove_attributes,
          Ctypes.change_attributes, cast_int_int, Archi.ptr64]
  | val_casted_float | val_casted_single | val_casted_long
  | val_casted_ptr_ptr | val_casted_int_ptr | val_casted_ptr_int
  | val_casted_long_ptr | val_casted_ptr_long | val_casted_struct
  | val_casted_union | val_casted_void =>
      simp_all [sem_cast, classify_cast, Ctypes.typeconv,
        Ctypes.remove_attributes, Ctypes.change_attributes, Archi.ptr64]

section Semantics

variable [ExternalCalls]

omit [CompilerOptions] TRANSF in
/-- `SimplLocalsproof.step_Sdebug_temp`. -/
theorem step_Sdebug_temp {f : Clight.function} {id : Ident}
    {ty : Ctypes.type} {k : Clight.cont} {e : Clight.env}
    {le : Clight.temp_env} {m : Mem} {v : Val}
    (hget : PTree.get id le = some v) (hcast : val_casted v ty) :
    Clight.step2 (tge tprog)
      (.State f (Sdebug_temp id ty) k e le m) E0
      (.State f .Sskip k e le m) := by
  unfold Sdebug_temp
  refine .step_builtin f none
    (.EF_debug (.xO .xH) id [typ_of_type ty]) [typeconv ty]
    [.Etempvar id ty] k e le m [v] E0 Vundef m ?_ ?_
  · exact .eval_Econs (.Etempvar id ty) [] (typeconv ty) [] v v []
      (.eval_Etempvar id ty v hget) (cast_typeconv hcast) .eval_Enil
  · exact ExtcallDebugSem.intro [v] m

omit [CompilerOptions] TRANSF in
/-- `SimplLocalsproof.step_Sdebug_var`. -/
theorem step_Sdebug_var {f : Clight.function} {id : Ident}
    {ty : Ctypes.type} {k : Clight.cont} {e : Clight.env}
    {le : Clight.temp_env} {m : Mem} {b : Block}
    (hget : PTree.get id e = some (b, ty)) :
    Clight.step2 (tge tprog)
      (.State f (Sdebug_var id ty) k e le m) E0
      (.State f .Sskip k e le m) := by
  unfold Sdebug_var
  refine .step_builtin f none
    (.EF_debug (.xI (.xO .xH)) id [Tptr]) [.Tpointer ty noattr]
    [.Eaddrof (.Evar id ty) (.Tpointer ty noattr)] k e le m
    [.Vptr b POfs.zero] E0 Vundef m ?_ ?_
  · exact .eval_Econs _ [] (.Tpointer ty noattr) []
      (.Vptr b POfs.zero) (.Vptr b POfs.zero) []
      (.eval_Eaddrof _ _ b POfs.zero
        (.eval_Evar_local id b ty hget))
      (by simp [Clight.typeof, sem_cast, classify_cast]) .eval_Enil
  · exact ExtcallDebugSem.intro [.Vptr b POfs.zero] m

omit TRANSF in
/-- `SimplLocalsproof.step_Sset_debug`. -/
theorem step_Sset_debug {f : Clight.function} {id : Ident}
    {ty : Ctypes.type} {a : Clight.expr} {k : Clight.cont}
    {e : Clight.env} {le : Clight.temp_env} {m : Mem} {v v' : Val}
    (heval : eval_expr (tge tprog) e le m a v)
    (hcast : sem_cast v (typeof a) ty m = some v') :
    Smallstep.Plus Clight.step2 (tge tprog)
      (.State f (Sset_debug id ty a) k e le m) E0
      (.State f .Sskip k e (PTree.set id v' le) m) := by
  have hset (k' : Clight.cont) :
      Clight.step2 (tge tprog)
        (.State f (.Sset id (make_cast a ty)) k' e le m) E0
        (.State f .Sskip k' e (PTree.set id v' le) m) :=
    .step_set f id (make_cast a ty) k' e le m v'
      (make_cast_correct (tprog := tprog) heval hcast)
  unfold Sset_debug
  split
  case isTrue hdebug =>
    exact Smallstep.plus_four Clight.step2
      (.step_seq f (.Sset id (make_cast a ty)) (Sdebug_temp id ty) k e le m)
      (hset (.Kseq (Sdebug_temp id ty) k))
      (.step_skip_seq f (Sdebug_temp id ty) k e (PTree.set id v' le) m)
      (step_Sdebug_temp (tprog := tprog) (PTree.gss id v' le)
        (cast_val_is_casted _ _ _ _ _ hcast))
      rfl
  case isFalse hdebug => exact Smallstep.plus_one Clight.step2 (hset k)

omit TRANSF in
/-- `SimplLocalsproof.step_add_debug_vars`. -/
theorem step_add_debug_vars {f : Clight.function} {s : Clight.statement}
    {e : Clight.env} {le : Clight.temp_env} {m : Mem}
    (vars : List (Ident × Ctypes.type)) (k : Clight.cont)
    (hvars : ∀ id ty, (id, ty) ∈ vars →
      ∃ b, PTree.get id e = some (b, ty)) :
    Smallstep.Star Clight.step2 (tge tprog)
      (.State f (add_debug_vars vars s) k e le m) E0
      (.State f s k e le m) := by
  unfold add_debug_vars
  split
  case isTrue hdebug =>
    induction vars with
    | nil => exact .refl _
    | cons head tail ih =>
        rcases head with ⟨id, ty⟩
        obtain ⟨b, hget⟩ := hvars id ty (by simp)
        have hprefix : Smallstep.Star Clight.step2 (tge tprog)
            (.State f (((id, ty) :: tail).foldr add_debug_var s) k e le m) E0
            (.State f (tail.foldr add_debug_var s) k e le m) :=
          Smallstep.star_three Clight.step2
            (.step_seq f (Sdebug_var id ty) (tail.foldr add_debug_var s)
              k e le m)
            (step_Sdebug_var (tprog := tprog) hget)
            (.step_skip_seq f (tail.foldr add_debug_var s) k e le m) rfl
        exact Smallstep.star_trans Clight.step2 hprefix
          (ih (fun id' ty' hin => hvars id' ty' (by simp [hin]))) rfl
  case isFalse hdebug => exact .refl _

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.bind_parameter_temps_inv`. -/
theorem bind_parameter_temps_inv {id : Ident}
    {params : List (Ident × Ctypes.type)} {args : List Val}
    {le le' : Clight.temp_env}
    (hbind : bind_parameter_temps params args le = some le')
    (hnot : id ∉ var_names params) :
    PTree.get id le' = PTree.get id le := by
  induction params generalizing args le with
  | nil =>
      cases args <;> simp [bind_parameter_temps] at hbind
      cases hbind
      rfl
  | cons head tail ih =>
      rcases head with ⟨id₁, ty₁⟩
      cases args with
      | nil => simp [bind_parameter_temps] at hbind
      | cons v args =>
          simp [var_names] at hnot
          have hnot' : id ∉ var_names tail := by
            simpa [var_names] using hnot.2
          have hne : id ≠ id₁ := hnot.1
          calc
            PTree.get id le' = PTree.get id (PTree.set id₁ v le) :=
              ih hbind hnot'
            _ = PTree.get id le := PTree.gso id id₁ v le hne

omit TRANSF in
/-- `SimplLocalsproof.step_add_debug_params`. -/
theorem step_add_debug_params {f : Clight.function} {s : Clight.statement}
    {k : Clight.cont} {e : Clight.env} {le : Clight.temp_env} {m : Mem}
    (params : List (Ident × Ctypes.type)) (vl : List Val)
    (le₁ : Clight.temp_env)
    (hnr : ListNorepet (var_names params))
    (hcast : ListForall2 val_casted vl (params.map Prod.snd))
    (hbind : bind_parameter_temps params vl le₁ = some le) :
    Smallstep.Star Clight.step2 (tge tprog)
      (.State f (add_debug_params params s) k e le m) E0
      (.State f s k e le m) := by
  unfold add_debug_params
  split
  case isTrue hdebug =>
    induction params generalizing vl le₁ with
    | nil =>
        cases hcast
        exact .refl _
    | cons head tail ih =>
        rcases head with ⟨id, ty⟩
        cases vl with
        | nil => cases hcast
        | cons v vl =>
            cases hcast with
            | cons hhead htail =>
                cases hnr with
                | cons hnot hnrTail =>
                    change bind_parameter_temps tail vl
                      (PTree.set id v le₁) = some le at hbind
                    have hget : PTree.get id le = some v := by
                      calc
                        PTree.get id le =
                            PTree.get id (PTree.set id v le₁) :=
                          bind_parameter_temps_inv (le' := le) hbind hnot
                        _ = some v := PTree.gss id v le₁
                    have hprefix : Smallstep.Star Clight.step2 (tge tprog)
                        (.State f
                          (((id, ty) :: tail).foldr add_debug_param s)
                          k e le m)
                        E0
                        (.State f (tail.foldr add_debug_param s) k e le m) :=
                      Smallstep.star_three Clight.step2
                        (.step_seq f (Sdebug_temp id ty)
                          (tail.foldr add_debug_param s) k e le m)
                        (step_Sdebug_temp (tprog := tprog) hget hhead)
                        (.step_skip_seq f (tail.foldr add_debug_param s)
                          k e le m)
                        rfl
                    exact Smallstep.star_trans Clight.step2 hprefix
                      (ih vl (PTree.set id v le₁) hnrTail htail hbind) rfl
  case isFalse hdebug => exact .refl _

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.match_envs_temps_exten`. -/
theorem match_envs_temps_exten {f : Meminj} {cenv : compilenv}
    {e : Clight.env} {le : Clight.temp_env} {m : Mem} {lo hi : Block}
    {te : Clight.env} {tle tle' : Clight.temp_env} {tlo thi : Block}
    (hmatch : match_envs f cenv e le m lo hi te tle tlo thi)
    (hext : ∀ id, PTree.get id tle' = PTree.get id tle) :
    match_envs f cenv e le m lo hi te tle' tlo thi := by
  refine {
    me_vars := ?_
    me_temps := ?_
    me_inj := hmatch.me_inj
    me_range := hmatch.me_range
    me_trange := hmatch.me_trange
    me_mapped := hmatch.me_mapped
    me_flat := hmatch.me_flat
    me_incr := hmatch.me_incr
    me_tincr := hmatch.me_tincr }
  · intro id
    cases hmatch.me_vars id with
    | lifted b ty chunk v tv henv htenv hlifted hmapped hmode hload htle hinj =>
        exact .lifted b ty chunk v tv henv htenv hlifted hmapped hmode hload
          (hext id |>.trans htle) hinj
    | not_lifted b ty b' henv htenv hlifted hmapped =>
        exact .not_lifted b ty b' henv htenv hlifted hmapped
    | not_local henv htenv hlifted =>
        exact .not_local henv htenv hlifted
  · intro id v hget
    obtain ⟨⟨tv, htle, hinj⟩, hunlifted⟩ := hmatch.me_temps id v hget
    exact ⟨⟨tv, hext id |>.trans htle, hinj⟩, hunlifted⟩

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.match_envs_change_temp`. -/
theorem match_envs_change_temp {f : Meminj} {cenv : compilenv}
    {e : Clight.env} {le : Clight.temp_env} {m : Mem} {lo hi : Block}
    {te : Clight.env} {tle : Clight.temp_env} {tlo thi : Block}
    {id : Ident} {v : Val}
    (hmatch : match_envs f cenv e le m lo hi te tle tlo thi)
    (hnone : PTree.get id le = none) (hmem : VSet.mem id cenv = false) :
    match_envs f cenv e le m lo hi te (PTree.set id v tle) tlo thi := by
  refine {
    me_vars := ?_
    me_temps := ?_
    me_inj := hmatch.me_inj
    me_range := hmatch.me_range
    me_trange := hmatch.me_trange
    me_mapped := hmatch.me_mapped
    me_flat := hmatch.me_flat
    me_incr := hmatch.me_incr
    me_tincr := hmatch.me_tincr }
  · intro id'
    cases hmatch.me_vars id' with
    | lifted b ty chunk sv tv henv htenv hlifted hmapped hmode hload htle hinj =>
        have hne : id' ≠ id := by
          intro heq
          subst id'
          rw [hmem] at hlifted
          contradiction
        exact .lifted b ty chunk sv tv henv htenv hlifted hmapped hmode hload
          ((PTree.gso id' id v tle hne).trans htle) hinj
    | not_lifted b ty b' henv htenv hlifted hmapped =>
        exact .not_lifted b ty b' henv htenv hlifted hmapped
    | not_local henv htenv hlifted =>
        exact .not_local henv htenv hlifted
  · intro id' sv hget
    have hne : id' ≠ id := by
      intro heq
      subst id'
      rw [hnone] at hget
      contradiction
    obtain ⟨⟨tv, htle, hinj⟩, hunlifted⟩ := hmatch.me_temps id' sv hget
    exact ⟨⟨tv, (PTree.gso id' id v tle hne).trans htle, hinj⟩,
      hunlifted⟩

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.match_envs_set_temp`. -/
theorem match_envs_set_temp {f : Meminj} {cenv : compilenv}
    {e : Clight.env} {le : Clight.temp_env} {m : Mem} {lo hi : Block}
    {te : Clight.env} {tle : Clight.temp_env} {tlo thi : Block}
    {id : Ident} {v tv : Val} {x : Unit}
    (hmatch : match_envs f cenv e le m lo hi te tle tlo thi)
    (hinj : Val.inject f v tv) (hcheck : check_temp cenv id = .ok x) :
    match_envs f cenv e (PTree.set id v le) m lo hi te
      (PTree.set id tv tle) tlo thi := by
  unfold check_temp at hcheck
  split at hcheck
  case isTrue hmem => simp at hcheck
  case isFalse hmem =>
    cases hcheck
    refine {
      me_vars := ?_
      me_temps := ?_
      me_inj := hmatch.me_inj
      me_range := hmatch.me_range
      me_trange := hmatch.me_trange
      me_mapped := hmatch.me_mapped
      me_flat := hmatch.me_flat
      me_incr := hmatch.me_incr
      me_tincr := hmatch.me_tincr }
    · intro id'
      cases hmatch.me_vars id' with
      | lifted b ty chunk sv stv henv htenv hlifted hmapped hmode hload htle hinj' =>
          have hne : id' ≠ id := by
            intro heq
            subst id'
            exact hmem hlifted
          exact .lifted b ty chunk sv stv henv htenv hlifted hmapped hmode
            hload ((PTree.gso id' id tv tle hne).trans htle) hinj'
      | not_lifted b ty b' henv htenv hlifted hmapped =>
          exact .not_lifted b ty b' henv htenv hlifted hmapped
      | not_local henv htenv hlifted =>
          exact .not_local henv htenv hlifted
    · intro id' sv hget
      by_cases heq : id' = id
      · subst id'
        rw [PTree.gss id v le] at hget
        cases hget
        exact ⟨⟨tv, PTree.gss id tv tle, hinj⟩, fun htrue => by
          exact (hmem htrue).elim⟩
      · rw [PTree.gso id' id v le heq] at hget
        obtain ⟨⟨stv, htle, hinj'⟩, hunlifted⟩ :=
          hmatch.me_temps id' sv hget
        exact ⟨⟨stv, (PTree.gso id' id tv tle heq).trans htle, hinj'⟩,
          hunlifted⟩

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.match_envs_set_opttemp`. -/
theorem match_envs_set_opttemp {f : Meminj} {cenv : compilenv}
    {e : Clight.env} {le : Clight.temp_env} {m : Mem} {lo hi : Block}
    {te : Clight.env} {tle : Clight.temp_env} {tlo thi : Block}
    {optid : Option Ident} {v tv : Val} {x : Unit}
    (hmatch : match_envs f cenv e le m lo hi te tle tlo thi)
    (hinj : Val.inject f v tv) (hcheck : check_opttemp cenv optid = .ok x) :
    match_envs f cenv e (set_opttemp optid v le) m lo hi te
      (set_opttemp optid tv tle) tlo thi := by
  cases optid with
  | none => simpa [set_opttemp] using hmatch
  | some id =>
      exact match_envs_set_temp hmatch hinj
        (by simpa [check_opttemp] using hcheck)

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.match_envs_assign_lifted`. -/
theorem match_envs_assign_lifted {f : Meminj} {cenv : compilenv}
    {e : Clight.env} {le : Clight.temp_env} {m : Mem} {lo hi : Block}
    {te : Clight.env} {tle : Clight.temp_env} {tlo thi : Block}
    {b : Block} {ty : Ctypes.type} {v : Val} {m' : Mem}
    {id : Ident} {tv : Val}
    (hmatch : match_envs f cenv e le m lo hi te tle tlo thi)
    (henv : PTree.get id e = some (b, ty)) (hcast : val_casted v ty)
    (hinj : Val.inject f v tv)
    (hassign : assign_loc (ge prog).genv_cenv ty m b POfs.zero .Full v m')
    (hlift : VSet.mem id cenv = true) :
    match_envs f cenv e le m' lo hi te (PTree.set id tv tle) tlo thi := by
  have hvarId := hmatch.me_vars id
  cases hvarId with
  | not_lifted b₀ ty₀ b' henv₀ htenv₀ hnot hmapped =>
      rw [hlift] at hnot
      contradiction
  | not_local henv₀ htenv₀ hnot =>
      rw [henv] at henv₀
      contradiction
  | lifted b₀ ty₀ chunk₀ sv stv henv₀ htenv₀ hlift₀ hmapped₀
      hmode₀ hload₀ htle₀ hinj₀ =>
      rw [henv] at henv₀
      have hpair := Option.some.inj henv₀
      cases hpair
      cases hassign with
      | assign_loc_value _ chunk m' hmode hstorev =>
          rw [hmode₀] at hmode
          cases hmode
          have hstore : Mem.store chunk₀ m b 0 v = some m' := by
            have hs := Mem.storev_store chunk₀ b POfs.zero v m m' hstorev
            simpa [POfs.unsigned, POfs.zero, I64.unsigned_zero] using hs
          refine {
            me_vars := ?_
            me_temps := ?_
            me_inj := hmatch.me_inj
            me_range := hmatch.me_range
            me_trange := hmatch.me_trange
            me_mapped := hmatch.me_mapped
            me_flat := hmatch.me_flat
            me_incr := hmatch.me_incr
            me_tincr := hmatch.me_tincr }
          · intro id'
            by_cases heq : id' = id
            · subst id'
              have hload : Mem.load chunk₀ m' b 0 = some v := by
                rw [Mem.load_store_same chunk₀ m b 0 v m' hstore]
                rw [val_casted_load_result hcast hmode₀]
              exact .lifted b ty chunk₀ v tv henv htenv₀ hlift₀
                hmapped₀ hmode₀ hload (PTree.gss id tv tle) hinj
            · cases hmatch.me_vars id' with
              | lifted b₁ ty₁ chunk₁ v₁ tv₁ henv₁ htenv₁ hlift₁
                  hmapped₁ hmode₁ hload₁ htle₁ hinj₁ =>
                  have hb : b₁ ≠ b :=
                    hmatch.me_inj id' b₁ ty₁ id b ty henv₁ henv heq
                  have hload : Mem.load chunk₁ m' b₁ 0 = some v₁ := by
                    rw [Mem.load_store_other chunk₀ m b 0 v m' hstore
                      chunk₁ b₁ 0 (Or.inl hb)]
                    exact hload₁
                  exact .lifted b₁ ty₁ chunk₁ v₁ tv₁ henv₁ htenv₁
                    hlift₁ hmapped₁ hmode₁ hload
                    ((PTree.gso id' id tv tle heq).trans htle₁) hinj₁
              | not_lifted b₁ ty₁ b' henv₁ htenv₁ hlift₁ hmapped₁ =>
                  exact .not_lifted b₁ ty₁ b' henv₁ htenv₁ hlift₁
                    hmapped₁
              | not_local henv₁ htenv₁ hlift₁ =>
                  exact .not_local henv₁ htenv₁ hlift₁
          · intro id' v' hget
            obtain ⟨⟨tv', htle', hinj'⟩, hunlifted⟩ :=
              hmatch.me_temps id' v' hget
            by_cases heq : id' = id
            · subst id'
              have hvundef : v' = .Vundef := hunlifted hlift₀
              subst v'
              exact ⟨⟨tv, PTree.gss id tv tle, .val_inject_undef tv⟩,
                fun _ => rfl⟩
            · exact ⟨⟨tv', (PTree.gso id' id tv tle heq).trans htle', hinj'⟩,
                hunlifted⟩
      | assign_loc_copy b' ofs' bytes m₂ hmode hsrc hdst hsep hload hstore =>
          rw [hmode₀] at hmode
          contradiction

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.cenv_for_gen`. -/
def cenv_for_gen (atk : VSet.t)
    (vars : List (Ident × Ctypes.type)) : compilenv :=
  vars.foldr (add_local_variable atk) VSet.empty

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.add_local_variable_charact`. -/
theorem add_local_variable_charact (id : Ident) (ty : Ctypes.type)
    (atk cenv : VSet.t) (id₁ : Ident) :
    VSet.In id₁ (add_local_variable atk (id, ty) cenv) ↔
      VSet.In id₁ cenv ∨
        ∃ chunk, access_mode ty = .By_value chunk ∧ id = id₁ ∧
          VSet.mem id atk = false := by
  unfold add_local_variable
  cases hmode : access_mode ty <;> try simp [hmode]
  case By_value chunk =>
    cases hmem : VSet.mem id atk
    · simp [FSetAVLplus.in_add, or_comm]
    · simp

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.cenv_for_gen_domain`. -/
theorem cenv_for_gen_domain (atk : VSet.t) (id : Ident)
    (vars : List (Ident × Ctypes.type))
    (hin : VSet.In id (cenv_for_gen atk vars)) :
    id ∈ var_names vars := by
  induction vars with
  | nil => exact (FSetAVLplus.in_empty id hin).elim
  | cons head tail ih =>
      rcases head with ⟨id₁, ty₁⟩
      change VSet.In id
        (add_local_variable atk (id₁, ty₁) (cenv_for_gen atk tail)) at hin
      rcases (add_local_variable_charact id₁ ty₁ atk
        (cenv_for_gen atk tail) id).mp hin with htail | ⟨chunk, hmode, heq, hmem⟩
      · exact List.mem_cons_of_mem id₁ (ih htail)
      · simp [var_names, heq]

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.cenv_for_gen_by_value`. -/
theorem cenv_for_gen_by_value (atk : VSet.t) (id : Ident)
    (ty : Ctypes.type) (vars : List (Ident × Ctypes.type))
    (hmember : (id, ty) ∈ vars) (hnr : ListNorepet (var_names vars))
    (hin : VSet.In id (cenv_for_gen atk vars)) :
    ∃ chunk, access_mode ty = .By_value chunk := by
  induction vars with
  | nil => simp at hmember
  | cons head tail ih =>
      rcases head with ⟨id₁, ty₁⟩
      cases hnr with
      | cons hnot hnrTail =>
          change VSet.In id
            (add_local_variable atk (id₁, ty₁)
              (cenv_for_gen atk tail)) at hin
          rcases (add_local_variable_charact id₁ ty₁ atk
            (cenv_for_gen atk tail) id).mp hin with htail | hnew
          · rcases List.mem_cons.mp hmember with heq | hmemberTail
            · cases heq
              exact (hnot (cenv_for_gen_domain atk id tail htail)).elim
            · exact ih hmemberTail hnrTail htail
          · rcases hnew with ⟨chunk, hmode, heq, hmem⟩
            rcases List.mem_cons.mp hmember with hp | hmemberTail
            · cases hp
              exact ⟨chunk, hmode⟩
            · subst id₁
              exact (hnot (by
                change id ∈ var_names tail
                exact List.mem_map.mpr ⟨(id, ty), hmemberTail, rfl⟩)).elim

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.cenv_for_gen_compat`. -/
theorem cenv_for_gen_compat (atk : VSet.t) (id : Ident)
    (vars : List (Ident × Ctypes.type))
    (hin : VSet.In id (cenv_for_gen atk vars)) :
    VSet.mem id atk = false := by
  induction vars with
  | nil => exact (FSetAVLplus.in_empty id hin).elim
  | cons head tail ih =>
      rcases head with ⟨id₁, ty₁⟩
      change VSet.In id
        (add_local_variable atk (id₁, ty₁) (cenv_for_gen atk tail)) at hin
      rcases (add_local_variable_charact id₁ ty₁ atk
        (cenv_for_gen atk tail) id).mp hin with htail | hnew
      · exact ih htail
      · rcases hnew with ⟨chunk, hmode, heq, hfalse⟩
        subst id₁
        exact hfalse

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.compat_cenv`. -/
def compat_cenv (atk : VSet.t) (cenv : compilenv) : Prop :=
  ∀ id, VSet.In id atk → VSet.In id cenv → False

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.compat_cenv_for`. -/
theorem compat_cenv_for (fn : Clight.function) :
    compat_cenv (addr_taken_stmt fn.fn_body) (cenv_for fn) := by
  intro id hin henv
  have hfalse : VSet.mem id (addr_taken_stmt fn.fn_body) = false := by
    exact cenv_for_gen_compat (addr_taken_stmt fn.fn_body) id
      (fn.fn_params ++ fn.fn_vars) henv
  have htrue : VSet.mem id (addr_taken_stmt fn.fn_body) = true :=
    FSetAVLplus.mem_1 hin
  rw [hfalse] at htrue
  contradiction

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.compat_cenv_union_l`. -/
theorem compat_cenv_union_l {atk₁ atk₂ : VSet.t} {cenv : compilenv}
    (hcompat : compat_cenv (VSet.union atk₁ atk₂) cenv) :
    compat_cenv atk₁ cenv := by
  intro id hin henv
  exact hcompat id (FSetAVLplus.union_2 hin) henv

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.compat_cenv_union_r`. -/
theorem compat_cenv_union_r {atk₁ atk₂ : VSet.t} {cenv : compilenv}
    (hcompat : compat_cenv (VSet.union atk₁ atk₂) cenv) :
    compat_cenv atk₂ cenv := by
  intro id hin henv
  exact hcompat id (FSetAVLplus.union_3 hin) henv

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.compat_cenv_empty`. -/
theorem compat_cenv_empty (cenv : compilenv) :
    compat_cenv VSet.empty cenv := by
  intro id hin
  exact (FSetAVLplus.in_empty id hin).elim

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.alloc_variables_nextblock`. -/
theorem alloc_variables_nextblock {ce : Clight.genv}
    {e e' : Clight.env} {m m' : Mem}
    {vars : List (Ident × Ctypes.type)}
    (halloc : alloc_variables ce e m vars e' m') :
    Pos.le m.nextblock m'.nextblock := by
  induction halloc with
  | alloc_variables_nil => exact Pos.le_refl _
  | alloc_variables_cons e m id ty vars m₁ b₁ m₂ e₂ hhead htail ih =>
      exact Pos.le_trans (by
        rw [Mem.nextblock_alloc m 0 (sizeof ce ty) m₁ b₁ hhead]
        exact Pos.le_succ _) ih

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.alloc_variables_range`. -/
theorem alloc_variables_range {ce : Clight.genv} {id : Ident}
    {b : Block} {ty : Ctypes.type} {e e' : Clight.env} {m m' : Mem}
    {vars : List (Ident × Ctypes.type)}
    (halloc : alloc_variables ce e m vars e' m')
    (hget : PTree.get id e' = some (b, ty)) :
    PTree.get id e = some (b, ty) ∨
      (Pos.le m.nextblock b ∧ Pos.lt b m'.nextblock) := by
  induction halloc generalizing id b ty with
  | alloc_variables_nil => exact Or.inl hget
  | alloc_variables_cons e m id₀ ty₀ vars m₁ b₁ m₂ e₂ hhead htail ih =>
      rcases ih hget with hmid | ⟨hlow, hhigh⟩
      · by_cases heq : id = id₀
        · subst id
          rw [PTree.gss id₀ (b₁, ty₀) e] at hmid
          cases Option.some.inj hmid
          right
          have hb : b₁ = m.nextblock :=
            Mem.alloc_result m 0 (sizeof ce ty₀) m₁ b₁ hhead
          subst b₁
          refine ⟨Pos.le_refl _, ?_⟩
          exact Pos.lt_le_trans (by
            rw [Mem.nextblock_alloc m 0 (sizeof ce ty₀) m₁
              m.nextblock hhead]
            exact Pos.lt_succ _)
            (alloc_variables_nextblock htail)
        · rw [PTree.gso id id₀ (b₁, ty₀) e heq] at hmid
          exact Or.inl hmid
      · right
        refine ⟨?_, hhigh⟩
        exact Pos.le_trans (by
          rw [Mem.nextblock_alloc m 0 (sizeof ce ty₀) m₁ b₁ hhead]
          exact Pos.le_succ _) hlow

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.alloc_variables_injective`. -/
theorem alloc_variables_injective {ce : Clight.genv}
    {id₁ id₂ : Ident} {b₁ b₂ : Block} {ty₁ ty₂ : Ctypes.type}
    {e e' : Clight.env} {m m' : Mem}
    {vars : List (Ident × Ctypes.type)}
    (halloc : alloc_variables ce e m vars e' m')
    (hinj : PTree.get id₁ e = some (b₁, ty₁) →
      PTree.get id₂ e = some (b₂, ty₂) → id₁ ≠ id₂ → b₁ ≠ b₂)
    (hrange : ∀ id b ty, PTree.get id e = some (b, ty) →
      Mem.valid_block m b)
    (hget₁ : PTree.get id₁ e' = some (b₁, ty₁))
    (hget₂ : PTree.get id₂ e' = some (b₂, ty₂))
    (hne : id₁ ≠ id₂) : b₁ ≠ b₂ := by
  induction halloc generalizing id₁ id₂ b₁ b₂ ty₁ ty₂ with
  | alloc_variables_nil => exact hinj hget₁ hget₂ hne
  | alloc_variables_cons e m id ty vars m₁ b m₂ e₂ hhead htail ih =>
      refine ih ?_ ?_ hget₁ hget₂ hne
      · intro h₁ h₂ hident
        by_cases hi₁ : id₁ = id
        · subst id₁
          rw [PTree.gss id (b, ty) e] at h₁
          cases Option.some.inj h₁
          by_cases hi₂ : id₂ = id
          · subst id₂
            exact (hident rfl).elim
          · rw [PTree.gso id₂ id (b, ty) e hi₂] at h₂
            intro heq
            have hvalid : Mem.valid_block m b₂ := hrange id₂ b₂ ty₂ h₂
            apply Mem.fresh_block_alloc m 0 (sizeof ce ty) m₁ b hhead
            rw [heq]
            exact hvalid
        · rw [PTree.gso id₁ id (b, ty) e hi₁] at h₁
          by_cases hi₂ : id₂ = id
          · subst id₂
            rw [PTree.gss id (b, ty) e] at h₂
            cases Option.some.inj h₂
            intro heq
            have hvalid : Mem.valid_block m b₁ := hrange id₁ b₁ ty₁ h₁
            apply Mem.fresh_block_alloc m 0 (sizeof ce ty) m₁ b hhead
            rw [← heq]
            exact hvalid
          · rw [PTree.gso id₂ id (b, ty) e hi₂] at h₂
            exact hinj h₁ h₂ hident
      · intro i c u hget
        by_cases hi : i = id
        · subst i
          rw [PTree.gss id (b, ty) e] at hget
          cases Option.some.inj hget
          exact Mem.valid_new_block m 0 (sizeof ce ty) m₁ b hhead
        · rw [PTree.gso i id (b, ty) e hi] at hget
          exact Mem.valid_block_alloc m 0 (sizeof ce ty) m₁ b hhead c
            (hrange i c u hget)

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.alloc_variables_load`. -/
theorem alloc_variables_load {ce : Clight.genv} {e e' : Clight.env}
    {m m' : Mem} {vars : List (Ident × Ctypes.type)}
    (halloc : alloc_variables ce e m vars e' m')
    {chunk : MemoryChunk} {b : Block} {ofs : Int} {v : Val}
    (hload : Mem.load chunk m b ofs = some v) :
    Mem.load chunk m' b ofs = some v := by
  induction halloc with
  | alloc_variables_nil => exact hload
  | alloc_variables_cons e m id ty vars m₁ b₁ m₂ e₂ hhead htail ih =>
      apply ih
      exact Mem.load_alloc_other m 0 (sizeof ce ty) m₁ b₁ hhead
        chunk b ofs v hload

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.sizeof_by_value`. -/
theorem sizeof_by_value (ty : Ctypes.type) (chunk : MemoryChunk)
    (hmode : access_mode ty = .By_value chunk) :
    size_chunk chunk ≤ sizeof (ge prog).genv_cenv ty := by
  cases ty with
  | Tvoid => simp [access_mode] at hmode
  | Tint sz sg a =>
      cases sz <;> cases sg <;> simp [access_mode] at hmode <;>
        subst chunk <;> simp [Ctypes.sizeof, size_chunk]
  | Tlong sg a =>
      simp [access_mode] at hmode
      subst chunk
      simp [Ctypes.sizeof, size_chunk]
  | Tfloat sz a =>
      cases sz <;> simp [access_mode] at hmode <;> subst chunk <;>
        simp [Ctypes.sizeof, size_chunk]
  | Tpointer elt a =>
      simp [access_mode] at hmode
      subst chunk
      simp [Ctypes.sizeof, Mptr, Archi.ptr64, size_chunk]
  | Tarray => simp [access_mode] at hmode
  | Tfunction => simp [access_mode] at hmode
  | Tstruct => simp [access_mode] at hmode
  | Tunion => simp [access_mode] at hmode

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.env_initial_value`. -/
def env_initial_value (e : Clight.env) (m : Mem) : Prop :=
  ∀ id b ty chunk, PTree.get id e = some (b, ty) →
    access_mode ty = .By_value chunk →
      Mem.load chunk m b 0 = some .Vundef

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.alloc_variables_initial_value`. -/
theorem alloc_variables_initial_value {e e' : Clight.env} {m m' : Mem}
    {vars : List (Ident × Ctypes.type)}
    (halloc : alloc_variables (ge prog) e m vars e' m')
    (hinit : env_initial_value e m) : env_initial_value e' m' := by
  induction halloc with
  | alloc_variables_nil => exact hinit
  | alloc_variables_cons e m id ty vars m₁ b m₂ e₂ hhead htail ih =>
      apply ih
      intro id' b' ty' chunk hget hmode
      by_cases heq : id' = id
      · subst id'
        rw [PTree.gss id (b, ty) e] at hget
        cases Option.some.inj hget
        exact Mem.load_alloc_same' m 0 (sizeof (ge prog).genv_cenv ty)
          m₁ b hhead chunk 0 (Int.le_refl _)
          (by simpa using sizeof_by_value (prog := prog) ty chunk hmode)
          (Int.dvd_zero _)
      · rw [PTree.gso id' id (b, ty) e heq] at hget
        exact Mem.load_alloc_other m 0 (sizeof (ge prog).genv_cenv ty)
          m₁ b hhead chunk b' 0 .Vundef (hinit id' b' ty' chunk hget hmode)

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.create_undef_temps_charact`. -/
theorem create_undef_temps_charact {id : Ident} {ty : Ctypes.type}
    {vars : List (Ident × Ctypes.type)} (hmem : (id, ty) ∈ vars) :
    PTree.get id (create_undef_temps vars) = some .Vundef := by
  induction vars with
  | nil => simp at hmem
  | cons head tail ih =>
      rcases head with ⟨id₁, ty₁⟩
      rcases List.mem_cons.mp hmem with heq | htail
      · cases heq
        exact PTree.gss id .Vundef (create_undef_temps tail)
      · by_cases heq : id = id₁
        · subst id₁
          exact PTree.gss id .Vundef (create_undef_temps tail)
        · exact (PTree.gso id id₁ .Vundef (create_undef_temps tail) heq).trans
            (ih htail)

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.create_undef_temps_inv`. -/
theorem create_undef_temps_inv {vars : List (Ident × Ctypes.type)}
    {id : Ident} {v : Val}
    (hget : PTree.get id (create_undef_temps vars) = some v) :
    v = .Vundef ∧ id ∈ var_names vars := by
  induction vars with
  | nil => simp [create_undef_temps, PTree.gempty] at hget
  | cons head tail ih =>
      rcases head with ⟨id₁, ty₁⟩
      simp only [create_undef_temps] at hget
      by_cases heq : id = id₁
      · subst id₁
        rw [PTree.gss id .Vundef (create_undef_temps tail)] at hget
        cases hget
        exact ⟨rfl, by simp [var_names]⟩
      · rw [PTree.gso id id₁ .Vundef (create_undef_temps tail) heq] at hget
        obtain ⟨hv, hmem⟩ := ih hget
        refine ⟨hv, ?_⟩
        change id ∈ id₁ :: var_names tail
        exact List.mem_cons_of_mem id₁ hmem

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.create_undef_temps_exten`. -/
theorem create_undef_temps_exten (id : Ident)
    (l₁ l₂ : List (Ident × Ctypes.type))
    (hmem : id ∈ var_names l₁ ↔ id ∈ var_names l₂) :
    PTree.get id (create_undef_temps l₁) =
      PTree.get id (create_undef_temps l₂) := by
  have get_eq_some (l : List (Ident × Ctypes.type))
      (hin : id ∈ var_names l) :
      PTree.get id (create_undef_temps l) = some .Vundef := by
    obtain ⟨pair, hpair, hfst⟩ := List.mem_map.mp hin
    rcases pair with ⟨id', ty⟩
    simp at hfst
    subst id'
    exact create_undef_temps_charact hpair
  have get_eq_none (l : List (Ident × Ctypes.type))
      (hnot : id ∉ var_names l) :
      PTree.get id (create_undef_temps l) = none := by
    cases hget : PTree.get id (create_undef_temps l) with
    | none => rfl
    | some v => exact (hnot (create_undef_temps_inv hget).2).elim
  by_cases hin : id ∈ var_names l₁
  · rw [get_eq_some l₁ hin, get_eq_some l₂ (hmem.mp hin)]
  · have hin₂ : id ∉ var_names l₂ := fun h => hin (hmem.mpr h)
    rw [get_eq_none l₁ hin, get_eq_none l₂ hin₂]

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.var_names_app`. -/
theorem var_names_app (vars₁ vars₂ : List (Ident × Ctypes.type)) :
    var_names (vars₁ ++ vars₂) = var_names vars₁ ++ var_names vars₂ := by
  simp [var_names]

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.filter_app`. -/
theorem filter_app {A : Type} (f : A → Bool) (l₁ l₂ : List A) :
    List.filter f (l₁ ++ l₂) =
      List.filter f l₁ ++ List.filter f l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a l ih =>
      cases h : f a <;> simp [h, ih]

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.filter_charact`. -/
theorem filter_charact {A : Type} (f : A → Bool) (x : A) (l : List A) :
    x ∈ List.filter f l ↔ x ∈ l ∧ f x = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
      cases h : f a
      · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro hx
          obtain ⟨hxl, hfx⟩ := ih.mp hx
          exact ⟨List.mem_cons_of_mem a hxl, hfx⟩
        · intro hx
          obtain ⟨hmem, hfx⟩ := hx
          rcases List.mem_cons.mp hmem with heq | hxl
          · cases heq
            rw [h] at hfx
            contradiction
          · exact ih.mpr ⟨hxl, hfx⟩
      · simp only [List.filter_cons, h, List.mem_cons, ↓reduceIte]
        constructor
        · intro hx
          rcases hx with heq | htail
          · cases heq
            exact ⟨Or.inl rfl, h⟩
          · obtain ⟨hxl, hfx⟩ := ih.mp htail
            exact ⟨Or.inr hxl, hfx⟩
        · intro hx
          obtain ⟨hmem, hfx⟩ := hx
          rcases hmem with heq | hxl
          · exact Or.inl heq
          · exact Or.inr (ih.mpr ⟨hxl, hfx⟩)

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.filter_norepet`. -/
theorem filter_norepet {A : Type} (f : A → Bool) {l : List A}
    (hnr : ListNorepet l) : ListNorepet (List.filter f l) := by
  induction hnr with
  | nil => exact .nil
  | cons hnot hnr ih =>
      rename_i hd tl
      cases h : f hd
      · simp only [List.filter_cons, h]
        exact ih
      · simp only [List.filter_cons, h]
        exact .cons
          (fun hmem => hnot ((filter_charact f hd tl).mp hmem).1) ih

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.filter_map`. -/
theorem filter_map {A B : Type} (fn : A → B) (pa : A → Bool)
    (pb : B → Bool) (hcompat : ∀ a, pb (fn a) = pa a)
    (l : List A) :
    List.map fn (List.filter pa l) = List.filter pb (List.map fn l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.filter_cons, List.map_cons]
      rw [hcompat]
      cases pa a <;> simp [ih]

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.create_undef_temps_lifted`. -/
theorem create_undef_temps_lifted (id : Ident) (fn : Clight.function)
    (hnot : id ∉ var_names fn.fn_params) :
    PTree.get id
        (create_undef_temps
          (add_lifted (cenv_for fn) fn.fn_vars fn.fn_temps)) =
      PTree.get id
        (create_undef_temps
          (add_lifted (cenv_for fn) (fn.fn_params ++ fn.fn_vars)
            fn.fn_temps)) := by
  apply create_undef_temps_exten
  simp only [add_lifted, var_names, List.map_append, List.mem_append,
    List.mem_map]
  constructor
  · intro h
    rcases h with hvars | htemps
    · left
      obtain ⟨pair, hfilter, hfst⟩ := hvars
      refine ⟨pair, ?_, hfst⟩
      apply (filter_charact _ pair _).mpr
      obtain ⟨hpair, hpred⟩ := (filter_charact _ pair _).mp hfilter
      exact ⟨List.mem_append.mpr (Or.inr hpair), hpred⟩
    · exact Or.inr htemps
  · intro h
    rcases h with hall | htemps
    · obtain ⟨pair, hfilter, hfst⟩ := hall
      obtain ⟨hpair, hpred⟩ := (filter_charact _ pair _).mp hfilter
      rcases List.mem_append.mp hpair with hparam | hvar
      · rcases pair with ⟨id', ty⟩
        simp at hfst
        subst id'
        exact (hnot (List.mem_map.mpr ⟨(id, ty), hparam, rfl⟩)).elim
      · left
        exact ⟨pair, (filter_charact _ pair _).mpr ⟨hvar, hpred⟩, hfst⟩
    · exact Or.inr htemps

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.vars_and_temps_properties`. -/
theorem vars_and_temps_properties (cenv : compilenv)
    (params vars temps : List (Ident × Ctypes.type))
    (hnr : ListNorepet (var_names params ++ var_names vars))
    (hdis : ListDisjoint (var_names params) (var_names temps)) :
    ListNorepet (var_names params) ∧
      ListNorepet (var_names (remove_lifted cenv (params ++ vars))) ∧
      ListDisjoint (var_names params)
        (var_names (add_lifted cenv vars temps)) := by
  obtain ⟨hnrParams, hnrVars, hdisVars⟩ := ListNorepet.app.mp hnr
  refine ⟨hnrParams, ?_, ?_⟩
  · unfold remove_lifted
    unfold var_names
    rw [filter_map Prod.fst (fun idTy => !(VSet.mem idTy.1 cenv))
      (fun id => !(VSet.mem id cenv)) (fun _ => rfl)]
    apply filter_norepet
    simpa [var_names] using hnr
  · intro x y hx hy
    unfold add_lifted at hy
    rw [var_names_app] at hy
    rcases List.mem_append.mp hy with hyvars | hytemps
    · obtain ⟨pair, hpair, hfst⟩ := List.mem_map.mp hyvars
      obtain ⟨hvar, hpred⟩ := (filter_charact _ pair _).mp hpair
      exact hdisVars x y hx (List.mem_map.mpr ⟨pair, hvar, hfst⟩)
    · exact hdis x y hx hytemps

omit [ExternalCalls] in
/-- `SimplLocalsproof.match_alloc_variables`. -/
theorem match_alloc_variables (cenv : compilenv) {e e' : Clight.env}
    {m m' : Mem} {vars : List (Ident × Ctypes.type)}
    (halloc : alloc_variables (ge prog) e m vars e' m') :
    ∀ (j : Meminj) (tm : Mem) (te : Clight.env),
      ListNorepet (var_names vars) → Mem.inject j m tm →
      ∃ j' te' tm',
        alloc_variables (tge tprog) te tm (remove_lifted cenv vars) te' tm' ∧
        Mem.inject j' m' tm' ∧
        inject_incr j j' ∧
        (∀ b, Mem.valid_block m b → j' b = j b) ∧
        (∀ b b' delta, j' b = some (b', delta) →
          Mem.valid_block tm b' → j' b = j b) ∧
        (∀ b b' delta, j' b = some (b', delta) →
          ¬ Mem.valid_block tm b' →
          ∃ id ty, PTree.get id e' = some (b, ty) ∧
            PTree.get id te' = some (b', ty) ∧ delta = 0) ∧
        (∀ id ty, (id, ty) ∈ vars →
          ∃ b, PTree.get id e' = some (b, ty) ∧
            if VSet.mem id cenv then
              PTree.get id te' = PTree.get id te ∧ j' b = none
            else
              ∃ tb, PTree.get id te' = some (tb, ty) ∧
                j' b = some (tb, 0)) ∧
        (∀ id, id ∉ var_names vars →
          PTree.get id e' = PTree.get id e ∧
          PTree.get id te' = PTree.get id te) := by
  induction halloc with
  | alloc_variables_nil =>
      intro j tm te hnr hinj
      refine ⟨j, te, tm, ?_, hinj, inject_incr_refl j, ?_, ?_, ?_, ?_, ?_⟩
      · exact .alloc_variables_nil te tm
      · intro b hvalid
        rfl
      · intro b b' delta hmap hvalid
        rfl
      · intro b b' delta hmap hnot
        exact (hnot (hinj.mi_mappedblocks b b' delta hmap)).elim
      · intro id ty hmem
        simp at hmem
      · intro id hnot
        exact ⟨rfl, rfl⟩
  | alloc_variables_cons e m id ty vars m₁ b m₂ e₂ hhead htail ih =>
      intro j tm te hnr hinj
      cases hnr with
      | cons hnot hnrTail =>
          cases hmem : VSet.mem id cenv
          · obtain ⟨j₁, tm₁, tb, htalloc, hinj₁, hincr₁, hmapNew,
                hsame₁⟩ :=
              Mem.alloc_parallel_inject (lo₂ := 0)
                (hi₂ := sizeof (tge tprog).genv_cenv ty)
                hinj hhead (Int.le_refl _)
                (by
                  rw [comp_env_preserved prog tprog TRANSF]
                  exact Int.le_refl _)
            obtain ⟨j', te', tm', htallocTail, hinj', hincrTail, hstableSrc,
                hstableTgt, hnewMaps, hvars, houtside⟩ :=
              ih j₁ tm₁ (PTree.set id (tb, ty) te) hnrTail hinj₁
            refine ⟨j', te', tm', ?_, hinj', inject_incr_trans j j₁ j'
              hincr₁ hincrTail, ?_, ?_, ?_, ?_, ?_⟩
            · have hcons : alloc_variables (tge tprog) te tm
                  ((id, ty) :: remove_lifted cenv vars) te' tm' :=
                .alloc_variables_cons te tm id ty (remove_lifted cenv vars)
                  tm₁ tb tm' te' htalloc htallocTail
              simpa [remove_lifted, hmem] using hcons
            · intro a hvalid
              have hne : a ≠ b := by
                intro heq
                subst a
                exact (Mem.fresh_block_alloc m 0 (sizeof (ge prog).genv_cenv ty)
                  m₁ b hhead) hvalid
              calc
                j' a = j₁ a := hstableSrc a
                  (Mem.valid_block_alloc m 0 (sizeof (ge prog).genv_cenv ty)
                    m₁ b hhead a hvalid)
                _ = j a := hsame₁ a hne
            · intro a a' delta hmap hvalid
              have hvalid₁ : Mem.valid_block tm₁ a' :=
                Mem.valid_block_alloc tm 0 (sizeof (tge tprog).genv_cenv ty)
                  tm₁ tb htalloc a' hvalid
              have hrec := hstableTgt a a' delta hmap hvalid₁
              have hne : a ≠ b := by
                intro heq
                subst a
                have hmapped : j₁ b = some (a', delta) := hrec.symm.trans hmap
                have hpair : (tb, 0) = (a', delta) :=
                  Option.some.inj (hmapNew.symm.trans hmapped)
                have heqTarget : tb = a' := congrArg Prod.fst hpair
                subst a'
                exact (Mem.fresh_block_alloc tm 0
                  (sizeof (tge tprog).genv_cenv ty) tm₁ tb htalloc) hvalid
              exact hrec.trans (hsame₁ a hne)
            · intro a a' delta hmap hnotValid
              by_cases heqTarget : a' = tb
              · subst a'
                have hrec := hstableTgt a tb delta hmap
                  (Mem.valid_new_block tm 0
                    (sizeof (tge tprog).genv_cenv ty) tm₁ tb htalloc)
                have hmapped : j₁ a = some (tb, delta) := hrec.symm.trans hmap
                by_cases heqSource : a = b
                · subst a
                  have hpair : (tb, 0) = (tb, delta) :=
                    Option.some.inj (hmapNew.symm.trans hmapped)
                  have hdelta : delta = 0 := congrArg Prod.snd hpair |>.symm
                  obtain ⟨hsource, htarget⟩ := houtside id hnot
                  refine ⟨id, ty, ?_, ?_, hdelta⟩
                  · exact hsource.trans (PTree.gss id (b, ty) e)
                  · exact htarget.trans
                      (PTree.gss id (tb, ty) te)
                · have hold : j a = some (tb, delta) :=
                    (hsame₁ a heqSource).symm.trans hmapped
                  exact (hnotValid (hinj.mi_mappedblocks a tb delta hold)).elim
              · apply hnewMaps a a' delta hmap
                intro hvalidNew
                rcases Mem.valid_block_alloc_inv tm 0
                    (sizeof (tge tprog).genv_cenv ty) tm₁ tb htalloc a'
                    hvalidNew with hnew | hold
                · exact heqTarget hnew
                · exact hnotValid hold
            · intro id₀ ty₀ hvar
              by_cases heq : id₀ = id
              · subst id₀
                have hty : ty₀ = ty := by
                  rcases List.mem_cons.mp hvar with hp | hp
                  · exact congrArg Prod.snd hp
                  · exact (hnot (List.mem_map.mpr
                      ⟨(id, ty₀), hp, rfl⟩)).elim
                subst ty₀
                obtain ⟨hsource, htarget⟩ := houtside id hnot
                refine ⟨b, hsource.trans (PTree.gss id (b, ty) e), ?_⟩
                simp only [hmem, Bool.false_eq_true, ↓reduceIte]
                refine ⟨tb, htarget.trans (PTree.gss id (tb, ty) te), ?_⟩
                calc
                  j' b = j₁ b := hstableSrc b
                    (Mem.valid_new_block m 0 (sizeof (ge prog).genv_cenv ty)
                      m₁ b hhead)
                  _ = some (tb, 0) := hmapNew
              · have htailVar : (id₀, ty₀) ∈ vars := by
                  rcases List.mem_cons.mp hvar with hp | hp
                  · exact (heq (congrArg Prod.fst hp)).elim
                  · exact hp
                obtain ⟨a, hsource, hcond⟩ := hvars id₀ ty₀ htailVar
                refine ⟨a, hsource, ?_⟩
                cases hm₀ : VSet.mem id₀ cenv
                · simpa [hm₀] using hcond
                · simp only [hm₀, ↓reduceIte] at hcond ⊢
                  exact ⟨hcond.1.trans
                    (PTree.gso id₀ id (tb, ty) te heq), hcond.2⟩
            · intro id₀ hnotAll
              have hne : id₀ ≠ id := by
                intro heq
                subst id₀
                apply hnotAll
                simp [var_names]
              have hnotTail : id₀ ∉ var_names vars := by
                intro htailMem
                exact hnotAll (List.mem_cons_of_mem id htailMem)
              obtain ⟨hsource, htarget⟩ := houtside id₀ hnotTail
              exact ⟨hsource.trans
                  (PTree.gso id₀ id (b, ty) e hne),
                htarget.trans (PTree.gso id₀ id (tb, ty) te hne)⟩
          · obtain ⟨j₁, hinj₁, hincr₁, hnoneNew, hsame₁⟩ :=
              Mem.alloc_left_unmapped_inject hinj hhead
            obtain ⟨j', te', tm', htalloc, hinj', hincrTail, hstableSrc,
                hstableTgt, hnewMaps, hvars, houtside⟩ :=
              ih j₁ tm te hnrTail hinj₁
            refine ⟨j', te', tm', ?_, hinj', inject_incr_trans j j₁ j'
              hincr₁ hincrTail, ?_, ?_, hnewMaps, ?_, ?_⟩
            · simpa [remove_lifted, hmem] using htalloc
            · intro a hvalid
              have hne : a ≠ b := by
                intro heq
                subst a
                exact (Mem.fresh_block_alloc m 0 (sizeof (ge prog).genv_cenv ty)
                  m₁ b hhead) hvalid
              calc
                j' a = j₁ a := hstableSrc a
                  (Mem.valid_block_alloc m 0 (sizeof (ge prog).genv_cenv ty)
                    m₁ b hhead a hvalid)
                _ = j a := hsame₁ a hne
            · intro a a' delta hmap hvalid
              have hrec := hstableTgt a a' delta hmap hvalid
              have hne : a ≠ b := by
                intro heq
                subst a
                have hmapped : j₁ b = some (a', delta) := hrec.symm.trans hmap
                rw [hnoneNew] at hmapped
                contradiction
              exact hrec.trans (hsame₁ a hne)
            · intro id₀ ty₀ hvar
              by_cases heq : id₀ = id
              · subst id₀
                have hty : ty₀ = ty := by
                  rcases List.mem_cons.mp hvar with hp | hp
                  · exact congrArg Prod.snd hp
                  · exact (hnot (List.mem_map.mpr
                      ⟨(id, ty₀), hp, rfl⟩)).elim
                subst ty₀
                obtain ⟨hsource, htarget⟩ := houtside id hnot
                refine ⟨b, hsource.trans (PTree.gss id (b, ty) e), ?_⟩
                simp only [hmem, ↓reduceIte]
                exact ⟨htarget,
                  (hstableSrc b
                    (Mem.valid_new_block m 0 (sizeof (ge prog).genv_cenv ty)
                      m₁ b hhead)).trans hnoneNew⟩
              · apply hvars id₀ ty₀
                rcases List.mem_cons.mp hvar with hp | hp
                · exact (heq (congrArg Prod.fst hp)).elim
                · exact hp
            · intro id₀ hnotAll
              have hne : id₀ ≠ id := by
                intro heq
                subst id₀
                apply hnotAll
                simp [var_names]
              have hnotTail : id₀ ∉ var_names vars := by
                intro htailMem
                exact hnotAll (List.mem_cons_of_mem id htailMem)
              obtain ⟨hsource, htarget⟩ := houtside id₀ hnotTail
              exact ⟨hsource.trans
                  (PTree.gso id₀ id (b, ty) e hne), htarget⟩

omit [ExternalCalls] in
/-- Matching source and target environments after allocating all local variables. -/
theorem match_envs_alloc_variables (cenv : compilenv) {m : Mem}
    {vars : List (Ident × Ctypes.type)} {e : Clight.env} {m' : Mem}
    {temps : List (Ident × Ctypes.type)} {j : Meminj} {tm : Mem}
    (halloc : alloc_variables (ge prog) empty_env m vars e m')
    (hnr : ListNorepet (var_names vars)) (hinj : Mem.inject j m tm)
    (hbyval : ∀ id ty, (id, ty) ∈ vars → VSet.mem id cenv = true →
      ∃ chunk, access_mode ty = .By_value chunk)
    (hdomain : ∀ id, VSet.mem id cenv = true → id ∈ var_names vars) :
    ∃ j' te tm',
      alloc_variables (tge tprog) empty_env tm (remove_lifted cenv vars)
        te tm' ∧
      match_envs j' cenv e (create_undef_temps temps) m'
        m.nextblock m'.nextblock te
        (create_undef_temps (add_lifted cenv vars temps))
        tm.nextblock tm'.nextblock ∧
      Mem.inject j' m' tm' ∧ inject_incr j j' ∧
      (∀ b, Mem.valid_block m b → j' b = j b) ∧
      (∀ b b' delta, j' b = some (b', delta) →
        Mem.valid_block tm b' → j' b = j b) ∧
      (∀ id ty, (id, ty) ∈ vars → VSet.mem id cenv = false →
        ∃ b, PTree.get id te = some (b, ty)) := by
  obtain ⟨j', te, tm', htalloc, hinj', hincr, hstableSrc, hstableTgt,
      hnewMaps, hvars, houtside⟩ :=
    SimplLocalsproof.match_alloc_variables prog tprog TRANSF cenv halloc
      j tm empty_env hnr hinj
  refine ⟨j', te, tm', htalloc, ?_, hinj', hincr, hstableSrc,
    hstableTgt, ?_⟩
  · refine {
      me_vars := ?_
      me_temps := ?_
      me_inj := ?_
      me_range := ?_
      me_trange := ?_
      me_mapped := ?_
      me_flat := ?_
      me_incr := alloc_variables_nextblock halloc
      me_tincr := alloc_variables_nextblock htalloc }
    · intro id
      by_cases hlocal : id ∈ var_names vars
      · obtain ⟨pair, hpair, hfst⟩ := List.mem_map.mp hlocal
        rcases pair with ⟨id', ty⟩
        simp at hfst
        subst id'
        obtain ⟨b, hsource, htarget⟩ := hvars id ty hpair
        cases hmem : VSet.mem id cenv
        · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at htarget
          obtain ⟨tb, htget, hmap⟩ := htarget
          exact .not_lifted b ty tb hsource htget hmem hmap
        · simp only [hmem, ↓reduceIte] at htarget
          obtain ⟨chunk, hmode⟩ := hbyval id ty hpair hmem
          have hinit : env_initial_value empty_env m := by
            intro id₀ b₀ ty₀ chunk₀ hget hmode₀
            simp [empty_env, PTree.gempty] at hget
          have hload : Mem.load chunk m' b 0 = some .Vundef :=
            alloc_variables_initial_value (prog := prog) halloc hinit
              id b ty chunk hsource hmode
          have htemp : PTree.get id
              (create_undef_temps (add_lifted cenv vars temps)) =
              some .Vundef := by
            apply create_undef_temps_charact
            apply List.mem_append.mpr
            left
            exact (filter_charact _ (id, ty) vars).mpr ⟨hpair, hmem⟩
          exact .lifted b ty chunk .Vundef .Vundef hsource
            (htarget.1.trans (PTree.gempty (Block × Ctypes.type) id)) hmem
            htarget.2 hmode hload
            htemp (.val_inject_undef .Vundef)
      · obtain ⟨hsource, htarget⟩ := houtside id hlocal
        have hsourceNone : PTree.get id e = none :=
          hsource.trans (PTree.gempty (Block × Ctypes.type) id)
        have htargetNone : PTree.get id te = none :=
          htarget.trans (PTree.gempty (Block × Ctypes.type) id)
        have hmem : VSet.mem id cenv = false := by
          cases hm : VSet.mem id cenv
          · rfl
          · exact (hlocal (hdomain id hm)).elim
        exact .not_local hsourceNone htargetNone hmem
    · intro id v hget
      obtain ⟨hv, hmem⟩ := create_undef_temps_inv hget
      subst v
      obtain ⟨pair, hpair, hfst⟩ := List.mem_map.mp hmem
      rcases pair with ⟨id', ty⟩
      simp at hfst
      subst id'
      have htget : PTree.get id
          (create_undef_temps (add_lifted cenv vars temps)) =
          some .Vundef := by
        apply create_undef_temps_charact
        exact List.mem_append.mpr (Or.inr hpair)
      exact ⟨⟨.Vundef, htget, .val_inject_undef .Vundef⟩,
        fun _ => rfl⟩
    · intro id₁ b₁ ty₁ id₂ b₂ ty₂ hget₁ hget₂ hne
      apply alloc_variables_injective halloc
      · intro h₁
        simp [empty_env, PTree.gempty] at h₁
      · intro id b ty hget
        simp [empty_env, PTree.gempty] at hget
      · exact hget₁
      · exact hget₂
      · exact hne
    · intro id b ty hget
      rcases alloc_variables_range halloc hget with hold | hnew
      · simp [empty_env, PTree.gempty] at hold
      · exact hnew
    · intro id b ty hget
      rcases alloc_variables_range htalloc hget with hold | hnew
      · simp [empty_env, PTree.gempty] at hold
      · exact hnew
    · intro id tb ty htget
      by_cases hlocal : id ∈ var_names vars
      · obtain ⟨pair, hpair, hfst⟩ := List.mem_map.mp hlocal
        rcases pair with ⟨id', ty'⟩
        simp at hfst
        subst id'
        obtain ⟨b, hsource, htarget⟩ := hvars id ty' hpair
        cases hmem : VSet.mem id cenv
        · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at htarget
          obtain ⟨tb', htget', hmap⟩ := htarget
          rw [htget] at htget'
          cases Option.some.inj htget'
          exact ⟨b, hmap, hsource⟩
        · simp only [hmem, ↓reduceIte] at htarget
          rw [htarget.1] at htget
          simp [empty_env, PTree.gempty] at htget
      · obtain ⟨hsource, htarget⟩ := houtside id hlocal
        rw [htarget] at htget
        simp [empty_env, PTree.gempty] at htget
    · intro id tb ty b delta htget hmap
      have hnotValid : ¬ Mem.valid_block tm tb := by
        intro hvalid
        have hrange := (match alloc_variables_range htalloc htget with
          | Or.inl hold => False.elim (by
              simp [empty_env, PTree.gempty] at hold)
          | Or.inr hnew => hnew)
        exact (Pos.lt_irrefl tb) (Pos.lt_le_trans hvalid hrange.1)
      obtain ⟨id₀, ty₀, hsource₀, htarget₀, hdelta⟩ :=
        hnewMaps b tb delta hmap hnotValid
      by_cases heq : id = id₀
      · subst id₀
        rw [htget] at htarget₀
        cases Option.some.inj htarget₀
        exact ⟨hsource₀, hdelta⟩
      · have hblocks : tb ≠ tb := by
          apply alloc_variables_injective htalloc
          · intro h₁
            simp [empty_env, PTree.gempty] at h₁
          · intro id b ty hget
            simp [empty_env, PTree.gempty] at hget
          · exact htget
          · exact htarget₀
          · exact heq
        exact (hblocks rfl).elim
  · intro id ty hpair hmem
    obtain ⟨b, hsource, htarget⟩ := hvars id ty hpair
    simp only [hmem, Bool.false_eq_true, ↓reduceIte] at htarget
    obtain ⟨tb, htget, hmap⟩ := htarget
    exact ⟨tb, htget⟩


omit [ExternalCalls] in
/-- Assignment to a source location is preserved by memory injection. -/
theorem assign_loc_inject {f : Meminj} {ty : Ctypes.type} {m : Mem}
    {loc : Block} {ofs : Ptrofs} {bf : bitfield} {v : Val} {m' tm : Mem}
    {loc' : Block} {ofs' : Ptrofs} {v' : Val}
    (hassign : Clight.assign_loc (ge prog).genv_cenv ty m loc ofs bf v m')
    (hloc : Val.inject f (.Vptr loc ofs) (.Vptr loc' ofs'))
    (hval : Val.inject f v v') (hinj : Mem.inject f m tm) :
    ∃ tm',
      Clight.assign_loc (tge tprog).genv_cenv ty tm loc' ofs' bf v' tm' ∧
      Mem.inject f m' tm' ∧
      ∀ b chunk value, f b = none → Mem.load chunk m b 0 = some value →
        Mem.load chunk m' b 0 = some value := by
  cases hassign with
  | assign_loc_value v chunk m' hmode hstore =>
      obtain ⟨tm', htstore, hinj'⟩ :=
        Mem.storev_mapped_inject hinj hstore hloc hval
      refine ⟨tm', ?_, hinj', ?_⟩
      · rw [comp_env_preserved prog tprog TRANSF]
        exact .assign_loc_value v' chunk tm' hmode htstore
      · intro b chunk' value hunmapped hload
        have hb : b ≠ loc := by
          intro heq
          subst b
          cases hloc with
          | inject_ptr _ _ _ _ delta hmap _ =>
              rw [hunmapped] at hmap
              contradiction
        have hs := Mem.storev_store chunk loc ofs v m m' hstore
        rw [Mem.load_store_other chunk m loc (POfs.unsigned ofs) v m' hs
          chunk' b 0 (Or.inl hb), hload]
  | assign_loc_copy bsrc osrc bytes m' hmode hsrcAlign hdstAlign hsep
      hload hstore =>
      cases hloc with
      | inject_ptr _ _ loc' ofs' deltaDst hfdst hofsDst =>
        cases hval with
        | inject_ptr _ _ bsrc' osrc' deltaSrc hfsrc hofsSrc =>
          have hce : (tge tprog).genv_cenv = (ge prog).genv_cenv :=
            comp_env_preserved prog tprog TRANSF
          by_cases hz : sizeof (ge prog).genv_cenv ty = 0
          · have hbytes : bytes = [] := by
              have hempty := Mem.loadbytes_empty m bsrc (POfs.unsigned osrc)
                (sizeof (ge prog).genv_cenv ty) (by omega)
              exact Option.some.inj (hload.symm.trans hempty)
            subst bytes
            obtain ⟨tm', htstore⟩ := Mem.range_perm_storebytes tm loc'
              (POfs.unsigned ofs') [] (by
                intro i hi
                simp only [List.length_nil, Int.ofNat_zero, Int.add_zero] at hi
                omega)
            have htload : Mem.loadbytes tm bsrc' (POfs.unsigned osrc')
                (sizeof (ge prog).genv_cenv ty) = some [] :=
              Mem.loadbytes_empty tm bsrc' (POfs.unsigned osrc')
                (sizeof (ge prog).genv_cenv ty) (by omega)
            refine ⟨tm', ?_, Mem.storebytes_empty_inject hinj hstore htstore, ?_⟩
            · rw [hce]
              exact .assign_loc_copy bsrc' osrc' [] tm' hmode
                (fun hpos => by omega) (fun hpos => by omega) (by omega)
                htload htstore
            · intro b chunk value hunmapped hloadOld
              have hb : b ≠ loc := by
                intro heq
                subst b
                rw [hunmapped] at hfdst
                contradiction
              rw [Mem.load_storebytes_other m loc (POfs.unsigned ofs) [] m'
                hstore chunk b 0 (Or.inl hb), hloadOld]
          · have hpos : 0 < sizeof (ge prog).genv_cenv ty := by
              have := sizeof_pos (ge prog).genv_cenv ty
              omega
            have hlen : (bytes.length : Int) = sizeof (ge prog).genv_cenv ty := by
              rw [Mem.loadbytes_length m bsrc (POfs.unsigned osrc)
                (sizeof (ge prog).genv_cenv ty) bytes hload,
                Int.toNat_of_nonneg (Int.le_of_lt hpos)]
            have hrSrc : Mem.range_perm m bsrc (POfs.unsigned osrc)
                (POfs.unsigned osrc + sizeof (ge prog).genv_cenv ty)
                .Cur .Nonempty :=
              Mem.range_perm_implies m bsrc (POfs.unsigned osrc)
                (POfs.unsigned osrc + sizeof (ge prog).genv_cenv ty)
                .Cur .Readable .Nonempty
                (Mem.loadbytes_range_perm m bsrc (POfs.unsigned osrc)
                  (sizeof (ge prog).genv_cenv ty) bytes hload)
                (.perm_any_N _)
            have hrDst : Mem.range_perm m loc (POfs.unsigned ofs)
                (POfs.unsigned ofs + sizeof (ge prog).genv_cenv ty)
                .Cur .Nonempty := by
              apply Mem.range_perm_implies m loc (POfs.unsigned ofs)
                (POfs.unsigned ofs + sizeof (ge prog).genv_cenv ty)
                .Cur .Writable .Nonempty
              · simpa [hlen] using
                  (Mem.storebytes_range_perm m loc (POfs.unsigned ofs)
                    bytes m' hstore)
              · exact .perm_any_N _
            have hpSrc : Mem.perm m bsrc (POfs.unsigned osrc) .Cur .Nonempty :=
              hrSrc _ (by omega)
            have hpDst : Mem.perm m loc (POfs.unsigned ofs) .Cur .Nonempty :=
              hrDst _ (by omega)
            have hsrcAddr : POfs.unsigned osrc' =
                POfs.unsigned osrc + deltaSrc := by
              rw [hofsSrc]
              exact Mem.address_inject hinj hpSrc hfsrc
            have hdstAddr : POfs.unsigned ofs' =
                POfs.unsigned ofs + deltaDst := by
              rw [hofsDst]
              exact Mem.address_inject hinj hpDst hfdst
            obtain ⟨bytes', htloadMapped, hbytes⟩ :=
              Mem.loadbytes_inject hinj hload hfsrc
            have htload : Mem.loadbytes tm bsrc' (POfs.unsigned osrc')
                (sizeof (ge prog).genv_cenv ty) = some bytes' := by
              rw [hsrcAddr]
              exact htloadMapped
            obtain ⟨tm', htstoreMapped, hinj'⟩ :=
              Mem.storebytes_mapped_inject hinj hstore hfdst hbytes
            have htstore : Mem.storebytes tm loc' (POfs.unsigned ofs') bytes' =
                some tm' := by
              rw [hdstAddr]
              exact htstoreMapped
            have hsrcAlign' : alignof_blockcopy (ge prog).genv_cenv ty ∣
                POfs.unsigned osrc' := by
              rw [hsrcAddr]
              exact Mem.aligned_area_inject hinj
                (alignof_blockcopy_1248 (ge prog).genv_cenv ty) hpos
                (sizeof_alignof_blockcopy_compat (ge prog).genv_cenv ty)
                hrSrc (hsrcAlign hpos) hfsrc
            have hdstAlign' : alignof_blockcopy (ge prog).genv_cenv ty ∣
                POfs.unsigned ofs' := by
              rw [hdstAddr]
              exact Mem.aligned_area_inject hinj
                (alignof_blockcopy_1248 (ge prog).genv_cenv ty) hpos
                (sizeof_alignof_blockcopy_compat (ge prog).genv_cenv ty)
                hrDst (hdstAlign hpos) hfdst
            have hsep' : bsrc' ≠ loc' ∨
                POfs.unsigned osrc' = POfs.unsigned ofs' ∨
                POfs.unsigned osrc' + sizeof (ge prog).genv_cenv ty ≤
                  POfs.unsigned ofs' ∨
                POfs.unsigned ofs' + sizeof (ge prog).genv_cenv ty ≤
                  POfs.unsigned osrc' := by
              rw [hsrcAddr, hdstAddr]
              exact Mem.disjoint_or_equal_inject hinj hfsrc hfdst
                (Mem.range_perm_max m bsrc (POfs.unsigned osrc)
                  (POfs.unsigned osrc + sizeof (ge prog).genv_cenv ty)
                  .Cur .Nonempty hrSrc)
                (Mem.range_perm_max m loc (POfs.unsigned ofs)
                  (POfs.unsigned ofs + sizeof (ge prog).genv_cenv ty)
                  .Cur .Nonempty hrDst) hpos hsep
            refine ⟨tm', ?_, hinj', ?_⟩
            · rw [hce]
              exact .assign_loc_copy bsrc' osrc' bytes' tm' hmode
                (fun _ => hsrcAlign') (fun _ => hdstAlign') hsep'
                htload htstore
            · intro b chunk value hunmapped hloadOld
              have hb : b ≠ loc := by
                intro heq
                subst b
                rw [hunmapped] at hfdst
                contradiction
              rw [Mem.load_storebytes_other m loc (POfs.unsigned ofs) bytes m'
                hstore chunk b 0 (Or.inl hb), hloadOld]
  | assign_loc_bitfield sz sg pos width value m' result hbitfield =>
      cases hbitfield with
      | store_bitfield_intro sz sg₁ attr sg pos width m addr c n m'
          hpos hwidth hfit hsg hload hstore =>
        cases hval with
        | inject_int n =>
          obtain ⟨vc', htload, hcinj⟩ := Mem.loadv_inject hinj hload hloc
          cases hcinj with
          | inject_int c =>
            obtain ⟨tm', htstore, hinj'⟩ := Mem.storev_mapped_inject hinj
              hstore hloc (.inject_int _)
            refine ⟨tm', ?_, hinj', ?_⟩
            · exact .assign_loc_bitfield sz sg pos width (.Vint n) tm'
                (.Vint (bitfield_normalize sz sg width n))
                (.store_bitfield_intro sz sg₁ attr sg pos width tm
                  (.Vptr loc' ofs') c n tm' hpos hwidth hfit hsg htload htstore)
            · intro b chunk value hunmapped hloadOld
              have hb : b ≠ loc := by
                intro heq
                subst b
                cases hloc with
                | inject_ptr _ _ _ _ delta hmap _ =>
                    rw [hunmapped] at hmap
                    contradiction
              have hs := Mem.storev_store (chunk_for_carrier sz) loc ofs
                _ m m' hstore
              rw [Mem.load_store_other (chunk_for_carrier sz) m loc
                (POfs.unsigned ofs) _
                m' hs chunk b 0 (Or.inl hb), hloadOld]


omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- Assignment does not change the next block of memory. -/
theorem assign_loc_nextblock {ce : composite_env} {ty : Ctypes.type}
    {m : Mem} {b : Block} {ofs : Ptrofs} {bf : bitfield} {v : Val}
    {m' : Mem} (hassign : Clight.assign_loc ce ty m b ofs bf v m') :
    m'.nextblock = m.nextblock := by
  cases hassign with
  | assign_loc_value v chunk m' hmode hstore =>
      exact Mem.nextblock_store chunk m b (POfs.unsigned ofs) v m'
        (Mem.storev_store chunk b ofs v m m' hstore)
  | assign_loc_copy b' ofs' bytes m' hmode hsrc hdst hsep hload hstore =>
      exact Mem.nextblock_storebytes m b (POfs.unsigned ofs) bytes m' hstore
  | assign_loc_bitfield sz sg pos width v m' v' hbitfield =>
      cases hbitfield with
      | store_bitfield_intro sz sg₁ attr sg pos width m addr c n m'
          hpos hwidth hfit hsg hload hstore =>
          exact Mem.nextblock_store (chunk_for_carrier sz) m b
            (POfs.unsigned ofs) _ m'
            (Mem.storev_store (chunk_for_carrier sz) b ofs _ m m' hstore)

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- Binding parameters does not change the next block of memory. -/
theorem bind_parameters_nextblock {ce : Clight.genv} {e : Clight.env}
    {m : Mem} {params : List (Ident × Ctypes.type)} {args : List Val}
    {m' : Mem} (hbind : bind_parameters ce e m params args m') :
    m'.nextblock = m.nextblock := by
  induction hbind with
  | bind_parameters_nil => rfl
  | bind_parameters_cons m id ty params v₁ vl b m₁ m₂ hget hassign htail ih =>
      exact ih.trans (SimplLocalsproof.assign_loc_nextblock hassign)

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- Binding parameters leaves loads outside the local environment unchanged. -/
theorem bind_parameters_load {ce : Clight.genv} {e : Clight.env}
    {chunk : MemoryChunk} {b : Block} {ofs : Int}
    (houtside : ∀ id b' ty, PTree.get id e = some (b', ty) → b ≠ b')
    {m : Mem} {params : List (Ident × Ctypes.type)} {args : List Val}
    {m' : Mem} (hbind : bind_parameters ce e m params args m') :
    Mem.load chunk m' b ofs = Mem.load chunk m b ofs := by
  induction hbind with
  | bind_parameters_nil => rfl
  | bind_parameters_cons m id ty params v₁ vl bdst m₁ m₂ hget hassign htail ih =>
      rw [ih]
      have hb : b ≠ bdst := houtside id bdst ty hget
      cases hassign with
      | assign_loc_value _ chunk' m₁ hmode hstore =>
          exact Mem.load_store_other chunk' m bdst 0 v₁ m₁
            (Mem.storev_store chunk' bdst POfs.zero v₁ m m₁ hstore)
            chunk b ofs (Or.inl hb)
      | assign_loc_copy bsrc osrc bytes m₁ hmode hsrc hdst hsep hload hstore =>
          exact Mem.load_storebytes_other m bdst 0 bytes m₁ hstore chunk b ofs
            (Or.inl hb)



omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.free_blocks_of_env_perm_1`. -/
theorem free_blocks_of_env_perm_1 {ce : Clight.genv} {m : Mem}
    {e : Clight.env} {m' : Mem} {id : Ident} {b : Block}
    {ty : Ctypes.type} {ofs : Int} {k : PermKind} {p : Permission}
    (hfree : Mem.free_list m (blocks_of_env ce e) = some m')
    (hget : PTree.get id e = some (b, ty))
    (hperm : Mem.perm m' b ofs k p)
    (hrange : 0 ≤ ofs ∧ ofs < sizeof ce ty) : False := by
  obtain ⟨_, hout⟩ := Mem.perm_free_list hfree hperm
  exact hout 0 (sizeof ce ty) (by
    unfold blocks_of_env
    apply List.mem_map.mpr
    exact ⟨(id, (b, ty)), PTree.elements_correct e id (b, ty) hget, rfl⟩)
    hrange.1 hrange.2

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.free_list_perm'`. -/
theorem free_list_perm' {b : Block} {lo hi : Int}
    {l : List (Block × Int × Int)} {m m' : Mem}
    (hfree : Mem.free_list m l = some m')
    (hmem : (b, lo, hi) ∈ l) :
    Mem.range_perm m b lo hi .Cur .Freeable := by
  induction l generalizing m with
  | nil => simp at hmem
  | cons head tail ih =>
      rcases head with ⟨b₁, lo₁, hi₁⟩
      simp only [Mem.free_list] at hfree
      cases hfirst : Mem.free m b₁ lo₁ hi₁ with
      | none => simp [hfirst] at hfree
      | some m₁ =>
          simp only [hfirst] at hfree
          rcases List.mem_cons.mp hmem with heq | htail
          · cases heq
            exact Mem.free_range_perm m b lo hi m₁ hfirst
          · have hr := ih hfree htail
            intro ofs hofs
            exact Mem.perm_free_3 m b₁ lo₁ hi₁ m₁ hfirst b ofs
              .Cur .Freeable (hr ofs hofs)

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.free_blocks_of_env_perm_2`. -/
theorem free_blocks_of_env_perm_2 {ce : Clight.genv} {m : Mem}
    {e : Clight.env} {m' : Mem} {id : Ident} {b : Block}
    {ty : Ctypes.type}
    (hfree : Mem.free_list m (blocks_of_env ce e) = some m')
    (hget : PTree.get id e = some (b, ty)) :
    Mem.range_perm m b 0 (sizeof ce ty) .Cur .Freeable := by
  apply free_list_perm' hfree
  unfold blocks_of_env
  apply List.mem_map.mpr
  exact ⟨(id, (b, ty)), PTree.elements_correct e id (b, ty) hget, rfl⟩

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.freelist_no_overlap`. -/
def freelist_no_overlap : List (Block × Int × Int) → Prop
  | [] => True
  | (b, lo, hi) :: tail =>
      freelist_no_overlap tail ∧
        ∀ b' lo' hi', (b', lo', hi') ∈ tail →
          b' ≠ b ∨ hi' ≤ lo ∨ hi ≤ lo'

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.can_free_list`. -/
theorem can_free_list {l : List (Block × Int × Int)} {m : Mem}
    (hperm : ∀ b lo hi, (b, lo, hi) ∈ l →
      Mem.range_perm m b lo hi .Cur .Freeable)
    (hno : freelist_no_overlap l) :
    ∃ m', Mem.free_list m l = some m' := by
  induction l generalizing m with
  | nil => exact ⟨m, rfl⟩
  | cons head tail ih =>
      rcases head with ⟨b, lo, hi⟩
      rcases hno with ⟨hnoTail, hsep⟩
      obtain ⟨m₁, hfirst⟩ := Mem.range_perm_free m b lo hi
        (hperm b lo hi (List.mem_cons_self))
      obtain ⟨m', htail⟩ := ih (m := m₁) (by
        intro b' lo' hi' hmem ofs hofs
        apply Mem.perm_free_1 m b lo hi m₁ hfirst b' ofs .Cur .Freeable
        · rcases hsep b' lo' hi' hmem with hb | hleft | hright
          · exact Or.inl hb
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (by omega))
        · exact hperm b' lo' hi' (List.mem_cons_of_mem _ hmem) ofs hofs)
        hnoTail
      exact ⟨m', by simp [Mem.free_list, hfirst, htail]⟩


omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.blocks_of_env_no_overlap`. -/
theorem blocks_of_env_no_overlap {ce : Clight.genv} {j : Meminj}
    {cenv : compilenv} {e : Clight.env} {le : Clight.temp_env}
    {m : Mem} {lo hi : Block} {te : Clight.env} {tle : Clight.temp_env}
    {tlo thi : Block} {tm : Mem}
    (hmatch : match_envs j cenv e le m lo hi te tle tlo thi)
    (hinj : Mem.inject j m tm)
    (hperms : ∀ id b ty, PTree.get id e = some (b, ty) →
      Mem.range_perm m b 0 (sizeof ce ty) .Cur .Freeable)
    {l : List (Ident × (Block × Ctypes.type))}
    (hnr : ListNorepet (l.map Prod.fst))
    (htarget : ∀ id bty, (id, bty) ∈ l → PTree.get id te = some bty) :
    freelist_no_overlap (l.map (block_of_binding ce)) := by
  induction l with
  | nil => trivial
  | cons head tail ih =>
      rcases head with ⟨id, b, ty⟩
      cases hnr with
      | cons hnot hnrTail =>
        refine ⟨ih hnrTail (by
          intro id' bty hmem
          exact htarget id' bty (List.mem_cons_of_mem _ hmem)), ?_⟩
        intro b' lo' hi' hmem
        obtain ⟨entry, hentry, heq⟩ := List.mem_map.mp hmem
        rcases entry with ⟨id', b'', ty'⟩
        simp only [block_of_binding, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        have htget : PTree.get id te = some (b, ty) :=
          htarget id (b, ty) (List.mem_cons_self)
        have htget' : PTree.get id' te = some (b'', ty') :=
          htarget id' (b'', ty') (List.mem_cons_of_mem _ hentry)
        obtain ⟨bsrc, hmap, hsget⟩ := hmatch.me_mapped id b ty htget
        obtain ⟨bsrc', hmap', hsget'⟩ := hmatch.me_mapped id' b'' ty' htget'
        by_cases hsz : sizeof ce ty ≤ 0
        · exact Or.inr (Or.inr hsz)
        by_cases hsz' : sizeof ce ty' ≤ 0
        · exact Or.inr (Or.inl hsz')
        have hids : id ≠ id' := by
          intro heqId
          subst id'
          exact hnot (by
            change id ∈ tail.map Prod.fst
            exact List.mem_map.mpr ⟨(id, (b'', ty')), hentry, rfl⟩)
        have hblocks : bsrc ≠ bsrc' :=
          hmatch.me_inj id bsrc ty id' bsrc' ty' hsget hsget' hids
        have hp : Mem.perm m bsrc 0 .Max .Nonempty :=
          Mem.perm_cur_max m bsrc 0 .Nonempty
            (Mem.perm_implies m bsrc 0 .Cur .Freeable .Nonempty
              (hperms id bsrc ty hsget 0 (by omega)) (.perm_any_N _))
        have hp' : Mem.perm m bsrc' 0 .Max .Nonempty :=
          Mem.perm_cur_max m bsrc' 0 .Nonempty
            (Mem.perm_implies m bsrc' 0 .Cur .Freeable .Nonempty
              (hperms id' bsrc' ty' hsget' 0 (by omega)) (.perm_any_N _))
        rcases hinj.mi_no_overlap bsrc b 0 bsrc' b'' 0 0 0 hblocks
            hmap hmap' hp hp' with htargetBlocks | hoffsets
        · exact Or.inl htargetBlocks.symm
        · simp at hoffsets

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.free_list_right_inject`. -/
theorem free_list_right_inject {j : Meminj} {m₁ : Mem}
    {l : List (Block × Int × Int)} {m₂ m₂' : Mem}
    (hinj : Mem.inject j m₁ m₂) (hfree : Mem.free_list m₂ l = some m₂')
    (hout : ∀ b₁ b₂ delta lo hi ofs k p,
      j b₁ = some (b₂, delta) → (b₂, lo, hi) ∈ l →
      Mem.perm m₁ b₁ ofs k p → lo ≤ ofs + delta ∧ ofs + delta < hi →
      False) : Mem.inject j m₁ m₂' := by
  induction l generalizing m₂ with
  | nil =>
      simp [Mem.free_list] at hfree
      subst m₂'
      exact hinj
  | cons head tail ih =>
      rcases head with ⟨b, lo, hi⟩
      simp only [Mem.free_list] at hfree
      cases hfirst : Mem.free m₂ b lo hi with
      | none => simp [hfirst] at hfree
      | some m₂₁ =>
          simp only [hfirst] at hfree
          apply ih (m₂ := m₂₁)
          · apply Mem.free_right_inject hinj hfirst
            intro b₁ delta ofs k p hmap hperm hlo hhi
            exact hout b₁ b delta lo hi ofs k p hmap
              (List.mem_cons_self) hperm ⟨hlo, hhi⟩
          · exact hfree
          · intro b₁ b₂ delta lo' hi' ofs k p hmap hmem hperm hrange
            exact hout b₁ b₂ delta lo' hi' ofs k p hmap
              (List.mem_cons_of_mem _ hmem) hperm hrange



omit [ExternalCalls] in
/-- `SimplLocalsproof.blocks_of_env_translated`. -/
theorem blocks_of_env_translated (e : Clight.env) :
    blocks_of_env (tge tprog) e = blocks_of_env (ge prog) e := by
  unfold blocks_of_env block_of_binding
  rw [comp_env_preserved prog tprog TRANSF]

omit [ExternalCalls] in
/-- `SimplLocalsproof.match_envs_free_blocks`. -/
theorem match_envs_free_blocks {j : Meminj} {cenv : compilenv}
    {e : Clight.env} {le : Clight.temp_env} {m : Mem} {lo hi : Block}
    {te : Clight.env} {tle : Clight.temp_env} {tlo thi : Block}
    {m' tm : Mem}
    (hmatch : match_envs j cenv e le m lo hi te tle tlo thi)
    (hinj : Mem.inject j m tm)
    (hfree : Mem.free_list m (blocks_of_env (ge prog) e) = some m') :
    ∃ tm', Mem.free_list tm (blocks_of_env (tge tprog) te) = some tm' ∧
      Mem.inject j m' tm' := by
  have hexists : ∃ tm',
      Mem.free_list tm (blocks_of_env (tge tprog) te) = some tm' := by
    rw [blocks_of_env_translated prog tprog TRANSF te]
    apply can_free_list
    · intro b' lo' hi' hmem
      unfold blocks_of_env at hmem
      obtain ⟨entry, hentry, heq⟩ := List.mem_map.mp hmem
      rcases entry with ⟨id, b'', ty⟩
      simp only [block_of_binding, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      have htget : PTree.get id te = some (b'', ty) :=
        PTree.elements_complete te id (b'', ty) hentry
      obtain ⟨b, hmap, hsget⟩ := hmatch.me_mapped id b'' ty htget
      simpa using Mem.range_perm_inject hmap hinj
        (free_blocks_of_env_perm_2 hfree hsget)
    · unfold blocks_of_env
      apply blocks_of_env_no_overlap hmatch hinj
      · intro id b ty hget
        exact free_blocks_of_env_perm_2 hfree hget
      · exact PTree.elements_keys_norepet te
      · intro id bty hmem
        exact PTree.elements_complete te id bty hmem
  obtain ⟨tm', htfree⟩ := hexists
  refine ⟨tm', htfree, ?_⟩
  apply free_list_right_inject (Mem.free_list_left_inject hinj hfree) htfree
  intro b₁ b₂ delta lo' hi' ofs k p hmap hmem hperm hrange
  unfold blocks_of_env at hmem
  obtain ⟨entry, hentry, heq⟩ := List.mem_map.mp hmem
  rcases entry with ⟨id, b'', ty⟩
  simp only [block_of_binding, Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl, rfl⟩
  have htget : PTree.get id te = some (b'', ty) :=
    PTree.elements_complete te id (b'', ty) hentry
  obtain ⟨hsget, hdelta⟩ := hmatch.me_flat id b'' ty b₁ delta htget hmap
  subst delta
  apply free_blocks_of_env_perm_1 hfree hsget hperm
  rw [comp_env_preserved prog tprog TRANSF] at hrange
  simpa using hrange


omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.match_globalenvs`. -/
inductive match_globalenvs (f : Meminj) (bound : Block) : Prop where
  | intro
      (domain : ∀ b, Pos.lt b bound → f b = some (b, 0))
      (image : ∀ b₁ b₂ delta, f b₁ = some (b₂, delta) →
        Pos.lt b₂ bound → b₁ = b₂)
      (symbols : ∀ id b,
        Genv.find_symbol (ge prog).genv_genv id = some b → Pos.lt b bound)
      (functions : ∀ b fd,
        Genv.find_funct_ptr (ge prog).genv_genv b = some fd → Pos.lt b bound)
      (varinfos : ∀ b gv,
        Genv.find_var_info (ge prog).genv_genv b = some gv → Pos.lt b bound) :
      match_globalenvs f bound

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.match_globalenvs_preserves_globals`. -/
theorem match_globalenvs_preserves_globals {f : Meminj}
    (hmatch : ∃ bound, match_globalenvs prog f bound) :
    meminj_preserves_globals (ge prog).genv_genv f := by
  obtain ⟨bound, hmatch⟩ := hmatch
  cases hmatch with
  | intro hdomain himage hsymbols hfunctions hvarinfos =>
      constructor
      · intro id b hfind
        exact hdomain b (hsymbols id b hfind)
      constructor
      · intro b gv hfind
        exact hdomain b (hvarinfos b gv hfind)
      · intro b₁ b₂ delta gv hfind hmap
        exact (himage b₁ b₂ delta hmap (hvarinfos b₂ gv hfind)).symm


omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.typeof_simpl_expr`. -/
theorem typeof_simpl_expr (cenv : compilenv) (a : Clight.expr) :
    typeof (simpl_expr cenv a) = typeof a := by
  cases a <;> simp only [simpl_expr, typeof]
  case Evar id ty =>
    cases hmem : VSet.mem id cenv <;> simp

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.deref_loc_inject`. -/
theorem deref_loc_inject {f : Meminj} {m tm : Mem} {ty : Ctypes.type}
    {loc : Block} {ofs : Ptrofs} {bf : bitfield} {v : Val}
    {loc' : Block} {ofs' : Ptrofs}
    (hderef : Clight.deref_loc ty m loc ofs bf v)
    (hloc : Val.inject f (.Vptr loc ofs) (.Vptr loc' ofs'))
    (hinj : Mem.inject f m tm) :
    ∃ tv, Clight.deref_loc ty tm loc' ofs' bf tv ∧ Val.inject f v tv := by
  cases hderef with
  | deref_loc_value chunk v hmode hload =>
      obtain ⟨tv, htload, hvinj⟩ := Mem.loadv_inject hinj hload hloc
      exact ⟨tv, .deref_loc_value chunk tv hmode htload, hvinj⟩
  | deref_loc_reference hmode =>
      exact ⟨.Vptr loc' ofs', .deref_loc_reference hmode, hloc⟩
  | deref_loc_copy hmode =>
      exact ⟨.Vptr loc' ofs', .deref_loc_copy hmode, hloc⟩
  | deref_loc_bitfield sz sg pos width v hbitfield =>
      cases hbitfield with
      | load_bitfield_intro sz sg₁ attr sg pos width m addr c hpos hwidth
          hfit hsg hload =>
          obtain ⟨tc, htload, hcinj⟩ := Mem.loadv_inject hinj hload hloc
          cases hcinj with
          | inject_int c =>
              exact ⟨.Vint (bitfield_extract sz sg pos width c),
                .deref_loc_bitfield sz sg pos width _
                  (.load_bitfield_intro sz sg₁ attr sg pos width tm
                    (.Vptr loc' ofs') c hpos hwidth hfit hsg htload),
                .inject_int _⟩


omit [CompilerOptions] [ExternalCalls] TRANSF in
private theorem compat_addrof_arg {a : Clight.expr} {ty : Ctypes.type}
    {cenv : compilenv}
    (hcompat : compat_cenv (addr_taken_expr (.Eaddrof a ty)) cenv) :
    compat_cenv (addr_taken_expr a) cenv := by
  cases a <;> try exact hcompat
  case Evar => exact compat_cenv_empty cenv

omit [CompilerOptions] [ExternalCalls] TRANSF in
private theorem addrof_arg_not_lifted {a : Clight.expr} {ty : Ctypes.type}
    {cenv : compilenv}
    (hcompat : compat_cenv (addr_taken_expr (.Eaddrof a ty)) cenv) :
    match a with
    | .Evar id _ => VSet.mem id cenv = false
    | _ => True := by
  cases a <;> try trivial
  case Evar id aty =>
    cases hmem : VSet.mem id cenv
    · simpa using hmem
    · exact (hcompat id (FSetAVLplus.singleton_2 rfl)
        (FSetAVLplus.mem_2 hmem)).elim

omit [CompilerOptions] [ExternalCalls] TRANSF in
private theorem eval_lifted_variable {f : Meminj} {cenv : compilenv}
    {e te : Clight.env} {le tle : Clight.temp_env} {m tm : Mem}
    {lo hi tlo thi : Block} {id : Ident} {ty : Ctypes.type}
    {loc : Block} {ofs : Ptrofs} {bf : bitfield} {v : Val}
    (hmatch : match_envs f cenv e le m lo hi te tle tlo thi)
    (hlvalue : Clight.eval_lvalue (ge prog) e le m (.Evar id ty) loc ofs bf)
    (hderef : Clight.deref_loc ty m loc ofs bf v)
    (hlifted : VSet.mem id cenv = true) :
    ∃ tv, Clight.eval_expr (tge tprog) te tle tm
        (simpl_expr cenv (.Evar id ty)) tv ∧ Val.inject f v tv := by
  cases hlvalue with
  | eval_Evar_local id loc ty hget =>
      cases hvar : hmatch.me_vars id with
      | lifted b ty chunk sv tv henv htenv hlift hmapped hmode hload htle hinj =>
          rw [hget] at henv
          cases Option.some.inj henv
          cases hderef with
          | deref_loc_value chunk' _ hmode' hloadv =>
              rw [hmode] at hmode'
              cases hmode'
              have hload' := Mem.loadv_load chunk loc POfs.zero v m hloadv
              simp only [POfs.unsigned, POfs.zero, I64.unsigned_zero] at hload'
              rw [hload] at hload'
              cases Option.some.inj hload'
              exact ⟨tv, by simpa [simpl_expr, hlifted] using
                (Clight.eval_expr.eval_Etempvar (ge := tge tprog)
                  (e := te) (le := tle) (m := tm) id ty tv htle), hinj⟩
          | deref_loc_reference hmode' =>
              rw [hmode] at hmode'
              contradiction
          | deref_loc_copy hmode' =>
              rw [hmode] at hmode'
              contradiction
      | not_lifted b ty b' henv htenv hnot hmap =>
          rw [hlifted] at hnot
          contradiction
      | not_local henv htenv hnot =>
          rw [hlifted] at hnot
          contradiction
  | eval_Evar_global id loc ty hlocal hsymbol =>
      cases hvar : hmatch.me_vars id with
      | lifted b ty chunk sv tv henv htenv hlift hmapped hmode hload htle hinj =>
          rw [hlocal] at henv
          contradiction
      | not_lifted b ty b' henv htenv hnot hmap =>
          rw [hlifted] at hnot
          contradiction
      | not_local henv htenv hnot =>
          rw [hlifted] at hnot
          contradiction

omit [CompilerOptions] [ExternalCalls] TRANSF in
private theorem vptrofs_inject_self (f : Meminj) (n : Ptrofs) :
    Val.inject f (Vptrofs n) (Vptrofs n) := by
  unfold Vptrofs
  split
  · exact .inject_long _
  · exact .inject_int _

private def not_lifted_expr (cenv : compilenv) : Clight.expr → Prop
  | .Evar id _ => VSet.mem id cenv = false
  | _ => True

omit [ExternalCalls] in
mutual

  private theorem eval_simpl_expr_core {f : Meminj} {cenv : compilenv}
      {e te : Clight.env} {le tle : Clight.temp_env} {m tm : Mem}
      {lo hi tlo thi : Block} {a : Clight.expr} {v : Val}
      (hmatch : match_envs f cenv e le m lo hi te tle tlo thi)
      (hinj : Mem.inject f m tm)
      (hglob : ∃ bound, match_globalenvs prog f bound)
      (heval : Clight.eval_expr (ge prog) e le m a v)
      (hcompat : compat_cenv (addr_taken_expr a) cenv) :
      ∃ tv, Clight.eval_expr (tge tprog) te tle tm (simpl_expr cenv a) tv ∧
        Val.inject f v tv := by
    cases heval with
    | eval_Econst_int i ty =>
        exact ⟨.Vint i, .eval_Econst_int i ty, .inject_int i⟩
    | eval_Econst_float x ty =>
        exact ⟨.Vfloat x, .eval_Econst_float x ty, .inject_float x⟩
    | eval_Econst_single x ty =>
        exact ⟨.Vsingle x, .eval_Econst_single x ty, .inject_single x⟩
    | eval_Econst_long i ty =>
        exact ⟨.Vlong i, .eval_Econst_long i ty, .inject_long i⟩
    | eval_Etempvar =>
        rename_i id ty hget
        obtain ⟨⟨tv, htget, hvinj⟩, _⟩ := hmatch.me_temps id v hget
        exact ⟨tv, .eval_Etempvar id ty tv htget, hvinj⟩
    | eval_Eaddrof =>
        rename_i a ty loc ofs hlvalue
        have hnot : not_lifted_expr cenv a := by
          cases a <;> try trivial
          case Evar id aty =>
            cases hmem : VSet.mem id cenv
            · exact hmem
            · exact (hcompat id (FSetAVLplus.singleton_2 rfl)
                (FSetAVLplus.mem_2 hmem)).elim
        obtain ⟨loc', ofs', htlvalue, hloc⟩ := eval_simpl_lvalue_core
          hmatch hinj hglob hlvalue (compat_addrof_arg hcompat)
          hnot
        exact ⟨.Vptr loc' ofs', .eval_Eaddrof (simpl_expr cenv a) ty loc' ofs'
          htlvalue, hloc⟩
    | eval_Eunop =>
        rename_i op a ty v₁ harg heval
        obtain ⟨tv₁, htarg, hargInj⟩ := eval_simpl_expr_core
          hmatch hinj hglob harg hcompat
        obtain ⟨tv, htsem, hvalueInj⟩ :=
          sem_unary_operation_inject f m tm op v₁ (typeof a) v tv₁
            heval hargInj hinj
        refine ⟨tv, ?_, hvalueInj⟩
        exact .eval_Eunop op (simpl_expr cenv a) ty tv₁ tv htarg
          (by simpa [typeof_simpl_expr] using htsem)
    | eval_Ebinop =>
        rename_i op a₁ a₂ ty v₁ v₂ hleft hright heval
        obtain ⟨tv₁, htleft, hleftInj⟩ :=
          eval_simpl_expr_core hmatch hinj hglob hleft
            (compat_cenv_union_l hcompat)
        obtain ⟨tv₂, htright, hrightInj⟩ :=
          eval_simpl_expr_core hmatch hinj hglob hright
            (compat_cenv_union_r hcompat)
        obtain ⟨tv, htsem, hvalueInj⟩ := sem_binary_operation_inject f m tm
          (ge prog).genv_cenv op v₁ (typeof a₁) v₂ (typeof a₂) v tv₁ tv₂
          heval hleftInj hrightInj hinj
        refine ⟨tv, ?_, hvalueInj⟩
        apply Clight.eval_expr.eval_Ebinop op (simpl_expr cenv a₁)
          (simpl_expr cenv a₂) ty tv₁ tv₂ tv htleft htright
        rw [comp_env_preserved prog tprog TRANSF]
        simpa [typeof_simpl_expr] using htsem
    | eval_Ecast =>
        rename_i a ty v₁ harg heval
        obtain ⟨tv₁, htarg, hargInj⟩ := eval_simpl_expr_core
          hmatch hinj hglob harg hcompat
        obtain ⟨tv, htsem, hvalueInj⟩ := sem_cast_inject f v₁ (typeof a)
          ty m v tv₁ tm heval hargInj hinj
        refine ⟨tv, ?_, hvalueInj⟩
        exact .eval_Ecast (simpl_expr cenv a) ty tv₁ tv htarg
          (by simpa [typeof_simpl_expr] using htsem)
    | eval_Esizeof ty₁ ty =>
        refine ⟨Vptrofs (POfs.repr (sizeof (ge prog).genv_cenv ty₁)), ?_,
          vptrofs_inject_self f _⟩
        have ht := Clight.eval_expr.eval_Esizeof (ge := tge tprog) (e := te)
          (le := tle) (m := tm) ty₁ ty
        rw [comp_env_preserved prog tprog TRANSF] at ht
        simpa only [simpl_expr] using ht
    | eval_Ealignof ty₁ ty =>
        refine ⟨Vptrofs (POfs.repr (alignof (ge prog).genv_cenv ty₁)), ?_,
          vptrofs_inject_self f _⟩
        have ht := Clight.eval_expr.eval_Ealignof (ge := tge tprog) (e := te)
          (le := tle) (m := tm) ty₁ ty
        rw [comp_env_preserved prog tprog TRANSF] at ht
        simpa only [simpl_expr] using ht
    | eval_Elvalue =>
        rename_i loc ofs bf hlvalue hderef
        by_cases hspecial : ∃ id ty,
          a = .Evar id ty ∧ VSet.mem id cenv = true
        · obtain ⟨id, ty, ha, hlifted⟩ := hspecial
          subst a
          exact eval_lifted_variable prog tprog (m := m) (tm := tm)
            (te := te) (tle := tle) hmatch hlvalue hderef hlifted
        · have hordinary : not_lifted_expr cenv a := by
            cases a <;> try trivial
            case Evar id ty =>
              cases hmem : VSet.mem id cenv
              · change VSet.mem id cenv = false
                exact hmem
              · exact (hspecial ⟨id, ty, rfl, hmem⟩).elim
          obtain ⟨loc', ofs', htlvalue, hloc⟩ := eval_simpl_lvalue_core
            hmatch hinj hglob hlvalue hcompat hordinary
          obtain ⟨tv, htderef, hvalueInj⟩ :=
            deref_loc_inject hderef hloc hinj
          refine ⟨tv, ?_, hvalueInj⟩
          exact .eval_Elvalue (simpl_expr cenv a) loc' ofs' bf tv htlvalue
            (by simpa [typeof_simpl_expr] using htderef)

  private theorem eval_simpl_lvalue_core {f : Meminj} {cenv : compilenv}
      {e te : Clight.env} {le tle : Clight.temp_env} {m tm : Mem}
      {lo hi tlo thi : Block} {a : Clight.expr} {b : Block}
      {ofs : Ptrofs} {bf : bitfield}
      (hmatch : match_envs f cenv e le m lo hi te tle tlo thi)
      (hinj : Mem.inject f m tm)
      (hglob : ∃ bound, match_globalenvs prog f bound)
      (heval : Clight.eval_lvalue (ge prog) e le m a b ofs bf)
      (hcompat : compat_cenv (addr_taken_expr a) cenv)
      (hnotLifted : not_lifted_expr cenv a) :
      ∃ b' ofs',
        Clight.eval_lvalue (tge tprog) te tle tm (simpl_expr cenv a) b' ofs' bf ∧
        Val.inject f (.Vptr b ofs) (.Vptr b' ofs') := by
    cases heval with
    | eval_Evar_local =>
        rename_i id ty hget
        cases hvar : hmatch.me_vars id with
        | lifted b ty chunk v tv henv htenv hlift hmapped hmode hload htle hinj =>
            have hnot := hnotLifted
            simp [not_lifted_expr] at hnot
            rw [hlift] at hnot
            contradiction
        | not_lifted b ty b' henv htenv hlift hmap =>
            rw [hget] at henv
            cases Option.some.inj henv
            refine ⟨b', POfs.zero, ?_, ?_⟩
            · simpa [simpl_expr, hlift] using
                (Clight.eval_lvalue.eval_Evar_local (ge := tge tprog)
                  (e := te) (le := tle) (m := tm) id b' ty htenv)
            · exact .inject_ptr b POfs.zero b' POfs.zero 0 hmap
                (POfs.add_zero POfs.zero).symm
        | not_local henv htenv hlift =>
            rw [hget] at henv
            contradiction
    | eval_Evar_global =>
        rename_i id ty hlocal hsymbol
        cases hvar : hmatch.me_vars id with
        | lifted b ty chunk v tv henv htenv hlift hmapped hmode hload htle hinj =>
            rw [hlocal] at henv
            contradiction
        | not_lifted b ty b' henv htenv hlift hmap =>
            rw [hlocal] at henv
            contradiction
        | not_local henv htenv hlift =>
            obtain ⟨bound, hglobal⟩ := hglob
            cases hglobal with
            | intro hdomain himage hsymbols hfunctions hvarinfos =>
              refine ⟨b, POfs.zero, ?_, ?_⟩
              · simpa [simpl_expr, hlift] using
                  (Clight.eval_lvalue.eval_Evar_global (ge := tge tprog)
                    (e := te) (le := tle) (m := tm) id b ty htenv
                    (by rw [symbols_preserved prog tprog TRANSF id]; exact hsymbol))
              · exact .inject_ptr b POfs.zero b POfs.zero 0
                  (hdomain b (hsymbols id b hsymbol))
                  (POfs.add_zero POfs.zero).symm
    | eval_Ederef =>
        rename_i a ty harg
        obtain ⟨tv, htarg, hvinj⟩ := eval_simpl_expr_core
          hmatch hinj hglob harg hcompat
        cases hvinj with
        | inject_ptr _ _ loc' ofs' delta hmap hofs =>
            exact ⟨loc', ofs', .eval_Ederef (simpl_expr cenv a) ty loc' ofs'
              htarg, .inject_ptr b ofs loc' ofs' delta hmap hofs⟩
    | eval_Efield_struct =>
        rename_i a field ty ofs id co attr delta htype hcomp harg hoff
        obtain ⟨tv, htarg, hvinj⟩ := eval_simpl_expr_core
          hmatch hinj hglob harg hcompat
        cases hvinj with
        | inject_ptr _ _ loc' ofs' injDelta hmap hofs =>
            refine ⟨loc', POfs.add ofs' (POfs.repr delta), ?_, ?_⟩
            · apply Clight.eval_lvalue.eval_Efield_struct (simpl_expr cenv a)
                field ty loc' ofs' id co attr delta bf htarg
              · simpa [typeof_simpl_expr] using htype
              · rw [comp_env_preserved prog tprog TRANSF]
                exact hcomp
              · rw [comp_env_preserved prog tprog TRANSF]
                exact hoff
            · apply Val.inject.inject_ptr b
                (POfs.add ofs (POfs.repr delta)) loc'
                (POfs.add ofs' (POfs.repr delta)) injDelta hmap
              rw [hofs, POfs.add_assoc, POfs.add_assoc]
              congr 1
              exact POfs.add_commut _ _
    | eval_Efield_union =>
        rename_i a field ty ofs id co attr delta htype hcomp harg hoff
        obtain ⟨tv, htarg, hvinj⟩ := eval_simpl_expr_core
          hmatch hinj hglob harg hcompat
        cases hvinj with
        | inject_ptr _ _ loc' ofs' injDelta hmap hofs =>
            refine ⟨loc', POfs.add ofs' (POfs.repr delta), ?_, ?_⟩
            · apply Clight.eval_lvalue.eval_Efield_union (simpl_expr cenv a)
                field ty loc' ofs' id co attr delta bf htarg
              · simpa [typeof_simpl_expr] using htype
              · rw [comp_env_preserved prog tprog TRANSF]
                exact hcomp
              · rw [comp_env_preserved prog tprog TRANSF]
                exact hoff
            · apply Val.inject.inject_ptr b
                (POfs.add ofs (POfs.repr delta)) loc'
                (POfs.add ofs' (POfs.repr delta)) injDelta hmap
              rw [hofs, POfs.add_assoc, POfs.add_assoc]
              congr 1
              exact POfs.add_commut _ _

end

omit [ExternalCalls] in
/-- Evaluation of simplified expressions is preserved by memory injection. -/
theorem eval_simpl_expr {f : Meminj} {cenv : compilenv}
    {e te : Clight.env} {le tle : Clight.temp_env} {m tm : Mem}
    {lo hi tlo thi : Block} {a : Clight.expr} {v : Val}
    (hmatch : match_envs f cenv e le m lo hi te tle tlo thi)
    (hinj : Mem.inject f m tm)
    (hglob : ∃ bound, match_globalenvs prog f bound)
    (heval : Clight.eval_expr (ge prog) e le m a v)
    (hcompat : compat_cenv (addr_taken_expr a) cenv) :
    ∃ tv, Clight.eval_expr (tge tprog) te tle tm (simpl_expr cenv a) tv ∧
      Val.inject f v tv :=
  eval_simpl_expr_core prog tprog TRANSF hmatch hinj hglob heval hcompat

omit [ExternalCalls] in
/-- Evaluation of simplified l-values is preserved by memory injection. -/
theorem eval_simpl_lvalue {f : Meminj} {cenv : compilenv}
    {e te : Clight.env} {le tle : Clight.temp_env} {m tm : Mem}
    {lo hi tlo thi : Block} {a : Clight.expr} {b : Block}
    {ofs : Ptrofs} {bf : bitfield}
    (hmatch : match_envs f cenv e le m lo hi te tle tlo thi)
    (hinj : Mem.inject f m tm)
    (hglob : ∃ bound, match_globalenvs prog f bound)
    (heval : Clight.eval_lvalue (ge prog) e le m a b ofs bf)
    (hcompat : compat_cenv (addr_taken_expr a) cenv)
    (hnotLifted : match a with
      | .Evar id _ => VSet.mem id cenv = false
      | _ => True) :
    ∃ b' ofs',
      Clight.eval_lvalue (tge tprog) te tle tm (simpl_expr cenv a) b' ofs' bf ∧
      Val.inject f (.Vptr b ofs) (.Vptr b' ofs') := by
  have hnot : not_lifted_expr cenv a := by
    cases a <;> exact hnotLifted
  exact eval_simpl_lvalue_core prog tprog TRANSF hmatch hinj hglob heval
    hcompat hnot

omit [ExternalCalls] in
/-- Evaluation of simplified expression lists is preserved by memory injection. -/
theorem eval_simpl_exprlist {f : Meminj} {cenv : compilenv}
    {e te : Clight.env} {le tle : Clight.temp_env} {m tm : Mem}
    {lo hi tlo thi : Block} {al : List Clight.expr}
    {tyl : List Ctypes.type} {vl : List Val}
    (hmatch : match_envs f cenv e le m lo hi te tle tlo thi)
    (hinj : Mem.inject f m tm)
    (hglob : ∃ bound, match_globalenvs prog f bound)
    (heval : Clight.eval_exprlist (ge prog) e le m al tyl vl)
    (hcompat : compat_cenv (addr_taken_exprlist al) cenv) :
    val_casted_list vl tyl ∧
      ∃ tvl, Clight.eval_exprlist (tge tprog) te tle tm
          (simpl_exprlist cenv al) tyl tvl ∧ Val.inject_list f vl tvl := by
  induction heval with
  | eval_Enil =>
      exact ⟨.nil, [], .eval_Enil, .inject_list_nil⟩
  | eval_Econs a bl ty tyl v₁ v₂ vl harg hcast htail ih =>
      obtain ⟨tv₁, htarg, hargInj⟩ := eval_simpl_expr prog tprog TRANSF
        hmatch hinj hglob harg (compat_cenv_union_l hcompat)
      obtain ⟨tv₂, htcast, hcastInj⟩ := sem_cast_inject f v₁ (typeof a)
        ty m v₂ tv₁ tm hcast hargInj hinj
      obtain ⟨hcastTail, tvl, htailEval, htailInj⟩ :=
        ih (compat_cenv_union_r hcompat)
      refine ⟨.cons v₂ vl ty tyl (cast_val_is_casted v₁ (typeof a) ty v₂ m hcast)
        hcastTail, tv₂ :: tvl, ?_, .inject_list_cons hcastInj htailInj⟩
      exact .eval_Econs (simpl_expr cenv a) (simpl_exprlist cenv bl) ty tyl
        tv₁ tv₂ tvl htarg (by simpa [typeof_simpl_expr] using htcast) htailEval



omit [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.match_cont`. -/
inductive match_cont (f : Meminj) :
    compilenv → Clight.cont → Clight.cont → Mem → Block → Block → Prop where
  | Kstop (cenv : compilenv) (m : Mem) (bound tbound hi : Block)
      (hglobal : match_globalenvs prog f hi)
      (hbound : Pos.le hi bound) (htbound : Pos.le hi tbound) :
      match_cont f cenv .Kstop .Kstop m bound tbound
  | Kseq (cenv : compilenv) (s : Clight.statement) (k : Clight.cont)
      (ts : Clight.statement) (tk : Clight.cont) (m : Mem)
      (bound tbound : Block) (hstmt : simpl_stmt cenv s = .ok ts)
      (hcont : match_cont f cenv k tk m bound tbound)
      (hcompat : compat_cenv (addr_taken_stmt s) cenv) :
      match_cont f cenv (.Kseq s k) (.Kseq ts tk) m bound tbound
  | Kloop1 (cenv : compilenv) (s₁ s₂ : Clight.statement) (k : Clight.cont)
      (ts₁ ts₂ : Clight.statement) (tk : Clight.cont) (m : Mem)
      (bound tbound : Block) (hstmt₁ : simpl_stmt cenv s₁ = .ok ts₁)
      (hstmt₂ : simpl_stmt cenv s₂ = .ok ts₂)
      (hcont : match_cont f cenv k tk m bound tbound)
      (hcompat : compat_cenv (VSet.union (addr_taken_stmt s₁)
        (addr_taken_stmt s₂)) cenv) :
      match_cont f cenv (.Kloop1 s₁ s₂ k) (.Kloop1 ts₁ ts₂ tk) m
        bound tbound
  | Kloop2 (cenv : compilenv) (s₁ s₂ : Clight.statement) (k : Clight.cont)
      (ts₁ ts₂ : Clight.statement) (tk : Clight.cont) (m : Mem)
      (bound tbound : Block) (hstmt₁ : simpl_stmt cenv s₁ = .ok ts₁)
      (hstmt₂ : simpl_stmt cenv s₂ = .ok ts₂)
      (hcont : match_cont f cenv k tk m bound tbound)
      (hcompat : compat_cenv (VSet.union (addr_taken_stmt s₁)
        (addr_taken_stmt s₂)) cenv) :
      match_cont f cenv (.Kloop2 s₁ s₂ k) (.Kloop2 ts₁ ts₂ tk) m
        bound tbound
  | Kswitch (cenv : compilenv) (k tk : Clight.cont) (m : Mem)
      (bound tbound : Block) (hcont : match_cont f cenv k tk m bound tbound) :
      match_cont f cenv (.Kswitch k) (.Kswitch tk) m bound tbound
  | Kcall (cenv : compilenv) (optid : Option Ident) (fn : Clight.function)
      (e : Clight.env) (le : Clight.temp_env) (k : Clight.cont)
      (tfn : Clight.function) (te : Clight.env) (tle : Clight.temp_env)
      (tk : Clight.cont) (m : Mem) (hi thi lo tlo bound tbound : Block)
      (x : Unit) (hfun : transf_function fn = .ok tfn)
      (henv : match_envs f (cenv_for fn) e le m lo hi te tle tlo thi)
      (hcont : match_cont f (cenv_for fn) k tk m lo tlo)
      (hcheck : check_opttemp (cenv_for fn) optid = .ok x)
      (hbound : Pos.le hi bound) (htbound : Pos.le thi tbound) :
      match_cont f cenv (.Kcall optid fn e le k)
        (.Kcall optid tfn te tle tk) m bound tbound

omit [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.match_cont_invariant`. -/
theorem match_cont_invariant {f' : Meminj} {m' : Mem} {f : Meminj}
    {cenv : compilenv} {k tk : Clight.cont} {m : Mem}
    {bound tbound : Block}
    (hmatch : match_cont prog f cenv k tk m bound tbound)
    (hload : ∀ b chunk v, f b = none → Pos.lt b bound →
      Mem.load chunk m b 0 = some v → Mem.load chunk m' b 0 = some v)
    (hincr : inject_incr f f')
    (hsource : ∀ b, Pos.lt b bound → f' b = f b)
    (htarget : ∀ b b' delta, f' b = some (b', delta) →
      Pos.lt b' tbound → f' b = f b) :
    match_cont prog f' cenv k tk m' bound tbound := by
  induction hmatch with
  | Kstop cenv m bound tbound hi hglobal hbound htbound =>
      cases hglobal with
      | intro hdomain himage hsymbols hfunctions hvarinfos =>
        apply match_cont.Kstop cenv m' bound tbound hi
        · apply match_globalenvs.intro
          · intro b hb
            exact hincr b b 0 (hdomain b hb)
          · intro b₁ b₂ delta hmap hb₂
            have hsame := htarget b₁ b₂ delta hmap
              (Pos.lt_le_trans hb₂ htbound)
            have hold : f b₁ = some (b₂, delta) := hsame ▸ hmap
            exact himage b₁ b₂ delta hold hb₂
          · exact hsymbols
          · exact hfunctions
          · exact hvarinfos
        · exact hbound
        · exact htbound
  | Kseq cenv s k ts tk m bound tbound hstmt hcont hcompat ih =>
      exact .Kseq cenv s k ts tk m' bound tbound hstmt
        (ih hload hsource htarget) hcompat
  | Kloop1 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound hstmt₁ hstmt₂ hcont
      hcompat ih =>
      exact .Kloop1 cenv s₁ s₂ k ts₁ ts₂ tk m' bound tbound hstmt₁
        hstmt₂ (ih hload hsource htarget) hcompat
  | Kloop2 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound hstmt₁ hstmt₂ hcont
      hcompat ih =>
      exact .Kloop2 cenv s₁ s₂ k ts₁ ts₂ tk m' bound tbound hstmt₁
        hstmt₂ (ih hload hsource htarget) hcompat
  | Kswitch cenv k tk m bound tbound hcont ih =>
      exact .Kswitch cenv k tk m' bound tbound
        (ih hload hsource htarget)
  | Kcall cenv optid fn e le k tfn te tle tk m hi thi lo tlo bound tbound x
      hfun henv hcont hcheck hbound htbound ih =>
      apply match_cont.Kcall cenv optid fn e le k tfn te tle tk m' hi thi lo
        tlo bound tbound x hfun
      · apply match_envs_invariant henv
        · intro b chunk v hunmapped hrange hmem
          exact hload b chunk v hunmapped
            (Pos.lt_le_trans hrange.2 hbound) hmem
        · exact hincr
        · intro b hrange
          exact hsource b (Pos.lt_le_trans hrange.2 hbound)
        · intro b b' delta hmap hrange
          exact htarget b b' delta hmap
            (Pos.lt_le_trans hrange.2 htbound)
      · apply ih
        · intro b chunk v hunmapped hb hmem
          exact hload b chunk v hunmapped
            (Pos.lt_le_trans hb (Pos.le_trans henv.me_incr hbound)) hmem
        · intro b hb
          exact hsource b
            (Pos.lt_le_trans hb (Pos.le_trans henv.me_incr hbound))
        · intro b b' delta hmap hb
          exact htarget b b' delta hmap
            (Pos.lt_le_trans hb (Pos.le_trans henv.me_tincr htbound))
      · exact hcheck
      · exact hbound
      · exact htbound

omit [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.match_cont_assign_loc`. -/
theorem match_cont_assign_loc {f : Meminj} {cenv : compilenv}
    {k tk : Clight.cont} {m : Mem} {bound tbound : Block}
    {ty : Ctypes.type} {loc : Block} {ofs : Ptrofs} {bf : bitfield}
    {v : Val} {m' : Mem}
    (hmatch : match_cont prog f cenv k tk m bound tbound)
    (hassign : Clight.assign_loc (ge prog).genv_cenv ty m loc ofs bf v m')
    (hbound : Pos.le bound loc) :
    match_cont prog f cenv k tk m' bound tbound := by
  apply match_cont_invariant prog hmatch
  · intro b chunk value _hunmapped hb hloadOld
    have hne : b ≠ loc := by
      intro heq
      subst b
      exact (Pos.lt_irrefl loc) (Pos.lt_le_trans hb hbound)
    cases hassign with
    | assign_loc_value _ chunk' m' hmode hstore =>
        rw [Mem.load_store_other chunk' m loc (POfs.unsigned ofs) v m'
          (Mem.storev_store chunk' loc ofs v m m' hstore)
          chunk b 0 (Or.inl hne), hloadOld]
    | assign_loc_copy bsrc osrc bytes m' hmode hsrc hdst hsep hload hstore =>
        rw [Mem.load_storebytes_other m loc (POfs.unsigned ofs) bytes m'
          hstore chunk b 0 (Or.inl hne), hloadOld]
    | assign_loc_bitfield sz sg pos width value' m' result hbitfield =>
        cases hbitfield with
        | store_bitfield_intro sz sg₁ attr sg pos width m addr c n m'
            hpos hwidth hfit hsg hload hstore =>
          rw [Mem.load_store_other (chunk_for_carrier sz) m loc
            (POfs.unsigned ofs) _ m'
            (Mem.storev_store (chunk_for_carrier sz) loc ofs _ m m' hstore)
            chunk b 0 (Or.inl hne), hloadOld]
  · exact inject_incr_refl f
  · intro b hb
    rfl
  · intro b b' delta hmap hb
    rfl

omit [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.match_cont_extcall`. -/
theorem match_cont_extcall {f : Meminj} {cenv : compilenv}
    {k tk : Clight.cont} {m : Mem} {bound tbound : Block} {tm : Mem}
    {f' : Meminj} {m' : Mem}
    (hmatch : match_cont prog f cenv k tk m bound tbound)
    (hunchanged : Mem.unchanged_on (loc_unmapped f) m m')
    (hincr : inject_incr f f') (hseparated : inject_separated f f' m tm)
    (hbound : Pos.le bound m.nextblock)
    (htbound : Pos.le tbound tm.nextblock) :
    match_cont prog f' cenv k tk m' bound tbound := by
  apply match_cont_invariant prog hmatch
  · intro b chunk value hunmapped hb hload
    apply Mem.load_unchanged_on hunchanged
    · intro i hlo hhi
      exact hunmapped
    · exact hload
  · exact hincr
  · intro b hb
    cases hold : f b with
    | some pair =>
        rcases pair with ⟨b', delta⟩
        exact hincr b b' delta hold
    | none =>
        cases hnew : f' b with
        | none => rfl
        | some pair =>
            rcases pair with ⟨b', delta⟩
            have hinvalid := (hseparated b b' delta hold hnew).1
            exact (hinvalid (Pos.lt_le_trans hb hbound)).elim
  · intro b b' delta hmap hb'
    cases hold : f b with
    | none =>
        have hinvalid := (hseparated b b' delta hold hmap).2
        exact (hinvalid (Pos.lt_le_trans hb' htbound)).elim
    | some pair =>
        rcases pair with ⟨tb, d⟩
        have hnew := hincr b tb d hold
        rw [hmap] at hnew
        cases Option.some.inj hnew
        exact hmap

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.free_list_nextblock`. -/
theorem free_list_nextblock {l : List (Block × Int × Int)} {m m' : Mem}
    (hfree : Mem.free_list m l = some m') : m'.nextblock = m.nextblock := by
  induction l generalizing m with
  | nil =>
      simp [Mem.free_list] at hfree
      subst m'
      rfl
  | cons head tail ih =>
      rcases head with ⟨b, lo, hi⟩
      simp only [Mem.free_list] at hfree
      cases hfirst : Mem.free m b lo hi with
      | none => simp [hfirst] at hfree
      | some m₁ =>
          simp only [hfirst] at hfree
          exact (ih hfree).trans (Mem.nextblock_free m b lo hi m₁ hfirst)

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.free_list_load`. -/
theorem free_list_load {chunk : MemoryChunk} {b' : Block}
    {l : List (Block × Int × Int)} {m m' : Mem}
    (hfree : Mem.free_list m l = some m')
    (hbelow : ∀ b lo hi, (b, lo, hi) ∈ l → Pos.lt b' b) :
    Mem.load chunk m' b' 0 = Mem.load chunk m b' 0 := by
  induction l generalizing m with
  | nil =>
      simp [Mem.free_list] at hfree
      subst m'
      rfl
  | cons head tail ih =>
      rcases head with ⟨b, lo, hi⟩
      simp only [Mem.free_list] at hfree
      cases hfirst : Mem.free m b lo hi with
      | none => simp [hfirst] at hfree
      | some m₁ =>
          simp only [hfirst] at hfree
          calc
            Mem.load chunk m' b' 0 = Mem.load chunk m₁ b' 0 :=
              ih hfree (fun b₀ lo₀ hi₀ hmem =>
                hbelow b₀ lo₀ hi₀ (List.mem_cons_of_mem _ hmem))
            _ = Mem.load chunk m b' 0 := by
              apply Mem.load_free m b lo hi m₁ hfirst chunk b' 0
              left
              intro heq
              subst b'
              exact (Pos.lt_irrefl b) (hbelow b lo hi (List.mem_cons_self))

omit [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.match_cont_incr_bounds`. -/
theorem match_cont_incr_bounds {f : Meminj} {cenv : compilenv}
    {k tk : Clight.cont} {m : Mem} {bound tbound bound' tbound' : Block}
    (hmatch : match_cont prog f cenv k tk m bound tbound)
    (hbound : Pos.le bound bound') (htbound : Pos.le tbound tbound') :
    match_cont prog f cenv k tk m bound' tbound' := by
  induction hmatch with
  | Kstop cenv m bound tbound hi hglobal hlo htlo =>
      exact .Kstop cenv m bound' tbound' hi hglobal
        (Pos.le_trans hlo hbound) (Pos.le_trans htlo htbound)
  | Kseq cenv s k ts tk m bound tbound hstmt hcont hcompat ih =>
      exact .Kseq cenv s k ts tk m bound' tbound' hstmt
        (ih hbound htbound) hcompat
  | Kloop1 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound hstmt₁ hstmt₂ hcont
      hcompat ih =>
      exact .Kloop1 cenv s₁ s₂ k ts₁ ts₂ tk m bound' tbound' hstmt₁
        hstmt₂ (ih hbound htbound) hcompat
  | Kloop2 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound hstmt₁ hstmt₂ hcont
      hcompat ih =>
      exact .Kloop2 cenv s₁ s₂ k ts₁ ts₂ tk m bound' tbound' hstmt₁
        hstmt₂ (ih hbound htbound) hcompat
  | Kswitch cenv k tk m bound tbound hcont ih =>
      exact .Kswitch cenv k tk m bound' tbound' (ih hbound htbound)
  | Kcall cenv optid fn e le k tfn te tle tk m hi thi lo tlo bound tbound x
      hfun henv hcont hcheck hhi hthi ih =>
      exact .Kcall cenv optid fn e le k tfn te tle tk m hi thi lo tlo bound'
        tbound' x hfun henv hcont hcheck (Pos.le_trans hhi hbound)
        (Pos.le_trans hthi htbound)

omit [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.match_cont_change_cenv`. -/
theorem match_cont_change_cenv {f : Meminj} {cenv cenv' : compilenv}
    {k tk : Clight.cont} {m : Mem} {bound tbound : Block}
    (hmatch : match_cont prog f cenv k tk m bound tbound)
    (hcall : Clight.is_call_cont k) :
    match_cont prog f cenv' k tk m bound tbound := by
  cases hmatch with
  | Kstop _ m bound tbound hi hglobal hbound htbound =>
      exact .Kstop cenv' m bound tbound hi hglobal hbound htbound
  | Kseq => simp [Clight.is_call_cont] at hcall
  | Kloop1 => simp [Clight.is_call_cont] at hcall
  | Kloop2 => simp [Clight.is_call_cont] at hcall
  | Kswitch => simp [Clight.is_call_cont] at hcall
  | Kcall _ optid fn e le k tfn te tle tk m hi thi lo tlo bound tbound x
      hfun henv hcont hcheck hbound htbound =>
      exact .Kcall cenv' optid fn e le k tfn te tle tk m hi thi lo tlo bound
        tbound x hfun henv hcont hcheck hbound htbound

omit [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.match_cont_is_call_cont`. -/
theorem match_cont_is_call_cont {f : Meminj} {cenv : compilenv}
    {k tk : Clight.cont} {m : Mem} {bound tbound : Block}
    (hmatch : match_cont prog f cenv k tk m bound tbound)
    (hcall : Clight.is_call_cont k) : Clight.is_call_cont tk := by
  cases hmatch with
  | Kstop => trivial
  | Kseq => simp [Clight.is_call_cont] at hcall
  | Kloop1 => simp [Clight.is_call_cont] at hcall
  | Kloop2 => simp [Clight.is_call_cont] at hcall
  | Kswitch => simp [Clight.is_call_cont] at hcall
  | Kcall => trivial

omit [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.match_cont_call_cont`. -/
theorem match_cont_call_cont {f : Meminj} {cenv cenv' : compilenv}
    {k tk : Clight.cont} {m : Mem} {bound tbound : Block}
    (hmatch : match_cont prog f cenv k tk m bound tbound) :
    match_cont prog f cenv' (Clight.call_cont k) (Clight.call_cont tk) m
      bound tbound := by
  induction hmatch with
  | Kstop cenv m bound tbound hi hglobal hbound htbound =>
      exact .Kstop cenv' m bound tbound hi hglobal hbound htbound
  | Kseq cenv s k ts tk m bound tbound hstmt hcont hcompat ih => exact ih
  | Kloop1 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound hstmt₁ hstmt₂ hcont
      hcompat ih => exact ih
  | Kloop2 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound hstmt₁ hstmt₂ hcont
      hcompat ih => exact ih
  | Kswitch cenv k tk m bound tbound hcont ih => exact ih
  | Kcall cenv optid fn e le k tfn te tle tk m hi thi lo tlo bound tbound x
      hfun henv hcont hcheck hbound htbound ih =>
      exact .Kcall cenv' optid fn e le k tfn te tle tk m hi thi lo tlo bound
        tbound x hfun henv hcont hcheck hbound htbound

omit [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.match_cont_globalenv`. -/
theorem match_cont_globalenv {f : Meminj} {cenv : compilenv}
    {k tk : Clight.cont} {m : Mem} {bound tbound : Block}
    (hmatch : match_cont prog f cenv k tk m bound tbound) :
    ∃ globalBound, match_globalenvs prog f globalBound := by
  induction hmatch with
  | Kstop cenv m bound tbound hi hglobal hbound htbound => exact ⟨hi, hglobal⟩
  | Kseq cenv s k ts tk m bound tbound hstmt hcont hcompat ih => exact ih
  | Kloop1 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound hstmt₁ hstmt₂ hcont
      hcompat ih => exact ih
  | Kloop2 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound hstmt₁ hstmt₂ hcont
      hcompat ih => exact ih
  | Kswitch cenv k tk m bound tbound hcont ih => exact ih
  | Kcall cenv optid fn e le k tfn te tle tk m hi thi lo tlo bound tbound x
      hfun henv hcont hcheck hbound htbound ih => exact ih

omit [ExternalCalls] in
/-- `SimplLocalsproof.match_cont_find_funct`. -/
theorem match_cont_find_funct {f : Meminj} {cenv : compilenv}
    {k tk : Clight.cont} {m : Mem} {bound tbound : Block}
    {vf : Val} {fd : Clight.fundef} {tvf : Val}
    (hcont : match_cont prog f cenv k tk m bound tbound)
    (hfind : Genv.find_funct (ge prog).genv_genv vf = some fd)
    (hinj : Val.inject f vf tvf) :
    ∃ tfd, Genv.find_funct (tge tprog).genv_genv tvf = some tfd ∧
      SimplLocals.transf_fundef fd = .ok tfd := by
  obtain ⟨globalBound, hglobal⟩ := match_cont_globalenv prog hcont
  obtain ⟨b, rfl⟩ := Genv.find_funct_inv hfind
  rw [Genv.find_funct_find_funct_ptr] at hfind
  have hmap : f b = some (b, 0) := by
    cases hglobal with
    | intro hdomain _ _ hfunctions _ =>
        exact hdomain b (hfunctions b fd hfind)
  cases hinj with
  | inject_ptr _ _ b' ofs' delta hmap' heq =>
      rw [hmap] at hmap'
      have hpair : (b, 0) = (b', delta) := Option.some.inj hmap'
      cases hpair
      rw [show POfs.repr 0 = POfs.zero by decide, POfs.add_zero] at heq
      subst ofs'
      obtain ⟨tfd, htfind, htrans⟩ :=
        function_ptr_translated prog tprog TRANSF hfind
      exact ⟨tfd, by
        simpa [Genv.find_funct, show POfs.repr 0 = POfs.zero by decide]
          using htfind, htrans⟩

omit [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.match_cont_free_env`. -/
theorem match_cont_free_env {f : Meminj} {cenv : compilenv}
    {e : Clight.env} {le : Clight.temp_env} {m : Mem} {lo hi : Block}
    {te : Clight.env} {tle : Clight.temp_env} {tm : Mem} {tlo thi : Block}
    {k tk : Clight.cont} {m' tm' : Mem}
    (henv : match_envs f cenv e le m lo hi te tle tlo thi)
    (hcont : match_cont prog f cenv k tk m lo tlo)
    (hbound : Pos.le hi m.nextblock) (htbound : Pos.le thi tm.nextblock)
    (hfree : Mem.free_list m (blocks_of_env (ge prog) e) = some m')
    (htfree : Mem.free_list tm (blocks_of_env (tge tprog) te) = some tm') :
    match_cont prog f cenv k tk m' m'.nextblock tm'.nextblock := by
  have hcont' : match_cont prog f cenv k tk m' lo tlo := by
    apply match_cont_invariant prog hcont
    · intro b chunk value hunmapped hb hload
      rw [← hload]
      apply free_list_load hfree
      intro b₁ lo₁ hi₁ hmem
      unfold blocks_of_env at hmem
      obtain ⟨entry, hentry, heq⟩ := List.mem_map.mp hmem
      rcases entry with ⟨id, b₂, ty⟩
      simp only [block_of_binding, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      have hget : PTree.get id e = some (b₂, ty) :=
        PTree.elements_complete e id (b₂, ty) hentry
      exact Pos.lt_le_trans hb (henv.me_range id b₂ ty hget).1
    · exact inject_incr_refl f
    · intro b hb
      rfl
    · intro b b' delta hmap hb
      rfl
  apply match_cont_incr_bounds prog hcont'
  · rw [free_list_nextblock hfree]
    exact Pos.le_trans henv.me_incr hbound
  · rw [free_list_nextblock htfree]
    exact Pos.le_trans henv.me_tincr htbound

omit [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.match_states`. -/
inductive match_states : Clight.state → Clight.state → Prop where
  | match_regular_states
      (f : Clight.function) (s : Clight.statement) (k : Clight.cont)
      (e : Clight.env) (le : Clight.temp_env) (m : Mem)
      (tf : Clight.function) (ts : Clight.statement) (tk : Clight.cont)
      (te : Clight.env) (tle : Clight.temp_env) (tm : Mem)
      (j : Meminj) (lo hi tlo thi : Block)
      (hfun : transf_function f = .ok tf)
      (hstmt : simpl_stmt (cenv_for f) s = .ok ts)
      (henv : match_envs j (cenv_for f) e le m lo hi te tle tlo thi)
      (hcont : match_cont prog j (cenv_for f) k tk m lo tlo)
      (hinj : Mem.inject j m tm)
      (hcompat : compat_cenv (addr_taken_stmt s) (cenv_for f))
      (hbound : Pos.le hi m.nextblock)
      (htbound : Pos.le thi tm.nextblock) :
      match_states (.State f s k e le m) (.State tf ts tk te tle tm)
  | match_call_state
      (fd : Clight.fundef) (vargs : List Val) (k : Clight.cont) (m : Mem)
      (tfd : Clight.fundef) (tvargs : List Val) (tk : Clight.cont) (tm : Mem)
      (j : Meminj) (targs : List Ctypes.type) (tres : Ctypes.type)
      (cconv : CallingConvention)
      (hfun : SimplLocals.transf_fundef fd = .ok tfd)
      (hcont : ∀ cenv, match_cont prog j cenv k tk m m.nextblock tm.nextblock)
      (hinj : Mem.inject j m tm)
      (hargs : Val.inject_list j vargs tvargs)
      (htype : Clight.type_of_fundef fd = .Tfunction targs tres cconv)
      (hcasted : val_casted_list vargs targs) :
      match_states (.Callstate fd vargs k m) (.Callstate tfd tvargs tk tm)
  | match_return_state
      (v : Val) (k : Clight.cont) (m : Mem)
      (tv : Val) (tk : Clight.cont) (tm : Mem) (j : Meminj)
      (hcont : ∀ cenv, match_cont prog j cenv k tk m m.nextblock tm.nextblock)
      (hinj : Mem.inject j m tm) (hresult : Val.inject j v tv) :
      match_states (.Returnstate v k m) (.Returnstate tv tk tm)

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.is_liftable_var_charact`. -/
theorem is_liftable_var_charact (cenv : compilenv) (a : Clight.expr) :
    match is_liftable_var cenv a with
    | some id => ∃ ty, a = .Evar id ty ∧ VSet.mem id cenv = true
    | none => match a with
      | .Evar id _ => VSet.mem id cenv = false
      | _ => True := by
  cases a <;> simp only [is_liftable_var]
  case Evar id ty =>
    cases hmem : VSet.mem id cenv <;> simp [hmem]
  all_goals trivial

omit [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.simpl_seq_of_labeled_statement`. -/
theorem simpl_seq_of_labeled_statement (cenv : compilenv)
    {ls tls : Clight.labeled_statements}
    (h : simpl_lblstmt cenv ls = .ok tls) :
    simpl_stmt cenv (Clight.seq_of_labeled_statement ls) =
      .ok (Clight.seq_of_labeled_statement tls) := by
  revert tls
  apply Clight.labeled_statements.rec
    (motive_1 := fun _ => True)
    (motive_2 := fun ls => ∀ tls,
      simpl_lblstmt cenv ls = .ok tls →
      simpl_stmt cenv (Clight.seq_of_labeled_statement ls) =
        .ok (Clight.seq_of_labeled_statement tls))
    (Sskip := True.intro)
    (Sassign := by intros; trivial)
    (Sset := by intros; trivial)
    (Scall := by intros; trivial)
    (Sbuiltin := by intros; trivial)
    (Ssequence := by intros; trivial)
    (Sifthenelse := by intros; trivial)
    (Sloop := by intros; trivial)
    (Sbreak := True.intro)
    (Scontinue := True.intro)
    (Sreturn := by intros; trivial)
    (Sswitch := by intros; trivial)
    (Slabel := by intros; trivial)
    (Sgoto := by intros; trivial)
  case LSnil =>
      intro tls h
      simp only [simpl_lblstmt, Res.ok.injEq] at h
      subst tls
      rfl
  case LScons =>
      intro key body tail ihbody ih tls h
      simp only [simpl_lblstmt, Res.bind_def, Res.bind] at h
      cases hbody : simpl_stmt cenv body with
      | error msg => simp [hbody] at h
      | ok tbody =>
          simp only [hbody] at h
          cases htail : simpl_lblstmt cenv tail with
          | error msg => simp [htail] at h
          | ok ttail =>
              simp only [htail, Res.ok.injEq] at h
              subst tls
              simp only [Clight.seq_of_labeled_statement, simpl_stmt,
                hbody, Res.bind_def, Res.bind]
              rw [ih ttail htail]

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.addr_taken_seq_of_labeled_statement`. -/
theorem addr_taken_seq_of_labeled_statement
    (ls : Clight.labeled_statements) :
    addr_taken_stmt (Clight.seq_of_labeled_statement ls) =
      addr_taken_lblstmt ls := by
  apply Clight.labeled_statements.rec
    (motive_1 := fun _ => True)
    (motive_2 := fun ls =>
      addr_taken_stmt (Clight.seq_of_labeled_statement ls) =
        addr_taken_lblstmt ls)
    (Sskip := True.intro)
    (Sassign := by intros; trivial)
    (Sset := by intros; trivial)
    (Scall := by intros; trivial)
    (Sbuiltin := by intros; trivial)
    (Ssequence := by intros; trivial)
    (Sifthenelse := by intros; trivial)
    (Sloop := by intros; trivial)
    (Sbreak := True.intro)
    (Scontinue := True.intro)
    (Sreturn := by intros; trivial)
    (Sswitch := by intros; trivial)
    (Slabel := by intros; trivial)
    (Sgoto := by intros; trivial)
  case LSnil => rfl
  case LScons =>
      intro key body tail ihbody ih
      simp only [Clight.seq_of_labeled_statement, addr_taken_stmt,
        addr_taken_lblstmt, ih]

omit [ExternalCalls] TRANSF in
private theorem simpl_select_switch_default (cenv : compilenv)
    {ls tls : Clight.labeled_statements}
    (h : simpl_lblstmt cenv ls = .ok tls) :
    simpl_lblstmt cenv (Clight.select_switch_default ls) =
      .ok (Clight.select_switch_default tls) := by
  revert tls
  apply Clight.labeled_statements.rec
    (motive_1 := fun _ => True)
    (motive_2 := fun ls => ∀ tls, simpl_lblstmt cenv ls = .ok tls →
      simpl_lblstmt cenv (Clight.select_switch_default ls) =
        .ok (Clight.select_switch_default tls))
    (Sskip := True.intro)
    (Sassign := by intros; trivial)
    (Sset := by intros; trivial)
    (Scall := by intros; trivial)
    (Sbuiltin := by intros; trivial)
    (Ssequence := by intros; trivial)
    (Sifthenelse := by intros; trivial)
    (Sloop := by intros; trivial)
    (Sbreak := True.intro)
    (Scontinue := True.intro)
    (Sreturn := by intros; trivial)
    (Sswitch := by intros; trivial)
    (Slabel := by intros; trivial)
    (Sgoto := by intros; trivial)
  case LSnil =>
    intro tls h
    simp only [simpl_lblstmt, Res.ok.injEq] at h
    subst tls
    rfl
  case LScons =>
    intro key body tail ihbody ih tls h
    simp only [simpl_lblstmt, Res.bind_def, Res.bind] at h
    cases hbody : simpl_stmt cenv body with
    | error msg => simp [hbody] at h
    | ok tbody =>
        simp only [hbody] at h
        cases htail : simpl_lblstmt cenv tail with
        | error msg => simp [htail] at h
        | ok ttail =>
            simp only [htail, Res.ok.injEq] at h
            subst tls
            cases key with
            | none =>
                simp [Clight.select_switch_default, simpl_lblstmt, hbody, htail]
            | some key =>
                simpa only [Clight.select_switch_default] using ih ttail htail

omit [ExternalCalls] TRANSF in
private theorem simpl_select_switch_case (cenv : compilenv) (n : Int)
    {ls tls : Clight.labeled_statements}
    (h : simpl_lblstmt cenv ls = .ok tls) :
    match Clight.select_switch_case n ls with
    | none => Clight.select_switch_case n tls = none
    | some ls' => ∃ tls', Clight.select_switch_case n tls = some tls' ∧
        simpl_lblstmt cenv ls' = .ok tls' := by
  revert tls
  apply Clight.labeled_statements.rec
    (motive_1 := fun _ => True)
    (motive_2 := fun ls => ∀ tls, simpl_lblstmt cenv ls = .ok tls →
      match Clight.select_switch_case n ls with
      | none => Clight.select_switch_case n tls = none
      | some ls' => ∃ tls', Clight.select_switch_case n tls = some tls' ∧
          simpl_lblstmt cenv ls' = .ok tls')
    (Sskip := True.intro)
    (Sassign := by intros; trivial)
    (Sset := by intros; trivial)
    (Scall := by intros; trivial)
    (Sbuiltin := by intros; trivial)
    (Ssequence := by intros; trivial)
    (Sifthenelse := by intros; trivial)
    (Sloop := by intros; trivial)
    (Sbreak := True.intro)
    (Scontinue := True.intro)
    (Sreturn := by intros; trivial)
    (Sswitch := by intros; trivial)
    (Slabel := by intros; trivial)
    (Sgoto := by intros; trivial)
  case LSnil =>
    intro tls h
    simp only [simpl_lblstmt, Res.ok.injEq] at h
    subst tls
    rfl
  case LScons =>
    intro key body tail ihbody ih tls h
    simp only [simpl_lblstmt, Res.bind_def, Res.bind] at h
    cases hbody : simpl_stmt cenv body with
    | error msg => simp [hbody] at h
    | ok tbody =>
        simp only [hbody] at h
        cases htail : simpl_lblstmt cenv tail with
        | error msg => simp [htail] at h
        | ok ttail =>
            simp only [htail, Res.ok.injEq] at h
            subst tls
            cases key with
            | none =>
                simpa only [Clight.select_switch_case] using ih ttail htail
            | some key =>
                by_cases heq : key = n
                · subst key
                  simp only [Clight.select_switch_case]
                  exact ⟨.LScons (some n) tbody ttail, rfl, by
                    simp [simpl_lblstmt, hbody, htail]⟩
                · simp only [Clight.select_switch_case, if_neg heq]
                  exact ih ttail htail

omit [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.simpl_select_switch`. -/
theorem simpl_select_switch (cenv : compilenv) (n : Int)
    {ls tls : Clight.labeled_statements}
    (h : simpl_lblstmt cenv ls = .ok tls) :
    simpl_lblstmt cenv (Clight.select_switch n ls) =
      .ok (Clight.select_switch n tls) := by
  have hcase := simpl_select_switch_case cenv n h
  cases hs : Clight.select_switch_case n ls with
  | none =>
      rw [hs] at hcase
      simp only [Clight.select_switch, hs, hcase]
      exact simpl_select_switch_default cenv h
  | some selected =>
      rw [hs] at hcase
      obtain ⟨tselected, htcase, hselected⟩ := hcase
      simp only [Clight.select_switch, hs, htcase]
      exact hselected

omit [CompilerOptions] [ExternalCalls] TRANSF in
private theorem compat_cenv_select_switch_default (cenv : compilenv)
    (ls : Clight.labeled_statements)
    (hcompat : compat_cenv (addr_taken_lblstmt ls) cenv) :
    compat_cenv (addr_taken_lblstmt (Clight.select_switch_default ls))
      cenv := by
  revert hcompat
  apply Clight.labeled_statements.rec
    (motive_1 := fun _ => True)
    (motive_2 := fun ls => compat_cenv (addr_taken_lblstmt ls) cenv →
      compat_cenv (addr_taken_lblstmt (Clight.select_switch_default ls)) cenv)
    (Sskip := True.intro)
    (Sassign := by intros; trivial)
    (Sset := by intros; trivial)
    (Scall := by intros; trivial)
    (Sbuiltin := by intros; trivial)
    (Ssequence := by intros; trivial)
    (Sifthenelse := by intros; trivial)
    (Sloop := by intros; trivial)
    (Sbreak := True.intro)
    (Scontinue := True.intro)
    (Sreturn := by intros; trivial)
    (Sswitch := by intros; trivial)
    (Slabel := by intros; trivial)
    (Sgoto := by intros; trivial)
  case LSnil =>
    intro h
    exact h
  case LScons =>
    intro key body tail ihbody ih h
    cases key with
    | none => exact h
    | some key => exact ih (compat_cenv_union_r h)

omit [CompilerOptions] [ExternalCalls] TRANSF in
private theorem compat_cenv_select_switch_case (cenv : compilenv) (n : Int)
    (ls : Clight.labeled_statements)
    {selected : Clight.labeled_statements}
    (hcompat : compat_cenv (addr_taken_lblstmt ls) cenv)
    (hselect : Clight.select_switch_case n ls = some selected) :
    compat_cenv (addr_taken_lblstmt selected) cenv := by
  revert selected
  revert hcompat
  apply Clight.labeled_statements.rec
    (motive_1 := fun _ => True)
    (motive_2 := fun ls => compat_cenv (addr_taken_lblstmt ls) cenv →
      ∀ selected, Clight.select_switch_case n ls = some selected →
        compat_cenv (addr_taken_lblstmt selected) cenv)
    (Sskip := True.intro)
    (Sassign := by intros; trivial)
    (Sset := by intros; trivial)
    (Scall := by intros; trivial)
    (Sbuiltin := by intros; trivial)
    (Ssequence := by intros; trivial)
    (Sifthenelse := by intros; trivial)
    (Sloop := by intros; trivial)
    (Sbreak := True.intro)
    (Scontinue := True.intro)
    (Sreturn := by intros; trivial)
    (Sswitch := by intros; trivial)
    (Slabel := by intros; trivial)
    (Sgoto := by intros; trivial)
  case LSnil =>
    intro hcompat selected hselect
    simp only [Clight.select_switch_case] at hselect
    contradiction
  case LScons =>
    intro key body tail ihbody ih hcompat selected hselect
    cases key with
    | none =>
        exact ih (compat_cenv_union_r hcompat) selected hselect
    | some key =>
        simp only [Clight.select_switch_case] at hselect
        by_cases heq : key = n
        · rw [if_pos heq] at hselect
          cases Option.some.inj hselect
          exact hcompat
        · rw [if_neg heq] at hselect
          exact ih (compat_cenv_union_r hcompat) selected hselect

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.compat_cenv_select_switch`. -/
theorem compat_cenv_select_switch (cenv : compilenv) (n : Int)
    (ls : Clight.labeled_statements)
    (hcompat : compat_cenv (addr_taken_lblstmt ls) cenv) :
    compat_cenv (addr_taken_lblstmt (Clight.select_switch n ls)) cenv := by
  cases hselect : Clight.select_switch_case n ls with
  | none =>
      simp only [Clight.select_switch, hselect]
      exact compat_cenv_select_switch_default cenv ls hcompat
  | some selected =>
      simp only [Clight.select_switch, hselect]
      exact compat_cenv_select_switch_case cenv n ls hcompat hselect

omit [ExternalCalls] TRANSF in
mutual

  private theorem simpl_find_label_core {f : Meminj} {cenv : compilenv}
      {m : Mem} {bound tbound : Block} (lbl : Ident)
      (s : Clight.statement) (k : Clight.cont)
      {ts : Clight.statement} {tk : Clight.cont}
      (hstmt : simpl_stmt cenv s = .ok ts)
      (hcont : match_cont prog f cenv k tk m bound tbound)
      (hcompat : compat_cenv (addr_taken_stmt s) cenv) :
      match Clight.find_label lbl s k with
      | none => Clight.find_label lbl ts tk = none
      | some (s', k') => ∃ ts' tk',
          Clight.find_label lbl ts tk = some (ts', tk') ∧
          compat_cenv (addr_taken_stmt s') cenv ∧
          simpl_stmt cenv s' = .ok ts' ∧
          match_cont prog f cenv k' tk' m bound tbound := by
    cases s with
    | Sskip =>
        simp only [simpl_stmt, Res.ok.injEq] at hstmt
        subst ts
        rfl
    | Sassign lhs rhs =>
        simp only [simpl_stmt] at hstmt
        cases hlift : is_liftable_var cenv lhs with
        | none =>
            simp only [hlift, Res.ok.injEq] at hstmt
            subst ts
            rfl
        | some id =>
            simp only [hlift, Res.ok.injEq] at hstmt
            subst ts
            cases hdebug : debug () <;>
              simp [Sset_debug, Sdebug_temp, hdebug, Clight.find_label]
    | Sset id rhs =>
        simp only [simpl_stmt, Res.bind_def, Res.bind] at hstmt
        cases hcheck : check_temp cenv id with
        | error msg => simp [hcheck] at hstmt
        | ok x =>
            simp only [hcheck, Res.ok.injEq] at hstmt
            subst ts
            rfl
    | Scall dst fn args =>
        simp only [simpl_stmt, Res.bind_def, Res.bind] at hstmt
        cases hcheck : check_opttemp cenv dst with
        | error msg => simp [hcheck] at hstmt
        | ok x =>
            simp only [hcheck, Res.ok.injEq] at hstmt
            subst ts
            rfl
    | Sbuiltin dst ef tyargs args =>
        simp only [simpl_stmt, Res.bind_def, Res.bind] at hstmt
        cases hcheck : check_opttemp cenv dst with
        | error msg => simp [hcheck] at hstmt
        | ok x =>
            simp only [hcheck, Res.ok.injEq] at hstmt
            subst ts
            rfl
    | Ssequence first second =>
        simp only [simpl_stmt, Res.bind_def, Res.bind] at hstmt
        cases hfirst : simpl_stmt cenv first with
        | error msg => simp [hfirst] at hstmt
        | ok tfirst =>
            simp only [hfirst] at hstmt
            cases hsecond : simpl_stmt cenv second with
            | error msg => simp [hsecond] at hstmt
            | ok tsecond =>
                simp only [hsecond, Res.ok.injEq] at hstmt
                subst ts
                have hfirstResult := simpl_find_label_core lbl first
                  (.Kseq second k) hfirst
                  (.Kseq cenv second k tsecond tk m bound tbound hsecond hcont
                    (compat_cenv_union_r hcompat))
                  (compat_cenv_union_l hcompat)
                cases hfind : Clight.find_label lbl first (.Kseq second k) with
                | none =>
                    rw [hfind] at hfirstResult
                    have hsecondResult := simpl_find_label_core lbl second k
                      hsecond hcont (compat_cenv_union_r hcompat)
                    simpa only [Clight.find_label, hfind, hfirstResult] using
                      hsecondResult
                | some result =>
                    rcases result with ⟨s', k'⟩
                    rw [hfind] at hfirstResult
                    obtain ⟨ts', tk', htfind, hcomp, htrans, hmcont⟩ :=
                      hfirstResult
                    simp only [Clight.find_label, hfind, htfind]
                    exact ⟨ts', tk', rfl, hcomp, htrans, hmcont⟩
    | Sifthenelse cond ifso ifnot =>
        simp only [simpl_stmt, Res.bind_def, Res.bind] at hstmt
        cases hifso : simpl_stmt cenv ifso with
        | error msg => simp [hifso] at hstmt
        | ok tifso =>
            simp only [hifso] at hstmt
            cases hifnot : simpl_stmt cenv ifnot with
            | error msg => simp [hifnot] at hstmt
            | ok tifnot =>
                simp only [hifnot, Res.ok.injEq] at hstmt
                subst ts
                have hifsoResult := simpl_find_label_core lbl ifso k hifso
                  hcont (compat_cenv_union_l (compat_cenv_union_r hcompat))
                cases hfind : Clight.find_label lbl ifso k with
                | none =>
                    rw [hfind] at hifsoResult
                    have hifnotResult := simpl_find_label_core lbl ifnot k hifnot
                      hcont (compat_cenv_union_r (compat_cenv_union_r hcompat))
                    simpa only [Clight.find_label, hfind, hifsoResult] using
                      hifnotResult
                | some result =>
                    rcases result with ⟨s', k'⟩
                    rw [hfind] at hifsoResult
                    obtain ⟨ts', tk', htfind, hcomp, htrans, hmcont⟩ :=
                      hifsoResult
                    simp only [Clight.find_label, hfind, htfind]
                    exact ⟨ts', tk', rfl, hcomp, htrans, hmcont⟩
    | Sloop body iter =>
        simp only [simpl_stmt, Res.bind_def, Res.bind] at hstmt
        cases hbody : simpl_stmt cenv body with
        | error msg => simp [hbody] at hstmt
        | ok tbody =>
            simp only [hbody] at hstmt
            cases hiter : simpl_stmt cenv iter with
            | error msg => simp [hiter] at hstmt
            | ok titer =>
                simp only [hiter, Res.ok.injEq] at hstmt
                subst ts
                have hbodyResult := simpl_find_label_core lbl body
                  (.Kloop1 body iter k) hbody
                  (.Kloop1 cenv body iter k tbody titer tk m bound tbound
                    hbody hiter hcont hcompat)
                  (compat_cenv_union_l hcompat)
                cases hfind : Clight.find_label lbl body (.Kloop1 body iter k) with
                | none =>
                    rw [hfind] at hbodyResult
                    have hiterResult := simpl_find_label_core lbl iter
                      (.Kloop2 body iter k) hiter
                      (.Kloop2 cenv body iter k tbody titer tk m bound tbound
                        hbody hiter hcont hcompat)
                      (compat_cenv_union_r hcompat)
                    simpa only [Clight.find_label, hfind, hbodyResult] using
                      hiterResult
                | some result =>
                    rcases result with ⟨s', k'⟩
                    rw [hfind] at hbodyResult
                    obtain ⟨ts', tk', htfind, hcomp, htrans, hmcont⟩ :=
                      hbodyResult
                    simp only [Clight.find_label, hfind, htfind]
                    exact ⟨ts', tk', rfl, hcomp, htrans, hmcont⟩
    | Sbreak =>
        simp only [simpl_stmt, Res.ok.injEq] at hstmt
        subst ts
        rfl
    | Scontinue =>
        simp only [simpl_stmt, Res.ok.injEq] at hstmt
        subst ts
        rfl
    | Sreturn result =>
        simp only [simpl_stmt, Res.ok.injEq] at hstmt
        subst ts
        rfl
    | Sswitch arg cases =>
        simp only [simpl_stmt, Res.bind_def, Res.bind] at hstmt
        cases hcases : simpl_lblstmt cenv cases with
        | error msg => simp [hcases] at hstmt
        | ok tcases =>
            simp only [hcases, Res.ok.injEq] at hstmt
            subst ts
            simpa only [Clight.find_label] using
              simpl_find_label_ls_core lbl cases (.Kswitch k) hcases
                (.Kswitch cenv k tk m bound tbound hcont)
                (compat_cenv_union_r hcompat)
    | Slabel label body =>
        simp only [simpl_stmt, Res.bind_def, Res.bind] at hstmt
        cases hbody : simpl_stmt cenv body with
        | error msg => simp [hbody] at hstmt
        | ok tbody =>
            simp only [hbody, Res.ok.injEq] at hstmt
            subst ts
            by_cases heq : lbl = label
            · subst label
              simp only [Clight.find_label]
              exact ⟨tbody, tk, rfl, hcompat, hbody, hcont⟩
            · simpa only [Clight.find_label, if_neg heq] using
                simpl_find_label_core lbl body k hbody hcont hcompat
    | Sgoto label =>
        simp only [simpl_stmt, Res.ok.injEq] at hstmt
        subst ts
        rfl

  private theorem simpl_find_label_ls_core {f : Meminj} {cenv : compilenv}
      {m : Mem} {bound tbound : Block} (lbl : Ident)
      (ls : Clight.labeled_statements) (k : Clight.cont)
      {tls : Clight.labeled_statements} {tk : Clight.cont}
      (hstmt : simpl_lblstmt cenv ls = .ok tls)
      (hcont : match_cont prog f cenv k tk m bound tbound)
      (hcompat : compat_cenv (addr_taken_lblstmt ls) cenv) :
      match Clight.find_label_ls lbl ls k with
      | none => Clight.find_label_ls lbl tls tk = none
      | some (s', k') => ∃ ts' tk',
          Clight.find_label_ls lbl tls tk = some (ts', tk') ∧
          compat_cenv (addr_taken_stmt s') cenv ∧
          simpl_stmt cenv s' = .ok ts' ∧
          match_cont prog f cenv k' tk' m bound tbound := by
    cases ls with
    | LSnil =>
        simp only [simpl_lblstmt, Res.ok.injEq] at hstmt
        subst tls
        rfl
    | LScons key body tail =>
        simp only [simpl_lblstmt, Res.bind_def, Res.bind] at hstmt
        cases hbody : simpl_stmt cenv body with
        | error msg => simp [hbody] at hstmt
        | ok tbody =>
            simp only [hbody] at hstmt
            cases htail : simpl_lblstmt cenv tail with
            | error msg => simp [htail] at hstmt
            | ok ttail =>
                simp only [htail, Res.ok.injEq] at hstmt
                subst tls
                have hbodyResult := simpl_find_label_core lbl body
                  (.Kseq (Clight.seq_of_labeled_statement tail) k) hbody
                  (.Kseq cenv (Clight.seq_of_labeled_statement tail) k
                    (Clight.seq_of_labeled_statement ttail) tk m bound tbound
                    (SimplLocalsproof.simpl_seq_of_labeled_statement cenv htail)
                    hcont
                    (by simpa only [SimplLocalsproof.addr_taken_seq_of_labeled_statement]
                      using compat_cenv_union_r hcompat))
                  (compat_cenv_union_l hcompat)
                cases hfind : Clight.find_label lbl body
                    (.Kseq (Clight.seq_of_labeled_statement tail) k) with
                | none =>
                    rw [hfind] at hbodyResult
                    have htailResult := simpl_find_label_ls_core lbl tail k htail
                      hcont (compat_cenv_union_r hcompat)
                    simpa only [Clight.find_label_ls, hfind, hbodyResult] using
                      htailResult
                | some result =>
                    rcases result with ⟨s', k'⟩
                    rw [hfind] at hbodyResult
                    obtain ⟨ts', tk', htfind, hcomp, htrans, hmcont⟩ :=
                      hbodyResult
                    simp only [Clight.find_label_ls, hfind, htfind]
                    exact ⟨ts', tk', rfl, hcomp, htrans, hmcont⟩

end

omit [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.simpl_find_label`. -/
theorem simpl_find_label {f : Meminj} {cenv : compilenv} {m : Mem}
    {bound tbound : Block} (lbl : Ident) {s : Clight.statement}
    {k : Clight.cont} {ts : Clight.statement} {tk : Clight.cont}
    (hstmt : simpl_stmt cenv s = .ok ts)
    (hcont : match_cont prog f cenv k tk m bound tbound)
    (hcompat : compat_cenv (addr_taken_stmt s) cenv) :
    match Clight.find_label lbl s k with
    | none => Clight.find_label lbl ts tk = none
    | some (s', k') => ∃ ts' tk',
        Clight.find_label lbl ts tk = some (ts', tk') ∧
        compat_cenv (addr_taken_stmt s') cenv ∧
        simpl_stmt cenv s' = .ok ts' ∧
        match_cont prog f cenv k' tk' m bound tbound :=
  simpl_find_label_core prog lbl s k hstmt hcont hcompat

omit [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.simpl_find_label_ls`. -/
theorem simpl_find_label_ls {f : Meminj} {cenv : compilenv} {m : Mem}
    {bound tbound : Block} (lbl : Ident)
    {ls : Clight.labeled_statements} {k : Clight.cont}
    {tls : Clight.labeled_statements} {tk : Clight.cont}
    (hstmt : simpl_lblstmt cenv ls = .ok tls)
    (hcont : match_cont prog f cenv k tk m bound tbound)
    (hcompat : compat_cenv (addr_taken_lblstmt ls) cenv) :
    match Clight.find_label_ls lbl ls k with
    | none => Clight.find_label_ls lbl tls tk = none
    | some (s', k') => ∃ ts' tk',
        Clight.find_label_ls lbl tls tk = some (ts', tk') ∧
        compat_cenv (addr_taken_stmt s') cenv ∧
        simpl_stmt cenv s' = .ok ts' ∧
        match_cont prog f cenv k' tk' m bound tbound :=
  simpl_find_label_ls_core prog lbl ls k hstmt hcont hcompat

omit [CompilerOptions] [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.find_label_store_params`. -/
theorem find_label_store_params (cenv : compilenv) (lbl : Ident)
    (s : Clight.statement) (k : Clight.cont)
    (params : List (Ident × Ctypes.type)) :
    Clight.find_label lbl (store_params cenv params s) k =
      Clight.find_label lbl s k := by
  induction params with
  | nil => rfl
  | cons head tail ih =>
      rcases head with ⟨id, ty⟩
      simp only [store_params]
      cases hlift : VSet.mem id cenv
      · simp only [Bool.false_eq_true, if_false, Clight.find_label, ih]
      · simp only [if_true]
        cases hnorm : parameter_needs_normalization (argtype_of_type ty)
        · simp only [Bool.false_eq_true, if_false, ih]
        · simp only [if_true, Clight.find_label, ih]

omit [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.find_label_add_debug_vars`. -/
theorem find_label_add_debug_vars (lbl : Ident) (s : Clight.statement)
    (k : Clight.cont) (vars : List (Ident × Ctypes.type)) :
    Clight.find_label lbl (add_debug_vars vars s) k =
      Clight.find_label lbl s k := by
  unfold add_debug_vars
  cases hdebug : debug ()
  · rfl
  · simp only [if_true]
    induction vars with
    | nil => rfl
    | cons head tail ih =>
        rcases head with ⟨id, ty⟩
        simp only [List.foldr, add_debug_var, Clight.find_label, Sdebug_var, ih]

omit [ExternalCalls] TRANSF in
/-- `SimplLocalsproof.find_label_add_debug_params`. -/
theorem find_label_add_debug_params (lbl : Ident) (s : Clight.statement)
    (k : Clight.cont) (params : List (Ident × Ctypes.type)) :
    Clight.find_label lbl (add_debug_params params s) k =
      Clight.find_label lbl s k := by
  unfold add_debug_params
  cases hdebug : debug ()
  · rfl
  · simp only [if_true]
    induction params with
    | nil => rfl
    | cons head tail ih =>
        rcases head with ⟨id, ty⟩
        simp only [List.foldr, add_debug_param, Clight.find_label, Sdebug_temp, ih]

/-- `SimplLocalsproof.store_params_correct`. -/
theorem store_params_correct {j : Meminj} {fn : Clight.function}
    {k : Clight.cont} {cenv : compilenv} {le : Clight.temp_env}
    {lo hi : Block} {te : Clight.env} {tlo thi : Block}
    {e : Clight.env} {m : Mem} {params : List (Ident × Ctypes.type)}
    {args : List Val} {m' : Mem}
    (hbind : bind_parameters (ge prog) e m params args m')
    (s : Clight.statement) {tm : Mem} {tle₁ tle₂ : Clight.temp_env}
    {targs : List Val}
    (hnr : ListNorepet (var_names params))
    (hcast : ListForall2 val_casted args (params.map Prod.snd))
    (hargs : Val.inject_list j args targs)
    (henv : match_envs j cenv e le m lo hi te tle₁ tlo thi)
    (hinj : Mem.inject j m tm)
    (htle : ∀ id, id ∉ var_names params →
      PTree.get id tle₂ = PTree.get id tle₁)
    (hle : ∀ id, id ∈ var_names params → PTree.get id le = none) :
    ∃ tle tm',
      Smallstep.Star Clight.step2 (tge tprog)
        (.State fn (store_params cenv params s) k te tle tm) E0
        (.State fn s k te tle tm') ∧
      bind_parameter_temps params targs tle₂ = some tle ∧
      Mem.inject j m' tm' ∧
      match_envs j cenv e le m' lo hi te tle tlo thi ∧
      tm'.nextblock = tm.nextblock := by
  induction hbind generalizing tm tle₁ tle₂ targs s with
  | bind_parameters_nil m =>
      cases hargs
      refine ⟨tle₂, tm, .refl _, rfl, hinj, ?_, rfl⟩
      apply match_envs_temps_exten henv
      intro id
      exact htle id (by simp [var_names])
  | bind_parameters_cons m id ty params v args b m₁ m₂ hget hassign
      htail ih =>
      cases hnr with
      | cons hnot hnrTail =>
        cases hcast with
        | cons hcastHead hcastTail =>
          cases hargs with
          | inject_list_cons hargHead hargTail =>
            rename_i tv targs
            have hvar := henv.me_vars id
            cases hlift : VSet.mem id cenv
            · cases hvar with
              | lifted b₀ ty₀ chunk sv stv henvId htenvId hlifted hmap
                  hmode hload htleId hval =>
                  rw [hget] at henvId
                  cases Option.some.inj henvId
                  rw [hlift] at hlifted
                  contradiction
              | not_lifted b₀ ty₀ tb henvId htenvId hnotLifted hmap =>
                  rw [hget] at henvId
                  cases Option.some.inj henvId
                  obtain ⟨tm₁, htassign, hinj₁, hloadPreserved⟩ :=
                    assign_loc_inject prog tprog TRANSF hassign
                      (.inject_ptr b POfs.zero tb POfs.zero 0 hmap (by
                        rw [show POfs.repr 0 = POfs.zero by decide,
                          POfs.add_zero])) hargHead hinj
                  have henv₁ : match_envs j cenv e le m₁ lo hi te
                      (PTree.set id tv tle₁) tlo thi := by
                    apply match_envs_change_temp
                    · apply match_envs_invariant henv
                      · intro block chunk value hunmapped hrange hload
                        exact hloadPreserved block chunk value hunmapped hload
                      · exact inject_incr_refl j
                      · intro block hrange
                        rfl
                      · intro block target delta hmap' hrange
                        rfl
                    · exact hle id (by simp [var_names])
                    · exact hlift
                  obtain ⟨tle, tm', hsteps, htbind, hinj', henv', hnext⟩ :=
                    ih s (tm := tm₁) (tle₁ := PTree.set id tv tle₁)
                      (tle₂ := PTree.set id tv tle₂) (targs := targs)
                      hnrTail hcastTail hargTail henv₁ hinj₁
                      (fun id₀ hnotTail => by
                        by_cases heq : id₀ = id
                        · subst id₀
                          simp only [PTree.gss]
                        · rw [PTree.gso id₀ id tv tle₂ heq,
                            PTree.gso id₀ id tv tle₁ heq]
                          apply htle id₀
                          simpa [var_names, heq] using hnotTail)
                      (fun id₀ hmemTail => hle id₀ (by
                        change id₀ ∈ id :: var_names params
                        exact List.mem_cons_of_mem id hmemTail))
                  have hgetFinal : PTree.get id tle = some tv := by
                    calc
                      PTree.get id tle = PTree.get id (PTree.set id tv tle₂) :=
                        bind_parameter_temps_inv htbind hnot
                      _ = some tv := PTree.gss id tv tle₂
                  have hprefix : Smallstep.Star Clight.step2 (tge tprog)
                      (.State fn
                        (.Ssequence
                          (.Sassign (.Evar id ty) (.Etempvar id ty))
                          (store_params cenv params s))
                        k te tle tm) E0
                      (.State fn (store_params cenv params s) k te tle tm₁) :=
                    Smallstep.star_three Clight.step2
                      (.step_seq fn
                        (.Sassign (.Evar id ty) (.Etempvar id ty))
                        (store_params cenv params s) k te tle tm)
                      (.step_assign fn (.Evar id ty) (.Etempvar id ty)
                        (.Kseq (store_params cenv params s) k) te tle tm tb
                        POfs.zero .Full tv tv tm₁
                        (.eval_Evar_local id tb ty htenvId)
                        (.eval_Etempvar id ty tv hgetFinal)
                        (cast_val_casted tv ty tm
                          (val_casted_inject hargHead hcastHead))
                        htassign)
                      (.step_skip_seq fn (store_params cenv params s) k te tle
                        tm₁)
                      rfl
                  refine ⟨tle, tm', ?_, htbind, hinj', henv', ?_⟩
                  · simpa [store_params, hlift] using
                      Smallstep.star_trans Clight.step2 hprefix hsteps rfl
                  · rw [hnext, assign_loc_nextblock htassign]
              | not_local henvId htenvId hnotLifted =>
                  rw [hget] at henvId
                  contradiction
            · have henv₁ := match_envs_assign_lifted prog henv hget hcastHead
                hargHead hassign hlift
              have hinj₁ : Mem.inject j m₁ tm := by
                cases hvar with
                | lifted b₀ ty₀ chunk sv stv henvId htenvId hlifted hmap
                    hmode hload htleId hval =>
                    rw [hget] at henvId
                    cases Option.some.inj henvId
                    cases hassign with
                    | assign_loc_value _ chunk' m₁ hmode' hstore =>
                        rw [hmode] at hmode'
                        cases hmode'
                        exact Mem.store_unmapped_inject hinj
                          (Mem.storev_store chunk b POfs.zero v m m₁ hstore) hmap
                    | assign_loc_copy =>
                        rename_i _ _ _ _ hmodeCopy _ _ _ _ _
                        rw [hmode] at hmodeCopy
                        contradiction
                | not_lifted b₀ ty₀ tb henvId htenvId hnotLifted hmap =>
                    rw [hlift] at hnotLifted
                    contradiction
                | not_local henvId htenvId hnotLifted =>
                    rw [hget] at henvId
                    contradiction
              obtain ⟨tle, tm', hsteps, htbind, hinj', henv', hnext⟩ :=
                ih s (tm := tm) (tle₁ := PTree.set id tv tle₁)
                  (tle₂ := PTree.set id tv tle₂) (targs := targs)
                  hnrTail hcastTail hargTail henv₁ hinj₁
                  (fun id₀ hnotTail => by
                    by_cases heq : id₀ = id
                    · subst id₀
                      simp only [PTree.gss]
                    · rw [PTree.gso id₀ id tv tle₂ heq,
                        PTree.gso id₀ id tv tle₁ heq]
                      apply htle id₀
                      simpa [var_names, heq] using hnotTail)
                  (fun id₀ hmemTail => hle id₀ (by
                    change id₀ ∈ id :: var_names params
                    exact List.mem_cons_of_mem id hmemTail))
              cases hnorm : parameter_needs_normalization (argtype_of_type ty)
              · refine ⟨tle, tm', ?_, htbind, hinj', henv', hnext⟩
                simpa [store_params, hlift, hnorm] using hsteps
              · have hgetFinal : PTree.get id tle = some tv := by
                  calc
                    PTree.get id tle = PTree.get id (PTree.set id tv tle₂) :=
                      bind_parameter_temps_inv htbind hnot
                    _ = some tv := PTree.gss id tv tle₂
                have hset : Clight.step2 (tge tprog)
                    (.State fn
                      (.Sset id (make_cast (.Etempvar id ty) ty))
                      (.Kseq (store_params cenv params s) k) te tle tm) E0
                    (.State fn .Sskip
                      (.Kseq (store_params cenv params s) k) te tle tm) := by
                  have hcastTv := val_casted_inject hargHead hcastHead
                  have hstep : Clight.step2 (tge tprog)
                      (.State fn
                        (.Sset id (make_cast (.Etempvar id ty) ty))
                        (.Kseq (store_params cenv params s) k) te tle tm) E0
                      (.State fn .Sskip
                        (.Kseq (store_params cenv params s) k) te
                        (PTree.set id tv tle) tm) :=
                    .step_set fn id (make_cast (.Etempvar id ty) ty)
                      (.Kseq (store_params cenv params s) k) te tle tm tv
                      (make_cast_correct (tprog := tprog)
                        (.eval_Etempvar id ty tv hgetFinal)
                        (cast_val_casted tv ty tm hcastTv))
                  simpa [PTree.gsident id tle tv hgetFinal] using hstep
                have hprefix : Smallstep.Star Clight.step2 (tge tprog)
                    (.State fn
                      (.Ssequence (.Sset id (make_cast (.Etempvar id ty) ty))
                        (store_params cenv params s))
                      k te tle tm) E0
                    (.State fn (store_params cenv params s) k te tle tm) :=
                  Smallstep.star_three Clight.step2
                    (.step_seq fn (.Sset id (make_cast (.Etempvar id ty) ty))
                      (store_params cenv params s) k te tle tm)
                    hset
                    (.step_skip_seq fn (store_params cenv params s) k te tle tm)
                    rfl
                refine ⟨tle, tm', ?_, htbind, hinj', henv', hnext⟩
                simpa [store_params, hlift, hnorm] using
                  Smallstep.star_trans Clight.step2 hprefix hsteps rfl

private def simulation_result (source₂ : Clight.state) (trace : Trace)
    (target₁ : Clight.state) : Prop :=
  ∃ target₂, Smallstep.Plus Clight.step2 (tge tprog) target₁ trace target₂ ∧
    match_states prog source₂ target₂

omit TRANSF in
private theorem simulate_seq (f : Clight.function) (s₁ s₂ : Clight.statement)
    (k : Clight.cont) (e : Clight.env) (le : Clight.temp_env) (m : Mem)
    {target : Clight.state}
    (hmatch : match_states prog (.State f (.Ssequence s₁ s₂) k e le m)
      target) :
    simulation_result prog tprog (.State f s₁ (.Kseq s₂ k) e le m) E0 target := by
  cases hmatch with
  | match_regular_states f source k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun hstmt henv hcont hinj hcompat hbound htbound =>
      simp only [simpl_stmt, Res.bind_def, Res.bind] at hstmt
      cases hs₁ : simpl_stmt (cenv_for f) s₁ with
      | error msg => simp [hs₁] at hstmt
      | ok ts₁ =>
          simp only [hs₁] at hstmt
          cases hs₂ : simpl_stmt (cenv_for f) s₂ with
          | error msg => simp [hs₂] at hstmt
          | ok ts₂ =>
              simp only [hs₂, Res.ok.injEq] at hstmt
              subst ts
              refine ⟨.State tf ts₁ (.Kseq ts₂ tk) te tle tm,
                Smallstep.plus_one Clight.step2 (.step_seq tf ts₁ ts₂ tk te tle tm),
                ?_⟩
              exact .match_regular_states f s₁ (.Kseq s₂ k) e le m tf ts₁
                (.Kseq ts₂ tk) te tle tm j lo hi tlo thi hfun hs₁ henv
                (.Kseq (cenv_for f) s₂ k ts₂ tk m lo tlo hs₂ hcont
                  (compat_cenv_union_r hcompat))
                hinj (compat_cenv_union_l hcompat) hbound htbound

omit TRANSF in
private theorem simulate_skip_seq (f : Clight.function) (s : Clight.statement)
    (k : Clight.cont) (e : Clight.env) (le : Clight.temp_env) (m : Mem)
    {target : Clight.state}
    (hmatch : match_states prog (.State f .Sskip (.Kseq s k) e le m) target) :
    simulation_result prog tprog (.State f s k e le m) E0 target := by
  cases hmatch with
  | match_regular_states f source sourceK e le m tf ts targetK te tle tm j lo hi
      tlo thi hfun hstmt henv hcont hinj hcompat hbound htbound =>
      simp only [simpl_stmt, Res.ok.injEq] at hstmt
      subst ts
      cases hcont with
      | Kseq cenv s k ts tk m bound tbound htrans hcont hcompatStmt =>
          refine ⟨.State tf ts tk te tle tm,
            Smallstep.plus_one Clight.step2 (.step_skip_seq tf ts tk te tle tm),
            ?_⟩
          exact .match_regular_states f s k e le m tf ts tk te tle tm j lo hi
            tlo thi hfun htrans henv hcont hinj hcompatStmt hbound htbound

omit TRANSF in
private theorem simulate_continue_seq (f : Clight.function)
    (s : Clight.statement) (k : Clight.cont) (e : Clight.env)
    (le : Clight.temp_env) (m : Mem) {target : Clight.state}
    (hmatch : match_states prog (.State f .Scontinue (.Kseq s k) e le m)
      target) :
    simulation_result prog tprog (.State f .Scontinue k e le m) E0 target := by
  cases hmatch with
  | match_regular_states f source sourceK e le m tf ts targetK te tle tm j lo hi
      tlo thi hfun hstmt henv hcont hinj hcompat hbound htbound =>
      simp only [simpl_stmt, Res.ok.injEq] at hstmt
      subst ts
      cases hcont with
      | Kseq cenv s k ts tk m bound tbound htrans hcont hcompatStmt =>
          refine ⟨.State tf .Scontinue tk te tle tm,
            Smallstep.plus_one Clight.step2
              (.step_continue_seq tf ts tk te tle tm), ?_⟩
          exact .match_regular_states f .Scontinue k e le m tf .Scontinue tk
            te tle tm j lo hi tlo thi hfun rfl henv hcont hinj
            (compat_cenv_empty (cenv_for f)) hbound htbound

omit TRANSF in
private theorem simulate_break_seq (f : Clight.function)
    (s : Clight.statement) (k : Clight.cont) (e : Clight.env)
    (le : Clight.temp_env) (m : Mem) {target : Clight.state}
    (hmatch : match_states prog (.State f .Sbreak (.Kseq s k) e le m) target) :
    simulation_result prog tprog (.State f .Sbreak k e le m) E0 target := by
  cases hmatch with
  | match_regular_states f source sourceK e le m tf ts targetK te tle tm j lo hi
      tlo thi hfun hstmt henv hcont hinj hcompat hbound htbound =>
      simp only [simpl_stmt, Res.ok.injEq] at hstmt
      subst ts
      cases hcont with
      | Kseq cenv s k ts tk m bound tbound htrans hcont hcompatStmt =>
          refine ⟨.State tf .Sbreak tk te tle tm,
            Smallstep.plus_one Clight.step2 (.step_break_seq tf ts tk te tle tm),
            ?_⟩
          exact .match_regular_states f .Sbreak k e le m tf .Sbreak tk te tle tm
            j lo hi tlo thi hfun rfl henv hcont hinj
            (compat_cenv_empty (cenv_for f)) hbound htbound

omit TRANSF in
private theorem simulate_loop (f : Clight.function) (s₁ s₂ : Clight.statement)
    (k : Clight.cont) (e : Clight.env) (le : Clight.temp_env) (m : Mem)
    {target : Clight.state}
    (hmatch : match_states prog (.State f (.Sloop s₁ s₂) k e le m) target) :
    simulation_result prog tprog (.State f s₁ (.Kloop1 s₁ s₂ k) e le m) E0 target := by
  cases hmatch with
  | match_regular_states f source k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun hstmt henv hcont hinj hcompat hbound htbound =>
      simp only [simpl_stmt, Res.bind_def, Res.bind] at hstmt
      cases hs₁ : simpl_stmt (cenv_for f) s₁ with
      | error msg => simp [hs₁] at hstmt
      | ok ts₁ =>
          simp only [hs₁] at hstmt
          cases hs₂ : simpl_stmt (cenv_for f) s₂ with
          | error msg => simp [hs₂] at hstmt
          | ok ts₂ =>
              simp only [hs₂, Res.ok.injEq] at hstmt
              subst ts
              refine ⟨.State tf ts₁ (.Kloop1 ts₁ ts₂ tk) te tle tm,
                Smallstep.plus_one Clight.step2 (.step_loop tf ts₁ ts₂ tk te tle tm),
                ?_⟩
              exact .match_regular_states f s₁ (.Kloop1 s₁ s₂ k) e le m tf ts₁
                (.Kloop1 ts₁ ts₂ tk) te tle tm j lo hi tlo thi hfun hs₁ henv
                (.Kloop1 (cenv_for f) s₁ s₂ k ts₁ ts₂ tk m lo tlo hs₁ hs₂
                  hcont hcompat)
                hinj (compat_cenv_union_l hcompat) hbound htbound

omit TRANSF in
private theorem simulate_skip_or_continue_loop1 (f : Clight.function)
    (s₁ s₂ x : Clight.statement) (k : Clight.cont) (e : Clight.env)
    (le : Clight.temp_env) (m : Mem)
    (hx : x = .Sskip ∨ x = .Scontinue) {target : Clight.state}
    (hmatch : match_states prog (.State f x (.Kloop1 s₁ s₂ k) e le m) target) :
    simulation_result prog tprog (.State f s₂ (.Kloop2 s₁ s₂ k) e le m) E0
      target := by
  cases hmatch with
  | match_regular_states f source sourceK e le m tf ts targetK te tle tm j lo hi
      tlo thi hfun hstmt henv hcont hinj hcompat hbound htbound =>
      cases hcont with
      | Kloop1 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound hs₁ hs₂ hcont hcompatLoop =>
          rcases hx with rfl | rfl <;>
            simp only [simpl_stmt, Res.ok.injEq] at hstmt <;> subst ts
          all_goals
            refine ⟨.State tf ts₂ (.Kloop2 ts₁ ts₂ tk) te tle tm,
              Smallstep.plus_one Clight.step2
                (.step_skip_or_continue_loop1 tf ts₁ ts₂ tk te tle tm _ ?_), ?_⟩
          · exact Or.inl rfl
          · exact .match_regular_states f s₂ (.Kloop2 s₁ s₂ k) e le m tf ts₂
              (.Kloop2 ts₁ ts₂ tk) te tle tm j lo hi tlo thi hfun hs₂ henv
              (.Kloop2 (cenv_for f) s₁ s₂ k ts₁ ts₂ tk m lo tlo hs₁ hs₂
                hcont hcompatLoop)
              hinj (compat_cenv_union_r hcompatLoop) hbound htbound
          · exact Or.inr rfl
          · exact .match_regular_states f s₂ (.Kloop2 s₁ s₂ k) e le m tf ts₂
              (.Kloop2 ts₁ ts₂ tk) te tle tm j lo hi tlo thi hfun hs₂ henv
              (.Kloop2 (cenv_for f) s₁ s₂ k ts₁ ts₂ tk m lo tlo hs₁ hs₂
                hcont hcompatLoop)
              hinj (compat_cenv_union_r hcompatLoop) hbound htbound

omit TRANSF in
private theorem simulate_break_loop1 (f : Clight.function)
    (s₁ s₂ : Clight.statement) (k : Clight.cont) (e : Clight.env)
    (le : Clight.temp_env) (m : Mem) {target : Clight.state}
    (hmatch : match_states prog (.State f .Sbreak (.Kloop1 s₁ s₂ k) e le m)
      target) :
    simulation_result prog tprog (.State f .Sskip k e le m) E0 target := by
  cases hmatch with
  | match_regular_states f source sourceK e le m tf ts targetK te tle tm j lo hi
      tlo thi hfun hstmt henv hcont hinj hcompat hbound htbound =>
      simp only [simpl_stmt, Res.ok.injEq] at hstmt
      subst ts
      cases hcont with
      | Kloop1 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound hs₁ hs₂ hcont hcompatLoop =>
          refine ⟨.State tf .Sskip tk te tle tm,
            Smallstep.plus_one Clight.step2
              (.step_break_loop1 tf ts₁ ts₂ tk te tle tm), ?_⟩
          exact .match_regular_states f .Sskip k e le m tf .Sskip tk te tle tm j
            lo hi tlo thi hfun rfl henv hcont hinj
            (compat_cenv_empty (cenv_for f)) hbound htbound

omit TRANSF in
private theorem simulate_skip_loop2 (f : Clight.function)
    (s₁ s₂ : Clight.statement) (k : Clight.cont) (e : Clight.env)
    (le : Clight.temp_env) (m : Mem) {target : Clight.state}
    (hmatch : match_states prog (.State f .Sskip (.Kloop2 s₁ s₂ k) e le m)
      target) :
    simulation_result prog tprog (.State f (.Sloop s₁ s₂) k e le m) E0 target := by
  cases hmatch with
  | match_regular_states f source sourceK e le m tf ts targetK te tle tm j lo hi
      tlo thi hfun hstmt henv hcont hinj hcompat hbound htbound =>
      simp only [simpl_stmt, Res.ok.injEq] at hstmt
      subst ts
      cases hcont with
      | Kloop2 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound hs₁ hs₂ hcont hcompatLoop =>
          refine ⟨.State tf (.Sloop ts₁ ts₂) tk te tle tm,
            Smallstep.plus_one Clight.step2
              (.step_skip_loop2 tf ts₁ ts₂ tk te tle tm), ?_⟩
          have hloop : simpl_stmt (cenv_for f) (.Sloop s₁ s₂) =
              .ok (.Sloop ts₁ ts₂) := by
            simp [simpl_stmt, hs₁, hs₂]
          exact .match_regular_states f (.Sloop s₁ s₂) k e le m tf
            (.Sloop ts₁ ts₂) tk te tle tm j lo hi tlo thi hfun hloop henv
            hcont hinj hcompatLoop hbound htbound

omit TRANSF in
private theorem simulate_break_loop2 (f : Clight.function)
    (s₁ s₂ : Clight.statement) (k : Clight.cont) (e : Clight.env)
    (le : Clight.temp_env) (m : Mem) {target : Clight.state}
    (hmatch : match_states prog (.State f .Sbreak (.Kloop2 s₁ s₂ k) e le m)
      target) :
    simulation_result prog tprog (.State f .Sskip k e le m) E0 target := by
  cases hmatch with
  | match_regular_states f source sourceK e le m tf ts targetK te tle tm j lo hi
      tlo thi hfun hstmt henv hcont hinj hcompat hbound htbound =>
      simp only [simpl_stmt, Res.ok.injEq] at hstmt
      subst ts
      cases hcont with
      | Kloop2 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound hs₁ hs₂ hcont hcompatLoop =>
          refine ⟨.State tf .Sskip tk te tle tm,
            Smallstep.plus_one Clight.step2
              (.step_break_loop2 tf ts₁ ts₂ tk te tle tm), ?_⟩
          exact .match_regular_states f .Sskip k e le m tf .Sskip tk te tle tm j
            lo hi tlo thi hfun rfl henv hcont hinj
            (compat_cenv_empty (cenv_for f)) hbound htbound

omit TRANSF in
private theorem simulate_skip_break_switch (f : Clight.function)
    (x : Clight.statement) (k : Clight.cont) (e : Clight.env)
    (le : Clight.temp_env) (m : Mem)
    (hx : x = .Sskip ∨ x = .Sbreak) {target : Clight.state}
    (hmatch : match_states prog (.State f x (.Kswitch k) e le m) target) :
    simulation_result prog tprog (.State f .Sskip k e le m) E0 target := by
  cases hmatch with
  | match_regular_states f source sourceK e le m tf ts targetK te tle tm j lo hi
      tlo thi hfun hstmt henv hcont hinj hcompat hbound htbound =>
      cases hcont with
      | Kswitch cenv k tk m bound tbound hcont =>
          rcases hx with rfl | rfl <;>
            simp only [simpl_stmt, Res.ok.injEq] at hstmt <;> subst ts
          all_goals
            refine ⟨.State tf .Sskip tk te tle tm,
              Smallstep.plus_one Clight.step2
                (.step_skip_break_switch tf _ tk te tle tm ?_), ?_⟩
          · exact Or.inl rfl
          · exact .match_regular_states f .Sskip k e le m tf .Sskip tk te tle
              tm j lo hi tlo thi hfun rfl henv hcont hinj
              (compat_cenv_empty (cenv_for f)) hbound htbound
          · exact Or.inr rfl
          · exact .match_regular_states f .Sskip k e le m tf .Sskip tk te tle
              tm j lo hi tlo thi hfun rfl henv hcont hinj
              (compat_cenv_empty (cenv_for f)) hbound htbound

omit TRANSF in
private theorem simulate_continue_switch (f : Clight.function)
    (k : Clight.cont) (e : Clight.env) (le : Clight.temp_env) (m : Mem)
    {target : Clight.state}
    (hmatch : match_states prog (.State f .Scontinue (.Kswitch k) e le m)
      target) :
    simulation_result prog tprog (.State f .Scontinue k e le m) E0 target := by
  cases hmatch with
  | match_regular_states f source sourceK e le m tf ts targetK te tle tm j lo hi
      tlo thi hfun hstmt henv hcont hinj hcompat hbound htbound =>
      simp only [simpl_stmt, Res.ok.injEq] at hstmt
      subst ts
      cases hcont with
      | Kswitch cenv k tk m bound tbound hcont =>
          refine ⟨.State tf .Scontinue tk te tle tm,
            Smallstep.plus_one Clight.step2
              (.step_continue_switch tf tk te tle tm), ?_⟩
          exact .match_regular_states f .Scontinue k e le m tf .Scontinue tk
            te tle tm j lo hi tlo thi hfun rfl henv hcont hinj
            (compat_cenv_empty (cenv_for f)) hbound htbound

omit TRANSF in
private theorem simulate_label (f : Clight.function) (lbl : Ident)
    (s : Clight.statement) (k : Clight.cont) (e : Clight.env)
    (le : Clight.temp_env) (m : Mem) {target : Clight.state}
    (hmatch : match_states prog (.State f (.Slabel lbl s) k e le m) target) :
    simulation_result prog tprog (.State f s k e le m) E0 target := by
  cases hmatch with
  | match_regular_states f source k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun hstmt henv hcont hinj hcompat hbound htbound =>
      simp only [simpl_stmt, Res.bind_def, Res.bind] at hstmt
      cases hs : simpl_stmt (cenv_for f) s with
      | error msg => simp [hs] at hstmt
      | ok ts' =>
          simp only [hs, Res.ok.injEq] at hstmt
          subst ts
          refine ⟨.State tf ts' tk te tle tm,
            Smallstep.plus_one Clight.step2 (.step_label tf lbl ts' tk te tle tm),
            ?_⟩
          exact .match_regular_states f s k e le m tf ts' tk te tle tm j lo hi
            tlo thi hfun hs henv hcont hinj hcompat hbound htbound

private theorem simulate_set (f : Clight.function) (id : Ident)
    (a : Clight.expr) (k : Clight.cont) (e : Clight.env)
    (le : Clight.temp_env) (m : Mem) (v : Val)
    (heval : eval_expr (ge prog) e le m a v) {target : Clight.state}
    (hmatch : match_states prog (.State f (.Sset id a) k e le m) target) :
    simulation_result prog tprog
      (.State f .Sskip k e (PTree.set id v le) m) E0 target := by
  cases hmatch with
  | match_regular_states f source k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun hstmt henv hcont hinj hcompat hbound htbound =>
      simp only [simpl_stmt, Res.bind_def, Res.bind] at hstmt
      cases hcheck : check_temp (cenv_for f) id with
      | error msg => simp [hcheck] at hstmt
      | ok x =>
          simp only [hcheck, Res.ok.injEq] at hstmt
          subst ts
          obtain ⟨tv, hteval, hvinj⟩ := eval_simpl_expr prog tprog TRANSF
            henv hinj (match_cont_globalenv prog hcont) heval hcompat
          refine ⟨.State tf .Sskip tk te (PTree.set id tv tle) tm,
            Smallstep.plus_one Clight.step2
              (.step_set tf id (simpl_expr (cenv_for f) a) tk te tle tm tv
                hteval), ?_⟩
          exact .match_regular_states f .Sskip k e (PTree.set id v le) m tf
            .Sskip tk te (PTree.set id tv tle) tm j lo hi tlo thi hfun rfl
            (match_envs_set_temp henv hvinj hcheck) hcont hinj
            (compat_cenv_empty (cenv_for f)) hbound htbound

private theorem simulate_ifthenelse (f : Clight.function) (a : Clight.expr)
    (s₁ s₂ : Clight.statement) (k : Clight.cont) (e : Clight.env)
    (le : Clight.temp_env) (m : Mem) (v : Val) (b : Bool)
    (heval : eval_expr (ge prog) e le m a v)
    (hbool : bool_val v (typeof a) m = some b) {target : Clight.state}
    (hmatch : match_states prog (.State f (.Sifthenelse a s₁ s₂) k e le m)
      target) :
    simulation_result prog tprog (.State f (if b then s₁ else s₂) k e le m)
      E0 target := by
  cases hmatch with
  | match_regular_states f source k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun hstmt henv hcont hinj hcompat hbound htbound =>
      simp only [simpl_stmt, Res.bind_def, Res.bind] at hstmt
      cases hs₁ : simpl_stmt (cenv_for f) s₁ with
      | error msg => simp [hs₁] at hstmt
      | ok ts₁ =>
          simp only [hs₁] at hstmt
          cases hs₂ : simpl_stmt (cenv_for f) s₂ with
          | error msg => simp [hs₂] at hstmt
          | ok ts₂ =>
              simp only [hs₂, Res.ok.injEq] at hstmt
              subst ts
              obtain ⟨tv, hteval, hvinj⟩ := eval_simpl_expr prog tprog TRANSF
                henv hinj (match_cont_globalenv prog hcont) heval
                (compat_cenv_union_l hcompat)
              have htbool := bool_val_inject j m tm v (typeof a) b tv hbool
                hvinj hinj
              refine ⟨.State tf (if b then ts₁ else ts₂) tk te tle tm,
                Smallstep.plus_one Clight.step2
                  (.step_ifthenelse tf (simpl_expr (cenv_for f) a) ts₁ ts₂ tk
                    te tle tm tv b hteval ?_), ?_⟩
              · simpa only [typeof_simpl_expr] using htbool
              · cases b
                · exact .match_regular_states f s₂ k e le m tf ts₂ tk te tle tm
                    j lo hi tlo thi hfun hs₂ henv hcont hinj
                    (compat_cenv_union_r (compat_cenv_union_r hcompat)) hbound
                    htbound
                · exact .match_regular_states f s₁ k e le m tf ts₁ tk te tle tm
                    j lo hi tlo thi hfun hs₁ henv hcont hinj
                    (compat_cenv_union_l (compat_cenv_union_r hcompat)) hbound
                    htbound

omit [ExternalCalls] TRANSF in
private theorem transf_function_return {f tf : Clight.function}
    (hfun : transf_function f = .ok tf) : tf.fn_return = f.fn_return := by
  unfold transf_function at hfun
  cases hdisjoint : !decide
      (ListDisjoint (var_names f.fn_params) (var_names f.fn_temps)) with
  | false =>
      simp only [hdisjoint, Bool.false_eq_true, if_false] at hfun
      cases hbody : simpl_stmt (cenv_for f) f.fn_body with
      | error msg => simp [hbody] at hfun
      | ok body =>
          simp only [hbody, Res.bind_def, Res.bind, Res.ok.injEq] at hfun
          subst tf
          rfl
  | true => simp [hdisjoint, Res.assertionFailed] at hfun

omit [ExternalCalls] TRANSF in
private theorem transf_function_body {f tf : Clight.function}
    (hfun : transf_function f = .ok tf) :
    ∃ body,
      simpl_stmt (cenv_for f) f.fn_body = .ok body ∧
      tf.fn_body = add_debug_params f.fn_params
        (store_params (cenv_for f) f.fn_params
          (add_debug_vars
            (remove_lifted (cenv_for f) (f.fn_params ++ f.fn_vars)) body)) := by
  unfold transf_function at hfun
  cases hdisjoint : !decide
      (ListDisjoint (var_names f.fn_params) (var_names f.fn_temps)) with
  | true => simp [hdisjoint, Res.assertionFailed] at hfun
  | false =>
      simp only [hdisjoint, Bool.false_eq_true, if_false] at hfun
      cases hbody : simpl_stmt (cenv_for f) f.fn_body with
      | error msg => simp [hbody] at hfun
      | ok body =>
          simp only [hbody, Res.bind_def, Res.bind, Res.ok.injEq] at hfun
          subst tf
          exact ⟨body, rfl, rfl⟩

omit [ExternalCalls] TRANSF in
private theorem transf_function_details {f tf : Clight.function}
    (hfun : transf_function f = .ok tf) :
    ∃ body,
      simpl_stmt (cenv_for f) f.fn_body = .ok body ∧
      ListDisjoint (var_names f.fn_params) (var_names f.fn_temps) ∧
      tf =
        { fn_return := f.fn_return
          fn_callconv := f.fn_callconv
          fn_params := f.fn_params
          fn_vars := remove_lifted (cenv_for f) (f.fn_params ++ f.fn_vars)
          fn_temps := add_lifted (cenv_for f) f.fn_vars f.fn_temps
          fn_body := add_debug_params f.fn_params
            (store_params (cenv_for f) f.fn_params
              (add_debug_vars
                (remove_lifted (cenv_for f) (f.fn_params ++ f.fn_vars))
                body)) } := by
  unfold transf_function at hfun
  cases hdisjoint : !decide
      (ListDisjoint (var_names f.fn_params) (var_names f.fn_temps)) with
  | true => simp [hdisjoint, Res.assertionFailed] at hfun
  | false =>
      have hdec : decide
          (ListDisjoint (var_names f.fn_params) (var_names f.fn_temps)) =
          true := by
        cases hp : decide
            (ListDisjoint (var_names f.fn_params) (var_names f.fn_temps)) <;>
          simp [hp] at hdisjoint ⊢
      have hdis := of_decide_eq_true hdec
      simp only [hdisjoint, Bool.false_eq_true, if_false] at hfun
      cases hbody : simpl_stmt (cenv_for f) f.fn_body with
      | error msg => simp [hbody] at hfun
      | ok body =>
          simp only [hbody, Res.bind_def, Res.bind, Res.ok.injEq] at hfun
          subst tf
          exact ⟨body, rfl, hdis, rfl⟩

private theorem simulate_return_none (f : Clight.function) (k : Clight.cont)
    (e : Clight.env) (le : Clight.temp_env) (m m' : Mem)
    (hfree : Mem.free_list m (blocks_of_env (ge prog) e) = some m')
    {target : Clight.state}
    (hmatch : match_states prog (.State f (.Sreturn none) k e le m) target) :
    simulation_result prog tprog (.Returnstate .Vundef (call_cont k) m') E0
      target := by
  cases hmatch with
  | match_regular_states f source k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun hstmt henv hcont hinj hcompat hbound htbound =>
      simp only [simpl_stmt, Res.ok.injEq] at hstmt
      subst ts
      obtain ⟨tm', htfree, hinj'⟩ :=
        match_envs_free_blocks prog tprog TRANSF henv hinj hfree
      refine ⟨.Returnstate .Vundef (call_cont tk) tm',
        Smallstep.plus_one Clight.step2
          (.step_return_0 tf tk te tle tm tm' htfree), ?_⟩
      exact .match_return_state .Vundef (call_cont k) m' .Vundef
        (call_cont tk) tm' j
        (fun cenv => match_cont_call_cont prog
          (match_cont_free_env prog tprog henv hcont hbound htbound hfree htfree))
        hinj' (.val_inject_undef _)

private theorem simulate_return_some (f : Clight.function) (a : Clight.expr)
    (k : Clight.cont) (e : Clight.env) (le : Clight.temp_env) (m : Mem)
    (v v' : Val) (m' : Mem) (heval : eval_expr (ge prog) e le m a v)
    (hcast : sem_cast v (typeof a) f.fn_return m = some v')
    (hfree : Mem.free_list m (blocks_of_env (ge prog) e) = some m')
    {target : Clight.state}
    (hmatch : match_states prog (.State f (.Sreturn (some a)) k e le m)
      target) :
    simulation_result prog tprog (.Returnstate v' (call_cont k) m') E0
      target := by
  cases hmatch with
  | match_regular_states f source k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun hstmt henv hcont hinj hcompat hbound htbound =>
      simp only [simpl_stmt, Res.ok.injEq] at hstmt
      subst ts
      obtain ⟨tv, hteval, hvinj⟩ := eval_simpl_expr prog tprog TRANSF henv
        hinj (match_cont_globalenv prog hcont) heval hcompat
      obtain ⟨tv', htcast, hvinj'⟩ :=
        sem_cast_inject j v (typeof a) f.fn_return m v' tv tm hcast hvinj hinj
      obtain ⟨tm', htfree, hinjMem⟩ :=
        match_envs_free_blocks prog tprog TRANSF henv hinj hfree
      refine ⟨.Returnstate tv' (call_cont tk) tm',
        Smallstep.plus_one Clight.step2
          (.step_return_1 tf (simpl_expr (cenv_for f) a) tk te tle tm tv tv'
            tm' hteval ?_ htfree), ?_⟩
      · rw [typeof_simpl_expr, transf_function_return hfun]
        exact htcast
      · exact .match_return_state v' (call_cont k) m' tv' (call_cont tk) tm' j
          (fun cenv => match_cont_call_cont prog
            (match_cont_free_env prog tprog henv hcont hbound htbound hfree
              htfree))
          hinjMem hvinj'

private theorem simulate_skip_call (f : Clight.function) (k : Clight.cont)
    (e : Clight.env) (le : Clight.temp_env) (m m' : Mem)
    (hcall : is_call_cont k)
    (hfree : Mem.free_list m (blocks_of_env (ge prog) e) = some m')
    {target : Clight.state}
    (hmatch : match_states prog (.State f .Sskip k e le m) target) :
    simulation_result prog tprog (.Returnstate .Vundef k m') E0 target := by
  cases hmatch with
  | match_regular_states f source k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun hstmt henv hcont hinj hcompat hbound htbound =>
      simp only [simpl_stmt, Res.ok.injEq] at hstmt
      subst ts
      obtain ⟨tm', htfree, hinj'⟩ :=
        match_envs_free_blocks prog tprog TRANSF henv hinj hfree
      refine ⟨.Returnstate .Vundef tk tm',
        Smallstep.plus_one Clight.step2
          (.step_skip_call tf tk te tle tm tm'
            (match_cont_is_call_cont prog hcont hcall) htfree), ?_⟩
      exact .match_return_state .Vundef k m' .Vundef tk tm' j
        (fun cenv => match_cont_change_cenv prog
          (match_cont_free_env prog tprog henv hcont hbound htbound hfree htfree)
          hcall)
        hinj' (.val_inject_undef _)

omit [CompilerOptions] [ExternalCalls] TRANSF in
private theorem sem_switch_arg_inject {j : Meminj} {v tv : Val}
    {ty : Ctypes.type} {n : Int}
    (hsem : sem_switch_arg v ty = some n) (hinj : Val.inject j v tv) :
    sem_switch_arg tv ty = some n := by
  unfold sem_switch_arg at hsem ⊢
  cases hclass : classify_switch ty <;> cases hinj <;> simp_all

private theorem simulate_switch (f : Clight.function) (a : Clight.expr)
    (cases : Clight.labeled_statements) (k : Clight.cont) (e : Clight.env)
    (le : Clight.temp_env) (m : Mem) (v : Val) (n : Int)
    (heval : eval_expr (ge prog) e le m a v)
    (hswitch : sem_switch_arg v (typeof a) = some n)
    {target : Clight.state}
    (hmatch : match_states prog (.State f (.Sswitch a cases) k e le m)
      target) :
    simulation_result prog tprog
      (.State f (seq_of_labeled_statement (select_switch n cases))
        (.Kswitch k) e le m) E0 target := by
  cases hmatch with
  | match_regular_states f source k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun hstmt henv hcont hinj hcompat hbound htbound =>
      simp only [simpl_stmt, Res.bind_def, Res.bind] at hstmt
      cases hcases : simpl_lblstmt (cenv_for f) cases with
      | error msg => simp [hcases] at hstmt
      | ok tcases =>
          simp only [hcases, Res.ok.injEq] at hstmt
          subst ts
          obtain ⟨tv, hteval, hvinj⟩ := eval_simpl_expr prog tprog TRANSF henv
            hinj (match_cont_globalenv prog hcont) heval
            (compat_cenv_union_l hcompat)
          have htswitch : sem_switch_arg tv
              (typeof (simpl_expr (cenv_for f) a)) = some n := by
            rw [typeof_simpl_expr]
            exact sem_switch_arg_inject hswitch hvinj
          refine ⟨.State tf
              (seq_of_labeled_statement (select_switch n tcases))
              (.Kswitch tk) te tle tm,
            Smallstep.plus_one Clight.step2
              (.step_switch tf (simpl_expr (cenv_for f) a) tcases tk te tle tm
                tv n hteval htswitch), ?_⟩
          exact .match_regular_states f
            (seq_of_labeled_statement (select_switch n cases)) (.Kswitch k)
            e le m tf (seq_of_labeled_statement (select_switch n tcases))
            (.Kswitch tk) te tle tm j lo hi tlo thi hfun
            (simpl_seq_of_labeled_statement (cenv_for f)
              (simpl_select_switch (cenv_for f) n hcases))
            henv (.Kswitch (cenv_for f) k tk m lo tlo hcont) hinj
            (by rw [addr_taken_seq_of_labeled_statement]
                exact compat_cenv_select_switch (cenv_for f) n cases
                  (compat_cenv_union_r hcompat))
            hbound htbound

private theorem simulate_assign (f : Clight.function) (a₁ a₂ : Clight.expr)
    (k : Clight.cont) (e : Clight.env) (le : Clight.temp_env) (m : Mem)
    (loc : Block) (ofs : Ptrofs) (bf : bitfield) (v₂ v : Val) (m' : Mem)
    (hlvalue : eval_lvalue (ge prog) e le m a₁ loc ofs bf)
    (hrvalue : eval_expr (ge prog) e le m a₂ v₂)
    (hcast : sem_cast v₂ (typeof a₂) (typeof a₁) m = some v)
    (hassign : assign_loc (ge prog).genv_cenv (typeof a₁) m loc ofs bf v m')
    {target : Clight.state}
    (hmatch : match_states prog (.State f (.Sassign a₁ a₂) k e le m)
      target) :
    simulation_result prog tprog (.State f .Sskip k e le m') E0 target := by
  cases hmatch with
  | match_regular_states f source k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun hstmt henv hcont hinj hcompat hbound htbound =>
      simp only [simpl_stmt] at hstmt
      cases hlift : is_liftable_var (cenv_for f) a₁ with
      | some id =>
          simp only [hlift, Res.ok.injEq] at hstmt
          subst ts
          have hchar := is_liftable_var_charact (cenv_for f) a₁
          rw [hlift] at hchar
          obtain ⟨ty, rfl, hmem⟩ := hchar
          have hvar := henv.me_vars id
          cases hvar with
          | lifted b ty chunk sv stv henvId htenvId hlifted hunmapped hmode
              hload htleId hval =>
              rw [hmem] at hlifted
              cases hlvalue with
              | eval_Evar_local id loc ty hget =>
                  rw [hget] at henvId
                  cases Option.some.inj henvId
                  obtain ⟨tv₂, htrvalue, hvinj₂⟩ := eval_simpl_expr prog tprog
                    TRANSF henv hinj (match_cont_globalenv prog hcont) hrvalue
                    (compat_cenv_union_r hcompat)
                  obtain ⟨tv, htcast, hvinj⟩ := sem_cast_inject j v₂
                    (typeof a₂) ty m v tv₂ tm hcast hvinj₂ hinj
                  have hcasted : val_casted v ty :=
                    cast_val_is_casted v₂ (typeof a₂) ty v m hcast
                  have henv' := match_envs_assign_lifted prog henv hget hcasted
                    hvinj hassign hmem
                  have hinj' : Mem.inject j m' tm := by
                    cases hassign with
                    | assign_loc_value _ chunk' m' hmode' hstore =>
                        change access_mode ty = .By_value chunk' at hmode'
                        rw [hmode] at hmode'
                        cases hmode'
                        exact Mem.store_unmapped_inject hinj
                          (Mem.storev_store chunk loc POfs.zero v m m' hstore)
                          hunmapped
                    | assign_loc_copy =>
                        rename_i _ _ _ _ hmodeCopy _ _ _ _ _
                        change access_mode ty = .By_copy at hmodeCopy
                        rw [hmode] at hmodeCopy
                        contradiction
                  refine ⟨.State tf .Sskip tk te (PTree.set id tv tle) tm,
                    step_Sset_debug tprog htrvalue (by
                      rw [typeof_simpl_expr]
                      exact htcast), ?_⟩
                  exact .match_regular_states f .Sskip k e le m' tf .Sskip tk
                    te (PTree.set id tv tle) tm j lo hi tlo thi hfun rfl henv'
                    (match_cont_assign_loc prog hcont hassign
                      (henv.me_range id loc ty hget).1)
                    hinj' (compat_cenv_empty (cenv_for f))
                    (by rw [assign_loc_nextblock hassign]; exact hbound) htbound
              | eval_Evar_global id loc ty hnone hsymbol =>
                  rw [henvId] at hnone
                  contradiction
          | not_lifted b ty tb henvId htenvId hnotLifted hmap =>
              rw [hmem] at hnotLifted
              contradiction
          | not_local henvId htenvId hnotLifted =>
              rw [hmem] at hnotLifted
              contradiction
      | none =>
          simp only [hlift, Res.ok.injEq] at hstmt
          subst ts
          have hcompatL := compat_cenv_union_l hcompat
          obtain ⟨tloc, tofs, htlvalue, hlocInj⟩ :=
            eval_simpl_lvalue prog tprog TRANSF henv hinj
              (match_cont_globalenv prog hcont) hlvalue
              hcompatL (by
                cases a₁ <;> try trivial
                case Evar id ty =>
                  cases hmem : VSet.mem id (cenv_for f)
                  · exact hmem
                  · simp [is_liftable_var, hmem] at hlift)
          obtain ⟨tv₂, htrvalue, hvinj₂⟩ := eval_simpl_expr prog tprog TRANSF
            henv hinj (match_cont_globalenv prog hcont) hrvalue
            (compat_cenv_union_r hcompat)
          obtain ⟨tv, htcast, hvinj⟩ := sem_cast_inject j v₂ (typeof a₂)
            (typeof a₁) m v tv₂ tm hcast hvinj₂ hinj
          obtain ⟨tm', htassign, hinj', hloadPreserved⟩ :=
            assign_loc_inject prog tprog TRANSF hassign hlocInj hvinj hinj
          refine ⟨.State tf .Sskip tk te tle tm',
            Smallstep.plus_one Clight.step2
              (.step_assign tf (simpl_expr (cenv_for f) a₁)
                (simpl_expr (cenv_for f) a₂) tk te tle tm tloc tofs bf tv₂ tv
                tm' htlvalue htrvalue (by
                  simpa only [typeof_simpl_expr] using htcast) (by
                    simpa only [typeof_simpl_expr] using htassign)), ?_⟩
          have henv' : match_envs j (cenv_for f) e le m' lo hi te tle tlo thi := by
            apply match_envs_invariant henv
            · intro block chunk value hunmapped hrange hload
              exact hloadPreserved block chunk value hunmapped hload
            · exact inject_incr_refl j
            · intro block hrange
              rfl
            · intro block target delta hmap hrange
              rfl
          have hcont' : match_cont prog j (cenv_for f) k tk m' lo tlo := by
            apply match_cont_invariant prog hcont
            · intro block chunk value hunmapped hrange hload
              exact hloadPreserved block chunk value hunmapped hload
            · exact inject_incr_refl j
            · intro block hrange
              rfl
            · intro block target delta hmap hrange
              rfl
          exact .match_regular_states f .Sskip k e le m' tf .Sskip tk te tle
            tm' j lo hi tlo thi hfun rfl henv' hcont' hinj'
            (compat_cenv_empty (cenv_for f))
            (by rw [assign_loc_nextblock hassign]; exact hbound)
            (by rw [assign_loc_nextblock htassign]; exact htbound)

private theorem simulate_call (f : Clight.function) (optid : Option Ident)
    (a : Clight.expr) (al : List Clight.expr) (k : Clight.cont)
    (e : Clight.env) (le : Clight.temp_env) (m : Mem)
    (tyargs : List Ctypes.type) (tyres : Ctypes.type)
    (cconv : CallingConvention) (vf : Val) (vargs : List Val)
    (fd : Clight.fundef)
    (hclass : classify_fun (typeof a) = .fun_case_f tyargs tyres cconv)
    (hfn : eval_expr (ge prog) e le m a vf)
    (hargsEval : eval_exprlist (ge prog) e le m al tyargs vargs)
    (hfind : Genv.find_funct (ge prog).genv_genv vf = some fd)
    (htype : type_of_fundef fd = .Tfunction tyargs tyres cconv)
    {target : Clight.state}
    (hmatch : match_states prog (.State f (.Scall optid a al) k e le m)
      target) :
    simulation_result prog tprog
      (.Callstate fd vargs (.Kcall optid f e le k) m) E0 target := by
  cases hmatch with
  | match_regular_states f source k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun hstmt henv hcont hinj hcompat hbound htbound =>
      simp only [simpl_stmt, Res.bind_def, Res.bind] at hstmt
      cases hcheck : check_opttemp (cenv_for f) optid with
      | error msg => simp [hcheck] at hstmt
      | ok x =>
          simp only [hcheck, Res.ok.injEq] at hstmt
          subst ts
          have hglobal := match_cont_globalenv prog hcont
          obtain ⟨tvf, htfn, hvfInj⟩ := eval_simpl_expr prog tprog TRANSF henv
            hinj hglobal hfn (compat_cenv_union_l hcompat)
          obtain ⟨hcasted, tvargs, htargs, hargsInj⟩ :=
            eval_simpl_exprlist prog tprog TRANSF henv hinj hglobal hargsEval
              (compat_cenv_union_r hcompat)
          obtain ⟨tfd, htfind, htransFd⟩ :=
            match_cont_find_funct prog tprog TRANSF hcont hfind hvfInj
          refine ⟨.Callstate tfd tvargs (.Kcall optid tf te tle tk) tm,
            Smallstep.plus_one Clight.step2
              (.step_call tf optid (simpl_expr (cenv_for f) a)
                (simpl_exprlist (cenv_for f) al) tk te tle tm tyargs tyres cconv
                tvf tvargs tfd (by simpa only [typeof_simpl_expr] using hclass)
                htfn htargs htfind (by
                  rw [type_of_fundef_preserved htransFd]
                  exact htype)), ?_⟩
          exact .match_call_state fd vargs (.Kcall optid f e le k) m tfd
            tvargs (.Kcall optid tf te tle tk) tm j tyargs tyres cconv htransFd
            (fun cenv => .Kcall cenv optid f e le k tf te tle tk m hi thi lo
              tlo m.nextblock tm.nextblock x hfun henv hcont hcheck hbound
              htbound)
            hinj hargsInj htype hcasted

private theorem simulate_builtin (f : Clight.function) (optid : Option Ident)
    (ef : ExternalFunction) (tyargs : List Ctypes.type)
    (al : List Clight.expr) (k : Clight.cont) (e : Clight.env)
    (le : Clight.temp_env) (m : Mem) (vargs : List Val) (trace : Trace)
    (vres : Val) (m' : Mem)
    (hargsEval : eval_exprlist (ge prog) e le m al tyargs vargs)
    (hext : external_call ef (Genv.to_senv (ge prog).genv_genv) vargs m
      trace vres m') {target : Clight.state}
    (hmatch : match_states prog (.State f (.Sbuiltin optid ef tyargs al) k e le m)
      target) :
    simulation_result prog tprog
      (.State f .Sskip k e (set_opttemp optid vres le) m') trace target := by
  cases hmatch with
  | match_regular_states f source k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun hstmt henv hcont hinj hcompat hbound htbound =>
      simp only [simpl_stmt, Res.bind_def, Res.bind] at hstmt
      cases hcheck : check_opttemp (cenv_for f) optid with
      | error msg => simp [hcheck] at hstmt
      | ok x =>
          simp only [hcheck, Res.ok.injEq] at hstmt
          subst ts
          have hglobal := match_cont_globalenv prog hcont
          obtain ⟨hcasted, tvargs, htargs, hargsInj⟩ :=
            eval_simpl_exprlist prog tprog TRANSF henv hinj hglobal hargsEval
              hcompat
          obtain ⟨j', tvres, tm', htcallSrc, hresInj, hinj', hunchangedSrc,
              hunchangedTgt, hincr, hsep⟩ :=
            external_call_mem_inject
              (match_globalenvs_preserves_globals prog hglobal) hext hinj hargsInj
          have htcall : external_call ef
              (Genv.to_senv (tge tprog).genv_genv) tvargs tm trace tvres tm' :=
            external_call_symbols_preserved ef
              (Genv.to_senv (ge prog).genv_genv)
              (Genv.to_senv (tge tprog).genv_genv) tvargs tm trace tvres tm'
              (senv_preserved prog tprog TRANSF) htcallSrc
          refine ⟨.State tf .Sskip tk te (set_opttemp optid tvres tle) tm',
            Smallstep.plus_one Clight.step2
              (.step_builtin tf optid ef tyargs
                (simpl_exprlist (cenv_for f) al) tk te tle tm tvargs trace
                tvres tm' htargs htcall), ?_⟩
          have henvExt : match_envs j' (cenv_for f) e le m' lo hi te tle
              tlo thi := match_envs_extcall henv hunchangedSrc hincr hsep hbound
                htbound
          have hcontExt : match_cont prog j' (cenv_for f) k tk m' lo tlo :=
            match_cont_extcall prog hcont hunchangedSrc hincr hsep
              (Pos.le_trans henv.me_incr hbound)
              (Pos.le_trans henv.me_tincr htbound)
          exact .match_regular_states f .Sskip k e
            (set_opttemp optid vres le) m' tf .Sskip tk te
            (set_opttemp optid tvres tle) tm' j' lo hi tlo thi hfun rfl
            (match_envs_set_opttemp henvExt hresInj hcheck) hcontExt hinj'
            (compat_cenv_empty (cenv_for f))
            (Pos.le_trans hbound (external_call_nextblock hext))
            (Pos.le_trans htbound (external_call_nextblock htcall))

private theorem simulate_external_function (ef : ExternalFunction)
    (targs : List Ctypes.type) (tres : Ctypes.type)
    (cconv : CallingConvention) (vargs : List Val) (k : Clight.cont)
    (m : Mem) (vres : Val) (trace : Trace) (m' : Mem)
    (hext : external_call ef (Genv.to_senv (ge prog).genv_genv) vargs m
      trace vres m') {target : Clight.state}
    (hmatch : match_states prog
      (.Callstate (.External ef targs tres cconv) vargs k m) target) :
    simulation_result prog tprog (.Returnstate vres k m') trace target := by
  cases hmatch with
  | match_call_state fd vargs k m tfd tvargs tk tm j tyargs tyres cc htrans
      hcont hinj hargs htype hcasted =>
      cases htrans
      have hglobal := match_cont_globalenv prog (hcont VSet.empty)
      obtain ⟨j', tvres, tm', htcallSrc, hresInj, hinj', hunchangedSrc,
          hunchangedTgt, hincr, hsep⟩ :=
        external_call_mem_inject
          (match_globalenvs_preserves_globals prog hglobal) hext hinj hargs
      have htcall : external_call ef
          (Genv.to_senv (tge tprog).genv_genv) tvargs tm trace tvres tm' :=
        external_call_symbols_preserved ef
          (Genv.to_senv (ge prog).genv_genv)
          (Genv.to_senv (tge tprog).genv_genv) tvargs tm trace tvres tm'
          (senv_preserved prog tprog TRANSF) htcallSrc
      refine ⟨.Returnstate tvres tk tm',
        Smallstep.plus_one Clight.step2
          (.step_external_function ef targs tres cconv tvargs tk tm tvres trace
            tm' htcall), ?_⟩
      exact .match_return_state vres k m' tvres tk tm' j'
        (fun cenv => by
          have hcontExt := match_cont_extcall prog (hcont cenv) hunchangedSrc
            hincr hsep (Pos.le_refl m.nextblock) (Pos.le_refl tm.nextblock)
          apply match_cont_incr_bounds prog hcontExt
          · exact external_call_nextblock hext
          · exact external_call_nextblock htcall)
        hinj' hresInj

omit TRANSF in
private theorem simulate_returnstate (v : Val) (optid : Option Ident)
    (f : Clight.function) (e : Clight.env) (le : Clight.temp_env)
    (k : Clight.cont) (m : Mem) {target : Clight.state}
    (hmatch : match_states prog (.Returnstate v (.Kcall optid f e le k) m)
      target) :
    simulation_result prog tprog
      (.State f .Sskip k e (set_opttemp optid v le) m) E0 target := by
  cases hmatch with
  | match_return_state v sourceK m tv tk tm j hcont hinj hresult =>
      have hcall := hcont (cenv_for f)
      cases hcall with
      | Kcall cenv optid f e le k tf te tle tk m hi thi lo tlo bound tbound x
          hfun henv hcont hcheck hbound htbound =>
          refine ⟨.State tf .Sskip tk te (set_opttemp optid tv tle) tm,
            Smallstep.plus_one Clight.step2
              (.step_returnstate tv optid tf te tle tk tm), ?_⟩
          exact .match_regular_states f .Sskip k e (set_opttemp optid v le) m
            tf .Sskip tk te (set_opttemp optid tv tle) tm j lo hi tlo thi hfun
            rfl (match_envs_set_opttemp henv hresult hcheck) hcont hinj
            (compat_cenv_empty (cenv_for f)) hbound htbound

omit TRANSF in
private theorem simulate_goto (f : Clight.function) (lbl : Ident)
    (k : Clight.cont) (e : Clight.env) (le : Clight.temp_env) (m : Mem)
    (s' : Clight.statement) (k' : Clight.cont)
    (hfind : Clight.find_label lbl f.fn_body (call_cont k) = some (s', k'))
    {target : Clight.state}
    (hmatch : match_states prog (.State f (.Sgoto lbl) k e le m) target) :
    simulation_result prog tprog (.State f s' k' e le m) E0 target := by
  cases hmatch with
  | match_regular_states f source k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun hstmt henv hcont hinj hcompat hbound htbound =>
      simp only [simpl_stmt, Res.ok.injEq] at hstmt
      subst ts
      obtain ⟨body, hbody, htfBody⟩ := transf_function_body hfun
      have hlabel := simpl_find_label prog lbl hbody
        (match_cont_call_cont prog hcont) (compat_cenv_for f)
      rw [hfind] at hlabel
      obtain ⟨tbody, tk', htfind, htcompat, htstmt, htcont⟩ := hlabel
      have htfindBody : Clight.find_label lbl tf.fn_body (call_cont tk) =
          some (tbody, tk') := by
        rw [htfBody, find_label_add_debug_params, find_label_store_params,
          find_label_add_debug_vars]
        exact htfind
      refine ⟨.State tf tbody tk' te tle tm,
        Smallstep.plus_one Clight.step2
          (.step_goto tf lbl tk te tle tm tbody tk' htfindBody), ?_⟩
      exact .match_regular_states f s' k' e le m tf tbody tk' te tle tm j lo hi
        tlo thi hfun htstmt henv htcont hinj htcompat hbound htbound

private theorem simulate_internal_function (f : Clight.function)
    (vargs : List Val) (k : Clight.cont) (m : Mem)
    (e : Clight.env) (le : Clight.temp_env) (m₁ : Mem)
    (hentry : function_entry1 (ge prog) f vargs m e le m₁)
    {target : Clight.state}
    (hmatch : match_states prog (.Callstate (.Internal f) vargs k m) target) :
    simulation_result prog tprog (.State f f.fn_body k e le m₁) E0 target := by
  cases hmatch with
  | match_call_state fd vargs k m tfd tvargs tk tm j tyargs tyres cc htrans
      hcont hinj hargs htype hcasted =>
      unfold SimplLocals.transf_fundef at htrans
      change (do
        let tf ← transf_function f
        Res.ok (.Internal tf)) = Res.ok tfd at htrans
      cases htf : transf_function f with
      | error msg =>
          rw [htf] at htrans
          simp at htrans
      | ok tf =>
          rw [htf] at htrans
          change Res.ok (.Internal tf) = Res.ok tfd at htrans
          injection htrans
          subst tfd
          obtain ⟨body, hbody, hdisjoint, htfEq⟩ :=
            transf_function_details htf
          subst tf
          cases hentry with
          | function_entry1_intro m₀ hnorepet halloc hbind rfl =>
              subst le
              have hnrAll : ListNorepet
                  (var_names (f.fn_params ++ f.fn_vars)) := by
                simpa [var_names, List.map_append] using hnorepet
              obtain ⟨j', te, tm₀, htalloc, henv₀, hinj₀, hincr, hstableSrc,
                  hstableTgt, hvars⟩ :=
                match_envs_alloc_variables prog tprog TRANSF (cenv_for f)
                  halloc hnrAll hinj
                  (by
                    intro id ty hmem hlift
                    apply cenv_for_gen_by_value (addr_taken_stmt f.fn_body) id
                      ty (f.fn_params ++ f.fn_vars) hmem hnrAll
                    change VSet.In id (cenv_for f)
                    exact FSetAVLplus.mem_2 hlift)
                  (by
                    intro id hlift
                    apply cenv_for_gen_domain (addr_taken_stmt f.fn_body) id
                      (f.fn_params ++ f.fn_vars)
                    change VSet.In id (cenv_for f)
                    exact FSetAVLplus.mem_2 hlift)
              obtain ⟨hnrParams, hnrTargetVars, hdisjointTarget⟩ :=
                vars_and_temps_properties (cenv_for f) f.fn_params f.fn_vars
                  f.fn_temps hnorepet hdisjoint
              have htyargs : type_of_params f.fn_params = tyargs := by
                injection htype
              have hcastParams : ListForall2 val_casted vargs
                  (f.fn_params.map Prod.snd) := by
                apply val_casted_list_params
                simpa [htyargs] using hcasted
              have hargs' : Val.inject_list j' vargs tvargs :=
                val_inject_list_incr j j' vargs tvargs hincr hargs
              let tf : Clight.function :=
                { fn_return := f.fn_return
                  fn_callconv := f.fn_callconv
                  fn_params := f.fn_params
                  fn_vars := remove_lifted (cenv_for f)
                    (f.fn_params ++ f.fn_vars)
                  fn_temps := add_lifted (cenv_for f) f.fn_vars f.fn_temps
                  fn_body := add_debug_params f.fn_params
                    (store_params (cenv_for f) f.fn_params
                      (add_debug_vars
                        (remove_lifted (cenv_for f)
                          (f.fn_params ++ f.fn_vars)) body)) }
              obtain ⟨tle, tm₁, hstoreSteps, htbind, hinj₁, henv₁, hnext⟩ :=
                store_params_correct prog tprog TRANSF (fn := tf) (k := tk)
                  hbind
                  (add_debug_vars
                    (remove_lifted (cenv_for f) (f.fn_params ++ f.fn_vars))
                    body)
                  hnrParams hcastParams hargs' henv₀ hinj₀
                  (fun id hnot => create_undef_temps_lifted id f hnot)
                  (fun id hmem => by
                    cases hget : PTree.get id
                        (create_undef_temps f.fn_temps) with
                    | none => rfl
                    | some value =>
                        obtain ⟨rfl, htemp⟩ := create_undef_temps_inv hget
                        exact (hdisjoint id id hmem htemp (Eq.refl id)).elim)
              have hcastTarget : ListForall2 val_casted tvargs
                  (f.fn_params.map Prod.snd) :=
                forall2_val_casted_inject hargs' hcastParams
              have hdebugParams := step_add_debug_params tprog f.fn_params
                (f := tf)
                (s := store_params (cenv_for f) f.fn_params
                  (add_debug_vars
                    (remove_lifted (cenv_for f)
                      (f.fn_params ++ f.fn_vars)) body))
                (k := tk) (e := te) (m := tm₀)
                tvargs
                (create_undef_temps
                  (add_lifted (cenv_for f) f.fn_vars f.fn_temps))
                hnrParams hcastTarget htbind
              have hdebugVars := step_add_debug_vars tprog
                (f := tf) (s := body) (e := te) (le := tle) (m := tm₁)
                (remove_lifted (cenv_for f) (f.fn_params ++ f.fn_vars)) tk
                (by
                  intro id ty hmem
                  simp only [remove_lifted, List.mem_filter] at hmem
                  exact hvars id ty hmem.1 (by
                    simpa using hmem.2))
              have htail : Smallstep.Star Clight.step2 (tge tprog)
                  (.State
                    { fn_return := f.fn_return
                      fn_callconv := f.fn_callconv
                      fn_params := f.fn_params
                      fn_vars := remove_lifted (cenv_for f)
                        (f.fn_params ++ f.fn_vars)
                      fn_temps := add_lifted (cenv_for f) f.fn_vars f.fn_temps
                      fn_body := add_debug_params f.fn_params
                        (store_params (cenv_for f) f.fn_params
                          (add_debug_vars
                            (remove_lifted (cenv_for f)
                              (f.fn_params ++ f.fn_vars)) body)) }
                    (add_debug_params f.fn_params
                      (store_params (cenv_for f) f.fn_params
                        (add_debug_vars
                          (remove_lifted (cenv_for f)
                            (f.fn_params ++ f.fn_vars)) body)))
                    tk te tle tm₀) E0
                  (.State
                    { fn_return := f.fn_return
                      fn_callconv := f.fn_callconv
                      fn_params := f.fn_params
                      fn_vars := remove_lifted (cenv_for f)
                        (f.fn_params ++ f.fn_vars)
                      fn_temps := add_lifted (cenv_for f) f.fn_vars f.fn_temps
                      fn_body := add_debug_params f.fn_params
                        (store_params (cenv_for f) f.fn_params
                          (add_debug_vars
                            (remove_lifted (cenv_for f)
                              (f.fn_params ++ f.fn_vars)) body)) }
                    body tk te tle tm₁) := by
                exact Smallstep.star_trans Clight.step2 hdebugParams
                  (Smallstep.star_trans Clight.step2 hstoreSteps hdebugVars
                    (Eq.refl E0))
                  (Eq.refl E0)
              have htentry : function_entry2 (tge tprog) tf tvargs tm te tle
                  tm₀ := by
                exact .function_entry2_intro hnrTargetVars hnrParams
                  hdisjointTarget htalloc htbind
              have htstep : Clight.step2 (tge tprog)
                  (.Callstate (.Internal tf) tvargs tk tm) E0
                  (.State tf tf.fn_body tk te tle tm₀) :=
                .step_internal_function tf tvargs tk tm te tle tm₀ htentry
              have hcont' : match_cont prog j' (cenv_for f) k tk m₁
                  m.nextblock tm.nextblock := by
                apply match_cont_invariant prog (hcont (cenv_for f))
                · intro block chunk value hunmapped hblock hload
                  rw [bind_parameters_load (hbind := hbind) (by
                    intro id block' ty hget hEq
                    subst block'
                    rcases alloc_variables_range halloc hget with hempty | hrange
                    · simp [empty_env] at hempty
                    · exact (Pos.lt_irrefl block
                        (Pos.lt_le_trans hblock hrange.1)).elim)]
                  exact alloc_variables_load halloc hload
                · exact hincr
                · intro block hblock
                  exact hstableSrc block hblock
                · intro block target delta hmap htarget
                  exact hstableTgt block target delta hmap htarget
              refine ⟨.State tf body tk te tle tm₁,
                Smallstep.plus_star_trans Clight.step2
                  (Smallstep.plus_one Clight.step2 htstep) htail
                  (Eq.refl E0), ?_⟩
              exact .match_regular_states f f.fn_body k e
                (create_undef_temps f.fn_temps) m₁ tf body tk te tle tm₁ j'
                m.nextblock m₀.nextblock tm.nextblock tm₀.nextblock htf hbody
                henv₁ hcont' hinj₁ (compat_cenv_for f)
                (by
                  rw [bind_parameters_nextblock hbind]
                  exact Pos.le_refl _)
                (by
                  rw [hnext]
                  exact Pos.le_refl _)

/-- `SimplLocalsproof.step_simulation`. -/
theorem step_simulation {source₁ source₂ : Clight.state} {trace : Trace}
    (hstep : Clight.step1 (ge prog) source₁ trace source₂)
    {target₁ : Clight.state} (hmatch : match_states prog source₁ target₁) :
    ∃ target₂,
      Smallstep.Plus Clight.step2 (tge tprog) target₁ trace target₂ ∧
      match_states prog source₂ target₂ := by
  cases hstep with
  | step_assign f a₁ a₂ k e le m loc ofs bf v₂ v m' hlvalue hrvalue hcast
      hassign =>
      exact simulate_assign prog tprog TRANSF f a₁ a₂ k e le m loc ofs bf
        v₂ v m' hlvalue hrvalue hcast hassign hmatch
  | step_set f id a k e le m v heval =>
      exact simulate_set prog tprog TRANSF f id a k e le m v heval hmatch
  | step_call f optid a al k e le m tyargs tyres cconv vf vargs fd hclass hfn
      hargs hfind htype =>
      exact simulate_call prog tprog TRANSF f optid a al k e le m tyargs
        tyres cconv vf vargs fd hclass hfn hargs hfind htype hmatch
  | step_builtin f optid ef tyargs al k e le m vargs trace vres m' hargs hext =>
      exact simulate_builtin prog tprog TRANSF f optid ef tyargs al k e le m
        vargs trace vres m' hargs hext hmatch
  | step_seq f s₁ s₂ k e le m =>
      exact simulate_seq prog tprog f s₁ s₂ k e le m hmatch
  | step_skip_seq f s k e le m =>
      exact simulate_skip_seq prog tprog f s k e le m hmatch
  | step_continue_seq f s k e le m =>
      exact simulate_continue_seq prog tprog f s k e le m hmatch
  | step_break_seq f s k e le m =>
      exact simulate_break_seq prog tprog f s k e le m hmatch
  | step_ifthenelse f a s₁ s₂ k e le m v b heval hbool =>
      exact simulate_ifthenelse prog tprog TRANSF f a s₁ s₂ k e le m v b
        heval hbool hmatch
  | step_loop f s₁ s₂ k e le m =>
      exact simulate_loop prog tprog f s₁ s₂ k e le m hmatch
  | step_skip_or_continue_loop1 f s₁ s₂ k e le m x hx =>
      exact simulate_skip_or_continue_loop1 prog tprog f s₁ s₂ x k e le
        m hx hmatch
  | step_break_loop1 f s₁ s₂ k e le m =>
      exact simulate_break_loop1 prog tprog f s₁ s₂ k e le m hmatch
  | step_skip_loop2 f s₁ s₂ k e le m =>
      exact simulate_skip_loop2 prog tprog f s₁ s₂ k e le m hmatch
  | step_break_loop2 f s₁ s₂ k e le m =>
      exact simulate_break_loop2 prog tprog f s₁ s₂ k e le m hmatch
  | step_return_0 f k e le m m' hfree =>
      exact simulate_return_none prog tprog TRANSF f k e le m m' hfree hmatch
  | step_return_1 f a k e le m v v' m' heval hcast hfree =>
      exact simulate_return_some prog tprog TRANSF f a k e le m v v' m' heval
        hcast hfree hmatch
  | step_skip_call f k e le m m' hcall hfree =>
      exact simulate_skip_call prog tprog TRANSF f k e le m m' hcall hfree
        hmatch
  | step_switch f a cases k e le m v n heval hswitch =>
      exact simulate_switch prog tprog TRANSF f a cases k e le m v n heval
        hswitch hmatch
  | step_skip_break_switch f x k e le m hx =>
      exact simulate_skip_break_switch prog tprog f x k e le m hx hmatch
  | step_continue_switch f k e le m =>
      exact simulate_continue_switch prog tprog f k e le m hmatch
  | step_label f lbl s k e le m =>
      exact simulate_label prog tprog f lbl s k e le m hmatch
  | step_goto f lbl k e le m s' k' hfind =>
      exact simulate_goto prog tprog f lbl k e le m s' k' hfind hmatch
  | step_internal_function f vargs k m e le m₁ hentry =>
      exact simulate_internal_function prog tprog TRANSF f vargs k m e le m₁
        hentry hmatch
  | step_external_function ef targs tres cconv vargs k m vres trace m' hext =>
      exact simulate_external_function prog tprog TRANSF ef targs tres cconv
        vargs k m vres trace m' hext hmatch
  | step_returnstate v optid f e le k m =>
      exact simulate_returnstate prog tprog v optid f e le k m hmatch

end Semantics

/-- `SimplLocalsproof.initial_states_simulation`. -/
theorem initial_states_simulation {source : Clight.state}
    (hinit : Clight.initial_state prog source) :
    ∃ target, Clight.initial_state tprog target ∧
      match_states prog source target := by
  cases hinit with
  | initial_state_intro block fd m₀ hmem hsymbol hfind htype =>
      obtain ⟨tfd, hfindTarget, htrans⟩ :=
        function_ptr_translated prog tprog TRANSF hfind
      refine ⟨.Callstate tfd [] .Kstop m₀, ?_, ?_⟩
      · apply Clight.initial_state.initial_state_intro block tfd m₀
        · exact Genv.init_mem_transf_partial SimplLocals.transf_fundef
            TRANSF.1 hmem
        · have hmain : tprog.prog_main = prog.prog_main :=
              match_program_main TRANSF.1
          rw [hmain]
          change Genv.find_symbol (tge tprog).genv_genv prog.prog_main =
            some block
          rw [symbols_preserved prog tprog TRANSF]
          exact hsymbol
        · exact hfindTarget
        · rw [type_of_fundef_preserved htrans]
          exact htype
      · apply match_states.match_call_state fd [] .Kstop m₀ tfd [] .Kstop
          m₀ (Mem.flat_inj m₀.nextblock) [] type_int32s cc_default
        · exact htrans
        · intro cenv
          exact .Kstop cenv m₀ m₀.nextblock m₀.nextblock
            m₀.nextblock (by
              apply match_globalenvs.intro
              · intro b hb
                simp [Mem.flat_inj, hb]
              · intro b₁ b₂ delta hmap _
                unfold Mem.flat_inj at hmap
                split at hmap
                · have hpair : (b₁, 0) = (b₂, delta) :=
                    Option.some.inj hmap
                  exact congrArg Prod.fst hpair
                · contradiction
              · intro id b hsymbol'
                exact Genv.find_symbol_not_fresh
                  (Ctypes.program_of_program prog) hmem hsymbol'
              · intro b fd' hfind'
                exact Genv.find_funct_ptr_not_fresh
                  (Ctypes.program_of_program prog) hmem hfind'
              · intro b gv hfind'
                exact Genv.find_var_info_not_fresh
                  (Ctypes.program_of_program prog) hmem hfind')
            (Pos.le_refl _) (Pos.le_refl _)
        · exact Genv.initmem_inject (Ctypes.program_of_program prog) hmem
        · exact .inject_list_nil
        · exact htype
        · exact .nil

omit TRANSF in
/-- `SimplLocalsproof.final_states_simulation`. -/
theorem final_states_simulation {source target : Clight.state}
    {result : Int32} (hmatch : match_states prog source target)
    (hfinal : Clight.final_state source result) :
    Clight.final_state target result := by
  cases hfinal
  cases hmatch with
  | match_return_state v k m tv tk tm j hcont hinj hresult =>
      have hstop := hcont VSet.empty
      cases hstop
      cases hresult
      exact .final_state_intro result tm

/-- `SimplLocalsproof.transf_program_correct`. -/
theorem transf_program_correct [ExternalCalls] :
    Smallstep.ForwardSimulation (Clight.semantics1 prog)
      (Clight.semantics2 tprog) := by
  apply Smallstep.forward_simulation_plus
    (senv_preserved prog tprog TRANSF).2.1 (match_states prog)
  · intro source hinit
    exact initial_states_simulation prog tprog TRANSF hinit
  · intro source target result hmatch hfinal
    exact final_states_simulation prog hmatch hfinal
  · intro source₁ trace source₂ hstep target₁ hmatch
    obtain ⟨target₂, hplus, hmatch₂⟩ :=
      step_simulation prog tprog TRANSF hstep hmatch
    refine ⟨target₂, ?_, hmatch₂⟩
    have star_bridge : ∀ {s₁ t s₂},
        Smallstep.Star Clight.step2 (tge tprog) s₁ t s₂ →
        (Clight.semantics2 tprog).Star s₁ t s₂ := by
      intro s₁ t s₂ hstar
      induction hstar with
      | refl => exact .refl _
      | step hnext hrest htrace ih => exact .step hnext ih htrace
    cases hplus with
    | left hfirst htail htrace =>
        exact .left hfirst (star_bridge htail) htrace

end Preservation

section Linking

variable [CompilerOptions]

private theorem transf_internal_inv {fn : Clight.function}
    {tfd : Clight.fundef}
    (htrans : SimplLocals.transf_fundef (.Internal fn) = .ok tfd) :
    ∃ tfn, SimplLocals.transf_function fn = .ok tfn ∧
      tfd = .Internal tfn := by
  unfold SimplLocals.transf_fundef at htrans
  change (do
    let tfn ← SimplLocals.transf_function fn
    Res.ok (.Internal tfn)) = Res.ok tfd at htrans
  cases htf : SimplLocals.transf_function fn with
  | error msg =>
      rw [htf] at htrans
      simp at htrans
  | ok tfn =>
      rw [htf] at htrans
      change Res.ok (.Internal tfn) = Res.ok tfd at htrans
      injection htrans with heq
      exact ⟨tfn, rfl, heq.symm⟩

private theorem transf_external_eq {ef : ExternalFunction}
    {args : List Ctypes.type} {res : Ctypes.type}
    {cc : CallingConvention} {tfd : Clight.fundef}
    (htrans : SimplLocals.transf_fundef (.External ef args res cc) =
      .ok tfd) : tfd = .External ef args res cc := by
  change Res.ok (.External ef args res cc) = Res.ok tfd at htrans
  injection htrans with heq
  exact heq.symm

/-- `SimplLocalsproof.TransfSimplLocalsLink`. -/
instance TransfSimplLocalsLink : TransfLink match_prog where
  transf_link := by
    intro p₁ p₂ tp₁ tp₂ p hlink hmatch₁ hmatch₂
    apply Ctypes.link_match_program
      (fun f tf => SimplLocals.transf_fundef f = .ok tf) _
      hlink hmatch₁ hmatch₂
    intro f₁ tf₁ f₂ tf₂ f hsource htrans₁ htrans₂
    cases f₁ with
    | Internal fn₁ =>
        cases f₂ with
        | Internal fn₂ =>
            simp [link, Linker.link, Ctypes.link_fundef] at hsource
        | External ef₂ args₂ res₂ cc₂ =>
            cases ef₂ <;>
              simp [link, Linker.link, Ctypes.link_fundef] at hsource
            next name sg =>
              obtain ⟨tfn₁, htfn₁, rfl⟩ := transf_internal_inv htrans₁
              have htf₂ := transf_external_eq htrans₂
              subst tf₂
              cases hsource
              refine ⟨.Internal tfn₁, ?_, htrans₁⟩
              simp [link, Linker.link, Ctypes.link_fundef]
    | External ef₁ args₁ res₁ cc₁ =>
        cases f₂ with
        | Internal fn₂ =>
            cases ef₁ <;>
              simp [link, Linker.link, Ctypes.link_fundef] at hsource
            next name sg =>
              have htf₁ := transf_external_eq htrans₁
              subst tf₁
              obtain ⟨tfn₂, htfn₂, rfl⟩ := transf_internal_inv htrans₂
              cases hsource
              refine ⟨.Internal tfn₂, ?_, htrans₂⟩
              simp [link, Linker.link, Ctypes.link_fundef]
        | External ef₂ args₂ res₂ cc₂ =>
            have htf₁ := transf_external_eq htrans₁
            have htf₂ := transf_external_eq htrans₂
            subst tf₁
            subst tf₂
            simp only [link, Linker.link, Ctypes.link_fundef] at hsource ⊢
            split at hsource
            · rename_i heq
              rcases heq with ⟨rfl, rfl, rfl, rfl⟩
              cases hsource
              exact ⟨.External ef₁ args₁ res₁ cc₁, by simp, rfl⟩
            · contradiction

end Linking

end SimplLocalsproof
end LCC
