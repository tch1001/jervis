/-
  LCC — Lean C Compiler
  Port of CompCert `backend/RTLtyping.v`.

  Declarative typing, executable type inference, completeness, and subject
  reduction for RTL.
-/
import LCC.Backend.RTL
import LCC.Backend.Conventions
import LCC.Common.Unityping

namespace LCC
namespace RTLtyping

open RTL Typ Xtype

/-! ## Declarative type system -/

/-- A type for every RTL pseudo-register. -/
abbrev regenv := reg → Typ

/-- A successor is valid when it names an instruction in the function. -/
def valid_successor (funct : RTL.Function) (s : node) : Prop :=
  ∃ i, PTree.get s funct.fn_code = some i

/-- Static type of a builtin argument. -/
def type_of_builtin_arg (env : regenv) : BuiltinArg reg → Typ
  | .BA r => env r
  | .BA_int _ => .Tint
  | .BA_long _ => .Tlong
  | .BA_float _ => .Tfloat
  | .BA_single _ => .Tsingle
  | .BA_loadstack chunk _ => type_of_chunk chunk
  | .BA_addrstack _ => Tptr
  | .BA_loadglobal chunk _ _ => type_of_chunk chunk
  | .BA_addrglobal _ _ => Tptr
  | .BA_splitlong _ _ => .Tlong
  | .BA_addptr _ _ => Tptr

/-- Static type of a builtin result. -/
def type_of_builtin_res (env : regenv) : BuiltinRes reg → Typ
  | .BR r => env r
  | _ => .Tint

/-- Well-typed RTL instruction in function `funct` under `env`. -/
inductive wt_instr (funct : RTL.Function) (env : regenv) : Instruction → Prop where
  | wt_Inop (s : node) :
      valid_successor funct s → wt_instr funct env (.Inop s)
  | wt_Iopmove (r₁ r : reg) (s : node) :
      env r = env r₁ → valid_successor funct s →
      wt_instr funct env (.Iop .Omove [r₁] r s)
  | wt_Iop (op : Operation) (args : List reg) (res : reg) (s : node) :
      op ≠ .Omove → args.map env = (type_of_operation op).1 →
      env res = (type_of_operation op).2 → valid_successor funct s →
      wt_instr funct env (.Iop op args res s)
  | wt_Iload (chunk : MemoryChunk) (addr : Addressing) (args : List reg)
      (dst : reg) (s : node) :
      args.map env = type_of_addressing addr →
      env dst = type_of_chunk chunk → valid_successor funct s →
      wt_instr funct env (.Iload chunk addr args dst s)
  | wt_Istore (chunk : MemoryChunk) (addr : Addressing) (args : List reg)
      (src : reg) (s : node) :
      args.map env = type_of_addressing addr →
      env src = type_of_chunk chunk → valid_successor funct s →
      wt_instr funct env (.Istore chunk addr args src s)
  | wt_Icall (sig : Signature) (ros : Sum reg Ident) (args : List reg)
      (res : reg) (s : node) :
      (match ros with | .inl r => env r = Tptr | .inr _ => True) →
      args.map env = proj_sig_args sig → env res = proj_sig_res sig →
      valid_successor funct s →
      wt_instr funct env (.Icall sig ros args res s)
  | wt_Itailcall (sig : Signature) (ros : Sum reg Ident) (args : List reg) :
      (match ros with | .inl r => env r = Tptr | .inr _ => True) →
      args.map env = proj_sig_args sig → sig.sig_res = funct.fn_sig.sig_res →
      tailcall_possible sig → wt_instr funct env (.Itailcall sig ros args)
  | wt_Ibuiltin (ef : ExternalFunction) (args : List (BuiltinArg reg))
      (res : BuiltinRes reg) (s : node) :
      (match ef with
       | .EF_annot _ _ _ | .EF_debug _ _ _ => True
       | _ => args.map (type_of_builtin_arg env) = proj_sig_args (ef_sig ef)) →
      type_of_builtin_res env res = proj_sig_res (ef_sig ef) →
      valid_successor funct s →
      wt_instr funct env (.Ibuiltin ef args res s)
  | wt_Icond (cond : Condition) (args : List reg) (s₁ s₂ : node) :
      args.map env = type_of_condition cond → valid_successor funct s₁ →
      valid_successor funct s₂ → wt_instr funct env (.Icond cond args s₁ s₂)
  | wt_Ijumptable (arg : reg) (tbl : List node) :
      env arg = .Tint → (∀ s, s ∈ tbl → valid_successor funct s) →
      list_length_z tbl * 4 ≤ I32.max_unsigned →
      wt_instr funct env (.Ijumptable arg tbl)
  | wt_Ireturn_none :
      funct.fn_sig.sig_res = .Xvoid → wt_instr funct env (.Ireturn none)
  | wt_Ireturn_some (arg : reg) (ty : Typ) :
      funct.fn_sig.sig_res ≠ .Xvoid → env arg = proj_sig_res funct.fn_sig →
      env arg = ty → wt_instr funct env (.Ireturn (some arg))

/-- A well-typed RTL function and its register environment. -/
structure wt_function (f : RTL.Function) (env : regenv) : Prop where
  wt_params : f.fn_params.map env = proj_sig_args f.fn_sig
  wt_norepet : f.fn_params.Nodup
  wt_instrs : ∀ pc instr, PTree.get pc f.fn_code = some instr → wt_instr f env instr
  wt_entrypoint : valid_successor f f.fn_entrypoint

/-- Well-typed internal or external function definition. -/
inductive wt_fundef : RTL.fundef → Prop where
  | wt_fundef_external (ef : ExternalFunction) : wt_fundef (.External ef)
  | wt_function_internal (f : RTL.Function) (env : regenv) :
      wt_function f env → wt_fundef (.Internal f)

/-- Every function definition in a program is well typed. -/
def wt_program (p : RTL.program) : Prop :=
  ∀ i f, (i, Globdef.Gfun f) ∈ p.prog_defs → wt_fundef f

/-! ## Type inference -/

/-- Constraint environment used while inferring register types. -/
abbrev SolverEnv := UniSolver.Typenv Typ

/-- Check that `s` names an instruction. -/
def check_successor (f : RTL.Function) (s : node) : Res Unit :=
  match PTree.get s f.fn_code with
  | none => .error [.MSG "bad successor ", .POS s]
  | some _ => .ok ()

/-- Check all nodes in a successor list. -/
def check_successors (f : RTL.Function) : List node → Res Unit
  | [] => .ok ()
  | s :: sl => do
      let _ ← check_successor f s
      check_successors f sl

/-- Constrain a register-valued call target to pointer type. -/
def type_ros (e : SolverEnv) (ros : Sum reg Ident) : Res SolverEnv :=
  match ros with
  | .inl r => UniSolver.set e r Tptr
  | .inr _ => .ok e

/-- Recognition of the polymorphic move operation. -/
def is_move : Operation → Bool
  | .Omove => true
  | _ => false

/-- Check equality of two concrete types. -/
def type_expect (e : SolverEnv) (t₁ t₂ : Typ) : Res SolverEnv :=
  if t₁ = t₂ then .ok e else .error (msg "unexpected type")

/-- Process one builtin-argument type constraint. -/
def type_builtin_arg (e : SolverEnv) (a : BuiltinArg reg) (ty : Typ) :
    Res SolverEnv :=
  match a with
  | .BA r => UniSolver.set e r ty
  | .BA_int _ => type_expect e ty .Tint
  | .BA_long _ => type_expect e ty .Tlong
  | .BA_float _ => type_expect e ty .Tfloat
  | .BA_single _ => type_expect e ty .Tsingle
  | .BA_loadstack chunk _ => type_expect e ty (type_of_chunk chunk)
  | .BA_addrstack _ => type_expect e ty Tptr
  | .BA_loadglobal chunk _ _ => type_expect e ty (type_of_chunk chunk)
  | .BA_addrglobal _ _ => type_expect e ty Tptr
  | .BA_splitlong _ _ => type_expect e ty .Tlong
  | .BA_addptr _ _ => type_expect e ty Tptr

/-- Process builtin argument constraints pointwise. -/
def type_builtin_args : SolverEnv → List (BuiltinArg reg) → List Typ → Res SolverEnv
  | e, [], [] => .ok e
  | e, a :: al, ty :: tyl => do
      let e₁ ← type_builtin_arg e a ty
      type_builtin_args e₁ al tyl
  | _, _, _ => .error (msg "builtin arity mismatch")

/-- Process one builtin-result type constraint. -/
def type_builtin_res (e : SolverEnv) (a : BuiltinRes reg) (ty : Typ) :
    Res SolverEnv :=
  match a with
  | .BR r => UniSolver.set e r ty
  | _ => type_expect e ty .Tint

/-- Process the argument-side constraints of a builtin.  Annotations and
    debug builtins deliberately bypass argument checking, as in CompCert. -/
def type_builtin_inputs (e : SolverEnv) (ef : ExternalFunction)
    (args : List (BuiltinArg reg)) : Res SolverEnv :=
  match ef with
  | .EF_annot _ _ _ | .EF_debug _ _ _ => .ok e
  | _ => type_builtin_args e args (proj_sig_args (ef_sig ef))

/-- Process all structural and type constraints generated by one RTL
    instruction. -/
def type_instr (f : RTL.Function) (e : SolverEnv) : Instruction → Res SolverEnv
  | .Inop s => do
      let _ ← check_successor f s
      .ok e
  | .Iop op args res s => do
      let _ ← check_successor f s
      if is_move op then
        match args with
        | [arg] => do
            let (_, e') ← UniSolver.move e res arg
            .ok e'
        | _ => .error (msg "ill-formed move")
      else
        let (targs, tres) := type_of_operation op
        let e₁ ← UniSolver.set_list e args targs
        UniSolver.set e₁ res tres
  | .Iload chunk addr args dst s => do
      let _ ← check_successor f s
      let e₁ ← UniSolver.set_list e args (type_of_addressing addr)
      UniSolver.set e₁ dst (type_of_chunk chunk)
  | .Istore chunk addr args src s => do
      let _ ← check_successor f s
      let e₁ ← UniSolver.set_list e args (type_of_addressing addr)
      UniSolver.set e₁ src (type_of_chunk chunk)
  | .Icall sig ros args res s => do
      let _ ← check_successor f s
      let e₁ ← type_ros e ros
      let e₂ ← UniSolver.set_list e₁ args (proj_sig_args sig)
      UniSolver.set e₂ res (proj_sig_res sig)
  | .Itailcall sig ros args => do
      let e₁ ← type_ros e ros
      let e₂ ← UniSolver.set_list e₁ args (proj_sig_args sig)
      if sig.sig_res = f.fn_sig.sig_res then
        if tailcall_is_possible sig then .ok e₂
        else .error (msg "tailcall not possible")
      else .error (msg "bad return type in tailcall")
  | .Ibuiltin ef args res s => do
      let sig := ef_sig ef
      let _ ← check_successor f s
      let e₁ ← type_builtin_inputs e ef args
      type_builtin_res e₁ res (proj_sig_res sig)
  | .Icond cond args s₁ s₂ => do
      let _ ← check_successor f s₁
      let _ ← check_successor f s₂
      UniSolver.set_list e args (type_of_condition cond)
  | .Ijumptable arg tbl => do
      let _ ← check_successors f tbl
      let e₁ ← UniSolver.set e arg .Tint
      if list_length_z tbl * 4 ≤ I32.max_unsigned then .ok e₁
      else .error (msg "jumptable too big")
  | .Ireturn optres =>
      match optres with
      | none =>
          if f.fn_sig.sig_res = .Xvoid then .ok e
          else .error (msg "bad return")
      | some r =>
          if f.fn_sig.sig_res = .Xvoid then .error (msg "bad return")
          else UniSolver.set e r (proj_sig_res f.fn_sig)

/-- One step of instruction checking, decorating an error with the current
    program counter. -/
def type_code_step (f : RTL.Function) (re : Res SolverEnv) (pc : node)
    (i : Instruction) : Res SolverEnv :=
  match re with
  | .error _ => re
  | .ok e =>
      match type_instr f e i with
      | .error err => .error (.MSG "At PC " :: .POS pc :: .MSG ": " :: err)
      | .ok e' => .ok e'

/-- Fold instruction checking over the function code. -/
def type_code (f : RTL.Function) (e : SolverEnv) : Res SolverEnv :=
  PTree.fold (type_code_step f) f.fn_code (.ok e)

/-- Reject duplicate formal parameters. -/
def check_params_norepet (params : List reg) : Res Unit :=
  if params.Nodup then .ok () else .error (msg "duplicate parameters")

/-- Infer a total register typing for an RTL function. -/
def type_function (f : RTL.Function) : Res regenv := do
  let e₁ ← type_code f (UniSolver.initial (T := Typ))
  let e₂ ← UniSolver.set_list e₁ f.fn_params (proj_sig_args f.fn_sig)
  let te ← UniSolver.solve e₂
  let _ ← check_params_norepet f.fn_params
  let _ ← check_successor f f.fn_entrypoint
  .ok te

/-! ### Soundness of primitive constraint generation -/

theorem type_ros_incr {te : regenv} {e e' : SolverEnv} {ros : Sum reg Ident}
    (h : type_ros e ros = .ok e') (hs : UniSolver.satisf te e') :
    UniSolver.satisf te e := by
  cases ros with
  | inl r => exact UniSolver.set_incr h hs
  | inr id =>
      simp only [type_ros] at h
      injection h with he
      subst he
      exact hs

theorem type_ros_sound {te : regenv} {e e' : SolverEnv}
    {ros : Sum reg Ident} (h : type_ros e ros = .ok e')
    (hs : UniSolver.satisf te e') :
    match ros with | .inl r => te r = Tptr | .inr _ => True := by
  cases ros with
  | inl r => exact UniSolver.set_sound h hs
  | inr _ => trivial

theorem check_successor_sound {f : RTL.Function} {s : node} {x : Unit}
    (h : check_successor f s = .ok x) : valid_successor f s := by
  unfold check_successor at h
  unfold valid_successor
  cases hc : PTree.get s f.fn_code with
  | none => simp [hc] at h
  | some i => exact ⟨i, rfl⟩

theorem check_successors_sound {f : RTL.Function} {sl : List node} {x : Unit}
    (h : check_successors f sl = .ok x) :
    ∀ s, s ∈ sl → valid_successor f s := by
  induction sl with
  | nil => intro s hs; simp at hs
  | cons a sl ih =>
      simp only [check_successors] at h
      obtain ⟨u, ha, hrest⟩ := Res.bind_inversion h
      intro s hs
      rw [List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact check_successor_sound ha
      · exact ih hrest s hs

theorem type_expect_incr {te : regenv} {e e' : SolverEnv} {t₁ t₂ : Typ}
    (h : type_expect e t₁ t₂ = .ok e') (hs : UniSolver.satisf te e') :
    UniSolver.satisf te e := by
  unfold type_expect at h
  by_cases ht : t₁ = t₂
  · rw [if_pos ht] at h
    injection h with he
    subst he
    exact hs
  · rw [if_neg ht] at h
    exact absurd h (by simp)

theorem type_expect_sound {e e' : SolverEnv} {t₁ t₂ : Typ}
    (h : type_expect e t₁ t₂ = .ok e') : t₁ = t₂ := by
  unfold type_expect at h
  by_cases ht : t₁ = t₂
  · exact ht
  · rw [if_neg ht] at h
    exact absurd h (by simp)

theorem type_builtin_arg_incr {te : regenv} {e e' : SolverEnv}
    {a : BuiltinArg reg} {ty : Typ}
    (h : type_builtin_arg e a ty = .ok e') (hs : UniSolver.satisf te e') :
    UniSolver.satisf te e := by
  cases a <;> first
    | exact UniSolver.set_incr h hs
    | exact type_expect_incr h hs

theorem type_builtin_args_incr {te : regenv} :
    ∀ (al : List (BuiltinArg reg)) (tyl : List Typ) {e e' : SolverEnv},
      type_builtin_args e al tyl = .ok e' → UniSolver.satisf te e' →
      UniSolver.satisf te e := by
  intro al
  induction al with
  | nil =>
      intro tyl e e' h hs
      cases tyl with
      | nil =>
          simp only [type_builtin_args] at h
          injection h with he
          subst he
          exact hs
      | cons _ _ => simp [type_builtin_args] at h
  | cons a al ih =>
      intro tyl e e' h hs
      cases tyl with
      | nil => simp [type_builtin_args] at h
      | cons ty tyl =>
          simp only [type_builtin_args] at h
          obtain ⟨e₁, ha, hrest⟩ := Res.bind_inversion h
          exact type_builtin_arg_incr ha (ih tyl hrest hs)

theorem type_builtin_res_incr {te : regenv} {e e' : SolverEnv}
    {a : BuiltinRes reg} {ty : Typ}
    (h : type_builtin_res e a ty = .ok e') (hs : UniSolver.satisf te e') :
    UniSolver.satisf te e := by
  cases a with
  | BR r => exact UniSolver.set_incr h hs
  | BR_none => exact type_expect_incr h hs
  | BR_splitlong hi lo => exact type_expect_incr h hs

theorem type_builtin_arg_sound {te : regenv} {e e' : SolverEnv}
    {a : BuiltinArg reg} {ty : Typ}
    (h : type_builtin_arg e a ty = .ok e') (hs : UniSolver.satisf te e') :
    type_of_builtin_arg te a = ty := by
  cases a <;> first
    | exact UniSolver.set_sound h hs
    | exact (type_expect_sound h).symm

theorem type_builtin_args_sound {te : regenv} :
    ∀ (al : List (BuiltinArg reg)) (tyl : List Typ) {e e' : SolverEnv},
      type_builtin_args e al tyl = .ok e' → UniSolver.satisf te e' →
      al.map (type_of_builtin_arg te) = tyl := by
  intro al
  induction al with
  | nil =>
      intro tyl e e' h hs
      cases tyl with
      | nil => rfl
      | cons _ _ => simp [type_builtin_args] at h
  | cons a al ih =>
      intro tyl e e' h hs
      cases tyl with
      | nil => simp [type_builtin_args] at h
      | cons ty tyl =>
          simp only [type_builtin_args] at h
          obtain ⟨e₁, ha, hrest⟩ := Res.bind_inversion h
          simp only [List.map_cons, List.cons.injEq]
          exact ⟨type_builtin_arg_sound ha
            (type_builtin_args_incr al tyl hrest hs), ih tyl hrest hs⟩

theorem type_builtin_res_sound {te : regenv} {e e' : SolverEnv}
    {a : BuiltinRes reg} {ty : Typ}
    (h : type_builtin_res e a ty = .ok e') (hs : UniSolver.satisf te e') :
    type_of_builtin_res te a = ty := by
  cases a with
  | BR r => exact UniSolver.set_sound h hs
  | BR_none => exact (type_expect_sound h).symm
  | BR_splitlong hi lo => exact (type_expect_sound h).symm

private theorem type_builtin_inputs_incr {te : regenv} {e e' : SolverEnv}
    {ef : ExternalFunction} {args : List (BuiltinArg reg)}
    (h : type_builtin_inputs e ef args = .ok e')
    (hs : UniSolver.satisf te e') : UniSolver.satisf te e := by
  cases ef <;> simp only [type_builtin_inputs] at h <;> first
    | exact type_builtin_args_incr args _ h hs
    | (injection h with he; subst he; exact hs)

private theorem type_builtin_inputs_sound {te : regenv} {e e' : SolverEnv}
    {ef : ExternalFunction} {args : List (BuiltinArg reg)}
    (h : type_builtin_inputs e ef args = .ok e')
    (hs : UniSolver.satisf te e') :
    match ef with
    | .EF_annot _ _ _ | .EF_debug _ _ _ => True
    | _ => args.map (type_of_builtin_arg te) = proj_sig_args (ef_sig ef) := by
  cases ef <;> simp only [type_builtin_inputs] at h <;> first
    | exact type_builtin_args_sound args _ h hs
    | trivial

/-! ### Soundness of instruction constraint generation -/

theorem type_instr_incr {te : regenv} {f : RTL.Function} {e e' : SolverEnv}
    {i : Instruction} (h : type_instr f e i = .ok e')
    (hs : UniSolver.satisf te e') : UniSolver.satisf te e := by
  cases i with
  | Inop s =>
      simp only [type_instr] at h
      obtain ⟨u, hc, hret⟩ := Res.bind_inversion h
      injection hret with he
      subst he
      exact hs
  | Iop op args res s =>
      simp only [type_instr] at h
      obtain ⟨u, hc, h⟩ := Res.bind_inversion h
      by_cases hm : is_move op = true
      · rw [if_pos hm] at h
        cases args with
        | nil => simp at h
        | cons arg rest =>
            cases rest with
            | nil =>
                obtain ⟨⟨changed, e₁⟩, hmove, hret⟩ := Res.bind_inversion h
                injection hret with he
                subst he
                exact UniSolver.move_incr hmove hs
            | cons arg₂ rest => simp at h
      · rw [if_neg hm] at h
        generalize hop : type_of_operation op = tys at h
        obtain ⟨targs, tres⟩ := tys
        simp only at h
        obtain ⟨e₁, hargs, hres⟩ := Res.bind_inversion h
        exact UniSolver.set_list_incr args targs hargs
          (UniSolver.set_incr hres hs)
  | Iload chunk addr args dst s =>
      simp only [type_instr] at h
      obtain ⟨u, hc, h⟩ := Res.bind_inversion h
      obtain ⟨e₁, hargs, hdst⟩ := Res.bind_inversion h
      exact UniSolver.set_list_incr args (type_of_addressing addr) hargs
        (UniSolver.set_incr hdst hs)
  | Istore chunk addr args src s =>
      simp only [type_instr] at h
      obtain ⟨u, hc, h⟩ := Res.bind_inversion h
      obtain ⟨e₁, hargs, hsrc⟩ := Res.bind_inversion h
      exact UniSolver.set_list_incr args (type_of_addressing addr) hargs
        (UniSolver.set_incr hsrc hs)
  | Icall sig ros args res s =>
      simp only [type_instr] at h
      obtain ⟨u, hc, h⟩ := Res.bind_inversion h
      obtain ⟨e₁, hros, h⟩ := Res.bind_inversion h
      obtain ⟨e₂, hargs, hres⟩ := Res.bind_inversion h
      exact type_ros_incr hros
        (UniSolver.set_list_incr args (proj_sig_args sig) hargs
          (UniSolver.set_incr hres hs))
  | Itailcall sig ros args =>
      simp only [type_instr] at h
      obtain ⟨e₁, hros, h⟩ := Res.bind_inversion h
      obtain ⟨e₂, hargs, h⟩ := Res.bind_inversion h
      by_cases hsig : sig.sig_res = f.fn_sig.sig_res
      · rw [if_pos hsig] at h
        by_cases htc : tailcall_is_possible sig = true
        · rw [if_pos htc] at h
          injection h with he
          subst he
          exact type_ros_incr hros
            (UniSolver.set_list_incr args (proj_sig_args sig) hargs hs)
        · rw [if_neg htc] at h
          exact absurd h (by simp)
      · rw [if_neg hsig] at h
        exact absurd h (by simp)
  | Ibuiltin ef args res s =>
      simp only [type_instr] at h
      obtain ⟨u, hc, h⟩ := Res.bind_inversion h
      obtain ⟨e₁, hargs, hres⟩ := Res.bind_inversion h
      exact type_builtin_inputs_incr hargs (type_builtin_res_incr hres hs)
  | Icond cond args s₁ s₂ =>
      simp only [type_instr] at h
      obtain ⟨u₁, hc₁, h⟩ := Res.bind_inversion h
      obtain ⟨u₂, hc₂, hargs⟩ := Res.bind_inversion h
      exact UniSolver.set_list_incr args (type_of_condition cond) hargs hs
  | Ijumptable arg tbl =>
      simp only [type_instr] at h
      obtain ⟨u, hsucc, h⟩ := Res.bind_inversion h
      obtain ⟨e₁, harg, h⟩ := Res.bind_inversion h
      by_cases hbound : list_length_z tbl * 4 ≤ I32.max_unsigned
      · rw [if_pos hbound] at h
        injection h with he
        subst he
        exact UniSolver.set_incr harg hs
      · rw [if_neg hbound] at h
        exact absurd h (by simp)
  | Ireturn optres =>
      cases optres with
      | none =>
          simp only [type_instr] at h
          by_cases hv : f.fn_sig.sig_res = .Xvoid
          · rw [if_pos hv] at h
            injection h with he
            subst he
            exact hs
          · rw [if_neg hv] at h
            exact absurd h (by simp)
      | some r =>
          simp only [type_instr] at h
          by_cases hv : f.fn_sig.sig_res = .Xvoid
          · rw [if_pos hv] at h
            exact absurd h (by simp)
          · rw [if_neg hv] at h
            exact UniSolver.set_incr h hs

theorem type_instr_sound {te : regenv} {f : RTL.Function} {e e' : SolverEnv}
    {i : Instruction} (h : type_instr f e i = .ok e')
    (hs : UniSolver.satisf te e') : wt_instr f te i := by
  cases i with
  | Inop s =>
      simp only [type_instr] at h
      obtain ⟨u, hc, hret⟩ := Res.bind_inversion h
      exact .wt_Inop s (check_successor_sound hc)
  | Iop op args res s =>
      simp only [type_instr] at h
      obtain ⟨u, hc, h⟩ := Res.bind_inversion h
      by_cases hm : is_move op = true
      · rw [if_pos hm] at h
        have hop : op = .Omove := by
          cases op <;> simp [is_move] at hm ⊢
        cases args with
        | nil => simp at h
        | cons arg rest =>
            cases rest with
            | nil =>
                obtain ⟨⟨changed, e₁⟩, hmove, hret⟩ := Res.bind_inversion h
                injection hret with he
                subst he
                subst op
                exact .wt_Iopmove arg res s (UniSolver.move_sound hmove hs)
                  (check_successor_sound hc)
            | cons arg₂ rest => simp at h
      · rw [if_neg hm] at h
        generalize hop : type_of_operation op = tys at h
        obtain ⟨targs, tres⟩ := tys
        simp only at h
        obtain ⟨e₁, hargs, hres⟩ := Res.bind_inversion h
        apply wt_instr.wt_Iop op args res s
        · intro heq
          subst op
          exact hm rfl
        · rw [hop]
          exact UniSolver.set_list_sound args targs hargs
            (UniSolver.set_incr hres hs)
        · rw [hop]
          exact UniSolver.set_sound hres hs
        · exact check_successor_sound hc
  | Iload chunk addr args dst s =>
      simp only [type_instr] at h
      obtain ⟨u, hc, h⟩ := Res.bind_inversion h
      obtain ⟨e₁, hargs, hdst⟩ := Res.bind_inversion h
      exact .wt_Iload chunk addr args dst s
        (UniSolver.set_list_sound args (type_of_addressing addr) hargs
          (UniSolver.set_incr hdst hs))
        (UniSolver.set_sound hdst hs) (check_successor_sound hc)
  | Istore chunk addr args src s =>
      simp only [type_instr] at h
      obtain ⟨u, hc, h⟩ := Res.bind_inversion h
      obtain ⟨e₁, hargs, hsrc⟩ := Res.bind_inversion h
      exact .wt_Istore chunk addr args src s
        (UniSolver.set_list_sound args (type_of_addressing addr) hargs
          (UniSolver.set_incr hsrc hs))
        (UniSolver.set_sound hsrc hs) (check_successor_sound hc)
  | Icall sig ros args res s =>
      simp only [type_instr] at h
      obtain ⟨u, hc, h⟩ := Res.bind_inversion h
      obtain ⟨e₁, hros, h⟩ := Res.bind_inversion h
      obtain ⟨e₂, hargs, hres⟩ := Res.bind_inversion h
      cases ros <;> exact .wt_Icall sig _ args res s
          (type_ros_sound hros
            (UniSolver.set_list_incr args (proj_sig_args sig) hargs
              (UniSolver.set_incr hres hs)))
          (UniSolver.set_list_sound args (proj_sig_args sig) hargs
            (UniSolver.set_incr hres hs))
          (UniSolver.set_sound hres hs) (check_successor_sound hc)
  | Itailcall sig ros args =>
      simp only [type_instr] at h
      obtain ⟨e₁, hros, h⟩ := Res.bind_inversion h
      obtain ⟨e₂, hargs, h⟩ := Res.bind_inversion h
      by_cases hsig : sig.sig_res = f.fn_sig.sig_res
      · rw [if_pos hsig] at h
        by_cases htc : tailcall_is_possible sig = true
        · rw [if_pos htc] at h
          injection h with he
          subst he
          cases ros <;> exact .wt_Itailcall sig _ args
              (type_ros_sound hros
                (UniSolver.set_list_incr args (proj_sig_args sig) hargs hs))
              (UniSolver.set_list_sound args (proj_sig_args sig) hargs hs)
              hsig (tailcall_is_possible_correct sig htc)
        · rw [if_neg htc] at h
          exact absurd h (by simp)
      · rw [if_neg hsig] at h
        exact absurd h (by simp)
  | Ibuiltin ef args res s =>
      simp only [type_instr] at h
      obtain ⟨u, hc, h⟩ := Res.bind_inversion h
      obtain ⟨e₁, hargs, hres⟩ := Res.bind_inversion h
      cases ef <;> exact .wt_Ibuiltin _ args res s
          (type_builtin_inputs_sound hargs (type_builtin_res_incr hres hs))
          (type_builtin_res_sound hres hs) (check_successor_sound hc)
  | Icond cond args s₁ s₂ =>
      simp only [type_instr] at h
      obtain ⟨u₁, hc₁, h⟩ := Res.bind_inversion h
      obtain ⟨u₂, hc₂, hargs⟩ := Res.bind_inversion h
      exact .wt_Icond cond args s₁ s₂
        (UniSolver.set_list_sound args (type_of_condition cond) hargs hs)
        (check_successor_sound hc₁) (check_successor_sound hc₂)
  | Ijumptable arg tbl =>
      simp only [type_instr] at h
      obtain ⟨u, hsucc, h⟩ := Res.bind_inversion h
      obtain ⟨e₁, harg, h⟩ := Res.bind_inversion h
      by_cases hbound : list_length_z tbl * 4 ≤ I32.max_unsigned
      · rw [if_pos hbound] at h
        injection h with he
        subst he
        exact .wt_Ijumptable arg tbl (UniSolver.set_sound harg hs)
          (check_successors_sound hsucc) hbound
      · rw [if_neg hbound] at h
        exact absurd h (by simp)
  | Ireturn optres =>
      cases optres with
      | none =>
          simp only [type_instr] at h
          by_cases hv : f.fn_sig.sig_res = .Xvoid
          · exact .wt_Ireturn_none hv
          · rw [if_neg hv] at h
            exact absurd h (by simp)
      | some r =>
          simp only [type_instr] at h
          by_cases hv : f.fn_sig.sig_res = .Xvoid
          · rw [if_pos hv] at h
            exact absurd h (by simp)
          · rw [if_neg hv] at h
            exact .wt_Ireturn_some r (te r) hv (UniSolver.set_sound h hs) rfl

/-! ### Soundness of code and function checking -/

private theorem fold_type_code_error (f : RTL.Function) :
    ∀ (l : List (node × Instruction)) (err : Errmsg),
      l.foldl (fun re p => type_code_step f re p.1 p.2) (.error err) =
        .error err := by
  intro l
  induction l with
  | nil => intro err; rfl
  | cons p l ih =>
      intro err
      simp only [List.foldl_cons, type_code_step]
      exact ih err

private theorem fold_type_code_incr {te : regenv} {f : RTL.Function} :
    ∀ (l : List (node × Instruction)) (e e' : SolverEnv),
      l.foldl (fun re p => type_code_step f re p.1 p.2) (.ok e) = .ok e' →
      UniSolver.satisf te e' → UniSolver.satisf te e := by
  intro l
  induction l with
  | nil =>
      intro e e' h hs
      simp only [List.foldl_nil] at h
      injection h with he
      subst he
      exact hs
  | cons p l ih =>
      obtain ⟨pc, i⟩ := p
      intro e e' h hs
      simp only [List.foldl_cons] at h
      cases hi : type_instr f e i with
      | error err =>
          have hstep : type_code_step f (.ok e) pc i =
              .error (.MSG "At PC " :: .POS pc :: .MSG ": " :: err) := by
            simp [type_code_step, hi]
          rw [hstep, fold_type_code_error] at h
          exact absurd h (by simp)
      | ok e₁ =>
          have hstep : type_code_step f (.ok e) pc i = .ok e₁ := by
            simp [type_code_step, hi]
          rw [hstep] at h
          exact type_instr_incr hi (ih e₁ e' h hs)

private theorem fold_type_code_sound {te : regenv} {f : RTL.Function} :
    ∀ (l : List (node × Instruction)) (e e' : SolverEnv),
      l.foldl (fun re p => type_code_step f re p.1 p.2) (.ok e) = .ok e' →
      UniSolver.satisf te e' →
      ∀ pc i, (pc, i) ∈ l → wt_instr f te i := by
  intro l
  induction l with
  | nil =>
      intro e e' h hs pc i hmem
      simp at hmem
  | cons p l ih =>
      obtain ⟨k, instr⟩ := p
      intro e e' h hs
      simp only [List.foldl_cons] at h
      cases hi : type_instr f e instr with
      | error err =>
          have hstep : type_code_step f (.ok e) k instr =
              .error (.MSG "At PC " :: .POS k :: .MSG ": " :: err) := by
            simp [type_code_step, hi]
          rw [hstep, fold_type_code_error] at h
          exact absurd h (by simp)
      | ok e₁ =>
          have hstep : type_code_step f (.ok e) k instr = .ok e₁ := by
            simp [type_code_step, hi]
          rw [hstep] at h
          have hs₁ : UniSolver.satisf te e₁ :=
            fold_type_code_incr l e₁ e' h hs
          intro pc i hmem
          simp only [List.mem_cons, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | hmem
          · exact type_instr_sound hi hs₁
          · exact ih e₁ e' h hs pc i hmem

theorem type_code_sound {te : regenv} {f : RTL.Function} {e e' : SolverEnv}
    {pc : node} {i : Instruction} (hcode : type_code f e = .ok e')
    (hget : PTree.get pc f.fn_code = some i)
    (hs : UniSolver.satisf te e') : wt_instr f te i := by
  rw [type_code, PTree.fold_spec] at hcode
  exact fold_type_code_sound (PTree.elements f.fn_code) e e' hcode hs pc i
    (PTree.elements_correct f.fn_code pc i hget)

theorem type_function_correct {f : RTL.Function} {env : regenv}
    (h : type_function f = .ok env) : wt_function f env := by
  simp only [type_function] at h
  obtain ⟨e₁, hcode, h⟩ := Res.bind_inversion h
  obtain ⟨e₂, hparams, h⟩ := Res.bind_inversion h
  obtain ⟨te, hsolve, h⟩ := Res.bind_inversion h
  obtain ⟨u₁, hnorep, h⟩ := Res.bind_inversion h
  obtain ⟨u₂, hentry, hret⟩ := Res.bind_inversion h
  injection hret with he
  subst he
  have hsat₂ : UniSolver.satisf te e₂ := UniSolver.solve_sound hsolve
  have hsat₁ : UniSolver.satisf te e₁ :=
    UniSolver.set_list_incr f.fn_params (proj_sig_args f.fn_sig)
      hparams hsat₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact UniSolver.set_list_sound f.fn_params (proj_sig_args f.fn_sig)
      hparams hsat₂
  · unfold check_params_norepet at hnorep
    by_cases hp : f.fn_params.Nodup
    · exact hp
    · rw [if_neg hp] at hnorep
      exact absurd hnorep (by simp)
  · intro pc i hget
    exact type_code_sound hcode hget hsat₁
  · exact check_successor_sound hentry

/-! ## Completeness of type inference -/

theorem type_ros_complete {te : regenv} {ros : Sum reg Ident}
    {e : SolverEnv} (hs : UniSolver.satisf te e)
    (hty : match ros with | .inl r => te r = Tptr | .inr _ => True) :
    ∃ e', type_ros e ros = .ok e' ∧ UniSolver.satisf te e' := by
  cases ros with
  | inl r => exact UniSolver.set_complete hs hty
  | inr id => exact ⟨e, rfl, hs⟩

theorem check_successor_complete {f : RTL.Function} {s : node}
    (h : valid_successor f s) : check_successor f s = .ok () := by
  obtain ⟨i, hi⟩ := h
  simp [check_successor, hi]

theorem check_successors_complete {f : RTL.Function} {sl : List node}
    (h : ∀ s, s ∈ sl → valid_successor f s) :
    check_successors f sl = .ok () := by
  induction sl with
  | nil => rfl
  | cons s sl ih =>
      simp only [check_successors]
      rw [check_successor_complete (h s (List.mem_cons_self ..))]
      exact ih (fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))

theorem type_expect_complete (e : SolverEnv) (ty : Typ) :
    type_expect e ty ty = .ok e := by
  simp [type_expect]

theorem type_builtin_arg_complete {te : regenv} {a : BuiltinArg reg}
    {e : SolverEnv} (hs : UniSolver.satisf te e) :
    ∃ e', type_builtin_arg e a (type_of_builtin_arg te a) = .ok e' ∧
      UniSolver.satisf te e' := by
  cases a <;> first
    | exact UniSolver.set_complete hs rfl
    | exact ⟨e, type_expect_complete e _, hs⟩

theorem type_builtin_args_complete {te : regenv} :
    ∀ (al : List (BuiltinArg reg)) (e : SolverEnv),
      UniSolver.satisf te e →
      ∃ e', type_builtin_args e al (al.map (type_of_builtin_arg te)) = .ok e' ∧
        UniSolver.satisf te e' := by
  intro al
  induction al with
  | nil => intro e hs; exact ⟨e, rfl, hs⟩
  | cons a al ih =>
      intro e hs
      obtain ⟨e₁, ha, hs₁⟩ := type_builtin_arg_complete (a := a) hs
      obtain ⟨e₂, hrest, hs₂⟩ := ih e₁ hs₁
      refine ⟨e₂, ?_, hs₂⟩
      simp only [List.map_cons, type_builtin_args]
      rw [ha]
      exact hrest

theorem type_builtin_res_complete {te : regenv} {a : BuiltinRes reg}
    {e : SolverEnv} (hs : UniSolver.satisf te e) :
    ∃ e', type_builtin_res e a (type_of_builtin_res te a) = .ok e' ∧
      UniSolver.satisf te e' := by
  cases a with
  | BR r => exact UniSolver.set_complete hs rfl
  | BR_none => exact ⟨e, type_expect_complete e _, hs⟩
  | BR_splitlong hi lo => exact ⟨e, type_expect_complete e _, hs⟩

private theorem type_builtin_inputs_complete {te : regenv}
    {ef : ExternalFunction} {args : List (BuiltinArg reg)} {e : SolverEnv}
    (hs : UniSolver.satisf te e)
    (hty : match ef with
      | .EF_annot _ _ _ | .EF_debug _ _ _ => True
      | _ => args.map (type_of_builtin_arg te) = proj_sig_args (ef_sig ef)) :
    ∃ e', type_builtin_inputs e ef args = .ok e' ∧
      UniSolver.satisf te e' := by
  cases ef <;> simp only [type_builtin_inputs] at hty ⊢ <;> first
    | exact ⟨e, rfl, hs⟩
    | (obtain ⟨e', ha, hs'⟩ := type_builtin_args_complete args e hs
       refine ⟨e', ?_, hs'⟩
       rw [← hty]
       exact ha)

private theorem tailcall_possible_complete {sig : Signature}
    (h : tailcall_possible sig) : tailcall_is_possible sig = true := by
  rw [tailcall_is_possible, List.all_eq_true]
  intro l hl
  have ht := h l hl
  cases l <;> simp_all

theorem type_instr_complete {te : regenv} {f : RTL.Function}
    {e : SolverEnv} {i : Instruction} (hs : UniSolver.satisf te e)
    (hwt : wt_instr f te i) :
    ∃ e', type_instr f e i = .ok e' ∧ UniSolver.satisf te e' := by
  cases hwt with
  | wt_Inop s hsucc =>
      refine ⟨e, ?_, hs⟩
      simp [type_instr, check_successor_complete hsucc]
  | wt_Iopmove r₁ r s hty hsucc =>
      obtain ⟨changed, e', hmove, hs'⟩ :=
        UniSolver.move_complete hs hty
      refine ⟨e', ?_, hs'⟩
      simp [type_instr, check_successor_complete hsucc, is_move, hmove]
  | wt_Iop op args res s hne hargs hres hsucc =>
      obtain ⟨e₁, ha, hs₁⟩ :=
        UniSolver.set_list_complete args (type_of_operation op).1 e hs hargs
      obtain ⟨e₂, hr, hs₂⟩ := UniSolver.set_complete hs₁ hres
      have hm : is_move op ≠ true := by
        intro hm
        have : op = .Omove := by cases op <;> simp [is_move] at hm ⊢
        exact hne this
      refine ⟨e₂, ?_, hs₂⟩
      simp [type_instr, check_successor_complete hsucc, hm, ha, hr]
  | wt_Iload chunk addr args dst s hargs hdst hsucc =>
      obtain ⟨e₁, ha, hs₁⟩ :=
        UniSolver.set_list_complete args (type_of_addressing addr) e hs hargs
      obtain ⟨e₂, hd, hs₂⟩ := UniSolver.set_complete hs₁ hdst
      refine ⟨e₂, ?_, hs₂⟩
      simp [type_instr, check_successor_complete hsucc, ha, hd]
  | wt_Istore chunk addr args src s hargs hsrc hsucc =>
      obtain ⟨e₁, ha, hs₁⟩ :=
        UniSolver.set_list_complete args (type_of_addressing addr) e hs hargs
      obtain ⟨e₂, hr, hs₂⟩ := UniSolver.set_complete hs₁ hsrc
      refine ⟨e₂, ?_, hs₂⟩
      simp [type_instr, check_successor_complete hsucc, ha, hr]
  | wt_Icall sig ros args res s hros hargs hres hsucc =>
      obtain ⟨e₁, hro, hs₁⟩ := type_ros_complete hs hros
      obtain ⟨e₂, ha, hs₂⟩ :=
        UniSolver.set_list_complete args (proj_sig_args sig) e₁ hs₁ hargs
      obtain ⟨e₃, hr, hs₃⟩ := UniSolver.set_complete hs₂ hres
      refine ⟨e₃, ?_, hs₃⟩
      simp [type_instr, check_successor_complete hsucc, hro, ha, hr]
  | wt_Itailcall sig ros args hros hargs hsig htc =>
      obtain ⟨e₁, hro, hs₁⟩ := type_ros_complete hs hros
      obtain ⟨e₂, ha, hs₂⟩ :=
        UniSolver.set_list_complete args (proj_sig_args sig) e₁ hs₁ hargs
      refine ⟨e₂, ?_, hs₂⟩
      simp [type_instr, hro, ha, hsig, tailcall_possible_complete htc]
  | wt_Ibuiltin ef args res s hargs hres hsucc =>
      obtain ⟨e₁, ha, hs₁⟩ := type_builtin_inputs_complete hs hargs
      obtain ⟨e₂, hr, hs₂⟩ := type_builtin_res_complete (a := res) hs₁
      rw [hres] at hr
      refine ⟨e₂, ?_, hs₂⟩
      simp [type_instr, check_successor_complete hsucc, ha, hr]
  | wt_Icond cond args s₁ s₂ hargs hsucc₁ hsucc₂ =>
      obtain ⟨e₁, ha, hs₁⟩ :=
        UniSolver.set_list_complete args (type_of_condition cond) e hs hargs
      refine ⟨e₁, ?_, hs₁⟩
      simp [type_instr, check_successor_complete hsucc₁,
        check_successor_complete hsucc₂, ha]
  | wt_Ijumptable arg tbl harg hsucc hbound =>
      obtain ⟨e₁, ha, hs₁⟩ := UniSolver.set_complete hs harg
      refine ⟨e₁, ?_, hs₁⟩
      simp [type_instr, check_successors_complete hsucc, ha, hbound]
  | wt_Ireturn_none hvoid =>
      exact ⟨e, by simp [type_instr, hvoid], hs⟩
  | wt_Ireturn_some arg ty hnotvoid harg hty =>
      obtain ⟨e', hr, hs'⟩ := UniSolver.set_complete hs harg
      exact ⟨e', by simp [type_instr, hnotvoid, hr], hs'⟩

private theorem fold_type_code_complete {te : regenv} {f : RTL.Function} :
    ∀ (l : List (node × Instruction)) (e : SolverEnv),
      UniSolver.satisf te e →
      (∀ pc i, (pc, i) ∈ l → wt_instr f te i) →
      ∃ e',
        l.foldl (fun re p => type_code_step f re p.1 p.2) (.ok e) = .ok e' ∧
        UniSolver.satisf te e' := by
  intro l
  induction l with
  | nil =>
      intro e hs hwt
      exact ⟨e, rfl, hs⟩
  | cons p l ih =>
      obtain ⟨pc, instr⟩ := p
      intro e hs hwt
      have hwti : wt_instr f te instr :=
        hwt pc instr (List.mem_cons_self ..)
      obtain ⟨e₁, hi, hs₁⟩ := type_instr_complete hs hwti
      obtain ⟨e₂, hrest, hs₂⟩ := ih e₁ hs₁
        (fun pc' i' hmem => hwt pc' i' (List.mem_cons_of_mem _ hmem))
      refine ⟨e₂, ?_, hs₂⟩
      simp only [List.foldl_cons]
      have hstep : type_code_step f (.ok e) pc instr = .ok e₁ := by
        simp [type_code_step, hi]
      rw [hstep]
      exact hrest

theorem type_code_complete {te : regenv} {f : RTL.Function}
    {e : SolverEnv}
    (hwt : ∀ pc i, PTree.get pc f.fn_code = some i → wt_instr f te i)
    (hs : UniSolver.satisf te e) :
    ∃ e', type_code f e = .ok e' ∧ UniSolver.satisf te e' := by
  rw [type_code, PTree.fold_spec]
  exact fold_type_code_complete (PTree.elements f.fn_code) e hs
    (fun pc i hmem => hwt pc i
      (PTree.elements_complete f.fn_code pc i hmem))

theorem type_function_complete {f : RTL.Function} {te : regenv}
    (hwt : wt_function f te) : ∃ te', type_function f = .ok te' := by
  obtain ⟨e₁, hcode, hs₁⟩ :=
    type_code_complete hwt.wt_instrs (UniSolver.satisf_initial te)
  obtain ⟨e₂, hparams, hs₂⟩ :=
    UniSolver.set_list_complete f.fn_params (proj_sig_args f.fn_sig) e₁
      hs₁ hwt.wt_params
  obtain ⟨te', hsolve⟩ := UniSolver.solve_complete hs₂
  refine ⟨te', ?_⟩
  simp [type_function, hcode, hparams, hsolve, check_params_norepet,
    hwt.wt_norepet, check_successor_complete hwt.wt_entrypoint]

/-! ## Type preservation during evaluation -/

/-- Every value in a register state has its statically assigned type. -/
def wt_regset (env : regenv) (rs : regset) : Prop :=
  ∀ r, Val.has_type (rs # r) (env r)

theorem wt_regset_assign {env : regenv} {rs : regset} {v : Val} {r : reg}
    (hrs : wt_regset env rs) (hv : Val.has_type v (env r)) :
    wt_regset env (rs # r <- v) := by
  intro r'
  rw [Regmap.gsspec]
  by_cases heq : r' = r
  · rw [if_pos heq]
    subst r'
    exact hv
  · rw [if_neg heq]
    exact hrs r'

theorem wt_regset_list {env : regenv} {rs : regset}
    (hrs : wt_regset env rs) : ∀ rl,
    Val.has_type_list (rs ## rl) (rl.map env) := by
  intro rl
  induction rl with
  | nil => trivial
  | cons r rl ih => exact ⟨hrs r, ih⟩

theorem wt_regset_setres {env : regenv} {rs : regset} {v : Val}
    {res : BuiltinRes reg} (hrs : wt_regset env rs)
    (hv : Val.has_type v (type_of_builtin_res env res)) :
    wt_regset env (regmap_setres res v rs) := by
  cases res with
  | BR r => exact wt_regset_assign hrs hv
  | BR_none => exact hrs
  | BR_splitlong hi lo => exact hrs

theorem wt_init_regs {env : regenv} : ∀ (rl : List reg) (args : List Val),
    Val.has_type_list args (rl.map env) → wt_regset env (init_regs args rl) := by
  intro rl
  induction rl with
  | nil =>
      intro args hargs
      cases args with
      | nil =>
          intro r
          simp [init_regs, Val.has_type]
      | cons v vs => exact False.elim hargs
  | cons r rl ih =>
      intro args hargs
      cases args with
      | nil => exact False.elim hargs
      | cons v vs =>
          exact wt_regset_assign (ih vs hargs.2) hargs.1

theorem wt_exec_Iop (ge : RTL.genv) {env : regenv}
    {f : RTL.Function} {sp : Val} {op : Operation} {args : List reg}
    {res : reg} {s : node} {rs : regset} {m : Mem} {v : Val}
    (hwt : wt_instr f env (.Iop op args res s))
    (heval : eval_operation ge sp op (rs ## args) m = some v)
    (hrs : wt_regset env rs) : wt_regset env (rs # res <- v) := by
  cases hwt with
  | wt_Iopmove r₁ r s hty hsucc =>
      change some (rs # r₁) = some v at heval
      injection heval with heq
      subst heq
      apply wt_regset_assign hrs
      rw [hty]
      exact hrs r₁
  | wt_Iop op args res s hne hargs hres hsucc =>
      apply wt_regset_assign hrs
      rw [hres]
      exact type_of_operation_sound ge op (rs ## args) sp v m hne heval

theorem wt_exec_Iload {env : regenv} {f : RTL.Function}
    {chunk : MemoryChunk} {addr : Addressing} {args : List reg}
    {dst : reg} {s : node} {m : Mem} {a v : Val} {rs : regset}
    (hwt : wt_instr f env (.Iload chunk addr args dst s))
    (hload : Mem.loadv chunk m a = some v) (hrs : wt_regset env rs) :
    wt_regset env (rs # dst <- v) := by
  cases hwt with
  | wt_Iload chunk addr args dst s hargs hdst hsucc =>
      cases a with
      | Vptr b ofs =>
          apply wt_regset_assign hrs
          rw [hdst]
          exact Mem.load_type m chunk b (POfs.unsigned ofs) v
            (Mem.loadv_load chunk b ofs v m hload)
      | Vundef => simp [Mem.loadv] at hload
      | Vint n => simp [Mem.loadv] at hload
      | Vlong n => simp [Mem.loadv] at hload
      | Vfloat n => simp [Mem.loadv] at hload
      | Vsingle n => simp [Mem.loadv] at hload

theorem wt_exec_Ibuiltin [ExternalCalls] {env : regenv} {f : RTL.Function}
    {ef : ExternalFunction} {ge : Senv.T} {args : List (BuiltinArg reg)}
    {res : BuiltinRes reg} {s : node} {vargs : List Val} {m : Mem}
    {t : Trace} {vres : Val} {m' : Mem} {rs : regset}
    (hwt : wt_instr f env (.Ibuiltin ef args res s))
    (hext : external_call ef ge vargs m t vres m')
    (hrs : wt_regset env rs) :
    wt_regset env (regmap_setres res vres rs) := by
  cases hwt with
  | wt_Ibuiltin ef args res s hargs hres hsucc =>
      apply wt_regset_setres hrs
      rw [hres]
      exact external_call_well_typed hext

theorem wt_instr_at {f : RTL.Function} {env : regenv} {pc : node}
    {i : Instruction} (hwt : wt_function f env)
    (hcode : PTree.get pc f.fn_code = some i) : wt_instr f env i :=
  hwt.wt_instrs pc i hcode

/-- Typing of suspended caller frames, indexed by the signature of the
    currently executing function. -/
inductive wt_stackframes : List Stackframe → Signature → Prop where
  | wt_stackframes_nil (sg : Signature) (hres : sg.sig_res = .Xint) :
      wt_stackframes [] sg
  | wt_stackframes_cons (s : List Stackframe) (res : reg) (f : RTL.Function) (sp : Val)
      (pc : node) (rs : regset) (env : regenv) (sg : Signature)
      (hfun : wt_function f env) (hrs : wt_regset env rs)
      (hres : env res = proj_sig_res sg)
      (hstack : wt_stackframes s f.fn_sig) :
      wt_stackframes (.Stackframe res f sp pc rs :: s) sg

/-- Semantic states whose register files and call stack respect RTL types. -/
inductive wt_state : State → Prop where
  | wt_state_intro (s : List Stackframe) (f : RTL.Function) (sp : Val) (pc : node)
      (rs : regset) (m : Mem) (env : regenv)
      (hstack : wt_stackframes s f.fn_sig)
      (hfun : wt_function f env) (hrs : wt_regset env rs) :
      wt_state (.State s f sp pc rs m)
  | wt_state_call (s : List Stackframe) (f : fundef) (args : List Val) (m : Mem)
      (hstack : wt_stackframes s (funsig f)) (hfun : wt_fundef f)
      (hargs : Val.has_type_list args (proj_sig_args (funsig f))) :
      wt_state (.Callstate s f args m)
  | wt_state_return (s : List Stackframe) (v : Val) (m : Mem) (sg : Signature)
      (hstack : wt_stackframes s sg)
      (hv : Val.has_type v (proj_sig_res sg)) :
      wt_state (.Returnstate s v m)

theorem wt_stackframes_change_sig {s : List Stackframe} {sg₁ sg₂ : Signature}
    (hres : sg₁.sig_res = sg₂.sig_res)
    (hstack : wt_stackframes s sg₁) : wt_stackframes s sg₂ := by
  cases hstack with
  | wt_stackframes_nil sg h =>
      apply wt_stackframes.wt_stackframes_nil
      rw [← hres]
      exact h
  | wt_stackframes_cons s res f sp pc rs env sg hfun hrs hty hstack =>
      apply wt_stackframes.wt_stackframes_cons s res f sp pc rs env sg₂ hfun hrs
      · rw [proj_sig_res, ← hres]
        exact hty
      · exact hstack

private theorem wt_return_value {f : RTL.Function} {env : regenv}
    {result : Option reg} {rs : regset}
    (hwt : wt_instr f env (.Ireturn result)) (hrs : wt_regset env rs) :
    Val.has_type (regmap_optget result .Vundef rs) (proj_sig_res f.fn_sig) := by
  cases hwt with
  | wt_Ireturn_none hvoid => simp [regmap_optget, Val.has_type]
  | wt_Ireturn_some arg ty hnotvoid harg hty =>
      simp only [regmap_optget]
      rw [← harg]
      exact hrs arg

private theorem wt_find_function (p : RTL.program) (hwtp : wt_program p)
    {ros : Sum reg Ident} {rs : regset} {fd : fundef}
    (hfind : find_function (Genv.globalenv p) ros rs = some fd) :
    wt_fundef fd := by
  cases ros with
  | inl r =>
      exact Genv.find_funct_prop wt_fundef p hwtp
        (by simpa [find_function] using hfind)
  | inr id =>
      simp only [find_function] at hfind
      cases hs : Genv.find_symbol (Genv.globalenv p) id with
      | none => simp [hs] at hfind
      | some b =>
          rw [hs] at hfind
          exact Genv.find_funct_ptr_prop wt_fundef p hwtp hfind

section SubjectReduction

variable [ExternalCalls]

/-- One RTL step preserves the register and stack typing invariant. -/
theorem subject_reduction (p : RTL.program) (hwtp : wt_program p)
    {st₁ st₂ : State} {t : Trace}
    (hstep : Step (Genv.globalenv p) st₁ t st₂)
    (hstate : wt_state st₁) : wt_state st₂ := by
  cases hstep with
  | exec_Inop s f sp pc rs m pc' hcode =>
      cases hstate with
      | wt_state_intro =>
          rename_i env hfun hstack hrs
          exact .wt_state_intro s f sp pc' rs m env hstack hfun hrs
  | exec_Iop s f sp pc rs m op args res pc' v hcode heval =>
      cases hstate with
      | wt_state_intro =>
          rename_i env hfun hstack hrs
          exact .wt_state_intro s f sp pc' (rs # res <- v) m env hstack hfun
            (wt_exec_Iop (Genv.globalenv p) (wt_instr_at hfun hcode)
              heval hrs)
  | exec_Iload s f sp pc rs m chunk addr args dst pc' a v hcode haddr hload =>
      cases hstate with
      | wt_state_intro =>
          rename_i env hfun hstack hrs
          exact .wt_state_intro s f sp pc' (rs # dst <- v) m env hstack hfun
            (wt_exec_Iload (wt_instr_at hfun hcode) hload hrs)
  | exec_Istore s f sp pc rs m chunk addr args src pc' a m' hcode haddr hstore =>
      cases hstate with
      | wt_state_intro =>
          rename_i env hfun hstack hrs
          exact .wt_state_intro s f sp pc' rs m' env hstack hfun hrs
  | exec_Icall s f sp pc rs m sig ros args res pc' fd hcode hfind hsig =>
      cases hstate with
      | wt_state_intro =>
          rename_i env hfun hstack hrs
          have hwti := wt_instr_at hfun hcode
          cases hwti with
          | wt_Icall sig ros args res pc' hros hargs hres hsucc =>
              have hres' : env res = proj_sig_res (funsig fd) := by
                rw [hsig]
                exact hres
              have hvargs :
                  Val.has_type_list (rs ## args) (proj_sig_args (funsig fd)) := by
                rw [hsig, ← hargs]
                exact wt_regset_list hrs args
              exact .wt_state_call
                (.Stackframe res f sp pc' rs :: s) fd (rs ## args) m
                (.wt_stackframes_cons s res f sp pc' rs env (funsig fd)
                  hfun hrs hres' hstack)
                (wt_find_function p hwtp hfind) hvargs
  | exec_Itailcall s f stackBlock pc rs m sig ros args fd m' hcode hfind hsig
      hfree =>
      cases hstate with
      | wt_state_intro =>
          rename_i env hfun hstack hrs
          have hwti := wt_instr_at hfun hcode
          cases hwti with
          | wt_Itailcall sig ros args hros hargs hres htc =>
              have hstack' : wt_stackframes s (funsig fd) := by
                apply wt_stackframes_change_sig _ hstack
                rw [hsig]
                exact hres.symm
              have hvargs :
                  Val.has_type_list (rs ## args) (proj_sig_args (funsig fd)) := by
                rw [hsig, ← hargs]
                exact wt_regset_list hrs args
              exact .wt_state_call s fd (rs ## args) m' hstack'
                (wt_find_function p hwtp hfind) hvargs
  | exec_Ibuiltin s f sp pc rs m ef args res pc' vargs t vres m' hcode hargs
      hext =>
      cases hstate with
      | wt_state_intro =>
          rename_i env hfun hstack hrs
          exact .wt_state_intro s f sp pc' (regmap_setres res vres rs) m' env
            hstack hfun
            (wt_exec_Ibuiltin (wt_instr_at hfun hcode) hext hrs)
  | exec_Icond s f sp pc rs m cond args ifso ifnot b pc' hcode heval hpc =>
      cases hstate with
      | wt_state_intro =>
          rename_i env hfun hstack hrs
          exact .wt_state_intro s f sp pc' rs m env hstack hfun hrs
  | exec_Ijumptable s f sp pc rs m arg table n pc' hcode harg hnth =>
      cases hstate with
      | wt_state_intro =>
          rename_i env hfun hstack hrs
          exact .wt_state_intro s f sp pc' rs m env hstack hfun hrs
  | exec_Ireturn s f stackBlock pc rs m result m' hcode hfree =>
      cases hstate with
      | wt_state_intro =>
          rename_i env hfun hstack hrs
          exact .wt_state_return s (regmap_optget result .Vundef rs) m'
            f.fn_sig hstack (wt_return_value (wt_instr_at hfun hcode) hrs)
  | exec_function_internal s f args m m' stackBlock hargs halloc =>
      cases hstate with
      | wt_state_call =>
          rename_i hfd hstack hargtypes
          cases hfd with
          | wt_function_internal f env hfun =>
              have hparams :
                  Val.has_type_list args (f.fn_params.map env) := by
                rw [hfun.wt_params]
                exact hargtypes
              exact .wt_state_intro s f (.Vptr stackBlock POfs.zero) f.fn_entrypoint
                (init_regs args f.fn_params) m' env hstack hfun
                (wt_init_regs f.fn_params args hparams)
  | exec_function_external s ef args res t m m' hext =>
      cases hstate with
      | wt_state_call =>
          rename_i hfun hstack hargs
          exact .wt_state_return s res m' (ef_sig ef) hstack
            (external_call_well_typed hext)
  | exec_return res f sp pc rs s vres m =>
      cases hstate with
      | wt_state_return =>
          rename_i sg hstack hv
          cases hstack with
          | wt_stackframes_cons s res f sp pc rs env sg hfun hrs hres hstack =>
              exact .wt_state_intro s f sp pc (rs # res <- vres) m env hstack hfun
                (wt_regset_assign hrs (by rw [hres]; exact hv))

end SubjectReduction

theorem wt_initial_state (p : RTL.program) (hwtp : wt_program p)
    {st : State} (hinit : InitialState p st) : wt_state st := by
  cases hinit with
  | initial_state_intro b f m₀ hmem hsymbol hfun hsig =>
      exact .wt_state_call [] f [] m₀
        (.wt_stackframes_nil (funsig f) (by rw [hsig]; rfl))
        (Genv.find_funct_ptr_prop wt_fundef p hwtp hfun)
        (by rw [hsig]; trivial)

theorem wt_instr_inv {s : List Stackframe} {f : RTL.Function} {sp : Val}
    {pc : node} {rs : regset} {m : Mem} {i : Instruction}
    (hstate : wt_state (.State s f sp pc rs m))
    (hcode : PTree.get pc f.fn_code = some i) :
    ∃ env, wt_instr f env i ∧ wt_regset env rs := by
  cases hstate with
  | wt_state_intro =>
      rename_i env hfun hstack hrs
      exact ⟨env, wt_instr_at hfun hcode, hrs⟩

end RTLtyping
end LCC
