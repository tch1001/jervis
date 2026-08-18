/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Cminortyping.v`.

  This file infers types for Cminor locals with `UniSolver`, gives the
  relational typing specification, and proves the executable checker sound.
-/
import LCC.Backend.Cminor
import LCC.Common.Unityping

namespace LCC
namespace Cminortyping

open Cminor

/-! ## Type inference -/

/-- `Cminortyping.type_constant`. -/
def type_constant : Constant → Typ
  | .Ointconst _ => .Tint
  | .Ofloatconst _ => .Tfloat
  | .Osingleconst _ => .Tsingle
  | .Olongconst _ => .Tlong
  | .Oaddrsymbol _ _ => Tptr
  | .Oaddrstack _ => Tptr

/-- `Cminortyping.type_unop`. -/
def type_unop : UnaryOperation → Typ × Typ
  | .Ocast8unsigned | .Ocast8signed | .Ocast16unsigned | .Ocast16signed
  | .Onegint | .Onotint => (.Tint, .Tint)
  | .Onegf | .Oabsf => (.Tfloat, .Tfloat)
  | .Onegfs | .Oabsfs => (.Tsingle, .Tsingle)
  | .Osingleoffloat => (.Tfloat, .Tsingle)
  | .Ofloatofsingle => (.Tsingle, .Tfloat)
  | .Ointoffloat | .Ointuoffloat => (.Tfloat, .Tint)
  | .Ofloatofint | .Ofloatofintu => (.Tint, .Tfloat)
  | .Ointofsingle | .Ointuofsingle => (.Tsingle, .Tint)
  | .Osingleofint | .Osingleofintu => (.Tint, .Tsingle)
  | .Onegl | .Onotl => (.Tlong, .Tlong)
  | .Ointoflong => (.Tlong, .Tint)
  | .Olongofint | .Olongofintu => (.Tint, .Tlong)
  | .Olongoffloat | .Olonguoffloat => (.Tfloat, .Tlong)
  | .Ofloatoflong | .Ofloatoflongu => (.Tlong, .Tfloat)
  | .Olongofsingle | .Olonguofsingle => (.Tsingle, .Tlong)
  | .Osingleoflong | .Osingleoflongu => (.Tlong, .Tsingle)

/-- `Cminortyping.type_binop`. -/
def type_binop : BinaryOperation → Typ × Typ × Typ
  | .Oadd | .Osub | .Omul | .Odiv | .Odivu | .Omod | .Omodu
  | .Oand | .Oor | .Oxor | .Oshl | .Oshr | .Oshru => (.Tint, .Tint, .Tint)
  | .Oaddf | .Osubf | .Omulf | .Odivf => (.Tfloat, .Tfloat, .Tfloat)
  | .Oaddfs | .Osubfs | .Omulfs | .Odivfs => (.Tsingle, .Tsingle, .Tsingle)
  | .Oaddl | .Osubl | .Omull | .Odivl | .Odivlu | .Omodl | .Omodlu
  | .Oandl | .Oorl | .Oxorl => (.Tlong, .Tlong, .Tlong)
  | .Oshll | .Oshrl | .Oshrlu => (.Tlong, .Tint, .Tlong)
  | .Ocmp _ | .Ocmpu _ => (.Tint, .Tint, .Tint)
  | .Ocmpf _ => (.Tfloat, .Tfloat, .Tint)
  | .Ocmpfs _ => (.Tsingle, .Tsingle, .Tint)
  | .Ocmpl _ | .Ocmplu _ => (.Tlong, .Tlong, .Tint)

/-- The unification environment used while checking a function. -/
abbrev SolverEnv := UniSolver.Typenv Typ

/-- `Cminortyping.expect`. -/
def expect (e : SolverEnv) (t₁ t₂ : Typ) : Res SolverEnv :=
  if t₁ = t₂ then .ok e else .error (msg "type mismatch")

/-- `Cminortyping.type_expr`. -/
def type_expr : SolverEnv → Expr → Typ → Res SolverEnv
  | e, .Evar id, t => UniSolver.set e id t
  | e, .Econst c, t => expect e (type_constant c) t
  | e, .Eunop op a, t => do
      let (targ, tres) := type_unop op
      let e₁ ← type_expr e a targ
      expect e₁ tres t
  | e, .Ebinop op a₁ a₂, t => do
      let (targ₁, targ₂, tres) := type_binop op
      let e₁ ← type_expr e a₁ targ₁
      let e₂ ← type_expr e₁ a₂ targ₂
      expect e₂ tres t
  | e, .Eload chunk a, t => do
      let e₁ ← type_expr e a Tptr
      expect e₁ (type_of_chunk chunk) t

/-- `Cminortyping.type_exprlist`. -/
def type_exprlist : SolverEnv → List Expr → List Typ → Res SolverEnv
  | e, [], [] => .ok e
  | e, a :: al, t :: tl => do
      let e₁ ← type_expr e a t
      type_exprlist e₁ al tl
  | _, _, _ => .error (msg "arity mismatch")

/-- `Cminortyping.type_assign`. -/
def type_assign (e : SolverEnv) (id : Ident) : Expr → Res SolverEnv
  | .Evar id' => do
      let (_, e₁) ← UniSolver.move e id id'
      .ok e₁
  | .Econst c => UniSolver.set e id (type_constant c)
  | .Eunop op a => do
      let (targ, tres) := type_unop op
      let e₁ ← type_expr e a targ
      UniSolver.set e₁ id tres
  | .Ebinop op a₁ a₂ => do
      let (targ₁, targ₂, tres) := type_binop op
      let e₁ ← type_expr e a₁ targ₁
      let e₂ ← type_expr e₁ a₂ targ₂
      UniSolver.set e₂ id tres
  | .Eload chunk a => do
      let e₁ ← type_expr e a Tptr
      UniSolver.set e₁ id (type_of_chunk chunk)

/-- `Cminortyping.opt_set`. -/
def opt_set (e : SolverEnv) (dst : Option Ident) (ty : Typ) : Res SolverEnv :=
  match dst with
  | none => .ok e
  | some id => UniSolver.set e id ty

/-- `Cminortyping.type_stmt`. -/
def type_stmt (tret : Xtype) : SolverEnv → Stmt → Res SolverEnv
  | e, .Sskip => .ok e
  | e, .Sassign id a => type_assign e id a
  | e, .Sstore chunk a₁ a₂ => do
      let e₁ ← type_expr e a₁ Tptr
      type_expr e₁ a₂ (type_of_chunk chunk)
  | e, .Scall dst sg fn args => do
      let e₁ ← type_expr e fn Tptr
      let e₂ ← type_exprlist e₁ args (proj_sig_args sg)
      opt_set e₂ dst (proj_sig_res sg)
  | e, .Stailcall sg fn args =>
      if sg.sig_res = tret then do
        let e₁ ← type_expr e fn Tptr
        type_exprlist e₁ args (proj_sig_args sg)
      else Res.assertionFailed
  | e, .Sbuiltin dst ef args => do
      let sg := ef_sig ef
      let e₁ ← type_exprlist e args (proj_sig_args sg)
      opt_set e₁ dst (proj_sig_res sg)
  | e, .Sseq s₁ s₂ => do
      let e₁ ← type_stmt tret e s₁
      type_stmt tret e₁ s₂
  | e, .Sifthenelse a s₁ s₂ => do
      let e₁ ← type_expr e a .Tint
      let e₂ ← type_stmt tret e₁ s₁
      type_stmt tret e₂ s₂
  | e, .Sloop s => type_stmt tret e s
  | e, .Sblock s => type_stmt tret e s
  | e, .Sexit _ => .ok e
  | e, .Sswitch isLong a _ _ =>
      type_expr e a (if isLong then .Tlong else .Tint)
  | e, .Sreturn none => .ok e
  | e, .Sreturn (some a) => type_expr e a (proj_xtype tret)
  | e, .Slabel _ s => type_stmt tret e s
  | e, .Sgoto _ => .ok e

/-- `Cminortyping.typenv`. -/
abbrev Typenv := Ident → Typ

/-- `Cminortyping.type_function`. -/
def type_function (f : Function) : Res Typenv := do
  let e₁ ← UniSolver.set_list (UniSolver.initial (T := Typ))
    f.fn_params (proj_sig_args f.fn_sig)
  let e₂ ← type_stmt f.fn_sig.sig_res e₁ f.fn_body
  UniSolver.solve e₂

/-! ## Relational specification -/

/-- `Cminortyping.wt_expr`. -/
inductive wt_expr (env : Typenv) : Expr → Typ → Prop where
  | wt_Evar (id : Ident) : wt_expr env (.Evar id) (env id)
  | wt_Econst (c : Constant) : wt_expr env (.Econst c) (type_constant c)
  | wt_Eunop (op : UnaryOperation) (a : Expr) (targ tres : Typ) :
      type_unop op = (targ, tres) → wt_expr env a targ →
      wt_expr env (.Eunop op a) tres
  | wt_Ebinop (op : BinaryOperation) (a₁ a₂ : Expr)
      (targ₁ targ₂ tres : Typ) :
      type_binop op = (targ₁, targ₂, tres) →
      wt_expr env a₁ targ₁ → wt_expr env a₂ targ₂ →
      wt_expr env (.Ebinop op a₁ a₂) tres
  | wt_Eload (chunk : MemoryChunk) (a : Expr) :
      wt_expr env a Tptr → wt_expr env (.Eload chunk a) (type_of_chunk chunk)

/-- `Cminortyping.wt_opt_assign`. -/
def wt_opt_assign (env : Typenv) (dst : Option Ident) (ty : Xtype) : Prop :=
  match dst with
  | some id => proj_xtype ty = env id
  | none => True

/-- `Cminortyping.wt_stmt`. -/
inductive wt_stmt (env : Typenv) (tret : Xtype) : Stmt → Prop where
  | wt_Sskip : wt_stmt env tret .Sskip
  | wt_Sassign (id : Ident) (a : Expr) :
      wt_expr env a (env id) → wt_stmt env tret (.Sassign id a)
  | wt_Sstore (chunk : MemoryChunk) (a₁ a₂ : Expr) :
      wt_expr env a₁ Tptr → wt_expr env a₂ (type_of_chunk chunk) →
      wt_stmt env tret (.Sstore chunk a₁ a₂)
  | wt_Scall (dst : Option Ident) (sg : Signature) (fn : Expr) (args : List Expr) :
      wt_expr env fn Tptr → ListForall2 (wt_expr env) args (proj_sig_args sg) →
      wt_opt_assign env dst sg.sig_res → wt_stmt env tret (.Scall dst sg fn args)
  | wt_Stailcall (sg : Signature) (fn : Expr) (args : List Expr) :
      wt_expr env fn Tptr → ListForall2 (wt_expr env) args (proj_sig_args sg) →
      sg.sig_res = tret → wt_stmt env tret (.Stailcall sg fn args)
  | wt_Sbuiltin (dst : Option Ident) (ef : ExternalFunction) (args : List Expr) :
      ListForall2 (wt_expr env) args (proj_sig_args (ef_sig ef)) →
      wt_opt_assign env dst (ef_sig ef).sig_res →
      wt_stmt env tret (.Sbuiltin dst ef args)
  | wt_Sseq (s₁ s₂ : Stmt) :
      wt_stmt env tret s₁ → wt_stmt env tret s₂ →
      wt_stmt env tret (.Sseq s₁ s₂)
  | wt_Sifthenelse (a : Expr) (s₁ s₂ : Stmt) :
      wt_expr env a .Tint → wt_stmt env tret s₁ → wt_stmt env tret s₂ →
      wt_stmt env tret (.Sifthenelse a s₁ s₂)
  | wt_Sloop (s : Stmt) : wt_stmt env tret s → wt_stmt env tret (.Sloop s)
  | wt_Sblock (s : Stmt) : wt_stmt env tret s → wt_stmt env tret (.Sblock s)
  | wt_Sexit (n : Nat) : wt_stmt env tret (.Sexit n)
  | wt_Sswitch (isLong : Bool) (a : Expr) (tbl : List (Int × Nat)) (dfl : Nat) :
      wt_expr env a (if isLong then .Tlong else .Tint) →
      wt_stmt env tret (.Sswitch isLong a tbl dfl)
  | wt_Sreturn_none : wt_stmt env tret (.Sreturn none)
  | wt_Sreturn_some (a : Expr) :
      wt_expr env a (proj_xtype tret) → wt_stmt env tret (.Sreturn (some a))
  | wt_Slabel (lbl : Label) (s : Stmt) :
      wt_stmt env tret s → wt_stmt env tret (.Slabel lbl s)
  | wt_Sgoto (lbl : Label) : wt_stmt env tret (.Sgoto lbl)

/-- `Cminortyping.wt_function`. -/
inductive wt_function (env : Typenv) (f : Function) : Prop where
  | intro : type_function f = .ok env →
      f.fn_params.map env = proj_sig_args f.fn_sig →
      wt_stmt env f.fn_sig.sig_res f.fn_body → wt_function env f

/-- `Cminortyping.wt_fundef`. -/
inductive wt_fundef : Cminor.fundef → Prop where
  | wt_fundef_internal (env : Typenv) (f : Function) :
      wt_function env f → wt_fundef (.Internal f)
  | wt_fundef_external (ef : ExternalFunction) : wt_fundef (.External ef)

/-- `Cminortyping.wt_program`. -/
def wt_program (p : Cminor.program) : Prop :=
  ∀ id fd, (id, Globdef.Gfun fd) ∈ p.prog_defs → wt_fundef fd

/-! ## Soundness of type inference -/

/-- `Cminortyping.expect_incr`. -/
theorem expect_incr {te : Typenv} {e : SolverEnv} {t₁ t₂ : Typ} {e' : SolverEnv}
    (h : expect e t₁ t₂ = .ok e') (hs : UniSolver.satisf te e') :
    UniSolver.satisf te e := by
  unfold expect at h
  by_cases ht : t₁ = t₂
  · rw [if_pos ht] at h
    injection h with he
    subst he
    exact hs
  · rw [if_neg ht] at h
    exact absurd h (by simp)

/-- `Cminortyping.expect_sound`. -/
theorem expect_sound {e : SolverEnv} {t₁ t₂ : Typ} {e' : SolverEnv}
    (h : expect e t₁ t₂ = .ok e') : t₁ = t₂ := by
  unfold expect at h
  by_cases ht : t₁ = t₂
  · exact ht
  · rw [if_neg ht] at h
    exact absurd h (by simp)

/-- `Cminortyping.type_expr_incr`. -/
theorem type_expr_incr {te : Typenv} :
    ∀ (a : Expr) {t : Typ} {e e' : SolverEnv},
      type_expr e a t = .ok e' → UniSolver.satisf te e' →
      UniSolver.satisf te e := by
  intro a
  induction a with
  | Evar id =>
      intro t e e' h hs
      exact UniSolver.set_incr h hs
  | Econst c =>
      intro t e e' h hs
      exact expect_incr h hs
  | Eunop op a ih =>
      intro t e e' h hs
      generalize hop : type_unop op = tys
      obtain ⟨targ, tres⟩ := tys
      simp only [type_expr, hop] at h
      obtain ⟨e₁, harg, hrest⟩ := Res.bind_inversion h
      exact ih harg (expect_incr hrest hs)
  | Ebinop op a₁ a₂ ih₁ ih₂ =>
      intro t e e' h hs
      generalize hop : type_binop op = tys
      obtain ⟨targ₁, targ₂, tres⟩ := tys
      simp only [type_expr, hop] at h
      obtain ⟨e₁, harg₁, h⟩ := Res.bind_inversion h
      obtain ⟨e₂, harg₂, hrest⟩ := Res.bind_inversion h
      exact ih₁ harg₁ (ih₂ harg₂ (expect_incr hrest hs))
  | Eload chunk a ih =>
      intro t e e' h hs
      simp only [type_expr] at h
      obtain ⟨e₁, harg, hrest⟩ := Res.bind_inversion h
      exact ih harg (expect_incr hrest hs)

/-- `Cminortyping.type_expr_sound`. -/
theorem type_expr_sound {te : Typenv} :
    ∀ (a : Expr) {t : Typ} {e e' : SolverEnv},
      type_expr e a t = .ok e' → UniSolver.satisf te e' →
      wt_expr te a t := by
  intro a
  induction a with
  | Evar id =>
      intro t e e' h hs
      have ht := UniSolver.set_sound h hs
      rw [← ht]
      exact .wt_Evar id
  | Econst c =>
      intro t e e' h _
      have ht := expect_sound h
      rw [← ht]
      exact .wt_Econst c
  | Eunop op a ih =>
      intro t e e' h hs
      generalize hop : type_unop op = tys
      obtain ⟨targ, tres⟩ := tys
      simp only [type_expr, hop] at h
      obtain ⟨e₁, harg, hrest⟩ := Res.bind_inversion h
      have ht := expect_sound hrest
      rw [← ht]
      exact .wt_Eunop op a targ tres hop (ih harg (expect_incr hrest hs))
  | Ebinop op a₁ a₂ ih₁ ih₂ =>
      intro t e e' h hs
      generalize hop : type_binop op = tys
      obtain ⟨targ₁, targ₂, tres⟩ := tys
      simp only [type_expr, hop] at h
      obtain ⟨e₁, harg₁, h⟩ := Res.bind_inversion h
      obtain ⟨e₂, harg₂, hrest⟩ := Res.bind_inversion h
      have ht := expect_sound hrest
      have hs₂ := expect_incr hrest hs
      rw [← ht]
      exact .wt_Ebinop op a₁ a₂ targ₁ targ₂ tres hop
        (ih₁ harg₁ (type_expr_incr a₂ harg₂ hs₂))
        (ih₂ harg₂ hs₂)
  | Eload chunk a ih =>
      intro t e e' h hs
      simp only [type_expr] at h
      obtain ⟨e₁, harg, hrest⟩ := Res.bind_inversion h
      have ht := expect_sound hrest
      rw [← ht]
      exact .wt_Eload chunk a (ih harg (expect_incr hrest hs))

/-- `Cminortyping.type_exprlist_incr`. -/
theorem type_exprlist_incr {te : Typenv} :
    ∀ (al : List Expr) (tl : List Typ) {e e' : SolverEnv},
      type_exprlist e al tl = .ok e' → UniSolver.satisf te e' →
      UniSolver.satisf te e := by
  intro al
  induction al with
  | nil =>
      intro tl e e' h hs
      cases tl with
      | nil =>
        simp only [type_exprlist] at h
        injection h with he
        subst he
        exact hs
      | cons t tl => simp [type_exprlist] at h
  | cons a al ih =>
      intro tl e e' h hs
      cases tl with
      | nil => simp [type_exprlist] at h
      | cons t tl =>
        simp only [type_exprlist] at h
        obtain ⟨e₁, harg, hrest⟩ := Res.bind_inversion h
        exact type_expr_incr a harg (ih tl hrest hs)

/-- `Cminortyping.type_exprlist_sound`. -/
theorem type_exprlist_sound {te : Typenv} :
    ∀ (al : List Expr) (tl : List Typ) {e e' : SolverEnv},
      type_exprlist e al tl = .ok e' → UniSolver.satisf te e' →
      ListForall2 (wt_expr te) al tl := by
  intro al
  induction al with
  | nil =>
      intro tl e e' h _
      cases tl with
      | nil => exact .nil
      | cons t tl => simp [type_exprlist] at h
  | cons a al ih =>
      intro tl e e' h hs
      cases tl with
      | nil => simp [type_exprlist] at h
      | cons t tl =>
        simp only [type_exprlist] at h
        obtain ⟨e₁, harg, hrest⟩ := Res.bind_inversion h
        exact .cons (type_expr_sound a harg (type_exprlist_incr al tl hrest hs))
          (ih tl hrest hs)

/-- `Cminortyping.type_assign_incr`. -/
theorem type_assign_incr {te : Typenv} (id : Ident) :
    ∀ (a : Expr) {e e' : SolverEnv},
      type_assign e id a = .ok e' → UniSolver.satisf te e' →
      UniSolver.satisf te e := by
  intro a
  cases a with
  | Evar id' =>
      intro e e' h hs
      simp only [type_assign] at h
      obtain ⟨⟨changed, e₁⟩, hmove, hret⟩ := Res.bind_inversion h
      injection hret with he
      subst he
      exact UniSolver.move_incr hmove hs
  | Econst c =>
      intro e e' h hs
      exact UniSolver.set_incr h hs
  | Eunop op a =>
      intro e e' h hs
      generalize hop : type_unop op = tys
      obtain ⟨targ, tres⟩ := tys
      simp only [type_assign, hop] at h
      obtain ⟨e₁, harg, hset⟩ := Res.bind_inversion h
      exact type_expr_incr a harg (UniSolver.set_incr hset hs)
  | Ebinop op a₁ a₂ =>
      intro e e' h hs
      generalize hop : type_binop op = tys
      obtain ⟨targ₁, targ₂, tres⟩ := tys
      simp only [type_assign, hop] at h
      obtain ⟨e₁, harg₁, h⟩ := Res.bind_inversion h
      obtain ⟨e₂, harg₂, hset⟩ := Res.bind_inversion h
      exact type_expr_incr a₁ harg₁
        (type_expr_incr a₂ harg₂ (UniSolver.set_incr hset hs))
  | Eload chunk a =>
      intro e e' h hs
      simp only [type_assign] at h
      obtain ⟨e₁, harg, hset⟩ := Res.bind_inversion h
      exact type_expr_incr a harg (UniSolver.set_incr hset hs)

/-- `Cminortyping.type_assign_sound`. -/
theorem type_assign_sound {te : Typenv} (id : Ident) :
    ∀ (a : Expr) {e e' : SolverEnv},
      type_assign e id a = .ok e' → UniSolver.satisf te e' →
      wt_expr te a (te id) := by
  intro a
  cases a with
  | Evar id' =>
      intro e e' h hs
      simp only [type_assign] at h
      obtain ⟨⟨changed, e₁⟩, hmove, hret⟩ := Res.bind_inversion h
      injection hret with he
      subst he
      have ht := UniSolver.move_sound hmove hs
      rw [ht]
      exact .wt_Evar id'
  | Econst c =>
      intro e e' h hs
      have ht := UniSolver.set_sound h hs
      rw [ht]
      exact .wt_Econst c
  | Eunop op a =>
      intro e e' h hs
      generalize hop : type_unop op = tys
      obtain ⟨targ, tres⟩ := tys
      simp only [type_assign, hop] at h
      obtain ⟨e₁, harg, hset⟩ := Res.bind_inversion h
      have ht := UniSolver.set_sound hset hs
      rw [ht]
      exact .wt_Eunop op a targ tres hop
        (type_expr_sound a harg (UniSolver.set_incr hset hs))
  | Ebinop op a₁ a₂ =>
      intro e e' h hs
      generalize hop : type_binop op = tys
      obtain ⟨targ₁, targ₂, tres⟩ := tys
      simp only [type_assign, hop] at h
      obtain ⟨e₁, harg₁, h⟩ := Res.bind_inversion h
      obtain ⟨e₂, harg₂, hset⟩ := Res.bind_inversion h
      have ht := UniSolver.set_sound hset hs
      have hs₂ := UniSolver.set_incr hset hs
      rw [ht]
      exact .wt_Ebinop op a₁ a₂ targ₁ targ₂ tres hop
        (type_expr_sound a₁ harg₁ (type_expr_incr a₂ harg₂ hs₂))
        (type_expr_sound a₂ harg₂ hs₂)
  | Eload chunk a =>
      intro e e' h hs
      simp only [type_assign] at h
      obtain ⟨e₁, harg, hset⟩ := Res.bind_inversion h
      have ht := UniSolver.set_sound hset hs
      rw [ht]
      exact .wt_Eload chunk a
        (type_expr_sound a harg (UniSolver.set_incr hset hs))

/-- `Cminortyping.opt_set_incr`. -/
theorem opt_set_incr {te : Typenv} {dst : Option Ident} {ty : Typ}
    {e e' : SolverEnv} (h : opt_set e dst ty = .ok e')
    (hs : UniSolver.satisf te e') : UniSolver.satisf te e := by
  cases dst with
  | none =>
      simp only [opt_set] at h
      injection h with he
      subst he
      exact hs
  | some id => exact UniSolver.set_incr h hs

/-- `Cminortyping.opt_set_sound`. -/
theorem opt_set_sound {te : Typenv} {dst : Option Ident} {sg : Signature}
    {e e' : SolverEnv} (h : opt_set e dst (proj_sig_res sg) = .ok e')
    (hs : UniSolver.satisf te e') : wt_opt_assign te dst sg.sig_res := by
  cases dst with
  | none => trivial
  | some id =>
      change proj_xtype sg.sig_res = te id
      exact (UniSolver.set_sound h hs).symm

/-- `Cminortyping.type_stmt_incr`. -/
theorem type_stmt_incr {te : Typenv} (tret : Xtype) :
    ∀ (s : Stmt) {e e' : SolverEnv},
      type_stmt tret e s = .ok e' → UniSolver.satisf te e' →
      UniSolver.satisf te e := by
  intro s
  induction s with
  | Sskip =>
      intro e e' h hs
      simp only [type_stmt] at h
      injection h with he
      subst he
      exact hs
  | Sassign id a =>
      intro e e' h hs
      exact type_assign_incr id a h hs
  | Sstore chunk a₁ a₂ =>
      intro e e' h hs
      simp only [type_stmt] at h
      obtain ⟨e₁, h₁, h₂⟩ := Res.bind_inversion h
      exact type_expr_incr a₁ h₁ (type_expr_incr a₂ h₂ hs)
  | Scall dst sg fn args =>
      intro e e' h hs
      simp only [type_stmt] at h
      obtain ⟨e₁, hfn, h⟩ := Res.bind_inversion h
      obtain ⟨e₂, hargs, hopt⟩ := Res.bind_inversion h
      exact type_expr_incr fn hfn
        (type_exprlist_incr args (proj_sig_args sg) hargs (opt_set_incr hopt hs))
  | Stailcall sg fn args =>
      intro e e' h hs
      simp only [type_stmt] at h
      by_cases ht : sg.sig_res = tret
      · rw [if_pos ht] at h
        obtain ⟨e₁, hfn, hargs⟩ := Res.bind_inversion h
        exact type_expr_incr fn hfn
          (type_exprlist_incr args (proj_sig_args sg) hargs hs)
      · rw [if_neg ht] at h
        exact absurd h (by simp [Res.assertionFailed])
  | Sbuiltin dst ef args =>
      intro e e' h hs
      simp only [type_stmt] at h
      obtain ⟨e₁, hargs, hopt⟩ := Res.bind_inversion h
      exact type_exprlist_incr args (proj_sig_args (ef_sig ef)) hargs
        (opt_set_incr hopt hs)
  | Sseq s₁ s₂ ih₁ ih₂ =>
      intro e e' h hs
      simp only [type_stmt] at h
      obtain ⟨e₁, h₁, h₂⟩ := Res.bind_inversion h
      exact ih₁ h₁ (ih₂ h₂ hs)
  | Sifthenelse a s₁ s₂ ih₁ ih₂ =>
      intro e e' h hs
      simp only [type_stmt] at h
      obtain ⟨e₁, ha, h⟩ := Res.bind_inversion h
      obtain ⟨e₂, h₁, h₂⟩ := Res.bind_inversion h
      exact type_expr_incr a ha (ih₁ h₁ (ih₂ h₂ hs))
  | Sloop s ih =>
      intro e e' h hs
      exact ih h hs
  | Sblock s ih =>
      intro e e' h hs
      exact ih h hs
  | Sexit n =>
      intro e e' h hs
      simp only [type_stmt] at h
      injection h with he
      subst he
      exact hs
  | Sswitch isLong a tbl dfl =>
      intro e e' h hs
      exact type_expr_incr a h hs
  | Sreturn result =>
      intro e e' h hs
      cases result with
      | none =>
        simp only [type_stmt] at h
        injection h with he
        subst he
        exact hs
      | some a => exact type_expr_incr a h hs
  | Slabel lbl s ih =>
      intro e e' h hs
      exact ih h hs
  | Sgoto lbl =>
      intro e e' h hs
      simp only [type_stmt] at h
      injection h with he
      subst he
      exact hs

/-- `Cminortyping.type_stmt_sound`. -/
theorem type_stmt_sound {te : Typenv} (tret : Xtype) :
    ∀ (s : Stmt) {e e' : SolverEnv},
      type_stmt tret e s = .ok e' → UniSolver.satisf te e' →
      wt_stmt te tret s := by
  intro s
  induction s with
  | Sskip =>
      intro e e' h hs
      exact .wt_Sskip
  | Sassign id a =>
      intro e e' h hs
      exact .wt_Sassign id a (type_assign_sound id a h hs)
  | Sstore chunk a₁ a₂ =>
      intro e e' h hs
      simp only [type_stmt] at h
      obtain ⟨e₁, h₁, h₂⟩ := Res.bind_inversion h
      exact .wt_Sstore chunk a₁ a₂
        (type_expr_sound a₁ h₁ (type_expr_incr a₂ h₂ hs))
        (type_expr_sound a₂ h₂ hs)
  | Scall dst sg fn args =>
      intro e e' h hs
      simp only [type_stmt] at h
      obtain ⟨e₁, hfn, h⟩ := Res.bind_inversion h
      obtain ⟨e₂, hargs, hopt⟩ := Res.bind_inversion h
      have hs₂ := opt_set_incr hopt hs
      exact .wt_Scall dst sg fn args
        (type_expr_sound fn hfn
          (type_exprlist_incr args (proj_sig_args sg) hargs hs₂))
        (type_exprlist_sound args (proj_sig_args sg) hargs hs₂)
        (opt_set_sound hopt hs)
  | Stailcall sg fn args =>
      intro e e' h hs
      simp only [type_stmt] at h
      by_cases ht : sg.sig_res = tret
      · rw [if_pos ht] at h
        obtain ⟨e₁, hfn, hargs⟩ := Res.bind_inversion h
        exact .wt_Stailcall sg fn args
          (type_expr_sound fn hfn
            (type_exprlist_incr args (proj_sig_args sg) hargs hs))
          (type_exprlist_sound args (proj_sig_args sg) hargs hs) ht
      · rw [if_neg ht] at h
        exact absurd h (by simp [Res.assertionFailed])
  | Sbuiltin dst ef args =>
      intro e e' h hs
      simp only [type_stmt] at h
      obtain ⟨e₁, hargs, hopt⟩ := Res.bind_inversion h
      have hs₁ := opt_set_incr hopt hs
      exact .wt_Sbuiltin dst ef args
        (type_exprlist_sound args (proj_sig_args (ef_sig ef)) hargs hs₁)
        (opt_set_sound (sg := ef_sig ef) hopt hs)
  | Sseq s₁ s₂ ih₁ ih₂ =>
      intro e e' h hs
      simp only [type_stmt] at h
      obtain ⟨e₁, h₁, h₂⟩ := Res.bind_inversion h
      exact .wt_Sseq s₁ s₂ (ih₁ h₁ (type_stmt_incr tret s₂ h₂ hs))
        (ih₂ h₂ hs)
  | Sifthenelse a s₁ s₂ ih₁ ih₂ =>
      intro e e' h hs
      simp only [type_stmt] at h
      obtain ⟨e₁, ha, h⟩ := Res.bind_inversion h
      obtain ⟨e₂, h₁, h₂⟩ := Res.bind_inversion h
      have hs₂ := type_stmt_incr tret s₂ h₂ hs
      have hs₁ := type_stmt_incr tret s₁ h₁ hs₂
      exact .wt_Sifthenelse a s₁ s₂
        (type_expr_sound a ha hs₁) (ih₁ h₁ hs₂) (ih₂ h₂ hs)
  | Sloop s ih =>
      intro e e' h hs
      exact .wt_Sloop s (ih h hs)
  | Sblock s ih =>
      intro e e' h hs
      exact .wt_Sblock s (ih h hs)
  | Sexit n =>
      intro e e' h hs
      exact .wt_Sexit n
  | Sswitch isLong a tbl dfl =>
      intro e e' h hs
      exact .wt_Sswitch isLong a tbl dfl (type_expr_sound a h hs)
  | Sreturn result =>
      intro e e' h hs
      cases result with
      | none => exact .wt_Sreturn_none
      | some a => exact .wt_Sreturn_some a (type_expr_sound a h hs)
  | Slabel lbl s ih =>
      intro e e' h hs
      exact .wt_Slabel lbl s (ih h hs)
  | Sgoto lbl =>
      intro e e' h hs
      exact .wt_Sgoto lbl

/-- `Cminortyping.type_function_sound`. -/
theorem type_function_sound {f : Function} {env : Typenv}
    (h : type_function f = .ok env) : wt_function env f := by
  have htype := h
  unfold type_function at h
  obtain ⟨e₁, hparams, h⟩ := Res.bind_inversion h
  obtain ⟨e₂, hbody, hsolve⟩ := Res.bind_inversion h
  have hs : UniSolver.satisf env e₂ := UniSolver.solve_sound hsolve
  exact .intro htype
    (UniSolver.set_list_sound f.fn_params (proj_sig_args f.fn_sig) hparams
      (type_stmt_incr f.fn_sig.sig_res f.fn_body hbody hs))
    (type_stmt_sound f.fn_sig.sig_res f.fn_body hbody hs)

/-! ## Semantic soundness of the type system -/

/-- `Cminortyping.wt_env`. -/
def wt_env (env : Typenv) (e : Cminor.env) : Prop :=
  ∀ id v, PTree.get id e = some v → Val.has_type v (env id)

/-- `Cminortyping.def_env`. -/
def def_env (f : Function) (e : Cminor.env) : Prop :=
  ∀ id, id ∈ f.fn_params ∨ id ∈ f.fn_vars →
    ∃ v, PTree.get id e = some v

/- `Cminortyping.wt_cont_call` and `Cminortyping.wt_cont`. -/
mutual
  inductive wt_cont_call : Cont → Xtype → Prop where
    | wt_cont_Kstop : wt_cont_call .Kstop .Xint
    | wt_cont_Kcall (dst : Option Ident) (f : Function) (sp : Val)
        (e : Cminor.env) (k : Cont) (tret : Xtype) (env : Typenv) :
        wt_function env f →
        wt_cont env f.fn_sig.sig_res k →
        wt_env env e →
        def_env f e →
        wt_opt_assign env dst tret →
        wt_cont_call (.Kcall dst f sp e k) tret

  inductive wt_cont : Typenv → Xtype → Cont → Prop where
    | wt_cont_Kseq (env : Typenv) (tret : Xtype) (s : Stmt) (k : Cont) :
        wt_stmt env tret s → wt_cont env tret k →
        wt_cont env tret (.Kseq s k)
    | wt_cont_Kblock (env : Typenv) (tret : Xtype) (k : Cont) :
        wt_cont env tret k → wt_cont env tret (.Kblock k)
    | wt_cont_other (env : Typenv) (tret : Xtype) (k : Cont) :
        wt_cont_call k tret → wt_cont env tret k
end

/-- `Cminortyping.wt_state`. -/
inductive wt_state : State → Prop where
  | wt_normal_state (f : Function) (s : Stmt) (k : Cont) (sp : Val)
      (e : Cminor.env) (m : Mem) (env : Typenv) :
      wt_function env f →
      wt_stmt env f.fn_sig.sig_res s →
      wt_cont env f.fn_sig.sig_res k →
      wt_env env e →
      def_env f e →
      wt_state (.State f s k sp e m)
  | wt_call_state (f : Cminor.fundef) (args : List Val) (k : Cont) (m : Mem) :
      wt_fundef f →
      Val.has_type_list args (proj_sig_args (Cminor.funsig f)) →
      wt_cont_call k (Cminor.funsig f).sig_res →
      wt_state (.Callstate f args k m)
  | wt_return_state (v : Val) (k : Cont) (m : Mem) (tret : Xtype) :
      Val.has_type v (proj_xtype tret) →
      wt_cont_call k tret →
      wt_state (.Returnstate v k m)

/-- `Cminortyping.wt_is_call_cont`. -/
theorem wt_is_call_cont {env : Typenv} {tret : Xtype} {k : Cont}
    (hwt : wt_cont env tret k) (hcall : Cminor.is_call_cont k) :
    wt_cont_call k tret := by
  cases hwt with
  | wt_cont_Kseq => exact False.elim hcall
  | wt_cont_Kblock => exact False.elim hcall
  | wt_cont_other _ _ _ h => exact h

/-- `Cminortyping.call_cont_wt`. -/
theorem call_cont_wt {env : Typenv} {tret : Xtype} {k : Cont}
    (hwt : wt_cont env tret k) : wt_cont_call (Cminor.call_cont k) tret := by
  induction k generalizing env tret with
  | Kstop =>
      exact wt_is_call_cont hwt (by trivial)
  | Kseq s k ih =>
      cases hwt with
      | wt_cont_Kseq _ _ _ _ _ hk =>
          simpa only [Cminor.call_cont] using ih hk
      | wt_cont_other _ _ _ hcall => cases hcall
  | Kblock k ih =>
      cases hwt with
      | wt_cont_Kblock _ _ _ hk =>
          simpa only [Cminor.call_cont] using ih hk
      | wt_cont_other _ _ _ hcall => cases hcall
  | Kcall dst f sp e k =>
      exact wt_is_call_cont hwt (by trivial)

/-- `Cminortyping.wt_env_assign`. -/
theorem wt_env_assign {env : Typenv} {id : Ident} {e : Cminor.env} {v : Val}
    (henv : wt_env env e) (hval : Val.has_type v (env id)) :
    wt_env env (PTree.set id v e) := by
  intro id' v' hget
  by_cases hid : id' = id
  · subst id'
    rw [PTree.gss] at hget
    injection hget with hv
    subst v'
    exact hval
  · rw [PTree.gso id' id v e hid] at hget
    exact henv id' v' hget

/-- `Cminortyping.def_env_assign`. -/
theorem def_env_assign {f : Function} {e : Cminor.env} {id : Ident} {v : Val}
    (hdef : def_env f e) : def_env f (PTree.set id v e) := by
  intro id' hin
  by_cases hid : id' = id
  · subst id'
    exact ⟨v, PTree.gss id v e⟩
  · obtain ⟨v', hv'⟩ := hdef id' hin
    exact ⟨v', by simpa only [PTree.gso id' id v e hid] using hv'⟩

/-- `Cminortyping.wt_env_set_params`. -/
theorem wt_env_set_params {env : Typenv} :
    ∀ (ids : List Ident) (values : List Val),
      Val.has_type_list values (ids.map env) →
      wt_env env (Cminor.set_params values ids) := by
  intro ids
  induction ids with
  | nil =>
      intro values htypes
      cases values with
      | nil =>
          intro id v hget
          simp [Cminor.set_params] at hget
      | cons v values =>
          exact False.elim htypes
  | cons id ids ih =>
      intro values htypes
      cases values with
      | nil =>
          exact False.elim htypes
      | cons v values =>
          exact wt_env_assign (ih values htypes.2) htypes.1

/-- `Cminortyping.def_set_params`. -/
theorem def_set_params (id : Ident) :
    ∀ (ids : List Ident) (values : List Val), id ∈ ids →
      ∃ v, PTree.get id (Cminor.set_params values ids) = some v := by
  intro ids
  induction ids with
  | nil => simp
  | cons id' ids ih =>
      intro values hin
      have hcases := List.mem_cons.mp hin
      cases values with
      | nil =>
          by_cases heq : id = id'
          · subst id'
            exact ⟨.Vundef, by
              simpa only [Cminor.set_params] using
                PTree.gss id (.Vundef : Val) (Cminor.set_params [] ids)⟩
          · obtain ⟨v, hv⟩ := ih [] (hcases.resolve_left heq)
            exact ⟨v, by
              simpa only [Cminor.set_params, PTree.gso id id' .Vundef
                (Cminor.set_params [] ids) heq] using hv⟩
      | cons v values =>
          by_cases heq : id = id'
          · subst id'
            exact ⟨v, PTree.gss id v (Cminor.set_params values ids)⟩
          · obtain ⟨v', hv'⟩ := ih values (hcases.resolve_left heq)
            exact ⟨v', by
              simpa only [Cminor.set_params, PTree.gso id id' v
                (Cminor.set_params values ids) heq] using hv'⟩

/-- `Cminortyping.wt_env_set_locals`. -/
theorem wt_env_set_locals {env : Typenv} :
    ∀ (ids : List Ident) (e : Cminor.env), wt_env env e →
      wt_env env (Cminor.set_locals ids e) := by
  intro ids
  induction ids with
  | nil =>
      intro e henv
      exact henv
  | cons id ids ih =>
      intro e henv
      exact wt_env_assign (ih e henv) (by simp [Val.has_type])

/-- `Cminortyping.def_set_locals`. -/
theorem def_set_locals (id : Ident) :
    ∀ (ids : List Ident) (e : Cminor.env),
      ((∃ v, PTree.get id e = some v) ∨ id ∈ ids) →
      ∃ v, PTree.get id (Cminor.set_locals ids e) = some v := by
  intro ids
  induction ids with
  | nil =>
      intro e h
      exact h.resolve_right (by simp)
  | cons id' ids ih =>
      intro e h
      by_cases heq : id = id'
      · subst id'
        exact ⟨.Vundef, by
          simpa only [Cminor.set_locals] using
            PTree.gss id (.Vundef : Val) (Cminor.set_locals ids e)⟩
      · have h' : (∃ v, PTree.get id e = some v) ∨ id ∈ ids := by
          rcases h with hold | hmem
          · exact Or.inl hold
          · exact Or.inr ((List.mem_cons.mp hmem).resolve_left heq)
        obtain ⟨v, hv⟩ := ih e h'
        exact ⟨v, by
          simpa only [Cminor.set_locals, PTree.gso id id' .Vundef
            (Cminor.set_locals ids e) heq] using hv⟩

/-- `Cminortyping.wt_find_label`. -/
theorem wt_find_label {env : Typenv} {tret : Xtype} (lbl : Label)
    {s : Stmt} {k : Cont} (hstmt : wt_stmt env tret s)
    (hcont : wt_cont env tret k) :
    match Cminor.find_label lbl s k with
    | some (s', k') => wt_stmt env tret s' ∧ wt_cont env tret k'
    | none => True := by
  induction hstmt generalizing k with
  | wt_Sskip | wt_Sassign | wt_Sstore | wt_Scall | wt_Stailcall
  | wt_Sbuiltin | wt_Sexit | wt_Sswitch | wt_Sreturn_none
  | wt_Sreturn_some | wt_Sgoto =>
      simp [Cminor.find_label]
  | wt_Sseq s₁ s₂ h₁ h₂ ih₁ ih₂ =>
      have hkseq : wt_cont env tret (.Kseq s₂ k) :=
        .wt_cont_Kseq env tret s₂ k h₂ hcont
      have hfirst := ih₁ hkseq
      cases hfind : Cminor.find_label lbl s₁ (.Kseq s₂ k) with
      | none =>
          simpa only [Cminor.find_label, hfind] using ih₂ hcont
      | some sk =>
          simpa only [Cminor.find_label, hfind] using hfirst
  | wt_Sifthenelse a s₁ s₂ ha h₁ h₂ ih₁ ih₂ =>
      have hfirst := ih₁ hcont
      cases hfind : Cminor.find_label lbl s₁ k with
      | none =>
          simpa only [Cminor.find_label, hfind] using ih₂ hcont
      | some sk =>
          simpa only [Cminor.find_label, hfind] using hfirst
  | wt_Sloop body hbody ih =>
      have hkseq : wt_cont env tret (.Kseq (.Sloop body) k) :=
        .wt_cont_Kseq env tret (.Sloop body) k (.wt_Sloop body hbody) hcont
      simpa only [Cminor.find_label] using ih hkseq
  | wt_Sblock body hbody ih =>
      have hkblock : wt_cont env tret (.Kblock k) :=
        .wt_cont_Kblock env tret k hcont
      simpa only [Cminor.find_label] using ih hkblock
  | wt_Slabel lbl' body hbody ih =>
      by_cases heq : lbl = lbl'
      · simp only [Cminor.find_label, if_pos heq]
        exact ⟨hbody, hcont⟩
      · simpa only [Cminor.find_label, if_neg heq] using ih hcont

/-! ## Typing of evaluated expressions -/

/-- `Cminortyping.type_constant_sound`. -/
theorem type_constant_sound (ge : Cminor.genv) (sp : Val) (cst : Constant)
    (v : Val) (heval : Cminor.eval_constant ge sp cst = some v) :
    Val.has_type v (type_constant cst) := by
  cases cst with
  | Ointconst n | Ofloatconst n | Osingleconst n | Olongconst n =>
      cases heval
      trivial
  | Oaddrsymbol id ofs =>
      simp only [Cminor.eval_constant, Genv.symbol_address] at heval
      split at heval <;> cases heval <;>
        simp [type_constant, Val.has_type, Tptr, Archi.ptr64]
  | Oaddrstack ofs =>
      cases sp <;> cases heval <;>
        simp [type_constant, Val.offset_ptr, Val.has_type, Tptr, Archi.ptr64]

/-- `Cminortyping.type_unop_sound`. -/
theorem type_unop_sound (op : UnaryOperation) (v₁ v : Val)
    (heval : Cminor.eval_unop op v₁ = some v) :
    Val.has_type v (type_unop op).2 := by
  cases op <;> cases v₁ <;>
    simp [Cminor.eval_unop,
      Val.zero_ext, Val.sign_ext, Val.negint, Val.notint,
      Val.negf, Val.absf, Val.negfs, Val.absfs,
      Val.singleoffloat, Val.floatofsingle,
      Val.intoffloat, Val.intuoffloat, Val.floatofint, Val.floatofintu,
      Val.intofsingle, Val.intuofsingle, Val.singleofint, Val.singleofintu,
      Val.negl, Val.notl, Val.loword, Val.longofint, Val.longofintu,
      Val.longoffloat, Val.longuoffloat, Val.floatoflong, Val.floatoflongu,
      Val.longofsingle, Val.longuofsingle, Val.singleoflong,
      Val.singleoflongu, Option.map] at heval
  all_goals try split at heval
  all_goals cases heval
  all_goals trivial

/-- `Cminortyping.type_binop_sound`. -/
theorem type_binop_sound (op : BinaryOperation) (v₁ v₂ : Val) (m : Mem)
    (v : Val) (heval : Cminor.eval_binop op v₁ v₂ m = some v) :
    Val.has_type v (type_binop op).2.2 := by
  cases op <;> cases v₁ <;> cases v₂ <;>
    simp [Cminor.eval_binop,
      Val.add, Val.sub, Val.mul, Val.divs, Val.divu, Val.mods, Val.modu,
      Val.and, Val.or, Val.xor, Val.shl, Val.shr, Val.shru,
      Val.addf, Val.subf, Val.mulf, Val.divf,
      Val.addfs, Val.subfs, Val.mulfs, Val.divfs,
      Val.addl, Val.subl, Val.mull, Val.divls, Val.divlu,
      Val.modls, Val.modlu, Val.andl, Val.orl, Val.xorl,
      Val.shll, Val.shrl, Val.shrlu,
      Val.cmp, Val.cmpu, Val.cmpf, Val.cmpfs, Val.cmpl, Val.cmplu,
      Val.cmp_bool, Val.cmpu_bool, Val.cmpf_bool, Val.cmpfs_bool,
      Val.cmpl_bool, Val.cmplu_bool, Val.of_optbool, Val.of_bool,
      Val.cmp_different_blocks, Val.weak_valid_ptr,
      Archi.ptr64, Option.map] at heval
  all_goals repeat' split at heval
  all_goals cases heval
  all_goals try subst v
  all_goals simp [type_binop, Val.has_type, Vtrue, Vfalse,
    Archi.ptr64]

private theorem loadv_type {chunk : MemoryChunk} {m : Mem} {addr v : Val}
    (hload : Mem.loadv chunk m addr = some v) :
    Val.has_type v (type_of_chunk chunk) := by
  cases addr with
  | Vundef | Vint | Vlong | Vfloat | Vsingle =>
      simp [Mem.loadv] at hload
  | Vptr b ofs =>
      simp only [Mem.loadv] at hload
      split at hload
      · exact Mem.load_type m chunk b (POfs.unsigned ofs) v hload
      · contradiction

/-- `Cminortyping.wt_eval_expr`. -/
theorem wt_eval_expr {ge : Cminor.genv} {sp : Val} {e : Cminor.env} {m : Mem}
    {a : Expr} {v : Val} (heval : Cminor.EvalExpr ge sp e m a v) :
    ∀ {env : Typenv} {t : Typ}, wt_expr env a t → wt_env env e →
      Val.has_type v t := by
  induction heval with
  | eval_Evar hget =>
      intro env t hwt henv
      cases hwt with
      | wt_Evar => exact henv _ _ hget
  | eval_Econst hcst =>
      intro env t hwt henv
      cases hwt with
      | wt_Econst => exact type_constant_sound ge sp _ _ hcst
  | eval_Eunop harg hop ih =>
      intro env t hwt henv
      cases hwt with
      | wt_Eunop op arg targ tres htype _ =>
          simpa only [htype] using type_unop_sound _ _ _ hop
  | eval_Ebinop harg₁ harg₂ hop ih₁ ih₂ =>
      intro env t hwt henv
      cases hwt with
      | wt_Ebinop op arg₁ arg₂ targ₁ targ₂ tres htype _ _ =>
          simpa only [htype] using type_binop_sound _ _ _ m _ hop
  | eval_Eload haddr hload ih =>
      intro env t hwt henv
      cases hwt with
      | wt_Eload chunk addr haddrwt =>
          exact loadv_type hload

/-- `Cminortyping.wt_eval_exprlist`. -/
theorem wt_eval_exprlist {ge : Cminor.genv} {sp : Val} {e : Cminor.env}
    {m : Mem} {args : List Expr} {values : List Val}
    (heval : Cminor.EvalExprList ge sp e m args values) :
    ∀ {env : Typenv} {types : List Typ},
      ListForall2 (wt_expr env) args types → wt_env env e →
      Val.has_type_list values types := by
  induction heval with
  | eval_Enil =>
      intro env types hwt henv
      cases hwt
      trivial
  | eval_Econs harg hargs ih =>
      intro env types hwt henv
      cases hwt with
      | cons hargwt hargswt =>
          exact ⟨wt_eval_expr harg hargwt henv, ih hargswt henv⟩

/-- `Cminortyping.wt_find_funct`. -/
theorem wt_find_funct {p : Cminor.program} (hwt : wt_program p)
    {v : Val} {fd : Cminor.fundef}
    (hfind : Genv.find_funct (Genv.globalenv p) v = some fd) :
    wt_fundef fd :=
  Genv.find_funct_prop wt_fundef p hwt hfind

private theorem wt_cont_Kseq_inv {env : Typenv} {tret : Xtype}
    {s : Stmt} {k : Cont} (hwt : wt_cont env tret (.Kseq s k)) :
    wt_stmt env tret s ∧ wt_cont env tret k := by
  cases hwt with
  | wt_cont_Kseq _ _ _ _ hs hk => exact ⟨hs, hk⟩
  | wt_cont_other _ _ _ hcall => cases hcall

private theorem wt_cont_Kblock_inv {env : Typenv} {tret : Xtype}
    {k : Cont} (hwt : wt_cont env tret (.Kblock k)) :
    wt_cont env tret k := by
  cases hwt with
  | wt_cont_Kblock _ _ _ hk => exact hk
  | wt_cont_other _ _ _ hcall => cases hcall

/-! ## Subject reduction -/

section SubjectReduction

variable [ExternalCalls]

/-- `Cminortyping.subject_reduction`. -/
theorem subject_reduction (p : Cminor.program) (hwtp : wt_program p)
    {st₁ st₂ : State} {t : Trace}
    (hstep : Cminor.Step (Genv.globalenv p) st₁ t st₂)
    (hstate : wt_state st₁) : wt_state st₂ := by
  cases hstep with
  | step_skip_seq f s k sp e m =>
      cases hstate with
      | wt_normal_state =>
          rename_i env hfn hstmt hcont henv hdef
          obtain ⟨hs, hk⟩ := wt_cont_Kseq_inv hcont
          exact .wt_normal_state f s k sp e m env hfn hs hk henv hdef
  | step_skip_block f k sp e m =>
      cases hstate with
      | wt_normal_state =>
          rename_i env hfn hstmt hcont henv hdef
          exact .wt_normal_state f .Sskip k sp e m env hfn .wt_Sskip
            (wt_cont_Kblock_inv hcont) henv hdef
  | step_skip_call f k stackBlock e m m' hcall hfree =>
      cases hstate with
      | wt_normal_state =>
          rename_i env hfn hstmt hcont henv hdef
          exact .wt_return_state .Vundef k m' f.fn_sig.sig_res
            (by simp [Val.has_type]) (wt_is_call_cont hcont hcall)
  | step_assign f id rhs k sp e m v heval =>
      cases hstate with
      | wt_normal_state =>
          rename_i env hfn hstmt hcont henv hdef
          cases hstmt
          rename_i hrhs
          exact .wt_normal_state f .Sskip k sp (PTree.set id v e) m env
            hfn .wt_Sskip hcont
            (wt_env_assign henv (wt_eval_expr heval hrhs henv))
            (def_env_assign hdef)
  | step_store f chunk addr rhs k sp e m vaddr v m' haddr hrhs hstore =>
      cases hstate with
      | wt_normal_state =>
          rename_i env hfn hstmt hcont henv hdef
          exact .wt_normal_state f .Sskip k sp e m' env hfn .wt_Sskip
            hcont henv hdef
  | step_call f dst sg fn args k sp e m vf vargs fd hfn hargs hfind hsig =>
      cases hstate with
      | wt_normal_state =>
          rename_i env hwtfn hstmt hcont henv hdef
          cases hstmt
          rename_i hwfn hwargs hdest
          have hargtypes :
              Val.has_type_list vargs (proj_sig_args (Cminor.funsig fd)) := by
            rw [hsig]
            exact wt_eval_exprlist hargs hdest henv
          have hdest' : wt_opt_assign env dst (Cminor.funsig fd).sig_res := by
            rw [hsig]
            exact hwfn
          exact .wt_call_state fd vargs (.Kcall dst f sp e k) m
            (wt_find_funct hwtp hfind) hargtypes
            (.wt_cont_Kcall dst f sp e k (Cminor.funsig fd).sig_res env
              hwtfn hcont henv hdef hdest')
  | step_tailcall f sg fn args k stackBlock e m vf vargs fd m'
      hfn hargs hfind hsig hfree =>
      cases hstate with
      | wt_normal_state =>
          rename_i env hwtfn hstmt hcont henv hdef
          cases hstmt
          rename_i hwfn hwargs hres
          have hargtypes :
              Val.has_type_list vargs (proj_sig_args (Cminor.funsig fd)) := by
            rw [hsig]
            exact wt_eval_exprlist hargs hres henv
          have hrettype : (Cminor.funsig fd).sig_res = f.fn_sig.sig_res := by
            rw [hsig]
            exact hwfn
          exact .wt_call_state fd vargs (Cminor.call_cont k) m'
            (wt_find_funct hwtp hfind) hargtypes
            (by rw [hrettype]; exact call_cont_wt hcont)
  | step_builtin f dst ef args k sp e m vargs t vres m' hargs hext =>
      cases hstate with
      | wt_normal_state =>
          rename_i env hwtfn hstmt hcont henv hdef
          cases hstmt
          rename_i hwargs hdest
          have hret := external_call_well_typed_gen ef _ _ _ _ _ _ hext
          have hval : Val.has_type vres (proj_xtype (ef_sig ef).sig_res) :=
            Val.has_proj_xtype vres (ef_sig ef).sig_res hret
          cases dst with
          | none =>
              exact .wt_normal_state f .Sskip k sp e m' env hwtfn
                .wt_Sskip hcont henv hdef
          | some id =>
              change proj_xtype (ef_sig ef).sig_res = env id at hwargs
              exact .wt_normal_state f .Sskip k sp (PTree.set id vres e) m'
                env hwtfn .wt_Sskip hcont
                (wt_env_assign henv (by simpa [hwargs] using hval))
                (def_env_assign hdef)
  | step_seq f first second k sp e m =>
      cases hstate with
      | wt_normal_state =>
          rename_i env hfn hstmt hcont henv hdef
          cases hstmt
          rename_i hfirst hsecond
          exact .wt_normal_state f first (.Kseq second k) sp e m env hfn
            hfirst (.wt_cont_Kseq env f.fn_sig.sig_res second k hsecond hcont)
            henv hdef
  | step_ifthenelse f cond ifso ifnot k sp e m v b heval hbool =>
      cases hstate with
      | wt_normal_state =>
          rename_i env hfn hstmt hcont henv hdef
          cases hstmt
          rename_i hcond hifso hifnot
          cases b <;>
            first
            | exact .wt_normal_state f ifnot k sp e m env hfn hifnot
                hcont henv hdef
            | exact .wt_normal_state f ifso k sp e m env hfn hifso
                hcont henv hdef
  | step_loop f body k sp e m =>
      cases hstate with
      | wt_normal_state =>
          rename_i env hfn hstmt hcont henv hdef
          cases hstmt
          rename_i hbody
          exact .wt_normal_state f body (.Kseq (.Sloop body) k) sp e m env
            hfn hbody
            (.wt_cont_Kseq env f.fn_sig.sig_res (.Sloop body) k
              (.wt_Sloop body hbody) hcont)
            henv hdef
  | step_block f body k sp e m =>
      cases hstate with
      | wt_normal_state =>
          rename_i env hfn hstmt hcont henv hdef
          cases hstmt
          rename_i hbody
          exact .wt_normal_state f body (.Kblock k) sp e m env hfn hbody
            (.wt_cont_Kblock env f.fn_sig.sig_res k hcont) henv hdef
  | step_exit_seq f depth s k sp e m =>
      cases hstate with
      | wt_normal_state =>
          rename_i env hfn hstmt hcont henv hdef
          exact .wt_normal_state f (.Sexit depth) k sp e m env hfn
            (.wt_Sexit depth) (wt_cont_Kseq_inv hcont).2 henv hdef
  | step_exit_block_0 f k sp e m =>
      cases hstate with
      | wt_normal_state =>
          rename_i env hfn hstmt hcont henv hdef
          exact .wt_normal_state f .Sskip k sp e m env hfn .wt_Sskip
            (wt_cont_Kblock_inv hcont) henv hdef
  | step_exit_block_succ f depth k sp e m =>
      cases hstate with
      | wt_normal_state =>
          rename_i env hfn hstmt hcont henv hdef
          exact .wt_normal_state f (.Sexit depth) k sp e m env hfn
            (.wt_Sexit depth) (wt_cont_Kblock_inv hcont) henv hdef
  | step_switch f isLong arg cases default k sp e m v n heval harg =>
      cases hstate with
      | wt_normal_state =>
          rename_i env hfn hstmt hcont henv hdef
          exact .wt_normal_state f (.Sexit (switch_target n default cases)) k
            sp e m env hfn (.wt_Sexit _) hcont henv hdef
  | step_return_0 f k stackBlock e m m' hfree =>
      cases hstate with
      | wt_normal_state =>
          rename_i env hfn hstmt hcont henv hdef
          exact .wt_return_state .Vundef (Cminor.call_cont k) m'
            f.fn_sig.sig_res (by simp [Val.has_type]) (call_cont_wt hcont)
  | step_return_1 f arg k stackBlock e m v m' heval hfree =>
      cases hstate with
      | wt_normal_state =>
          rename_i env hfn hstmt hcont henv hdef
          cases hstmt
          rename_i hargwt
          exact .wt_return_state v (Cminor.call_cont k) m'
            f.fn_sig.sig_res (wt_eval_expr heval hargwt henv)
            (call_cont_wt hcont)
  | step_label f lbl body k sp e m =>
      cases hstate with
      | wt_normal_state =>
          rename_i env hfn hstmt hcont henv hdef
          cases hstmt
          rename_i hbody
          exact .wt_normal_state f body k sp e m env hfn hbody hcont henv hdef
  | step_goto f lbl k sp e m body k' hfind =>
      cases hstate with
      | wt_normal_state =>
          rename_i env hfn hstmt hcont henv hdef
          cases hfn
          rename_i htype hparams hbodywt
          have hcallcont : wt_cont env f.fn_sig.sig_res (Cminor.call_cont k) :=
            .wt_cont_other env f.fn_sig.sig_res (Cminor.call_cont k)
              (call_cont_wt hcont)
          have hlabel := wt_find_label lbl hbodywt hcallcont
          rw [hfind] at hlabel
          exact .wt_normal_state f body k' sp e m env
            (.intro htype hparams hbodywt) hlabel.1 hlabel.2 henv hdef
  | step_internal_function f vargs k m m' stackBlock e hargs halloc hset =>
      cases hstate with
      | wt_call_state =>
          rename_i hfd hargtypes hcont
          cases hfd
          rename_i env hfn
          cases hfn
          rename_i htype hparams hbody
          have hparams' :
              Val.has_type_list vargs (f.fn_params.map env) := by
            rw [hparams]
            exact hargtypes
          have henv' : wt_env env e := by
            rw [← hset]
            exact wt_env_set_locals f.fn_vars _
              (wt_env_set_params f.fn_params vargs hparams')
          have hdef' : def_env f e := by
            rw [← hset]
            intro id hid
            apply def_set_locals id f.fn_vars
              (Cminor.set_params vargs f.fn_params)
            rcases hid with hp | hv
            · exact Or.inl (def_set_params id f.fn_params vargs hp)
            · exact Or.inr hv
          exact .wt_normal_state f f.fn_body k
            (.Vptr stackBlock POfs.zero) e m' env
            (.intro htype hparams hbody) hbody
            (.wt_cont_other env f.fn_sig.sig_res k hcont) henv' hdef'
  | step_external_function ef vargs k m t vres m' hext =>
      cases hstate with
      | wt_call_state =>
          rename_i hfd hargs hcont
          have hret := external_call_well_typed_gen ef _ _ _ _ _ _ hext
          exact .wt_return_state vres k m' (ef_sig ef).sig_res
            (Val.has_proj_xtype vres (ef_sig ef).sig_res hret) hcont
  | step_return v dst f sp e k m =>
      cases hstate with
      | wt_return_state =>
          rename_i tret hres hcont
          cases hcont
          rename_i env hfn henv hdef hcont hdest
          cases dst with
          | none =>
              exact .wt_normal_state f .Sskip k sp e m env hfn .wt_Sskip
                hcont henv hdef
          | some id =>
              change proj_xtype tret = env id at hdest
              exact .wt_normal_state f .Sskip k sp (PTree.set id v e) m
                env hfn .wt_Sskip hcont
                (wt_env_assign henv (by simpa [hdest] using hres))
                (def_env_assign hdef)

/-- `Cminortyping.subject_reduction_star`. -/
theorem subject_reduction_star (p : Cminor.program) (hwtp : wt_program p)
    {st₁ st₂ : State} {t : Trace}
    (hsteps : Smallstep.Star Cminor.Step (Genv.globalenv p) st₁ t st₂)
    (hstate : wt_state st₁) : wt_state st₂ := by
  induction hsteps with
  | refl => exact hstate
  | step hstep hstar ht ih =>
      exact ih (subject_reduction p hwtp hstep hstate)

omit [ExternalCalls] in
/-- `Cminortyping.wt_initial_state`. -/
theorem wt_initial_state (p : Cminor.program) (hwtp : wt_program p)
    {st : State} (hinit : Cminor.InitialState p st) : wt_state st := by
  cases hinit with
  | initial_state_intro b fd m₀ hmem hsymbol hfun hsig =>
      exact .wt_call_state fd [] .Kstop m₀
        (Genv.find_funct_ptr_prop wt_fundef p hwtp hfun)
        (by rw [hsig]; trivial)
        (by rw [hsig]; exact .wt_cont_Kstop)

end SubjectReduction

/-! ## Safe expressions -/

/-- `Cminortyping.known_idents`. -/
abbrev known_idents := PTree.t Unit

/-- `Cminortyping.is_known`. -/
def is_known (ki : known_idents) (id : Ident) : Bool :=
  match PTree.get id ki with
  | some _ => true
  | none => false

/-- `Cminortyping.known_id`. -/
def known_id (f : Function) : known_idents :=
  let add := fun (ki : known_idents) (id : Ident) => PTree.set id () ki
  f.fn_vars.foldl add (f.fn_params.foldl add (PTree.empty Unit))

/-- `Cminortyping.safe_unop`. -/
def safe_unop : UnaryOperation → Bool
  | .Ointoffloat | .Ointuoffloat | .Ofloatofint | .Ofloatofintu
  | .Ointofsingle | .Ointuofsingle | .Osingleofint | .Osingleofintu
  | .Olongoffloat | .Olonguoffloat | .Ofloatoflong | .Ofloatoflongu
  | .Olongofsingle | .Olonguofsingle | .Osingleoflong
  | .Osingleoflongu => false
  | _ => true

/-- `Cminortyping.safe_binop`. -/
def safe_binop : BinaryOperation → Bool
  | .Odiv | .Odivu | .Omod | .Omodu
  | .Odivl | .Odivlu | .Omodl | .Omodlu
  | .Ocmpl _ | .Ocmplu _ => false
  | _ => true

/-- `Cminortyping.safe_expr`. -/
def safe_expr (ki : known_idents) : Expr → Bool
  | .Evar id => is_known ki id
  | .Econst _ => true
  | .Eunop op arg => safe_unop op && safe_expr ki arg
  | .Ebinop op arg₁ arg₂ =>
      safe_binop op && safe_expr ki arg₁ && safe_expr ki arg₂
  | .Eload _ _ => false

private theorem get_fold_add {id : Ident} {x : Unit} :
    ∀ (ids : List Ident) (ki : known_idents),
      PTree.get id
          (ids.foldl (fun ki id => PTree.set id () ki) ki) = some x →
      id ∈ ids ∨ PTree.get id ki = some x := by
  intro ids
  induction ids with
  | nil =>
      intro ki hget
      exact Or.inr hget
  | cons id' ids ih =>
      intro ki hget
      obtain hmem | hget' := ih (PTree.set id' () ki) hget
      · exact Or.inl (List.mem_cons_of_mem id' hmem)
      · by_cases heq : id = id'
        · exact Or.inl (by simp [heq])
        · exact Or.inr (by
            simpa only [PTree.gso id id' () ki heq] using hget')

/-- `Cminortyping.known_id_sound_1`. -/
theorem known_id_sound_1 {f : Function} {id : Ident} {x : Unit}
    (hget : PTree.get id (known_id f) = some x) :
    id ∈ f.fn_params ∨ id ∈ f.fn_vars := by
  unfold known_id at hget
  obtain hvars | hparams := get_fold_add f.fn_vars _ hget
  · exact Or.inr hvars
  · obtain hparams | hempty := get_fold_add f.fn_params _ hparams
    · exact Or.inl hparams
    · simp at hempty

/-- `Cminortyping.known_id_sound_2`. -/
theorem known_id_sound_2 {f : Function} {id : Ident}
    (hknown : is_known (known_id f) id = true) :
    id ∈ f.fn_params ∨ id ∈ f.fn_vars := by
  unfold is_known at hknown
  cases hget : PTree.get id (known_id f) with
  | none => simp [hget] at hknown
  | some x => exact known_id_sound_1 hget

/-- `Cminortyping.eval_safe_expr`. -/
theorem eval_safe_expr (ge : Cminor.genv) (f : Function) (sp : Val)
    (e : Cminor.env) (m : Mem) (a : Expr) (hdef : def_env f e)
    (hsafe : safe_expr (known_id f) a = true) :
    ∃ v, Cminor.EvalExpr ge sp e m a v := by
  induction a with
  | Evar id =>
      simp only [safe_expr] at hsafe
      obtain ⟨v, hget⟩ := hdef id (known_id_sound_2 hsafe)
      exact ⟨v, .eval_Evar hget⟩
  | Econst c =>
      cases c <;> exact ⟨_, .eval_Econst rfl⟩
  | Eunop op arg ih =>
      simp only [safe_expr, Bool.and_eq_true] at hsafe
      obtain ⟨v₁, harg⟩ := ih hsafe.2
      cases hop : Cminor.eval_unop op v₁ with
      | some v => exact ⟨v, .eval_Eunop harg hop⟩
      | none =>
          have hsop := hsafe.1
          cases op <;> simp [safe_unop, Cminor.eval_unop] at hsop hop
  | Ebinop op arg₁ arg₂ ih₁ ih₂ =>
      simp only [safe_expr, Bool.and_eq_true] at hsafe
      obtain ⟨v₁, harg₁⟩ := ih₁ hsafe.1.2
      obtain ⟨v₂, harg₂⟩ := ih₂ hsafe.2
      cases hop : Cminor.eval_binop op v₁ v₂ m with
      | some v => exact ⟨v, .eval_Ebinop harg₁ harg₂ hop⟩
      | none =>
          have hsop := hsafe.1.1
          cases op <;> simp [safe_binop, Cminor.eval_binop] at hsop hop
  | Eload chunk addr ih =>
      simp [safe_expr] at hsafe

end Cminortyping
end LCC
