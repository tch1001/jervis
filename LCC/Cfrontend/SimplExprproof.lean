/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/SimplExprproof.v`.
-/
import LCC.Cfrontend.Cstrategy
import LCC.Cfrontend.SimplExprspec

namespace LCC
namespace SimplExprproof

open Ctypes Cop Csyntax Csem Clight SimplExpr SimplExprspec

/-- `SimplExprproof.match_prog`. -/
def match_prog (p : Csyntax.program) (tp : Clight.program) : Prop :=
  match_program_gen SimplExprspec.tr_fundef Eq p
      (Ctypes.program_of_program p) (Ctypes.program_of_program tp) ∧
    tp.prog_types = p.prog_types

/-- `SimplExprproof.transf_program_match`. -/
theorem transf_program_match [FreshIdentOracle] {p : Csyntax.program}
    {tp : Clight.program} (htrans : SimplExpr.transl_program p = .ok tp) :
    match_prog p tp := by
  unfold SimplExpr.transl_program at htrans
  cases hpartial : transform_partial_program
      (SimplExpr.transl_fundef p.prog_comp_env)
      (Ctypes.program_of_program p) with
  | error msg => simp [hpartial] at htrans
  | ok p₁ =>
      simp only [hpartial, Res.bind_def, Res.bind] at htrans
      cases htrans
      refine ⟨?_, rfl⟩
      apply match_transform_partial_program2 SimplExprspec.tr_fundef Eq
        (fun _ f => SimplExpr.transl_fundef p.prog_comp_env f)
        (fun _ v => .ok v) p (Ctypes.program_of_program p) p₁
      · exact hpartial
      · intro id f tf h
        exact SimplExprspec.transl_fundef_spec h
      · intro id v tv h
        cases h
        rfl

section Preservation

variable (prog : Csyntax.program) (tprog : Clight.program)
variable (TRANSL : match_prog prog tprog)
include TRANSL

private abbrev ge := Csem.globalenv prog
private abbrev tge := Clight.globalenv tprog

/-- `SimplExprproof.comp_env_preserved`. -/
theorem comp_env_preserved :
    (tge tprog).genv_cenv = (ge prog).genv_cenv := by
  change tprog.prog_comp_env = prog.prog_comp_env
  have hbuild := tprog.prog_comp_env_eq
  rw [TRANSL.2, prog.prog_comp_env_eq] at hbuild
  exact (Res.ok.inj hbuild).symm

/-- `SimplExprproof.symbols_preserved`. -/
theorem symbols_preserved (id : Ident) :
    Genv.find_symbol (tge tprog).genv_genv id =
      Genv.find_symbol (ge prog).genv_genv id := by
  apply Genv.find_symbol_match
  exact Genv.globalenvs_match SimplExprspec.tr_fundef Eq prog
    (Ctypes.program_of_program prog) (Ctypes.program_of_program tprog)
    TRANSL.1

/-- `SimplExprproof.senv_preserved`. -/
theorem senv_preserved :
    Senv.equiv (Genv.to_senv (ge prog).genv_genv)
      (Genv.to_senv (tge tprog).genv_genv) :=
  Genv.senv_match SimplExprspec.tr_fundef Eq prog
    (Ctypes.program_of_program prog) (Ctypes.program_of_program tprog)
    TRANSL.1

/-- `SimplExprproof.function_ptr_translated`. -/
theorem function_ptr_translated {b : Block} {f : Csyntax.fundef}
    (hfind : Genv.find_funct_ptr (ge prog).genv_genv b = some f) :
    ∃ cu tf,
      Genv.find_funct_ptr (tge tprog).genv_genv b = some tf ∧
      SimplExprspec.tr_fundef cu f tf ∧ linkorder cu prog :=
  Genv.find_funct_ptr_match SimplExprspec.tr_fundef Eq prog
    TRANSL.1 hfind

/-- `SimplExprproof.functions_translated`. -/
theorem functions_translated {v : Val} {f : Csyntax.fundef}
    (hfind : Genv.find_funct (ge prog).genv_genv v = some f) :
    ∃ cu tf,
      Genv.find_funct (tge tprog).genv_genv v = some tf ∧
      SimplExprspec.tr_fundef cu f tf ∧ linkorder cu prog :=
  Genv.find_funct_match SimplExprspec.tr_fundef Eq prog TRANSL.1 hfind

omit TRANSL in
/-- `SimplExprproof.type_of_fundef_preserved`. -/
theorem type_of_fundef_preserved {cu : Csyntax.program}
    {f : Csyntax.fundef} {tf : Clight.fundef}
    (htrans : SimplExprspec.tr_fundef cu f tf) :
    Clight.type_of_fundef tf = Csyntax.type_of_fundef f := by
  cases htrans with
  | tr_external => rfl
  | tr_internal f tf hfun =>
      cases hfun
      simp only [Clight.type_of_fundef, Csyntax.type_of_fundef,
        Clight.type_of_function, Csyntax.type_of_function]
      congr

omit TRANSL in
/-- `SimplExprproof.function_return_preserved`. -/
theorem function_return_preserved {ce : composite_env}
    {f : Csyntax.function} {tf : Clight.function}
    (htrans : SimplExprspec.tr_function ce f tf) :
    tf.fn_return = f.fn_return := by
  cases htrans
  assumption

section Translation

variable (cunit : Csyntax.program)
variable (LINKORDER : linkorder cunit prog)
include LINKORDER

private abbrev ce := cunit.prog_comp_env

omit TRANSL LINKORDER in
/-- `SimplExprproof.eval_Ederef'`. -/
theorem eval_Ederef' {ge' : Clight.genv} {e : Clight.env}
    {le : Clight.temp_env} {m : Mem} {a : Clight.expr} {ty : Ctypes.type}
    {b : Block} {ofs : Ptrofs}
    (heval : Clight.eval_expr ge' e le m a (.Vptr b ofs)) :
    Clight.eval_lvalue ge' e le m (SimplExpr.Ederef' a ty) b ofs .Full := by
  cases a with
  | Eaddrof inner innerTy =>
      by_cases hty : ty = Clight.typeof inner
      · simp only [SimplExpr.Ederef']
        rw [if_pos hty]
        cases heval with
        | eval_Eaddrof _ _ _ _ hlvalue => exact hlvalue
        | eval_Elvalue _ _ _ _ _ hlvalue _ => cases hlvalue
      · simp only [SimplExpr.Ederef']
        rw [if_neg hty]
        exact .eval_Ederef (inner.Eaddrof innerTy) ty b ofs heval
  | _ => exact .eval_Ederef _ ty b ofs heval

omit TRANSL LINKORDER in
/-- `SimplExprproof.typeof_Ederef'`. -/
theorem typeof_Ederef' (a : Clight.expr) (ty : Ctypes.type) :
    Clight.typeof (SimplExpr.Ederef' a ty) = ty := by
  cases a with
  | Eaddrof inner innerTy =>
      by_cases hty : ty = Clight.typeof inner
      · simp only [SimplExpr.Ederef']
        rw [if_pos hty]
        exact hty.symm
      · simp only [SimplExpr.Ederef']
        rw [if_neg hty]
        rfl
  | _ => rfl

omit TRANSL LINKORDER in
/-- `SimplExprproof.eval_Eaddrof'`. -/
theorem eval_Eaddrof' {ge' : Clight.genv} {e : Clight.env}
    {le : Clight.temp_env} {m : Mem} {a : Clight.expr} {ty : Ctypes.type}
    {b : Block} {ofs : Ptrofs}
    (heval : Clight.eval_lvalue ge' e le m a b ofs .Full) :
    Clight.eval_expr ge' e le m (SimplExpr.Eaddrof' a ty) (.Vptr b ofs) := by
  cases a with
  | Ederef inner innerTy =>
      by_cases hty : ty = Clight.typeof inner
      · simp only [SimplExpr.Eaddrof']
        rw [if_pos hty]
        cases heval with
        | eval_Ederef _ _ _ _ harg => exact harg
      · simp only [SimplExpr.Eaddrof']
        rw [if_neg hty]
        exact .eval_Eaddrof (inner.Ederef innerTy) ty b ofs heval
  | _ => exact .eval_Eaddrof _ ty b ofs heval

omit TRANSL LINKORDER in
/-- `SimplExprproof.typeof_Eaddrof'`. -/
theorem typeof_Eaddrof' (a : Clight.expr) (ty : Ctypes.type) :
    Clight.typeof (SimplExpr.Eaddrof' a ty) = ty := by
  cases a with
  | Ederef inner innerTy =>
      by_cases hty : ty = Clight.typeof inner
      · simp only [SimplExpr.Eaddrof']
        rw [if_pos hty]
        exact hty.symm
      · simp only [SimplExpr.Eaddrof']
        rw [if_neg hty]
        rfl
  | _ => rfl

omit TRANSL LINKORDER in
/-- `SimplExprproof.eval_make_normalize`. -/
theorem eval_make_normalize {ge' : Clight.genv} {e : Clight.env}
    {le : Clight.temp_env} {m : Mem} {a : Clight.expr} {n : Int32}
    {sz : intsize} {sg sg₁ : signedness} {attr : Ctypes.attr}
    {width : Int} (hwidth : 0 < width)
    (hbound : width ≤ bitsize_intsize sz)
    (htype : Clight.typeof a = .Tint sz sg₁ attr)
    (heval : Clight.eval_expr ge' e le m a (.Vint n)) :
    Clight.eval_expr ge' e le m
      (SimplExpr.make_normalize sz sg width a)
      (.Vint (bitfield_normalize sz sg width n)) := by
  unfold SimplExpr.make_normalize bitfield_normalize
  split <;> rename_i hkind
  · simp only
    have hpow :
        (((2 ^ width.toNat - 1 : Nat) : Int)) =
          (2 : Int) ^ width.toNat - 1 := by
      rw [Int.ofNat_sub]
      · simp
      · exact Nat.one_le_iff_ne_zero.mpr (by simp)
    rw [I32.zero_ext_and, hpow]
    apply Clight.eval_expr.eval_Ebinop
    · exact heval
    · exact .eval_Econst_int _ _
    · rw [htype]
      cases sz <;> cases sg₁ <;> rfl
  · simp only
    let amount := I32.repr ((I32.wordsize : Int) - width)
    rw [htype]
    change Clight.eval_expr ge' e le m
      (.Ebinop .Oshr
        (.Ebinop .Oshl a (.Econst_int amount type_int32s) type_int32s)
        (.Econst_int amount type_int32s) (.Tint sz sg₁ attr))
      (.Vint (I32.sign_ext width.toNat n))
    have hwidthNonneg : 0 ≤ width := by omega
    have hwidthCast : (width.toNat : Int) = width :=
      Int.toNat_of_nonneg hwidthNonneg
    have hwidthNat : 0 < width.toNat := by omega
    have hbound32 : width ≤ (I32.wordsize : Int) := by
      cases sz <;> simp_all [bitsize_intsize, I32.wordsize] <;> omega
    have hamountNonneg : 0 ≤ (I32.wordsize : Int) - width := by omega
    have hamountLt : (I32.wordsize : Int) - width < I32.modulus := by
      have : (I32.wordsize : Int) < I32.modulus := by decide
      omega
    have hamountUnsigned : I32.unsigned amount =
        (I32.wordsize : Int) - width := by
      apply I32.unsigned_repr
      · exact hamountNonneg
      · have : I32.modulus - 1 = I32.max_unsigned := by rfl
        omega
    have hlt : I32.ltu amount I32.iwordsize = true := by
      simp only [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq]
      have hword : I32.iwordsize.toNat = I32.wordsize := by decide
      rw [hword]
      change amount.toNat < I32.wordsize
      change (amount.toNat : Int) =
        (I32.wordsize : Int) - width at hamountUnsigned
      omega
    have hshift : Clight.eval_expr ge' e le m
        (.Ebinop .Oshl a (.Econst_int amount type_int32s) type_int32s)
        (.Vint (I32.shl n amount)) := by
      apply Clight.eval_expr.eval_Ebinop
      · exact heval
      · exact .eval_Econst_int _ _
      · rw [htype]
        cases sz <;> cases sg₁ <;> simp_all [sem_binary_operation,
          sem_shl, sem_shift, classify_shift, Ctypes.typeconv,
          Clight.typeof, type_int32s, Ctypes.remove_attributes,
          Ctypes.change_attributes]
    have hresult : Clight.eval_expr ge' e le m
        (.Ebinop .Oshr
          (.Ebinop .Oshl a (.Econst_int amount type_int32s) type_int32s)
          (.Econst_int amount type_int32s) (.Tint sz sg₁ attr))
        (.Vint (I32.shr (I32.shl n amount) amount)) := by
      apply Clight.eval_expr.eval_Ebinop
      · exact hshift
      · exact .eval_Econst_int _ _
      · simp [sem_binary_operation, sem_shr, sem_shift, classify_shift,
          Ctypes.typeconv, Clight.typeof, hlt, type_int32s,
          Ctypes.remove_attributes, Ctypes.change_attributes]
    have hwidthLe : width.toNat ≤ I32.wordsize := by
      omega
    by_cases hfull : width.toNat = I32.wordsize
    · have hamountZero : amount = I32.zero := by
        unfold amount I32.zero
        congr 1
        omega
      rw [I32.sign_ext_above width.toNat n (by omega)]
      simpa only [hamountZero, I32.shl_zero, I32.shr_zero] using hresult
    · have hwidthLt : width.toNat < I32.wordsize :=
        Nat.lt_of_le_of_ne hwidthLe hfull
      have heq := I32.sign_ext_shr_shl width.toNat n hwidthNat hwidthLt
      have hamountEq : I32.repr (((I32.wordsize - width.toNat : Nat) : Int)) =
          amount := by
        unfold amount
        congr 1
        omega
      rw [hamountEq] at heq
      rw [heq]
      exact hresult

omit TRANSL LINKORDER in
/-- `SimplExprproof.tr_simple_nil`. -/
theorem tr_simple_nil :
    (∀ (le : Clight.temp_env) (dst : destination) (r : Csyntax.expr)
        (sl : List Clight.statement) (a : Clight.expr) (tmps : List Ident),
      SimplExprspec.tr_expr (ce cunit) le dst r sl a tmps →
      (dst = .For_val ∨ dst = .For_effects) →
      Cstrategy.simple r = true → sl = []) ∧
    (∀ (le : Clight.temp_env) (rl : Csyntax.exprlist)
        (sl : List Clight.statement) (al : List Clight.expr)
        (tmps : List Ident),
      SimplExprspec.tr_exprlist (ce cunit) le rl sl al tmps →
      Cstrategy.simplelist rl = true → sl = []) := by
  constructor
  · intro le dst r sl a tmps htr
    induction htr using SimplExprspec.tr_expr.rec
      (motive_2 := fun _ rl sl _ _ _ =>
        Cstrategy.simplelist rl = true → sl = [])
      (motive_3 := fun ty _ sl _ _ _ =>
        type_is_volatile ty = false → sl = [])
    all_goals
      intros <;>
      simp_all [Cstrategy.simple, Cstrategy.simplelist, SimplExprspec.final]
    all_goals
      rcases ‹_ = destination.For_val ∨ _ = destination.For_effects› with h | h <;>
        subst_vars <;> rfl
  · intro le rl sl al tmps htr
    induction htr using SimplExprspec.tr_exprlist.rec
      (motive_1 := fun _ dst r sl _ _ _ =>
        (dst = .For_val ∨ dst = .For_effects) →
        Cstrategy.simple r = true → sl = [])
      (motive_3 := fun ty _ sl _ _ _ =>
        type_is_volatile ty = false → sl = [])
    all_goals
      intros <;>
      simp_all [Cstrategy.simple, Cstrategy.simplelist, SimplExprspec.final]
    all_goals
      rcases ‹_ = destination.For_val ∨ _ = destination.For_effects› with h | h <;>
        subst_vars <;> rfl

omit TRANSL LINKORDER in
/-- `SimplExprproof.tr_simple_expr_nil`. -/
theorem tr_simple_expr_nil {le : Clight.temp_env} {dst : destination}
    {r : Csyntax.expr} {sl : List Clight.statement} {a : Clight.expr}
    {tmps : List Ident}
    (htr : SimplExprspec.tr_expr (ce cunit) le dst r sl a tmps)
    (hdst : dst = .For_val ∨ dst = .For_effects)
    (hsimple : Cstrategy.simple r = true) : sl = [] :=
  (tr_simple_nil cunit).1 le dst r sl a tmps htr hdst hsimple

omit TRANSL LINKORDER in
/-- `SimplExprproof.tr_simple_exprlist_nil`. -/
theorem tr_simple_exprlist_nil {le : Clight.temp_env} {rl : Csyntax.exprlist}
    {sl : List Clight.statement} {al : List Clight.expr} {tmps : List Ident}
    (htr : SimplExprspec.tr_exprlist (ce cunit) le rl sl al tmps)
    (hsimple : Cstrategy.simplelist rl = true) : sl = [] :=
  (tr_simple_nil cunit).2 le rl sl al tmps htr hsimple

omit LINKORDER in
/-- `SimplExprproof.deref_loc_translated`. -/
theorem deref_loc_translated {ty : Ctypes.type} {m : Mem} {b : Block}
    {ofs : Ptrofs} {bf : bitfield} {t : Trace} {v : Val}
    (hderef : Csem.deref_loc (ge prog) ty m b ofs bf t v) :
    match chunk_for_volatile_type ty bf with
    | none => t = E0 ∧ Clight.deref_loc ty m b ofs bf v
    | some chunk => bf = .Full ∧
        VolatileLoad (Genv.to_senv (tge tprog).genv_genv)
          chunk m b ofs t v := by
  cases hderef with
  | deref_loc_value chunk v hmode hvol hload =>
      simpa [chunk_for_volatile_type, hvol] using
        (Clight.deref_loc.deref_loc_value chunk v hmode hload)
  | deref_loc_volatile chunk t v hmode hvol hload =>
      simpa [chunk_for_volatile_type, hvol, hmode] using
        (volatile_load_preserved (senv_preserved prog tprog TRANSL) hload)
  | deref_loc_reference hmode =>
      simpa [chunk_for_volatile_type, hmode] using
        (Clight.deref_loc.deref_loc_reference (ty := ty) (m := m)
          (b := b) (ofs := ofs) hmode)
  | deref_loc_copy hmode =>
      simpa [chunk_for_volatile_type, hmode] using
        (Clight.deref_loc.deref_loc_copy (ty := ty) (m := m)
          (b := b) (ofs := ofs) hmode)
  | deref_loc_bitfield sz sg pos width v hload =>
      have hcl := Clight.deref_loc.deref_loc_bitfield sz sg pos width v hload
      by_cases hvol : type_is_volatile ty = true
      · cases hmode : access_mode ty <;>
          simpa [chunk_for_volatile_type, hvol, hmode] using hcl
      · simpa [chunk_for_volatile_type, hvol] using hcl

omit LINKORDER in
/-- `SimplExprproof.assign_loc_translated`. -/
theorem assign_loc_translated {ty : Ctypes.type} {m : Mem} {b : Block}
    {ofs : Ptrofs} {bf : bitfield} {v : Val} {t : Trace} {m' : Mem}
    {v' : Val}
    (hassign : Csem.assign_loc (ge prog) ty m b ofs bf v t m' v') :
    match chunk_for_volatile_type ty bf with
    | none => t = E0 ∧
        Clight.assign_loc (tge tprog).genv_cenv ty m b ofs bf v m'
    | some chunk => bf = .Full ∧
        VolatileStore (Genv.to_senv (tge tprog).genv_genv)
          chunk m b ofs v t m' := by
  cases hassign with
  | assign_loc_value v chunk m' hmode hvol hstore =>
      simpa [chunk_for_volatile_type, hvol] using
        (Clight.assign_loc.assign_loc_value
          (ce := (tge tprog).genv_cenv) v chunk m' hmode hstore)
  | assign_loc_volatile v chunk t m' hmode hvol hstore =>
      simpa [chunk_for_volatile_type, hvol, hmode] using
        (volatile_store_preserved (senv_preserved prog tprog TRANSL) hstore)
  | assign_loc_copy b' ofs' bytes m' hmode hsrc hdst hsep hload hstore =>
      have hcl : Clight.assign_loc (ge prog).genv_cenv ty m b ofs .Full
          (.Vptr b' ofs') m' :=
        .assign_loc_copy b' ofs' bytes m' hmode
          (fun _ => hsrc) (fun _ => hdst) hsep hload hstore
      have hcl' : Clight.assign_loc (tge tprog).genv_cenv ty m b ofs .Full
          (.Vptr b' ofs') m' := by
        rw [comp_env_preserved prog tprog TRANSL]
        exact hcl
      simpa [chunk_for_volatile_type, hmode] using hcl'
  | assign_loc_bitfield sz sg pos width v m' v' hstore =>
      have hcl := Clight.assign_loc.assign_loc_bitfield
        (ce := (tge tprog).genv_cenv) sz sg pos width v m' v' hstore
      by_cases hvol : type_is_volatile ty = true
      · cases hmode : access_mode ty <;>
          simpa [chunk_for_volatile_type, hvol, hmode] using hcl
      · simpa [chunk_for_volatile_type, hvol] using hcl

/-- `SimplExprproof.is_bitfield_access_sound`. -/
theorem is_bitfield_access_sound {e : Clight.env} {le : Clight.temp_env}
    {m : Mem} {a : Clight.expr} {b : Block} {ofs : Ptrofs}
    {bf bf' : bitfield}
    (heval : Clight.eval_lvalue (tge tprog) e le m a b ofs bf)
    (htr : SimplExprspec.tr_is_bitfield_access (ce cunit) a bf') :
    bf' = bf := by
  have hcomposite : ∀ {id : Ident} {co co' : composite},
      PTree.get id (tge tprog).genv_cenv = some co →
      PTree.get id (ce cunit) = some co' →
      co' = co ∧ complete_members (ce cunit) co.co_members = true := by
    intro id co co' htarget hsource
    rw [comp_env_preserved prog tprog TRANSL] at htarget
    change PTree.get id prog.prog_comp_env = some co at htarget
    have hlinked := LINKORDER.2 id co' hsource
    rw [htarget] at hlinked
    have heq : co' = co := Option.some.inj hlinked.symm
    subst co'
    exact ⟨rfl, (build_composite_env_consistent cunit.prog_types
      (ce cunit) cunit.prog_comp_env_eq id co hsource).co_consistent_complete⟩
  cases heval with
  | eval_Evar_local => simpa [SimplExprspec.tr_is_bitfield_access] using htr
  | eval_Evar_global => simpa [SimplExprspec.tr_is_bitfield_access] using htr
  | eval_Ederef => simpa [SimplExprspec.tr_is_bitfield_access] using htr
  | eval_Efield_struct a field ty loc ofs id co attr delta bf
      harg htype hcomp hoff =>
      simp only [SimplExprspec.tr_is_bitfield_access, htype] at htr
      obtain ⟨co', delta', hsource, hoff'⟩ := htr
      obtain ⟨hco, hcomplete⟩ := hcomposite hcomp hsource
      subst co'
      have hstable := Ctypes.field_offset_stable (ce cunit)
        prog.prog_comp_env LINKORDER.2 field co.co_members hcomplete
      rw [comp_env_preserved prog tprog TRANSL] at hoff
      change field_offset prog.prog_comp_env field co.co_members =
        .ok (delta, bf) at hoff
      rw [hstable, hoff'] at hoff
      exact congrArg (fun pair => pair.2) (Res.ok.inj hoff)
  | eval_Efield_union a field ty loc ofs id co attr delta bf
      harg htype hcomp hoff =>
      simp only [SimplExprspec.tr_is_bitfield_access, htype] at htr
      obtain ⟨co', delta', hsource, hoff'⟩ := htr
      obtain ⟨hco, hcomplete⟩ := hcomposite hcomp hsource
      subst co'
      have hstable := Ctypes.union_field_offset_stable (ce cunit)
        prog.prog_comp_env LINKORDER.2 field co.co_members hcomplete
      rw [comp_env_preserved prog tprog TRANSL] at hoff
      change union_field_offset prog.prog_comp_env field co.co_members =
        .ok (delta, bf) at hoff
      rw [hstable, hoff'] at hoff
      exact congrArg (fun pair => pair.2) (Res.ok.inj hoff)

omit TRANSL LINKORDER in
/-- `SimplExprproof.make_assign_value_sound`. -/
theorem make_assign_value_sound {ty : Ctypes.type} {m : Mem} {b : Block}
    {ofs : Ptrofs} {bf : bitfield} {v : Val} {t : Trace} {m' : Mem}
    {v' : Val}
    (hassign : Csem.assign_loc (ge prog) ty m b ofs bf v t m' v')
    {ge' : Clight.genv} {e : Clight.env} {le : Clight.temp_env}
    {m'' : Mem} {r : Clight.expr} (htype : Clight.typeof r = ty)
    (heval : Clight.eval_expr ge' e le m'' r v) :
    Clight.eval_expr ge' e le m'' (make_assign_value bf r) v' := by
  cases hassign with
  | assign_loc_value => simpa [make_assign_value] using heval
  | assign_loc_volatile => simpa [make_assign_value] using heval
  | assign_loc_copy => simpa [make_assign_value] using heval
  | assign_loc_bitfield sz sg pos width v m' v' hstore =>
      cases hstore with
      | store_bitfield_intro sz sg₁ attr sg pos width m addr c n m'
          hpos hwidth hfit hsg hload hstore =>
          simp only [make_assign_value]
          exact eval_make_normalize hwidth.1 hwidth.2 htype heval

omit TRANSL LINKORDER in
/-- `SimplExprproof.typeof_make_assign_value`. -/
theorem typeof_make_assign_value (bf : bitfield) (r : Clight.expr) :
    Clight.typeof (make_assign_value bf r) = Clight.typeof r := by
  cases bf with
  | Full => rfl
  | Bits sz sg pos width =>
      simp only [make_assign_value, SimplExpr.make_normalize]
      split <;> rfl

private def SimpleRResult (e : Csem.env) (m : Mem)
    (r : Csyntax.expr) (v : Val) : Prop :=
  ∀ (le : Clight.temp_env) (dst : destination)
      (sl : List Clight.statement) (a : Clight.expr) (tmps : List Ident),
    tr_expr (ce cunit) le dst r sl a tmps →
    match dst with
    | .For_val => sl = [] ∧ Csyntax.typeof r = Clight.typeof a ∧
        Clight.eval_expr (tge tprog) e le m a v
    | .For_effects => sl = []
    | .For_set sd => ∃ b, sl = do_set sd b ∧
        Csyntax.typeof r = Clight.typeof b ∧
        Clight.eval_expr (tge tprog) e le m b v

private def SimpleLResult (e : Csem.env) (m : Mem)
    (l : Csyntax.expr) (b : Block) (ofs : Ptrofs) (bf : bitfield) : Prop :=
  ∀ (le : Clight.temp_env) (sl : List Clight.statement)
      (a : Clight.expr) (tmps : List Ident),
    tr_expr (ce cunit) le .For_val l sl a tmps →
    sl = [] ∧ Csyntax.typeof l = Clight.typeof a ∧
      Clight.eval_lvalue (tge tprog) e le m a b ofs bf

omit TRANSL LINKORDER in
private theorem finishSimpleResult {e : Csem.env} {m : Mem}
    {r : Csyntax.expr} {a : Clight.expr} {v : Val} {dst : destination}
    (htype : Csyntax.typeof r = Clight.typeof a)
    (heval : Clight.eval_expr (tge tprog) e le m a v) :
    match dst with
    | .For_val => final dst a = [] ∧
        Csyntax.typeof r = Clight.typeof a ∧
        Clight.eval_expr (tge tprog) e le m a v
    | .For_effects => final dst a = []
    | .For_set sd => ∃ b, final dst a = do_set sd b ∧
        Csyntax.typeof r = Clight.typeof b ∧
        Clight.eval_expr (tge tprog) e le m b v := by
  cases dst with
  | For_val => exact ⟨rfl, htype, heval⟩
  | For_effects => rfl
  | For_set sd => exact ⟨a, rfl, htype, heval⟩

omit LINKORDER in
mutual
  private theorem trSimpleR {e : Csem.env} {m : Mem}
      {r : Csyntax.expr} {v : Val}
      (hs : Cstrategy.eval_simple_rvalue (ge prog) e m r v) :
      SimpleRResult tprog cunit e m r v := by
    cases hs with
    | esr_val v ty =>
        intro le dst sl a tmps htr
        cases htr with
        | tr_val_effect => rfl
        | tr_val_value le v ty a tmps htype heval =>
            exact ⟨rfl, htype.symm,
              heval (tge tprog) e le m (fun _ _ => rfl)⟩
        | tr_val_set le sd v ty a any tmps htype heval =>
            exact ⟨a, rfl, htype.symm,
              heval (tge tprog) e le m (fun _ _ => rfl)⟩
    | esr_rvalof b ofs bf l ty v hl htype hvolatile hderef =>
        intro le dst sl a tmps htr
        cases htr with
        | tr_valof le dst l ty tmps sl₁ a₁ tmps₁ sl₂ a₂ tmps₂
            htr₁ htr₂ hdisj hsub₁ hsub₂ =>
            cases htr₂ with
            | tr_rvalof_nonvol ty' a' tmps' hnonvol =>
                obtain ⟨hsl, htype₁, heval₁⟩ :=
                  trSimpleL hl le sl₁ a tmps₁ htr₁
                subst sl₁
                have hderef' := deref_loc_translated prog tprog TRANSL hderef
                simp [chunk_for_volatile_type, hvolatile] at hderef'
                have htargetType : Clight.typeof a = ty := by
                  exact (htype.trans htype₁).symm
                have heval : Clight.eval_expr (tge tprog) e le m a v :=
                  .eval_Elvalue a b ofs bf v heval₁ (by
                    rw [htargetType]
                    exact hderef')
                simpa only [List.nil_append] using
                  (finishSimpleResult tprog (r := Csyntax.expr.Evalof l ty)
                    (a := a) (dst := dst) (htype.trans htype₁) heval)
            | tr_rvalof_vol ty' a' t bf' tmps' hvol ht hbf =>
                rw [← htype, hvolatile] at hvol
                contradiction
    | esr_addrof b ofs l ty hl =>
        intro le dst sl a tmps htr
        cases htr with
        | tr_addrof le dst l ty tmps sl₁ a₁ htr₁ =>
            obtain ⟨hsl, htype₁, heval₁⟩ :=
              trSimpleL hl le sl₁ a₁ tmps htr₁
            subst sl₁
            have heval : Clight.eval_expr (tge tprog) e le m
                (Eaddrof' a₁ ty) (.Vptr b ofs) :=
              eval_Eaddrof' (ty := ty) heval₁
            simpa only [List.nil_append] using
              (finishSimpleResult tprog
                (r := Csyntax.expr.Eaddrof l ty) (a := Eaddrof' a₁ ty)
                (dst := dst) (by simp [Csyntax.typeof, typeof_Eaddrof']) heval)
    | esr_unop op r₁ ty v₁ v hr hsem =>
        intro le dst sl a tmps htr
        cases htr with
        | tr_unop le dst op r₁ ty tmps sl₁ a₁ htr₁ =>
            obtain ⟨hsl, htype₁, heval₁⟩ :=
              trSimpleR hr le .For_val sl₁ a₁ tmps htr₁
            subst sl₁
            have heval : Clight.eval_expr (tge tprog) e le m
                (.Eunop op a₁ ty) v :=
              .eval_Eunop op a₁ ty v₁ v heval₁ (by
                rw [← htype₁]
                exact hsem)
            simpa only [List.nil_append] using
              (finishSimpleResult tprog
                (r := Csyntax.expr.Eunop op r₁ ty)
                (a := Clight.expr.Eunop op a₁ ty) (dst := dst) rfl heval)
    | esr_binop op r₁ r₂ ty v₁ v₂ v hr₁ hr₂ hsem =>
        intro le dst sl a tmps htr
        cases htr with
        | tr_binop le dst op r₁ r₂ ty sl₁ a₁ tmps₁ sl₂ a₂ tmps₂ tmps
            htr₁ htr₂ hdisj hsub₁ hsub₂ =>
            obtain ⟨hsl₁, htype₁, heval₁⟩ :=
              trSimpleR hr₁ le .For_val sl₁ a₁ tmps₁ htr₁
            obtain ⟨hsl₂, htype₂, heval₂⟩ :=
              trSimpleR hr₂ le .For_val sl₂ a₂ tmps₂ htr₂
            subst sl₁
            subst sl₂
            have hsem' : sem_binary_operation (tge tprog) op v₁
                (Clight.typeof a₁) v₂ (Clight.typeof a₂) m = some v := by
              change sem_binary_operation (tge tprog).genv_cenv op v₁
                (Clight.typeof a₁) v₂ (Clight.typeof a₂) m = some v
              rw [comp_env_preserved prog tprog TRANSL, ← htype₁, ← htype₂]
              exact hsem
            have heval : Clight.eval_expr (tge tprog) e le m
                (.Ebinop op a₁ a₂ ty) v :=
              .eval_Ebinop op a₁ a₂ ty v₁ v₂ v heval₁ heval₂ hsem'
            simpa only [List.nil_append] using
              (finishSimpleResult tprog
                (r := Csyntax.expr.Ebinop op r₁ r₂ ty)
                (a := Clight.expr.Ebinop op a₁ a₂ ty) (dst := dst) rfl heval)
    | esr_cast ty r₁ v₁ v hr hsem =>
        intro le dst sl a tmps htr
        cases htr with
        | tr_cast_effects le r₁ ty sl₁ a₁ any tmps htr₁ =>
            exact trSimpleR hr le .For_effects _ a₁ tmps htr₁
        | tr_cast_val le dst r₁ ty sl₁ a₁ tmps htr₁ =>
            obtain ⟨hsl, htype₁, heval₁⟩ :=
              trSimpleR hr le .For_val sl₁ a₁ tmps htr₁
            subst sl₁
            have heval : Clight.eval_expr (tge tprog) e le m
                (.Ecast a₁ ty) v :=
              .eval_Ecast a₁ ty v₁ v heval₁ (by
                rw [← htype₁]
                exact hsem)
            simpa only [List.nil_append] using
              (finishSimpleResult tprog
                (r := Csyntax.expr.Ecast r₁ ty)
                (a := Clight.expr.Ecast a₁ ty) (dst := dst) rfl heval)
    | esr_sizeof ty₁ ty =>
        intro le dst sl a tmps htr
        cases htr with
        | tr_sizeof le dst ty₁ ty tmps =>
            have heval : Clight.eval_expr (tge tprog) e le m
                (.Esizeof ty₁ ty)
                (Vptrofs (POfs.repr (sizeof (ge prog) ty₁))) := by
              rw [← comp_env_preserved prog tprog TRANSL]
              exact .eval_Esizeof ty₁ ty
            exact finishSimpleResult tprog
              (r := Csyntax.expr.Esizeof ty₁ ty)
              (a := Clight.expr.Esizeof ty₁ ty) (dst := dst) rfl heval
    | esr_alignof ty₁ ty =>
        intro le dst sl a tmps htr
        cases htr with
        | tr_alignof le dst ty₁ ty tmps =>
            have heval : Clight.eval_expr (tge tprog) e le m
                (.Ealignof ty₁ ty)
                (Vptrofs (POfs.repr (alignof (ge prog) ty₁))) := by
              rw [← comp_env_preserved prog tprog TRANSL]
              exact .eval_Ealignof ty₁ ty
            exact finishSimpleResult tprog
              (r := Csyntax.expr.Ealignof ty₁ ty)
              (a := Clight.expr.Ealignof ty₁ ty) (dst := dst) rfl heval

  private theorem trSimpleL {e : Csem.env} {m : Mem}
      {l : Csyntax.expr} {b : Block} {ofs : Ptrofs} {bf : bitfield}
      (hs : Cstrategy.eval_simple_lvalue (ge prog) e m l b ofs bf) :
      SimpleLResult tprog cunit e m l b ofs bf := by
    cases hs with
    | esl_loc =>
        intro le sl a tmps htr
        cases htr
    | esl_var_local id ty b hget =>
        intro le sl a tmps htr
        cases htr with
        | tr_var => exact ⟨rfl, rfl, .eval_Evar_local id b ty hget⟩
    | esl_var_global id ty b hlocal hsymbol =>
        intro le sl a tmps htr
        cases htr with
        | tr_var =>
            refine ⟨rfl, rfl, .eval_Evar_global id b ty hlocal ?_⟩
            rw [symbols_preserved prog tprog TRANSL]
            exact hsymbol
    | esl_deref r ty b ofs hr =>
        intro le sl a tmps htr
        cases htr with
        | tr_deref le dst r ty sl₁ a₁ tmps htr₁ =>
            obtain ⟨hsl, htype₁, heval₁⟩ :=
              trSimpleR hr le .For_val sl₁ a₁ tmps htr₁
            subst sl₁
            exact ⟨rfl, by simp [Csyntax.typeof, typeof_Ederef'],
              eval_Ederef' heval₁⟩
    | esl_field_struct r field ty b ofs id co attr delta bf hr htype hcomp hoff =>
        intro le sl a tmps htr
        cases htr with
        | tr_field le dst r field ty sl₁ a₁ tmps htr₁ =>
            obtain ⟨hsl, htype₁, heval₁⟩ :=
              trSimpleR hr le .For_val sl₁ a₁ tmps htr₁
            subst sl₁
            have hcomp' : PTree.get id (tge tprog).genv_cenv = some co := by
              rw [comp_env_preserved prog tprog TRANSL]
              exact hcomp
            have hoff' : field_offset (tge tprog).genv_cenv field co.co_members =
                .ok (delta, bf) := by
              rw [comp_env_preserved prog tprog TRANSL]
              exact hoff
            have htype' : Clight.typeof a₁ = .Tstruct id attr := by
              rw [← htype₁]
              exact htype
            exact ⟨rfl, rfl,
              .eval_Efield_struct a₁ field ty b ofs id co attr delta bf
                heval₁ htype' hcomp' hoff'⟩
    | esl_field_union r field ty b ofs id co attr delta bf hr htype hoff hcomp =>
        intro le sl a tmps htr
        cases htr with
        | tr_field le dst r field ty sl₁ a₁ tmps htr₁ =>
            obtain ⟨hsl, htype₁, heval₁⟩ :=
              trSimpleR hr le .For_val sl₁ a₁ tmps htr₁
            subst sl₁
            have hcomp' : PTree.get id (tge tprog).genv_cenv = some co := by
              rw [comp_env_preserved prog tprog TRANSL]
              exact hcomp
            have hoff' : union_field_offset (tge tprog).genv_cenv field
                co.co_members = .ok (delta, bf) := by
              rw [comp_env_preserved prog tprog TRANSL]
              exact hoff
            have htype' : Clight.typeof a₁ = .Tunion id attr := by
              rw [← htype₁]
              exact htype
            exact ⟨rfl, rfl,
              .eval_Efield_union a₁ field ty b ofs id co attr delta bf
                heval₁ htype' hcomp' hoff'⟩
end

omit LINKORDER in
/-- `SimplExprproof.tr_simple`. -/
theorem tr_simple (e : Csem.env) (m : Mem) :
    (∀ (r : Csyntax.expr) (v : Val),
      Cstrategy.eval_simple_rvalue (ge prog) e m r v →
      ∀ (le : Clight.temp_env) (dst : destination)
          (sl : List Clight.statement) (a : Clight.expr) (tmps : List Ident),
        tr_expr (ce cunit) le dst r sl a tmps →
        match dst with
        | .For_val => sl = [] ∧ Csyntax.typeof r = Clight.typeof a ∧
            Clight.eval_expr (tge tprog) e le m a v
        | .For_effects => sl = []
        | .For_set sd => ∃ b, sl = do_set sd b ∧
            Csyntax.typeof r = Clight.typeof b ∧
            Clight.eval_expr (tge tprog) e le m b v) ∧
    (∀ (l : Csyntax.expr) (b : Block) (ofs : Ptrofs) (bf : bitfield),
      Cstrategy.eval_simple_lvalue (ge prog) e m l b ofs bf →
      ∀ (le : Clight.temp_env) (sl : List Clight.statement)
          (a : Clight.expr) (tmps : List Ident),
        tr_expr (ce cunit) le .For_val l sl a tmps →
        sl = [] ∧ Csyntax.typeof l = Clight.typeof a ∧
          Clight.eval_lvalue (tge tprog) e le m a b ofs bf) := by
  constructor
  · intro r v hs
    exact trSimpleR (prog := prog) (tprog := tprog) (TRANSL := TRANSL)
      (cunit := cunit) hs
  · intro l b ofs bf hs
    exact trSimpleL (prog := prog) (tprog := tprog) (TRANSL := TRANSL)
      (cunit := cunit) hs

omit LINKORDER in
/-- `SimplExprproof.tr_simple_rvalue`. -/
theorem tr_simple_rvalue {e : Csem.env} {m : Mem} {r : Csyntax.expr}
    {v : Val} (hs : Cstrategy.eval_simple_rvalue (ge prog) e m r v)
    {le : Clight.temp_env} {dst : destination}
    {sl : List Clight.statement} {a : Clight.expr} {tmps : List Ident}
    (htr : tr_expr (ce cunit) le dst r sl a tmps) :
    match dst with
    | .For_val => sl = [] ∧ Csyntax.typeof r = Clight.typeof a ∧
        Clight.eval_expr (tge tprog) e le m a v
    | .For_effects => sl = []
    | .For_set sd => ∃ b, sl = do_set sd b ∧
        Csyntax.typeof r = Clight.typeof b ∧
        Clight.eval_expr (tge tprog) e le m b v := by
  cases dst <;>
    exact (tr_simple prog tprog TRANSL cunit e m).1
      r v hs le _ sl a tmps htr

omit LINKORDER in
/-- `SimplExprproof.tr_simple_lvalue`. -/
theorem tr_simple_lvalue {e : Csem.env} {m : Mem} {l : Csyntax.expr}
    {b : Block} {ofs : Ptrofs} {bf : bitfield}
    (hs : Cstrategy.eval_simple_lvalue (ge prog) e m l b ofs bf)
    {le : Clight.temp_env} {sl : List Clight.statement} {a : Clight.expr}
    {tmps : List Ident}
    (htr : tr_expr (ce cunit) le .For_val l sl a tmps) :
    sl = [] ∧ Csyntax.typeof l = Clight.typeof a ∧
      Clight.eval_lvalue (tge tprog) e le m a b ofs bf :=
  (tr_simple prog tprog TRANSL cunit e m).2 l b ofs bf hs le sl a tmps htr

omit LINKORDER in
/-- `SimplExprproof.tr_simple_exprlist`. -/
theorem tr_simple_exprlist {le : Clight.temp_env} {rl : Csyntax.exprlist}
    {sl : List Clight.statement} {al : List Clight.expr} {tmps : List Ident}
    (htr : tr_exprlist (ce cunit) le rl sl al tmps)
    {e : Csem.env} {m : Mem} {tyl : List Ctypes.type} {vl : List Val}
    (hs : Cstrategy.eval_simple_list (ge prog) e m rl tyl vl) :
    sl = [] ∧ Clight.eval_exprlist (tge tprog) e le m al tyl vl := by
  induction hs generalizing sl al tmps with
  | esrl_nil =>
      cases htr with
      | tr_nil => exact ⟨rfl, .eval_Enil⟩
  | esrl_cons r rl ty tyl v vl v' hr hcast htail ih =>
      cases htr with
      | tr_cons le r rl sl₁ a₁ tmps₁ sl₂ al₂ tmps₂ tmps
          htr₁ htr₂ hdisj hsub₁ hsub₂ =>
          obtain ⟨hsl₁, htype₁, heval₁⟩ :=
            tr_simple_rvalue prog tprog TRANSL cunit hr htr₁
          obtain ⟨hsl₂, heval₂⟩ := ih htr₂
          subst sl₁
          subst sl₂
          refine ⟨rfl, .eval_Econs a₁ al₂ ty tyl v' v vl heval₁ ?_ heval₂⟩
          rw [← htype₁]
          exact hcast

omit TRANSL LINKORDER in
/-- `SimplExprproof.typeof_context`. -/
theorem typeof_context {k₁ k₂ : Csem.kind} {C : Csyntax.expr → Csyntax.expr}
    (hctx : Cstrategy.leftcontext k₁ k₂ C) {e₁ e₂ : Csyntax.expr}
    (htype : Csyntax.typeof e₁ = Csyntax.typeof e₂) :
    Csyntax.typeof (C e₁) = Csyntax.typeof (C e₂) := by
  cases hctx <;> simp_all [Csyntax.typeof]

omit TRANSL LINKORDER in
/-- `SimplExprproof.sem_cast_deterministic`. -/
theorem sem_cast_deterministic {v : Val} {ty ty' : Ctypes.type}
    {m₁ m₂ : Mem} {v₁ v₂ : Val}
    (h₁ : sem_cast v ty ty' m₁ = some v₁)
    (h₂ : sem_cast v ty ty' m₂ = some v₂) : v₁ = v₂ := by
  unfold sem_cast at h₁ h₂
  generalize classify_cast ty ty' = c at h₁ h₂
  cases c <;> cases v <;> simp_all
  all_goals
    split at h₁ <;> split at h₂ <;> simp_all

omit TRANSL LINKORDER in
/-- `SimplExprproof.eval_simpl_expr_sound`. -/
theorem eval_simpl_expr_sound {e : Clight.env} {le : Clight.temp_env}
    {m : Mem} {a : Clight.expr} {v : Val}
    (heval : Clight.eval_expr (tge tprog) e le m a v) :
    match eval_simpl_expr a with
    | some v' => v' = v
    | none => True := by
  induction heval using (Clight.eval_expr.rec
      (motive_2 := fun _ _ _ _ _ => True)) with
  | eval_Ecast a ty v₁ v harg hsem ih =>
      simp only [eval_simpl_expr]
      cases hopt : eval_simpl_expr a with
      | none => simp
      | some v' =>
          have hv' : v' = v₁ := by simpa [hopt] using ih
          subst v'
          cases hcast : sem_cast v₁ (Clight.typeof a) ty Mem.empty with
          | none => simp [hcast]
          | some v₂ =>
              simpa [hcast] using sem_cast_deterministic hcast hsem
  | eval_Elvalue a loc ofs bf v hlvalue hderef =>
      cases hlvalue <;> simp [eval_simpl_expr]
  | eval_Evar_local | eval_Evar_global | eval_Ederef
    | eval_Efield_struct | eval_Efield_union => trivial
  | _ => simp_all [eval_simpl_expr]

omit TRANSL LINKORDER in
private theorem empty_valid_pointer_false (block : Block) (ofs : Int) :
    Mem.valid_pointer Mem.empty block ofs = false := by
  apply Bool.eq_false_iff.mpr
  intro hvalid
  exact Mem.perm_empty block ofs .Cur .Nonempty
    ((Mem.valid_pointer_nonempty_perm Mem.empty block ofs).mp hvalid)

omit TRANSL LINKORDER in
private theorem empty_weak_valid_pointer_false (block : Block) (ofs : Int) :
    Mem.weak_valid_pointer Mem.empty block ofs = false := by
  simp [Mem.weak_valid_pointer, empty_valid_pointer_false]

omit TRANSL LINKORDER in
/-- `SimplExprproof.static_bool_val_sound`. -/
theorem static_bool_val_sound {v : Val} {ty : Ctypes.type} {m : Mem}
    {b : Bool} (hbool : bool_val v ty Mem.empty = some b) :
    bool_val v ty m = some b := by
  unfold bool_val at hbool ⊢
  generalize classify_bool ty = c at hbool ⊢
  cases c <;> cases v <;> cases hptr : Archi.ptr64 <;>
    simp_all [empty_weak_valid_pointer_false]

variable [ExternalCalls]

omit TRANSL LINKORDER in
/-- `SimplExprproof.step_makeif`. -/
theorem step_makeif {f : Clight.function} {a : Clight.expr}
    {s₁ s₂ : Clight.statement} {k : Clight.cont} {e : Clight.env}
    {le : Clight.temp_env} {m : Mem} {v : Val} {b : Bool}
    (heval : Clight.eval_expr (tge tprog) e le m a v)
    (hbool : bool_val v (Clight.typeof a) m = some b) :
    Smallstep.Star Clight.step1 (tge tprog)
      (.State f (makeif a s₁ s₂) k e le m) E0
      (.State f (if b then s₁ else s₂) k e le m) := by
  cases hopt : eval_simpl_expr a with
  | none =>
      apply Smallstep.star_one Clight.step1
      change Clight.step (tge tprog) (Clight.function_entry1 (tge tprog))
        _ E0 _
      simpa [makeif, hopt] using
        (Clight.step.step_ifthenelse f a s₁ s₂ k e le m v b heval hbool)
  | some v' =>
      have hv : v' = v := by
        simpa [hopt] using eval_simpl_expr_sound (tprog := tprog) heval
      subst v'
      cases hempty : bool_val v (Clight.typeof a) Mem.empty with
      | none =>
          apply Smallstep.star_one Clight.step1
          change Clight.step (tge tprog) (Clight.function_entry1 (tge tprog))
            _ E0 _
          simpa [makeif, hopt, hempty] using
            (Clight.step.step_ifthenelse f a s₁ s₂ k e le m v b heval hbool)
      | some b' =>
          have hbool' := static_bool_val_sound (m := m) hempty
          have hb : b' = b := Option.some.inj (hbool'.symm.trans hbool)
          subst b'
          cases b with
          | false =>
              simpa [makeif, hopt, hempty] using
                (Smallstep.Star.refl (step := Clight.step1) (ge := tge tprog)
                  (Clight.state.State f s₂ k e le m))
          | true =>
              simpa [makeif, hopt, hempty] using
                (Smallstep.Star.refl (step := Clight.step1) (ge := tge tprog)
                  (Clight.state.State f s₁ k e le m))

omit LINKORDER in
/-- `SimplExprproof.step_make_set`. -/
theorem step_make_set {id : Ident} {a : Clight.expr} {ty : Ctypes.type}
    {m : Mem} {block : Block} {ofs : Ptrofs} {bf : bitfield} {t : Trace}
    {v : Val} {e : Clight.env} {le : Clight.temp_env}
    {f : Clight.function} {k : Clight.cont}
    (hderef : Csem.deref_loc (ge prog) ty m block ofs bf t v)
    (hlvalue : Clight.eval_lvalue (tge tprog) e le m a block ofs bf)
    (htype : Clight.typeof a = ty) :
    Clight.step1 (tge tprog)
      (.State f (make_set bf id a) k e le m) t
      (.State f .Sskip k e (PTree.set id v le) m) := by
  subst ty
  have htranslated := deref_loc_translated prog tprog TRANSL hderef
  cases hchunk : chunk_for_volatile_type (Clight.typeof a) bf with
  | none =>
      rw [hchunk] at htranslated
      obtain ⟨rfl, hderef'⟩ := htranslated
      change Clight.step (tge tprog) (Clight.function_entry1 (tge tprog))
        _ E0 _
      simpa [make_set, hchunk] using
        (Clight.step.step_set f id a k e le m v
          (Clight.eval_expr.eval_Elvalue a block ofs bf v hlvalue hderef'))
  | some chunk =>
      rw [hchunk] at htranslated
      obtain ⟨rfl, hvolatile⟩ := htranslated
      let ptrTy : Ctypes.type := .Tpointer (Clight.typeof a) noattr
      have haddrof : Clight.eval_expr (tge tprog) e le m
          (.Eaddrof a ptrTy) (.Vptr block ofs) :=
        .eval_Eaddrof a ptrTy block ofs hlvalue
      have hcast : sem_cast (.Vptr block ofs) ptrTy ptrTy m =
          some (.Vptr block ofs) := by
        simp [ptrTy, sem_cast, classify_cast]
      have hargs : Clight.eval_exprlist (tge tprog) e le m
          [.Eaddrof a ptrTy] [ptrTy] [.Vptr block ofs] :=
        .eval_Econs (.Eaddrof a ptrTy) [] ptrTy [] (.Vptr block ofs)
          (.Vptr block ofs) [] haddrof hcast .eval_Enil
      have hext : external_call (.EF_vload chunk)
          (Genv.to_senv (tge tprog).genv_genv) [.Vptr block ofs] m t v m := by
        change VolatileLoadSem chunk (Genv.to_senv (tge tprog).genv_genv)
          [.Vptr block ofs] m t v m
        exact .intro block ofs m t v hvolatile
      change Clight.step (tge tprog) (Clight.function_entry1 (tge tprog))
        _ t _
      simpa [make_set, hchunk, ptrTy, set_opttemp] using
        (Clight.step.step_builtin f (some id) (.EF_vload chunk) [ptrTy]
          [.Eaddrof a ptrTy] k e le m [.Vptr block ofs] t v m hargs hext)

omit LINKORDER in
/-- `SimplExprproof.step_make_assign`. -/
theorem step_make_assign {a₁ a₂ : Clight.expr} {ty : Ctypes.type}
    {m : Mem} {block : Block} {ofs : Ptrofs} {bf : bitfield} {t : Trace}
    {v : Val} {m' : Mem} {v' v₂ : Val} {e : Clight.env}
    {le : Clight.temp_env} {f : Clight.function} {k : Clight.cont}
    (hassign : Csem.assign_loc (ge prog) ty m block ofs bf v t m' v')
    (hlvalue : Clight.eval_lvalue (tge tprog) e le m a₁ block ofs bf)
    (hrvalue : Clight.eval_expr (tge tprog) e le m a₂ v₂)
    (hcast : sem_cast v₂ (Clight.typeof a₂) ty m = some v)
    (htype : Clight.typeof a₁ = ty) :
    Clight.step1 (tge tprog)
      (.State f (make_assign bf a₁ a₂) k e le m) t
      (.State f .Sskip k e le m') := by
  subst ty
  have htranslated := assign_loc_translated prog tprog TRANSL hassign
  cases hchunk : chunk_for_volatile_type (Clight.typeof a₁) bf with
  | none =>
      rw [hchunk] at htranslated
      obtain ⟨rfl, hassign'⟩ := htranslated
      change Clight.step (tge tprog) (Clight.function_entry1 (tge tprog))
        _ E0 _
      simpa [make_assign, hchunk] using
        (Clight.step.step_assign f a₁ a₂ k e le m block ofs bf v₂ v m'
          hlvalue hrvalue hcast hassign')
  | some chunk =>
      rw [hchunk] at htranslated
      obtain ⟨rfl, hvolatile⟩ := htranslated
      let ptrTy : Ctypes.type := .Tpointer (Clight.typeof a₁) noattr
      have haddrof : Clight.eval_expr (tge tprog) e le m
          (.Eaddrof a₁ ptrTy) (.Vptr block ofs) :=
        .eval_Eaddrof a₁ ptrTy block ofs hlvalue
      have hptrcast : sem_cast (.Vptr block ofs) ptrTy ptrTy m =
          some (.Vptr block ofs) := by
        simp [ptrTy, sem_cast, classify_cast]
      have htail : Clight.eval_exprlist (tge tprog) e le m
          [a₂] [Clight.typeof a₁] [v] :=
        .eval_Econs a₂ [] (Clight.typeof a₁) [] v₂ v []
          hrvalue hcast .eval_Enil
      have hargs : Clight.eval_exprlist (tge tprog) e le m
          [.Eaddrof a₁ ptrTy, a₂] [ptrTy, Clight.typeof a₁]
          [.Vptr block ofs, v] :=
        .eval_Econs (.Eaddrof a₁ ptrTy) [a₂] ptrTy
          [Clight.typeof a₁] (.Vptr block ofs) (.Vptr block ofs) [v]
          haddrof hptrcast htail
      have hext : external_call (.EF_vstore chunk)
          (Genv.to_senv (tge tprog).genv_genv) [.Vptr block ofs, v]
          m t .Vundef m' := by
        change VolatileStoreSem chunk (Genv.to_senv (tge tprog).genv_genv)
          [.Vptr block ofs, v] m t .Vundef m'
        exact .intro block ofs m v t m' hvolatile
      change Clight.step (tge tprog) (Clight.function_entry1 (tge tprog))
        _ t _
      simpa [make_assign, hchunk, ptrTy, set_opttemp] using
        (Clight.step.step_builtin f none (.EF_vstore chunk)
          [ptrTy, Clight.typeof a₁] [.Eaddrof a₁ ptrTy, a₂]
          k e le m [.Vptr block ofs, v] t .Vundef m' hargs hext)

omit TRANSL LINKORDER in
/-- `SimplExprproof.Kseqlist`. -/
def Kseqlist : List Clight.statement → Clight.cont → Clight.cont
  | [], k => k
  | s :: tail, k => .Kseq s (Kseqlist tail k)

omit [ExternalCalls] TRANSL LINKORDER in
/-- `SimplExprproof.Kseqlist_app`. -/
theorem Kseqlist_app (sl₁ sl₂ : List Clight.statement) (k : Clight.cont) :
    Kseqlist (sl₁ ++ sl₂) k = Kseqlist sl₁ (Kseqlist sl₂ k) := by
  induction sl₁ with
  | nil => rfl
  | cons s tail ih => simp [Kseqlist, ih]

omit TRANSL LINKORDER in
private theorem push_seq_aux (f : Clight.function) (base : Clight.statement)
    (sl : List Clight.statement) (k : Clight.cont) (e : Clight.env)
    (le : Clight.temp_env) (m : Mem) :
    Smallstep.Star Clight.step1 (tge tprog)
      (.State f (makeseq_rec base sl) k e le m) E0
      (.State f base (Kseqlist sl k) e le m) := by
  induction sl generalizing base with
  | nil => exact .refl _
  | cons s tail ih =>
      apply Smallstep.star_right Clight.step1 (ih (.Ssequence base s))
      · change Clight.step (tge tprog) (Clight.function_entry1 (tge tprog))
          _ E0 _
        exact Clight.step.step_seq f base s (Kseqlist tail k) e le m
      · rfl

omit TRANSL LINKORDER in
/-- `SimplExprproof.push_seq`. -/
theorem push_seq (f : Clight.function) (sl : List Clight.statement)
    (k : Clight.cont) (e : Clight.env) (le : Clight.temp_env) (m : Mem) :
    Smallstep.Star Clight.step1 (tge tprog)
      (.State f (makeseq sl) k e le m) E0
      (.State f .Sskip (Kseqlist sl k) e le m) := by
  exact push_seq_aux (tprog := tprog) f .Sskip sl k e le m

/-- `SimplExprproof.step_tr_rvalof`. -/
theorem step_tr_rvalof {ty : Ctypes.type} {m : Mem} {block : Block}
    {ofs : Ptrofs} {bf : bitfield} {t : Trace} {v : Val}
    {e : Clight.env} {le : Clight.temp_env} {a : Clight.expr}
    {sl : List Clight.statement} {a' : Clight.expr} {tmp : List Ident}
    {f : Clight.function} {k : Clight.cont}
    (hderef : Csem.deref_loc (ge prog) ty m block ofs bf t v)
    (hlvalue : Clight.eval_lvalue (tge tprog) e le m a block ofs bf)
    (htr : tr_rvalof (ce cunit) ty a sl a' tmp)
    (htype : Clight.typeof a = ty) :
    ∃ le',
      Smallstep.Star Clight.step1 (tge tprog)
        (.State f .Sskip (Kseqlist sl k) e le m) t
        (.State f .Sskip k e le' m) ∧
      Clight.eval_expr (tge tprog) e le' m a' v ∧
      Clight.typeof a' = Clight.typeof a ∧
      ∀ x, x ∉ tmp → PTree.get x le' = PTree.get x le := by
  cases htr with
  | tr_rvalof_nonvol ty a tmp hvol =>
      have hchunk : chunk_for_volatile_type (Clight.typeof a) bf = none := by
        simp [chunk_for_volatile_type, htype, hvol]
      have htranslated := deref_loc_translated prog tprog TRANSL hderef
      rw [← htype, hchunk] at htranslated
      obtain ⟨rfl, hderef'⟩ := htranslated
      refine ⟨le, ?_, .eval_Elvalue a block ofs bf v hlvalue hderef', rfl, ?_⟩
      · simpa [Kseqlist] using
          (Smallstep.Star.refl (step := Clight.step1) (ge := tge tprog)
            (Clight.state.State f .Sskip k e le m))
      · intro x hx
        rfl
  | tr_rvalof_vol ty a temp bf' tmp hvol htemp hbitfield =>
      have hbf : bf' = bf :=
        is_bitfield_access_sound prog tprog TRANSL cunit LINKORDER
          hlvalue hbitfield
      subst bf'
      let le' := PTree.set temp v le
      have hskip : Clight.step1 (tge tprog)
          (.State f .Sskip (.Kseq (make_set bf temp a) k) e le m) E0
          (.State f (make_set bf temp a) k e le m) := by
        change Clight.step (tge tprog) (Clight.function_entry1 (tge tprog))
          _ E0 _
        exact Clight.step.step_skip_seq f (make_set bf temp a) k e le m
      have hset := step_make_set prog tprog TRANSL
        (id := temp) (f := f) (k := k) hderef hlvalue htype
      have hsteps : Smallstep.Star Clight.step1 (tge tprog)
          (.State f .Sskip (.Kseq (make_set bf temp a) k) e le m) t
          (.State f .Sskip k e le' m) := by
        exact Smallstep.star_two Clight.step1 hskip hset (by simp)
      refine ⟨le', ?_, ?_, ?_, ?_⟩
      · simpa [Kseqlist] using hsteps
      · exact .eval_Etempvar temp ty v (PTree.gss temp v le)
      · simpa [Clight.typeof] using htype.symm
      · intro x hx
        apply PTree.gso x temp v le
        intro heq
        subst x
        exact hx htemp

end Translation

/-! ## Matching continuations -/

mutual
  /-- `SimplExprproof.match_cont`. -/
  inductive match_cont : composite_env → Csem.cont → Clight.cont → Prop where
    | match_Kstop (ce : composite_env) :
        match_cont ce .Kstop .Kstop
    | match_Kseq (ce : composite_env) (s : Csyntax.statement)
        (k : Csem.cont) (ts : Clight.statement) (tk : Clight.cont)
        (hstmt : tr_stmt ce s ts) (hcont : match_cont ce k tk) :
        match_cont ce (.Kseq s k) (.Kseq ts tk)
    | match_Kwhile2 (ce : composite_env) (r : Csyntax.expr)
        (s : Csyntax.statement) (k : Csem.cont) (s' ts : Clight.statement)
        (tk : Clight.cont) (hif : tr_if ce r .Sskip .Sbreak s')
        (hstmt : tr_stmt ce s ts) (hcont : match_cont ce k tk) :
        match_cont ce (.Kwhile2 r s k)
          (.Kloop1 (.Ssequence s' ts) .Sskip tk)
    | match_Kdowhile1 (ce : composite_env) (r : Csyntax.expr)
        (s : Csyntax.statement) (k : Csem.cont) (s' ts : Clight.statement)
        (tk : Clight.cont) (hif : tr_if ce r .Sskip .Sbreak s')
        (hstmt : tr_stmt ce s ts) (hcont : match_cont ce k tk) :
        match_cont ce (.Kdowhile1 r s k) (.Kloop1 ts s' tk)
    | match_Kfor3 (ce : composite_env) (r : Csyntax.expr)
        (s₃ s : Csyntax.statement) (k : Csem.cont)
        (ts₃ s' ts : Clight.statement) (tk : Clight.cont)
        (hif : tr_if ce r .Sskip .Sbreak s')
        (hstmt₃ : tr_stmt ce s₃ ts₃) (hstmt : tr_stmt ce s ts)
        (hcont : match_cont ce k tk) :
        match_cont ce (.Kfor3 r s₃ s k)
          (.Kloop1 (.Ssequence s' ts) ts₃ tk)
    | match_Kfor4 (ce : composite_env) (r : Csyntax.expr)
        (s₃ s : Csyntax.statement) (k : Csem.cont)
        (ts₃ s' ts : Clight.statement) (tk : Clight.cont)
        (hif : tr_if ce r .Sskip .Sbreak s')
        (hstmt₃ : tr_stmt ce s₃ ts₃) (hstmt : tr_stmt ce s ts)
        (hcont : match_cont ce k tk) :
        match_cont ce (.Kfor4 r s₃ s k)
          (.Kloop2 (.Ssequence s' ts) ts₃ tk)
    | match_Kswitch2 (ce : composite_env) (k : Csem.cont)
        (tk : Clight.cont) (hcont : match_cont ce k tk) :
        match_cont ce (.Kswitch2 k) (.Kswitch tk)
    | match_Kcall (f : Csyntax.function) (e : Csem.env)
        (C : Csyntax.expr → Csyntax.expr) (ty : Ctypes.type)
        (k : Csem.cont) (optid : Option Ident) (tf : Clight.function)
        (le : Clight.temp_env) (sl : List Clight.statement)
        (tk : Clight.cont) (a : Clight.expr) (dest : destination)
        (tmps : List Ident) (cu : Csyntax.program) (ce : composite_env)
        (hlink : linkorder cu prog)
        (hfun : tr_function cu.prog_comp_env f tf)
        (hctx : Cstrategy.leftcontext .RV .RV C)
        (htop : ∀ v m, tr_top cu.prog_comp_env (tge tprog) e
          (Clight.set_opttemp optid v le) m dest
          (C (.Eval v ty)) sl a tmps)
        (hcont : match_cont_exp cu.prog_comp_env dest a k tk) :
        match_cont ce (.Kcall f e C ty k)
          (.Kcall optid tf e le (Kseqlist sl tk))

  /-- `SimplExprproof.match_cont_exp`. -/
  inductive match_cont_exp : composite_env → destination → Clight.expr →
      Csem.cont → Clight.cont → Prop where
    | match_Kdo (ce : composite_env) (k : Csem.cont) (a : Clight.expr)
        (tk : Clight.cont) (hcont : match_cont ce k tk) :
        match_cont_exp ce .For_effects a (.Kdo k) tk
    | match_Kifthenelse_empty (ce : composite_env) (a : Clight.expr)
        (k : Csem.cont) (tk : Clight.cont) (hcont : match_cont ce k tk) :
        match_cont_exp ce .For_val a
          (.Kifthenelse .Sskip .Sskip k) (.Kseq .Sskip tk)
    | match_Kifthenelse_1 (ce : composite_env) (a : Clight.expr)
        (s₁ s₂ : Csyntax.statement) (k : Csem.cont)
        (ts₁ ts₂ : Clight.statement) (tk : Clight.cont)
        (hstmt₁ : tr_stmt ce s₁ ts₁) (hstmt₂ : tr_stmt ce s₂ ts₂)
        (hcont : match_cont ce k tk) :
        match_cont_exp ce .For_val a (.Kifthenelse s₁ s₂ k)
          (.Kseq (.Sifthenelse a ts₁ ts₂) tk)
    | match_Kwhile1 (ce : composite_env) (r : Csyntax.expr)
        (s : Csyntax.statement) (k : Csem.cont) (s' : Clight.statement)
        (a : Clight.expr) (ts : Clight.statement) (tk : Clight.cont)
        (hif : tr_if ce r .Sskip .Sbreak s') (hstmt : tr_stmt ce s ts)
        (hcont : match_cont ce k tk) :
        match_cont_exp ce .For_val a (.Kwhile1 r s k)
          (.Kseq (makeif a .Sskip .Sbreak)
            (.Kseq ts (.Kloop1 (.Ssequence s' ts) .Sskip tk)))
    | match_Kdowhile2 (ce : composite_env) (r : Csyntax.expr)
        (s : Csyntax.statement) (k : Csem.cont) (s' : Clight.statement)
        (a : Clight.expr) (ts : Clight.statement) (tk : Clight.cont)
        (hif : tr_if ce r .Sskip .Sbreak s') (hstmt : tr_stmt ce s ts)
        (hcont : match_cont ce k tk) :
        match_cont_exp ce .For_val a (.Kdowhile2 r s k)
          (.Kseq (makeif a .Sskip .Sbreak) (.Kloop2 ts s' tk))
    | match_Kfor2 (ce : composite_env) (r : Csyntax.expr)
        (s₃ s : Csyntax.statement) (k : Csem.cont) (s' : Clight.statement)
        (a : Clight.expr) (ts₃ ts : Clight.statement) (tk : Clight.cont)
        (hif : tr_if ce r .Sskip .Sbreak s')
        (hstmt₃ : tr_stmt ce s₃ ts₃) (hstmt : tr_stmt ce s ts)
        (hcont : match_cont ce k tk) :
        match_cont_exp ce .For_val a (.Kfor2 r s₃ s k)
          (.Kseq (makeif a .Sskip .Sbreak)
            (.Kseq ts (.Kloop1 (.Ssequence s' ts) ts₃ tk)))
    | match_Kswitch1 (ce : composite_env) (ls : Csyntax.labeled_statements)
        (k : Csem.cont) (a : Clight.expr)
        (tls : Clight.labeled_statements) (tk : Clight.cont)
        (hlabels : tr_lblstmts ce ls tls) (hcont : match_cont ce k tk) :
        match_cont_exp ce .For_val a (.Kswitch1 ls k)
          (.Kseq (.Sswitch a tls) tk)
    | match_Kreturn (ce : composite_env) (k : Csem.cont)
        (a : Clight.expr) (tk : Clight.cont) (hcont : match_cont ce k tk) :
        match_cont_exp ce .For_val a (.Kreturn k)
          (.Kseq (.Sreturn (some a)) tk)
end

omit TRANSL in
/-- `SimplExprproof.match_cont_is_call_cont`. -/
theorem match_cont_is_call_cont {ce : composite_env} {k : Csem.cont}
    {tk : Clight.cont} (hmatch : match_cont prog tprog ce k tk)
    (hcall : Csem.is_call_cont k) (ce' : composite_env) :
    match_cont prog tprog ce' k tk := by
  cases hmatch <;> simp [Csem.is_call_cont] at hcall
  all_goals constructor <;> assumption

omit TRANSL in
/-- `SimplExprproof.match_cont_call_cont`. -/
theorem match_cont_call_cont {ce : composite_env} {k : Csem.cont}
    {tk : Clight.cont} (hmatch : match_cont prog tprog ce k tk)
    (ce' : composite_env) :
    match_cont prog tprog ce' (Csem.call_cont k) (Clight.call_cont tk) := by
  induction hmatch using (match_cont.rec
    (motive_2 := fun _ _ _ _ _ _ => True)) <;>
    simp [Csem.call_cont, Clight.call_cont]
  all_goals first | assumption | (constructor <;> assumption)

/-! ## Matching states -/

/-- `SimplExprproof.match_states`. -/
inductive match_states : Csem.state → Clight.state → Prop where
  | match_exprstates (f : Csyntax.function) (r : Csyntax.expr)
      (k : Csem.cont) (e : Csem.env) (m : Mem) (tf : Clight.function)
      (sl : List Clight.statement) (tk : Clight.cont)
      (le : Clight.temp_env) (dest : destination) (a : Clight.expr)
      (tmps : List Ident) (cu : Csyntax.program)
      (hlink : linkorder cu prog)
      (hfun : tr_function cu.prog_comp_env f tf)
      (htr : tr_top cu.prog_comp_env (tge tprog) e le m dest r sl a tmps)
      (hcont : match_cont_exp prog tprog cu.prog_comp_env dest a k tk) :
      match_states (.ExprState f r k e m)
        (.State tf .Sskip (Kseqlist sl tk) e le m)
  | match_regularstates (f : Csyntax.function) (s : Csyntax.statement)
      (k : Csem.cont) (e : Csem.env) (m : Mem) (tf : Clight.function)
      (ts : Clight.statement) (tk : Clight.cont) (le : Clight.temp_env)
      (cu : Csyntax.program) (hlink : linkorder cu prog)
      (hfun : tr_function cu.prog_comp_env f tf)
      (htr : tr_stmt cu.prog_comp_env s ts)
      (hcont : match_cont prog tprog cu.prog_comp_env k tk) :
      match_states (.State f s k e m) (.State tf ts tk e le m)
  | match_callstates (fd : Csyntax.fundef) (args : List Val)
      (k : Csem.cont) (m : Mem) (tfd : Clight.fundef) (tk : Clight.cont)
      (cu : Csyntax.program) (hlink : linkorder cu prog)
      (htr : tr_fundef cu fd tfd)
      (hcont : ∀ ce, match_cont prog tprog ce k tk) :
      match_states (.Callstate fd args k m) (.Callstate tfd args tk m)
  | match_returnstates (result : Val) (k : Csem.cont) (m : Mem)
      (tk : Clight.cont) (hcont : ∀ ce, match_cont prog tprog ce k tk) :
      match_states (.Returnstate result k m) (.Returnstate result tk m)
  | match_stuckstate (state : Clight.state) :
      match_states .Stuckstate state

omit TRANSL in
private theorem tr_select_switch_default {ce : composite_env}
    {ls : Csyntax.labeled_statements} {tls : Clight.labeled_statements}
    (htr : tr_lblstmts ce ls tls) :
    tr_lblstmts ce (Csem.select_switch_default ls)
      (Clight.select_switch_default tls) := by
  induction htr using (tr_lblstmts.rec
    (motive_1 := fun _ _ _ => True)) with
  | tr_ls_nil => exact .tr_ls_nil
  | tr_ls_cons c s ls ts tls hstmt htail ihStmt ih =>
      cases c with
      | none =>
          simpa [Csem.select_switch_default, Clight.select_switch_default] using
            (tr_lblstmts.tr_ls_cons none s ls ts tls hstmt htail)
      | some n =>
          simpa [Csem.select_switch_default, Clight.select_switch_default] using ih
  | _ => trivial

omit TRANSL in
private theorem tr_select_switch_case {ce : composite_env} (n : Int)
    {ls : Csyntax.labeled_statements} {tls : Clight.labeled_statements}
    (htr : tr_lblstmts ce ls tls) :
    match Csem.select_switch_case n ls with
    | none => Clight.select_switch_case n tls = none
    | some ls' => ∃ tls', Clight.select_switch_case n tls = some tls' ∧
        tr_lblstmts ce ls' tls' := by
  induction htr using (tr_lblstmts.rec
    (motive_1 := fun _ _ _ => True)) with
  | tr_ls_nil => rfl
  | tr_ls_cons c s ls ts tls hstmt htail ihStmt ih =>
      cases c with
      | none =>
          simpa [Csem.select_switch_case, Clight.select_switch_case] using ih
      | some value =>
          by_cases heq : value = n
          · subst value
            simp [Csem.select_switch_case, Clight.select_switch_case]
            exact tr_lblstmts.tr_ls_cons (some n) s ls ts tls hstmt htail
          · simpa [Csem.select_switch_case, Clight.select_switch_case, heq] using ih
  | _ => trivial

omit TRANSL in
/-- `SimplExprproof.tr_select_switch`. -/
theorem tr_select_switch {ce : composite_env} {n : Int}
    {ls : Csyntax.labeled_statements} {tls : Clight.labeled_statements}
    (htr : tr_lblstmts ce ls tls) :
    tr_lblstmts ce (Csem.select_switch n ls) (Clight.select_switch n tls) := by
  have hcase := tr_select_switch_case n htr
  unfold Csem.select_switch Clight.select_switch
  cases hsource : Csem.select_switch_case n ls with
  | none =>
      rw [hsource] at hcase
      simp only
      rw [hcase]
      exact tr_select_switch_default htr
  | some ls' =>
      rw [hsource] at hcase
      obtain ⟨tls', htarget, hselected⟩ := hcase
      simp only
      rw [htarget]
      exact hselected

omit TRANSL in
/-- `SimplExprproof.tr_seq_of_labeled_statement`. -/
theorem tr_seq_of_labeled_statement {ce : composite_env}
    {ls : Csyntax.labeled_statements} {tls : Clight.labeled_statements}
    (htr : tr_lblstmts ce ls tls) :
    tr_stmt ce (Csem.seq_of_labeled_statement ls)
      (Clight.seq_of_labeled_statement tls) := by
  induction htr using (tr_lblstmts.rec
    (motive_1 := fun _ _ _ => True)) with
  | tr_ls_nil => exact .tr_skip
  | tr_ls_cons c s ls ts tls hstmt htail ihStmt ih =>
      exact .tr_seq s (Csem.seq_of_labeled_statement ls) ts
        (Clight.seq_of_labeled_statement tls) hstmt ih
  | _ => trivial

/-! ## Commutation with label lookup -/

section FindLabel

variable (ce : composite_env) (lbl : Clight.label)

/-- `SimplExprproof.nolabel`. -/
def nolabel (s : Clight.statement) : Prop :=
  ∀ k, Clight.find_label lbl s k = none

/-- `SimplExprproof.nolabel_list`. -/
def nolabel_list : List Clight.statement → Prop
  | [] => True
  | s :: tail => nolabel lbl s ∧ nolabel_list tail

omit TRANSL in
/-- `SimplExprproof.nolabel_list_app`. -/
theorem nolabel_list_app (sl₂ sl₁ : List Clight.statement)
    (h₁ : nolabel_list lbl sl₁) (h₂ : nolabel_list lbl sl₂) :
    nolabel_list lbl (sl₁ ++ sl₂) := by
  induction sl₁ with
  | nil => exact h₂
  | cons s tail ih =>
      exact ⟨h₁.1, ih h₁.2⟩

omit TRANSL in
private theorem nolabel_list_append_iff (sl₁ sl₂ : List Clight.statement) :
    nolabel_list lbl (sl₁ ++ sl₂) ↔
      nolabel_list lbl sl₁ ∧ nolabel_list lbl sl₂ := by
  induction sl₁ with
  | nil => simp [nolabel_list]
  | cons s tail ih => simp [nolabel_list, ih, and_assoc]

omit TRANSL in
private theorem makeseq_rec_nolabel (base : Clight.statement)
    (sl : List Clight.statement) (hbase : nolabel lbl base)
    (hsl : nolabel_list lbl sl) : nolabel lbl (makeseq_rec base sl) := by
  induction sl generalizing base with
  | nil => exact hbase
  | cons s tail ih =>
      have hseq : nolabel lbl (.Ssequence base s) := by
        intro k
        simp [Clight.find_label, hbase (.Kseq s k), hsl.1 k]
      exact ih (.Ssequence base s) hseq hsl.2

omit TRANSL in
/-- `SimplExprproof.makeseq_nolabel`. -/
@[simp]
theorem makeseq_nolabel (sl : List Clight.statement)
    (hsl : nolabel_list lbl sl) : nolabel lbl (makeseq sl) := by
  apply makeseq_rec_nolabel (lbl := lbl) .Sskip sl
  · intro k
    rfl
  · exact hsl

omit TRANSL in
/-- `SimplExprproof.makeif_nolabel`. -/
@[simp]
theorem makeif_nolabel (a : Clight.expr) (s₁ s₂ : Clight.statement)
    (h₁ : nolabel lbl s₁) (h₂ : nolabel lbl s₂) :
    nolabel lbl (makeif a s₁ s₂) := by
  intro k
  cases hopt : eval_simpl_expr a with
  | none =>
      simpa [makeif, hopt, Clight.find_label, h₁ k] using h₂ k
  | some v =>
      cases hbool : bool_val v (Clight.typeof a) Mem.empty with
      | none =>
          simpa [makeif, hopt, hbool, Clight.find_label, h₁ k] using h₂ k
      | some b =>
          cases b
          · simpa [makeif, hopt, hbool] using h₂ k
          · simpa [makeif, hopt, hbool] using h₁ k

omit TRANSL in
/-- `SimplExprproof.make_set_nolabel`. -/
@[simp]
theorem make_set_nolabel (bf : bitfield) (temp : Ident) (a : Clight.expr) :
    nolabel lbl (make_set bf temp a) := by
  unfold make_set
  cases chunk_for_volatile_type (Clight.typeof a) bf <;>
    intro k <;> rfl

omit TRANSL in
/-- `SimplExprproof.make_assign_nolabel`. -/
@[simp]
theorem make_assign_nolabel (bf : bitfield) (left right : Clight.expr) :
    nolabel lbl (make_assign bf left right) := by
  unfold make_assign
  cases chunk_for_volatile_type (Clight.typeof left) bf <;>
    intro k <;> rfl

omit TRANSL in
@[simp] private theorem nolabel_skip : nolabel lbl Clight.statement.Sskip := by
  intro k
  rfl

omit TRANSL in
@[simp] private theorem nolabel_set (temp : Ident) (a : Clight.expr) :
    nolabel lbl (.Sset temp a) := by
  intro k
  rfl

omit TRANSL in
@[simp] private theorem nolabel_assign (left right : Clight.expr) :
    nolabel lbl (.Sassign left right) := by
  intro k
  rfl

omit TRANSL in
@[simp] private theorem nolabel_call (dst : Option Ident) (fn : Clight.expr)
    (args : List Clight.expr) : nolabel lbl (.Scall dst fn args) := by
  intro k
  rfl

omit TRANSL in
@[simp] private theorem nolabel_builtin (dst : Option Ident)
    (ef : ExternalFunction) (tyargs : List Ctypes.type)
    (args : List Clight.expr) : nolabel lbl (.Sbuiltin dst ef tyargs args) := by
  intro k
  rfl

omit TRANSL in
/-- `SimplExprproof.tr_rvalof_nolabel`. -/
theorem tr_rvalof_nolabel {ty : Ctypes.type} {a : Clight.expr}
    {sl : List Clight.statement} {a' : Clight.expr} {tmp : List Ident}
    (htr : tr_rvalof ce ty a sl a' tmp) : nolabel_list lbl sl := by
  cases htr with
  | tr_rvalof_nonvol => trivial
  | tr_rvalof_vol ty a temp bf tmp hvol htemp hbitfield =>
      exact ⟨make_set_nolabel lbl bf temp a, trivial⟩

omit TRANSL in
/-- `SimplExprproof.nolabel_do_set`. -/
theorem nolabel_do_set (sd : set_destination) (a : Clight.expr) :
    nolabel_list lbl (do_set sd a) := by
  induction sd generalizing a with
  | SDbase castTy ty temp =>
      exact ⟨by intro k; rfl, trivial⟩
  | SDcons castTy ty temp tail ih =>
      exact ⟨by intro k; rfl, ih (.Etempvar temp ty)⟩

omit TRANSL in
/-- `SimplExprproof.nolabel_final`. -/
theorem nolabel_final (dst : destination) (a : Clight.expr) :
    nolabel_list lbl (SimplExprspec.final dst a) := by
  cases dst with
  | For_val | For_effects => trivial
  | For_set sd => exact nolabel_do_set lbl sd a

omit TRANSL in
/-- `SimplExprproof.tr_find_label_expr`. -/
theorem tr_find_label_expr :
    (∀ (le : Clight.temp_env) (dst : destination) (r : Csyntax.expr)
        (sl : List Clight.statement) (a : Clight.expr) (tmps : List Ident),
      tr_expr ce le dst r sl a tmps → nolabel_list lbl sl) ∧
    (∀ (le : Clight.temp_env) (rl : Csyntax.exprlist)
        (sl : List Clight.statement) (al : List Clight.expr)
        (tmps : List Ident),
      tr_exprlist ce le rl sl al tmps → nolabel_list lbl sl) := by
  constructor
  · intro le dst r sl a tmps htr
    induction htr using (tr_expr.rec
      (motive_2 := fun _ _ sl _ _ _ => nolabel_list lbl sl)
      (motive_3 := fun _ _ sl _ _ _ => nolabel_list lbl sl)) <;>
      simp_all [nolabel_list, nolabel_list_append_iff,
        nolabel_final, nolabel_do_set, makeseq_nolabel, makeif_nolabel,
        make_set_nolabel, make_assign_nolabel]
  · intro le rl sl al tmps htr
    induction htr using (tr_exprlist.rec
      (motive_1 := fun _ _ _ sl _ _ _ => nolabel_list lbl sl)
      (motive_3 := fun _ _ sl _ _ _ => nolabel_list lbl sl)) <;>
      simp_all [nolabel_list, nolabel_list_append_iff,
        nolabel_final, nolabel_do_set, makeseq_nolabel, makeif_nolabel,
        make_set_nolabel, make_assign_nolabel]

omit TRANSL in
/-- `SimplExprproof.tr_find_label_top`. -/
theorem tr_find_label_top {ge' : Clight.genv} {e : Clight.env}
    {le : Clight.temp_env} {m : Mem} {dst : destination}
    {r : Csyntax.expr} {sl : List Clight.statement} {a : Clight.expr}
    {tmps : List Ident} (htr : tr_top ce ge' e le m dst r sl a tmps) :
    nolabel_list lbl sl := by
  cases htr with
  | tr_top_val_val => trivial
  | tr_top_base dst r sl a tmps hbase =>
      exact (tr_find_label_expr ce lbl).1 _ _ _ _ _ _ hbase

omit TRANSL in
/-- `SimplExprproof.tr_find_label_expression`. -/
theorem tr_find_label_expression {r : Csyntax.expr} {s : Clight.statement}
    {a : Clight.expr} (htr : tr_expression ce r s a) (k : Clight.cont) :
    Clight.find_label lbl s k = none := by
  cases htr with
  | tr_expression_intro sl a tmps htop =>
      apply makeseq_nolabel lbl sl
      exact tr_find_label_top ce lbl
        (htop ⟨Genv.empty_genv [], ce⟩ (PTree.empty (Block × Ctypes.type))
          (PTree.empty Val) Mem.empty)

omit TRANSL in
/-- `SimplExprproof.tr_find_label_expr_stmt`. -/
theorem tr_find_label_expr_stmt {r : Csyntax.expr} {s : Clight.statement}
    (htr : tr_expr_stmt ce r s) (k : Clight.cont) :
    Clight.find_label lbl s k = none := by
  cases htr with
  | tr_expr_stmt_intro sl a tmps htop =>
      apply makeseq_nolabel lbl sl
      exact tr_find_label_top ce lbl
        (htop ⟨Genv.empty_genv [], ce⟩ (PTree.empty (Block × Ctypes.type))
          (PTree.empty Val) Mem.empty)

omit TRANSL in
/-- `SimplExprproof.tr_find_label_if`. -/
theorem tr_find_label_if {r : Csyntax.expr} {s : Clight.statement}
    (htr : tr_if ce r .Sskip .Sbreak s) (k : Clight.cont) :
    Clight.find_label lbl s k = none := by
  cases htr with
  | tr_if_intro sl a tmps htop =>
      apply makeseq_nolabel lbl
      apply nolabel_list_app lbl [makeif a .Sskip .Sbreak] sl
      · exact tr_find_label_top ce lbl
          (htop ⟨Genv.empty_genv [], ce⟩ (PTree.empty (Block × Ctypes.type))
            (PTree.empty Val) Mem.empty)
      · exact ⟨makeif_nolabel lbl a .Sskip .Sbreak
          (by intro tk; rfl) (by intro tk; rfl), trivial⟩

omit TRANSL in
mutual
  /-- `SimplExprproof.tr_find_label`. -/
  theorem tr_find_label {s : Csyntax.statement} {k : Csem.cont}
      {ts : Clight.statement} {tk : Clight.cont}
      (htr : tr_stmt ce s ts)
      (hcont : match_cont prog tprog ce k tk) :
      match Csem.find_label lbl s k with
      | none => Clight.find_label lbl ts tk = none
      | some (s', k') =>
          ∃ ts' tk', Clight.find_label lbl ts tk = some (ts', tk') ∧
            tr_stmt ce s' ts' ∧ match_cont prog tprog ce k' tk' := by
    cases htr with
    | tr_skip => rfl
    | tr_do r translated hexpr =>
        exact tr_find_label_expr_stmt ce lbl hexpr tk
    | tr_seq s₁ s₂ ts₁ ts₂ h₁ h₂ =>
        have hfirst := tr_find_label h₁
          (.match_Kseq ce s₂ k ts₂ tk h₂ hcont)
        cases hsource : Csem.find_label lbl s₁ (.Kseq s₂ k) with
        | none =>
            rw [hsource] at hfirst
            have hsecond := tr_find_label h₂ hcont
            simpa only [Csem.find_label, hsource, Clight.find_label,
              hfirst] using hsecond
        | some result =>
            rcases result with ⟨s', k'⟩
            rw [hsource] at hfirst
            simp only [Csem.find_label, hsource]
            obtain ⟨ts', tk', hfind, hstmt, hmatch⟩ := hfirst
            refine ⟨ts', tk', ?_, hstmt, hmatch⟩
            simp only [Clight.find_label]
            rw [hfind]
    | tr_ifthenelse_empty r translated a hexpr =>
        have hnone := tr_find_label_expression ce lbl hexpr
          (.Kseq .Sskip tk)
        simp only [Csem.find_label, Clight.find_label, hnone]
    | tr_ifthenelse r s₁ s₂ translated a ts₁ ts₂ hexpr h₁ h₂ =>
        have htranslated := tr_find_label_expression ce lbl hexpr
          (.Kseq (.Sifthenelse a ts₁ ts₂) tk)
        have hfirst := tr_find_label h₁ hcont
        cases hsource : Csem.find_label lbl s₁ k with
        | none =>
            rw [hsource] at hfirst
            have hsecond := tr_find_label h₂ hcont
            simpa only [Csem.find_label, hsource, Clight.find_label,
              htranslated, hfirst] using hsecond
        | some result =>
            rcases result with ⟨s', k'⟩
            rw [hsource] at hfirst
            simp only [Csem.find_label, hsource]
            obtain ⟨ts', tk', hfind, hstmt, hmatch⟩ := hfirst
            refine ⟨ts', tk', ?_, hstmt, hmatch⟩
            simp only [Clight.find_label, htranslated]
            rw [hfind]
    | tr_while r body test tbody htest hbody =>
        have htranslated := tr_find_label_if ce lbl htest
          (.Kseq tbody (.Kloop1 (.Ssequence test tbody) .Sskip tk))
        have hfind := tr_find_label hbody
          (.match_Kwhile2 ce r body k test tbody tk htest hbody hcont)
        cases hsource : Csem.find_label lbl body (.Kwhile2 r body k) with
        | none =>
            rw [hsource] at hfind
            simp only [Csem.find_label, hsource, Clight.find_label,
              htranslated, hfind]
        | some result =>
            rcases result with ⟨s', k'⟩
            rw [hsource] at hfind
            simp only [Csem.find_label, hsource]
            obtain ⟨ts', tk', htarget, hstmt, hmatch⟩ := hfind
            refine ⟨ts', tk', ?_, hstmt, hmatch⟩
            simp only [Clight.find_label, htranslated]
            rw [htarget]
    | tr_dowhile r body test tbody htest hbody =>
        have htranslated := tr_find_label_if ce lbl htest
          (.Kloop2 tbody test tk)
        have hfind := tr_find_label hbody
          (.match_Kdowhile1 ce r body k test tbody tk htest hbody hcont)
        cases hsource : Csem.find_label lbl body (.Kdowhile1 r body k) with
        | none =>
            rw [hsource] at hfind
            simp only [Csem.find_label, hsource, Clight.find_label,
              hfind, htranslated]
        | some result =>
            rcases result with ⟨s', k'⟩
            rw [hsource] at hfind
            simp only [Csem.find_label, hsource]
            obtain ⟨ts', tk', htarget, hstmt, hmatch⟩ := hfind
            refine ⟨ts', tk', ?_, hstmt, hmatch⟩
            simp only [Clight.find_label]
            rw [htarget]
    | tr_for_1 r iter body test titer tbody htest hiter hbody =>
        have hbodyFind := tr_find_label hbody
          (.match_Kfor3 ce r iter body k titer test tbody tk
            htest hiter hbody hcont)
        cases hsource : Csem.find_label lbl body (.Kfor3 r iter body k) with
        | some result =>
            rcases result with ⟨s', k'⟩
            rw [hsource] at hbodyFind
            simp only [Csem.find_label, hsource]
            obtain ⟨ts', tk', htarget, hstmt, hmatch⟩ := hbodyFind
            refine ⟨ts', tk', ?_, hstmt, hmatch⟩
            have htranslated := tr_find_label_if ce lbl htest
              (.Kseq tbody (.Kloop1 (.Ssequence test tbody) titer tk))
            simp only [Clight.find_label, htranslated]
            rw [htarget]
        | none =>
            rw [hsource] at hbodyFind
            have hiterFind := tr_find_label hiter
              (.match_Kfor4 ce r iter body k titer test tbody tk
                htest hiter hbody hcont)
            have htranslated := tr_find_label_if ce lbl htest
              (.Kseq tbody (.Kloop1 (.Ssequence test tbody) titer tk))
            simpa only [Csem.find_label, hsource, Clight.find_label,
              htranslated, hbodyFind] using hiterFind
    | tr_for_2 init r iter body test tinit titer tbody hnot htest
        hinit hiter hbody =>
        have hresidual : tr_stmt ce (.Sfor .Sskip r iter body)
            (.Sloop (.Ssequence test tbody) titer) :=
          .tr_for_1 r iter body test titer tbody htest hiter hbody
        have hinitFind := tr_find_label hinit
          (.match_Kseq ce (.Sfor .Sskip r iter body) k
            (.Sloop (.Ssequence test tbody) titer) tk hresidual hcont)
        cases hsourceInit : Csem.find_label lbl init
            (.Kseq (.Sfor .Sskip r iter body) k) with
        | some result =>
            rcases result with ⟨s', k'⟩
            rw [hsourceInit] at hinitFind
            simp only [Csem.find_label, hsourceInit]
            obtain ⟨ts', tk', htarget, hstmt, hmatch⟩ := hinitFind
            refine ⟨ts', tk', ?_, hstmt, hmatch⟩
            simp only [Clight.find_label]
            rw [htarget]
        | none =>
            rw [hsourceInit] at hinitFind
            have hbodyFind := tr_find_label hbody
              (.match_Kfor3 ce r iter body k titer test tbody tk
                htest hiter hbody hcont)
            cases hsourceBody : Csem.find_label lbl body
                (.Kfor3 r iter body k) with
            | some result =>
                rcases result with ⟨s', k'⟩
                rw [hsourceBody] at hbodyFind
                simp only [Csem.find_label, hsourceInit, hsourceBody]
                obtain ⟨ts', tk', htarget, hstmt, hmatch⟩ := hbodyFind
                refine ⟨ts', tk', ?_, hstmt, hmatch⟩
                have htranslated := tr_find_label_if ce lbl htest
                  (.Kseq tbody (.Kloop1 (.Ssequence test tbody) titer tk))
                simp only [Clight.find_label, hinitFind, htranslated]
                rw [htarget]
            | none =>
                rw [hsourceBody] at hbodyFind
                have hiterFind := tr_find_label hiter
                  (.match_Kfor4 ce r iter body k titer test tbody tk
                    htest hiter hbody hcont)
                have htranslated := tr_find_label_if ce lbl htest
                  (.Kseq tbody (.Kloop1 (.Ssequence test tbody) titer tk))
                simpa only [Csem.find_label, hsourceInit, hsourceBody,
                  Clight.find_label, hinitFind, htranslated,
                  hbodyFind] using hiterFind
    | tr_break | tr_continue | tr_return_none | tr_goto => rfl
    | tr_return_some r translated a hexpr =>
        have htranslated := tr_find_label_expression ce lbl hexpr
          (.Kseq (.Sreturn (some a)) tk)
        simp only [Csem.find_label, Clight.find_label, htranslated]
    | tr_switch r labels translated a tlabels hexpr hlabels =>
        have htranslated := tr_find_label_expression ce lbl hexpr
          (.Kseq (.Sswitch a tlabels) tk)
        have hfind := tr_find_label_ls hlabels
          (.match_Kswitch2 ce k tk hcont)
        simpa only [Csem.find_label, Clight.find_label, htranslated] using hfind
    | tr_label label body tbody hbody =>
        by_cases heq : lbl = label
        · simp only [Csem.find_label, Clight.find_label, if_pos heq]
          exact ⟨tbody, tk, rfl, hbody, hcont⟩
        · simpa only [Csem.find_label, Clight.find_label, if_neg heq] using
            tr_find_label hbody hcont

  /-- `SimplExprproof.tr_find_label_ls`. -/
  theorem tr_find_label_ls {ls : Csyntax.labeled_statements} {k : Csem.cont}
      {tls : Clight.labeled_statements} {tk : Clight.cont}
      (htr : tr_lblstmts ce ls tls)
      (hcont : match_cont prog tprog ce k tk) :
      match Csem.find_label_ls lbl ls k with
      | none => Clight.find_label_ls lbl tls tk = none
      | some (s', k') =>
          ∃ ts' tk', Clight.find_label_ls lbl tls tk = some (ts', tk') ∧
            tr_stmt ce s' ts' ∧ match_cont prog tprog ce k' tk' := by
    cases htr with
    | tr_ls_nil => rfl
    | tr_ls_cons c body tail tbody ttail hbody htail =>
        have hbodyFind := tr_find_label hbody
          (.match_Kseq ce (Csem.seq_of_labeled_statement tail) k
            (Clight.seq_of_labeled_statement ttail) tk
            (tr_seq_of_labeled_statement htail) hcont)
        cases hsource : Csem.find_label lbl body
            (.Kseq (Csem.seq_of_labeled_statement tail) k) with
        | some result =>
            rcases result with ⟨s', k'⟩
            rw [hsource] at hbodyFind
            simp only [Csem.find_label_ls, hsource]
            obtain ⟨ts', tk', htarget, hstmt, hmatch⟩ := hbodyFind
            refine ⟨ts', tk', ?_, hstmt, hmatch⟩
            simp only [Clight.find_label_ls]
            rw [htarget]
        | none =>
            rw [hsource] at hbodyFind
            have htailFind := tr_find_label_ls htail hcont
            simpa only [Csem.find_label_ls, hsource, Clight.find_label_ls,
              hbodyFind] using htailFind
end

end FindLabel

/-! ## Anti-stuttering measure -/

mutual
  /-- `SimplExprproof.esize`. -/
  def esize : Csyntax.expr → Nat
    | .Eloc .. | .Evar .. | .Esizeof .. | .Ealignof .. => 1
    | .Eval .. => 0
    | .Ederef r _ | .Efield r _ _ | .Evalof r _ | .Eaddrof r _
    | .Eunop _ r _ | .Ecast r _ | .Eseqand r _ _ | .Eseqor r _ _
    | .Econdition r _ _ _ | .Epostincr _ r _ | .Eparen r _ _ =>
        esize r + 1
    | .Ebinop _ r₁ r₂ _ | .Eassign r₁ r₂ _
    | .Eassignop _ r₁ r₂ _ _ | .Ecomma r₁ r₂ _ =>
        esize r₁ + esize r₂ + 1
    | .Ecall r args _ => esize r + esizelist args + 1
    | .Ebuiltin _ _ args _ => esizelist args + 1

  /-- `SimplExprproof.esizelist`. -/
  def esizelist : Csyntax.exprlist → Nat
    | .Enil => 0
    | .Econs r tail => esize r + esizelist tail
end

/-- `SimplExprproof.measure`. -/
def measure : Csem.state → Nat
  | .ExprState _ r _ _ _ => esize r + 1
  | .State _ .Sskip _ _ _ => 0
  | .State _ (.Sdo r) _ _ _ => esize r + 2
  | .State _ (.Sifthenelse r _ _) _ _ _ => esize r + 2
  | _ => 0

omit TRANSL in
/-- `SimplExprproof.leftcontext_size`. -/
theorem leftcontext_size {fromKind toKind : Csem.kind}
    {C : Csyntax.expr → Csyntax.expr}
    (hctx : Cstrategy.leftcontext fromKind toKind C)
    {e₁ e₂ : Csyntax.expr} (hlt : esize e₁ < esize e₂) :
    esize (C e₁) < esize (C e₂) := by
  exact @Cstrategy.leftcontext.rec fromKind
    (fun _ C _ => ∀ e₁ e₂, esize e₁ < esize e₂ →
      esize (C e₁) < esize (C e₂))
    (fun C _ => ∀ e₁ e₂, esize e₁ < esize e₂ →
      esizelist (C e₁) < esizelist (C e₂))
    (fun _ _ h => h)
    (fun _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esizelist] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esizelist] at hh ⊢; omega)
    toKind C hctx e₁ e₂ hlt

omit TRANSL in
/-- `SimplExprproof.leftcontextlist_size`. -/
theorem leftcontextlist_size {fromKind : Csem.kind}
    {C : Csyntax.expr → Csyntax.exprlist}
    (hctx : Cstrategy.leftcontextlist fromKind C)
    {e₁ e₂ : Csyntax.expr} (hlt : esize e₁ < esize e₂) :
    esizelist (C e₁) < esizelist (C e₂) := by
  exact @Cstrategy.leftcontextlist.rec fromKind
    (fun _ C _ => ∀ e₁ e₂, esize e₁ < esize e₂ →
      esize (C e₁) < esize (C e₂))
    (fun C _ => ∀ e₁ e₂, esize e₁ < esize e₂ →
      esizelist (C e₁) < esizelist (C e₂))
    (fun _ _ h => h)
    (fun _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esize] at hh ⊢; omega)
    (fun _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esizelist] at hh ⊢; omega)
    (fun _ _ _ _ ih _ _ h => by have hh := ih _ _ h; simp only [esizelist] at hh ⊢; omega)
    C hctx e₁ e₂ hlt

omit TRANSL in
/-- `SimplExprproof.tr_val_gen`. -/
theorem tr_val_gen {ce : composite_env} {le : Clight.temp_env}
    {dst : destination} {v : Val} {ty : Ctypes.type} {a : Clight.expr}
    {tmp : List Ident} (htype : Clight.typeof a = ty)
    (heval : ∀ (ge' : Clight.genv) (e : Clight.env)
      (le' : Clight.temp_env) (m : Mem),
      (∀ id, id ∈ tmp → PTree.get id le' = PTree.get id le) →
      Clight.eval_expr ge' e le' m a v) :
    tr_expr ce le dst (.Eval v ty) (SimplExprspec.final dst a) a tmp := by
  cases dst with
  | For_val =>
      exact .tr_val_value le v ty a tmp htype heval
  | For_effects =>
      exact .tr_val_effect le v ty a tmp
  | For_set sd =>
      exact .tr_val_set le sd v ty a a tmp htype heval

end Preservation

private def dummyExpr : Csyntax.expr := .Eval .Vundef .Tvoid

private def ExprDecomp (cunit : Csyntax.program)
    (C : Csyntax.expr → Csyntax.expr) : Prop :=
  ∀ {le : Clight.temp_env} {e : Csyntax.expr} {dst : destination}
          {sl : List Clight.statement} {a : Clight.expr} {tmps : List Ident},
    tr_expr (ce cunit) le dst (C e) sl a tmps →
    ∃ dst' sl₁ sl₂ a' tmp',
      tr_expr (ce cunit) le dst' e sl₁ a' tmp' ∧
      sl = sl₁ ++ sl₂ ∧
      tmp' ⊆ tmps ∧
      ∀ {le' : Clight.temp_env} {e' : Csyntax.expr}
          {sl₃ : List Clight.statement},
        tr_expr (ce cunit) le' dst' e' sl₃ a' tmp' →
        (∀ id, id ∉ tmp' → PTree.get id le' = PTree.get id le) →
        Csyntax.typeof e' = Csyntax.typeof e →
        tr_expr (ce cunit) le' dst (C e') (sl₃ ++ sl₂) a tmps

private def ListDecomp (cunit : Csyntax.program)
    (C : Csyntax.expr → Csyntax.exprlist) : Prop :=
  ∀ {le : Clight.temp_env} {e : Csyntax.expr}
          {sl : List Clight.statement} {a : List Clight.expr}
          {tmps : List Ident},
    tr_exprlist (ce cunit) le (C e) sl a tmps →
    ∃ dst' sl₁ sl₂ a' tmp',
      tr_expr (ce cunit) le dst' e sl₁ a' tmp' ∧
      sl = sl₁ ++ sl₂ ∧
      tmp' ⊆ tmps ∧
      ∀ {le' : Clight.temp_env} {e' : Csyntax.expr}
          {sl₃ : List Clight.statement},
        tr_expr (ce cunit) le' dst' e' sl₃ a' tmp' →
        (∀ id, id ∉ tmp' → PTree.get id le' = PTree.get id le) →
        Csyntax.typeof e' = Csyntax.typeof e →
        tr_exprlist (ce cunit) le' (C e') (sl₃ ++ sl₂) a tmps

private theorem unchanged_on_disjoint_right
    {xs ys zs : List Ident} {le le' : Clight.temp_env}
    (hsub : xs ⊆ ys) (hdisj : ListDisjoint ys zs)
    (hunchanged : ∀ id, id ∉ xs → PTree.get id le' = PTree.get id le) :
    ∀ id, id ∈ zs → PTree.get id le' = PTree.get id le := by
  intro id hid
  apply hunchanged id
  intro hmem
  exact hdisj id id (hsub hmem) hid rfl

private theorem unchanged_on_disjoint_left
    {xs ys zs : List Ident} {le le' : Clight.temp_env}
    (hsub : xs ⊆ zs) (hdisj : ListDisjoint ys zs)
    (hunchanged : ∀ id, id ∉ xs → PTree.get id le' = PTree.get id le) :
    ∀ id, id ∈ ys → PTree.get id le' = PTree.get id le := by
  intro id hid
  apply hunchanged id
  intro hmem
  exact hdisj id id hid (hsub hmem) rfl

mutual
  private theorem decompExpr (cunit : Csyntax.program)
      {fromKind toKind : Csem.kind} {C : Csyntax.expr → Csyntax.expr}
      (hctx : Cstrategy.leftcontext fromKind toKind C) :
      ExprDecomp cunit C := by
    cases hctx with
    | lctx_top =>
        intro le e dst sl a tmps htr
        refine ⟨dst, sl, [], a, tmps, htr, by simp, fun _ h => h, ?_⟩
        intro le' e' sl₃ htr' _ _
        simpa using htr'
    | lctx_deref C ty hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_deref le dst _ _ sl₁ a₁ tmp h₁ =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            refine ⟨dst', pre, post ++ final dst (Ederef' a₁ ty), a',
              tmp', hbase, ?_, hsub, ?_⟩
            · simp [hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              simpa [List.append_assoc] using
                (tr_expr.tr_deref (ce := ce cunit) le' dst (C e') ty
                  (sl₃ ++ post) a₁ tmps hinner)
    | lctx_field C field ty hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_field le dst _ _ _ sl₁ a₁ tmp h₁ =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            refine ⟨dst', pre,
              post ++ final dst (.Efield a₁ field ty), a', tmp',
              hbase, ?_, hsub, ?_⟩
            · simp [hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              simpa [List.append_assoc] using
                (tr_expr.tr_field (ce := ce cunit) le' dst (C e') field ty
                  (sl₃ ++ post) a₁ tmps hinner)
    | lctx_rvalof C ty hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_valof le dst _ _ tmp sl₁ a₁ tmp₁ sl₂ a₂ tmp₂
            h₁ h₂ hdisj hsub₁ hsub₂ =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            refine ⟨dst', pre, post ++ sl₂ ++ final dst a, a', tmp',
              hbase, ?_, fun x hx => hsub₁ (hsub hx), ?_⟩
            · simp [hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              have hctxType : Csyntax.typeof (C e') =
                  Csyntax.typeof (C e) :=
                SimplExprproof.typeof_context hctx htype
              have hrval : tr_rvalof (ce cunit) (Csyntax.typeof (C e'))
                  a₁ sl₂ a tmp₂ := hctxType.symm ▸ h₂
              simpa [List.append_assoc] using
                (tr_expr.tr_valof (ce := ce cunit) le' dst (C e') ty tmps
                  (sl₃ ++ post) a₁ tmp₁ sl₂ a tmp₂
                  hinner hrval hdisj hsub₁ hsub₂)
    | lctx_addrof C ty hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_addrof le dst _ _ tmp sl₁ a₁ h₁ =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            refine ⟨dst', pre, post ++ final dst (Eaddrof' a₁ ty), a',
              tmp', hbase, ?_, hsub, ?_⟩
            · simp [hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              simpa [List.append_assoc] using
                (tr_expr.tr_addrof (ce := ce cunit) le' dst (C e') ty tmps
                  (sl₃ ++ post) a₁ hinner)
    | lctx_unop C op ty hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_unop le dst _ _ _ tmp sl₁ a₁ h₁ =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            refine ⟨dst', pre, post ++ final dst (.Eunop op a₁ ty), a',
              tmp', hbase, ?_, hsub, ?_⟩
            · simp [hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              simpa [List.append_assoc] using
                (tr_expr.tr_unop (ce := ce cunit) le' dst op (C e') ty tmps
                  (sl₃ ++ post) a₁ hinner)
    | lctx_binop_left C op e₂ ty hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_binop le dst _ _ _ _ sl₁ a₁ tmp₁ sl₂ a₂ tmp₂ tmp
            h₁ h₂ hdisj hsub₁ hsub₂ =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            refine ⟨dst', pre,
              post ++ sl₂ ++ final dst (.Ebinop op a₁ a₂ ty), a', tmp',
              hbase, ?_, fun x hx => hsub₁ (hsub hx), ?_⟩
            · simp [hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              have hright := tr_expr_invariant (ce cunit) h₂ le'
                (unchanged_on_disjoint_right hsub hdisj hunchanged)
              simpa [List.append_assoc] using
                (tr_expr.tr_binop (ce := ce cunit) le' dst op (C e') e₂ ty
                  (sl₃ ++ post) a₁ tmp₁ sl₂ a₂ tmp₂ tmps
                  hinner hright hdisj hsub₁ hsub₂)
    | lctx_binop_right C op e₁ ty hsimple hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_binop le dst _ _ _ _ sl₁ a₁ tmp₁ sl₂ a₂ tmp₂ tmp
            h₁ h₂ hdisj hsub₁ hsub₂ =>
            have hnil : sl₁ = [] :=
              SimplExprproof.tr_simple_expr_nil cunit h₁ (Or.inl rfl) hsimple
            subst sl₁
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₂
            refine ⟨dst', pre,
              post ++ final dst (.Ebinop op a₁ a₂ ty), a', tmp', hbase,
              ?_, fun x hx => hsub₂ (hsub hx), ?_⟩
            · simp [hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hleft := tr_expr_invariant (ce cunit) h₁ le'
                (unchanged_on_disjoint_left hsub hdisj hunchanged)
              have hinner := hplug htr' hunchanged htype
              simpa [List.append_assoc] using
                (tr_expr.tr_binop (ce := ce cunit) le' dst op e₁ (C e') ty
                  [] a₁ tmp₁ (sl₃ ++ post) a₂ tmp₂ tmps
                  hleft hinner hdisj hsub₁ hsub₂)
    | lctx_cast C ty hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_cast_effects le _ _ sl₁ a₁ any tmp h₁ =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            refine ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, ?_⟩
            intro le' e' sl₃ htr' hunchanged htype
            exact tr_expr.tr_cast_effects (ce := ce cunit) le' (C e') ty
              (sl₃ ++ post) a₁ a tmps (hplug htr' hunchanged htype)
        | tr_cast_val le dst _ _ sl₁ a₁ tmp h₁ =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            refine ⟨dst', pre, post ++ final dst (.Ecast a₁ ty), a', tmp',
              hbase, ?_, hsub, ?_⟩
            · simp [hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              simpa [List.append_assoc] using
                (tr_expr.tr_cast_val (ce := ce cunit) le' dst (C e') ty
                  (sl₃ ++ post) a₁ tmps hinner)
    | lctx_seqand C r₂ ty hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_seqand_val le _ _ _ sl₁ a₁ tmp₁ t sl₂ a₂ tmp₂ tmp
            h₁ h₂ hdisj hsub₁ hsub₂ ht =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            let tail := [makeif a₁ (makeseq sl₂)
              (.Sset t (.Econst_int I32.zero ty))]
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hsub₁ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              have hright := tr_expr_invariant (ce cunit) h₂ le'
                (unchanged_on_disjoint_right hsub hdisj hunchanged)
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_seqand_val (ce := ce cunit) le' (C e') r₂ ty
                  (sl₃ ++ post) a₁ tmp₁ t sl₂ a₂ tmp₂ tmps
                  hinner hright hdisj hsub₁ hsub₂ ht)
        | tr_seqand_effects le _ _ _ sl₁ a₁ tmp₁ sl₂ a₂ tmp₂ any tmp
            h₁ h₂ hdisj hsub₁ hsub₂ =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            let tail := [makeif a₁ (makeseq sl₂) .Sskip]
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hsub₁ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              have hright := tr_expr_invariant (ce cunit) h₂ le'
                (unchanged_on_disjoint_right hsub hdisj hunchanged)
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_seqand_effects (ce := ce cunit) le' (C e') r₂ ty
                  (sl₃ ++ post) a₁ tmp₁ sl₂ a₂ tmp₂ a tmps
                  hinner hright hdisj hsub₁ hsub₂)
        | tr_seqand_set le sd _ _ _ sl₁ a₁ tmp₁ t sl₂ a₂ tmp₂ any tmp
            h₁ h₂ hdisj hsub₁ hsub₂ ht =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            let tail := [makeif a₁ (makeseq sl₂)
              (makeseq (do_set sd (.Econst_int I32.zero ty)))]
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hsub₁ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              have hright := tr_expr_invariant (ce cunit) h₂ le'
                (unchanged_on_disjoint_right hsub hdisj hunchanged)
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_seqand_set (ce := ce cunit) le' sd (C e') r₂ ty
                  (sl₃ ++ post) a₁ tmp₁ t sl₂ a₂ tmp₂ a tmps
                  hinner hright hdisj hsub₁ hsub₂ ht)
    | lctx_seqor C r₂ ty hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_seqor_val le _ _ _ sl₁ a₁ tmp₁ t sl₂ a₂ tmp₂ tmp
            h₁ h₂ hdisj hsub₁ hsub₂ ht =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            let tail := [makeif a₁ (.Sset t (.Econst_int I32.one ty))
              (makeseq sl₂)]
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hsub₁ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              have hright := tr_expr_invariant (ce cunit) h₂ le'
                (unchanged_on_disjoint_right hsub hdisj hunchanged)
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_seqor_val (ce := ce cunit) le' (C e') r₂ ty
                  (sl₃ ++ post) a₁ tmp₁ t sl₂ a₂ tmp₂ tmps
                  hinner hright hdisj hsub₁ hsub₂ ht)
        | tr_seqor_effects le _ _ _ sl₁ a₁ tmp₁ sl₂ a₂ tmp₂ any tmp
            h₁ h₂ hdisj hsub₁ hsub₂ =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            let tail := [makeif a₁ .Sskip (makeseq sl₂)]
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hsub₁ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              have hright := tr_expr_invariant (ce cunit) h₂ le'
                (unchanged_on_disjoint_right hsub hdisj hunchanged)
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_seqor_effects (ce := ce cunit) le' (C e') r₂ ty
                  (sl₃ ++ post) a₁ tmp₁ sl₂ a₂ tmp₂ a tmps
                  hinner hright hdisj hsub₁ hsub₂)
        | tr_seqor_set le sd _ _ _ sl₁ a₁ tmp₁ t sl₂ a₂ tmp₂ any tmp
            h₁ h₂ hdisj hsub₁ hsub₂ ht =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            let tail := [makeif a₁
              (makeseq (do_set sd (.Econst_int I32.one ty))) (makeseq sl₂)]
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hsub₁ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              have hright := tr_expr_invariant (ce cunit) h₂ le'
                (unchanged_on_disjoint_right hsub hdisj hunchanged)
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_seqor_set (ce := ce cunit) le' sd (C e') r₂ ty
                  (sl₃ ++ post) a₁ tmp₁ t sl₂ a₂ tmp₂ a tmps
                  hinner hright hdisj hsub₁ hsub₂ ht)
    | lctx_condition C r₂ r₃ ty hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_condition_val le _ _ _ _ sl₁ a₁ tmp₁ sl₂ a₂ tmp₂
            sl₃ a₃ tmp₃ t tmp h₁ h₂ h₃ hd₁₂ hd₁₃ hs₁ hs₂ hs₃ ht =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            let tail := [makeif a₁ (makeseq sl₂) (makeseq sl₃)]
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hs₁ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₄ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              have hsecond := tr_expr_invariant (ce cunit) h₂ le'
                (unchanged_on_disjoint_right hsub hd₁₂ hunchanged)
              have hthird := tr_expr_invariant (ce cunit) h₃ le'
                (unchanged_on_disjoint_right hsub hd₁₃ hunchanged)
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_condition_val (ce := ce cunit) le' (C e') r₂ r₃ ty
                  (sl₄ ++ post) a₁ tmp₁ sl₂ a₂ tmp₂ sl₃ a₃ tmp₃
                  t tmps hinner hsecond hthird hd₁₂ hd₁₃ hs₁ hs₂ hs₃ ht)
        | tr_condition_effects le _ _ _ _ sl₁ a₁ tmp₁ sl₂ a₂ tmp₂
            sl₃ a₃ tmp₃ any tmp h₁ h₂ h₃ hd₁₂ hd₁₃ hs₁ hs₂ hs₃ =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            let tail := [makeif a₁ (makeseq sl₂) (makeseq sl₃)]
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hs₁ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₄ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              have hsecond := tr_expr_invariant (ce cunit) h₂ le'
                (unchanged_on_disjoint_right hsub hd₁₂ hunchanged)
              have hthird := tr_expr_invariant (ce cunit) h₃ le'
                (unchanged_on_disjoint_right hsub hd₁₃ hunchanged)
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_condition_effects (ce := ce cunit) le' (C e') r₂ r₃ ty
                  (sl₄ ++ post) a₁ tmp₁ sl₂ a₂ tmp₂ sl₃ a₃ tmp₃
                  a tmps hinner hsecond hthird hd₁₂ hd₁₃ hs₁ hs₂ hs₃)
        | tr_condition_set le sd t _ _ _ _ sl₁ a₁ tmp₁ sl₂ a₂ tmp₂
            sl₃ a₃ tmp₃ any tmp h₁ h₂ h₃ hd₁₂ hd₁₃ hs₁ hs₂ hs₃ ht =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            let tail := [makeif a₁ (makeseq sl₂) (makeseq sl₃)]
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hs₁ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₄ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              have hsecond := tr_expr_invariant (ce cunit) h₂ le'
                (unchanged_on_disjoint_right hsub hd₁₂ hunchanged)
              have hthird := tr_expr_invariant (ce cunit) h₃ le'
                (unchanged_on_disjoint_right hsub hd₁₃ hunchanged)
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_condition_set (ce := ce cunit) le' sd t (C e') r₂ r₃ ty
                  (sl₄ ++ post) a₁ tmp₁ sl₂ a₂ tmp₂ sl₃ a₃ tmp₃
                  a tmps hinner hsecond hthird hd₁₂ hd₁₃ hs₁ hs₂ hs₃ ht)
    | lctx_assign_left C e₂ ty hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_assign_effects le _ _ _ sl₁ a₁ tmp₁ sl₂ a₂ tmp₂ bf any tmp
            h₁ h₂ hdisj hsub₁ hsub₂ hbf =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            let tail := sl₂ ++ [make_assign bf a₁ a₂]
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hsub₁ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              have hright := tr_expr_invariant (ce cunit) h₂ le'
                (unchanged_on_disjoint_right hsub hdisj hunchanged)
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_assign_effects (ce := ce cunit) le' (C e') e₂ ty
                  (sl₃ ++ post) a₁ tmp₁ sl₂ a₂ tmp₂ bf a tmps
                  hinner hright hdisj hsub₁ hsub₂ hbf)
        | tr_assign_val le dst _ _ _ sl₁ a₁ tmp₁ sl₂ a₂ tmp₂ t tmp
            ty₁ ty₂ bf h₁ h₂ hsub₁ hsub₂ hdisj ht ht₁ ht₂ hty₁ hty₂ hbf =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            let tail := sl₂ ++
              [.Sset t (.Ecast a₂ ty₁), make_assign bf a₁ (.Etempvar t ty₁)] ++
              final dst (make_assign_value bf (.Etempvar t ty₁))
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hsub₁ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              have hright := tr_expr_invariant (ce cunit) h₂ le'
                (unchanged_on_disjoint_right hsub hdisj hunchanged)
              have hctxType : Csyntax.typeof (C e') =
                  Csyntax.typeof (C e) :=
                SimplExprproof.typeof_context hctx htype
              have hty₁' : ty₁ = Csyntax.typeof (C e') :=
                hty₁.trans hctxType.symm
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_assign_val (ce := ce cunit) le' dst (C e') e₂ ty
                  (sl₃ ++ post) a₁ tmp₁ sl₂ a₂ tmp₂ t tmps ty₁ ty₂ bf
                  hinner hright hsub₁ hsub₂ hdisj ht ht₁ ht₂ hty₁' hty₂ hbf)
    | lctx_assign_right C e₁ ty hsimple hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_assign_effects le _ _ _ sl₁ a₁ tmp₁ sl₂ a₂ tmp₂ bf any tmp
            h₁ h₂ hdisj hsub₁ hsub₂ hbf =>
            have hnil : sl₁ = [] :=
              SimplExprproof.tr_simple_expr_nil cunit h₁ (Or.inl rfl) hsimple
            subst sl₁
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₂
            let tail := [make_assign bf a₁ a₂]
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hsub₂ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hleft := tr_expr_invariant (ce cunit) h₁ le'
                (unchanged_on_disjoint_left hsub hdisj hunchanged)
              have hinner := hplug htr' hunchanged htype
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_assign_effects (ce := ce cunit) le' e₁ (C e') ty
                  [] a₁ tmp₁ (sl₃ ++ post) a₂ tmp₂ bf a tmps
                  hleft hinner hdisj hsub₁ hsub₂ hbf)
        | tr_assign_val le dst _ _ _ sl₁ a₁ tmp₁ sl₂ a₂ tmp₂ t tmp
            ty₁ ty₂ bf h₁ h₂ hsub₁ hsub₂ hdisj ht ht₁ ht₂ hty₁ hty₂ hbf =>
            have hnil : sl₁ = [] :=
              SimplExprproof.tr_simple_expr_nil cunit h₁ (Or.inl rfl) hsimple
            subst sl₁
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₂
            let tail :=
              [.Sset t (.Ecast a₂ ty₁), make_assign bf a₁ (.Etempvar t ty₁)] ++
              final dst (make_assign_value bf (.Etempvar t ty₁))
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hsub₂ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hleft := tr_expr_invariant (ce cunit) h₁ le'
                (unchanged_on_disjoint_left hsub hdisj hunchanged)
              have hinner := hplug htr' hunchanged htype
              have hctxType : Csyntax.typeof (C e') =
                  Csyntax.typeof (C e) :=
                SimplExprproof.typeof_context hctx htype
              have hty₂' : ty₂ = Csyntax.typeof (C e') :=
                hty₂.trans hctxType.symm
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_assign_val (ce := ce cunit) le' dst e₁ (C e') ty
                  [] a₁ tmp₁ (sl₃ ++ post) a₂ tmp₂ t tmps ty₁ ty₂ bf
                  hleft hinner hsub₁ hsub₂ hdisj ht ht₁ ht₂ hty₁ hty₂' hbf)
    | lctx_assignop_left C op e₂ tyres ty hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_assignop_effects le _ _ _ _ _ ty₁ sl₁ a₁ tmp₁ sl₂ a₂ tmp₂
            bf sl₃ a₃ tmp₃ any tmp h₁ h₂ hty₁ h₃ hd₁₂ hd₁₃ hd₂₃
            hs₁ hs₂ hs₃ hbf =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            let tail := sl₂ ++ sl₃ ++
              [make_assign bf a₁ (.Ebinop op a₃ a₂ tyres)]
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hs₁ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₄ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              have hright := tr_expr_invariant (ce cunit) h₂ le'
                (unchanged_on_disjoint_right hsub hd₁₂ hunchanged)
              have hctxType : Csyntax.typeof (C e') =
                  Csyntax.typeof (C e) :=
                SimplExprproof.typeof_context hctx htype
              have hty₁' : ty₁ = Csyntax.typeof (C e') :=
                hty₁.trans hctxType.symm
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_assignop_effects (ce := ce cunit) le' op (C e') e₂
                  tyres ty ty₁ (sl₄ ++ post) a₁ tmp₁ sl₂ a₂ tmp₂ bf
                  sl₃ a₃ tmp₃ a tmps hinner hright hty₁' h₃ hd₁₂ hd₁₃
                  hd₂₃ hs₁ hs₂ hs₃ hbf)
        | tr_assignop_val le dst _ _ _ _ _ sl₁ a₁ tmp₁ sl₂ a₂ tmp₂
            sl₃ a₃ tmp₃ t bf tmp ty₁ h₁ h₂ h₃ hd₁₂ hd₁₃ hd₂₃ hs₁ hs₂ hs₃
            ht ht₁ ht₂ ht₃ hty₁ hbf =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            let tail := sl₂ ++ sl₃ ++
              [.Sset t (.Ecast (.Ebinop op a₃ a₂ tyres) ty₁),
                make_assign bf a₁ (.Etempvar t ty₁)] ++
              final dst (make_assign_value bf (.Etempvar t ty₁))
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hs₁ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₄ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              have hright := tr_expr_invariant (ce cunit) h₂ le'
                (unchanged_on_disjoint_right hsub hd₁₂ hunchanged)
              have hctxType : Csyntax.typeof (C e') =
                  Csyntax.typeof (C e) :=
                SimplExprproof.typeof_context hctx htype
              have hty₁' : ty₁ = Csyntax.typeof (C e') :=
                hty₁.trans hctxType.symm
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_assignop_val (ce := ce cunit) le' dst op (C e') e₂
                  tyres ty (sl₄ ++ post) a₁ tmp₁ sl₂ a₂ tmp₂ sl₃ a₃ tmp₃
                  t bf tmps ty₁ hinner hright h₃ hd₁₂ hd₁₃ hd₂₃ hs₁ hs₂ hs₃
                  ht ht₁ ht₂ ht₃ hty₁' hbf)
    | lctx_assignop_right C op e₁ tyres ty hsimple hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_assignop_effects le _ _ _ _ _ ty₁ sl₁ a₁ tmp₁ sl₂ a₂ tmp₂
            bf sl₃ a₃ tmp₃ any tmp h₁ h₂ hty₁ h₃ hd₁₂ hd₁₃ hd₂₃
            hs₁ hs₂ hs₃ hbf =>
            have hnil : sl₁ = [] :=
              SimplExprproof.tr_simple_expr_nil cunit h₁ (Or.inl rfl) hsimple
            subst sl₁
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₂
            let tail := post ++ sl₃ ++
              [make_assign bf a₁ (.Ebinop op a₃ a₂ tyres)]
            refine ⟨dst', pre, tail, a', tmp', hbase, ?_,
              fun x hx => hs₂ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₄ htr' hunchanged htype
              have hleft := tr_expr_invariant (ce cunit) h₁ le'
                (unchanged_on_disjoint_left hsub hd₁₂ hunchanged)
              have hinner := hplug htr' hunchanged htype
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_assignop_effects (ce := ce cunit) le' op e₁ (C e')
                  tyres ty ty₁ [] a₁ tmp₁ (sl₄ ++ post) a₂ tmp₂ bf
                  sl₃ a₃ tmp₃ a tmps hleft hinner hty₁ h₃ hd₁₂ hd₁₃
                  hd₂₃ hs₁ hs₂ hs₃ hbf)
        | tr_assignop_val le dst _ _ _ _ _ sl₁ a₁ tmp₁ sl₂ a₂ tmp₂
            sl₃ a₃ tmp₃ t bf tmp ty₁ h₁ h₂ h₃ hd₁₂ hd₁₃ hd₂₃ hs₁ hs₂ hs₃
            ht ht₁ ht₂ ht₃ hty₁ hbf =>
            have hnil : sl₁ = [] :=
              SimplExprproof.tr_simple_expr_nil cunit h₁ (Or.inl rfl) hsimple
            subst sl₁
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₂
            let tail := post ++ sl₃ ++
              [.Sset t (.Ecast (.Ebinop op a₃ a₂ tyres) ty₁),
                make_assign bf a₁ (.Etempvar t ty₁)] ++
              final dst (make_assign_value bf (.Etempvar t ty₁))
            refine ⟨dst', pre, tail, a', tmp', hbase, ?_,
              fun x hx => hs₂ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₄ htr' hunchanged htype
              have hleft := tr_expr_invariant (ce cunit) h₁ le'
                (unchanged_on_disjoint_left hsub hd₁₂ hunchanged)
              have hinner := hplug htr' hunchanged htype
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_assignop_val (ce := ce cunit) le' dst op e₁ (C e')
                  tyres ty [] a₁ tmp₁ (sl₄ ++ post) a₂ tmp₂ sl₃ a₃ tmp₃
                  t bf tmps ty₁ hleft hinner h₃ hd₁₂ hd₁₃ hd₂₃ hs₁ hs₂ hs₃
                  ht ht₁ ht₂ ht₃ hty₁ hbf)
    | lctx_postincr C id ty hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_postincr_effects le _ _ _ ty₁ sl₁ a₁ tmp₁ sl₂ a₂ tmp₂ bf any tmp
            h₁ h₂ hty₁ hs₁ hs₂ hdisj hbf =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            let tail := sl₂ ++
              [make_assign bf a₁ (transl_incrdecr id a₂ ty₁)]
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hs₁ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              have hctxType : Csyntax.typeof (C e') =
                  Csyntax.typeof (C e) :=
                SimplExprproof.typeof_context hctx htype
              have hty₁' : ty₁ = Csyntax.typeof (C e') :=
                hty₁.trans hctxType.symm
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_postincr_effects (ce := ce cunit) le' id (C e') ty ty₁
                  (sl₃ ++ post) a₁ tmp₁ sl₂ a₂ tmp₂ bf a tmps
                  hinner h₂ hty₁' hs₁ hs₂ hdisj hbf)
        | tr_postincr_val le dst _ _ _ sl₁ a₁ tmp₁ bf t ty₁ tmp
            h₁ hsub₁ ht hnot hty₁ hbf =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            let tail :=
              [make_set bf t a₁,
                make_assign bf a₁ (transl_incrdecr id (.Etempvar t ty₁) ty₁)] ++
              final dst (.Etempvar t ty₁)
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hsub₁ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              have hctxType : Csyntax.typeof (C e') =
                  Csyntax.typeof (C e) :=
                SimplExprproof.typeof_context hctx htype
              have hty₁' : ty₁ = Csyntax.typeof (C e') :=
                hty₁.trans hctxType.symm
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_postincr_val (ce := ce cunit) le' dst id (C e') ty
                  (sl₃ ++ post) a₁ tmp₁ bf t ty₁ tmps hinner hsub₁ ht hnot hty₁' hbf)
    | lctx_comma C e₂ ty hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_comma le dst _ _ _ sl₁ a₁ tmp₁ sl₂ a₂ tmp₂ tmp
            h₁ h₂ hdisj hs₁ hs₂ =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            refine ⟨dst', pre, post ++ sl₂, a', tmp', hbase,
              by simp [hsl, List.append_assoc], fun x hx => hs₁ (hsub hx), ?_⟩
            intro le' e' sl₃ htr' hunchanged htype
            have hinner := hplug htr' hunchanged htype
            have hright := tr_expr_invariant (ce cunit) h₂ le'
              (unchanged_on_disjoint_right hsub hdisj hunchanged)
            simpa [List.append_assoc] using
              (tr_expr.tr_comma (ce := ce cunit) le' dst (C e') e₂ ty
                (sl₃ ++ post) a₁ tmp₁ sl₂ a tmp₂ tmps
                hinner hright hdisj hs₁ hs₂)
    | lctx_call_left C args ty hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_call_effects le _ _ _ sl₁ a₁ tmp₁ sl₂ al₂ tmp₂ any tmp
            h₁ h₂ hdisj hs₁ hs₂ =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            let tail := sl₂ ++ [.Scall none a₁ al₂]
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hs₁ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              have hargs := tr_exprlist_invariant (ce cunit) h₂ le'
                (unchanged_on_disjoint_right hsub hdisj hunchanged)
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_call_effects (ce := ce cunit) le' (C e') args ty
                  (sl₃ ++ post) a₁ tmp₁ sl₂ al₂ tmp₂ a tmps
                  hinner hargs hdisj hs₁ hs₂)
        | tr_call_val le dst _ _ _ sl₁ a₁ tmp₁ sl₂ al₂ tmp₂ t tmp
            hdst h₁ h₂ hdisj ht hs₁ hs₂ =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            let tail := sl₂ ++ [.Scall (some t) a₁ al₂] ++
              final dst (.Etempvar t ty)
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hs₁ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hinner := hplug htr' hunchanged htype
              have hargs := tr_exprlist_invariant (ce cunit) h₂ le'
                (unchanged_on_disjoint_right hsub hdisj hunchanged)
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_call_val (ce := ce cunit) le' dst (C e') args ty
                  (sl₃ ++ post) a₁ tmp₁ sl₂ al₂ tmp₂ t tmps
                  hdst hinner hargs hdisj ht hs₁ hs₂)
    | lctx_call_right C e₁ ty hsimple hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_call_effects le _ _ _ sl₁ a₁ tmp₁ sl₂ al₂ tmp₂ any tmp
            h₁ h₂ hdisj hs₁ hs₂ =>
            have hnil : sl₁ = [] :=
              SimplExprproof.tr_simple_expr_nil cunit h₁ (Or.inl rfl) hsimple
            subst sl₁
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompList cunit hctx h₂
            let tail : List Clight.statement := [.Scall none a₁ al₂]
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hs₂ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hleft := tr_expr_invariant (ce cunit) h₁ le'
                (unchanged_on_disjoint_left hsub hdisj hunchanged)
              have hargs := hplug htr' hunchanged htype
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_call_effects (ce := ce cunit) le' e₁ (C e') ty
                  [] a₁ tmp₁ (sl₃ ++ post) al₂ tmp₂ a tmps
                  hleft hargs hdisj hs₁ hs₂)
        | tr_call_val le dst _ _ _ sl₁ a₁ tmp₁ sl₂ al₂ tmp₂ t tmp
            hdst h₁ h₂ hdisj ht hs₁ hs₂ =>
            have hnil : sl₁ = [] :=
              SimplExprproof.tr_simple_expr_nil cunit h₁ (Or.inl rfl) hsimple
            subst sl₁
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompList cunit hctx h₂
            let tail := [.Scall (some t) a₁ al₂] ++ final dst (.Etempvar t ty)
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hs₂ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hleft := tr_expr_invariant (ce cunit) h₁ le'
                (unchanged_on_disjoint_left hsub hdisj hunchanged)
              have hargs := hplug htr' hunchanged htype
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_call_val (ce := ce cunit) le' dst e₁ (C e') ty
                  [] a₁ tmp₁ (sl₃ ++ post) al₂ tmp₂ t tmps
                  hdst hleft hargs hdisj ht hs₁ hs₂)
    | lctx_builtin C ef tyargs ty hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_builtin_effects le _ _ _ _ sl al tmp₁ any tmp h₁ hsub₁ =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompList cunit hctx h₁
            let tail : List Clight.statement := [.Sbuiltin none ef tyargs al]
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hsub₁ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hargs := hplug htr' hunchanged htype
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_builtin_effects (ce := ce cunit) le' ef tyargs (C e') ty
                  (sl₃ ++ post) al tmp₁ a tmps hargs hsub₁)
        | tr_builtin_val le dst _ _ _ _ sl al tmp₁ t tmp hdst h₁ ht hsub₁ =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompList cunit hctx h₁
            let tail := [.Sbuiltin (some t) ef tyargs al] ++ final dst (.Etempvar t ty)
            refine ⟨dst', pre, post ++ tail, a', tmp', hbase, ?_,
              fun x hx => hsub₁ (hsub hx), ?_⟩
            · simp [tail, hsl, List.append_assoc]
            · intro le' e' sl₃ htr' hunchanged htype
              have hargs := hplug htr' hunchanged htype
              simpa [tail, List.append_assoc] using
                (tr_expr.tr_builtin_val (ce := ce cunit) le' dst ef tyargs (C e') ty
                  (sl₃ ++ post) al tmp₁ t tmps hdst hargs ht hsub₁)
    | lctx_paren C tycast ty hctx =>
        intro le e dst sl a tmps htr
        cases htr with
        | tr_paren_val le _ _ _ sl₁ a₁ t tmp h₁ ht =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            refine ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, ?_⟩
            intro le' e' sl₃ htr' hunchanged htype
            exact tr_expr.tr_paren_val (ce := ce cunit) le' (C e') tycast ty
              (sl₃ ++ post) a₁ t tmps (hplug htr' hunchanged htype) ht
        | tr_paren_effects le _ _ _ sl₁ a₁ tmp any h₁ =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            refine ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, ?_⟩
            intro le' e' sl₃ htr' hunchanged htype
            exact tr_expr.tr_paren_effects (ce := ce cunit) le' (C e') tycast ty
              (sl₃ ++ post) a₁ tmps a (hplug htr' hunchanged htype)
        | tr_paren_set le t sd _ _ _ sl₁ a₁ tmp any h₁ ht =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            refine ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, ?_⟩
            intro le' e' sl₃ htr' hunchanged htype
            exact tr_expr.tr_paren_set (ce := ce cunit) le' t sd (C e') tycast ty
              (sl₃ ++ post) a₁ tmps a (hplug htr' hunchanged htype) ht
  termination_by sizeOf (C dummyExpr)
  decreasing_by
    all_goals simp_wf <;> omega

  private theorem decompList (cunit : Csyntax.program)
      {fromKind : Csem.kind} {C : Csyntax.expr → Csyntax.exprlist}
      (hctx : Cstrategy.leftcontextlist fromKind C) :
      ListDecomp cunit C := by
    cases hctx with
    | lctx_list_head C tail hctx =>
        intro le e sl a tmps htr
        cases htr with
        | tr_cons le _ _ sl₁ a₁ tmp₁ sl₂ al₂ tmp₂ tmp
            h₁ h₂ hdisj hs₁ hs₂ =>
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompExpr cunit hctx h₁
            refine ⟨dst', pre, post ++ sl₂, a', tmp', hbase,
              by simp [hsl, List.append_assoc], fun x hx => hs₁ (hsub hx), ?_⟩
            intro le' e' sl₃ htr' hunchanged htype
            have hinner := hplug htr' hunchanged htype
            have htail := tr_exprlist_invariant (ce cunit) h₂ le'
              (unchanged_on_disjoint_right hsub hdisj hunchanged)
            simpa [List.append_assoc] using
              (tr_exprlist.tr_cons (ce := ce cunit) le' (C e') tail
                (sl₃ ++ post) a₁ tmp₁ sl₂ al₂ tmp₂ tmps
                hinner htail hdisj hs₁ hs₂)
    | lctx_list_tail C e₁ hsimple hctx =>
        intro le e sl a tmps htr
        cases htr with
        | tr_cons le _ _ sl₁ a₁ tmp₁ sl₂ al₂ tmp₂ tmp
            h₁ h₂ hdisj hs₁ hs₂ =>
            have hnil : sl₁ = [] :=
              SimplExprproof.tr_simple_expr_nil cunit h₁ (Or.inl rfl) hsimple
            subst sl₁
            obtain ⟨dst', pre, post, a', tmp', hbase, hsl, hsub, hplug⟩ :=
              decompList cunit hctx h₂
            refine ⟨dst', pre, post, a', tmp', hbase,
              by simpa using hsl, fun x hx => hs₂ (hsub hx), ?_⟩
            intro le' e' sl₃ htr' hunchanged htype
            have hhead := tr_expr_invariant (ce cunit) h₁ le'
              (unchanged_on_disjoint_left hsub hdisj hunchanged)
            have htail := hplug htr' hunchanged htype
            simpa [List.append_assoc] using
              (tr_exprlist.tr_cons (ce := ce cunit) le' e₁ (C e')
                [] a₁ tmp₁ (sl₃ ++ post) al₂ tmp₂ tmps
                hhead htail hdisj hs₁ hs₂)
  termination_by sizeOf (C dummyExpr)
  decreasing_by
    all_goals simp_wf <;> omega
end

theorem tr_expr_leftcontext_rec (cunit : Csyntax.program) :
    (∀ {fromKind toKind : Csem.kind} {C : Csyntax.expr → Csyntax.expr},
      Cstrategy.leftcontext fromKind toKind C →
      ∀ {le : Clight.temp_env} {e : Csyntax.expr} {dst : destination}
          {sl : List Clight.statement} {a : Clight.expr} {tmps : List Ident},
        tr_expr (ce cunit) le dst (C e) sl a tmps →
        ∃ dst' sl₁ sl₂ a' tmp',
          tr_expr (ce cunit) le dst' e sl₁ a' tmp' ∧
          sl = sl₁ ++ sl₂ ∧
          tmp' ⊆ tmps ∧
          ∀ {le' : Clight.temp_env} {e' : Csyntax.expr}
              {sl₃ : List Clight.statement},
            tr_expr (ce cunit) le' dst' e' sl₃ a' tmp' →
            (∀ id, id ∉ tmp' → PTree.get id le' = PTree.get id le) →
            Csyntax.typeof e' = Csyntax.typeof e →
            tr_expr (ce cunit) le' dst (C e') (sl₃ ++ sl₂) a tmps) ∧
    (∀ {fromKind : Csem.kind} {C : Csyntax.expr → Csyntax.exprlist},
      Cstrategy.leftcontextlist fromKind C →
      ∀ {le : Clight.temp_env} {e : Csyntax.expr}
          {sl : List Clight.statement} {a : List Clight.expr}
          {tmps : List Ident},
        tr_exprlist (ce cunit) le (C e) sl a tmps →
        ∃ dst' sl₁ sl₂ a' tmp',
          tr_expr (ce cunit) le dst' e sl₁ a' tmp' ∧
          sl = sl₁ ++ sl₂ ∧
          tmp' ⊆ tmps ∧
          ∀ {le' : Clight.temp_env} {e' : Csyntax.expr}
              {sl₃ : List Clight.statement},
            tr_expr (ce cunit) le' dst' e' sl₃ a' tmp' →
            (∀ id, id ∉ tmp' → PTree.get id le' = PTree.get id le) →
            Csyntax.typeof e' = Csyntax.typeof e →
            tr_exprlist (ce cunit) le' (C e') (sl₃ ++ sl₂) a tmps) := by
  constructor
  · intro fromKind toKind C hctx
    exact decompExpr cunit hctx
  · intro fromKind C hctx
    exact decompList cunit hctx

theorem tr_expr_leftcontext (cunit : Csyntax.program)
    {C : Csyntax.expr → Csyntax.expr} {le : Clight.temp_env}
    {r : Csyntax.expr} {dst : destination} {sl : List Clight.statement}
    {a : Clight.expr} {tmps : List Ident}
    (hctx : Cstrategy.leftcontext .RV .RV C)
    (htr : tr_expr (ce cunit) le dst (C r) sl a tmps) :
    ∃ dst' sl₁ sl₂ a' tmp',
      tr_expr (ce cunit) le dst' r sl₁ a' tmp' ∧
      sl = sl₁ ++ sl₂ ∧
      tmp' ⊆ tmps ∧
      ∀ {le' : Clight.temp_env} {r' : Csyntax.expr}
          {sl₃ : List Clight.statement},
        tr_expr (ce cunit) le' dst' r' sl₃ a' tmp' →
        (∀ id, id ∉ tmp' → PTree.get id le' = PTree.get id le) →
        Csyntax.typeof r' = Csyntax.typeof r →
        tr_expr (ce cunit) le' dst (C r') (sl₃ ++ sl₂) a tmps := by
  exact (tr_expr_leftcontext_rec cunit).1 hctx htr

theorem tr_top_leftcontext (cunit : Csyntax.program) (tprog : Clight.program)
    {e : Clight.env} {le : Clight.temp_env} {m : Mem} {dst : destination}
    {rtop : Csyntax.expr} {sl : List Clight.statement} {a : Clight.expr}
    {tmps : List Ident}
    (htr : tr_top (ce cunit) (tge tprog) e le m dst rtop sl a tmps)
    {r : Csyntax.expr} {C : Csyntax.expr → Csyntax.expr}
    (hrtop : rtop = C r) (hctx : Cstrategy.leftcontext .RV .RV C) :
    ∃ dst' sl₁ sl₂ a' tmp',
      tr_top (ce cunit) (tge tprog) e le m dst' r sl₁ a' tmp' ∧
      sl = sl₁ ++ sl₂ ∧
      tmp' ⊆ tmps ∧
      ∀ {le' : Clight.temp_env} {m' : Mem} {r' : Csyntax.expr}
          {sl₃ : List Clight.statement},
        tr_expr (ce cunit) le' dst' r' sl₃ a' tmp' →
        (∀ id, id ∉ tmp' → PTree.get id le' = PTree.get id le) →
        Csyntax.typeof r' = Csyntax.typeof r →
        tr_top (ce cunit) (tge tprog) e le' m' dst (C r')
          (sl₃ ++ sl₂) a tmps := by
  cases htr with
  | tr_top_val_val v ty a tmps hty heval =>
      cases hctx <;> cases hrtop
      refine ⟨.For_val, [], [], a, tmps,
        tr_top.tr_top_val_val (ce := ce cunit) v ty a tmps hty heval, rfl,
        fun _ h => h, ?_⟩
      intro le' m' r' sl₃ htr' _ _
      simpa using
        (tr_top.tr_top_base (ce := ce cunit) (ge := tge tprog)
          (e := e) (le := le') (m := m')
          .For_val r' sl₃ a tmps htr')
  | tr_top_base dst rtop sl a tmps hbase =>
      subst rtop
      obtain ⟨dst', sl₁, sl₂, a', tmp', hinner, hsl, hsub, hplug⟩ :=
        tr_expr_leftcontext cunit hctx hbase
      refine ⟨dst', sl₁, sl₂, a', tmp',
        tr_top.tr_top_base (ce := ce cunit) (ge := tge tprog)
          (e := e) (le := le) (m := m)
          dst' r sl₁ a' tmp' hinner,
        hsl, hsub, ?_⟩
      intro le' m' r' sl₃ htr' hunchanged htype
      exact tr_top.tr_top_base (ce := ce cunit) (ge := tge tprog)
        (e := e) (le := le') (m := m')
        dst (C r') (sl₃ ++ sl₂) a tmps
        (hplug htr' hunchanged htype)

section Preservation

variable (prog : Csyntax.program) (tprog : Clight.program)
variable (TRANSL : match_prog prog tprog)
include TRANSL

private def simulation_result [ExternalCalls]
    (source₁ : Csem.state) (trace : Trace)
    (source₂ : Csem.state) (target₁ : Clight.state) : Prop :=
  ∃ target₂,
    (Smallstep.Plus Clight.step1 (tge tprog) target₁ trace target₂ ∨
      (Smallstep.Star Clight.step1 (tge tprog) target₁ trace target₂ ∧
        measure source₂ < measure source₁)) ∧
    match_states prog tprog source₂ target₂

section EstepSimulation

variable [ExternalCalls]

private theorem simulate_step_expr
    (f : Csyntax.function) (r : Csyntax.expr) (k : Csem.cont)
    (e : Csem.env) (m : Mem) (v : Val) (ty : Ctypes.type)
    (heval : Cstrategy.eval_simple_rvalue (ge prog) e m r v)
    (hnotval : match r with | .Eval .. => False | _ => True)
    (htype : ty = Csyntax.typeof r) {target : Clight.state}
    (hmatch : SimplExprproof.match_states prog tprog
      (.ExprState f r k e m) target) :
    simulation_result prog tprog (.ExprState f r k e m) E0
      (.ExprState f (.Eval v ty) k e m) target := by
  cases hmatch with
  | match_exprstates f r k e m tf sl tk le dst a tmps cu hlink hfun htop hcont =>
      cases htop with
      | tr_top_val_val v' ty' a tmps hty heval' =>
          simp at hnotval
      | tr_top_base dst r sl a tmps htr =>
          have hsimple := SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu
            heval htr
          cases dst with
          | For_val =>
              obtain ⟨hsl, hty, heval'⟩ := hsimple
              subst sl
              refine ⟨.State tf .Sskip tk e le m,
                Or.inr ⟨Smallstep.Star.refl _, ?_⟩, ?_⟩
              · cases r <;> simp_all [SimplExprproof.measure,
                  SimplExprproof.esize]
              · apply SimplExprproof.match_states.match_exprstates
                  f (.Eval v ty) k e m tf [] tk le .For_val a tmps cu
                  hlink hfun
                · exact .tr_top_val_val v ty a tmps
                    (hty.symm.trans htype.symm) heval'
                · exact hcont
          | For_effects =>
              have hsl : sl = [] := hsimple
              cases hsl
              refine ⟨.State tf .Sskip tk e le m,
                Or.inr ⟨Smallstep.Star.refl _, ?_⟩, ?_⟩
              · cases r <;> simp_all [SimplExprproof.measure,
                  SimplExprproof.esize]
              · apply SimplExprproof.match_states.match_exprstates
                  f (.Eval v ty) k e m tf [] tk le .For_effects a tmps cu
                  hlink hfun
                · exact SimplExprspec.tr_top.tr_top_base .For_effects
                    (.Eval v ty) [] a tmps
                    (SimplExprspec.tr_expr.tr_val_effect le v ty a tmps)
                · exact hcont
          | For_set sd => cases hcont

omit TRANSL in
private theorem simulate_condition_branch
    (tf : Clight.function) (firstExpr : Clight.expr)
    (trueStatements falseStatements : List Clight.statement)
    (tk : Clight.cont) (e : Clight.env) (le : Clight.temp_env) (m : Mem)
    (v : Val) (b : Bool) (ty : Ctypes.type)
    (heval : Clight.eval_expr (tge tprog) e le m firstExpr v)
    (htype : Clight.typeof firstExpr = ty)
    (hbool : bool_val v ty m = some b) :
    Smallstep.Plus Clight.step1 (tge tprog)
      (.State tf .Sskip
        (.Kseq (makeif firstExpr (makeseq trueStatements)
          (makeseq falseStatements)) tk) e le m) E0
      (.State tf .Sskip
        (SimplExprproof.Kseqlist
          (if b = true then trueStatements else falseStatements) tk) e le m) := by
  have hskip : Clight.step1 (tge tprog)
      (.State tf .Sskip
        (.Kseq (makeif firstExpr (makeseq trueStatements)
          (makeseq falseStatements)) tk) e le m) E0
      (.State tf (makeif firstExpr (makeseq trueStatements)
        (makeseq falseStatements)) tk e le m) := by
    change Clight.step (tge tprog) (Clight.function_entry1 (tge tprog)) _ E0 _
    exact .step_skip_seq tf
      (makeif firstExpr (makeseq trueStatements) (makeseq falseStatements))
      tk e le m
  cases b with
  | false =>
      have hmake := SimplExprproof.step_makeif tprog (f := tf)
        (s₁ := makeseq trueStatements) (s₂ := makeseq falseStatements)
        (k := tk) heval (by simpa [htype] using hbool)
      have hpush := SimplExprproof.push_seq tprog tf falseStatements tk e le m
      have htail := Smallstep.star_trans (t := E0) Clight.step1 hmake hpush
        (by simp)
      simpa using Smallstep.Plus.left hskip htail (by simp)
  | true =>
      have hmake := SimplExprproof.step_makeif tprog (f := tf)
        (s₁ := makeseq trueStatements) (s₂ := makeseq falseStatements)
        (k := tk) heval (by simpa [htype] using hbool)
      have hpush := SimplExprproof.push_seq tprog tf trueStatements tk e le m
      have htail := Smallstep.star_trans (t := E0) Clight.step1 hmake hpush
        (by simp)
      simpa using Smallstep.Plus.left hskip htail (by simp)

private theorem simulate_step_call
    (f : Csyntax.function) (C : Csyntax.expr → Csyntax.expr)
    (rf : Csyntax.expr) (rargs : Csyntax.exprlist) (ty : Ctypes.type)
    (k : Csem.cont) (e : Csem.env) (m : Mem)
    (targs : List Ctypes.type) (tres : Ctypes.type)
    (cconv : CallingConvention) (vf : Val) (vargs : List Val)
    (fd : Csyntax.fundef)
    (hctx : Cstrategy.leftcontext .RV .RV C)
    (hclass : classify_fun (Csyntax.typeof rf) =
      .fun_case_f targs tres cconv)
    (hfn : Cstrategy.eval_simple_rvalue (ge prog) e m rf vf)
    (hargs : Cstrategy.eval_simple_list (ge prog) e m rargs targs vargs)
    (hfind : Genv.find_funct (ge prog).genv_genv vf = some fd)
    (htype : Csyntax.type_of_fundef fd = .Tfunction targs tres cconv)
    {target₁ : Clight.state}
    (hmatch : SimplExprproof.match_states prog tprog
      (.ExprState f (C (.Ecall rf rargs ty)) k e m) target₁) :
    simulation_result prog tprog
      (.ExprState f (C (.Ecall rf rargs ty)) k e m) E0
      (.Callstate fd vargs (.Kcall f e C ty k) m) target₁ := by
  cases hmatch with
  | match_exprstates f source sourceK e m tf sl tk le dst a tmps cu
      hlink hfun htop hcont =>
    obtain ⟨innerDst, head, tail, innerA, innerTmps, hinner,
      hsl, hsub, hplug⟩ :=
        SimplExprproof.tr_top_leftcontext cu tprog htop rfl hctx
    subst sl
    cases hinner with
    | tr_top_base innerDst redex head innerA innerTmps htr =>
      cases htr with
      | tr_call_effects le rf rargs ty fnStatements fnExpr fnTmps
          argStatements argExprs argTmps innerA innerTmps hfnTr hargsTr
          hdisj hsubFn hsubArgs =>
        obtain ⟨hfnNil, hfnType, hfnEval⟩ :=
          SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu hfn hfnTr
        obtain ⟨hargsNil, hargsEval⟩ :=
          SimplExprproof.tr_simple_exprlist prog tprog TRANSL cu hargsTr hargs
        subst fnStatements
        subst argStatements
        obtain ⟨calleeCu, tfd, hfindTarget, hfdTrans, hcalleeLink⟩ :=
          SimplExprproof.functions_translated prog tprog TRANSL hfind
        let target₂ : Clight.state :=
          .Callstate tfd vargs
            (.Kcall none tf e le (SimplExprproof.Kseqlist tail tk)) m
        have hskip : Clight.step1 (tge tprog)
            (.State tf .Sskip
              (.Kseq (.Scall none fnExpr argExprs)
                (SimplExprproof.Kseqlist tail tk)) e le m) E0
            (.State tf (.Scall none fnExpr argExprs)
              (SimplExprproof.Kseqlist tail tk) e le m) := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_seq tf (.Scall none fnExpr argExprs)
            (SimplExprproof.Kseqlist tail tk) e le m
        have hcall : Clight.step1 (tge tprog)
            (.State tf (.Scall none fnExpr argExprs)
              (SimplExprproof.Kseqlist tail tk) e le m) E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_call tf none fnExpr argExprs
            (SimplExprproof.Kseqlist tail tk) e le m targs tres cconv vf
            vargs tfd (by simpa [← hfnType] using hclass) hfnEval hargsEval
            hfindTarget (by
              rw [SimplExprproof.type_of_fundef_preserved hfdTrans]
              exact htype)
        refine ⟨target₂,
          Or.inl (Smallstep.plus_two Clight.step1 hskip hcall (by simp)), ?_⟩
        apply SimplExprproof.match_states.match_callstates fd vargs
          (.Kcall f e C ty k) m tfd
          (.Kcall none tf e le (SimplExprproof.Kseqlist tail tk))
          calleeCu hcalleeLink hfdTrans
        intro ce'
        apply SimplExprproof.match_cont.match_Kcall f e C ty k none tf le
          tail tk a dst tmps cu ce' hlink hfun hctx
        · intro result resultMem
          simpa [Clight.set_opttemp] using hplug
            (SimplExprspec.tr_expr.tr_val_effect le result ty innerA
              innerTmps)
            (fun _ _ => rfl) rfl
        · exact hcont
      | tr_call_val le innerDst rf rargs ty fnStatements fnExpr fnTmps
          argStatements argExprs argTmps temp innerTmps hdst hfnTr hargsTr
          hdisj htemp hsubFn hsubArgs =>
        obtain ⟨hfnNil, hfnType, hfnEval⟩ :=
          SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu hfn hfnTr
        obtain ⟨hargsNil, hargsEval⟩ :=
          SimplExprproof.tr_simple_exprlist prog tprog TRANSL cu hargsTr hargs
        subst fnStatements
        subst argStatements
        obtain ⟨calleeCu, tfd, hfindTarget, hfdTrans, hcalleeLink⟩ :=
          SimplExprproof.functions_translated prog tprog TRANSL hfind
        let rest : List Clight.statement :=
          SimplExprspec.final innerDst (.Etempvar temp ty)
        let target₂ : Clight.state :=
          .Callstate tfd vargs
            (.Kcall (some temp) tf e le
              (SimplExprproof.Kseqlist (rest ++ tail) tk)) m
        have hskip : Clight.step1 (tge tprog)
            (.State tf .Sskip
              (.Kseq (.Scall (some temp) fnExpr argExprs)
                (SimplExprproof.Kseqlist (rest ++ tail) tk)) e le m) E0
            (.State tf (.Scall (some temp) fnExpr argExprs)
              (SimplExprproof.Kseqlist (rest ++ tail) tk) e le m) := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_seq tf (.Scall (some temp) fnExpr argExprs)
            (SimplExprproof.Kseqlist (rest ++ tail) tk) e le m
        have hcall : Clight.step1 (tge tprog)
            (.State tf (.Scall (some temp) fnExpr argExprs)
              (SimplExprproof.Kseqlist (rest ++ tail) tk) e le m) E0
            target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_call tf (some temp) fnExpr argExprs
            (SimplExprproof.Kseqlist (rest ++ tail) tk) e le m targs tres
            cconv vf vargs tfd (by simpa [← hfnType] using hclass)
            hfnEval hargsEval hfindTarget (by
              rw [SimplExprproof.type_of_fundef_preserved hfdTrans]
              exact htype)
        refine ⟨target₂,
          Or.inl (Smallstep.plus_two Clight.step1 hskip hcall (by simp)), ?_⟩
        apply SimplExprproof.match_states.match_callstates fd vargs
          (.Kcall f e C ty k) m tfd
          (.Kcall (some temp) tf e le
            (SimplExprproof.Kseqlist (rest ++ tail) tk))
          calleeCu hcalleeLink hfdTrans
        intro ce'
        apply SimplExprproof.match_cont.match_Kcall f e C ty k (some temp)
          tf le (rest ++ tail) tk a dst tmps cu ce' hlink hfun hctx
        · intro result resultMem
          apply hplug
          · apply SimplExprproof.tr_val_gen
            · simp [Clight.typeof]
            · intro ge' e' le' m' hagree
              exact .eval_Etempvar temp ty result (by
                rw [hagree temp htemp]
                exact PTree.gss temp result le)
          · intro id hid
            exact PTree.gso id temp result le (by
              intro heq
              subst id
              exact hid htemp)
          · rfl
        · exact hcont

private theorem simulate_step_builtin
    (f : Csyntax.function) (C : Csyntax.expr → Csyntax.expr)
    (ef : ExternalFunction) (tyargs : List Ctypes.type)
    (rargs : Csyntax.exprlist) (ty : Ctypes.type) (k : Csem.cont)
    (e : Csem.env) (m : Mem) (vargs : List Val) (trace : Trace)
    (vres : Val) (m' : Mem)
    (hctx : Cstrategy.leftcontext .RV .RV C)
    (hargs : Cstrategy.eval_simple_list (ge prog) e m rargs tyargs vargs)
    (hext : external_call ef (Genv.to_senv (ge prog).genv_genv)
      vargs m trace vres m')
    {target₁ : Clight.state}
    (hmatch : SimplExprproof.match_states prog tprog
      (.ExprState f (C (.Ebuiltin ef tyargs rargs ty)) k e m) target₁) :
    simulation_result prog tprog
      (.ExprState f (C (.Ebuiltin ef tyargs rargs ty)) k e m) trace
      (.ExprState f (C (.Eval vres ty)) k e m') target₁ := by
  cases hmatch with
  | match_exprstates f source sourceK e m tf sl tk le dst a tmps cu
      hlink hfun htop hcont =>
    obtain ⟨innerDst, head, tail, innerA, innerTmps, hinner,
      hsl, hsub, hplug⟩ :=
        SimplExprproof.tr_top_leftcontext cu tprog htop rfl hctx
    subst sl
    cases hinner with
    | tr_top_base innerDst redex head innerA innerTmps htr =>
      cases htr with
      | tr_builtin_effects le ef tyargs rargs ty argStatements argExprs
          argTmps innerA innerTmps hargsTr hsubArgs =>
        obtain ⟨hargsNil, hargsEval⟩ :=
          SimplExprproof.tr_simple_exprlist prog tprog TRANSL cu hargsTr hargs
        subst argStatements
        let target₂ : Clight.state :=
          .State tf .Sskip (SimplExprproof.Kseqlist tail tk) e le m'
        have hskip : Clight.step1 (tge tprog)
            (.State tf .Sskip
              (.Kseq (.Sbuiltin none ef tyargs argExprs)
                (SimplExprproof.Kseqlist tail tk)) e le m) E0
            (.State tf (.Sbuiltin none ef tyargs argExprs)
              (SimplExprproof.Kseqlist tail tk) e le m) := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_seq tf (.Sbuiltin none ef tyargs argExprs)
            (SimplExprproof.Kseqlist tail tk) e le m
        have hextTarget : external_call ef
            (Genv.to_senv (tge tprog).genv_genv) vargs m trace vres m' :=
          external_call_symbols_preserved ef _ _ vargs m trace vres m'
            (SimplExprproof.senv_preserved prog tprog TRANSL) hext
        have hbuiltin : Clight.step1 (tge tprog)
            (.State tf (.Sbuiltin none ef tyargs argExprs)
              (SimplExprproof.Kseqlist tail tk) e le m) trace target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ trace _
          exact .step_builtin tf none ef tyargs argExprs
            (SimplExprproof.Kseqlist tail tk) e le m vargs trace vres m'
            hargsEval hextTarget
        refine ⟨target₂,
          Or.inl (Smallstep.plus_two Clight.step1 hskip hbuiltin (by simp)), ?_⟩
        have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le m' dst
            (C (.Eval vres ty)) ([] ++ tail) a tmps := by
          apply hplug
          · exact .tr_val_effect le vres ty innerA innerTmps
          · intro id hid
            rfl
          · rfl
        simpa [target₂] using
          (SimplExprproof.match_states.match_exprstates
            f (C (.Eval vres ty)) k e m' tf ([] ++ tail) tk le dst a tmps
            cu hlink hfun hnewTop hcont)
      | tr_builtin_val le innerDst ef tyargs rargs ty argStatements
          argExprs argTmps temp innerTmps hdst hargsTr htemp hsubArgs =>
        obtain ⟨hargsNil, hargsEval⟩ :=
          SimplExprproof.tr_simple_exprlist prog tprog TRANSL cu hargsTr hargs
        subst argStatements
        let le' : Clight.temp_env := PTree.set temp vres le
        let rest : List Clight.statement :=
          SimplExprspec.final innerDst (.Etempvar temp ty)
        let target₂ : Clight.state :=
          .State tf .Sskip
            (SimplExprproof.Kseqlist (rest ++ tail) tk) e le' m'
        have hskip : Clight.step1 (tge tprog)
            (.State tf .Sskip
              (.Kseq (.Sbuiltin (some temp) ef tyargs argExprs)
                (SimplExprproof.Kseqlist (rest ++ tail) tk)) e le m) E0
            (.State tf (.Sbuiltin (some temp) ef tyargs argExprs)
              (SimplExprproof.Kseqlist (rest ++ tail) tk) e le m) := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_seq tf (.Sbuiltin (some temp) ef tyargs argExprs)
            (SimplExprproof.Kseqlist (rest ++ tail) tk) e le m
        have hextTarget : external_call ef
            (Genv.to_senv (tge tprog).genv_genv) vargs m trace vres m' :=
          external_call_symbols_preserved ef _ _ vargs m trace vres m'
            (SimplExprproof.senv_preserved prog tprog TRANSL) hext
        have hbuiltin : Clight.step1 (tge tprog)
            (.State tf (.Sbuiltin (some temp) ef tyargs argExprs)
              (SimplExprproof.Kseqlist (rest ++ tail) tk) e le m) trace
            target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ trace _
          exact .step_builtin tf (some temp) ef tyargs argExprs
            (SimplExprproof.Kseqlist (rest ++ tail) tk) e le m vargs trace
            vres m' hargsEval hextTarget
        refine ⟨target₂,
          Or.inl (Smallstep.plus_two Clight.step1 hskip hbuiltin (by simp)), ?_⟩
        have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le' m' dst
            (C (.Eval vres ty)) (rest ++ tail) a tmps := by
          apply hplug
          · apply SimplExprproof.tr_val_gen
            · simp [Clight.typeof]
            · intro ge' e' le'' m'' hagree
              exact .eval_Etempvar temp ty vres (by
                rw [hagree temp htemp]
                exact PTree.gss temp vres le)
          · intro id hid
            exact PTree.gso id temp vres le (by
              intro heq
              subst id
              exact hid htemp)
          · rfl
        simpa [target₂, le', SimplExprproof.Kseqlist_app] using
          (SimplExprproof.match_states.match_exprstates
            f (C (.Eval vres ty)) k e m' tf (rest ++ tail) tk le' dst a
            tmps cu hlink hfun hnewTop hcont)

private theorem simulate_step_postincr
    (f : Csyntax.function) (C : Csyntax.expr → Csyntax.expr)
    (id : incr_or_decr) (l : Csyntax.expr) (ty : Ctypes.type)
    (k : Csem.cont) (e : Csem.env) (m : Mem) (block : Block)
    (ofs : Ptrofs) (bf : bitfield) (v₁ v₂ v₃ : Val)
    (t₁ t₂ : Trace) (m' : Mem) (v' : Val) (trace : Trace)
    (hctx : Cstrategy.leftcontext .RV .RV C)
    (hl : Cstrategy.eval_simple_lvalue (ge prog) e m l block ofs bf)
    (hderef : Csem.deref_loc (ge prog) ty m block ofs bf t₁ v₁)
    (hincr : sem_incrdecr (ge prog).genv_cenv id v₁ ty m = some v₂)
    (hcast : sem_cast v₂ (incrdecr_type ty) ty m = some v₃)
    (hassign : Csem.assign_loc (ge prog) ty m block ofs bf v₃ t₂ m' v')
    (htype : ty = Csyntax.typeof l) (htrace : trace = t₁ ** t₂)
    {target₁ : Clight.state}
    (hmatch : SimplExprproof.match_states prog tprog
      (.ExprState f (C (.Epostincr id l ty)) k e m) target₁) :
    simulation_result prog tprog
      (.ExprState f (C (.Epostincr id l ty)) k e m) trace
      (.ExprState f (C (.Eval v₁ ty)) k e m') target₁ := by
  subst trace
  subst ty
  cases hmatch with
  | match_exprstates f source sourceK e m tf sl tk le dst a tmps cu
      hlink hfun htop hcont =>
    obtain ⟨innerDst, head, tail, innerA, innerTmps, hinner,
      hsl, hsub, hplug⟩ :=
        SimplExprproof.tr_top_leftcontext cu tprog htop rfl hctx
    subst sl
    cases hinner with
    | tr_top_base innerDst redex head innerA innerTmps htr =>
      cases htr with
      | tr_postincr_effects le id l ty translatedTy lStatements lExpr
          lTmps loadStatements loadExpr loadTmps translatedBf innerA
          innerTmps hlTr hloadTr htranslatedTy hsubL hsubLoad hdisj
          hbitfield =>
        obtain ⟨hlNil, hlType, hlEval⟩ :=
          SimplExprproof.tr_simple_lvalue prog tprog TRANSL cu hl hlTr
        subst lStatements
        subst translatedTy
        let assignStatement : Clight.statement :=
          make_assign translatedBf lExpr
            (transl_incrdecr id loadExpr (Csyntax.typeof l))
        obtain ⟨le', hloadSteps, hloadEval, hloadType, hagree⟩ :=
          SimplExprproof.step_tr_rvalof prog tprog TRANSL cu hlink
            (f := tf)
            (k := SimplExprproof.Kseqlist ([assignStatement] ++ tail) tk)
            hderef hlEval hloadTr hlType.symm
        have hlTr' : tr_expr cu.prog_comp_env le' .For_val l [] lExpr
            lTmps :=
          SimplExprspec.tr_expr_invariant cu.prog_comp_env hlTr le' (by
            intro temp htemp
            apply hagree temp
            intro hload
            exact hdisj temp temp htemp hload rfl)
        obtain ⟨_, _, hlEval'⟩ :=
          SimplExprproof.tr_simple_lvalue prog tprog TRANSL cu hl hlTr'
        have hbf : translatedBf = bf :=
          SimplExprproof.is_bitfield_access_sound prog tprog TRANSL cu hlink
            hlEval hbitfield
        subst translatedBf
        have hloadTy : Clight.typeof loadExpr = Csyntax.typeof l :=
          hloadType.trans hlType.symm
        have hincrEval : Clight.eval_expr (tge tprog) e le' m
            (transl_incrdecr id loadExpr (Csyntax.typeof l)) v₂ := by
          cases id with
          | Incr =>
              exact .eval_Ebinop .Oadd loadExpr
                (.Econst_int I32.one type_int32s)
                (incrdecr_type (Csyntax.typeof l))
                v₁ (.Vint I32.one) v₂ hloadEval (.eval_Econst_int ..) (by
                  change sem_add (tge tprog).genv_cenv v₁
                    (Clight.typeof loadExpr) (.Vint I32.one) type_int32s m =
                      some v₂
                  rw [SimplExprproof.comp_env_preserved prog tprog TRANSL,
                    hloadTy]
                  exact hincr)
          | Decr =>
              exact .eval_Ebinop .Osub loadExpr
                (.Econst_int I32.one type_int32s)
                (incrdecr_type (Csyntax.typeof l))
                v₁ (.Vint I32.one) v₂ hloadEval (.eval_Econst_int ..) (by
                  change sem_sub (tge tprog).genv_cenv v₁
                    (Clight.typeof loadExpr) (.Vint I32.one) type_int32s m =
                      some v₂
                  rw [SimplExprproof.comp_env_preserved prog tprog TRANSL,
                    hloadTy]
                  exact hincr)
        let afterLoad : Clight.state :=
          .State tf .Sskip
            (SimplExprproof.Kseqlist ([assignStatement] ++ tail) tk)
            e le' m
        let target₂ : Clight.state :=
          .State tf .Sskip (SimplExprproof.Kseqlist tail tk) e le' m'
        have hloadSteps' : Smallstep.Star Clight.step1 (tge tprog)
            (.State tf .Sskip
              (SimplExprproof.Kseqlist
                ((loadStatements ++ [assignStatement]) ++ tail) tk)
              e le m) t₁ afterLoad := by
          simpa [afterLoad, SimplExprproof.Kseqlist_app,
            List.append_assoc] using
            hloadSteps
        have hskip : Clight.step1 (tge tprog) afterLoad E0
            (.State tf assignStatement (SimplExprproof.Kseqlist tail tk)
              e le' m) := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_seq tf assignStatement
            (SimplExprproof.Kseqlist tail tk) e le' m
        have hassignStep : Clight.step1 (tge tprog)
            (.State tf assignStatement (SimplExprproof.Kseqlist tail tk)
              e le' m) t₂ target₂ := by
          exact SimplExprproof.step_make_assign prog tprog TRANSL hassign
            hlEval' hincrEval (by
              have hrhsType : Clight.typeof
                  (transl_incrdecr id loadExpr (Csyntax.typeof l)) =
                  incrdecr_type (Csyntax.typeof l) := by
                cases id <;> rfl
              rw [hrhsType]
              exact hcast)
            hlType.symm
        have htailPlus : Smallstep.Plus Clight.step1 (tge tprog)
            afterLoad t₂ target₂ :=
          Smallstep.plus_two Clight.step1 hskip hassignStep (by simp)
        have hfullPlus : Smallstep.Plus Clight.step1 (tge tprog)
            (.State tf .Sskip
              (SimplExprproof.Kseqlist
                (([] ++ loadStatements ++ [assignStatement]) ++ tail) tk)
              e le m) (t₁ ** t₂) target₂ := by
          simpa [assignStatement, SimplExprproof.Kseqlist_app,
            List.append_assoc] using
            (Smallstep.star_plus_trans Clight.step1 hloadSteps' htailPlus rfl)
        refine ⟨target₂, Or.inl hfullPlus, ?_⟩
        have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le' m' dst
            (C (.Eval v₁ (Csyntax.typeof l))) ([] ++ tail) a tmps := by
          apply hplug
          · exact .tr_val_effect le' v₁ (Csyntax.typeof l) innerA
              innerTmps
          · intro temp htemp
            exact hagree temp (by
              intro hload
              exact htemp (hsubLoad hload))
          · rfl
        simpa [target₂] using
          (SimplExprproof.match_states.match_exprstates
            f (C (.Eval v₁ (Csyntax.typeof l))) k e m' tf ([] ++ tail)
            tk le' dst a tmps cu hlink hfun hnewTop hcont)
      | tr_postincr_val le innerDst id l ty lStatements lExpr lTmps
          translatedBf temp translatedTy innerTmps hlTr hsubL htemp
          htempFresh htranslatedTy hbitfield =>
        obtain ⟨hlNil, hlType, hlEval⟩ :=
          SimplExprproof.tr_simple_lvalue prog tprog TRANSL cu hl hlTr
        subst lStatements
        subst translatedTy
        have hbf : translatedBf = bf :=
          SimplExprproof.is_bitfield_access_sound prog tprog TRANSL cu hlink
            hlEval hbitfield
        subst translatedBf
        let le' : Clight.temp_env := PTree.set temp v₁ le
        have hlTr' : tr_expr cu.prog_comp_env le' .For_val l [] lExpr
            lTmps :=
          SimplExprspec.tr_expr_invariant cu.prog_comp_env hlTr le' (by
            intro x hx
            exact PTree.gso x temp v₁ le (by
              intro heq
              subst x
              exact htempFresh hx))
        obtain ⟨_, _, hlEval'⟩ :=
          SimplExprproof.tr_simple_lvalue prog tprog TRANSL cu hl hlTr'
        have hincrEval : Clight.eval_expr (tge tprog) e le' m
            (transl_incrdecr id (.Etempvar temp (Csyntax.typeof l))
              (Csyntax.typeof l)) v₂ := by
          cases id with
          | Incr =>
              exact .eval_Ebinop .Oadd
                (.Etempvar temp (Csyntax.typeof l))
                (.Econst_int I32.one type_int32s)
                (incrdecr_type (Csyntax.typeof l))
                v₁ (.Vint I32.one) v₂
                (.eval_Etempvar temp (Csyntax.typeof l) v₁
                  (PTree.gss temp v₁ le))
                (.eval_Econst_int ..) (by
                  change sem_add (tge tprog).genv_cenv v₁
                    (Csyntax.typeof l) (.Vint I32.one) type_int32s m = some v₂
                  rw [SimplExprproof.comp_env_preserved prog tprog TRANSL]
                  exact hincr)
          | Decr =>
              exact .eval_Ebinop .Osub
                (.Etempvar temp (Csyntax.typeof l))
                (.Econst_int I32.one type_int32s)
                (incrdecr_type (Csyntax.typeof l))
                v₁ (.Vint I32.one) v₂
                (.eval_Etempvar temp (Csyntax.typeof l) v₁
                  (PTree.gss temp v₁ le))
                (.eval_Econst_int ..) (by
                  change sem_sub (tge tprog).genv_cenv v₁
                    (Csyntax.typeof l) (.Vint I32.one) type_int32s m = some v₂
                  rw [SimplExprproof.comp_env_preserved prog tprog TRANSL]
                  exact hincr)
        let assignStatement : Clight.statement :=
          make_assign bf lExpr
            (transl_incrdecr id (.Etempvar temp (Csyntax.typeof l))
              (Csyntax.typeof l))
        let rest : List Clight.statement :=
          SimplExprspec.final innerDst
            (.Etempvar temp (Csyntax.typeof l))
        let target₂ : Clight.state :=
          .State tf .Sskip
            (SimplExprproof.Kseqlist (rest ++ tail) tk) e le' m'
        have hskip₁ : Clight.step1 (tge tprog)
            (.State tf .Sskip
              (.Kseq (make_set bf temp lExpr)
                (SimplExprproof.Kseqlist
                  ([assignStatement] ++ rest ++ tail) tk)) e le m) E0
            (.State tf (make_set bf temp lExpr)
              (SimplExprproof.Kseqlist
                ([assignStatement] ++ rest ++ tail) tk) e le m) := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_seq tf (make_set bf temp lExpr)
            (SimplExprproof.Kseqlist ([assignStatement] ++ rest ++ tail) tk)
            e le m
        have hset : Clight.step1 (tge tprog)
            (.State tf (make_set bf temp lExpr)
              (SimplExprproof.Kseqlist
                ([assignStatement] ++ rest ++ tail) tk) e le m) t₁
            (.State tf .Sskip
              (SimplExprproof.Kseqlist
                ([assignStatement] ++ rest ++ tail) tk) e le' m) :=
          SimplExprproof.step_make_set prog tprog TRANSL hderef hlEval
            hlType.symm
        have hskip₂ : Clight.step1 (tge tprog)
            (.State tf .Sskip
              (SimplExprproof.Kseqlist
                ([assignStatement] ++ rest ++ tail) tk) e le' m) E0
            (.State tf assignStatement
              (SimplExprproof.Kseqlist (rest ++ tail) tk) e le' m) := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_seq tf assignStatement
            (SimplExprproof.Kseqlist (rest ++ tail) tk) e le' m
        have hassignStep : Clight.step1 (tge tprog)
            (.State tf assignStatement
              (SimplExprproof.Kseqlist (rest ++ tail) tk) e le' m) t₂
            target₂ :=
          SimplExprproof.step_make_assign prog tprog TRANSL hassign hlEval'
            hincrEval (by
              have hrhsType : Clight.typeof
                  (transl_incrdecr id
                    (.Etempvar temp (Csyntax.typeof l))
                    (Csyntax.typeof l)) =
                  incrdecr_type (Csyntax.typeof l) := by
                cases id <;> rfl
              rw [hrhsType]
              exact hcast)
            hlType.symm
        have hsteps : Smallstep.Plus Clight.step1 (tge tprog)
            (.State tf .Sskip
              (.Kseq (make_set bf temp lExpr)
                (SimplExprproof.Kseqlist
                  ([assignStatement] ++ rest ++ tail) tk)) e le m)
            (t₁ ** t₂) target₂ :=
          Smallstep.plus_four Clight.step1 hskip₁ hset hskip₂
            hassignStep (by simp)
        have hfullPlus : Smallstep.Plus Clight.step1 (tge tprog)
            (.State tf .Sskip
              (SimplExprproof.Kseqlist
                (([] ++ [make_set bf temp lExpr, assignStatement] ++ rest) ++
                  tail) tk) e le m)
            (t₁ ** t₂) target₂ := by
          simpa [assignStatement, rest, SimplExprproof.Kseqlist,
            SimplExprproof.Kseqlist_app, List.append_assoc] using hsteps
        refine ⟨target₂, Or.inl hfullPlus, ?_⟩
        have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le' m' dst
            (C (.Eval v₁ (Csyntax.typeof l))) (rest ++ tail) a tmps := by
          apply hplug
          · apply SimplExprproof.tr_val_gen
            · simp [Clight.typeof]
            · intro ge' e' le'' m'' hagree'
              exact .eval_Etempvar temp (Csyntax.typeof l) v₁ (by
                rw [hagree' temp htemp]
                exact PTree.gss temp v₁ le)
          · intro x hx
            exact PTree.gso x temp v₁ le (by
              intro heq
              subst x
              exact hx htemp)
          · rfl
        simpa [target₂, le', SimplExprproof.Kseqlist_app] using
          (SimplExprproof.match_states.match_exprstates
            f (C (.Eval v₁ (Csyntax.typeof l))) k e m' tf
            (rest ++ tail) tk le' dst a tmps cu hlink hfun hnewTop hcont)

private theorem simulate_step_postincr_stuck
    (f : Csyntax.function) (C : Csyntax.expr → Csyntax.expr)
    (id : incr_or_decr) (l : Csyntax.expr) (ty : Ctypes.type)
    (k : Csem.cont) (e : Csem.env) (m : Mem) (block : Block)
    (ofs : Ptrofs) (bf : bitfield) (v₁ : Val) (trace : Trace)
    (hctx : Cstrategy.leftcontext .RV .RV C)
    (hl : Cstrategy.eval_simple_lvalue (ge prog) e m l block ofs bf)
    (hderef : Csem.deref_loc (ge prog) ty m block ofs bf trace v₁)
    (hstuck : match sem_incrdecr (ge prog).genv_cenv id v₁ ty m with
      | none => True
      | some v₂ => match sem_cast v₂ (incrdecr_type ty) ty m with
        | none => True
        | some v₃ => ∀ t₂ m' v',
          ¬ Csem.assign_loc (ge prog) (Csyntax.typeof l) m block ofs bf
            v₃ t₂ m' v')
    (htype : ty = Csyntax.typeof l)
    {target₁ : Clight.state}
    (hmatch : SimplExprproof.match_states prog tprog
      (.ExprState f (C (.Epostincr id l ty)) k e m) target₁) :
    simulation_result prog tprog
      (.ExprState f (C (.Epostincr id l ty)) k e m) trace
      .Stuckstate target₁ := by
  subst ty
  cases hmatch with
  | match_exprstates f source sourceK e m tf sl tk le dst a tmps cu
      hlink hfun htop hcont =>
    obtain ⟨innerDst, head, tail, innerA, innerTmps, hinner,
      hsl, hsub, hplug⟩ :=
        SimplExprproof.tr_top_leftcontext cu tprog htop rfl hctx
    subst sl
    cases hinner with
    | tr_top_base innerDst redex head innerA innerTmps htr =>
      cases htr with
      | tr_postincr_effects le id l ty translatedTy lStatements lExpr
          lTmps loadStatements loadExpr loadTmps translatedBf innerA
          innerTmps hlTr hloadTr htranslatedTy hsubL hsubLoad hdisj
          hbitfield =>
        obtain ⟨hlNil, hlType, hlEval⟩ :=
          SimplExprproof.tr_simple_lvalue prog tprog TRANSL cu hl hlTr
        subst lStatements
        subst translatedTy
        let assignStatement : Clight.statement :=
          make_assign translatedBf lExpr
            (transl_incrdecr id loadExpr (Csyntax.typeof l))
        obtain ⟨le', hloadSteps, hloadEval, hloadType, hagree⟩ :=
          SimplExprproof.step_tr_rvalof prog tprog TRANSL cu hlink
            (f := tf)
            (k := SimplExprproof.Kseqlist ([assignStatement] ++ tail) tk)
            hderef hlEval hloadTr hlType.symm
        let target₂ : Clight.state :=
          .State tf .Sskip
            (SimplExprproof.Kseqlist ([assignStatement] ++ tail) tk)
            e le' m
        have hstar : Smallstep.Star Clight.step1 (tge tprog)
            (.State tf .Sskip
              (SimplExprproof.Kseqlist
                ((loadStatements ++ [assignStatement]) ++ tail) tk)
              e le m) trace target₂ := by
          simpa [target₂, SimplExprproof.Kseqlist_app,
            List.append_assoc] using
            hloadSteps
        have hdecrease : SimplExprproof.measure (.Stuckstate) <
            SimplExprproof.measure
              (.ExprState f
                (C (.Epostincr id l (Csyntax.typeof l))) k e m) := by
          simp [SimplExprproof.measure]
        have hstar' : Smallstep.Star Clight.step1 (tge tprog)
            (.State tf .Sskip
              (SimplExprproof.Kseqlist
                (([] ++ loadStatements ++ [assignStatement]) ++ tail) tk)
              e le m) trace target₂ := by
          simpa [assignStatement, SimplExprproof.Kseqlist_app,
            List.append_assoc] using hstar
        exact ⟨target₂, Or.inr ⟨hstar', hdecrease⟩,
          .match_stuckstate target₂⟩
      | tr_postincr_val le innerDst id l ty lStatements lExpr lTmps
          translatedBf temp translatedTy innerTmps hlTr hsubL htemp
          htempFresh htranslatedTy hbitfield =>
        obtain ⟨hlNil, hlType, hlEval⟩ :=
          SimplExprproof.tr_simple_lvalue prog tprog TRANSL cu hl hlTr
        subst lStatements
        subst translatedTy
        have hbf : translatedBf = bf :=
          SimplExprproof.is_bitfield_access_sound prog tprog TRANSL cu hlink
            hlEval hbitfield
        subst translatedBf
        let le' : Clight.temp_env := PTree.set temp v₁ le
        let assignStatement : Clight.statement :=
          make_assign bf lExpr
            (transl_incrdecr id (.Etempvar temp (Csyntax.typeof l))
              (Csyntax.typeof l))
        let rest : List Clight.statement :=
          [assignStatement] ++
            SimplExprspec.final innerDst
              (.Etempvar temp (Csyntax.typeof l))
        let target₂ : Clight.state :=
          .State tf .Sskip
            (SimplExprproof.Kseqlist (rest ++ tail) tk) e le' m
        have hskip : Clight.step1 (tge tprog)
            (.State tf .Sskip
              (.Kseq (make_set bf temp lExpr)
                (SimplExprproof.Kseqlist (rest ++ tail) tk)) e le m) E0
            (.State tf (make_set bf temp lExpr)
              (SimplExprproof.Kseqlist (rest ++ tail) tk) e le m) := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_seq tf (make_set bf temp lExpr)
            (SimplExprproof.Kseqlist (rest ++ tail) tk) e le m
        have hset : Clight.step1 (tge tprog)
            (.State tf (make_set bf temp lExpr)
              (SimplExprproof.Kseqlist (rest ++ tail) tk) e le m) trace
            target₂ :=
          SimplExprproof.step_make_set prog tprog TRANSL hderef hlEval
            hlType.symm
        have hsteps : Smallstep.Plus Clight.step1 (tge tprog)
            (.State tf .Sskip
              (.Kseq (make_set bf temp lExpr)
                (SimplExprproof.Kseqlist (rest ++ tail) tk)) e le m)
            trace target₂ :=
          Smallstep.plus_two Clight.step1 hskip hset (by simp)
        have hfullPlus : Smallstep.Plus Clight.step1 (tge tprog)
            (.State tf .Sskip
              (SimplExprproof.Kseqlist
                (([] ++ [make_set bf temp lExpr, assignStatement] ++
                  SimplExprspec.final innerDst
                    (.Etempvar temp (Csyntax.typeof l))) ++ tail) tk)
              e le m) trace target₂ := by
          simpa [assignStatement, rest, SimplExprproof.Kseqlist,
            SimplExprproof.Kseqlist_app, List.append_assoc] using hsteps
        exact ⟨target₂, Or.inl hfullPlus,
          .match_stuckstate target₂⟩

theorem estep_simulation
    {source₁ : Csem.state} {trace : Trace}
    {source₂ : Csem.state}
    (hstep : Cstrategy.estep (ge prog) source₁ trace source₂)
    {target₁ : Clight.state}
    (hmatch : SimplExprproof.match_states prog tprog source₁ target₁) :
    simulation_result prog tprog source₁ trace source₂ target₁ := by
  cases hstep
  case step_expr f r k e m v ty heval hnotval htype =>
    cases r <;> try simp at hnotval
    all_goals
      exact simulate_step_expr prog tprog TRANSL _ _ _ _ _ _ _ heval
        True.intro htype hmatch
  case step_rvalof_volatile _ f C l ty k e m block ofs bf v hctx
      heval htype hvolatile hderef =>
    subst ty
    cases hmatch with
    | match_exprstates f source sourceK e m tf sl tk le dst a tmps cu
        hlink hfun htop hcont =>
      obtain ⟨innerDst, head, tail, innerA, innerTmps, hinner,
        hsl, hsub, hplug⟩ :=
          SimplExprproof.tr_top_leftcontext cu tprog htop rfl hctx
      subst sl
      cases hinner with
      | tr_top_base innerDst redex head innerA innerTmps htr =>
        cases htr with
        | tr_valof le innerDst l resultTy allTmps lStatements lExpr lTmps
            loadStatements loadExpr loadTmps hl hload hdisj hsubL hsubLoad =>
          cases hload with
          | tr_rvalof_nonvol loadTy loadExpr loadTmps hnonvol =>
            simp_all
          | tr_rvalof_vol loadTy loadExpr temp translatedBf loadTmps
              hvol htemp hbitfield =>
            obtain ⟨hLNil, hLType, hLEval⟩ :=
              SimplExprproof.tr_simple_lvalue prog tprog TRANSL cu heval hl
            cases hLNil
            have hbf : translatedBf = bf :=
              SimplExprproof.is_bitfield_access_sound prog tprog TRANSL cu
                hlink hLEval hbitfield
            subst translatedBf
            let le' : Clight.temp_env := PTree.set temp v le
            let rest : List Clight.statement :=
              SimplExprspec.final innerDst (.Etempvar temp (Csyntax.typeof l))
            let target₂ : Clight.state :=
              .State tf .Sskip
                (SimplExprproof.Kseqlist (rest ++ tail) tk) e le' m
            have hskip : Clight.step1 (tge tprog)
                (.State tf .Sskip
                  (.Kseq (make_set bf temp lExpr)
                    (SimplExprproof.Kseqlist (rest ++ tail) tk)) e le m)
                E0
                (.State tf (make_set bf temp lExpr)
                  (SimplExprproof.Kseqlist (rest ++ tail) tk) e le m) := by
              change Clight.step (tge tprog)
                (Clight.function_entry1 (tge tprog)) _ E0 _
              exact .step_skip_seq tf (make_set bf temp lExpr)
                (SimplExprproof.Kseqlist (rest ++ tail) tk) e le m
            have hset : Clight.step1 (tge tprog)
                (.State tf (make_set bf temp lExpr)
                  (SimplExprproof.Kseqlist (rest ++ tail) tk) e le m)
                trace target₂ :=
              SimplExprproof.step_make_set prog tprog TRANSL hderef hLEval
                hLType.symm
            refine ⟨target₂,
              Or.inl (Smallstep.plus_two Clight.step1 hskip hset (by simp)), ?_⟩
            have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le' m
                dst (C (.Eval v (Csyntax.typeof l))) (rest ++ tail) a tmps := by
              apply hplug
              · apply SimplExprproof.tr_val_gen
                · simp [Clight.typeof]
                · intro ge' e' le'' m' hagree
                  exact .eval_Etempvar temp (Csyntax.typeof l) v (by
                    rw [hagree temp (hsubLoad htemp)]
                    exact PTree.gss temp v le)
              · intro id hid
                exact PTree.gso id temp v le (by
                  intro heq
                  subst id
                  exact hid (hsubLoad htemp))
              · rfl
            simpa [target₂, rest, SimplExprproof.Kseqlist_app] using
              (SimplExprproof.match_states.match_exprstates
                f (C (.Eval v (Csyntax.typeof l))) k e m tf
                (rest ++ tail) tk le' dst a tmps cu hlink hfun hnewTop
                hcont)
  case step_seqand_true f C r₁ r₂ ty k e m v hctx heval hbool =>
    cases hmatch with
    | match_exprstates f source sourceK e m tf sl tk le dst a tmps cu
        hlink hfun htop hcont =>
      obtain ⟨innerDst, head, tail, innerA, innerTmps, hinner,
        hsl, hsub, hplug⟩ :=
          SimplExprproof.tr_top_leftcontext cu tprog htop rfl hctx
      subst sl
      cases hinner with
      | tr_top_base innerDst redex head innerA innerTmps htr =>
        cases htr with
        | tr_seqand_val le r₁ r₂ ty firstStatements firstExpr firstTmps
            temp secondStatements secondExpr secondTmps innerTmps hfirst
            hsecond hdisj hsubFirst hsubSecond htemp =>
          obtain ⟨hfirstNil, hfirstType, hfirstEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu heval hfirst
          cases hfirstNil
          let branch : Clight.statement := makeseq secondStatements
          let other : Clight.statement :=
            .Sset temp (.Econst_int I32.zero ty)
          let target₂ : Clight.state :=
            .State tf .Sskip
              (SimplExprproof.Kseqlist secondStatements
                (SimplExprproof.Kseqlist tail tk)) e le m
          have hskip : Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (makeif firstExpr branch other)
                  (SimplExprproof.Kseqlist tail tk)) e le m) E0
              (.State tf (makeif firstExpr branch other)
                (SimplExprproof.Kseqlist tail tk) e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf (makeif firstExpr branch other)
              (SimplExprproof.Kseqlist tail tk) e le m
          have hmake : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf (makeif firstExpr branch other)
                (SimplExprproof.Kseqlist tail tk) e le m) E0
              (.State tf branch (SimplExprproof.Kseqlist tail tk) e le m) :=
            SimplExprproof.step_makeif tprog hfirstEval
              (by simpa [← hfirstType] using hbool)
          have hpush := SimplExprproof.push_seq tprog tf secondStatements
            (SimplExprproof.Kseqlist tail tk) e le m
          have htailSteps : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf (makeif firstExpr branch other)
                (SimplExprproof.Kseqlist tail tk) e le m) E0 target₂ :=
            Smallstep.star_trans (t := E0) Clight.step1 hmake hpush (by simp)
          refine ⟨target₂, Or.inl (.left hskip htailSteps (by simp)), ?_⟩
          have hsecond' : tr_expr cu.prog_comp_env le
              (.For_set (.SDbase type_bool ty temp)) r₂ secondStatements
              secondExpr innerTmps :=
            SimplExprspec.tr_expr_monotone cu.prog_comp_env hsecond hsubSecond
          have hnewInner : tr_expr cu.prog_comp_env le .For_val
              (.Eparen r₂ type_bool ty) secondStatements
              (.Etempvar temp ty) innerTmps :=
            .tr_paren_val le r₂ type_bool ty secondStatements secondExpr
              temp innerTmps hsecond' htemp
          have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le m dst
              (C (.Eparen r₂ type_bool ty)) (secondStatements ++ tail)
              a tmps := hplug hnewInner (fun _ _ => rfl) rfl
          simpa [target₂, SimplExprproof.Kseqlist_app] using
            (SimplExprproof.match_states.match_exprstates
              f (C (.Eparen r₂ type_bool ty)) k e m tf
              (secondStatements ++ tail) tk le dst a tmps cu hlink hfun
              hnewTop hcont)
        | tr_seqand_effects le r₁ r₂ ty firstStatements firstExpr
            firstTmps secondStatements secondExpr secondTmps innerA innerTmps
            hfirst hsecond hdisj hsubFirst hsubSecond =>
          obtain ⟨hfirstNil, hfirstType, hfirstEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu heval hfirst
          cases hfirstNil
          let branch : Clight.statement := makeseq secondStatements
          let target₂ : Clight.state :=
            .State tf .Sskip
              (SimplExprproof.Kseqlist secondStatements
                (SimplExprproof.Kseqlist tail tk)) e le m
          have hskip : Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (makeif firstExpr branch .Sskip)
                  (SimplExprproof.Kseqlist tail tk)) e le m) E0
              (.State tf (makeif firstExpr branch .Sskip)
                (SimplExprproof.Kseqlist tail tk) e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf (makeif firstExpr branch .Sskip)
              (SimplExprproof.Kseqlist tail tk) e le m
          have hmake : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf (makeif firstExpr branch .Sskip)
                (SimplExprproof.Kseqlist tail tk) e le m) E0
              (.State tf branch (SimplExprproof.Kseqlist tail tk) e le m) :=
            SimplExprproof.step_makeif tprog hfirstEval
              (by simpa [← hfirstType] using hbool)
          have hpush := SimplExprproof.push_seq tprog tf secondStatements
            (SimplExprproof.Kseqlist tail tk) e le m
          have htailSteps : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf (makeif firstExpr branch .Sskip)
                (SimplExprproof.Kseqlist tail tk) e le m) E0 target₂ :=
            Smallstep.star_trans (t := E0) Clight.step1 hmake hpush (by simp)
          refine ⟨target₂, Or.inl (.left hskip htailSteps (by simp)), ?_⟩
          have hsecond' : tr_expr cu.prog_comp_env le .For_effects r₂
              secondStatements secondExpr innerTmps :=
            SimplExprspec.tr_expr_monotone cu.prog_comp_env hsecond hsubSecond
          have hnewInner : tr_expr cu.prog_comp_env le .For_effects
              (.Eparen r₂ type_bool ty) secondStatements innerA
              innerTmps :=
            .tr_paren_effects le r₂ type_bool ty secondStatements secondExpr
              innerTmps innerA hsecond'
          have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le m dst
              (C (.Eparen r₂ type_bool ty)) (secondStatements ++ tail)
              a tmps := hplug hnewInner (fun _ _ => rfl) rfl
          simpa [target₂, SimplExprproof.Kseqlist_app] using
            (SimplExprproof.match_states.match_exprstates
              f (C (.Eparen r₂ type_bool ty)) k e m tf
              (secondStatements ++ tail) tk le dst a tmps cu hlink hfun
              hnewTop hcont)
        | tr_seqand_set le sd r₁ r₂ ty firstStatements firstExpr
            firstTmps temp secondStatements secondExpr secondTmps innerA
            innerTmps hfirst hsecond hdisj hsubFirst hsubSecond htemp =>
          obtain ⟨hfirstNil, hfirstType, hfirstEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu heval hfirst
          cases hfirstNil
          let branch : Clight.statement := makeseq secondStatements
          let other : Clight.statement :=
            makeseq (do_set sd (.Econst_int I32.zero ty))
          let target₂ : Clight.state :=
            .State tf .Sskip
              (SimplExprproof.Kseqlist secondStatements
                (SimplExprproof.Kseqlist tail tk)) e le m
          have hskip : Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (makeif firstExpr branch other)
                  (SimplExprproof.Kseqlist tail tk)) e le m) E0
              (.State tf (makeif firstExpr branch other)
                (SimplExprproof.Kseqlist tail tk) e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf (makeif firstExpr branch other)
              (SimplExprproof.Kseqlist tail tk) e le m
          have hmake : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf (makeif firstExpr branch other)
                (SimplExprproof.Kseqlist tail tk) e le m) E0
              (.State tf branch (SimplExprproof.Kseqlist tail tk) e le m) :=
            SimplExprproof.step_makeif tprog hfirstEval
              (by simpa [← hfirstType] using hbool)
          have hpush := SimplExprproof.push_seq tprog tf secondStatements
            (SimplExprproof.Kseqlist tail tk) e le m
          have htailSteps : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf (makeif firstExpr branch other)
                (SimplExprproof.Kseqlist tail tk) e le m) E0 target₂ :=
            Smallstep.star_trans (t := E0) Clight.step1 hmake hpush (by simp)
          refine ⟨target₂, Or.inl (.left hskip htailSteps (by simp)), ?_⟩
          have hsecond' : tr_expr cu.prog_comp_env le
              (.For_set (.SDcons type_bool ty temp sd)) r₂
              secondStatements secondExpr innerTmps :=
            SimplExprspec.tr_expr_monotone cu.prog_comp_env hsecond hsubSecond
          have hnewInner : tr_expr cu.prog_comp_env le (.For_set sd)
              (.Eparen r₂ type_bool ty) secondStatements innerA
              innerTmps :=
            .tr_paren_set le temp sd r₂ type_bool ty secondStatements
              secondExpr innerTmps innerA hsecond' htemp
          have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le m dst
              (C (.Eparen r₂ type_bool ty)) (secondStatements ++ tail)
              a tmps := hplug hnewInner (fun _ _ => rfl) rfl
          simpa [target₂, SimplExprproof.Kseqlist_app] using
            (SimplExprproof.match_states.match_exprstates
              f (C (.Eparen r₂ type_bool ty)) k e m tf
              (secondStatements ++ tail) tk le dst a tmps cu hlink hfun
              hnewTop hcont)
  case step_seqand_false f C r₁ r₂ ty k e m v hctx heval hbool =>
    cases hmatch with
    | match_exprstates f source sourceK e m tf sl tk le dst a tmps cu
        hlink hfun htop hcont =>
      obtain ⟨innerDst, head, tail, innerA, innerTmps, hinner,
        hsl, hsub, hplug⟩ :=
          SimplExprproof.tr_top_leftcontext cu tprog htop rfl hctx
      subst sl
      cases hinner with
      | tr_top_base innerDst redex head innerA innerTmps htr =>
        cases htr with
        | tr_seqand_val le r₁ r₂ ty firstStatements firstExpr firstTmps
            temp secondStatements secondExpr secondTmps innerTmps hfirst
            hsecond hdisj hsubFirst hsubSecond htemp =>
          obtain ⟨hfirstNil, hfirstType, hfirstEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu heval hfirst
          cases hfirstNil
          let constant : Clight.expr := .Econst_int I32.zero ty
          let setter : Clight.statement := .Sset temp constant
          let target₂ : Clight.state :=
            .State tf .Sskip (SimplExprproof.Kseqlist tail tk) e
              (PTree.set temp (.Vint I32.zero) le) m
          have hskip : Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (makeif firstExpr (makeseq secondStatements) setter)
                  (SimplExprproof.Kseqlist tail tk)) e le m) E0
              (.State tf
                (makeif firstExpr (makeseq secondStatements) setter)
                (SimplExprproof.Kseqlist tail tk) e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf
              (makeif firstExpr (makeseq secondStatements) setter)
              (SimplExprproof.Kseqlist tail tk) e le m
          have hmake : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf
                (makeif firstExpr (makeseq secondStatements) setter)
                (SimplExprproof.Kseqlist tail tk) e le m) E0
              (.State tf setter (SimplExprproof.Kseqlist tail tk) e le m) :=
            SimplExprproof.step_makeif tprog hfirstEval
              (by simpa [← hfirstType] using hbool)
          have hset : Clight.step1 (tge tprog)
              (.State tf setter (SimplExprproof.Kseqlist tail tk) e le m)
              E0 target₂ := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_set tf temp constant
              (SimplExprproof.Kseqlist tail tk) e le m (.Vint I32.zero)
              (.eval_Econst_int I32.zero ty)
          have htailSteps : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf
                (makeif firstExpr (makeseq secondStatements) setter)
                (SimplExprproof.Kseqlist tail tk) e le m) E0 target₂ :=
            Smallstep.star_right Clight.step1 hmake hset (by simp)
          refine ⟨target₂, Or.inl (.left hskip htailSteps (by simp)), ?_⟩
          let le' : Clight.temp_env := PTree.set temp (.Vint I32.zero) le
          have hnewInner : tr_expr cu.prog_comp_env le' .For_val
              (.Eval (.Vint I32.zero) ty) [] (.Etempvar temp ty)
              innerTmps := by
            apply SimplExprproof.tr_val_gen
            · simp [Clight.typeof]
            · intro ge' e' le'' m' hagree
              exact .eval_Etempvar temp ty (.Vint I32.zero) (by
                rw [hagree temp htemp]
                exact PTree.gss temp (.Vint I32.zero) le)
          have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le' m dst
              (C (.Eval (.Vint I32.zero) ty)) ([] ++ tail) a tmps := by
            apply hplug hnewInner
            · intro id hid
              exact PTree.gso id temp (.Vint I32.zero) le (by
                intro heq
                subst id
                exact hid htemp)
            · rfl
          simpa [target₂, le'] using
            (SimplExprproof.match_states.match_exprstates
              f (C (.Eval (.Vint I32.zero) ty)) k e m tf ([] ++ tail) tk
              le' dst a tmps cu hlink hfun hnewTop hcont)
        | tr_seqand_effects le r₁ r₂ ty firstStatements firstExpr
            firstTmps secondStatements secondExpr secondTmps innerA innerTmps
            hfirst hsecond hdisj hsubFirst hsubSecond =>
          obtain ⟨hfirstNil, hfirstType, hfirstEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu heval hfirst
          cases hfirstNil
          let target₂ : Clight.state :=
            .State tf .Sskip (SimplExprproof.Kseqlist tail tk) e le m
          have hskip : Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (makeif firstExpr (makeseq secondStatements) .Sskip)
                  (SimplExprproof.Kseqlist tail tk)) e le m) E0
              (.State tf
                (makeif firstExpr (makeseq secondStatements) .Sskip)
                (SimplExprproof.Kseqlist tail tk) e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf
              (makeif firstExpr (makeseq secondStatements) .Sskip)
              (SimplExprproof.Kseqlist tail tk) e le m
          have hmake : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf
                (makeif firstExpr (makeseq secondStatements) .Sskip)
                (SimplExprproof.Kseqlist tail tk) e le m) E0 target₂ := by
            dsimp [target₂]
            have hm := SimplExprproof.step_makeif tprog (f := tf)
                (s₁ := makeseq secondStatements) (s₂ := .Sskip)
                (k := SimplExprproof.Kseqlist tail tk) hfirstEval
                (by simpa [← hfirstType] using hbool)
            rw [if_neg (by decide : false ≠ true)] at hm
            exact hm
          refine ⟨target₂, Or.inl (.left hskip hmake (by simp)), ?_⟩
          have hnewInner : tr_expr cu.prog_comp_env le .For_effects
              (.Eval (.Vint I32.zero) ty) [] innerA innerTmps :=
            .tr_val_effect le (.Vint I32.zero) ty innerA innerTmps
          have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le m dst
              (C (.Eval (.Vint I32.zero) ty)) ([] ++ tail) a tmps :=
            hplug hnewInner (fun _ _ => rfl) rfl
          simpa [target₂] using
            (SimplExprproof.match_states.match_exprstates
              f (C (.Eval (.Vint I32.zero) ty)) k e m tf ([] ++ tail) tk
              le dst a tmps cu hlink hfun hnewTop hcont)
        | tr_seqand_set le sd r₁ r₂ ty firstStatements firstExpr
            firstTmps temp secondStatements secondExpr secondTmps innerA
            innerTmps hfirst hsecond hdisj hsubFirst hsubSecond htemp =>
          obtain ⟨hfirstNil, hfirstType, hfirstEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu heval hfirst
          cases hfirstNil
          let constant : Clight.expr := .Econst_int I32.zero ty
          let statements : List Clight.statement := do_set sd constant
          let branch : Clight.statement := makeseq statements
          let target₂ : Clight.state :=
            .State tf .Sskip
              (SimplExprproof.Kseqlist statements
                (SimplExprproof.Kseqlist tail tk)) e le m
          have hskip : Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (makeif firstExpr (makeseq secondStatements) branch)
                  (SimplExprproof.Kseqlist tail tk)) e le m) E0
              (.State tf
                (makeif firstExpr (makeseq secondStatements) branch)
                (SimplExprproof.Kseqlist tail tk) e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf
              (makeif firstExpr (makeseq secondStatements) branch)
              (SimplExprproof.Kseqlist tail tk) e le m
          have hmake : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf
                (makeif firstExpr (makeseq secondStatements) branch)
                (SimplExprproof.Kseqlist tail tk) e le m) E0
              (.State tf branch (SimplExprproof.Kseqlist tail tk) e le m) :=
            SimplExprproof.step_makeif tprog hfirstEval
              (by simpa [← hfirstType] using hbool)
          have hpush := SimplExprproof.push_seq tprog tf statements
            (SimplExprproof.Kseqlist tail tk) e le m
          have htailSteps : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf
                (makeif firstExpr (makeseq secondStatements) branch)
                (SimplExprproof.Kseqlist tail tk) e le m) E0 target₂ :=
            Smallstep.star_trans (t := E0) Clight.step1 hmake hpush (by simp)
          refine ⟨target₂, Or.inl (.left hskip htailSteps (by simp)), ?_⟩
          have hnewInner : tr_expr cu.prog_comp_env le (.For_set sd)
              (.Eval (.Vint I32.zero) ty) statements innerA innerTmps :=
            .tr_val_set le sd (.Vint I32.zero) ty constant innerA innerTmps
              (by simp [constant, Clight.typeof])
              (by intro ge' e' le' m' hagree
                  exact .eval_Econst_int I32.zero ty)
          have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le m dst
              (C (.Eval (.Vint I32.zero) ty)) (statements ++ tail) a tmps :=
            hplug hnewInner (fun _ _ => rfl) rfl
          simpa [target₂, SimplExprproof.Kseqlist_app] using
            (SimplExprproof.match_states.match_exprstates
              f (C (.Eval (.Vint I32.zero) ty)) k e m tf
              (statements ++ tail) tk le dst a tmps cu hlink hfun hnewTop
              hcont)
  case step_seqor_true f C r₁ r₂ ty k e m v hctx heval hbool =>
    cases hmatch with
    | match_exprstates f source sourceK e m tf sl tk le dst a tmps cu
        hlink hfun htop hcont =>
      obtain ⟨innerDst, head, tail, innerA, innerTmps, hinner,
        hsl, hsub, hplug⟩ :=
          SimplExprproof.tr_top_leftcontext cu tprog htop rfl hctx
      subst sl
      cases hinner with
      | tr_top_base innerDst redex head innerA innerTmps htr =>
        cases htr with
        | tr_seqor_val le r₁ r₂ ty firstStatements firstExpr firstTmps
            temp secondStatements secondExpr secondTmps innerTmps hfirst
            hsecond hdisj hsubFirst hsubSecond htemp =>
          obtain ⟨hfirstNil, hfirstType, hfirstEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu heval hfirst
          cases hfirstNil
          let constant : Clight.expr := .Econst_int I32.one ty
          let setter : Clight.statement := .Sset temp constant
          let target₂ : Clight.state :=
            .State tf .Sskip (SimplExprproof.Kseqlist tail tk) e
              (PTree.set temp (.Vint I32.one) le) m
          have hskip : Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (makeif firstExpr setter (makeseq secondStatements))
                  (SimplExprproof.Kseqlist tail tk)) e le m) E0
              (.State tf
                (makeif firstExpr setter (makeseq secondStatements))
                (SimplExprproof.Kseqlist tail tk) e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf
              (makeif firstExpr setter (makeseq secondStatements))
              (SimplExprproof.Kseqlist tail tk) e le m
          have hmake : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf
                (makeif firstExpr setter (makeseq secondStatements))
                (SimplExprproof.Kseqlist tail tk) e le m) E0
              (.State tf setter (SimplExprproof.Kseqlist tail tk) e le m) := by
            dsimp [setter]
            have hm := SimplExprproof.step_makeif tprog (f := tf)
                (s₁ := .Sset temp constant)
                (s₂ := makeseq secondStatements)
                (k := SimplExprproof.Kseqlist tail tk) hfirstEval
                (by simpa [← hfirstType] using hbool)
            rw [if_pos rfl] at hm
            exact hm
          have hset : Clight.step1 (tge tprog)
              (.State tf setter (SimplExprproof.Kseqlist tail tk) e le m)
              E0 target₂ := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_set tf temp constant
              (SimplExprproof.Kseqlist tail tk) e le m (.Vint I32.one)
              (.eval_Econst_int I32.one ty)
          have htailSteps : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf
                (makeif firstExpr setter (makeseq secondStatements))
                (SimplExprproof.Kseqlist tail tk) e le m) E0 target₂ :=
            Smallstep.star_right Clight.step1 hmake hset (by simp)
          refine ⟨target₂, Or.inl (.left hskip htailSteps (by simp)), ?_⟩
          let le' : Clight.temp_env := PTree.set temp (.Vint I32.one) le
          have hnewInner : tr_expr cu.prog_comp_env le' .For_val
              (.Eval (.Vint I32.one) ty) [] (.Etempvar temp ty)
              innerTmps := by
            apply SimplExprproof.tr_val_gen
            · simp [Clight.typeof]
            · intro ge' e' le'' m' hagree
              exact .eval_Etempvar temp ty (.Vint I32.one) (by
                rw [hagree temp htemp]
                exact PTree.gss temp (.Vint I32.one) le)
          have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le' m dst
              (C (.Eval (.Vint I32.one) ty)) ([] ++ tail) a tmps := by
            apply hplug hnewInner
            · intro id hid
              exact PTree.gso id temp (.Vint I32.one) le (by
                intro heq
                subst id
                exact hid htemp)
            · rfl
          simpa [target₂, le'] using
            (SimplExprproof.match_states.match_exprstates
              f (C (.Eval (.Vint I32.one) ty)) k e m tf ([] ++ tail) tk
              le' dst a tmps cu hlink hfun hnewTop hcont)
        | tr_seqor_effects le r₁ r₂ ty firstStatements firstExpr
            firstTmps secondStatements secondExpr secondTmps innerA innerTmps
            hfirst hsecond hdisj hsubFirst hsubSecond =>
          obtain ⟨hfirstNil, hfirstType, hfirstEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu heval hfirst
          cases hfirstNil
          let target₂ : Clight.state :=
            .State tf .Sskip (SimplExprproof.Kseqlist tail tk) e le m
          have hskip : Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (makeif firstExpr .Sskip (makeseq secondStatements))
                  (SimplExprproof.Kseqlist tail tk)) e le m) E0
              (.State tf
                (makeif firstExpr .Sskip (makeseq secondStatements))
                (SimplExprproof.Kseqlist tail tk) e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf
              (makeif firstExpr .Sskip (makeseq secondStatements))
              (SimplExprproof.Kseqlist tail tk) e le m
          have hmake : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf
                (makeif firstExpr .Sskip (makeseq secondStatements))
                (SimplExprproof.Kseqlist tail tk) e le m) E0 target₂ := by
            dsimp [target₂]
            have hm := SimplExprproof.step_makeif tprog (f := tf)
                (s₁ := .Sskip) (s₂ := makeseq secondStatements)
                (k := SimplExprproof.Kseqlist tail tk) hfirstEval
                (by simpa [← hfirstType] using hbool)
            rw [if_pos rfl] at hm
            exact hm
          refine ⟨target₂, Or.inl (.left hskip hmake (by simp)), ?_⟩
          have hnewInner : tr_expr cu.prog_comp_env le .For_effects
              (.Eval (.Vint I32.one) ty) [] innerA innerTmps :=
            .tr_val_effect le (.Vint I32.one) ty innerA innerTmps
          have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le m dst
              (C (.Eval (.Vint I32.one) ty)) ([] ++ tail) a tmps :=
            hplug hnewInner (fun _ _ => rfl) rfl
          simpa [target₂] using
            (SimplExprproof.match_states.match_exprstates
              f (C (.Eval (.Vint I32.one) ty)) k e m tf ([] ++ tail) tk
              le dst a tmps cu hlink hfun hnewTop hcont)
        | tr_seqor_set le sd r₁ r₂ ty firstStatements firstExpr
            firstTmps temp secondStatements secondExpr secondTmps innerA
            innerTmps hfirst hsecond hdisj hsubFirst hsubSecond htemp =>
          obtain ⟨hfirstNil, hfirstType, hfirstEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu heval hfirst
          cases hfirstNil
          let constant : Clight.expr := .Econst_int I32.one ty
          let statements : List Clight.statement := do_set sd constant
          let branch : Clight.statement := makeseq statements
          let target₂ : Clight.state :=
            .State tf .Sskip
              (SimplExprproof.Kseqlist statements
                (SimplExprproof.Kseqlist tail tk)) e le m
          have hskip : Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (makeif firstExpr branch (makeseq secondStatements))
                  (SimplExprproof.Kseqlist tail tk)) e le m) E0
              (.State tf
                (makeif firstExpr branch (makeseq secondStatements))
                (SimplExprproof.Kseqlist tail tk) e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf
              (makeif firstExpr branch (makeseq secondStatements))
              (SimplExprproof.Kseqlist tail tk) e le m
          have hmake : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf
                (makeif firstExpr branch (makeseq secondStatements))
                (SimplExprproof.Kseqlist tail tk) e le m) E0
              (.State tf branch (SimplExprproof.Kseqlist tail tk) e le m) := by
            dsimp [branch]
            have hm := SimplExprproof.step_makeif tprog (f := tf)
                (s₁ := makeseq statements)
                (s₂ := makeseq secondStatements)
                (k := SimplExprproof.Kseqlist tail tk) hfirstEval
                (by simpa [← hfirstType] using hbool)
            rw [if_pos rfl] at hm
            exact hm
          have hpush := SimplExprproof.push_seq tprog tf statements
            (SimplExprproof.Kseqlist tail tk) e le m
          have htailSteps : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf
                (makeif firstExpr branch (makeseq secondStatements))
                (SimplExprproof.Kseqlist tail tk) e le m) E0 target₂ :=
            Smallstep.star_trans (t := E0) Clight.step1 hmake hpush (by simp)
          refine ⟨target₂, Or.inl (.left hskip htailSteps (by simp)), ?_⟩
          have hnewInner : tr_expr cu.prog_comp_env le (.For_set sd)
              (.Eval (.Vint I32.one) ty) statements innerA innerTmps :=
            .tr_val_set le sd (.Vint I32.one) ty constant innerA innerTmps
              (by simp [constant, Clight.typeof])
              (by intro ge' e' le' m' hagree
                  exact .eval_Econst_int I32.one ty)
          have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le m dst
              (C (.Eval (.Vint I32.one) ty)) (statements ++ tail) a tmps :=
            hplug hnewInner (fun _ _ => rfl) rfl
          simpa [target₂, SimplExprproof.Kseqlist_app] using
            (SimplExprproof.match_states.match_exprstates
              f (C (.Eval (.Vint I32.one) ty)) k e m tf
              (statements ++ tail) tk le dst a tmps cu hlink hfun hnewTop
              hcont)
  case step_seqor_false f C r₁ r₂ ty k e m v hctx heval hbool =>
    cases hmatch with
    | match_exprstates f source sourceK e m tf sl tk le dst a tmps cu
        hlink hfun htop hcont =>
      obtain ⟨innerDst, head, tail, innerA, innerTmps, hinner,
        hsl, hsub, hplug⟩ :=
          SimplExprproof.tr_top_leftcontext cu tprog htop rfl hctx
      subst sl
      cases hinner with
      | tr_top_base innerDst redex head innerA innerTmps htr =>
        cases htr with
        | tr_seqor_val le r₁ r₂ ty firstStatements firstExpr firstTmps
            temp secondStatements secondExpr secondTmps innerTmps hfirst
            hsecond hdisj hsubFirst hsubSecond htemp =>
          obtain ⟨hfirstNil, hfirstType, hfirstEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu heval hfirst
          cases hfirstNil
          let branch : Clight.statement := makeseq secondStatements
          let other : Clight.statement :=
            .Sset temp (.Econst_int I32.one ty)
          let target₂ : Clight.state :=
            .State tf .Sskip
              (SimplExprproof.Kseqlist secondStatements
                (SimplExprproof.Kseqlist tail tk)) e le m
          have hskip : Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (makeif firstExpr other branch)
                  (SimplExprproof.Kseqlist tail tk)) e le m) E0
              (.State tf (makeif firstExpr other branch)
                (SimplExprproof.Kseqlist tail tk) e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf (makeif firstExpr other branch)
              (SimplExprproof.Kseqlist tail tk) e le m
          have hmake : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf (makeif firstExpr other branch)
                (SimplExprproof.Kseqlist tail tk) e le m) E0
              (.State tf branch (SimplExprproof.Kseqlist tail tk) e le m) :=
            SimplExprproof.step_makeif tprog hfirstEval
              (by simpa [← hfirstType] using hbool)
          have hpush := SimplExprproof.push_seq tprog tf secondStatements
            (SimplExprproof.Kseqlist tail tk) e le m
          have htailSteps : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf (makeif firstExpr other branch)
                (SimplExprproof.Kseqlist tail tk) e le m) E0 target₂ :=
            Smallstep.star_trans (t := E0) Clight.step1 hmake hpush (by simp)
          refine ⟨target₂, Or.inl (.left hskip htailSteps (by simp)), ?_⟩
          have hsecond' : tr_expr cu.prog_comp_env le
              (.For_set (.SDbase type_bool ty temp)) r₂ secondStatements
              secondExpr innerTmps :=
            SimplExprspec.tr_expr_monotone cu.prog_comp_env hsecond hsubSecond
          have hnewInner : tr_expr cu.prog_comp_env le .For_val
              (.Eparen r₂ type_bool ty) secondStatements
              (.Etempvar temp ty) innerTmps :=
            .tr_paren_val le r₂ type_bool ty secondStatements secondExpr
              temp innerTmps hsecond' htemp
          have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le m dst
              (C (.Eparen r₂ type_bool ty)) (secondStatements ++ tail)
              a tmps := hplug hnewInner (fun _ _ => rfl) rfl
          simpa [target₂, SimplExprproof.Kseqlist_app] using
            (SimplExprproof.match_states.match_exprstates
              f (C (.Eparen r₂ type_bool ty)) k e m tf
              (secondStatements ++ tail) tk le dst a tmps cu hlink hfun
              hnewTop hcont)
        | tr_seqor_effects le r₁ r₂ ty firstStatements firstExpr
            firstTmps secondStatements secondExpr secondTmps innerA innerTmps
            hfirst hsecond hdisj hsubFirst hsubSecond =>
          obtain ⟨hfirstNil, hfirstType, hfirstEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu heval hfirst
          cases hfirstNil
          let branch : Clight.statement := makeseq secondStatements
          let target₂ : Clight.state :=
            .State tf .Sskip
              (SimplExprproof.Kseqlist secondStatements
                (SimplExprproof.Kseqlist tail tk)) e le m
          have hskip : Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (makeif firstExpr .Sskip branch)
                  (SimplExprproof.Kseqlist tail tk)) e le m) E0
              (.State tf (makeif firstExpr .Sskip branch)
                (SimplExprproof.Kseqlist tail tk) e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf (makeif firstExpr .Sskip branch)
              (SimplExprproof.Kseqlist tail tk) e le m
          have hmake : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf (makeif firstExpr .Sskip branch)
                (SimplExprproof.Kseqlist tail tk) e le m) E0
              (.State tf branch (SimplExprproof.Kseqlist tail tk) e le m) :=
            SimplExprproof.step_makeif tprog hfirstEval
              (by simpa [← hfirstType] using hbool)
          have hpush := SimplExprproof.push_seq tprog tf secondStatements
            (SimplExprproof.Kseqlist tail tk) e le m
          have htailSteps : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf (makeif firstExpr .Sskip branch)
                (SimplExprproof.Kseqlist tail tk) e le m) E0 target₂ :=
            Smallstep.star_trans (t := E0) Clight.step1 hmake hpush (by simp)
          refine ⟨target₂, Or.inl (.left hskip htailSteps (by simp)), ?_⟩
          have hsecond' : tr_expr cu.prog_comp_env le .For_effects r₂
              secondStatements secondExpr innerTmps :=
            SimplExprspec.tr_expr_monotone cu.prog_comp_env hsecond hsubSecond
          have hnewInner : tr_expr cu.prog_comp_env le .For_effects
              (.Eparen r₂ type_bool ty) secondStatements innerA
              innerTmps :=
            .tr_paren_effects le r₂ type_bool ty secondStatements secondExpr
              innerTmps innerA hsecond'
          have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le m dst
              (C (.Eparen r₂ type_bool ty)) (secondStatements ++ tail)
              a tmps := hplug hnewInner (fun _ _ => rfl) rfl
          simpa [target₂, SimplExprproof.Kseqlist_app] using
            (SimplExprproof.match_states.match_exprstates
              f (C (.Eparen r₂ type_bool ty)) k e m tf
              (secondStatements ++ tail) tk le dst a tmps cu hlink hfun
              hnewTop hcont)
        | tr_seqor_set le sd r₁ r₂ ty firstStatements firstExpr
            firstTmps temp secondStatements secondExpr secondTmps innerA
            innerTmps hfirst hsecond hdisj hsubFirst hsubSecond htemp =>
          obtain ⟨hfirstNil, hfirstType, hfirstEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu heval hfirst
          cases hfirstNil
          let branch : Clight.statement := makeseq secondStatements
          let other : Clight.statement :=
            makeseq (do_set sd (.Econst_int I32.one ty))
          let target₂ : Clight.state :=
            .State tf .Sskip
              (SimplExprproof.Kseqlist secondStatements
                (SimplExprproof.Kseqlist tail tk)) e le m
          have hskip : Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (makeif firstExpr other branch)
                  (SimplExprproof.Kseqlist tail tk)) e le m) E0
              (.State tf (makeif firstExpr other branch)
                (SimplExprproof.Kseqlist tail tk) e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf (makeif firstExpr other branch)
              (SimplExprproof.Kseqlist tail tk) e le m
          have hmake : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf (makeif firstExpr other branch)
                (SimplExprproof.Kseqlist tail tk) e le m) E0
              (.State tf branch (SimplExprproof.Kseqlist tail tk) e le m) :=
            SimplExprproof.step_makeif tprog hfirstEval
              (by simpa [← hfirstType] using hbool)
          have hpush := SimplExprproof.push_seq tprog tf secondStatements
            (SimplExprproof.Kseqlist tail tk) e le m
          have htailSteps : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf (makeif firstExpr other branch)
                (SimplExprproof.Kseqlist tail tk) e le m) E0 target₂ :=
            Smallstep.star_trans (t := E0) Clight.step1 hmake hpush (by simp)
          refine ⟨target₂, Or.inl (.left hskip htailSteps (by simp)), ?_⟩
          have hsecond' : tr_expr cu.prog_comp_env le
              (.For_set (.SDcons type_bool ty temp sd)) r₂
              secondStatements secondExpr innerTmps :=
            SimplExprspec.tr_expr_monotone cu.prog_comp_env hsecond hsubSecond
          have hnewInner : tr_expr cu.prog_comp_env le (.For_set sd)
              (.Eparen r₂ type_bool ty) secondStatements innerA
              innerTmps :=
            .tr_paren_set le temp sd r₂ type_bool ty secondStatements
              secondExpr innerTmps innerA hsecond' htemp
          have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le m dst
              (C (.Eparen r₂ type_bool ty)) (secondStatements ++ tail)
              a tmps := hplug hnewInner (fun _ _ => rfl) rfl
          simpa [target₂, SimplExprproof.Kseqlist_app] using
            (SimplExprproof.match_states.match_exprstates
              f (C (.Eparen r₂ type_bool ty)) k e m tf
              (secondStatements ++ tail) tk le dst a tmps cu hlink hfun
              hnewTop hcont)
  case step_condition f C r₁ r₂ r₃ ty k e m v b hctx heval hbool =>
    cases hmatch with
    | match_exprstates f source sourceK e m tf sl tk le dst a tmps cu
        hlink hfun htop hcont =>
      obtain ⟨innerDst, head, tail, innerA, innerTmps, hinner,
        hsl, hsub, hplug⟩ :=
          SimplExprproof.tr_top_leftcontext cu tprog htop rfl hctx
      subst sl
      cases hinner with
      | tr_top_base innerDst redex head innerA innerTmps htr =>
        cases htr with
        | tr_condition_val le r₁ r₂ r₃ ty firstStatements firstExpr
            firstTmps secondStatements secondExpr secondTmps thirdStatements
            thirdExpr thirdTmps temp innerTmps hfirst hsecond hthird hdisj₁₂
            hdisj₁₃ hsubFirst hsubSecond hsubThird htemp =>
          obtain ⟨hfirstNil, hfirstType, hfirstEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu heval hfirst
          cases hfirstNil
          cases b with
          | false =>
              let target₂ : Clight.state :=
                .State tf .Sskip
                  (SimplExprproof.Kseqlist thirdStatements
                    (SimplExprproof.Kseqlist tail tk)) e le m
              have hsteps : Smallstep.Plus Clight.step1 (tge tprog)
                  (.State tf .Sskip
                    (.Kseq (makeif firstExpr (makeseq secondStatements)
                      (makeseq thirdStatements))
                      (SimplExprproof.Kseqlist tail tk)) e le m) E0 target₂ := by
                simpa [target₂] using
                  (simulate_condition_branch tprog tf firstExpr
                    secondStatements thirdStatements
                    (SimplExprproof.Kseqlist tail tk) e le m v false
                    (Csyntax.typeof r₁) hfirstEval hfirstType.symm hbool)
              refine ⟨target₂, Or.inl hsteps, ?_⟩
              have hthird' : tr_expr cu.prog_comp_env le
                  (.For_set (.SDbase ty ty temp)) r₃ thirdStatements
                  thirdExpr innerTmps :=
                SimplExprspec.tr_expr_monotone cu.prog_comp_env hthird
                  hsubThird
              have hnewInner : tr_expr cu.prog_comp_env le .For_val
                  (.Eparen r₃ ty ty) thirdStatements (.Etempvar temp ty)
                  innerTmps :=
                .tr_paren_val le r₃ ty ty thirdStatements thirdExpr temp
                  innerTmps hthird' htemp
              have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le m dst
                  (C (.Eparen r₃ ty ty)) (thirdStatements ++ tail) a tmps :=
                hplug hnewInner (fun _ _ => rfl) rfl
              simpa [target₂, SimplExprproof.Kseqlist_app] using
                (SimplExprproof.match_states.match_exprstates
                  f (C (.Eparen r₃ ty ty)) k e m tf
                  (thirdStatements ++ tail) tk le dst a tmps cu hlink hfun
                  hnewTop hcont)
          | true =>
              let target₂ : Clight.state :=
                .State tf .Sskip
                  (SimplExprproof.Kseqlist secondStatements
                    (SimplExprproof.Kseqlist tail tk)) e le m
              have hsteps : Smallstep.Plus Clight.step1 (tge tprog)
                  (.State tf .Sskip
                    (.Kseq (makeif firstExpr (makeseq secondStatements)
                      (makeseq thirdStatements))
                      (SimplExprproof.Kseqlist tail tk)) e le m) E0 target₂ := by
                simpa [target₂] using
                  (simulate_condition_branch tprog tf firstExpr
                    secondStatements thirdStatements
                    (SimplExprproof.Kseqlist tail tk) e le m v true
                    (Csyntax.typeof r₁) hfirstEval hfirstType.symm hbool)
              refine ⟨target₂, Or.inl hsteps, ?_⟩
              have hsecond' : tr_expr cu.prog_comp_env le
                  (.For_set (.SDbase ty ty temp)) r₂ secondStatements
                  secondExpr innerTmps :=
                SimplExprspec.tr_expr_monotone cu.prog_comp_env hsecond
                  hsubSecond
              have hnewInner : tr_expr cu.prog_comp_env le .For_val
                  (.Eparen r₂ ty ty) secondStatements (.Etempvar temp ty)
                  innerTmps :=
                .tr_paren_val le r₂ ty ty secondStatements secondExpr temp
                  innerTmps hsecond' htemp
              have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le m dst
                  (C (.Eparen r₂ ty ty)) (secondStatements ++ tail) a tmps :=
                hplug hnewInner (fun _ _ => rfl) rfl
              simpa [target₂, SimplExprproof.Kseqlist_app] using
                (SimplExprproof.match_states.match_exprstates
                  f (C (.Eparen r₂ ty ty)) k e m tf
                  (secondStatements ++ tail) tk le dst a tmps cu hlink hfun
                  hnewTop hcont)
        | tr_condition_effects le r₁ r₂ r₃ ty firstStatements
            firstExpr firstTmps secondStatements secondExpr secondTmps
            thirdStatements thirdExpr thirdTmps innerA innerTmps hfirst
            hsecond hthird hdisj₁₂ hdisj₁₃ hsubFirst hsubSecond hsubThird =>
          obtain ⟨hfirstNil, hfirstType, hfirstEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu heval hfirst
          cases hfirstNil
          cases b with
          | false =>
              let target₂ : Clight.state :=
                .State tf .Sskip
                  (SimplExprproof.Kseqlist thirdStatements
                    (SimplExprproof.Kseqlist tail tk)) e le m
              have hsteps : Smallstep.Plus Clight.step1 (tge tprog)
                  (.State tf .Sskip
                    (.Kseq (makeif firstExpr (makeseq secondStatements)
                      (makeseq thirdStatements))
                      (SimplExprproof.Kseqlist tail tk)) e le m) E0 target₂ := by
                simpa [target₂] using
                  (simulate_condition_branch tprog tf firstExpr
                    secondStatements thirdStatements
                    (SimplExprproof.Kseqlist tail tk) e le m v false
                    (Csyntax.typeof r₁) hfirstEval hfirstType.symm hbool)
              refine ⟨target₂, Or.inl hsteps, ?_⟩
              have hthird' : tr_expr cu.prog_comp_env le .For_effects r₃
                  thirdStatements thirdExpr innerTmps :=
                SimplExprspec.tr_expr_monotone cu.prog_comp_env hthird
                  hsubThird
              have hnewInner : tr_expr cu.prog_comp_env le .For_effects
                  (.Eparen r₃ ty ty) thirdStatements innerA innerTmps :=
                .tr_paren_effects le r₃ ty ty thirdStatements thirdExpr
                  innerTmps innerA hthird'
              have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le m dst
                  (C (.Eparen r₃ ty ty)) (thirdStatements ++ tail) a tmps :=
                hplug hnewInner (fun _ _ => rfl) rfl
              simpa [target₂, SimplExprproof.Kseqlist_app] using
                (SimplExprproof.match_states.match_exprstates
                  f (C (.Eparen r₃ ty ty)) k e m tf
                  (thirdStatements ++ tail) tk le dst a tmps cu hlink hfun
                  hnewTop hcont)
          | true =>
              let target₂ : Clight.state :=
                .State tf .Sskip
                  (SimplExprproof.Kseqlist secondStatements
                    (SimplExprproof.Kseqlist tail tk)) e le m
              have hsteps : Smallstep.Plus Clight.step1 (tge tprog)
                  (.State tf .Sskip
                    (.Kseq (makeif firstExpr (makeseq secondStatements)
                      (makeseq thirdStatements))
                      (SimplExprproof.Kseqlist tail tk)) e le m) E0 target₂ := by
                simpa [target₂] using
                  (simulate_condition_branch tprog tf firstExpr
                    secondStatements thirdStatements
                    (SimplExprproof.Kseqlist tail tk) e le m v true
                    (Csyntax.typeof r₁) hfirstEval hfirstType.symm hbool)
              refine ⟨target₂, Or.inl hsteps, ?_⟩
              have hsecond' : tr_expr cu.prog_comp_env le .For_effects r₂
                  secondStatements secondExpr innerTmps :=
                SimplExprspec.tr_expr_monotone cu.prog_comp_env hsecond
                  hsubSecond
              have hnewInner : tr_expr cu.prog_comp_env le .For_effects
                  (.Eparen r₂ ty ty) secondStatements innerA innerTmps :=
                .tr_paren_effects le r₂ ty ty secondStatements secondExpr
                  innerTmps innerA hsecond'
              have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le m dst
                  (C (.Eparen r₂ ty ty)) (secondStatements ++ tail) a tmps :=
                hplug hnewInner (fun _ _ => rfl) rfl
              simpa [target₂, SimplExprproof.Kseqlist_app] using
                (SimplExprproof.match_states.match_exprstates
                  f (C (.Eparen r₂ ty ty)) k e m tf
                  (secondStatements ++ tail) tk le dst a tmps cu hlink hfun
                  hnewTop hcont)
        | tr_condition_set le sd temp r₁ r₂ r₃ ty firstStatements
            firstExpr firstTmps secondStatements secondExpr secondTmps
            thirdStatements thirdExpr thirdTmps innerA innerTmps hfirst
            hsecond hthird hdisj₁₂ hdisj₁₃ hsubFirst hsubSecond hsubThird
            htemp =>
          obtain ⟨hfirstNil, hfirstType, hfirstEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu heval hfirst
          cases hfirstNil
          cases b with
          | false =>
              let target₂ : Clight.state :=
                .State tf .Sskip
                  (SimplExprproof.Kseqlist thirdStatements
                    (SimplExprproof.Kseqlist tail tk)) e le m
              have hsteps : Smallstep.Plus Clight.step1 (tge tprog)
                  (.State tf .Sskip
                    (.Kseq (makeif firstExpr (makeseq secondStatements)
                      (makeseq thirdStatements))
                      (SimplExprproof.Kseqlist tail tk)) e le m) E0 target₂ := by
                simpa [target₂] using
                  (simulate_condition_branch tprog tf firstExpr
                    secondStatements thirdStatements
                    (SimplExprproof.Kseqlist tail tk) e le m v false
                    (Csyntax.typeof r₁) hfirstEval hfirstType.symm hbool)
              refine ⟨target₂, Or.inl hsteps, ?_⟩
              have hthird' : tr_expr cu.prog_comp_env le
                  (.For_set (.SDcons ty ty temp sd)) r₃ thirdStatements
                  thirdExpr innerTmps :=
                SimplExprspec.tr_expr_monotone cu.prog_comp_env hthird
                  hsubThird
              have hnewInner : tr_expr cu.prog_comp_env le (.For_set sd)
                  (.Eparen r₃ ty ty) thirdStatements innerA innerTmps :=
                .tr_paren_set le temp sd r₃ ty ty thirdStatements thirdExpr
                  innerTmps innerA hthird' htemp
              have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le m dst
                  (C (.Eparen r₃ ty ty)) (thirdStatements ++ tail) a tmps :=
                hplug hnewInner (fun _ _ => rfl) rfl
              simpa [target₂, SimplExprproof.Kseqlist_app] using
                (SimplExprproof.match_states.match_exprstates
                  f (C (.Eparen r₃ ty ty)) k e m tf
                  (thirdStatements ++ tail) tk le dst a tmps cu hlink hfun
                  hnewTop hcont)
          | true =>
              let target₂ : Clight.state :=
                .State tf .Sskip
                  (SimplExprproof.Kseqlist secondStatements
                    (SimplExprproof.Kseqlist tail tk)) e le m
              have hsteps : Smallstep.Plus Clight.step1 (tge tprog)
                  (.State tf .Sskip
                    (.Kseq (makeif firstExpr (makeseq secondStatements)
                      (makeseq thirdStatements))
                      (SimplExprproof.Kseqlist tail tk)) e le m) E0 target₂ := by
                simpa [target₂] using
                  (simulate_condition_branch tprog tf firstExpr
                    secondStatements thirdStatements
                    (SimplExprproof.Kseqlist tail tk) e le m v true
                    (Csyntax.typeof r₁) hfirstEval hfirstType.symm hbool)
              refine ⟨target₂, Or.inl hsteps, ?_⟩
              have hsecond' : tr_expr cu.prog_comp_env le
                  (.For_set (.SDcons ty ty temp sd)) r₂ secondStatements
                  secondExpr innerTmps :=
                SimplExprspec.tr_expr_monotone cu.prog_comp_env hsecond
                  hsubSecond
              have hnewInner : tr_expr cu.prog_comp_env le (.For_set sd)
                  (.Eparen r₂ ty ty) secondStatements innerA innerTmps :=
                .tr_paren_set le temp sd r₂ ty ty secondStatements secondExpr
                  innerTmps innerA hsecond' htemp
              have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le m dst
                  (C (.Eparen r₂ ty ty)) (secondStatements ++ tail) a tmps :=
                hplug hnewInner (fun _ _ => rfl) rfl
              simpa [target₂, SimplExprproof.Kseqlist_app] using
                (SimplExprproof.match_states.match_exprstates
                  f (C (.Eparen r₂ ty ty)) k e m tf
                  (secondStatements ++ tail) tk le dst a tmps cu hlink hfun
                  hnewTop hcont)
  case step_assign f C l r ty k e m block ofs bf v v₁ m' v' hctx hl hr
      hcast htype hassign =>
    cases hmatch with
    | match_exprstates f source sourceK e m tf sl tk le dst a tmps cu
        hlink hfun htop hcont =>
      obtain ⟨innerDst, head, tail, innerA, innerTmps, hinner,
        hsl, hsub, hplug⟩ :=
          SimplExprproof.tr_top_leftcontext cu tprog htop rfl hctx
      subst sl
      cases hinner with
      | tr_top_base innerDst redex head innerA innerTmps htr =>
        cases htr with
        | tr_assign_effects le l r ty lStatements lExpr lTmps rStatements
            rExpr rTmps translatedBf innerA innerTmps hltr hrtr hdisj
            hsubL hsubR hbitfield =>
          obtain ⟨hrNil, hrType, hrEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu hr hrtr
          obtain ⟨hlNil, hlType, hlEval⟩ :=
            SimplExprproof.tr_simple_lvalue prog tprog TRANSL cu hl hltr
          cases hrNil
          cases hlNil
          have hbf : translatedBf = bf :=
            SimplExprproof.is_bitfield_access_sound prog tprog TRANSL cu
              hlink hlEval hbitfield
          subst translatedBf
          let target₂ : Clight.state :=
            .State tf .Sskip (SimplExprproof.Kseqlist tail tk) e le m'
          have hskip : Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (make_assign bf lExpr rExpr)
                  (SimplExprproof.Kseqlist tail tk)) e le m) E0
              (.State tf (make_assign bf lExpr rExpr)
                (SimplExprproof.Kseqlist tail tk) e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf (make_assign bf lExpr rExpr)
              (SimplExprproof.Kseqlist tail tk) e le m
          have hstore : Clight.step1 (tge tprog)
              (.State tf (make_assign bf lExpr rExpr)
                (SimplExprproof.Kseqlist tail tk) e le m) trace target₂ := by
            apply SimplExprproof.step_make_assign prog tprog TRANSL hassign
              hlEval hrEval
            · simpa [← hrType] using hcast
            · exact hlType.symm
          refine ⟨target₂,
            Or.inl (Smallstep.plus_two Clight.step1 hskip hstore (by simp)), ?_⟩
          have hnewInner : tr_expr cu.prog_comp_env le .For_effects
              (.Eval v' ty) [] innerA innerTmps :=
            .tr_val_effect le v' ty innerA innerTmps
          have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le m' dst
              (C (.Eval v' ty)) ([] ++ tail) a tmps :=
            hplug hnewInner (fun _ _ => rfl) rfl
          simpa [target₂] using
            (SimplExprproof.match_states.match_exprstates
              f (C (.Eval v' ty)) k e m' tf ([] ++ tail) tk le dst a tmps
              cu hlink hfun hnewTop hcont)
        | tr_assign_val le innerDst l r ty lStatements lExpr lTmps
            rStatements rExpr rTmps temp innerTmps lTy rTy translatedBf
            hltr hrtr hsubL hsubR hdisj htemp htempL htempR hlTy hrTy
            hbitfield =>
          obtain ⟨hrNil, hrType, hrEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu hr hrtr
          cases hrNil
          let le' : Clight.temp_env := PTree.set temp v₁ le
          have hltr' : tr_expr cu.prog_comp_env le' .For_val l
              lStatements lExpr lTmps :=
            SimplExprspec.tr_expr_invariant cu.prog_comp_env hltr le' (by
              intro id hid
              exact PTree.gso id temp v₁ le (by
                intro heq
                subst id
                exact htempL hid))
          obtain ⟨hlNil, hlType, hlEval⟩ :=
            SimplExprproof.tr_simple_lvalue prog tprog TRANSL cu hl hltr'
          cases hlNil
          have hbf : translatedBf = bf :=
            SimplExprproof.is_bitfield_access_sound prog tprog TRANSL cu
              hlink hlEval hbitfield
          subst translatedBf
          let valueExpr : Clight.expr := .Etempvar temp lTy
          let resultExpr : Clight.expr := make_assign_value bf valueExpr
          let rest : List Clight.statement := final innerDst resultExpr
          let target₂ : Clight.state :=
            .State tf .Sskip (SimplExprproof.Kseqlist (rest ++ tail) tk)
              e le' m'
          have hskip₁ : Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (.Sset temp (.Ecast rExpr lTy))
                  (.Kseq (make_assign bf lExpr valueExpr)
                    (SimplExprproof.Kseqlist (rest ++ tail) tk))) e le m) E0
              (.State tf (.Sset temp (.Ecast rExpr lTy))
                (.Kseq (make_assign bf lExpr valueExpr)
                  (SimplExprproof.Kseqlist (rest ++ tail) tk)) e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf (.Sset temp (.Ecast rExpr lTy))
              (.Kseq (make_assign bf lExpr valueExpr)
                (SimplExprproof.Kseqlist (rest ++ tail) tk)) e le m
          have hcastEval : Clight.eval_expr (tge tprog) e le m
              (.Ecast rExpr lTy) v₁ := by
            exact .eval_Ecast rExpr lTy v v₁ hrEval (by
              simpa [← hrType, hlTy, hrTy] using hcast)
          have hset : Clight.step1 (tge tprog)
              (.State tf (.Sset temp (.Ecast rExpr lTy))
                (.Kseq (make_assign bf lExpr valueExpr)
                  (SimplExprproof.Kseqlist (rest ++ tail) tk)) e le m) E0
              (.State tf .Sskip
                (.Kseq (make_assign bf lExpr valueExpr)
                  (SimplExprproof.Kseqlist (rest ++ tail) tk)) e le' m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_set tf temp (.Ecast rExpr lTy)
              (.Kseq (make_assign bf lExpr valueExpr)
                (SimplExprproof.Kseqlist (rest ++ tail) tk)) e le m v₁
              hcastEval
          have hskip₂ : Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (make_assign bf lExpr valueExpr)
                  (SimplExprproof.Kseqlist (rest ++ tail) tk)) e le' m) E0
              (.State tf (make_assign bf lExpr valueExpr)
                (SimplExprproof.Kseqlist (rest ++ tail) tk) e le' m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf (make_assign bf lExpr valueExpr)
              (SimplExprproof.Kseqlist (rest ++ tail) tk) e le' m
          have htempEval : Clight.eval_expr (tge tprog) e le' m valueExpr v₁ :=
            .eval_Etempvar temp lTy v₁ (PTree.gss temp v₁ le)
          have hstore : Clight.step1 (tge tprog)
              (.State tf (make_assign bf lExpr valueExpr)
                (SimplExprproof.Kseqlist (rest ++ tail) tk) e le' m)
              trace target₂ := by
            apply SimplExprproof.step_make_assign prog tprog TRANSL hassign
              hlEval htempEval
            · simpa [valueExpr, Clight.typeof, hlTy] using
                (Cop.cast_idempotent v (Csyntax.typeof r)
                  (Csyntax.typeof l) v₁ m hcast)
            · exact hlType.symm
          refine ⟨target₂,
            Or.inl (Smallstep.plus_four Clight.step1 hskip₁ hset hskip₂
              hstore (by simp)), ?_⟩
          have hnewInner : tr_expr cu.prog_comp_env le' innerDst
              (.Eval v' ty) rest resultExpr innerTmps := by
            apply SimplExprproof.tr_val_gen
            · dsimp [resultExpr]
              rw [SimplExprproof.typeof_make_assign_value]
              simp [valueExpr, Clight.typeof, hlTy, htype]
            · intro ge' e' le'' m'' hagree
              apply SimplExprproof.make_assign_value_sound (prog := prog)
                hassign
              · simp [valueExpr, Clight.typeof, hlTy]
              · exact .eval_Etempvar temp lTy v₁ (by
                  rw [hagree temp htemp]
                  exact PTree.gss temp v₁ le)
          have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le' m' dst
              (C (.Eval v' ty)) (rest ++ tail) a tmps := by
            apply hplug hnewInner
            · intro id hid
              exact PTree.gso id temp v₁ le (by
                intro heq
                subst id
                exact hid htemp)
            · rfl
          simpa [target₂, SimplExprproof.Kseqlist_app] using
            (SimplExprproof.match_states.match_exprstates
              f (C (.Eval v' ty)) k e m' tf (rest ++ tail) tk le' dst a
              tmps cu hlink hfun hnewTop hcont)
  case step_assignop f C op l r tyres ty k e m block ofs bf v₁ v₂ v₃ v₄
      t₁ t₂ m' v' hctx hl hderef hr hbinop hcast hassign htype htrace =>
    cases hmatch with
    | match_exprstates f source sourceK e m tf sl tk le dst a tmps cu
        hlink hfun htop hcont =>
      obtain ⟨innerDst, head, tail, innerA, innerTmps, hinner,
        hsl, hsub, hplug⟩ :=
          SimplExprproof.tr_top_leftcontext cu tprog htop rfl hctx
      subst sl
      cases hinner with
      | tr_top_base innerDst redex head innerA innerTmps htr =>
        cases htr with
        | tr_assignop_effects le op l r tyres ty lTy lStatements lExpr
            lTmps rStatements rExpr rTmps translatedBf loadStatements
            loadExpr loadTmps innerA innerTmps hltr hrtr hlTy hload hdisjLR
            hdisjLLoad hdisjRLoad hsubL hsubR hsubLoad hbitfield =>
          obtain ⟨hlNil, hlType, hlEval⟩ :=
            SimplExprproof.tr_simple_lvalue prog tprog TRANSL cu hl hltr
          obtain ⟨hrNil, hrType, hrEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu hr hrtr
          cases hlNil
          cases hrNil
          let after : Clight.cont :=
            .Kseq (make_assign translatedBf lExpr
              (.Ebinop op loadExpr rExpr tyres))
              (SimplExprproof.Kseqlist tail tk)
          have hderefL : Csem.deref_loc (ge prog) lTy m block ofs bf t₁ v₁ := by
            simpa [hlTy] using hderef
          obtain ⟨le', hloadSteps, hloadEval, hloadType, hunmodified⟩ :=
            SimplExprproof.step_tr_rvalof prog tprog TRANSL cu hlink hderefL
              hlEval hload (hlType.symm.trans hlTy.symm) (f := tf) (k := after)
          have hltr' : tr_expr cu.prog_comp_env le' .For_val l [] lExpr
              lTmps :=
            SimplExprspec.tr_expr_invariant cu.prog_comp_env hltr le' (by
              intro id hid
              apply hunmodified id
              intro hloadMem
              exact hdisjLLoad id id hid hloadMem rfl)
          obtain ⟨_, _, hlEval'⟩ :=
            SimplExprproof.tr_simple_lvalue prog tprog TRANSL cu hl hltr'
          have hrtr' : tr_expr cu.prog_comp_env le' .For_val r [] rExpr
              rTmps :=
            SimplExprspec.tr_expr_invariant cu.prog_comp_env hrtr le' (by
              intro id hid
              apply hunmodified id
              intro hloadMem
              exact hdisjRLoad id id hid hloadMem rfl)
          obtain ⟨_, _, hrEval'⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu hr hrtr'
          have hbf : translatedBf = bf :=
            SimplExprproof.is_bitfield_access_sound prog tprog TRANSL cu
              hlink hlEval' hbitfield
          subst translatedBf
          let binExpr : Clight.expr := .Ebinop op loadExpr rExpr tyres
          let target₂ : Clight.state :=
            .State tf .Sskip (SimplExprproof.Kseqlist tail tk) e le' m'
          have hprefix : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf .Sskip
                (SimplExprproof.Kseqlist
                  (loadStatements ++ [make_assign bf lExpr binExpr] ++ tail)
                  tk) e le m) t₁
              (.State tf .Sskip
                (.Kseq (make_assign bf lExpr binExpr)
                  (SimplExprproof.Kseqlist tail tk)) e le' m) := by
            simpa [after, binExpr, SimplExprproof.Kseqlist_app,
              SimplExprproof.Kseqlist] using
              hloadSteps
          have hskip : Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (make_assign bf lExpr binExpr)
                  (SimplExprproof.Kseqlist tail tk)) e le' m) E0
              (.State tf (make_assign bf lExpr binExpr)
                (SimplExprproof.Kseqlist tail tk) e le' m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf (make_assign bf lExpr binExpr)
              (SimplExprproof.Kseqlist tail tk) e le' m
          have hbinEval : Clight.eval_expr (tge tprog) e le' m binExpr v₃ := by
            have hsem : sem_binary_operation (tge tprog).genv_cenv op v₁
                (Clight.typeof loadExpr) v₂ (Clight.typeof rExpr) m =
                some v₃ := by
              rw [hloadType, ← hlType, ← hrType,
                SimplExprproof.comp_env_preserved prog tprog TRANSL]
              exact hbinop
            exact Clight.eval_expr.eval_Ebinop op loadExpr rExpr tyres
              v₁ v₂ v₃ hloadEval hrEval' hsem
          have hstore : Clight.step1 (tge tprog)
              (.State tf (make_assign bf lExpr binExpr)
                (SimplExprproof.Kseqlist tail tk) e le' m) t₂ target₂ := by
            apply SimplExprproof.step_make_assign prog tprog TRANSL hassign
              hlEval' hbinEval
            · simpa [binExpr, Clight.typeof] using hcast
            · exact hlType.symm
          have hsuffix : Smallstep.Plus Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (make_assign bf lExpr binExpr)
                  (SimplExprproof.Kseqlist tail tk)) e le' m) t₂ target₂ :=
            Smallstep.plus_two Clight.step1 hskip hstore (by simp)
          have hall : Smallstep.Plus Clight.step1 (tge tprog)
              (.State tf .Sskip
                (SimplExprproof.Kseqlist
                  (loadStatements ++ [make_assign bf lExpr binExpr] ++ tail)
                  tk) e le m) trace target₂ :=
            Smallstep.star_plus_trans Clight.step1 hprefix hsuffix htrace
          refine ⟨target₂, Or.inl hall, ?_⟩
          have hnewInner : tr_expr cu.prog_comp_env le' .For_effects
              (.Eval v' ty) [] innerA innerTmps :=
            .tr_val_effect le' v' ty innerA innerTmps
          have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le' m' dst
              (C (.Eval v' ty)) ([] ++ tail) a tmps := by
            apply hplug hnewInner
            · intro id hid
              apply hunmodified id
              intro hloadMem
              exact hid (hsubLoad hloadMem)
            · rfl
          simpa [target₂] using
            (SimplExprproof.match_states.match_exprstates
              f (C (.Eval v' ty)) k e m' tf ([] ++ tail) tk le' dst a tmps
              cu hlink hfun hnewTop hcont)
        | tr_assignop_val le innerDst op l r tyres ty lStatements lExpr
            lTmps rStatements rExpr rTmps loadStatements loadExpr loadTmps
            temp translatedBf innerTmps lTy hltr hrtr hload hdisjLR
            hdisjLLoad hdisjRLoad hsubL hsubR hsubLoad htemp htempL htempR
            htempLoad hlTy hbitfield =>
          obtain ⟨hlNil, hlType, hlEval⟩ :=
            SimplExprproof.tr_simple_lvalue prog tprog TRANSL cu hl hltr
          obtain ⟨hrNil, hrType, hrEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu hr hrtr
          cases hlNil
          cases hrNil
          let valueExpr : Clight.expr := .Etempvar temp lTy
          let resultExpr : Clight.expr := make_assign_value translatedBf valueExpr
          let rest : List Clight.statement := final innerDst resultExpr
          let binExpr : Clight.expr := .Ebinop op loadExpr rExpr tyres
          let after : Clight.cont :=
            .Kseq (.Sset temp (.Ecast binExpr lTy))
              (.Kseq (make_assign translatedBf lExpr valueExpr)
                (SimplExprproof.Kseqlist (rest ++ tail) tk))
          have hderefL : Csem.deref_loc (ge prog) lTy m block ofs bf t₁ v₁ := by
            simpa [hlTy] using hderef
          obtain ⟨le', hloadSteps, hloadEval, hloadType, hunmodified⟩ :=
            SimplExprproof.step_tr_rvalof prog tprog TRANSL cu hlink hderefL
              hlEval hload (hlType.symm.trans hlTy.symm) (f := tf) (k := after)
          have hltr' : tr_expr cu.prog_comp_env le' .For_val l [] lExpr
              lTmps :=
            SimplExprspec.tr_expr_invariant cu.prog_comp_env hltr le' (by
              intro id hid
              apply hunmodified id
              intro hloadMem
              exact hdisjLLoad id id hid hloadMem rfl)
          have hrtr' : tr_expr cu.prog_comp_env le' .For_val r [] rExpr
              rTmps :=
            SimplExprspec.tr_expr_invariant cu.prog_comp_env hrtr le' (by
              intro id hid
              apply hunmodified id
              intro hloadMem
              exact hdisjRLoad id id hid hloadMem rfl)
          obtain ⟨_, _, hrEval'⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu hr hrtr'
          let le'' : Clight.temp_env := PTree.set temp v₄ le'
          have hltr'' : tr_expr cu.prog_comp_env le'' .For_val l [] lExpr
              lTmps :=
            SimplExprspec.tr_expr_invariant cu.prog_comp_env hltr' le'' (by
              intro id hid
              exact PTree.gso id temp v₄ le' (by
                intro heq
                subst id
                exact htempL hid))
          obtain ⟨_, _, hlEval''⟩ :=
            SimplExprproof.tr_simple_lvalue prog tprog TRANSL cu hl hltr''
          have hbf : translatedBf = bf :=
            SimplExprproof.is_bitfield_access_sound prog tprog TRANSL cu
              hlink hlEval'' hbitfield
          subst translatedBf
          let target₂ : Clight.state :=
            .State tf .Sskip (SimplExprproof.Kseqlist (rest ++ tail) tk)
              e le'' m'
          have hprefix : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf .Sskip
                (SimplExprproof.Kseqlist
                  (loadStatements ++
                    [.Sset temp (.Ecast binExpr lTy),
                      make_assign bf lExpr valueExpr] ++ rest ++ tail) tk)
                e le m) t₁
              (.State tf .Sskip
                (.Kseq (.Sset temp (.Ecast binExpr lTy))
                  (.Kseq (make_assign bf lExpr valueExpr)
                    (SimplExprproof.Kseqlist (rest ++ tail) tk))) e le' m) := by
            simpa [after, resultExpr, binExpr, valueExpr,
              SimplExprproof.Kseqlist_app, SimplExprproof.Kseqlist] using
              hloadSteps
          have hskip₁ : Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (.Sset temp (.Ecast binExpr lTy))
                  (.Kseq (make_assign bf lExpr valueExpr)
                    (SimplExprproof.Kseqlist (rest ++ tail) tk))) e le' m) E0
              (.State tf (.Sset temp (.Ecast binExpr lTy))
                (.Kseq (make_assign bf lExpr valueExpr)
                  (SimplExprproof.Kseqlist (rest ++ tail) tk)) e le' m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf (.Sset temp (.Ecast binExpr lTy))
              (.Kseq (make_assign bf lExpr valueExpr)
                (SimplExprproof.Kseqlist (rest ++ tail) tk)) e le' m
          have hbinEval : Clight.eval_expr (tge tprog) e le' m binExpr v₃ := by
            have hsem : sem_binary_operation (tge tprog).genv_cenv op v₁
                (Clight.typeof loadExpr) v₂ (Clight.typeof rExpr) m =
                some v₃ := by
              rw [hloadType, ← hlType, ← hrType,
                SimplExprproof.comp_env_preserved prog tprog TRANSL]
              exact hbinop
            exact Clight.eval_expr.eval_Ebinop op loadExpr rExpr tyres
              v₁ v₂ v₃ hloadEval hrEval' hsem
          have hcastEval : Clight.eval_expr (tge tprog) e le' m
              (.Ecast binExpr lTy) v₄ := by
            exact .eval_Ecast binExpr lTy v₃ v₄ hbinEval (by
              simpa [binExpr, Clight.typeof, hlTy] using hcast)
          have hset : Clight.step1 (tge tprog)
              (.State tf (.Sset temp (.Ecast binExpr lTy))
                (.Kseq (make_assign bf lExpr valueExpr)
                  (SimplExprproof.Kseqlist (rest ++ tail) tk)) e le' m) E0
              (.State tf .Sskip
                (.Kseq (make_assign bf lExpr valueExpr)
                  (SimplExprproof.Kseqlist (rest ++ tail) tk)) e le'' m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_set tf temp (.Ecast binExpr lTy)
              (.Kseq (make_assign bf lExpr valueExpr)
                (SimplExprproof.Kseqlist (rest ++ tail) tk)) e le' m v₄
              hcastEval
          have hskip₂ : Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (make_assign bf lExpr valueExpr)
                  (SimplExprproof.Kseqlist (rest ++ tail) tk)) e le'' m) E0
              (.State tf (make_assign bf lExpr valueExpr)
                (SimplExprproof.Kseqlist (rest ++ tail) tk) e le'' m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf (make_assign bf lExpr valueExpr)
              (SimplExprproof.Kseqlist (rest ++ tail) tk) e le'' m
          have htempEval : Clight.eval_expr (tge tprog) e le'' m valueExpr v₄ :=
            .eval_Etempvar temp lTy v₄ (PTree.gss temp v₄ le')
          have hstore : Clight.step1 (tge tprog)
              (.State tf (make_assign bf lExpr valueExpr)
                (SimplExprproof.Kseqlist (rest ++ tail) tk) e le'' m)
              t₂ target₂ := by
            apply SimplExprproof.step_make_assign prog tprog TRANSL hassign
              hlEval'' htempEval
            · simpa [valueExpr, Clight.typeof, hlTy] using
                (Cop.cast_idempotent v₃ tyres (Csyntax.typeof l) v₄ m hcast)
            · exact hlType.symm
          have hsuffix : Smallstep.Plus Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (.Sset temp (.Ecast binExpr lTy))
                  (.Kseq (make_assign bf lExpr valueExpr)
                    (SimplExprproof.Kseqlist (rest ++ tail) tk))) e le' m)
              t₂ target₂ :=
            Smallstep.plus_four Clight.step1 hskip₁ hset hskip₂ hstore
              (by simp)
          have hall : Smallstep.Plus Clight.step1 (tge tprog)
              (.State tf .Sskip
                (SimplExprproof.Kseqlist
                  (loadStatements ++
                    [.Sset temp (.Ecast binExpr lTy),
                      make_assign bf lExpr valueExpr] ++ rest ++ tail) tk)
                e le m) trace target₂ :=
            Smallstep.star_plus_trans Clight.step1 hprefix hsuffix htrace
          refine ⟨target₂, Or.inl hall, ?_⟩
          have hnewInner : tr_expr cu.prog_comp_env le'' innerDst
              (.Eval v' ty) rest resultExpr innerTmps := by
            apply SimplExprproof.tr_val_gen
            · dsimp [resultExpr]
              rw [SimplExprproof.typeof_make_assign_value]
              simp [valueExpr, Clight.typeof, hlTy, htype]
            · intro ge' e' le''' m'' hagree
              apply SimplExprproof.make_assign_value_sound (prog := prog)
                hassign
              · simp [valueExpr, Clight.typeof, hlTy]
              · exact .eval_Etempvar temp lTy v₄ (by
                  rw [hagree temp htemp]
                  exact PTree.gss temp v₄ le')
          have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le'' m' dst
              (C (.Eval v' ty)) (rest ++ tail) a tmps := by
            apply hplug hnewInner
            · intro id hid
              rw [PTree.gso id temp v₄ le' (by
                intro heq
                subst id
                exact hid htemp)]
              apply hunmodified id
              intro hloadMem
              exact hid (hsubLoad hloadMem)
            · rfl
          simpa [target₂, SimplExprproof.Kseqlist_app] using
            (SimplExprproof.match_states.match_exprstates
              f (C (.Eval v' ty)) k e m' tf (rest ++ tail) tk le'' dst a
              tmps cu hlink hfun hnewTop hcont)
  case step_assignop_stuck f C op l r tyres ty k e m block ofs bf v₁ v₂
      hctx hl hr hstuck htype hderef =>
    cases hmatch with
    | match_exprstates f source sourceK e m tf sl tk le dst a tmps cu
        hlink hfun htop hcont =>
      obtain ⟨innerDst, head, tail, innerA, innerTmps, hinner,
        hsl, hsub, hplug⟩ :=
          SimplExprproof.tr_top_leftcontext cu tprog htop rfl hctx
      subst sl
      cases hinner with
      | tr_top_base innerDst redex head innerA innerTmps htr =>
        cases htr with
        | tr_assignop_effects le op l r tyres ty lTy lStatements lExpr
            lTmps rStatements rExpr rTmps translatedBf loadStatements
            loadExpr loadTmps innerA innerTmps hltr hrtr hlTy hload hdisjLR
            hdisjLLoad hdisjRLoad hsubL hsubR hsubLoad hbitfield =>
          obtain ⟨hlNil, hlType, hlEval⟩ :=
            SimplExprproof.tr_simple_lvalue prog tprog TRANSL cu hl hltr
          obtain ⟨hrNil, hrType, hrEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu hr hrtr
          cases hlNil
          cases hrNil
          let after : Clight.cont :=
            .Kseq (make_assign translatedBf lExpr
              (.Ebinop op loadExpr rExpr tyres))
              (SimplExprproof.Kseqlist tail tk)
          have hderefL : Csem.deref_loc (ge prog) lTy m block ofs bf trace v₁ := by
            simpa [hlTy] using hderef
          obtain ⟨le', hloadSteps, hloadEval, hloadType, hunmodified⟩ :=
            SimplExprproof.step_tr_rvalof prog tprog TRANSL cu hlink hderefL
              hlEval hload (hlType.symm.trans hlTy.symm) (f := tf) (k := after)
          let target₂ : Clight.state :=
            .State tf .Sskip after e le' m
          have hprefix : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf .Sskip
                (SimplExprproof.Kseqlist
                  (loadStatements ++
                    [make_assign translatedBf lExpr
                      (.Ebinop op loadExpr rExpr tyres)] ++ tail) tk)
                e le m) trace target₂ := by
            simpa [target₂, after, SimplExprproof.Kseqlist_app,
              SimplExprproof.Kseqlist] using hloadSteps
          refine ⟨target₂, Or.inr ⟨hprefix, ?_⟩, ?_⟩
          · simp [SimplExprproof.measure]
          · exact .match_stuckstate target₂
        | tr_assignop_val le innerDst op l r tyres ty lStatements lExpr
            lTmps rStatements rExpr rTmps loadStatements loadExpr loadTmps
            temp translatedBf innerTmps lTy hltr hrtr hload hdisjLR
            hdisjLLoad hdisjRLoad hsubL hsubR hsubLoad htemp htempL htempR
            htempLoad hlTy hbitfield =>
          obtain ⟨hlNil, hlType, hlEval⟩ :=
            SimplExprproof.tr_simple_lvalue prog tprog TRANSL cu hl hltr
          obtain ⟨hrNil, hrType, hrEval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu hr hrtr
          cases hlNil
          cases hrNil
          let valueExpr : Clight.expr := .Etempvar temp lTy
          let resultExpr : Clight.expr :=
            make_assign_value translatedBf valueExpr
          let rest : List Clight.statement := final innerDst resultExpr
          let after : Clight.cont :=
            .Kseq (.Sset temp
              (.Ecast (.Ebinop op loadExpr rExpr tyres) lTy))
              (.Kseq (make_assign translatedBf lExpr valueExpr)
                (SimplExprproof.Kseqlist (rest ++ tail) tk))
          have hderefL : Csem.deref_loc (ge prog) lTy m block ofs bf trace v₁ := by
            simpa [hlTy] using hderef
          obtain ⟨le', hloadSteps, hloadEval, hloadType, hunmodified⟩ :=
            SimplExprproof.step_tr_rvalof prog tprog TRANSL cu hlink hderefL
              hlEval hload (hlType.symm.trans hlTy.symm) (f := tf) (k := after)
          let target₂ : Clight.state :=
            .State tf .Sskip after e le' m
          have hprefix : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf .Sskip
                (SimplExprproof.Kseqlist
                  (loadStatements ++
                    [.Sset temp
                      (.Ecast (.Ebinop op loadExpr rExpr tyres) lTy),
                      make_assign translatedBf lExpr valueExpr] ++
                    rest ++ tail) tk) e le m) trace target₂ := by
            simpa [target₂, after, resultExpr, valueExpr,
              SimplExprproof.Kseqlist_app, SimplExprproof.Kseqlist] using
              hloadSteps
          refine ⟨target₂, Or.inr ⟨hprefix, ?_⟩, ?_⟩
          · simp [SimplExprproof.measure]
          · exact .match_stuckstate target₂
  case step_postincr _ f C id l ty k e m block ofs bf v₁ v₂ v₃ t₁ t₂
      m' v' hctx hl hderef hincr hcast hassign htype htrace =>
    exact simulate_step_postincr prog tprog TRANSL f C id l ty k e m
      block ofs bf v₁ v₂ v₃ t₁ t₂ m' v' trace hctx hl hderef hincr hcast
      hassign htype htrace hmatch
  case step_postincr_stuck _ f C id l ty k e m block ofs bf v₁ hctx hl
      hstuck htype hderef =>
    exact simulate_step_postincr_stuck prog tprog TRANSL f C id l ty
      k e m block ofs bf v₁ trace hctx hl hderef hstuck htype hmatch
  case step_call f C rf rargs ty k e m targs tres cconv vf vargs fd hctx
      hclass hfn hargs hfind htype =>
    exact simulate_step_call prog tprog TRANSL f C rf rargs ty k e m
      targs tres cconv vf vargs fd hctx hclass hfn hargs hfind htype hmatch
  case step_builtin _ f C ef tyargs rargs ty k e m vargs vres m' hctx hargs
      hext =>
    exact simulate_step_builtin prog tprog TRANSL f C ef tyargs rargs
      ty k e m vargs trace vres m' hctx hargs hext hmatch
  case step_comma f C r₁ r₂ ty k e m v hctx heval htype =>
    cases hmatch with
    | match_exprstates f source sourceK e m tf sl tk le dst a tmps cu
        hlink hfun htop hcont =>
      obtain ⟨innerDst, head, tail, innerA, innerTmps, hinner,
        hsl, hsub, hplug⟩ :=
          SimplExprproof.tr_top_leftcontext cu tprog htop rfl hctx
      subst sl
      cases hinner with
      | tr_top_base innerDst redex head innerA innerTmps htr =>
        cases htr with
        | tr_comma le innerDst r₁ r₂ ty sl₁ a₁ tmps₁ sl₂ a₂ tmps₂
            allTmps htr₁ htr₂ hdisj hsub₁ hsub₂ =>
          have hnil : sl₁ = [] :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu heval htr₁
          cases hnil
          let target₂ : Clight.state :=
            .State tf .Sskip
              (SimplExprproof.Kseqlist (sl₂ ++ tail) tk) e le m
          have hstar : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf .Sskip
                (SimplExprproof.Kseqlist (([] ++ sl₂) ++ tail) tk)
                e le m) E0 target₂ := by
            simpa [target₂] using
              (Smallstep.Star.refl (step := Clight.step1) (ge := tge tprog)
                target₂)
          have hdecrease : SimplExprproof.measure
              (.ExprState f (C r₂) k e m) <
              SimplExprproof.measure
                (.ExprState f (C (.Ecomma r₁ r₂ ty)) k e m) := by
            have hc := SimplExprproof.leftcontext_size hctx
              (e₁ := r₂) (e₂ := .Ecomma r₁ r₂ ty)
              (by simp [SimplExprproof.esize]; omega)
            simpa only [SimplExprproof.measure] using Nat.add_lt_add_right hc 1
          refine ⟨target₂, Or.inr ⟨hstar, hdecrease⟩, ?_⟩
          apply SimplExprproof.match_states.match_exprstates
            f (C r₂) k e m tf (sl₂ ++ tail) tk le dst a tmps cu
            hlink hfun
          · apply hplug
            · exact SimplExprspec.tr_expr_monotone cu.prog_comp_env htr₂
                hsub₂
            · intro id hid
              rfl
            · simpa [Csyntax.typeof] using htype.symm
          · exact hcont
  case step_paren f C r tycast ty k e m v₁ v hctx heval hcast =>
    cases hmatch with
    | match_exprstates f source sourceK e m tf sl tk le dst a tmps cu
        hlink hfun htop hcont =>
      obtain ⟨innerDst, head, tail, innerA, innerTmps, hinner,
        hsl, hsub, hplug⟩ :=
          SimplExprproof.tr_top_leftcontext cu tprog htop rfl hctx
      subst sl
      cases hinner with
      | tr_top_base innerDst redex head innerA innerTmps htr =>
        cases htr with
        | tr_paren_val le r tycast ty innerStatements innerExpr temp
            innerTmps harg htemp =>
          obtain ⟨valueExpr, hstatements, htype, heval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu heval harg
          cases hstatements
          let le' : Clight.temp_env := PTree.set temp v le
          let target₂ : Clight.state :=
            .State tf .Sskip (SimplExprproof.Kseqlist tail tk) e le' m
          have hskip : Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (.Sset temp (.Ecast valueExpr tycast))
                  (SimplExprproof.Kseqlist tail tk)) e le m) E0
              (.State tf (.Sset temp (.Ecast valueExpr tycast))
                (SimplExprproof.Kseqlist tail tk) e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf (.Sset temp (.Ecast valueExpr tycast))
              (SimplExprproof.Kseqlist tail tk) e le m
          have hcastEval : Clight.eval_expr (tge tprog) e le m
              (.Ecast valueExpr tycast) v := by
            exact .eval_Ecast valueExpr tycast v₁ v heval
              (by simpa [← htype] using hcast)
          have hset : Clight.step1 (tge tprog)
              (.State tf (.Sset temp (.Ecast valueExpr tycast))
                (SimplExprproof.Kseqlist tail tk) e le m) E0 target₂ := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_set tf temp (.Ecast valueExpr tycast)
              (SimplExprproof.Kseqlist tail tk) e le m v hcastEval
          refine ⟨target₂,
            Or.inl (Smallstep.plus_two Clight.step1 hskip hset (by simp)), ?_⟩
          have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le' m
              dst (C (.Eval v ty)) ([] ++ tail) a tmps := by
            apply hplug
            · apply SimplExprproof.tr_val_gen
              · simp [Clight.typeof]
              · intro ge' e' le'' m' hagree
                exact .eval_Etempvar temp ty v (by
                  rw [hagree temp htemp]
                  exact PTree.gss temp v le)
            · intro id hid
              exact PTree.gso id temp v le (by
                intro heq
                subst id
                exact hid htemp)
            · rfl
          simpa [target₂] using
            (SimplExprproof.match_states.match_exprstates
              f (C (.Eval v ty)) k e m tf ([] ++ tail) tk le' dst a tmps
              cu hlink hfun hnewTop hcont)
        | tr_paren_effects le r tycast ty innerStatements innerExpr
            innerTmps innerA harg =>
          have hnil : head = [] :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu heval harg
          cases hnil
          let target₂ : Clight.state :=
            .State tf .Sskip (SimplExprproof.Kseqlist tail tk) e le m
          have hstar : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf .Sskip
                (SimplExprproof.Kseqlist ([] ++ tail) tk) e le m)
              E0 target₂ := by
            simpa [target₂] using
              (Smallstep.Star.refl (step := Clight.step1) (ge := tge tprog)
                target₂)
          have hc := SimplExprproof.leftcontext_size hctx
            (e₁ := Csyntax.expr.Eval v ty)
            (e₂ := .Eparen r tycast ty)
            (by simp [SimplExprproof.esize])
          have hdecrease : SimplExprproof.measure
              (.ExprState f (C (.Eval v ty)) k e m) <
              SimplExprproof.measure
                (.ExprState f (C (.Eparen r tycast ty)) k e m) := by
            simpa only [SimplExprproof.measure] using Nat.add_lt_add_right hc 1
          refine ⟨target₂, Or.inr ⟨hstar, hdecrease⟩, ?_⟩
          have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le m
              dst (C (.Eval v ty)) ([] ++ tail) a tmps := by
            apply hplug
            · exact .tr_val_effect le v ty innerA innerTmps
            · intro id hid
              rfl
            · rfl
          simpa [target₂] using
            (SimplExprproof.match_states.match_exprstates
              f (C (.Eval v ty)) k e m tf ([] ++ tail) tk le dst a tmps
              cu hlink hfun hnewTop hcont)
        | tr_paren_set le temp sd r tycast ty innerStatements innerExpr
            innerTmps innerA harg htemp =>
          obtain ⟨valueExpr, hstatements, htype, heval⟩ :=
            SimplExprproof.tr_simple_rvalue prog tprog TRANSL cu heval harg
          cases hstatements
          let le' : Clight.temp_env := PTree.set temp v le
          let rest : List Clight.statement :=
            do_set sd (.Etempvar temp ty)
          let target₂ : Clight.state :=
            .State tf .Sskip
              (SimplExprproof.Kseqlist (rest ++ tail) tk) e le' m
          have hskip : Clight.step1 (tge tprog)
              (.State tf .Sskip
                (.Kseq (.Sset temp (.Ecast valueExpr tycast))
                  (SimplExprproof.Kseqlist (rest ++ tail) tk)) e le m) E0
              (.State tf (.Sset temp (.Ecast valueExpr tycast))
                (SimplExprproof.Kseqlist (rest ++ tail) tk) e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf (.Sset temp (.Ecast valueExpr tycast))
              (SimplExprproof.Kseqlist (rest ++ tail) tk) e le m
          have hcastEval : Clight.eval_expr (tge tprog) e le m
              (.Ecast valueExpr tycast) v := by
            exact .eval_Ecast valueExpr tycast v₁ v heval
              (by simpa [← htype] using hcast)
          have hset : Clight.step1 (tge tprog)
              (.State tf (.Sset temp (.Ecast valueExpr tycast))
                (SimplExprproof.Kseqlist (rest ++ tail) tk) e le m)
              E0 target₂ := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_set tf temp (.Ecast valueExpr tycast)
              (SimplExprproof.Kseqlist (rest ++ tail) tk) e le m v hcastEval
          refine ⟨target₂,
            Or.inl (Smallstep.plus_two Clight.step1 hskip hset (by simp)), ?_⟩
          have hnewTop : tr_top cu.prog_comp_env (tge tprog) e le' m
              dst (C (.Eval v ty)) (rest ++ tail) a tmps := by
            apply hplug
            · exact .tr_val_set le' sd v ty (.Etempvar temp ty) innerA
                innerTmps (by simp [Clight.typeof]) (by
                  intro ge' e' le'' m' hagree
                  exact .eval_Etempvar temp ty v (by
                    rw [hagree temp htemp]
                    exact PTree.gss temp v le))
            · intro id hid
              exact PTree.gso id temp v le (by
                intro heq
                subst id
                exact hid htemp)
            · rfl
          simpa [target₂, SimplExprproof.Kseqlist_app] using
            (SimplExprproof.match_states.match_exprstates
              f (C (.Eval v ty)) k e m tf (rest ++ tail) tk le' dst a
              tmps cu hlink hfun hnewTop hcont)

end EstepSimulation

omit TRANSL in
private theorem simulate_sstep_do_1 [ExternalCalls]
    (f : Csyntax.function) (r : Csyntax.expr) (k : Csem.cont)
    (e : Csem.env) (m : Mem) {target : Clight.state}
    (hmatch : match_states prog tprog (.State f (.Sdo r) k e m) target) :
    simulation_result prog tprog (.State f (.Sdo r) k e m) E0
      (.ExprState f r (.Kdo k) e m) target := by
  cases hmatch with
  | match_regularstates f source k e m tf translated tk le cu hlink hfun
      hstmt hcont =>
      cases hstmt with
      | tr_do r translated hexpr =>
          cases hexpr with
          | tr_expr_stmt_intro sl a tmps htop =>
              refine ⟨Clight.state.State tf .Sskip (Kseqlist sl tk) e le m,
                Or.inr ⟨push_seq tprog tf sl tk e le m, ?_⟩, ?_⟩
              · simp [measure]
              · exact .match_exprstates f r (.Kdo k) e m tf sl tk le
                  .For_effects a tmps cu hlink hfun
                  (htop (tge tprog) e le m) (.match_Kdo _ k a tk hcont)

omit TRANSL in
private theorem simulate_sstep_do_2 [ExternalCalls]
    (f : Csyntax.function) (v : Val) (ty : Ctypes.type) (k : Csem.cont)
    (e : Csem.env) (m : Mem) {target : Clight.state}
    (hmatch : match_states prog tprog
      (.ExprState f (.Eval v ty) (.Kdo k) e m) target) :
    simulation_result prog tprog
      (.ExprState f (.Eval v ty) (.Kdo k) e m) E0
      (.State f .Sskip k e m) target := by
  cases hmatch with
  | match_exprstates f r sourceK e m tf sl tk le dest a tmps cu hlink
      hfun htop hcont =>
      cases hcont with
      | match_Kdo ce k a tk hregular =>
          cases htop with
          | tr_top_base dst r sl a tmps hbase =>
              cases hbase with
              | tr_val_effect le v ty any tmps =>
                  refine ⟨Clight.state.State tf .Sskip tk e le m,
                    Or.inr ⟨Smallstep.Star.refl _, ?_⟩, ?_⟩
                  · simp [measure, esize]
                  · exact .match_regularstates f .Sskip k e m tf .Sskip tk le
                      cu hlink hfun .tr_skip hregular

omit TRANSL in
private theorem simulate_sstep_seq [ExternalCalls]
    (f : Csyntax.function) (s₁ s₂ : Csyntax.statement) (k : Csem.cont)
    (e : Csem.env) (m : Mem) {target : Clight.state}
    (hmatch : match_states prog tprog (.State f (.Ssequence s₁ s₂) k e m)
      target) :
    simulation_result prog tprog (.State f (.Ssequence s₁ s₂) k e m) E0
      (.State f s₁ (.Kseq s₂ k) e m) target := by
  cases hmatch with
  | match_regularstates f source k e m tf translated tk le cu hlink hfun
      hstmt hcont =>
      cases hstmt with
      | tr_seq s₁ s₂ ts₁ ts₂ h₁ h₂ =>
          let target₂ : Clight.state := .State tf ts₁ (.Kseq ts₂ tk) e le m
          have hstep : Clight.step1 (tge tprog)
              (.State tf (.Ssequence ts₁ ts₂) tk e le m) E0 target₂ := by
            change Clight.step (tge tprog) (Clight.function_entry1 (tge tprog))
              _ E0 _
            exact .step_seq tf ts₁ ts₂ tk e le m
          exact ⟨target₂, Or.inl (Smallstep.plus_one Clight.step1 hstep),
            .match_regularstates f s₁ (.Kseq s₂ k) e m tf ts₁
              (.Kseq ts₂ tk) le cu hlink hfun h₁
              (.match_Kseq _ s₂ k ts₂ tk h₂ hcont)⟩

omit TRANSL in
private theorem simulate_sstep_skip_seq [ExternalCalls]
    (f : Csyntax.function) (s : Csyntax.statement) (k : Csem.cont)
    (e : Csem.env) (m : Mem) {target : Clight.state}
    (hmatch : match_states prog tprog (.State f .Sskip (.Kseq s k) e m)
      target) :
    simulation_result prog tprog (.State f .Sskip (.Kseq s k) e m) E0
      (.State f s k e m) target := by
  cases hmatch with
  | match_regularstates f source sourceK e m tf translated targetK le cu
      hlink hfun hstmt hcont =>
      cases hstmt
      cases hcont with
      | match_Kseq ce s k ts tk htranslated hregular =>
          let target₂ : Clight.state := .State tf ts tk e le m
          have hstep : Clight.step1 (tge tprog)
              (.State tf .Sskip (.Kseq ts tk) e le m) E0 target₂ := by
            change Clight.step (tge tprog) (Clight.function_entry1 (tge tprog))
              _ E0 _
            exact .step_skip_seq tf ts tk e le m
          exact ⟨target₂, Or.inl (Smallstep.plus_one Clight.step1 hstep),
            .match_regularstates f s k e m tf ts tk le cu hlink hfun
              htranslated hregular⟩

omit TRANSL in
private theorem simulate_sstep_continue_seq [ExternalCalls]
    (f : Csyntax.function) (s : Csyntax.statement) (k : Csem.cont)
    (e : Csem.env) (m : Mem) {target : Clight.state}
    (hmatch : match_states prog tprog (.State f .Scontinue (.Kseq s k) e m)
      target) :
    simulation_result prog tprog (.State f .Scontinue (.Kseq s k) e m) E0
      (.State f .Scontinue k e m) target := by
  cases hmatch with
  | match_regularstates f source sourceK e m tf translated targetK le cu
      hlink hfun hstmt hcont =>
      cases hstmt
      cases hcont with
      | match_Kseq ce s k ts tk htranslated hregular =>
          let target₂ : Clight.state := .State tf .Scontinue tk e le m
          have hstep : Clight.step1 (tge tprog)
              (.State tf .Scontinue (.Kseq ts tk) e le m) E0 target₂ := by
            change Clight.step (tge tprog) (Clight.function_entry1 (tge tprog))
              _ E0 _
            exact .step_continue_seq tf ts tk e le m
          exact ⟨target₂, Or.inl (Smallstep.plus_one Clight.step1 hstep),
            .match_regularstates f .Scontinue k e m tf .Scontinue tk le cu
              hlink hfun .tr_continue hregular⟩

omit TRANSL in
private theorem simulate_sstep_break_seq [ExternalCalls]
    (f : Csyntax.function) (s : Csyntax.statement) (k : Csem.cont)
    (e : Csem.env) (m : Mem) {target : Clight.state}
    (hmatch : match_states prog tprog (.State f .Sbreak (.Kseq s k) e m)
      target) :
    simulation_result prog tprog (.State f .Sbreak (.Kseq s k) e m) E0
      (.State f .Sbreak k e m) target := by
  cases hmatch with
  | match_regularstates f source sourceK e m tf translated targetK le cu
      hlink hfun hstmt hcont =>
      cases hstmt
      cases hcont with
      | match_Kseq ce s k ts tk htranslated hregular =>
          let target₂ : Clight.state := .State tf .Sbreak tk e le m
          have hstep : Clight.step1 (tge tprog)
              (.State tf .Sbreak (.Kseq ts tk) e le m) E0 target₂ := by
            change Clight.step (tge tprog) (Clight.function_entry1 (tge tprog))
              _ E0 _
            exact .step_break_seq tf ts tk e le m
          exact ⟨target₂, Or.inl (Smallstep.plus_one Clight.step1 hstep),
            .match_regularstates f .Sbreak k e m tf .Sbreak tk le cu
              hlink hfun .tr_break hregular⟩

omit TRANSL in
private theorem simulate_sstep_ifthenelse_1 [ExternalCalls]
    (f : Csyntax.function) (r : Csyntax.expr) (s₁ s₂ : Csyntax.statement)
    (k : Csem.cont) (e : Csem.env) (m : Mem) {target : Clight.state}
    (hmatch : match_states prog tprog
      (.State f (.Sifthenelse r s₁ s₂) k e m) target) :
    simulation_result prog tprog
      (.State f (.Sifthenelse r s₁ s₂) k e m) E0
      (.ExprState f r (.Kifthenelse s₁ s₂ k) e m) target := by
  cases hmatch with
  | match_regularstates f source sourceK e m tf translated tk le cu hlink
      hfun hstmt hcont =>
      cases hstmt with
      | tr_ifthenelse_empty r translated a hexpr =>
          cases hexpr with
          | tr_expression_intro sl a tmps htop =>
              let afterSeq : Clight.state :=
                .State tf (makeseq sl) (.Kseq .Sskip tk) e le m
              let target₂ : Clight.state :=
                .State tf .Sskip (Kseqlist sl (.Kseq .Sskip tk)) e le m
              have hstep : Clight.step1 (tge tprog)
                  (.State tf (.Ssequence (makeseq sl) .Sskip) tk e le m)
                  E0 afterSeq := by
                change Clight.step (tge tprog)
                  (Clight.function_entry1 (tge tprog)) _ E0 _
                exact .step_seq tf (makeseq sl) .Sskip tk e le m
              have hstar : Smallstep.Star Clight.step1 (tge tprog)
                  afterSeq E0 target₂ := push_seq tprog tf sl (.Kseq .Sskip tk)
                    e le m
              refine ⟨target₂, Or.inl (.left hstep hstar rfl), ?_⟩
              exact .match_exprstates f r (.Kifthenelse .Sskip .Sskip k) e m
                tf sl (.Kseq .Sskip tk) le .For_val a tmps cu hlink hfun
                (htop (tge tprog) e le m)
                (.match_Kifthenelse_empty _ a k tk hcont)
      | tr_ifthenelse r s₁ s₂ translated a ts₁ ts₂ hexpr h₁ h₂ =>
          cases hexpr with
          | tr_expression_intro sl a tmps htop =>
              let branch : Clight.statement := .Sifthenelse a ts₁ ts₂
              let afterSeq : Clight.state :=
                .State tf (makeseq sl) (.Kseq branch tk) e le m
              let target₂ : Clight.state :=
                .State tf .Sskip (Kseqlist sl (.Kseq branch tk)) e le m
              have hstep : Clight.step1 (tge tprog)
                  (.State tf (.Ssequence (makeseq sl) branch) tk e le m)
                  E0 afterSeq := by
                change Clight.step (tge tprog)
                  (Clight.function_entry1 (tge tprog)) _ E0 _
                exact .step_seq tf (makeseq sl) branch tk e le m
              have hstar : Smallstep.Star Clight.step1 (tge tprog)
                  afterSeq E0 target₂ := push_seq tprog tf sl (.Kseq branch tk)
                    e le m
              refine ⟨target₂, Or.inl (.left hstep hstar rfl), ?_⟩
              exact .match_exprstates f r (.Kifthenelse s₁ s₂ k) e m
                tf sl (.Kseq branch tk) le .For_val a tmps cu hlink hfun
                (htop (tge tprog) e le m)
                (.match_Kifthenelse_1 _ a s₁ s₂ k ts₁ ts₂ tk
                  h₁ h₂ hcont)

omit TRANSL in
/-- `SimplExprproof.tr_top_val_for_val_inv`. -/
theorem tr_top_val_for_val_inv {ce : composite_env} {e : Clight.env}
    {le : Clight.temp_env} {m : Mem} {v : Val} {ty : Ctypes.type}
    {sl : List Clight.statement} {a : Clight.expr} {tmps : List Ident}
    (htr : tr_top ce (tge tprog) e le m .For_val (.Eval v ty) sl a tmps) :
    sl = [] ∧ Clight.typeof a = ty ∧
      Clight.eval_expr (tge tprog) e le m a v := by
  cases htr with
  | tr_top_val_val v ty a tmps htype heval =>
      exact ⟨rfl, htype, heval⟩
  | tr_top_base dst r sl a tmps hbase =>
      cases hbase with
      | tr_val_value le v ty a tmps htype heval =>
          exact ⟨rfl, htype,
            heval (tge tprog) e le m (fun _ _ => rfl)⟩

/-- `SimplExprproof.alloc_variables_preserved`. -/
theorem alloc_variables_preserved {e : Csem.env} {m : Mem}
    {params : List (Ident × Ctypes.type)} {e' : Csem.env} {m' : Mem}
    (halloc : Csem.alloc_variables (ge prog) e m params e' m') :
    Clight.alloc_variables (tge tprog) e m params e' m' := by
  induction halloc with
  | alloc_variables_nil e m => exact .alloc_variables_nil e m
  | alloc_variables_cons e m id ty vars m₁ b₁ m₂ e₂ hmem htail ih =>
      refine Clight.alloc_variables.alloc_variables_cons
        e m id ty vars m₁ b₁ m₂ e₂ ?_ ih
      · rw [comp_env_preserved prog tprog TRANSL]
        exact hmem

/-- `SimplExprproof.bind_parameters_preserved`. -/
theorem bind_parameters_preserved {e : Csem.env} {m : Mem}
    {params : List (Ident × Ctypes.type)} {args : List Val} {m' : Mem}
    (hbind : Csem.bind_parameters (ge prog) e m params args m') :
    Clight.bind_parameters (tge tprog) e m params args m' := by
  induction hbind with
  | bind_parameters_nil m => exact .bind_parameters_nil m
  | bind_parameters_cons m id ty params v₁ args v₁' block m₁ m₂
      hget hassign htail ih =>
      refine Clight.bind_parameters.bind_parameters_cons
        m id ty params v₁ args block m₁ m₂ hget ?_ ih
      cases hassign with
        | assign_loc_value _ chunk _ hmode hvolatile hstore =>
            exact .assign_loc_value v₁ chunk m₁ hmode hstore
        | assign_loc_volatile _ chunk _ _ hmode hvolatile hstore =>
            cases hstore with
            | volatile_store_nonvol _ _ hblock hstore =>
                exact .assign_loc_value v₁ chunk m₁ hmode hstore
        | assign_loc_copy b' ofs' bytes _ hmode hsrc hdst hsep hload hstore =>
            rw [comp_env_preserved prog tprog TRANSL]
            exact .assign_loc_copy b' ofs' bytes m₁ hmode
              (fun _ => hsrc) (fun _ => hdst) hsep hload hstore

/-- `SimplExprproof.blocks_of_env_preserved`. -/
theorem blocks_of_env_preserved (e : Csem.env) :
    Clight.blocks_of_env (tge tprog) e = Csem.blocks_of_env (ge prog) e := by
  unfold Clight.blocks_of_env Csem.blocks_of_env
  congr 1
  funext binding
  unfold Clight.block_of_binding Csem.block_of_binding
  rw [comp_env_preserved prog tprog TRANSL]

/-- `SimplExprproof.sstep_simulation`. -/
theorem sstep_simulation [ExternalCalls]
    {source₁ : Csem.state} {trace : Trace} {source₂ : Csem.state}
    (hstep : Csem.sstep (ge prog) source₁ trace source₂)
    {target₁ : Clight.state}
    (hmatch : match_states prog tprog source₁ target₁) :
    ∃ target₂,
      (Smallstep.Plus Clight.step1 (tge tprog) target₁ trace target₂ ∨
        (Smallstep.Star Clight.step1 (tge tprog) target₁ trace target₂ ∧
          measure source₂ < measure source₁)) ∧
      match_states prog tprog source₂ target₂ := by
  cases hstep
  case step_do_1 f r k e m =>
    exact simulate_sstep_do_1 prog tprog f r k e m hmatch
  case step_do_2 f v ty k e m =>
    exact simulate_sstep_do_2 prog tprog f v ty k e m hmatch
  case step_seq f s₁ s₂ k e m =>
    exact simulate_sstep_seq prog tprog f s₁ s₂ k e m hmatch
  case step_skip_seq f s k e m =>
    exact simulate_sstep_skip_seq prog tprog f s k e m hmatch
  case step_continue_seq f s k e m =>
    exact simulate_sstep_continue_seq prog tprog f s k e m hmatch
  case step_break_seq f s k e m =>
    exact simulate_sstep_break_seq prog tprog f s k e m hmatch
  case step_ifthenelse_1 f r s₁ s₂ k e m =>
    exact simulate_sstep_ifthenelse_1 prog tprog f r s₁ s₂ k e m hmatch
  case step_ifthenelse_2 f v ty s₁ s₂ k e m b hbool =>
    cases hmatch with
    | match_exprstates f r sourceK e m tf sl tk le dest a tmps cu hlink
        hfun htop hcont =>
      cases hcont with
      | match_Kifthenelse_empty ce a k tk hregular =>
          obtain ⟨rfl, htype, heval⟩ :=
            tr_top_val_for_val_inv tprog htop
          let target₂ : Clight.state := .State tf .Sskip tk e le m
          have hskip : Clight.step1 (tge tprog)
              (.State tf .Sskip (.Kseq .Sskip tk) e le m) E0 target₂ := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf .Sskip tk e le m
          refine ⟨target₂,
            Or.inr ⟨Smallstep.star_one Clight.step1 hskip, ?_⟩, ?_⟩
          · simp [measure, esize]
          · cases b <;>
              exact .match_regularstates f .Sskip k e m tf .Sskip tk le
                cu hlink hfun .tr_skip hregular
      | match_Kifthenelse_1 ce a s₁ s₂ k ts₁ ts₂ tk hstmt₁ hstmt₂
          hregular =>
          obtain ⟨rfl, htype, heval⟩ :=
            tr_top_val_for_val_inv tprog htop
          let branch : Clight.statement := if b then ts₁ else ts₂
          let target₂ : Clight.state := .State tf branch tk e le m
          have hskip : Clight.step1 (tge tprog)
              (.State tf .Sskip (.Kseq (.Sifthenelse a ts₁ ts₂) tk)
                e le m) E0
              (.State tf (.Sifthenelse a ts₁ ts₂) tk e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_seq tf (.Sifthenelse a ts₁ ts₂) tk e le m
          have hif : Clight.step1 (tge tprog)
              (.State tf (.Sifthenelse a ts₁ ts₂) tk e le m) E0
              target₂ := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_ifthenelse tf a ts₁ ts₂ tk e le m v b heval
              (by simpa [htype] using hbool)
          refine ⟨target₂,
            Or.inl (Smallstep.plus_two Clight.step1 hskip hif (by simp)), ?_⟩
          cases b
          · exact .match_regularstates f s₂ k e m tf ts₂ tk le cu
              hlink hfun hstmt₂ hregular
          · exact .match_regularstates f s₁ k e m tf ts₁ tk le cu
              hlink hfun hstmt₁ hregular
  case step_while f x s k e m =>
    cases hmatch with
    | match_regularstates f source k e m tf translated tk le cu hlink hfun
        hstmt hcont =>
      cases hstmt
      case tr_while test ts hif hbody =>
        cases hif
        case tr_if_intro sl a tmps htop =>
          let loopBody : Clight.statement :=
            .Ssequence (makeseq (sl ++ [makeif a .Sskip .Sbreak])) ts
          let loopK : Clight.cont := .Kloop1 loopBody .Sskip tk
          let target₂ : Clight.state :=
            .State tf .Sskip
              (Kseqlist sl (.Kseq (makeif a .Sskip .Sbreak)
                (.Kseq ts loopK))) e le m
          have hloop : Clight.step1 (tge tprog)
              (.State tf (.Sloop loopBody .Sskip) tk e le m) E0
              (.State tf loopBody loopK e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_loop tf loopBody .Sskip tk e le m
          have hseq : Clight.step1 (tge tprog)
              (.State tf loopBody loopK e le m) E0
              (.State tf (makeseq (sl ++ [makeif a .Sskip .Sbreak]))
                (.Kseq ts loopK) e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_seq tf _ ts loopK e le m
          have hpush : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf (makeseq (sl ++ [makeif a .Sskip .Sbreak]))
                (.Kseq ts loopK) e le m) E0 target₂ := by
            dsimp [target₂]
            simpa [Kseqlist_app, Kseqlist] using
              (push_seq tprog tf (sl ++ [makeif a .Sskip .Sbreak])
                (.Kseq ts loopK) e le m)
          have htail : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf loopBody loopK e le m) E0 target₂ :=
            .step hseq hpush (by simp)
          refine ⟨target₂, Or.inl (.left hloop htail (by simp)), ?_⟩
          exact .match_exprstates f x (.Kwhile1 x s k) e m tf sl
            (.Kseq (makeif a .Sskip .Sbreak) (.Kseq ts loopK)) le
            .For_val a tmps cu hlink hfun (htop (tge tprog) e le m)
            (.match_Kwhile1 cu.prog_comp_env x s k
              (makeseq (sl ++ [makeif a .Sskip .Sbreak])) a ts tk
              (.tr_if_intro x .Sskip .Sbreak sl a tmps htop) hbody hcont)
  case step_while_false f v ty x s k e m hbool =>
    cases hmatch with
    | match_exprstates f r sourceK e m tf sl targetK le dest a tmps cu
        hlink hfun htop hcont =>
      cases hcont with
      | match_Kwhile1 ce r s k test a body tk hif hbody hregular =>
        obtain ⟨rfl, htype, heval⟩ :=
          tr_top_val_for_val_inv tprog htop
        let loopK : Clight.cont :=
          .Kloop1 (.Ssequence test body) .Sskip tk
        let target₂ : Clight.state := .State tf .Sskip tk e le m
        have hskip : Clight.step1 (tge tprog)
            (.State tf .Sskip
              (.Kseq (makeif a .Sskip .Sbreak) (.Kseq body loopK)) e le m)
            E0
            (.State tf (makeif a .Sskip .Sbreak) (.Kseq body loopK)
              e le m) := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_seq tf (makeif a .Sskip .Sbreak)
            (.Kseq body loopK) e le m
        have hmake : Smallstep.Star Clight.step1 (tge tprog)
            (.State tf (makeif a .Sskip .Sbreak) (.Kseq body loopK)
              e le m) E0
            (.State tf .Sbreak (.Kseq body loopK) e le m) :=
          step_makeif tprog heval (by simpa [htype] using hbool)
        have hbreakSeq : Clight.step1 (tge tprog)
            (.State tf .Sbreak (.Kseq body loopK) e le m) E0
            (.State tf .Sbreak loopK e le m) := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_break_seq tf body loopK e le m
        have hbreakLoop : Clight.step1 (tge tprog)
            (.State tf .Sbreak loopK e le m) E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_break_loop1 tf (.Ssequence test body) .Sskip tk
            e le m
        have htail : Smallstep.Star Clight.step1 (tge tprog)
            (.State tf (makeif a .Sskip .Sbreak) (.Kseq body loopK)
              e le m) E0 target₂ :=
          Smallstep.star_trans (t := E0) Clight.step1 hmake
            (Smallstep.star_two (t := E0) Clight.step1 hbreakSeq hbreakLoop
              (by simp))
            (by simp)
        refine ⟨target₂, Or.inl (.left hskip htail (by simp)), ?_⟩
        exact .match_regularstates f .Sskip k e m tf .Sskip tk le cu
          hlink hfun .tr_skip hregular
  case step_while_true f v ty x s k e m hbool =>
    cases hmatch with
    | match_exprstates f r sourceK e m tf sl targetK le dest a tmps cu
        hlink hfun htop hcont =>
      cases hcont with
      | match_Kwhile1 ce r s k test a body tk hif hbody hregular =>
        obtain ⟨rfl, htype, heval⟩ :=
          tr_top_val_for_val_inv tprog htop
        let loopK : Clight.cont :=
          .Kloop1 (.Ssequence test body) .Sskip tk
        let target₂ : Clight.state := .State tf body loopK e le m
        have hskip₁ : Clight.step1 (tge tprog)
            (.State tf .Sskip
              (.Kseq (makeif a .Sskip .Sbreak) (.Kseq body loopK)) e le m)
            E0
            (.State tf (makeif a .Sskip .Sbreak) (.Kseq body loopK)
              e le m) := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_seq tf (makeif a .Sskip .Sbreak)
            (.Kseq body loopK) e le m
        have hmake : Smallstep.Star Clight.step1 (tge tprog)
            (.State tf (makeif a .Sskip .Sbreak) (.Kseq body loopK)
              e le m) E0
            (.State tf .Sskip (.Kseq body loopK) e le m) :=
          step_makeif tprog heval (by simpa [htype] using hbool)
        have hskip₂ : Clight.step1 (tge tprog)
            (.State tf .Sskip (.Kseq body loopK) e le m) E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_seq tf body loopK e le m
        have htail : Smallstep.Star Clight.step1 (tge tprog)
            (.State tf (makeif a .Sskip .Sbreak) (.Kseq body loopK)
              e le m) E0 target₂ :=
          Smallstep.star_right Clight.step1 hmake hskip₂ (by simp)
        refine ⟨target₂, Or.inl (.left hskip₁ htail (by simp)), ?_⟩
        exact .match_regularstates f s (.Kwhile2 x s k) e m tf body
          loopK le cu hlink hfun hbody
          (.match_Kwhile2 cu.prog_comp_env x s k test body tk hif hbody
            hregular)
  case step_skip_or_continue_while f source x s k e m hkind =>
    cases hmatch with
    | match_regularstates f source sourceK e m tf translated tk le cu hlink
        hfun hstmt hcont =>
      have hkindTarget : translated = .Sskip ∨ translated = .Scontinue := by
        rcases hkind with hskip | hcontinue
        · subst source
          cases hstmt
          exact Or.inl rfl
        · subst source
          cases hstmt
          exact Or.inr rfl
      cases hcont with
      | match_Kwhile2 ce x s k test body tk hif hbody hregular =>
        let loopBody : Clight.statement := .Ssequence test body
        let target₂ : Clight.state :=
          .State tf (.Sloop loopBody .Sskip) tk e le m
        have hfirst : Clight.step1 (tge tprog)
            (.State tf translated (.Kloop1 loopBody .Sskip tk) e le m)
            E0 (.State tf .Sskip (.Kloop2 loopBody .Sskip tk) e le m) := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_or_continue_loop1 tf loopBody .Sskip tk e le m
            translated hkindTarget
        have hsecond : Clight.step1 (tge tprog)
            (.State tf .Sskip (.Kloop2 loopBody .Sskip tk) e le m)
            E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_loop2 tf loopBody .Sskip tk e le m
        refine ⟨target₂,
          Or.inl (Smallstep.plus_two Clight.step1 hfirst hsecond (by simp)), ?_⟩
        exact .match_regularstates f (.Swhile x s) k e m tf
          (.Sloop loopBody .Sskip) tk le cu hlink hfun
          (.tr_while x s test body hif hbody) hregular
  case step_break_while f x s k e m =>
    cases hmatch with
    | match_regularstates f source sourceK e m tf translated tk le cu hlink
        hfun hstmt hcont =>
      cases hstmt
      cases hcont with
      | match_Kwhile2 ce x s k test body tk hif hbody hregular =>
        let target₂ : Clight.state := .State tf .Sskip tk e le m
        have hstep : Clight.step1 (tge tprog)
            (.State tf .Sbreak
              (.Kloop1 (.Ssequence test body) .Sskip tk) e le m)
            E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_break_loop1 tf (.Ssequence test body) .Sskip tk
            e le m
        refine ⟨target₂, Or.inl (Smallstep.plus_one Clight.step1 hstep), ?_⟩
        exact .match_regularstates f .Sskip k e m tf .Sskip tk le cu
          hlink hfun .tr_skip hregular
  case step_for_start f init cond iter body k e m hnskip =>
    cases hmatch with
    | match_regularstates f source sourceK e m tf translated tk le cu hlink
        hfun hstmt hcont =>
      cases hstmt with
      | tr_for_1 cond iter body test titer tbody hif hiter hbody =>
          exact (hnskip rfl).elim
      | tr_for_2 init cond iter body test tinit titer tbody hn hif hinit
          hiter hbody =>
        let loop : Clight.statement :=
          .Sloop (.Ssequence test tbody) titer
        let target₂ : Clight.state :=
          .State tf tinit (.Kseq loop tk) e le m
        have hstep : Clight.step1 (tge tprog)
            (.State tf (.Ssequence tinit loop) tk e le m) E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_seq tf tinit loop tk e le m
        refine ⟨target₂, Or.inl (Smallstep.plus_one Clight.step1 hstep), ?_⟩
        exact .match_regularstates f init
          (.Kseq (.Sfor .Sskip cond iter body) k) e m tf tinit
          (.Kseq loop tk) le cu hlink hfun hinit
          (.match_Kseq cu.prog_comp_env (.Sfor .Sskip cond iter body) k
            loop tk (.tr_for_1 cond iter body test titer tbody hif hiter hbody)
            hcont)
  case step_for f cond iter body k e m =>
    cases hmatch with
    | match_regularstates f source sourceK e m tf translated tk le cu hlink
        hfun hstmt hcont =>
      cases hstmt with
      | tr_for_1 cond iter body test titer tbody hif hiter hbody =>
        cases hif with
        | tr_if_intro sl a tmps htop =>
          let loopBody : Clight.statement :=
            .Ssequence (makeseq (sl ++ [makeif a .Sskip .Sbreak])) tbody
          let loopK : Clight.cont := .Kloop1 loopBody titer tk
          let target₂ : Clight.state :=
            .State tf .Sskip
              (Kseqlist sl (.Kseq (makeif a .Sskip .Sbreak)
                (.Kseq tbody loopK))) e le m
          have hloop : Clight.step1 (tge tprog)
              (.State tf (.Sloop loopBody titer) tk e le m) E0
              (.State tf loopBody loopK e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_loop tf loopBody titer tk e le m
          have hseq : Clight.step1 (tge tprog)
              (.State tf loopBody loopK e le m) E0
              (.State tf (makeseq (sl ++ [makeif a .Sskip .Sbreak]))
                (.Kseq tbody loopK) e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_seq tf _ tbody loopK e le m
          have hpush : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf (makeseq (sl ++ [makeif a .Sskip .Sbreak]))
                (.Kseq tbody loopK) e le m) E0 target₂ := by
            dsimp [target₂]
            simpa [Kseqlist_app, Kseqlist] using
              (push_seq tprog tf (sl ++ [makeif a .Sskip .Sbreak])
                (.Kseq tbody loopK) e le m)
          have htail : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf loopBody loopK e le m) E0 target₂ :=
            .step hseq hpush (by simp)
          refine ⟨target₂, Or.inl (.left hloop htail (by simp)), ?_⟩
          exact .match_exprstates f cond (.Kfor2 cond iter body k) e m tf
            sl (.Kseq (makeif a .Sskip .Sbreak) (.Kseq tbody loopK)) le
            .For_val a tmps cu hlink hfun (htop (tge tprog) e le m)
            (.match_Kfor2 cu.prog_comp_env cond iter body k
              (makeseq (sl ++ [makeif a .Sskip .Sbreak])) a titer tbody tk
              (.tr_if_intro cond .Sskip .Sbreak sl a tmps htop) hiter hbody
              hcont)
      | tr_for_2 init cond iter body test tinit titer tbody hn hif hinit
          hiter hbody =>
        exact (hn rfl).elim
  case step_for_false f v ty cond iter body k e m hbool =>
    cases hmatch with
    | match_exprstates f r sourceK e m tf sl targetK le dest a tmps cu
        hlink hfun htop hcont =>
      cases hcont with
      | match_Kfor2 ce cond iter body k test a titer tbody tk hif hiter
          hbody hregular =>
        obtain ⟨rfl, htype, heval⟩ :=
          tr_top_val_for_val_inv tprog htop
        let loopK : Clight.cont :=
          .Kloop1 (.Ssequence test tbody) titer tk
        let target₂ : Clight.state := .State tf .Sskip tk e le m
        have hskip : Clight.step1 (tge tprog)
            (.State tf .Sskip
              (.Kseq (makeif a .Sskip .Sbreak) (.Kseq tbody loopK)) e le m)
            E0
            (.State tf (makeif a .Sskip .Sbreak) (.Kseq tbody loopK)
              e le m) := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_seq tf (makeif a .Sskip .Sbreak)
            (.Kseq tbody loopK) e le m
        have hmake : Smallstep.Star Clight.step1 (tge tprog)
            (.State tf (makeif a .Sskip .Sbreak) (.Kseq tbody loopK)
              e le m) E0
            (.State tf .Sbreak (.Kseq tbody loopK) e le m) :=
          step_makeif tprog heval (by simpa [htype] using hbool)
        have hbreakSeq : Clight.step1 (tge tprog)
            (.State tf .Sbreak (.Kseq tbody loopK) e le m) E0
            (.State tf .Sbreak loopK e le m) := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_break_seq tf tbody loopK e le m
        have hbreakLoop : Clight.step1 (tge tprog)
            (.State tf .Sbreak loopK e le m) E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_break_loop1 tf (.Ssequence test tbody) titer tk
            e le m
        have htail : Smallstep.Star Clight.step1 (tge tprog)
            (.State tf (makeif a .Sskip .Sbreak) (.Kseq tbody loopK)
              e le m) E0 target₂ :=
          Smallstep.star_trans (t := E0) Clight.step1 hmake
            (Smallstep.star_two (t := E0) Clight.step1 hbreakSeq hbreakLoop
              (by simp))
            (by simp)
        refine ⟨target₂, Or.inl (.left hskip htail (by simp)), ?_⟩
        exact .match_regularstates f .Sskip k e m tf .Sskip tk le cu
          hlink hfun .tr_skip hregular
  case step_for_true f v ty cond iter body k e m hbool =>
    cases hmatch with
    | match_exprstates f r sourceK e m tf sl targetK le dest a tmps cu
        hlink hfun htop hcont =>
      cases hcont with
      | match_Kfor2 ce cond iter body k test a titer tbody tk hif hiter
          hbody hregular =>
        obtain ⟨rfl, htype, heval⟩ :=
          tr_top_val_for_val_inv tprog htop
        let loopK : Clight.cont :=
          .Kloop1 (.Ssequence test tbody) titer tk
        let target₂ : Clight.state := .State tf tbody loopK e le m
        have hskip₁ : Clight.step1 (tge tprog)
            (.State tf .Sskip
              (.Kseq (makeif a .Sskip .Sbreak) (.Kseq tbody loopK)) e le m)
            E0
            (.State tf (makeif a .Sskip .Sbreak) (.Kseq tbody loopK)
              e le m) := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_seq tf (makeif a .Sskip .Sbreak)
            (.Kseq tbody loopK) e le m
        have hmake : Smallstep.Star Clight.step1 (tge tprog)
            (.State tf (makeif a .Sskip .Sbreak) (.Kseq tbody loopK)
              e le m) E0
            (.State tf .Sskip (.Kseq tbody loopK) e le m) :=
          step_makeif tprog heval (by simpa [htype] using hbool)
        have hskip₂ : Clight.step1 (tge tprog)
            (.State tf .Sskip (.Kseq tbody loopK) e le m) E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_seq tf tbody loopK e le m
        have htail : Smallstep.Star Clight.step1 (tge tprog)
            (.State tf (makeif a .Sskip .Sbreak) (.Kseq tbody loopK)
              e le m) E0 target₂ :=
          Smallstep.star_right Clight.step1 hmake hskip₂ (by simp)
        refine ⟨target₂, Or.inl (.left hskip₁ htail (by simp)), ?_⟩
        exact .match_regularstates f body (.Kfor3 cond iter body k) e m tf
          tbody loopK le cu hlink hfun hbody
          (.match_Kfor3 cu.prog_comp_env cond iter body k titer test tbody
            tk hif hiter hbody hregular)
  case step_skip_or_continue_for3 f source cond iter body k e m hkind =>
    cases hmatch with
    | match_regularstates f source sourceK e m tf translated tk le cu hlink
        hfun hstmt hcont =>
      have hkindTarget : translated = .Sskip ∨ translated = .Scontinue := by
        rcases hkind with hskip | hcontinue
        · subst source
          cases hstmt
          exact Or.inl rfl
        · subst source
          cases hstmt
          exact Or.inr rfl
      cases hcont with
      | match_Kfor3 ce cond iter body k titer test tbody tk hif hiter hbody
          hregular =>
        let loopBody : Clight.statement := .Ssequence test tbody
        let loopK : Clight.cont := .Kloop2 loopBody titer tk
        let target₂ : Clight.state := .State tf titer loopK e le m
        have hstep : Clight.step1 (tge tprog)
            (.State tf translated (.Kloop1 loopBody titer tk) e le m) E0
            target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_or_continue_loop1 tf loopBody titer tk e le m
            translated hkindTarget
        refine ⟨target₂, Or.inl (Smallstep.plus_one Clight.step1 hstep), ?_⟩
        exact .match_regularstates f iter (.Kfor4 cond iter body k) e m tf
          titer loopK le cu hlink hfun hiter
          (.match_Kfor4 cu.prog_comp_env cond iter body k titer test tbody
            tk hif hiter hbody hregular)
  case step_break_for3 f cond iter body k e m =>
    cases hmatch with
    | match_regularstates f source sourceK e m tf translated tk le cu hlink
        hfun hstmt hcont =>
      cases hstmt
      cases hcont with
      | match_Kfor3 ce cond iter body k titer test tbody tk hif hiter hbody
          hregular =>
        let target₂ : Clight.state := .State tf .Sskip tk e le m
        have hstep : Clight.step1 (tge tprog)
            (.State tf .Sbreak
              (.Kloop1 (.Ssequence test tbody) titer tk) e le m)
            E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_break_loop1 tf (.Ssequence test tbody) titer tk
            e le m
        refine ⟨target₂, Or.inl (Smallstep.plus_one Clight.step1 hstep), ?_⟩
        exact .match_regularstates f .Sskip k e m tf .Sskip tk le cu
          hlink hfun .tr_skip hregular
  case step_skip_for4 f cond iter body k e m =>
    cases hmatch with
    | match_regularstates f source sourceK e m tf translated tk le cu hlink
        hfun hstmt hcont =>
      cases hstmt
      cases hcont with
      | match_Kfor4 ce cond iter body k titer test tbody tk hif hiter hbody
          hregular =>
        let loopBody : Clight.statement := .Ssequence test tbody
        let target₂ : Clight.state :=
          .State tf (.Sloop loopBody titer) tk e le m
        have hstep : Clight.step1 (tge tprog)
            (.State tf .Sskip (.Kloop2 loopBody titer tk) e le m)
            E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_loop2 tf loopBody titer tk e le m
        refine ⟨target₂, Or.inl (Smallstep.plus_one Clight.step1 hstep), ?_⟩
        exact .match_regularstates f (.Sfor .Sskip cond iter body) k e m tf
          (.Sloop loopBody titer) tk le cu hlink hfun
          (.tr_for_1 cond iter body test titer tbody hif hiter hbody) hregular
  case step_return_0 f k e m m' hfree =>
    cases hmatch with
    | match_regularstates f source sourceK e m tf translated tk le cu hlink
        hfun hstmt hcont =>
      cases hstmt
      let target₂ : Clight.state :=
        .Returnstate .Vundef (Clight.call_cont tk) m'
      have hstep : Clight.step1 (tge tprog)
          (.State tf (.Sreturn none) tk e le m) E0 target₂ := by
        change Clight.step (tge tprog)
          (Clight.function_entry1 (tge tprog)) _ E0 _
        apply Clight.step.step_return_0 tf tk e le m m'
        rw [blocks_of_env_preserved prog tprog TRANSL]
        exact hfree
      refine ⟨target₂, Or.inl (Smallstep.plus_one Clight.step1 hstep), ?_⟩
      exact .match_returnstates .Vundef (Csem.call_cont k) m'
        (Clight.call_cont tk)
        (fun ce' => match_cont_call_cont prog tprog hcont ce')
  case step_return_1 f x k e m =>
    cases hmatch with
    | match_regularstates f source sourceK e m tf translated tk le cu hlink
        hfun hstmt hcont =>
      cases hstmt with
      | tr_return_some x translated a hexpr =>
        cases hexpr with
        | tr_expression_intro sl a tmps htop =>
          let returnStmt : Clight.statement := .Sreturn (some a)
          let afterSeq : Clight.state :=
            .State tf (makeseq sl) (.Kseq returnStmt tk) e le m
          let target₂ : Clight.state :=
            .State tf .Sskip (Kseqlist sl (.Kseq returnStmt tk)) e le m
          have hseq : Clight.step1 (tge tprog)
              (.State tf (.Ssequence (makeseq sl) returnStmt) tk e le m)
              E0 afterSeq := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_seq tf (makeseq sl) returnStmt tk e le m
          have hpush : Smallstep.Star Clight.step1 (tge tprog)
              afterSeq E0 target₂ :=
            push_seq tprog tf sl (.Kseq returnStmt tk) e le m
          refine ⟨target₂, Or.inl (.left hseq hpush (by simp)), ?_⟩
          exact .match_exprstates f x (.Kreturn k) e m tf sl
            (.Kseq returnStmt tk) le .For_val a tmps cu hlink hfun
            (htop (tge tprog) e le m)
            (.match_Kreturn cu.prog_comp_env k a tk hcont)
  case step_return_2 f v₁ ty k e m v₂ m' hcast hfree =>
    cases hmatch with
    | match_exprstates f r sourceK e m tf sl targetK le dest a tmps cu
        hlink hfun htop hcont =>
      cases hcont with
      | match_Kreturn ce k a tk hregular =>
        obtain ⟨rfl, htype, heval⟩ :=
          tr_top_val_for_val_inv tprog htop
        let target₂ : Clight.state :=
          .Returnstate v₂ (Clight.call_cont tk) m'
        have hskip : Clight.step1 (tge tprog)
            (.State tf .Sskip (.Kseq (.Sreturn (some a)) tk) e le m)
            E0 (.State tf (.Sreturn (some a)) tk e le m) := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_seq tf (.Sreturn (some a)) tk e le m
        have hreturn : Clight.step1 (tge tprog)
            (.State tf (.Sreturn (some a)) tk e le m) E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          apply Clight.step.step_return_1 tf a tk e le m v₁ v₂ m'
          · exact heval
          · simpa [htype, function_return_preserved hfun] using hcast
          · rw [blocks_of_env_preserved prog tprog TRANSL]
            exact hfree
        refine ⟨target₂,
          Or.inl (Smallstep.plus_two Clight.step1 hskip hreturn (by simp)), ?_⟩
        exact .match_returnstates v₂ (Csem.call_cont k) m'
          (Clight.call_cont tk)
          (fun ce' => match_cont_call_cont prog tprog hregular ce')
  case step_skip_call f k e m m' hcall hfree =>
    cases hmatch with
    | match_regularstates f source sourceK e m tf translated tk le cu hlink
        hfun hstmt hcont =>
      cases hstmt
      have htargetCall : Clight.is_call_cont tk := by
        cases hcont <;> simp [Csem.is_call_cont, Clight.is_call_cont] at hcall ⊢
      let target₂ : Clight.state := .Returnstate .Vundef tk m'
      have hstep : Clight.step1 (tge tprog)
          (.State tf .Sskip tk e le m) E0 target₂ := by
        change Clight.step (tge tprog)
          (Clight.function_entry1 (tge tprog)) _ E0 _
        apply Clight.step.step_skip_call tf tk e le m m' htargetCall
        rw [blocks_of_env_preserved prog tprog TRANSL]
        exact hfree
      refine ⟨target₂, Or.inl (Smallstep.plus_one Clight.step1 hstep), ?_⟩
      exact .match_returnstates .Vundef k m' tk
        (fun ce' => match_cont_is_call_cont prog tprog hcont hcall ce')
  case step_switch f x labels k e m =>
    cases hmatch with
    | match_regularstates f source sourceK e m tf translated tk le cu hlink
        hfun hstmt hcont =>
      cases hstmt with
      | tr_switch x labels translated a targetLabels hexpr hlabels =>
        cases hexpr with
        | tr_expression_intro sl a tmps htop =>
          let switchStmt : Clight.statement := .Sswitch a targetLabels
          let afterSeq : Clight.state :=
            .State tf (makeseq sl) (.Kseq switchStmt tk) e le m
          let target₂ : Clight.state :=
            .State tf .Sskip (Kseqlist sl (.Kseq switchStmt tk)) e le m
          have hseq : Clight.step1 (tge tprog)
              (.State tf (.Ssequence (makeseq sl) switchStmt) tk e le m)
              E0 afterSeq := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_seq tf (makeseq sl) switchStmt tk e le m
          have hpush : Smallstep.Star Clight.step1 (tge tprog)
              afterSeq E0 target₂ :=
            push_seq tprog tf sl (.Kseq switchStmt tk) e le m
          refine ⟨target₂, Or.inl (.left hseq hpush (by simp)), ?_⟩
          exact .match_exprstates f x (.Kswitch1 labels k) e m tf sl
            (.Kseq switchStmt tk) le .For_val a tmps cu hlink hfun
            (htop (tge tprog) e le m)
            (.match_Kswitch1 cu.prog_comp_env labels k a targetLabels tk
              hlabels hcont)
  case step_expr_switch f ty labels k e m v n hswitch =>
    cases hmatch with
    | match_exprstates f r sourceK e m tf sl targetK le dest a tmps cu
        hlink hfun htop hcont =>
      cases hcont with
      | match_Kswitch1 ce labels k a targetLabels tk hlabels hregular =>
        obtain ⟨rfl, htype, heval⟩ :=
          tr_top_val_for_val_inv tprog htop
        let selected : Clight.statement :=
          Clight.seq_of_labeled_statement
            (Clight.select_switch n targetLabels)
        let target₂ : Clight.state :=
          .State tf selected (.Kswitch tk) e le m
        have hskip : Clight.step1 (tge tprog)
            (.State tf .Sskip (.Kseq (.Sswitch a targetLabels) tk) e le m)
            E0 (.State tf (.Sswitch a targetLabels) tk e le m) := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_seq tf (.Sswitch a targetLabels) tk e le m
        have hswitchStep : Clight.step1 (tge tprog)
            (.State tf (.Sswitch a targetLabels) tk e le m) E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_switch tf a targetLabels tk e le m v n heval
            (by simpa [htype] using hswitch)
        refine ⟨target₂,
          Or.inl (Smallstep.plus_two Clight.step1 hskip hswitchStep (by simp)), ?_⟩
        exact .match_regularstates f
          (Csem.seq_of_labeled_statement (Csem.select_switch n labels))
          (.Kswitch2 k) e m tf selected (.Kswitch tk) le cu hlink hfun
          (tr_seq_of_labeled_statement
            (tr_select_switch hlabels))
          (.match_Kswitch2 cu.prog_comp_env k tk hregular)
  case step_skip_break_switch f source k e m hkind =>
    cases hmatch with
    | match_regularstates f source sourceK e m tf translated tk le cu hlink
        hfun hstmt hcont =>
      have hkindTarget : translated = .Sskip ∨ translated = .Sbreak := by
        rcases hkind with hskip | hbreak
        · subst source
          cases hstmt
          exact Or.inl rfl
        · subst source
          cases hstmt
          exact Or.inr rfl
      cases hcont with
      | match_Kswitch2 ce k tk hregular =>
        let target₂ : Clight.state := .State tf .Sskip tk e le m
        have hstep : Clight.step1 (tge tprog)
            (.State tf translated (.Kswitch tk) e le m) E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_break_switch tf translated tk e le m hkindTarget
        refine ⟨target₂, Or.inl (Smallstep.plus_one Clight.step1 hstep), ?_⟩
        exact .match_regularstates f .Sskip k e m tf .Sskip tk le cu
          hlink hfun .tr_skip hregular
  case step_continue_switch f k e m =>
    cases hmatch with
    | match_regularstates f source sourceK e m tf translated tk le cu hlink
        hfun hstmt hcont =>
      cases hstmt
      cases hcont with
      | match_Kswitch2 ce k tk hregular =>
        let target₂ : Clight.state := .State tf .Scontinue tk e le m
        have hstep : Clight.step1 (tge tprog)
            (.State tf .Scontinue (.Kswitch tk) e le m) E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_continue_switch tf tk e le m
        refine ⟨target₂, Or.inl (Smallstep.plus_one Clight.step1 hstep), ?_⟩
        exact .match_regularstates f .Scontinue k e m tf .Scontinue tk le
          cu hlink hfun .tr_continue hregular
  case step_label f label body k e m =>
    cases hmatch with
    | match_regularstates f source sourceK e m tf translated tk le cu hlink
        hfun hstmt hcont =>
      cases hstmt with
      | tr_label label body tbody hbody =>
        let target₂ : Clight.state := .State tf tbody tk e le m
        have hstep : Clight.step1 (tge tprog)
            (.State tf (.Slabel label tbody) tk e le m) E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_label tf label tbody tk e le m
        refine ⟨target₂, Or.inl (Smallstep.plus_one Clight.step1 hstep), ?_⟩
        exact .match_regularstates f body k e m tf tbody tk le cu hlink
          hfun hbody hcont
  case step_goto f label k e m sourceBody sourceK hfind =>
    cases hmatch with
    | match_regularstates f source currentK e m tf translated tk le cu hlink
        hfun hstmt hcont =>
      cases hstmt
      cases hfun with
      | tr_function_intro hbody hreturn hcallconv hparams hvars =>
        have hcallMatch : match_cont prog tprog cu.prog_comp_env
            (Csem.call_cont k) (Clight.call_cont tk) :=
          match_cont_call_cont prog tprog hcont cu.prog_comp_env
        have htranslated :=
          tr_find_label prog tprog cu.prog_comp_env label hbody hcallMatch
        rw [hfind] at htranslated
        obtain ⟨targetBody, targetK, hfindTarget, hbodyTarget,
          hcontTarget⟩ := htranslated
        let target₂ : Clight.state :=
          .State tf targetBody targetK e le m
        have hstep : Clight.step1 (tge tprog)
            (.State tf (.Sgoto label) tk e le m) E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_goto tf label tk e le m targetBody targetK hfindTarget
        refine ⟨target₂, Or.inl (Smallstep.plus_one Clight.step1 hstep), ?_⟩
        exact .match_regularstates f sourceBody sourceK e m tf targetBody
          targetK le cu hlink
          (.tr_function_intro f tf hbody hreturn hcallconv hparams hvars)
          hbodyTarget hcontTarget
  case step_internal_function f args k m e m₁ m₂ hnorepet halloc hbind =>
    cases hmatch with
    | match_callstates fd args sourceK m tfd tk cu hlink htrans hcont =>
      cases htrans with
      | tr_internal f tf hfun =>
        cases hfun with
        | tr_function_intro hbody hreturn hcallconv hparams hvars =>
          let le : Clight.temp_env := Clight.create_undef_temps tf.fn_temps
          let target₂ : Clight.state :=
            .State tf tf.fn_body tk e le m₂
          have hnorepetTarget :
              ListNorepet
                (Clight.var_names tf.fn_params ++ Clight.var_names tf.fn_vars) := by
            simpa [Clight.var_names, Csyntax.var_names, hparams, hvars] using
              hnorepet
          have hallocTarget : Clight.alloc_variables (tge tprog)
              Clight.empty_env m (tf.fn_params ++ tf.fn_vars) e m₁ := by
            simpa [Clight.empty_env, Csem.empty_env, hparams, hvars] using
              (alloc_variables_preserved prog tprog TRANSL halloc)
          have hbindTarget : Clight.bind_parameters (tge tprog)
              e m₁ tf.fn_params args m₂ := by
            simpa [hparams] using
              (bind_parameters_preserved prog tprog TRANSL hbind)
          have hentry : Clight.function_entry1 (tge tprog)
              tf args m e le m₂ :=
            .function_entry1_intro m₁ hnorepetTarget hallocTarget
              hbindTarget rfl
          have hstep : Clight.step1 (tge tprog)
              (.Callstate (.Internal tf) args tk m) E0 target₂ := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_internal_function tf args tk m e le m₂ hentry
          refine ⟨target₂,
            Or.inl (Smallstep.plus_one Clight.step1 hstep), ?_⟩
          exact .match_regularstates f f.fn_body k e m₂ tf tf.fn_body tk
            le cu hlink
            (.tr_function_intro f tf hbody hreturn hcallconv hparams hvars)
            hbody (hcont cu.prog_comp_env)
  case step_external_function _ ef targs tres cc args k m result m' hext =>
    cases hmatch with
    | match_callstates fd args sourceK m tfd tk cu hlink htrans hcont =>
      cases htrans
      let target₂ : Clight.state := .Returnstate result tk m'
      have hextTarget : external_call ef
          (Genv.to_senv (tge tprog).genv_genv) args m trace result m' :=
        external_call_symbols_preserved ef _ _ args m trace result m'
          (senv_preserved prog tprog TRANSL) hext
      have hstep : Clight.step1 (tge tprog)
          (.Callstate (.External ef targs tres cc) args tk m) trace
          target₂ := by
        change Clight.step (tge tprog)
          (Clight.function_entry1 (tge tprog)) _ trace _
        exact .step_external_function ef targs tres cc args tk m result
          trace m' hextTarget
      refine ⟨target₂, Or.inl (Smallstep.plus_one Clight.step1 hstep), ?_⟩
      exact .match_returnstates result k m' tk hcont
  case step_returnstate result f e context ty k m =>
    cases hmatch with
    | match_returnstates result sourceK m targetK hcont =>
      have hcall := hcont (PTree.empty _)
      cases hcall with
      | match_Kcall f e context ty k optid tf le sl tk a dest tmps cu ce
          hlink hfun hctx htop hcontExp =>
        let target₂ : Clight.state :=
          .State tf .Sskip (Kseqlist sl tk) e
            (Clight.set_opttemp optid result le) m
        have hstep : Clight.step1 (tge tprog)
            (.Returnstate result
              (.Kcall optid tf e le (Kseqlist sl tk)) m) E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_returnstate result optid tf e le (Kseqlist sl tk) m
        refine ⟨target₂,
          Or.inl (Smallstep.plus_one Clight.step1 hstep), ?_⟩
        exact .match_exprstates f (context (.Eval result ty)) k e m tf sl
          tk (Clight.set_opttemp optid result le) dest a tmps cu hlink hfun
          (htop result m) hcontExp
  case step_dowhile f x s k e m =>
    cases hmatch with
    | match_regularstates f source sourceK e m tf translated tk le cu hlink
        hfun hstmt hcont =>
      cases hstmt with
      | tr_dowhile x s test body hif hbody =>
        let target₂ : Clight.state :=
          .State tf body (.Kloop1 body test tk) e le m
        have hstep : Clight.step1 (tge tprog)
            (.State tf (.Sloop body test) tk e le m) E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_loop tf body test tk e le m
        refine ⟨target₂, Or.inl (Smallstep.plus_one Clight.step1 hstep), ?_⟩
        exact .match_regularstates f s (.Kdowhile1 x s k) e m tf body
          (.Kloop1 body test tk) le cu hlink hfun hbody
          (.match_Kdowhile1 cu.prog_comp_env x s k test body tk hif hbody
            hcont)
  case step_skip_or_continue_dowhile f source x s k e m hkind =>
    cases hmatch with
    | match_regularstates f source sourceK e m tf translated tk le cu hlink
        hfun hstmt hcont =>
      have hkindTarget : translated = .Sskip ∨ translated = .Scontinue := by
        rcases hkind with hskip | hcontinue
        · subst source
          cases hstmt
          exact Or.inl rfl
        · subst source
          cases hstmt
          exact Or.inr rfl
      cases hcont with
      | match_Kdowhile1 ce x s k test body tk hif hbody hregular =>
        cases hif with
        | tr_if_intro sl a tmps htop =>
          let loopK : Clight.cont :=
            .Kloop2 body
              (makeseq (sl ++ [makeif a .Sskip .Sbreak])) tk
          let target₂ : Clight.state :=
            .State tf .Sskip
              (Kseqlist sl (.Kseq (makeif a .Sskip .Sbreak) loopK)) e le m
          have hfirst : Clight.step1 (tge tprog)
              (.State tf translated
                (.Kloop1 body
                  (makeseq (sl ++ [makeif a .Sskip .Sbreak])) tk) e le m)
              E0
              (.State tf (makeseq (sl ++ [makeif a .Sskip .Sbreak]))
                loopK e le m) := by
            change Clight.step (tge tprog)
              (Clight.function_entry1 (tge tprog)) _ E0 _
            exact .step_skip_or_continue_loop1 tf body
              (makeseq (sl ++ [makeif a .Sskip .Sbreak])) tk e le m
              translated hkindTarget
          have hpush : Smallstep.Star Clight.step1 (tge tprog)
              (.State tf (makeseq (sl ++ [makeif a .Sskip .Sbreak]))
                loopK e le m) E0 target₂ := by
            dsimp [target₂, loopK]
            simpa [Kseqlist_app, Kseqlist] using
              (push_seq tprog tf (sl ++ [makeif a .Sskip .Sbreak])
                (.Kloop2 body
                  (makeseq (sl ++ [makeif a .Sskip .Sbreak])) tk) e le m)
          refine ⟨target₂, Or.inl (.left hfirst hpush (by simp)), ?_⟩
          exact .match_exprstates f x (.Kdowhile2 x s k) e m tf sl
            (.Kseq (makeif a .Sskip .Sbreak) loopK) le .For_val a tmps cu
            hlink hfun (htop (tge tprog) e le m)
            (.match_Kdowhile2 cu.prog_comp_env x s k
              (makeseq (sl ++ [makeif a .Sskip .Sbreak])) a body tk
              (.tr_if_intro x .Sskip .Sbreak sl a tmps htop) hbody hregular)
  case step_dowhile_false f v ty x s k e m hbool =>
    cases hmatch with
    | match_exprstates f r sourceK e m tf sl targetK le dest a tmps cu
        hlink hfun htop hcont =>
      cases hcont with
      | match_Kdowhile2 ce x s k test a body tk hif hbody hregular =>
        obtain ⟨rfl, htype, heval⟩ :=
          tr_top_val_for_val_inv tprog htop
        let loopK : Clight.cont := .Kloop2 body test tk
        let target₂ : Clight.state := .State tf .Sskip tk e le m
        have hskip : Clight.step1 (tge tprog)
            (.State tf .Sskip
              (.Kseq (makeif a .Sskip .Sbreak) loopK) e le m) E0
            (.State tf (makeif a .Sskip .Sbreak) loopK e le m) := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_seq tf (makeif a .Sskip .Sbreak) loopK e le m
        have hmake : Smallstep.Star Clight.step1 (tge tprog)
            (.State tf (makeif a .Sskip .Sbreak) loopK e le m) E0
            (.State tf .Sbreak loopK e le m) :=
          step_makeif tprog heval (by simpa [htype] using hbool)
        have hbreak : Clight.step1 (tge tprog)
            (.State tf .Sbreak loopK e le m) E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_break_loop2 tf body test tk e le m
        have htail : Smallstep.Star Clight.step1 (tge tprog)
            (.State tf (makeif a .Sskip .Sbreak) loopK e le m) E0
            target₂ :=
          Smallstep.star_right Clight.step1 hmake hbreak (by simp)
        refine ⟨target₂, Or.inl (.left hskip htail (by simp)), ?_⟩
        exact .match_regularstates f .Sskip k e m tf .Sskip tk le cu
          hlink hfun .tr_skip hregular
  case step_dowhile_true f v ty x s k e m hbool =>
    cases hmatch with
    | match_exprstates f r sourceK e m tf sl targetK le dest a tmps cu
        hlink hfun htop hcont =>
      cases hcont with
      | match_Kdowhile2 ce x s k test a body tk hif hbody hregular =>
        obtain ⟨rfl, htype, heval⟩ :=
          tr_top_val_for_val_inv tprog htop
        let loopK : Clight.cont := .Kloop2 body test tk
        let target₂ : Clight.state :=
          .State tf (.Sloop body test) tk e le m
        have hskip : Clight.step1 (tge tprog)
            (.State tf .Sskip
              (.Kseq (makeif a .Sskip .Sbreak) loopK) e le m) E0
            (.State tf (makeif a .Sskip .Sbreak) loopK e le m) := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_seq tf (makeif a .Sskip .Sbreak) loopK e le m
        have hmake : Smallstep.Star Clight.step1 (tge tprog)
            (.State tf (makeif a .Sskip .Sbreak) loopK e le m) E0
            (.State tf .Sskip loopK e le m) :=
          step_makeif tprog heval (by simpa [htype] using hbool)
        have hloop : Clight.step1 (tge tprog)
            (.State tf .Sskip loopK e le m) E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_skip_loop2 tf body test tk e le m
        have htail : Smallstep.Star Clight.step1 (tge tprog)
            (.State tf (makeif a .Sskip .Sbreak) loopK e le m) E0
            target₂ :=
          Smallstep.star_right Clight.step1 hmake hloop (by simp)
        refine ⟨target₂, Or.inl (.left hskip htail (by simp)), ?_⟩
        exact .match_regularstates f (.Sdowhile x s) k e m tf
          (.Sloop body test) tk le cu hlink hfun
          (.tr_dowhile x s test body hif hbody) hregular
  case step_break_dowhile f x s k e m =>
    cases hmatch with
    | match_regularstates f source sourceK e m tf translated tk le cu hlink
        hfun hstmt hcont =>
      cases hstmt
      cases hcont with
      | match_Kdowhile1 ce x s k test body tk hif hbody hregular =>
        let target₂ : Clight.state := .State tf .Sskip tk e le m
        have hstep : Clight.step1 (tge tprog)
            (.State tf .Sbreak (.Kloop1 body test tk) e le m) E0 target₂ := by
          change Clight.step (tge tprog)
            (Clight.function_entry1 (tge tprog)) _ E0 _
          exact .step_break_loop1 tf body test tk e le m
        refine ⟨target₂, Or.inl (Smallstep.plus_one Clight.step1 hstep), ?_⟩
        exact .match_regularstates f .Sskip k e m tf .Sskip tk le cu
          hlink hfun .tr_skip hregular

/-- `SimplExprproof.simulation`: every strategy step is simulated by the
    generated Clight code, with `measure` decreasing on silent stuttering. -/
theorem simulation [ExternalCalls]
    {source₁ : Csem.state} {trace : Trace} {source₂ : Csem.state}
    (hstep : Cstrategy.step (ge prog) source₁ trace source₂)
    {target₁ : Clight.state}
    (hmatch : match_states prog tprog source₁ target₁) :
    ∃ target₂,
      (Smallstep.Plus Clight.step1 (tge tprog) target₁ trace target₂ ∨
        (Smallstep.Star Clight.step1 (tge tprog) target₁ trace target₂ ∧
          measure source₂ < measure source₁)) ∧
      match_states prog tprog source₂ target₂ := by
  rcases hstep with hestep | hsstep
  · exact estep_simulation prog tprog TRANSL hestep hmatch
  · exact sstep_simulation prog tprog TRANSL hsstep hmatch

/-- `SimplExprproof.transl_initial_states`. -/
theorem transl_initial_states {source : Csem.state}
    (hinit : Csem.initial_state prog source) :
    ∃ target, Clight.initial_state tprog target ∧
      match_states prog tprog source target := by
  cases hinit with
  | initial_state_intro block fd m₀ hmem hsymbol hfind htype =>
      obtain ⟨cu, tfd, hfindTarget, htrans, hlink⟩ :=
        function_ptr_translated prog tprog TRANSL hfind
      refine ⟨Clight.state.Callstate tfd [] .Kstop m₀, ?_, ?_⟩
      · apply Clight.initial_state.initial_state_intro block tfd m₀
        · exact Genv.init_mem_match SimplExprspec.tr_fundef Eq prog
            TRANSL.1 hmem
        · change Genv.find_symbol (tge tprog).genv_genv
              tprog.prog_main = some block
          have hmain : tprog.prog_main = prog.prog_main := TRANSL.1.2.1
          rw [hmain, symbols_preserved prog tprog TRANSL]
          exact hsymbol
        · exact hfindTarget
        · rw [type_of_fundef_preserved htrans]
          exact htype
      · exact .match_callstates fd [] .Kstop m₀ tfd .Kstop cu hlink
          htrans (fun ce' => .match_Kstop ce')

omit TRANSL in
/-- `SimplExprproof.transl_final_states`. -/
theorem transl_final_states {source : Csem.state} {target : Clight.state}
    {result : Int32} (hmatch : match_states prog tprog source target)
    (hfinal : Csem.final_state source result) :
    Clight.final_state target result := by
  cases hfinal
  cases hmatch with
  | match_returnstates result k m tk hcont =>
      have hstop := hcont (PTree.empty composite)
      cases hstop
      exact .final_state_intro result _

/-- `SimplExprproof.transl_program_correct`. -/
theorem transl_program_correct [ExternalCalls] :
    Smallstep.ForwardSimulation (Cstrategy.semantics prog)
      (Clight.semantics1 tprog) := by
  apply Smallstep.forward_simulation_star_wf
    (senv_preserved prog tprog TRANSL).2.1 (match_states prog tprog)
    (fun _ hinit => transl_initial_states prog tprog TRANSL hinit)
    (fun _ _ _ hmatch hfinal => transl_final_states prog tprog hmatch hfinal)
    (fun source' source => measure source' < measure source)
    (InvImage.wf measure Nat.lt_wfRel.wf)
  intro source₁ trace source₂ hstep target₁ hmatch
  obtain ⟨target₂, hrun, hmatch₂⟩ :=
    simulation prog tprog TRANSL hstep hmatch
  have star_bridge : ∀ {s₁ t s₂},
      Smallstep.Star Clight.step1 (tge tprog) s₁ t s₂ →
      (Clight.semantics1 tprog).Star s₁ t s₂ := by
    intro s₁ t s₂ hstar
    induction hstar with
    | refl => exact .refl _
    | step hnext hrest htrace ih => exact .step hnext ih htrace
  refine ⟨target₂, ?_, hmatch₂⟩
  rcases hrun with hplus | ⟨hstar, hmeasure⟩
  · left
    cases hplus with
    | left hfirst htail htrace =>
      exact .left hfirst (star_bridge htail) htrace
  · exact Or.inr ⟨star_bridge hstar, hmeasure⟩

end Preservation

/-! ## Commutation with linking -/

/-- `SimplExprproof.TransfSimplExprLink`. -/
instance TransfSimplExprLink : TransfLink match_prog where
  transf_link := by
    intro p₁ p₂ tp₁ tp₂ p hlink hmatch₁ hmatch₂
    apply Ctypes.link_match_program_gen SimplExprspec.tr_fundef _
      hlink hmatch₁ hmatch₂
    intro ctx₁ ctx₂ f₁ tf₁ f₂ tf₂ f hsource htrans₁ htrans₂
    cases htrans₁ with
    | tr_internal fn₁ tfn₁ hfn₁ =>
        cases htrans₂ with
        | tr_internal fn₂ tfn₂ hfn₂ =>
            simp [link, Linker.link, Ctypes.link_fundef] at hsource
        | tr_external ef₂ args₂ res₂ cc₂ =>
            cases ef₂ <;>
              simp [link, Linker.link, Ctypes.link_fundef] at hsource
            next name sg =>
              cases hsource
              exact ⟨.Internal tfn₁, rfl,
                Or.inl (.tr_internal fn₁ tfn₁ hfn₁)⟩
    | tr_external ef₁ args₁ res₁ cc₁ =>
        cases htrans₂ with
        | tr_internal fn₂ tfn₂ hfn₂ =>
            cases ef₁ <;>
              simp [link, Linker.link, Ctypes.link_fundef] at hsource
            next name sg =>
              cases hsource
              exact ⟨.Internal tfn₂, rfl,
                Or.inr (.tr_internal fn₂ tfn₂ hfn₂)⟩
        | tr_external ef₂ args₂ res₂ cc₂ =>
            change Ctypes.link_fundef
              (.External ef₁ args₁ res₁ cc₁)
              (.External ef₂ args₂ res₂ cc₂) = some f at hsource
            simp only [Ctypes.link_fundef] at hsource
            split at hsource
            · rename_i heq
              rcases heq with ⟨rfl, rfl, rfl, rfl⟩
              cases hsource
              exact ⟨.External ef₁ args₁ res₁ cc₁,
                by simp [link, Linker.link, Ctypes.link_fundef],
                Or.inl (.tr_external ef₁ args₁ res₁ cc₁)⟩
            · contradiction

end SimplExprproof
end LCC
