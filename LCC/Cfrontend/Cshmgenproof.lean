/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/Cshmgenproof.v`.
-/
import LCC.Cfrontend.Cshmgen
import LCC.Cfrontend.Ctyping

namespace LCC
namespace Cshmgenproof

open Ctypes Cop Cshmgen Ctyping

/-! ## Relational specification of the transformation -/

inductive match_fundef (p : Clight.program) :
    Clight.fundef → Csharpminor.fundef → Prop where
  | match_fundef_internal (f tf) :
      transl_function p.prog_comp_env f = .ok tf →
      match_fundef p (.Internal f) (.Internal tf)
  | match_fundef_external (ef args res cc) :
      ef_sig ef = signature_of_type args res cc →
      match_fundef p (.External ef args res cc) (.External ef)

def match_varinfo (_v : Ctypes.type) (_tv : Unit) : Prop := True

def match_prog (p : Clight.program) (tp : Csharpminor.program) : Prop :=
  match_program_gen match_fundef match_varinfo p
    (Ctypes.program_of_program p) tp

theorem transf_program_match {p : Clight.program} {tp : Csharpminor.program}
    (htrans : transl_program p = .ok tp) : match_prog p tp := by
  unfold match_prog
  unfold transl_program at htrans
  apply match_transform_partial_program2 match_fundef match_varinfo
    (transl_fundef p.prog_comp_env) transl_globvar p
    (Ctypes.program_of_program p) tp htrans
  · intro id f tf hfun
    cases f with
    | Internal fn =>
        simp only [transl_fundef] at hfun
        obtain ⟨tfn, htfn, hret⟩ := Res.bind_inversion hfun
        cases hret
        exact .match_fundef_internal fn tfn htfn
    | External ef args res cc =>
        simp only [transl_fundef] at hfun
        split at hfun
        · rename_i hsig
          cases hfun
          exact .match_fundef_external ef args res cc hsig
        · contradiction
  · intro id v tv hvar
    simp [transl_globvar] at hvar
    trivial

/-! ## Properties of operations over types -/

theorem transl_fundef_sig1 {ce : Clight.program} {f : Clight.fundef}
    {tf : Csharpminor.fundef} {args : List Ctypes.type}
    {res : Ctypes.type} {cc : CallingConvention}
    (hmatch : match_fundef ce f tf)
    (hclass : classify_fun (Clight.type_of_fundef f) =
      .fun_case_f args res cc) :
    Csharpminor.funsig tf = signature_of_type args res cc := by
  cases hmatch with
  | match_fundef_internal fn tfn htrans =>
      unfold transl_function at htrans
      obtain ⟨body, hbody, hrest⟩ := Res.bind_inversion htrans
      obtain ⟨vars, hvars, hret⟩ := Res.bind_inversion hrest
      cases hret
      simp only [Clight.type_of_fundef, Clight.type_of_function,
        classify_fun] at hclass
      cases hclass
      simp [Csharpminor.funsig, signature_of_function, signature_of_type,
        type_of_params, List.map_map]
  | match_fundef_external ef targs tres cconv hsig =>
      simp only [Clight.type_of_fundef, classify_fun] at hclass
      cases hclass
      exact hsig

theorem transl_fundef_sig2 {ce : Clight.program} {f : Clight.fundef}
    {tf : Csharpminor.fundef} {args : List Ctypes.type}
    {res : Ctypes.type} {cc : CallingConvention}
    (hmatch : match_fundef ce f tf)
    (htype : Clight.type_of_fundef f = .Tfunction args res cc) :
    Csharpminor.funsig tf = signature_of_type args res cc := by
  apply transl_fundef_sig1 hmatch
  rw [htype]
  rfl

theorem transl_sizeof {cunit prog : Clight.program} {t : Ctypes.type}
    {sz : Int} (hlink : linkorder cunit prog)
    (hsize : Cshmgen.sizeof cunit.prog_comp_env t = .ok sz) :
    sz = Ctypes.sizeof prog.prog_comp_env t := by
  unfold Cshmgen.sizeof at hsize
  split at hsize
  · rename_i hcomplete
    cases hsize
    exact (Ctypes.sizeof_stable cunit.prog_comp_env prog.prog_comp_env
      hlink.2 t hcomplete).symm
  · contradiction

theorem transl_alignof {cunit prog : Clight.program} {t : Ctypes.type}
    {al : Int} (hlink : linkorder cunit prog)
    (halign : Cshmgen.alignof cunit.prog_comp_env t = .ok al) :
    al = Ctypes.alignof prog.prog_comp_env t := by
  unfold Cshmgen.alignof at halign
  split at halign
  · rename_i hcomplete
    cases halign
    exact (Ctypes.alignof_stable cunit.prog_comp_env prog.prog_comp_env
      hlink.2 t hcomplete).symm
  · contradiction

private theorem alignof_blockcopy_stable (env env' : composite_env)
    (hext : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co) (t : Ctypes.type)
    (hcomplete : complete_type env t = true) :
    alignof_blockcopy env t = alignof_blockcopy env' t := by
  cases t with
  | Tvoid => rfl
  | Tint sz sg a => cases sz <;> rfl
  | Tlong sg a => rfl
  | Tfloat sz a => cases sz <;> rfl
  | Tpointer t a => rfl
  | Tarray t n a =>
      simp only [complete_type] at hcomplete
      simp only [alignof_blockcopy]
      exact alignof_blockcopy_stable env env' hext t hcomplete
  | Tfunction args res cc => rfl
  | Tstruct id a =>
      simp only [complete_type] at hcomplete
      cases hget : PTree.get id env with
      | none => simp [hget] at hcomplete
      | some co =>
          have hget' := hext id co hget
          simp [alignof_blockcopy, hget, hget']
  | Tunion id a =>
      simp only [complete_type] at hcomplete
      cases hget : PTree.get id env with
      | none => simp [hget] at hcomplete
      | some co =>
          have hget' := hext id co hget
          simp [alignof_blockcopy, hget, hget']
termination_by sizeOf t

theorem transl_alignof_blockcopy {cunit prog : Clight.program}
    {t : Ctypes.type} {sz : Int} (hlink : linkorder cunit prog)
    (hsize : Cshmgen.sizeof cunit.prog_comp_env t = .ok sz) :
    sz = Ctypes.sizeof prog.prog_comp_env t ∧
      alignof_blockcopy cunit.prog_comp_env t =
        alignof_blockcopy prog.prog_comp_env t := by
  unfold Cshmgen.sizeof at hsize
  split at hsize
  · rename_i hcomplete
    cases hsize
    constructor
    · exact (Ctypes.sizeof_stable cunit.prog_comp_env prog.prog_comp_env
        hlink.2 t hcomplete).symm
    · exact alignof_blockcopy_stable cunit.prog_comp_env
        prog.prog_comp_env hlink.2 t hcomplete
  · contradiction

theorem union_field_offset_stable {cunit prog : Clight.program}
    {id : Ident} {co : composite} {f : Ident}
    (hlink : linkorder cunit prog)
    (hget : PTree.get id cunit.prog_comp_env = some co) :
    PTree.get id prog.prog_comp_env = some co ∧
      Ctypes.union_field_offset prog.prog_comp_env f co.co_members =
        Ctypes.union_field_offset cunit.prog_comp_env f co.co_members := by
  have hconsistent : composite_consistent cunit.prog_comp_env co :=
    Ctypes.build_composite_env_consistent cunit.prog_types
      cunit.prog_comp_env cunit.prog_comp_env_eq id co hget
  constructor
  · exact hlink.2 id co hget
  · exact Ctypes.union_field_offset_stable cunit.prog_comp_env
      prog.prog_comp_env hlink.2 f co.co_members
      hconsistent.co_consistent_complete

theorem field_offset_stable {cunit prog : Clight.program}
    {id : Ident} {co : composite} {f : Ident}
    (hlink : linkorder cunit prog)
    (hget : PTree.get id cunit.prog_comp_env = some co) :
    PTree.get id prog.prog_comp_env = some co ∧
      Ctypes.field_offset prog.prog_comp_env f co.co_members =
        Ctypes.field_offset cunit.prog_comp_env f co.co_members := by
  have hconsistent : composite_consistent cunit.prog_comp_env co :=
    Ctypes.build_composite_env_consistent cunit.prog_types
      cunit.prog_comp_env cunit.prog_comp_env_eq id co hget
  constructor
  · exact hlink.2 id co hget
  · exact Ctypes.field_offset_stable cunit.prog_comp_env
      prog.prog_comp_env hlink.2 f co.co_members
      hconsistent.co_consistent_complete

/-! ## Properties of labeled statements -/

private theorem transl_lbl_stmt_default {ce : composite_env}
    {tyret : Ctypes.type} {nbrk ncnt : Nat}
    {sl : Clight.labeled_statements} {tsl : Csharpminor.LblStmt}
    (htrans : transl_lbl_stmt ce tyret nbrk ncnt sl = .ok tsl) :
    transl_lbl_stmt ce tyret nbrk ncnt (Clight.select_switch_default sl) =
      .ok (Csharpminor.select_switch_default tsl) := by
  cases sl with
  | LSnil =>
      simp [transl_lbl_stmt] at htrans
      cases htrans
      rfl
  | LScons key body tail =>
      simp only [transl_lbl_stmt] at htrans
      obtain ⟨tbody, hbody, hrest⟩ := Res.bind_inversion htrans
      obtain ⟨ttail, htail, hret⟩ := Res.bind_inversion hrest
      cases hret
      cases key with
      | none => simp [Clight.select_switch_default,
          Csharpminor.select_switch_default, transl_lbl_stmt, hbody, htail]
      | some n =>
          simp only [Clight.select_switch_default,
            Csharpminor.select_switch_default]
          exact transl_lbl_stmt_default htail
termination_by sizeOf sl

private theorem transl_lbl_stmt_case {ce : composite_env}
    {tyret : Ctypes.type} {nbrk ncnt : Nat} (n : Int)
    {sl : Clight.labeled_statements} {tsl : Csharpminor.LblStmt}
    (htrans : transl_lbl_stmt ce tyret nbrk ncnt sl = .ok tsl) :
    match Clight.select_switch_case n sl with
    | none => Csharpminor.select_switch_case n tsl = none
    | some sl' => ∃ tsl',
        Csharpminor.select_switch_case n tsl = some tsl' ∧
          transl_lbl_stmt ce tyret nbrk ncnt sl' = .ok tsl' := by
  cases sl with
  | LSnil =>
      simp [transl_lbl_stmt] at htrans
      cases htrans
      rfl
  | LScons key body tail =>
      simp only [transl_lbl_stmt] at htrans
      obtain ⟨tbody, hbody, hrest⟩ := Res.bind_inversion htrans
      obtain ⟨ttail, htail, hret⟩ := Res.bind_inversion hrest
      cases hret
      cases key with
      | none =>
          simp only [Clight.select_switch_case,
            Csharpminor.select_switch_case]
          exact transl_lbl_stmt_case n htail
      | some key =>
          simp only [Clight.select_switch_case,
            Csharpminor.select_switch_case]
          by_cases heq : key = n
          · simp only [if_pos heq]
            exact ⟨_, rfl, by
              simp [transl_lbl_stmt, hbody, htail]⟩
          · simp only [if_neg heq]
            exact transl_lbl_stmt_case n htail
termination_by sizeOf sl

theorem transl_lbl_stmt_1 {ce : composite_env} {tyret : Ctypes.type}
    {nbrk ncnt : Nat} (n : Int) {sl : Clight.labeled_statements}
    {tsl : Csharpminor.LblStmt}
    (htrans : transl_lbl_stmt ce tyret nbrk ncnt sl = .ok tsl) :
    transl_lbl_stmt ce tyret nbrk ncnt (Clight.select_switch n sl) =
      .ok (Csharpminor.select_switch n tsl) := by
  have hcase := transl_lbl_stmt_case n htrans
  unfold Clight.select_switch Csharpminor.select_switch
  cases hs : Clight.select_switch_case n sl with
  | none =>
      simp only [hs] at hcase ⊢
      rw [hcase]
      exact transl_lbl_stmt_default htrans
  | some selected =>
      simp only [hs] at hcase ⊢
      obtain ⟨tselected, hselect, hselected⟩ := hcase
      rw [hselect]
      exact hselected

theorem transl_lbl_stmt_2 {ce : composite_env} {tyret : Ctypes.type}
    {nbrk ncnt : Nat} {sl : Clight.labeled_statements}
    {tsl : Csharpminor.LblStmt}
    (htrans : transl_lbl_stmt ce tyret nbrk ncnt sl = .ok tsl) :
    transl_statement ce tyret nbrk ncnt
        (Clight.seq_of_labeled_statement sl) =
      .ok (Csharpminor.seq_of_lbl_stmt tsl) := by
  cases sl with
  | LSnil =>
      simp [transl_lbl_stmt] at htrans
      cases htrans
      rfl
  | LScons key body tail =>
      simp only [transl_lbl_stmt] at htrans
      obtain ⟨tbody, hbody, hrest⟩ := Res.bind_inversion htrans
      obtain ⟨ttail, htail, hret⟩ := Res.bind_inversion hrest
      cases hret
      simp [Clight.seq_of_labeled_statement, Csharpminor.seq_of_lbl_stmt,
        transl_statement, hbody, transl_lbl_stmt_2 htail]
termination_by sizeOf sl

/-! ## Correctness of Csharpminor construction functions -/

section Constructors

variable (cunit prog : Clight.program)
variable (LINK : linkorder cunit prog)
variable (ge : Csharpminor.genv)

theorem make_intconst_correct (n : Int32) (e : Csharpminor.env)
    (le : Csharpminor.temp_env) (m : Mem) :
    Csharpminor.EvalExpr ge e le m (make_intconst n) (.Vint n) := by
  exact .eval_Econst rfl

theorem make_floatconst_correct (n : Float) (e : Csharpminor.env)
    (le : Csharpminor.temp_env) (m : Mem) :
    Csharpminor.EvalExpr ge e le m (make_floatconst n) (.Vfloat n) := by
  exact .eval_Econst rfl

theorem make_singleconst_correct (n : Float32') (e : Csharpminor.env)
    (le : Csharpminor.temp_env) (m : Mem) :
    Csharpminor.EvalExpr ge e le m (make_singleconst n) (.Vsingle n) := by
  exact .eval_Econst rfl

theorem make_longconst_correct (n : Int64) (e : Csharpminor.env)
    (le : Csharpminor.temp_env) (m : Mem) :
    Csharpminor.EvalExpr ge e le m (make_longconst n) (.Vlong n) := by
  exact .eval_Econst rfl

theorem make_ptrofsconst_correct (n : Int) (e : Csharpminor.env)
    (le : Csharpminor.temp_env) (m : Mem) :
    Csharpminor.EvalExpr ge e le m (make_ptrofsconst n)
      (Vptrofs (POfs.repr n)) := by
  simpa [make_ptrofsconst, Vptrofs, Archi.ptr64, POfs.to_int64_eq,
      POfs.repr]
    using make_longconst_correct ge (I64.repr n) e le m

theorem make_singleoffloat_correct {a : Csharpminor.Expr} {n : Float}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem}
    (heval : Csharpminor.EvalExpr ge e le m a (.Vfloat n)) :
    Csharpminor.EvalExpr ge e le m (make_singleoffloat a)
      (.Vsingle (Float.to_single n)) := by
  exact .eval_Eunop heval rfl

theorem make_floatofsingle_correct {a : Csharpminor.Expr} {n : Float32'}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem}
    (heval : Csharpminor.EvalExpr ge e le m a (.Vsingle n)) :
    Csharpminor.EvalExpr ge e le m (make_floatofsingle a)
      (.Vfloat (Float.of_single n)) := by
  exact .eval_Eunop heval rfl

theorem make_floatofint_correct {a : Csharpminor.Expr} {n : Int32}
    (sg : signedness) {e : Csharpminor.env} {le : Csharpminor.temp_env}
    {m : Mem} (heval : Csharpminor.EvalExpr ge e le m a (.Vint n)) :
    Csharpminor.EvalExpr ge e le m (make_floatofint a sg)
      (.Vfloat (cast_int_float sg n)) := by
  cases sg <;> exact .eval_Eunop heval rfl

private theorem of_optbool_vint_normalized {ob : Option Bool} {n : Int32}
    (h : Val.of_optbool ob = .Vint n) :
    (if I32.eq n I32.zero then I32.zero else I32.one) = n := by
  cases ob with
  | none => simp [Val.of_optbool] at h
  | some b => cases b <;> cases h <;> rfl

private theorem map_of_bool_vint_normalized {ob : Option Bool} {n : Int32}
    (h : ob.map Val.of_bool = some (.Vint n)) :
    (if I32.eq n I32.zero then I32.zero else I32.one) = n := by
  cases ob with
  | none => simp at h
  | some b => cases b <;> cases h <;> rfl

theorem make_cmpu_ne_zero_correct {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {a : Csharpminor.Expr}
    {n : Int32} (heval : Csharpminor.EvalExpr ge e le m a (.Vint n)) :
    Csharpminor.EvalExpr ge e le m (make_cmpu_ne_zero a)
      (.Vint (if I32.eq n I32.zero then I32.zero else I32.one)) := by
  have hdefault : Csharpminor.EvalExpr ge e le m
      (.Ebinop (.Ocmpu .Cne) a (make_intconst I32.zero))
      (.Vint (if I32.eq n I32.zero then I32.zero else I32.one)) := by
    apply Csharpminor.EvalExpr.eval_Ebinop heval
      (make_intconst_correct ge I32.zero e le m)
    cases hzero : I32.eq n I32.zero <;>
      simp [Cminor.eval_binop, Val.cmpu, Val.cmpu_bool, I32.cmpu,
        Val.of_optbool, Vtrue, Vfalse, hzero]
  cases a with
  | Ebinop op left right =>
      cases op <;> try exact hdefault
      case Ocmp c =>
        cases heval with
        | eval_Ebinop hleft hright hop =>
            have hsame := Csharpminor.EvalExpr.eval_Ebinop
              hleft hright hop
            change some (Val.of_optbool (Val.cmp_bool c _ _)) =
              some (.Vint n) at hop
            have hnorm := of_optbool_vint_normalized (Option.some.inj hop)
            simpa [make_cmpu_ne_zero, hnorm] using
              hsame
      case Ocmpu c =>
        cases heval with
        | eval_Ebinop hleft hright hop =>
            have hsame := Csharpminor.EvalExpr.eval_Ebinop
              hleft hright hop
            change some (Val.of_optbool
              (Val.cmpu_bool (Mem.valid_pointer m) c _ _)) =
                some (.Vint n) at hop
            have hnorm := of_optbool_vint_normalized (Option.some.inj hop)
            simpa [make_cmpu_ne_zero, hnorm] using
              hsame
      case Ocmpf c =>
        cases heval with
        | eval_Ebinop hleft hright hop =>
            have hsame := Csharpminor.EvalExpr.eval_Ebinop
              hleft hright hop
            change some (Val.of_optbool (Val.cmpf_bool c _ _)) =
              some (.Vint n) at hop
            have hnorm := of_optbool_vint_normalized (Option.some.inj hop)
            simpa [make_cmpu_ne_zero, hnorm] using
              hsame
      case Ocmpfs c =>
        cases heval with
        | eval_Ebinop hleft hright hop =>
            have hsame := Csharpminor.EvalExpr.eval_Ebinop
              hleft hright hop
            change some (Val.of_optbool (Val.cmpfs_bool c _ _)) =
              some (.Vint n) at hop
            have hnorm := of_optbool_vint_normalized (Option.some.inj hop)
            simpa [make_cmpu_ne_zero, hnorm] using
              hsame
      case Ocmpl c =>
        cases heval with
        | eval_Ebinop hleft hright hop =>
            have hsame := Csharpminor.EvalExpr.eval_Ebinop
              hleft hright hop
            change (Val.cmpl_bool c _ _).map Val.of_bool =
              some (.Vint n) at hop
            have hnorm := map_of_bool_vint_normalized hop
            simpa [make_cmpu_ne_zero, hnorm] using
              hsame
      case Ocmplu c =>
        cases heval with
        | eval_Ebinop hleft hright hop =>
            have hsame := Csharpminor.EvalExpr.eval_Ebinop
              hleft hright hop
            change (Val.cmplu_bool (Mem.valid_pointer m) c _ _).map
              Val.of_bool = some (.Vint n) at hop
            have hnorm := map_of_bool_vint_normalized hop
            simpa [make_cmpu_ne_zero, hnorm] using
              hsame
  | _ => exact hdefault

theorem make_cmpu_ne_zero_correct_ptr {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {a : Csharpminor.Expr}
    {b : Block} {i : Ptrofs}
    (_heval : Csharpminor.EvalExpr ge e le m a (.Vptr b i))
    (hptr : Archi.ptr64 = false)
    (_hvalid : Mem.weak_valid_pointer m b (POfs.unsigned i) = true) :
    Csharpminor.EvalExpr ge e le m (make_cmpu_ne_zero a) Vone := by
  simp [Archi.ptr64] at hptr

theorem make_cast_int_correct {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {a : Csharpminor.Expr}
    {n : Int32} (sz : intsize) (si : signedness)
    (heval : Csharpminor.EvalExpr ge e le m a (.Vint n)) :
    Csharpminor.EvalExpr ge e le m (make_cast_int a sz si)
      (.Vint (cast_int_int sz si n)) := by
  cases sz with
  | I8 => cases si <;> exact .eval_Eunop heval rfl
  | I16 => cases si <;> exact .eval_Eunop heval rfl
  | I32 => exact heval
  | IBool => exact make_cmpu_ne_zero_correct ge heval

theorem make_longofint_correct {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {a : Csharpminor.Expr}
    {n : Int32} (si : signedness)
    (heval : Csharpminor.EvalExpr ge e le m a (.Vint n)) :
    Csharpminor.EvalExpr ge e le m (make_longofint a si)
      (.Vlong (cast_int_long si n)) := by
  cases si <;> exact .eval_Eunop heval rfl

theorem make_cast_correct {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {a b : Csharpminor.Expr}
    {v : Val} {ty1 ty2 : Ctypes.type} {v' : Val}
    (hmake : make_cast ty1 ty2 a = .ok b)
    (heval : Csharpminor.EvalExpr ge e le m a v)
    (hcast : sem_cast v ty1 ty2 m = some v') :
    Csharpminor.EvalExpr ge e le m b v' := by
  cases hcase : classify_cast ty1 ty2 with
  | cast_case_pointer =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase, Archi.ptr64] at hcast
      all_goals cases hcast; exact heval
  | cast_case_i2i sz si =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase] at hcast
      cases hcast
      exact make_cast_int_correct ge sz si heval
  | cast_case_f2f =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase] at hcast
      cases hcast
      exact heval
  | cast_case_s2s =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase] at hcast
      cases hcast
      exact heval
  | cast_case_s2f =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase] at hcast
      cases hcast
      exact make_floatofsingle_correct ge heval
  | cast_case_f2s =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase] at hcast
      cases hcast
      exact make_singleoffloat_correct ge heval
  | cast_case_i2f si =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase] at hcast
      cases hcast
      exact make_floatofint_correct ge si heval
  | cast_case_i2s si =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase] at hcast
      cases hcast
      cases si <;> exact .eval_Eunop heval rfl
  | cast_case_f2i sz si =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase] at hcast
      rename_i f
      cases hc : cast_float_int si f with
      | none => simp [hc] at hcast
      | some n =>
          simp [hc] at hcast
          cases hcast
          apply make_cast_int_correct ge sz si
          cases si <;> apply Csharpminor.EvalExpr.eval_Eunop heval <;>
            simpa [Cminor.eval_unop, Val.intoffloat, Val.intuoffloat,
              cast_float_int] using hc
  | cast_case_s2i sz si =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase] at hcast
      rename_i f
      cases hc : cast_single_int si f with
      | none => simp [hc] at hcast
      | some n =>
          simp [hc] at hcast
          cases hcast
          apply make_cast_int_correct ge sz si
          cases si <;> apply Csharpminor.EvalExpr.eval_Eunop heval <;>
            simpa [Cminor.eval_unop, Val.intofsingle, Val.intuofsingle,
              cast_single_int] using hc
  | cast_case_l2l =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase] at hcast
      cases hcast
      exact heval
  | cast_case_i2l si =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase] at hcast
      cases hcast
      exact make_longofint_correct ge si heval
  | cast_case_l2i sz si =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase] at hcast
      cases hcast
      apply make_cast_int_correct ge sz si
      exact .eval_Eunop heval rfl
  | cast_case_l2f si =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase] at hcast
      cases hcast
      cases si <;> exact .eval_Eunop heval rfl
  | cast_case_l2s si =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase] at hcast
      cases hcast
      cases si <;> exact .eval_Eunop heval rfl
  | cast_case_f2l si =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase] at hcast
      rename_i f
      cases hc : cast_float_long si f with
      | none => simp [hc] at hcast
      | some n =>
          simp [hc] at hcast
          cases hcast
          cases si <;> apply Csharpminor.EvalExpr.eval_Eunop heval <;>
            simpa [Cminor.eval_unop, Val.longoffloat, Val.longuoffloat,
              cast_float_long] using hc
  | cast_case_s2l si =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase] at hcast
      rename_i f
      cases hc : cast_single_long si f with
      | none => simp [hc] at hcast
      | some n =>
          simp [hc] at hcast
          cases hcast
          cases si <;> apply Csharpminor.EvalExpr.eval_Eunop heval <;>
            simpa [Cminor.eval_unop, Val.longofsingle, Val.longuofsingle,
              cast_single_long] using hc
  | cast_case_i2bool =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase, Archi.ptr64] at hcast
      cases hcast
      exact make_cmpu_ne_zero_correct ge heval
  | cast_case_l2bool =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v with
      | Vundef => simp [sem_cast, hcase] at hcast
      | Vint n => simp [sem_cast, hcase] at hcast
      | Vfloat f => simp [sem_cast, hcase] at hcast
      | Vsingle f => simp [sem_cast, hcase] at hcast
      | Vlong n =>
        simp [sem_cast, hcase] at hcast
        cases hcast
        apply Csharpminor.EvalExpr.eval_Ebinop heval
          (make_longconst_correct ge I64.zero e le m)
        cases hzero : I64.eq n I64.zero <;>
          simp [Cminor.eval_binop, Val.cmplu, Val.cmplu_bool, I64.cmpu,
            Val.of_bool, Vtrue, Vfalse, hzero]
      | Vptr block ofs =>
        simp [sem_cast, hcase, Archi.ptr64] at hcast
        rcases hcast with ⟨hweak, hv'⟩
        cases hv'
        have hweak' : Val.weak_valid_ptr (Mem.valid_pointer m) block
            (POfs.unsigned ofs) = true := by
          simpa [Val.weak_valid_ptr, Mem.weak_valid_pointer] using hweak
        apply Csharpminor.EvalExpr.eval_Ebinop heval
          (make_longconst_correct ge I64.zero e le m)
        simp [Cminor.eval_binop, Val.cmplu, Val.cmplu_bool, Archi.ptr64,
          hweak', Val.cmp_different_blocks, Val.of_bool, I64.eq_true,
          Vone, Vtrue]
  | cast_case_f2bool =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase] at hcast
      rename_i f
      cases hcast
      apply Csharpminor.EvalExpr.eval_Ebinop heval
        (make_floatconst_correct ge Float.zero e le m)
      cases hzero : Float.cmp .Ceq f Float.zero <;>
        simp [Cminor.eval_binop, Val.cmpf, Val.cmpf_bool, Val.of_optbool,
          Float.cmp_ne_eq, Vtrue, Vfalse, hzero]
  | cast_case_s2bool =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase] at hcast
      rename_i f
      cases hcast
      apply Csharpminor.EvalExpr.eval_Ebinop heval
        (make_singleconst_correct ge Float32'.zero e le m)
      cases hzero : Float32'.cmp .Ceq f Float32'.zero <;>
        simp [Cminor.eval_binop, Val.cmpfs, Val.cmpfs_bool, Val.of_optbool,
          Float32'.cmp_ne_eq, Vtrue, Vfalse, hzero]
  | cast_case_struct id1 id2 =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase] at hcast
      exact hcast.2 ▸ heval
  | cast_case_union id1 id2 =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      cases v <;> simp [sem_cast, hcase] at hcast
      exact hcast.2 ▸ heval
  | cast_case_void =>
      simp only [make_cast, hcase] at hmake
      cases hmake
      simp [sem_cast, hcase] at hcast
      cases hcast
      exact heval
  | cast_case_default =>
      simp [make_cast, hcase] at hmake

private theorem normalized_bool_of_val (q : Bool) :
    Val.bool_of_val
      (.Vint (if q then I32.zero else I32.one)) (!q) := by
  cases q with
  | false =>
      simpa [I32.eq_false _ _ I32.one_not_zero] using
        (Val.bool_of_val.bool_of_val_int I32.one)
  | true =>
      simpa [I32.eq_true] using
        (Val.bool_of_val.bool_of_val_int I32.zero)

theorem make_boolean_correct {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {a : Csharpminor.Expr}
    {v : Val} {ty : Ctypes.type} {b : Bool}
    (heval : Csharpminor.EvalExpr ge e le m a v)
    (hbool : bool_val v ty m = some b) :
    ∃ vb, Csharpminor.EvalExpr ge e le m (make_boolean a ty) vb ∧
      Val.bool_of_val vb b := by
  cases hclass : classify_bool ty with
  | bool_case_i =>
      cases v with
      | Vint n =>
          simp only [bool_val, hclass] at hbool
          change some (!(I32.eq n I32.zero)) = some b at hbool
          have hb : (!(I32.eq n I32.zero)) = b := Option.some.inj hbool
          refine ⟨.Vint (if I32.eq n I32.zero then I32.zero else I32.one),
            ?_, ?_⟩
          · simpa [make_boolean, hclass] using
              make_cmpu_ne_zero_correct ge heval
          · rw [← hb]
            exact normalized_bool_of_val (I32.eq n I32.zero)
      | Vptr block ofs => simp [bool_val, hclass, Archi.ptr64] at hbool
      | _ => simp [bool_val, hclass] at hbool
  | bool_case_l =>
      cases v with
      | Vlong n =>
          simp only [bool_val, hclass] at hbool
          change some (!(I64.eq n I64.zero)) = some b at hbool
          have hb : (!(I64.eq n I64.zero)) = b := Option.some.inj hbool
          refine ⟨.Vint (if I64.eq n I64.zero then I32.zero else I32.one),
            ?_, ?_⟩
          · simp only [make_boolean, hclass]
            apply Csharpminor.EvalExpr.eval_Ebinop heval
              (make_longconst_correct ge I64.zero e le m)
            cases hzero : I64.eq n I64.zero <;>
              simp [Cminor.eval_binop, Val.cmplu, Val.cmplu_bool, I64.cmpu,
                Val.of_bool, Vtrue, Vfalse, hzero]
          · rw [← hb]
            exact normalized_bool_of_val (I64.eq n I64.zero)
      | Vptr block ofs =>
          simp [bool_val, hclass, Archi.ptr64] at hbool
          rcases hbool with ⟨hweak, rfl⟩
          refine ⟨Vone, ?_, ?_⟩
          · simp only [make_boolean, hclass]
            have hweak' : Val.weak_valid_ptr (Mem.valid_pointer m) block
                (POfs.unsigned ofs) = true := by
              simpa [Val.weak_valid_ptr, Mem.weak_valid_pointer] using hweak
            apply Csharpminor.EvalExpr.eval_Ebinop heval
              (make_longconst_correct ge I64.zero e le m)
            simp [Cminor.eval_binop, Val.cmplu, Val.cmplu_bool, Archi.ptr64,
              hweak', Val.cmp_different_blocks, Val.of_bool, I64.eq_true,
              Vone, Vtrue]
          · simpa [Vone] using normalized_bool_of_val false
      | _ => simp [bool_val, hclass] at hbool
  | bool_case_f =>
      cases v with
      | Vfloat f =>
          simp only [bool_val, hclass] at hbool
          change some (!(Float.cmp .Ceq f Float.zero)) = some b at hbool
          have hb : (!(Float.cmp .Ceq f Float.zero)) = b :=
            Option.some.inj hbool
          refine ⟨.Vint (if Float.cmp .Ceq f Float.zero then
              I32.zero else I32.one), ?_, ?_⟩
          · simp only [make_boolean, hclass]
            apply Csharpminor.EvalExpr.eval_Ebinop heval
              (make_floatconst_correct ge Float.zero e le m)
            cases hzero : Float.cmp .Ceq f Float.zero <;>
              simp [Cminor.eval_binop, Val.cmpf, Val.cmpf_bool,
                Val.of_optbool, Float.cmp_ne_eq, Vtrue, Vfalse, hzero]
          · rw [← hb]
            exact normalized_bool_of_val (Float.cmp .Ceq f Float.zero)
      | _ => simp [bool_val, hclass] at hbool
  | bool_case_s =>
      cases v with
      | Vsingle f =>
          simp only [bool_val, hclass] at hbool
          change some (!(Float32'.cmp .Ceq f Float32'.zero)) =
            some b at hbool
          have hb : (!(Float32'.cmp .Ceq f Float32'.zero)) = b :=
            Option.some.inj hbool
          refine ⟨.Vint (if Float32'.cmp .Ceq f Float32'.zero then
              I32.zero else I32.one), ?_, ?_⟩
          · simp only [make_boolean, hclass]
            apply Csharpminor.EvalExpr.eval_Ebinop heval
              (make_singleconst_correct ge Float32'.zero e le m)
            cases hzero : Float32'.cmp .Ceq f Float32'.zero <;>
              simp [Cminor.eval_binop, Val.cmpfs, Val.cmpfs_bool,
                Val.of_optbool, Float32'.cmp_ne_eq, Vtrue, Vfalse, hzero]
          · rw [← hb]
            exact normalized_bool_of_val
              (Float32'.cmp .Ceq f Float32'.zero)
      | _ => simp [bool_val, hclass] at hbool
  | bool_default => simp [bool_val, hclass] at hbool

theorem make_neg_correct {a c : Csharpminor.Expr} {tya : Ctypes.type}
    {va v : Val} {e : Csharpminor.env} {le : Csharpminor.temp_env}
    {m : Mem} (hsem : sem_neg va tya = some v)
    (hmake : make_neg a tya = .ok c)
    (heval : Csharpminor.EvalExpr ge e le m a va) :
    Csharpminor.EvalExpr ge e le m c v := by
  cases hclass : classify_neg tya <;>
    simp only [make_neg, hclass] at hmake
  all_goals try contradiction
  all_goals cases hmake
  all_goals cases va <;> simp [sem_neg, hclass] at hsem
  all_goals cases hsem
  all_goals exact .eval_Eunop heval rfl

theorem make_absfloat_correct {a c : Csharpminor.Expr}
    {tya : Ctypes.type} {va v : Val} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem}
    (hsem : sem_absfloat va tya = some v)
    (hmake : make_absfloat a tya = .ok c)
    (heval : Csharpminor.EvalExpr ge e le m a va) :
    Csharpminor.EvalExpr ge e le m c v := by
  cases hclass : classify_neg tya with
  | neg_case_i sg =>
      simp only [make_absfloat, hclass] at hmake
      cases hmake
      cases va <;> simp [sem_absfloat, hclass] at hsem
      cases hsem
      apply Csharpminor.EvalExpr.eval_Eunop
        (make_floatofint_correct ge sg heval)
      rfl
  | neg_case_f =>
      simp only [make_absfloat, hclass] at hmake
      cases hmake
      cases va <;> simp [sem_absfloat, hclass] at hsem
      cases hsem
      exact .eval_Eunop heval rfl
  | neg_case_s =>
      simp only [make_absfloat, hclass] at hmake
      cases hmake
      cases va <;> simp [sem_absfloat, hclass] at hsem
      cases hsem
      apply Csharpminor.EvalExpr.eval_Eunop
        (make_floatofsingle_correct ge heval)
      rfl
  | neg_case_l sg =>
      simp only [make_absfloat, hclass] at hmake
      cases sg with
      | Signed =>
          cases hmake
          cases va <;> simp [sem_absfloat, hclass] at hsem
          cases hsem
          exact .eval_Eunop (.eval_Eunop heval rfl) rfl
      | Unsigned =>
          cases hmake
          cases va <;> simp [sem_absfloat, hclass] at hsem
          cases hsem
          exact .eval_Eunop (.eval_Eunop heval rfl) rfl
  | neg_default => simp [make_absfloat, hclass] at hmake

theorem make_notbool_correct {a c : Csharpminor.Expr}
    {tya : Ctypes.type} {va v : Val} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem}
    (hsem : sem_notbool va tya m = some v)
    (hmake : make_notbool a tya = .ok c)
    (heval : Csharpminor.EvalExpr ge e le m a va) :
    Csharpminor.EvalExpr ge e le m c v := by
  cases hclass : classify_bool tya with
  | bool_case_i =>
      simp only [make_notbool, hclass] at hmake
      cases hmake
      cases va with
      | Vint n =>
          simp only [sem_notbool, bool_val, hclass] at hsem
          simp only [Option.map_some, Bool.not_not] at hsem
          change some (Val.of_bool (I32.eq n I32.zero)) = some v at hsem
          have hv := Option.some.inj hsem
          rw [← hv]
          apply Csharpminor.EvalExpr.eval_Ebinop heval
            (make_intconst_correct ge I32.zero e le m)
          cases hzero : I32.eq n I32.zero <;>
            simp [Cminor.eval_binop, Val.cmpu, Val.cmpu_bool, I32.cmpu,
              Val.of_optbool, Val.of_bool, Vtrue, Vfalse, hzero]
      | Vptr block ofs =>
          simp [sem_notbool, bool_val, hclass, Archi.ptr64] at hsem
      | _ => simp [sem_notbool, bool_val, hclass] at hsem
  | bool_case_l =>
      simp only [make_notbool, hclass] at hmake
      cases hmake
      cases va with
      | Vlong n =>
          simp only [sem_notbool, bool_val, hclass] at hsem
          simp only [Option.map_some, Bool.not_not] at hsem
          change some (Val.of_bool (I64.eq n I64.zero)) = some v at hsem
          have hv := Option.some.inj hsem
          rw [← hv]
          apply Csharpminor.EvalExpr.eval_Ebinop heval
            (make_longconst_correct ge I64.zero e le m)
          simp [Cminor.eval_binop, Val.cmplu, Val.cmplu_bool, I64.cmpu,
            Val.of_bool, Vtrue, Vfalse]
      | Vptr block ofs =>
          simp [sem_notbool, bool_val, hclass, Archi.ptr64] at hsem
          rcases hsem with ⟨hweak, hv⟩
          have hweak' : Val.weak_valid_ptr (Mem.valid_pointer m) block
              (POfs.unsigned ofs) = true := by
            simpa [Val.weak_valid_ptr, Mem.weak_valid_pointer] using hweak
          cases hv
          apply Csharpminor.EvalExpr.eval_Ebinop heval
            (make_longconst_correct ge I64.zero e le m)
          simp [Cminor.eval_binop, Val.cmplu, Val.cmplu_bool, Archi.ptr64,
            hweak', Val.cmp_different_blocks, Val.of_bool, I64.eq_true,
            Vfalse]
      | _ => simp [sem_notbool, bool_val, hclass] at hsem
  | bool_case_f =>
      simp only [make_notbool, hclass] at hmake
      cases hmake
      cases va with
      | Vfloat f =>
          simp only [sem_notbool, bool_val, hclass] at hsem
          simp only [Option.map_some, Bool.not_not] at hsem
          change some (Val.of_bool (Float.cmp .Ceq f Float.zero)) =
            some v at hsem
          have hv := Option.some.inj hsem
          rw [← hv]
          apply Csharpminor.EvalExpr.eval_Ebinop heval
            (make_floatconst_correct ge Float.zero e le m)
          cases hzero : Float.cmp .Ceq f Float.zero <;>
            simp [Cminor.eval_binop, Val.cmpf, Val.cmpf_bool,
              Val.of_optbool, Val.of_bool, Vtrue, Vfalse, hzero]
      | _ => simp [sem_notbool, bool_val, hclass] at hsem
  | bool_case_s =>
      simp only [make_notbool, hclass] at hmake
      cases hmake
      cases va with
      | Vsingle f =>
          simp only [sem_notbool, bool_val, hclass] at hsem
          simp only [Option.map_some, Bool.not_not] at hsem
          change some (Val.of_bool (Float32'.cmp .Ceq f Float32'.zero)) =
            some v at hsem
          have hv := Option.some.inj hsem
          rw [← hv]
          apply Csharpminor.EvalExpr.eval_Ebinop heval
            (make_singleconst_correct ge Float32'.zero e le m)
          cases hzero : Float32'.cmp .Ceq f Float32'.zero <;>
            simp [Cminor.eval_binop, Val.cmpfs, Val.cmpfs_bool,
              Val.of_optbool, Val.of_bool, Vtrue, Vfalse, hzero]
      | _ => simp [sem_notbool, bool_val, hclass] at hsem
  | bool_default => simp [make_notbool, hclass] at hmake

theorem make_notint_correct {a c : Csharpminor.Expr}
    {tya : Ctypes.type} {va v : Val} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem}
    (hsem : sem_notint va tya = some v)
    (hmake : make_notint a tya = .ok c)
    (heval : Csharpminor.EvalExpr ge e le m a va) :
    Csharpminor.EvalExpr ge e le m c v := by
  cases hclass : classify_notint tya <;>
    simp only [make_notint, hclass] at hmake
  all_goals try contradiction
  all_goals cases hmake
  all_goals cases va <;> simp [sem_notint, hclass] at hsem
  all_goals cases hsem
  all_goals exact .eval_Eunop heval rfl

def binary_constructor_correct
    (make : Csharpminor.Expr → Ctypes.type → Csharpminor.Expr →
      Ctypes.type → Res Csharpminor.Expr)
    (sem : Val → Ctypes.type → Val → Ctypes.type → Mem →
      Option Val) : Prop :=
  ∀ a tya b tyb c va vb v e le m,
    sem va tya vb tyb m = some v →
    make a tya b tyb = .ok c →
    Csharpminor.EvalExpr ge e le m a va →
    Csharpminor.EvalExpr ge e le m b vb →
    Csharpminor.EvalExpr ge e le m c v

def shift_constructor_correct
    (make : Csharpminor.Expr → Ctypes.type → Csharpminor.Expr →
      Ctypes.type → Res Csharpminor.Expr)
    (sem : Val → Ctypes.type → Val → Ctypes.type →
      Option Val) : Prop :=
  ∀ a tya b tyb c va vb v e le m,
    sem va tya vb tyb = some v →
    make a tya b tyb = .ok c →
    Csharpminor.EvalExpr ge e le m a va →
    Csharpminor.EvalExpr ge e le m b vb →
    Csharpminor.EvalExpr ge e le m c v

section MakeBin

variable (semInt : signedness → Int32 → Int32 → Option Val)
variable (semLong : signedness → Int64 → Int64 → Option Val)
variable (semFloat : Float → Float → Option Val)
variable (semSingle : Float32' → Float32' → Option Val)
variable (iop iopu fop sop lop lopu : Cminor.BinaryOperation)

variable (iop_ok : ∀ x y m,
  Csharpminor.eval_binop iop (.Vint x) (.Vint y) m =
    semInt .Signed x y)
variable (iopu_ok : ∀ x y m,
  Csharpminor.eval_binop iopu (.Vint x) (.Vint y) m =
    semInt .Unsigned x y)
variable (lop_ok : ∀ x y m,
  Csharpminor.eval_binop lop (.Vlong x) (.Vlong y) m =
    semLong .Signed x y)
variable (lopu_ok : ∀ x y m,
  Csharpminor.eval_binop lopu (.Vlong x) (.Vlong y) m =
    semLong .Unsigned x y)
variable (fop_ok : ∀ x y m,
  Csharpminor.eval_binop fop (.Vfloat x) (.Vfloat y) m =
    semFloat x y)
variable (sop_ok : ∀ x y m,
  Csharpminor.eval_binop sop (.Vsingle x) (.Vsingle y) m =
    semSingle x y)

include iop_ok iopu_ok lop_ok lopu_ok fop_ok sop_ok in
theorem make_binarith_correct :
    binary_constructor_correct ge
      (make_binarith iop iopu fop sop lop lopu)
      (sem_binarith semInt semLong semFloat semSingle) := by
  intro a tya b tyb c va vb v e le m hsem hmake hevalA hevalB
  unfold make_binarith at hmake
  obtain ⟨ta, hmakeA, hrest⟩ := Res.bind_inversion hmake
  obtain ⟨tb, hmakeB, hfinal⟩ := Res.bind_inversion hrest
  cases hcastA : sem_cast va tya
      (binarith_type (classify_binarith tya tyb)) m with
  | none => simp [sem_binarith, hcastA] at hsem
  | some va' =>
      cases hcastB : sem_cast vb tyb
          (binarith_type (classify_binarith tya tyb)) m with
      | none => simp [sem_binarith, hcastA, hcastB] at hsem
      | some vb' =>
          have hevalA' := make_cast_correct ge hmakeA hevalA hcastA
          have hevalB' := make_cast_correct ge hmakeB hevalB hcastB
          cases hclass : classify_binarith tya tyb with
          | bin_case_i sg =>
              rw [hclass] at hcastA hcastB
              cases va' with
              | Vint n1 =>
                  cases vb' with
                  | Vint n2 =>
                      cases sg with
                      | Signed =>
                          simp [hclass] at hfinal
                          cases hfinal
                          apply Csharpminor.EvalExpr.eval_Ebinop
                            hevalA' hevalB'
                          rw [iop_ok]
                          simpa [sem_binarith, hclass, hcastA, hcastB] using hsem
                      | Unsigned =>
                          simp [hclass] at hfinal
                          cases hfinal
                          apply Csharpminor.EvalExpr.eval_Ebinop
                            hevalA' hevalB'
                          rw [iopu_ok]
                          simpa [sem_binarith, hclass, hcastA, hcastB] using hsem
                  | _ => simp [sem_binarith, hclass, hcastA, hcastB] at hsem
              | _ => simp [sem_binarith, hclass, hcastA, hcastB] at hsem
          | bin_case_l sg =>
              rw [hclass] at hcastA hcastB
              cases va' with
              | Vlong n1 =>
                  cases vb' with
                  | Vlong n2 =>
                      cases sg with
                      | Signed =>
                          simp [hclass] at hfinal
                          cases hfinal
                          apply Csharpminor.EvalExpr.eval_Ebinop
                            hevalA' hevalB'
                          rw [lop_ok]
                          simpa [sem_binarith, hclass, hcastA, hcastB] using hsem
                      | Unsigned =>
                          simp [hclass] at hfinal
                          cases hfinal
                          apply Csharpminor.EvalExpr.eval_Ebinop
                            hevalA' hevalB'
                          rw [lopu_ok]
                          simpa [sem_binarith, hclass, hcastA, hcastB] using hsem
                  | _ => simp [sem_binarith, hclass, hcastA, hcastB] at hsem
              | _ => simp [sem_binarith, hclass, hcastA, hcastB] at hsem
          | bin_case_f =>
              rw [hclass] at hcastA hcastB
              cases va' with
              | Vfloat n1 =>
                  cases vb' with
                  | Vfloat n2 =>
                      simp [hclass] at hfinal
                      cases hfinal
                      apply Csharpminor.EvalExpr.eval_Ebinop hevalA' hevalB'
                      rw [fop_ok]
                      simpa [sem_binarith, hclass, hcastA, hcastB] using hsem
                  | _ => simp [sem_binarith, hclass, hcastA, hcastB] at hsem
              | _ => simp [sem_binarith, hclass, hcastA, hcastB] at hsem
          | bin_case_s =>
              rw [hclass] at hcastA hcastB
              cases va' with
              | Vsingle n1 =>
                  cases vb' with
                  | Vsingle n2 =>
                      simp [hclass] at hfinal
                      cases hfinal
                      apply Csharpminor.EvalExpr.eval_Ebinop hevalA' hevalB'
                      rw [sop_ok]
                      simpa [sem_binarith, hclass, hcastA, hcastB] using hsem
                  | _ => simp [sem_binarith, hclass, hcastA, hcastB] at hsem
              | _ => simp [sem_binarith, hclass, hcastA, hcastB] at hsem
          | bin_default => simp [hclass] at hfinal

include iop_ok iopu_ok lop_ok lopu_ok in
theorem make_binarith_int_correct :
    binary_constructor_correct ge
      (make_binarith_int iop iopu lop lopu)
      (sem_binarith semInt semLong (fun _ _ => none) (fun _ _ => none)) := by
  intro a tya b tyb c va vb v e le m hsem hmake hevalA hevalB
  unfold make_binarith_int at hmake
  obtain ⟨ta, hmakeA, hrest⟩ := Res.bind_inversion hmake
  obtain ⟨tb, hmakeB, hfinal⟩ := Res.bind_inversion hrest
  cases hcastA : sem_cast va tya
      (binarith_type (classify_binarith tya tyb)) m with
  | none => simp [sem_binarith, hcastA] at hsem
  | some va' =>
      cases hcastB : sem_cast vb tyb
          (binarith_type (classify_binarith tya tyb)) m with
      | none => simp [sem_binarith, hcastA, hcastB] at hsem
      | some vb' =>
          have hevalA' := make_cast_correct ge hmakeA hevalA hcastA
          have hevalB' := make_cast_correct ge hmakeB hevalB hcastB
          cases hclass : classify_binarith tya tyb with
          | bin_case_i sg =>
              rw [hclass] at hcastA hcastB
              cases va' with
              | Vint n1 =>
                  cases vb' with
                  | Vint n2 =>
                      cases sg with
                      | Signed =>
                          simp [hclass] at hfinal
                          cases hfinal
                          apply Csharpminor.EvalExpr.eval_Ebinop
                            hevalA' hevalB'
                          rw [iop_ok]
                          simpa [sem_binarith, hclass, hcastA, hcastB] using hsem
                      | Unsigned =>
                          simp [hclass] at hfinal
                          cases hfinal
                          apply Csharpminor.EvalExpr.eval_Ebinop
                            hevalA' hevalB'
                          rw [iopu_ok]
                          simpa [sem_binarith, hclass, hcastA, hcastB] using hsem
                  | _ => simp [sem_binarith, hclass, hcastA, hcastB] at hsem
              | _ => simp [sem_binarith, hclass, hcastA, hcastB] at hsem
          | bin_case_l sg =>
              rw [hclass] at hcastA hcastB
              cases va' with
              | Vlong n1 =>
                  cases vb' with
                  | Vlong n2 =>
                      cases sg with
                      | Signed =>
                          simp [hclass] at hfinal
                          cases hfinal
                          apply Csharpminor.EvalExpr.eval_Ebinop
                            hevalA' hevalB'
                          rw [lop_ok]
                          simpa [sem_binarith, hclass, hcastA, hcastB] using hsem
                      | Unsigned =>
                          simp [hclass] at hfinal
                          cases hfinal
                          apply Csharpminor.EvalExpr.eval_Ebinop
                            hevalA' hevalB'
                          rw [lopu_ok]
                          simpa [sem_binarith, hclass, hcastA, hcastB] using hsem
                  | _ => simp [sem_binarith, hclass, hcastA, hcastB] at hsem
              | _ => simp [sem_binarith, hclass, hcastA, hcastB] at hsem
          | bin_case_f => simp [hclass] at hfinal
          | bin_case_s => simp [hclass] at hfinal
          | bin_default => simp [hclass] at hfinal

end MakeBin

private theorem ptrofs_of_int_eq_cast_int_long
    (si : signedness) (n : Int32) :
    ptrofs_of_int si n = cast_int_long si n := by
  cases si <;> rfl

private theorem make_add_ptr_int_correct
    {ty : Ctypes.type} {si : signedness}
    {a b c : Csharpminor.Expr} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {va vb v : Val}
    (hlink : linkorder cunit prog)
    (hmake : make_add_ptr_int cunit.prog_comp_env ty si a b = .ok c)
    (hevalA : Csharpminor.EvalExpr ge e le m a va)
    (hevalB : Csharpminor.EvalExpr ge e le m b vb)
    (hsem : sem_add_ptr_int prog.prog_comp_env ty si va vb = some v) :
    Csharpminor.EvalExpr ge e le m c v := by
  unfold make_add_ptr_int at hmake
  obtain ⟨sz, hsize, hfinal⟩ := Res.bind_inversion hmake
  simp only [Archi.ptr64, if_true] at hfinal
  cases hfinal
  rw [transl_sizeof hlink hsize]
  cases va <;> cases vb <;>
    simp only [sem_add_ptr_int, Archi.ptr64, if_true] at hsem
  all_goals try contradiction
  all_goals cases hsem
  all_goals
    have hevalMul : Csharpminor.EvalExpr ge e le m
        (.Ebinop .Omull
          (make_longconst (I64.repr (Ctypes.sizeof prog.prog_comp_env ty)))
          (make_longofint b si))
        (.Vlong (I64.mul (I64.repr (Ctypes.sizeof prog.prog_comp_env ty))
          (cast_int_long si _))) :=
      Csharpminor.EvalExpr.eval_Ebinop
        (make_longconst_correct ge (I64.repr (Ctypes.sizeof prog.prog_comp_env ty))
          e le m)
        (make_longofint_correct ge si hevalB) rfl
    apply Csharpminor.EvalExpr.eval_Ebinop hevalA hevalMul
  all_goals
    simp [Cminor.eval_binop, Val.addl, Archi.ptr64, POfs.of_int64_eq, POfs.repr,
      ptrofs_of_int_eq_cast_int_long]

private theorem make_add_ptr_long_correct
    {ty : Ctypes.type} {a b c : Csharpminor.Expr}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem}
    {va vb v : Val} (hlink : linkorder cunit prog)
    (hmake : make_add_ptr_long cunit.prog_comp_env ty a b = .ok c)
    (hevalA : Csharpminor.EvalExpr ge e le m a va)
    (hevalB : Csharpminor.EvalExpr ge e le m b vb)
    (hsem : sem_add_ptr_long prog.prog_comp_env ty va vb = some v) :
    Csharpminor.EvalExpr ge e le m c v := by
  unfold make_add_ptr_long at hmake
  obtain ⟨sz, hsize, hfinal⟩ := Res.bind_inversion hmake
  simp only [Archi.ptr64, if_true] at hfinal
  cases hfinal
  rw [transl_sizeof hlink hsize]
  cases va <;> cases vb <;>
    simp only [sem_add_ptr_long, Archi.ptr64, if_true] at hsem
  all_goals try contradiction
  all_goals cases hsem
  all_goals
    have hevalMul : Csharpminor.EvalExpr ge e le m
        (.Ebinop .Omull
          (make_longconst (I64.repr (Ctypes.sizeof prog.prog_comp_env ty))) b)
        (.Vlong (I64.mul (I64.repr (Ctypes.sizeof prog.prog_comp_env ty)) _)) :=
      Csharpminor.EvalExpr.eval_Ebinop
        (make_longconst_correct ge (I64.repr (Ctypes.sizeof prog.prog_comp_env ty))
          e le m) hevalB rfl
    apply Csharpminor.EvalExpr.eval_Ebinop hevalA hevalMul
  all_goals
    simp [Cminor.eval_binop, Val.addl, Archi.ptr64, POfs.of_int64_eq, POfs.repr]

theorem make_add_correct (LINK : linkorder cunit prog) :
    binary_constructor_correct ge (make_add cunit.prog_comp_env)
      (sem_add prog.prog_comp_env) := by
  intro a tya b tyb c va vb v e le m hsem hmake hevalA hevalB
  unfold make_add at hmake
  unfold sem_add at hsem
  cases hclass : classify_add tya tyb with
  | add_case_pi ty si =>
      rw [hclass] at hmake hsem
      exact make_add_ptr_int_correct cunit prog ge LINK hmake hevalA hevalB hsem
  | add_case_pl ty =>
      rw [hclass] at hmake hsem
      exact make_add_ptr_long_correct cunit prog ge LINK hmake hevalA hevalB hsem
  | add_case_ip si ty =>
      rw [hclass] at hmake hsem
      exact make_add_ptr_int_correct cunit prog ge LINK hmake hevalB hevalA hsem
  | add_case_lp ty =>
      rw [hclass] at hmake hsem
      exact make_add_ptr_long_correct cunit prog ge LINK hmake hevalB hevalA hsem
  | add_default =>
      rw [hclass] at hmake hsem
      exact make_binarith_correct ge
        (fun _ x y => some (.Vint (I32.add x y)))
        (fun _ x y => some (.Vlong (I64.add x y)))
        (fun x y => some (.Vfloat (Float.add x y)))
        (fun x y => some (.Vsingle (Float32'.add x y)))
        .Oadd .Oadd .Oaddf .Oaddfs .Oaddl .Oaddl
        (by intros; rfl) (by intros; rfl) (by intros; rfl)
        (by intros; rfl) (by intros; rfl) (by intros; rfl)
        a tya b tyb c va vb v e le m hsem hmake hevalA hevalB

private theorem make_sub_ptr_int_correct
    {ty : Ctypes.type} {si : signedness}
    {a b c : Csharpminor.Expr} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {va vb v : Val}
    (hlink : linkorder cunit prog)
    (hmake : (do
      let sz ← Cshmgen.sizeof cunit.prog_comp_env ty
      if Archi.ptr64 then
        .ok (Csharpminor.Expr.Ebinop .Osubl a
          (.Ebinop .Omull (make_longconst (I64.repr sz))
            (make_longofint b si)))
      else
        .ok (Csharpminor.Expr.Ebinop .Osub a
          (.Ebinop .Omul (make_intconst (I32.repr sz)) b))) = .ok c)
    (hsem : (match va, vb with
      | .Vptr b₁ ofs₁, .Vint n₂ =>
          some (.Vptr b₁ (POfs.sub ofs₁
            (I64.mul (POfs.repr (Ctypes.sizeof prog.prog_comp_env ty))
              (ptrofs_of_int si n₂))))
      | .Vint n₁, .Vint n₂ =>
          if Archi.ptr64 then none else some (.Vint
            (I32.sub n₁ (I32.mul
              (I32.repr (Ctypes.sizeof prog.prog_comp_env ty)) n₂)))
      | .Vlong n₁, .Vint n₂ =>
          if Archi.ptr64 then some (.Vlong
            (I64.sub n₁ (I64.mul
              (I64.repr (Ctypes.sizeof prog.prog_comp_env ty))
              (cast_int_long si n₂)))) else none
      | _, _ => none) = some v)
    (hevalA : Csharpminor.EvalExpr ge e le m a va)
    (hevalB : Csharpminor.EvalExpr ge e le m b vb)
    :
    Csharpminor.EvalExpr ge e le m c v := by
  obtain ⟨sz, hsize, hfinal⟩ := Res.bind_inversion hmake
  simp only [Archi.ptr64, if_true] at hfinal
  cases hfinal
  rw [transl_sizeof hlink hsize]
  cases va <;> cases vb <;> simp only [Archi.ptr64, if_true] at hsem
  all_goals try contradiction
  all_goals cases hsem
  all_goals
    have hevalMul : Csharpminor.EvalExpr ge e le m
        (.Ebinop .Omull
          (make_longconst (I64.repr (Ctypes.sizeof prog.prog_comp_env ty)))
          (make_longofint b si))
        (.Vlong (I64.mul (I64.repr (Ctypes.sizeof prog.prog_comp_env ty))
          (cast_int_long si _))) :=
      Csharpminor.EvalExpr.eval_Ebinop
        (make_longconst_correct ge (I64.repr (Ctypes.sizeof prog.prog_comp_env ty))
          e le m)
        (make_longofint_correct ge si hevalB) rfl
    apply Csharpminor.EvalExpr.eval_Ebinop hevalA hevalMul
  all_goals
    simp [Cminor.eval_binop, Val.subl, Archi.ptr64, POfs.of_int64_eq, POfs.repr,
      ptrofs_of_int_eq_cast_int_long]

private theorem make_sub_ptr_long_correct
    {ty : Ctypes.type} {a b c : Csharpminor.Expr}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem}
    {va vb v : Val} (hlink : linkorder cunit prog)
    (hmake : (do
      let sz ← Cshmgen.sizeof cunit.prog_comp_env ty
      if Archi.ptr64 then
        .ok (Csharpminor.Expr.Ebinop .Osubl a
          (.Ebinop .Omull (make_longconst (I64.repr sz)) b))
      else
        .ok (Csharpminor.Expr.Ebinop .Osub a
          (.Ebinop .Omul (make_intconst (I32.repr sz))
            (.Eunop .Ointoflong b)))) = .ok c)
    (hsem : (match va, vb with
      | .Vptr b₁ ofs₁, .Vlong n₂ =>
          some (.Vptr b₁ (POfs.sub ofs₁
            (I64.mul (POfs.repr (Ctypes.sizeof prog.prog_comp_env ty))
              (POfs.of_int64 n₂))))
      | .Vint n₁, .Vlong n₂ =>
          if Archi.ptr64 then none else some (.Vint
            (I32.sub n₁ (I32.mul
              (I32.repr (Ctypes.sizeof prog.prog_comp_env ty))
              (I32.repr (I64.unsigned n₂)))))
      | .Vlong n₁, .Vlong n₂ =>
          if Archi.ptr64 then some (.Vlong
            (I64.sub n₁ (I64.mul
              (I64.repr (Ctypes.sizeof prog.prog_comp_env ty)) n₂))) else none
      | _, _ => none) = some v)
    (hevalA : Csharpminor.EvalExpr ge e le m a va)
    (hevalB : Csharpminor.EvalExpr ge e le m b vb)
    :
    Csharpminor.EvalExpr ge e le m c v := by
  obtain ⟨sz, hsize, hfinal⟩ := Res.bind_inversion hmake
  simp only [Archi.ptr64, if_true] at hfinal
  cases hfinal
  rw [transl_sizeof hlink hsize]
  cases va <;> cases vb <;> simp only [Archi.ptr64, if_true] at hsem
  all_goals try contradiction
  all_goals cases hsem
  all_goals
    have hevalMul : Csharpminor.EvalExpr ge e le m
        (.Ebinop .Omull
          (make_longconst (I64.repr (Ctypes.sizeof prog.prog_comp_env ty))) b)
        (.Vlong (I64.mul (I64.repr (Ctypes.sizeof prog.prog_comp_env ty)) _)) :=
      Csharpminor.EvalExpr.eval_Ebinop
        (make_longconst_correct ge (I64.repr (Ctypes.sizeof prog.prog_comp_env ty))
          e le m) hevalB rfl
    apply Csharpminor.EvalExpr.eval_Ebinop hevalA hevalMul
  all_goals
    simp [Cminor.eval_binop, Val.subl, Archi.ptr64, POfs.of_int64_eq, POfs.repr]

theorem make_sub_correct (LINK : linkorder cunit prog) :
    binary_constructor_correct ge (make_sub cunit.prog_comp_env)
      (sem_sub prog.prog_comp_env) := by
  intro a tya b tyb c va vb v e le m hsem hmake hevalA hevalB
  unfold make_sub at hmake
  unfold sem_sub at hsem
  cases hclass : classify_sub tya tyb with
  | sub_case_pi ty si =>
      simp only [hclass] at hmake hsem
      exact make_sub_ptr_int_correct cunit prog ge LINK hmake hsem hevalA hevalB
  | sub_case_pl ty =>
      simp only [hclass] at hmake hsem
      exact make_sub_ptr_long_correct cunit prog ge LINK hmake hsem hevalA hevalB
  | sub_default =>
      simp only [hclass] at hmake hsem
      exact make_binarith_correct ge
        (fun _ x y => some (.Vint (I32.sub x y)))
        (fun _ x y => some (.Vlong (I64.sub x y)))
        (fun x y => some (.Vfloat (Float.sub x y)))
        (fun x y => some (.Vsingle (Float32'.sub x y)))
        .Osub .Osub .Osubf .Osubfs .Osubl .Osubl
        (by intros; rfl) (by intros; rfl) (by intros; rfl)
        (by intros; rfl) (by intros; rfl) (by intros; rfl)
        a tya b tyb c va vb v e le m hsem hmake hevalA hevalB
  | sub_case_pp ty =>
      simp only [hclass] at hmake hsem
      obtain ⟨sz, hsize, hfinal⟩ := Res.bind_inversion hmake
      simp only [Archi.ptr64, if_true] at hfinal
      cases hfinal
      rw [transl_sizeof LINK hsize]
      cases va with
      | Vptr b₁ ofs₁ =>
          cases vb with
          | Vptr b₂ ofs₂ =>
              by_cases hblock : b₁ = b₂
              · simp only [if_pos hblock] at hsem
                by_cases hbounds :
                    0 < Ctypes.sizeof prog.prog_comp_env ty ∧
                      Ctypes.sizeof prog.prog_comp_env ty ≤ I64.max_signed
                · simp only [if_pos hbounds] at hsem
                  have hval : v = .Vlong
                      (I64.divs (POfs.sub ofs₁ ofs₂)
                        (POfs.repr (Ctypes.sizeof prog.prog_comp_env ty))) := by
                    simpa [Vptrofs, Archi.ptr64, POfs.to_int64_eq] using hsem.symm
                  subst v
                  have hsigned : I64.signed
                      (I64.repr (Ctypes.sizeof prog.prog_comp_env ty)) =
                      Ctypes.sizeof prog.prog_comp_env ty := by
                    apply I64.signed_repr
                    · unfold I64.min_signed
                      omega
                    · exact hbounds.2
                  have hzero : I64.eq
                      (I64.repr (Ctypes.sizeof prog.prog_comp_env ty))
                      I64.zero = false := by
                    cases hz : I64.eq
                        (I64.repr (Ctypes.sizeof prog.prog_comp_env ty))
                        I64.zero with
                    | false => rfl
                    | true =>
                        have heq := I64.same_if_eq _ _ hz
                        rw [heq, I64.signed_zero] at hsigned
                        omega
                  have hmone : I64.eq
                      (I64.repr (Ctypes.sizeof prog.prog_comp_env ty))
                      I64.mone = false := by
                    cases hm : I64.eq
                        (I64.repr (Ctypes.sizeof prog.prog_comp_env ty))
                        I64.mone with
                    | false => rfl
                    | true =>
                        have heq := I64.same_if_eq _ _ hm
                        rw [heq, I64.signed_mone] at hsigned
                        omega
                  have hevalSub : Csharpminor.EvalExpr ge e le m
                      (.Ebinop .Osubl a b)
                      (.Vlong (POfs.sub ofs₁ ofs₂)) := by
                    apply Csharpminor.EvalExpr.eval_Ebinop hevalA hevalB
                    simp [Cminor.eval_binop, Val.subl, Archi.ptr64,
                      hblock, POfs.to_int64_eq]
                  apply Csharpminor.EvalExpr.eval_Ebinop hevalSub
                    (make_longconst_correct ge
                      (I64.repr (Ctypes.sizeof prog.prog_comp_env ty)) e le m)
                  simp [Cminor.eval_binop, Val.divls, hzero, hmone, POfs.repr]
                · simp [hbounds] at hsem
              · simp [hblock] at hsem
          | _ => simp at hsem
      | _ => cases vb <;> simp at hsem

theorem make_mul_correct :
    binary_constructor_correct ge make_mul sem_mul := by
  unfold make_mul sem_mul
  exact make_binarith_correct ge
    (fun _ x y => some (.Vint (I32.mul x y)))
    (fun _ x y => some (.Vlong (I64.mul x y)))
    (fun x y => some (.Vfloat (Float.mul x y)))
    (fun x y => some (.Vsingle (Float32'.mul x y)))
    .Omul .Omul .Omulf .Omulfs .Omull .Omull
    (by intros; rfl) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl)

theorem make_div_correct :
    binary_constructor_correct ge make_div sem_div := by
  unfold make_div sem_div
  exact make_binarith_correct ge
    (fun sg x y => match sg with
      | .Signed => if I32.eq y I32.zero ||
          (I32.eq x (I32.repr I32.min_signed) && I32.eq y I32.mone)
        then none else some (.Vint (I32.divs x y))
      | .Unsigned => if I32.eq y I32.zero then none
        else some (.Vint (I32.divu x y)))
    (fun sg x y => match sg with
      | .Signed => if I64.eq y I64.zero ||
          (I64.eq x (I64.repr I64.min_signed) && I64.eq y I64.mone)
        then none else some (.Vlong (I64.divs x y))
      | .Unsigned => if I64.eq y I64.zero then none
        else some (.Vlong (I64.divu x y)))
    (fun x y => some (.Vfloat (Float.div x y)))
    (fun x y => some (.Vsingle (Float32'.div x y)))
    .Odiv .Odivu .Odivf .Odivfs .Odivl .Odivlu
    (by intros; rfl) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl)

theorem make_mod_correct :
    binary_constructor_correct ge make_mod sem_mod := by
  unfold make_mod sem_mod
  exact make_binarith_int_correct ge
    (fun sg x y => match sg with
      | .Signed => if I32.eq y I32.zero ||
          (I32.eq x (I32.repr I32.min_signed) && I32.eq y I32.mone)
        then none else some (.Vint (I32.mods x y))
      | .Unsigned => if I32.eq y I32.zero then none
        else some (.Vint (I32.modu x y)))
    (fun sg x y => match sg with
      | .Signed => if I64.eq y I64.zero ||
          (I64.eq x (I64.repr I64.min_signed) && I64.eq y I64.mone)
        then none else some (.Vlong (I64.mods x y))
      | .Unsigned => if I64.eq y I64.zero then none
        else some (.Vlong (I64.modu x y)))
    .Omod .Omodu .Omodl .Omodlu
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)

theorem make_and_correct :
    binary_constructor_correct ge make_and sem_and := by
  unfold make_and sem_and
  exact make_binarith_int_correct ge
    (fun _ x y => some (.Vint (I32.and x y)))
    (fun _ x y => some (.Vlong (I64.and x y)))
    .Oand .Oand .Oandl .Oandl
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)

theorem make_or_correct :
    binary_constructor_correct ge make_or sem_or := by
  unfold make_or sem_or
  exact make_binarith_int_correct ge
    (fun _ x y => some (.Vint (I32.or x y)))
    (fun _ x y => some (.Vlong (I64.or x y)))
    .Oor .Oor .Oorl .Oorl
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)

theorem make_xor_correct :
    binary_constructor_correct ge make_xor sem_xor := by
  unfold make_xor sem_xor
  exact make_binarith_int_correct ge
    (fun _ x y => some (.Vint (I32.xor x y)))
    (fun _ x y => some (.Vlong (I64.xor x y)))
    .Oxor .Oxor .Oxorl .Oxorl
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)

theorem small_shift_amount_1 (i : Int64)
    (h : I64.ltu i I64.iwordsize = true) :
    I32.ltu (I64.loword i) I64.iwordsize' = true ∧
      I64.unsigned i = I32.unsigned (I64.loword i) := by
  have hi : i.toNat < 64 := by
    change BitVec.ult i I64.iwordsize = true at h
    rw [BitVec.ult_eq_decide] at h
    have heq : I64.iwordsize.toNat = 64 := by decide
    rw [heq] at h
    exact of_decide_eq_true h
  constructor
  · show BitVec.ult (I64.loword i) I64.iwordsize' = true
    rw [BitVec.ult_eq_decide]
    apply decide_eq_true
    simp only [I64.loword, I64.iwordsize', I32.repr]
    simp
    omega
  · simp only [I64.unsigned, I32.unsigned, I64.loword]
    simp
    omega

theorem small_shift_amount_2 (i : Int64)
    (h : I64.ltu i (I64.repr 32) = true) :
    I32.ltu (I64.loword i) I32.iwordsize = true := by
  have hi : i.toNat < 32 := by
    change BitVec.ult i (I64.repr 32) = true at h
    rw [BitVec.ult_eq_decide] at h
    have heq : (I64.repr 32).toNat = 32 := by decide
    rw [heq] at h
    exact of_decide_eq_true h
  show BitVec.ult (I64.loword i) I32.iwordsize = true
  rw [BitVec.ult_eq_decide]
  apply decide_eq_true
  simp only [I64.loword, I32.iwordsize, I32.repr]
  simp
  omega

theorem small_shift_amount_3 (i : Int32)
    (h : I32.ltu i I64.iwordsize' = true) :
    I64.unsigned (I64.repr (I32.unsigned i)) = I32.unsigned i := by
  have hi : i.toNat < 64 := by
    change BitVec.ult i I64.iwordsize' = true at h
    rw [BitVec.ult_eq_decide] at h
    have heq : I64.iwordsize'.toNat = 64 := by decide
    rw [heq] at h
    exact of_decide_eq_true h
  simp only [I64.unsigned, I64.repr, I32.unsigned]
  simp
  omega

theorem make_shl_correct :
    shift_constructor_correct ge make_shl sem_shl := by
  intro a tya b tyb c va vb v e le m hsem hmake hevalA hevalB
  unfold make_shl at hmake
  unfold sem_shl sem_shift at hsem
  cases hclass : classify_shift tya tyb with
  | shift_default => simp [hclass] at hmake
  | shift_case_ii sg =>
      simp only [hclass] at hmake hsem
      cases hmake
      cases va with
      | Vint n₁ =>
          cases vb with
          | Vint n₂ =>
              cases hlt : I32.ltu n₂ I32.iwordsize with
              | false => simp [hlt] at hsem
              | true =>
                  simp only [hlt, if_true] at hsem
                  cases hsem
                  apply Csharpminor.EvalExpr.eval_Ebinop hevalA hevalB
                  simp [Cminor.eval_binop, Val.shl, hlt]
          | _ => simp at hsem
      | _ => cases vb <;> simp at hsem
  | shift_case_li sg =>
      simp only [hclass] at hmake hsem
      cases hmake
      cases va with
      | Vlong n₁ =>
          cases vb with
          | Vint n₂ =>
              cases hlt : I32.ltu n₂ I64.iwordsize' with
              | false => simp [hlt] at hsem
              | true =>
                  simp only [hlt, if_true] at hsem
                  cases hsem
                  apply Csharpminor.EvalExpr.eval_Ebinop hevalA hevalB
                  simp [Cminor.eval_binop, Val.shll, hlt, I64.shl']
          | _ => simp at hsem
      | _ => cases vb <;> simp at hsem
  | shift_case_il sg =>
      simp only [hclass] at hmake hsem
      cases hmake
      cases va with
      | Vint n₁ =>
          cases vb with
          | Vlong n₂ =>
              cases hlt : I64.ltu n₂ (I64.repr 32) with
              | false => simp [hlt] at hsem
              | true =>
                  simp only [hlt, if_true] at hsem
                  cases hsem
                  have hevalB' : Csharpminor.EvalExpr ge e le m
                      (.Eunop .Ointoflong b) (.Vint (I64.loword n₂)) :=
                    Csharpminor.EvalExpr.eval_Eunop hevalB rfl
                  apply Csharpminor.EvalExpr.eval_Ebinop hevalA hevalB'
                  simp [Cminor.eval_binop, Val.shl,
                    small_shift_amount_2 n₂ hlt]
          | _ => simp at hsem
      | _ => cases vb <;> simp at hsem
  | shift_case_ll sg =>
      simp only [hclass] at hmake hsem
      cases hmake
      cases va with
      | Vlong n₁ =>
          cases vb with
          | Vlong n₂ =>
              cases hlt : I64.ltu n₂ I64.iwordsize with
              | false => simp [hlt] at hsem
              | true =>
                  simp only [hlt, if_true] at hsem
                  cases hsem
                  obtain ⟨hsmall, hunsigned⟩ := small_shift_amount_1 n₂ hlt
                  have hevalB' : Csharpminor.EvalExpr ge e le m
                      (.Eunop .Ointoflong b) (.Vint (I64.loword n₂)) :=
                    Csharpminor.EvalExpr.eval_Eunop hevalB rfl
                  apply Csharpminor.EvalExpr.eval_Ebinop hevalA hevalB'
                  simp only [Cminor.eval_binop, Val.shll, hsmall, if_true,
                    I64.shl']
                  rw [← hunsigned, I64.repr_unsigned]
          | _ => simp at hsem
      | _ => cases vb <;> simp at hsem

theorem make_shr_correct :
    shift_constructor_correct ge make_shr sem_shr := by
  intro a tya b tyb c va vb v e le m hsem hmake hevalA hevalB
  unfold make_shr at hmake
  unfold sem_shr sem_shift at hsem
  cases hclass : classify_shift tya tyb with
  | shift_default => simp [hclass] at hmake
  | shift_case_ii sg =>
      simp only [hclass] at hmake hsem
      cases sg with
      | Signed =>
          simp only at hmake hsem
          cases hmake
          cases va with
          | Vint n₁ =>
              cases vb with
              | Vint n₂ =>
                  cases hlt : I32.ltu n₂ I32.iwordsize with
                  | false => simp [hlt] at hsem
                  | true =>
                      simp only [hlt, if_true] at hsem
                      cases hsem
                      apply Csharpminor.EvalExpr.eval_Ebinop hevalA hevalB
                      simp [Cminor.eval_binop, Val.shr, hlt]
              | _ => simp at hsem
          | _ => cases vb <;> simp at hsem
      | Unsigned =>
          simp only at hmake hsem
          cases hmake
          cases va with
          | Vint n₁ =>
              cases vb with
              | Vint n₂ =>
                  cases hlt : I32.ltu n₂ I32.iwordsize with
                  | false => simp [hlt] at hsem
                  | true =>
                      simp only [hlt, if_true] at hsem
                      cases hsem
                      apply Csharpminor.EvalExpr.eval_Ebinop hevalA hevalB
                      simp [Cminor.eval_binop, Val.shru, hlt]
              | _ => simp at hsem
          | _ => cases vb <;> simp at hsem
  | shift_case_li sg =>
      simp only [hclass] at hmake hsem
      cases sg with
      | Signed =>
          simp only at hmake hsem
          cases hmake
          cases va with
          | Vlong n₁ =>
              cases vb with
              | Vint n₂ =>
                  cases hlt : I32.ltu n₂ I64.iwordsize' with
                  | false => simp [hlt] at hsem
                  | true =>
                      simp only [hlt, if_true] at hsem
                      cases hsem
                      apply Csharpminor.EvalExpr.eval_Ebinop hevalA hevalB
                      simp [Cminor.eval_binop, Val.shrl, hlt, I64.shr']
              | _ => simp at hsem
          | _ => cases vb <;> simp at hsem
      | Unsigned =>
          simp only at hmake hsem
          cases hmake
          cases va with
          | Vlong n₁ =>
              cases vb with
              | Vint n₂ =>
                  cases hlt : I32.ltu n₂ I64.iwordsize' with
                  | false => simp [hlt] at hsem
                  | true =>
                      simp only [hlt, if_true] at hsem
                      cases hsem
                      apply Csharpminor.EvalExpr.eval_Ebinop hevalA hevalB
                      simp [Cminor.eval_binop, Val.shrlu, hlt, I64.shru']
              | _ => simp at hsem
          | _ => cases vb <;> simp at hsem
  | shift_case_il sg =>
      simp only [hclass] at hmake hsem
      cases sg with
      | Signed =>
          simp only at hmake hsem
          cases hmake
          cases va with
          | Vint n₁ =>
              cases vb with
              | Vlong n₂ =>
                  cases hlt : I64.ltu n₂ (I64.repr 32) with
                  | false => simp [hlt] at hsem
                  | true =>
                      simp only [hlt, if_true] at hsem
                      cases hsem
                      have hevalB' : Csharpminor.EvalExpr ge e le m
                          (.Eunop .Ointoflong b) (.Vint (I64.loword n₂)) :=
                        Csharpminor.EvalExpr.eval_Eunop hevalB rfl
                      apply Csharpminor.EvalExpr.eval_Ebinop hevalA hevalB'
                      simp [Cminor.eval_binop, Val.shr,
                        small_shift_amount_2 n₂ hlt]
              | _ => simp at hsem
          | _ => cases vb <;> simp at hsem
      | Unsigned =>
          simp only at hmake hsem
          cases hmake
          cases va with
          | Vint n₁ =>
              cases vb with
              | Vlong n₂ =>
                  cases hlt : I64.ltu n₂ (I64.repr 32) with
                  | false => simp [hlt] at hsem
                  | true =>
                      simp only [hlt, if_true] at hsem
                      cases hsem
                      have hevalB' : Csharpminor.EvalExpr ge e le m
                          (.Eunop .Ointoflong b) (.Vint (I64.loword n₂)) :=
                        Csharpminor.EvalExpr.eval_Eunop hevalB rfl
                      apply Csharpminor.EvalExpr.eval_Ebinop hevalA hevalB'
                      simp [Cminor.eval_binop, Val.shru,
                        small_shift_amount_2 n₂ hlt]
              | _ => simp at hsem
          | _ => cases vb <;> simp at hsem
  | shift_case_ll sg =>
      simp only [hclass] at hmake hsem
      cases sg with
      | Signed =>
          simp only at hmake hsem
          cases hmake
          cases va with
          | Vlong n₁ =>
              cases vb with
              | Vlong n₂ =>
                  cases hlt : I64.ltu n₂ I64.iwordsize with
                  | false => simp [hlt] at hsem
                  | true =>
                      simp only [hlt, if_true] at hsem
                      cases hsem
                      obtain ⟨hsmall, hunsigned⟩ :=
                        small_shift_amount_1 n₂ hlt
                      have hevalB' : Csharpminor.EvalExpr ge e le m
                          (.Eunop .Ointoflong b) (.Vint (I64.loword n₂)) :=
                        Csharpminor.EvalExpr.eval_Eunop hevalB rfl
                      apply Csharpminor.EvalExpr.eval_Ebinop hevalA hevalB'
                      simp only [Cminor.eval_binop, Val.shrl, hsmall, if_true,
                        I64.shr']
                      rw [← hunsigned, I64.repr_unsigned]
              | _ => simp at hsem
          | _ => cases vb <;> simp at hsem
      | Unsigned =>
          simp only at hmake hsem
          cases hmake
          cases va with
          | Vlong n₁ =>
              cases vb with
              | Vlong n₂ =>
                  cases hlt : I64.ltu n₂ I64.iwordsize with
                  | false => simp [hlt] at hsem
                  | true =>
                      simp only [hlt, if_true] at hsem
                      cases hsem
                      obtain ⟨hsmall, hunsigned⟩ :=
                        small_shift_amount_1 n₂ hlt
                      have hevalB' : Csharpminor.EvalExpr ge e le m
                          (.Eunop .Ointoflong b) (.Vint (I64.loword n₂)) :=
                        Csharpminor.EvalExpr.eval_Eunop hevalB rfl
                      apply Csharpminor.EvalExpr.eval_Ebinop hevalA hevalB'
                      simp only [Cminor.eval_binop, Val.shrlu, hsmall, if_true,
                        I64.shru']
                      rw [← hunsigned, I64.repr_unsigned]
              | _ => simp at hsem
          | _ => cases vb <;> simp at hsem

theorem make_cmp_ptr_correct {cmp : Comparison}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem}
    {a b : Csharpminor.Expr} {va vb v : Val}
    (hsem : cmp_ptr m cmp va vb = some v)
    (hevalA : Csharpminor.EvalExpr ge e le m a va)
    (hevalB : Csharpminor.EvalExpr ge e le m b vb) :
    Csharpminor.EvalExpr ge e le m (make_cmp_ptr cmp a b) v := by
  apply Csharpminor.EvalExpr.eval_Ebinop hevalA hevalB
  simpa [make_cmp_ptr, cmp_ptr, Archi.ptr64, Cminor.eval_binop,
    Val.cmplu] using hsem

theorem make_ptrofs_of_int_correct {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {a : Csharpminor.Expr}
    {i : Int32} (si : signedness)
    (heval : Csharpminor.EvalExpr ge e le m a (.Vint i)) :
    Csharpminor.EvalExpr ge e le m
      (if Archi.ptr64 then make_longofint a si else a)
      (Vptrofs (ptrofs_of_int si i)) := by
  simpa [Archi.ptr64, Vptrofs, POfs.to_int64_eq,
    ptrofs_of_int_eq_cast_int_long] using
    (make_longofint_correct ge si heval)

theorem make_ptrofs_of_int64_correct {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {a : Csharpminor.Expr}
    {i : Int64} (heval : Csharpminor.EvalExpr ge e le m a (.Vlong i)) :
    Csharpminor.EvalExpr ge e le m
      (if Archi.ptr64 then a else .Eunop .Ointoflong a)
      (Vptrofs (POfs.of_int64 i)) := by
  simpa [Archi.ptr64, Vptrofs, POfs.to_int64_eq,
    POfs.of_int64_eq] using heval

theorem make_cmp_correct (cmp : Comparison) :
    binary_constructor_correct ge (make_cmp cmp) (sem_cmp cmp) := by
  intro a tya b tyb c va vb v e le m hsem hmake hevalA hevalB
  unfold make_cmp at hmake
  unfold sem_cmp at hsem
  cases hclass : classify_cmp tya tyb with
  | cmp_case_pp =>
      simp only [hclass] at hmake hsem
      cases hmake
      exact make_cmp_ptr_correct ge hsem hevalA hevalB
  | cmp_case_pi si =>
      simp only [hclass, Archi.ptr64, if_true] at hmake hsem
      cases hmake
      cases vb with
      | Vint n =>
          exact make_cmp_ptr_correct ge hsem hevalA
            (make_ptrofs_of_int_correct ge si hevalB)
      | _ => simp at hsem
  | cmp_case_ip si =>
      simp only [hclass, Archi.ptr64, if_true] at hmake hsem
      cases hmake
      cases va with
      | Vint n =>
          exact make_cmp_ptr_correct ge hsem
            (make_ptrofs_of_int_correct ge si hevalA) hevalB
      | _ => simp at hsem
  | cmp_case_pl =>
      simp only [hclass, Archi.ptr64, if_true] at hmake hsem
      cases hmake
      cases vb with
      | Vlong n =>
          exact make_cmp_ptr_correct ge hsem hevalA
            (make_ptrofs_of_int64_correct ge hevalB)
      | Vptr block ofs =>
          exact make_cmp_ptr_correct ge hsem hevalA hevalB
      | _ => simp at hsem
  | cmp_case_lp =>
      simp only [hclass, Archi.ptr64, if_true] at hmake hsem
      cases hmake
      cases va with
      | Vlong n =>
          exact make_cmp_ptr_correct ge hsem
            (make_ptrofs_of_int64_correct ge hevalA) hevalB
      | Vptr block ofs =>
          exact make_cmp_ptr_correct ge hsem hevalA hevalB
      | _ => simp at hsem
  | cmp_default =>
      simp only [hclass] at hmake hsem
      exact make_binarith_correct ge
        (fun sg x y => some (Val.of_bool (match sg with
          | .Signed => I32.cmp cmp x y | .Unsigned => I32.cmpu cmp x y)))
        (fun sg x y => some (Val.of_bool (match sg with
          | .Signed => I64.cmp cmp x y | .Unsigned => I64.cmpu cmp x y)))
        (fun x y => some (Val.of_bool (Float.cmp cmp x y)))
        (fun x y => some (Val.of_bool (Float32'.cmp cmp x y)))
        (.Ocmp cmp) (.Ocmpu cmp) (.Ocmpf cmp) (.Ocmpfs cmp)
        (.Ocmpl cmp) (.Ocmplu cmp)
        (by
          intro x y m
          simp [Cminor.eval_binop, Val.cmp, Val.cmp_bool]
          cases I32.cmp cmp x y <;> rfl)
        (by
          intro x y m
          simp [Cminor.eval_binop, Val.cmpu, Val.cmpu_bool]
          cases I32.cmpu cmp x y <;> rfl)
        (by intros; rfl) (by intros; rfl)
        (by
          intro x y m
          simp [Cminor.eval_binop, Val.cmpf, Val.cmpf_bool]
          cases Float.cmp cmp x y <;> rfl)
        (by
          intro x y m
          simp [Cminor.eval_binop, Val.cmpfs, Val.cmpfs_bool]
          cases Float32'.cmp cmp x y <;> rfl)
        a tya b tyb c va vb v e le m hsem hmake hevalA hevalB

theorem transl_unop_correct {op : Cop.unary_operation}
    {a c : Csharpminor.Expr} {tya : Ctypes.type} {va v : Val}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem}
    (htrans : transl_unop op a tya = .ok c)
    (hsem : sem_unary_operation op va tya m = some v)
    (heval : Csharpminor.EvalExpr ge e le m a va) :
    Csharpminor.EvalExpr ge e le m c v := by
  cases op with
  | Onotbool => exact make_notbool_correct ge hsem htrans heval
  | Onotint => exact make_notint_correct ge hsem htrans heval
  | Oneg => exact make_neg_correct ge hsem htrans heval
  | Oabsfloat => exact make_absfloat_correct ge hsem htrans heval

theorem transl_binop_correct {op : Cop.binary_operation}
    {a b c : Csharpminor.Expr} {tya tyb : Ctypes.type}
    {va vb v : Val} {e : Csharpminor.env} {le : Csharpminor.temp_env}
    {m : Mem} (LINK : linkorder cunit prog)
    (htrans : transl_binop cunit.prog_comp_env op a tya b tyb = .ok c)
    (hsem : sem_binary_operation prog.prog_comp_env op va tya vb tyb m = some v)
    (hevalA : Csharpminor.EvalExpr ge e le m a va)
    (hevalB : Csharpminor.EvalExpr ge e le m b vb) :
    Csharpminor.EvalExpr ge e le m c v := by
  cases op with
  | Oadd =>
      exact make_add_correct cunit prog ge LINK
        a tya b tyb c va vb v e le m hsem htrans hevalA hevalB
  | Osub =>
      exact make_sub_correct cunit prog ge LINK
        a tya b tyb c va vb v e le m hsem htrans hevalA hevalB
  | Omul =>
      exact make_mul_correct ge
        a tya b tyb c va vb v e le m hsem htrans hevalA hevalB
  | Odiv =>
      exact make_div_correct ge
        a tya b tyb c va vb v e le m hsem htrans hevalA hevalB
  | Omod =>
      exact make_mod_correct ge
        a tya b tyb c va vb v e le m hsem htrans hevalA hevalB
  | Oand =>
      exact make_and_correct ge
        a tya b tyb c va vb v e le m hsem htrans hevalA hevalB
  | Oor =>
      exact make_or_correct ge
        a tya b tyb c va vb v e le m hsem htrans hevalA hevalB
  | Oxor =>
      exact make_xor_correct ge
        a tya b tyb c va vb v e le m hsem htrans hevalA hevalB
  | Oshl =>
      exact make_shl_correct ge
        a tya b tyb c va vb v e le m hsem htrans hevalA hevalB
  | Oshr =>
      exact make_shr_correct ge
        a tya b tyb c va vb v e le m hsem htrans hevalA hevalB
  | Oeq =>
      exact make_cmp_correct ge .Ceq
        a tya b tyb c va vb v e le m hsem htrans hevalA hevalB
  | One =>
      exact make_cmp_correct ge .Cne
        a tya b tyb c va vb v e le m hsem htrans hevalA hevalB
  | Olt =>
      exact make_cmp_correct ge .Clt
        a tya b tyb c va vb v e le m hsem htrans hevalA hevalB
  | Ogt =>
      exact make_cmp_correct ge .Cgt
        a tya b tyb c va vb v e le m hsem htrans hevalA hevalB
  | Ole =>
      exact make_cmp_correct ge .Cle
        a tya b tyb c va vb v e le m hsem htrans hevalA hevalB
  | Oge =>
      exact make_cmp_correct ge .Cge
        a tya b tyb c va vb v e le m hsem htrans hevalA hevalB

theorem int_ltu_true (x : Int)
    (h : 0 ≤ x ∧ x < (I32.wordsize : Int)) :
    I32.ltu (I32.repr x) I32.iwordsize = true := by
  have hx32 : x < 32 := by simpa [I32.wordsize] using h.2
  have hx : I32.unsigned (I32.repr x) = x := by
    apply I32.unsigned_repr x h.1
    unfold I32.max_unsigned
    omega
  unfold I32.ltu
  rw [BitVec.ult_eq_decide, decide_eq_true_eq]
  have hxnat : (I32.repr x).toNat = x.toNat := by
    change ((I32.repr x).toNat : Int) = x at hx
    omega
  have hwnat : I32.iwordsize.toNat = 32 := by decide
  rw [hxnat, hwnat]
  omega

theorem first_bit_range (sz : intsize) (pos width : Int)
    (hpos : 0 ≤ pos) (hwidth : 0 < width)
    (hfit : pos + width ≤ bitsize_carrier sz) :
    (0 ≤ first_bit sz pos width ∧
      first_bit sz pos width < (I32.wordsize : Int)) ∧
    (0 ≤ (I32.wordsize : Int) - first_bit sz pos width - width ∧
      (I32.wordsize : Int) - first_bit sz pos width - width <
        (I32.wordsize : Int)) := by
  have hcarrier : bitsize_carrier sz ≤ 32 := by cases sz <;> decide
  simp only [first_bit, Archi.big_endian, Bool.false_eq_true, if_false,
    I32.wordsize]
  omega

private theorem repr_toNat_of_small (x : Int)
    (hx0 : 0 ≤ x) (hx32 : x < 32) :
    (I32.repr x).toNat = x.toNat := by
  have hu : I32.unsigned (I32.repr x) = x := by
    apply I32.unsigned_repr x hx0
    unfold I32.max_unsigned
    omega
  change ((I32.repr x).toNat : Int) = x at hu
  omega

private theorem bitfield_shift_count_facts (pos width : Int)
    (hpos : 0 ≤ pos) (hwidth : 0 < width)
    (hfit : pos + width ≤ 32) :
    (I32.repr pos).toNat = pos.toNat ∧
    (I32.repr ((I32.wordsize : Int) - pos - width)).toNat =
      32 - pos.toNat - width.toNat ∧
    (I32.repr ((I32.wordsize : Int) - width)).toNat =
      32 - width.toNat := by
  have hposNat : (pos.toNat : Int) = pos := by omega
  have hwidthNat : (width.toNat : Int) = width := by omega
  constructor
  · exact repr_toNat_of_small pos hpos (by omega)
  constructor
  · have hr := repr_toNat_of_small (32 - pos - width)
        (by omega) (by omega)
    simpa [I32.wordsize] using (show
      (I32.repr (32 - pos - width)).toNat =
        32 - pos.toNat - width.toNat by rw [hr]; omega)
  · have hr := repr_toNat_of_small (32 - width) (by omega) (by omega)
    simpa [I32.wordsize] using (show
      (I32.repr (32 - width)).toNat = 32 - width.toNat by rw [hr]; omega)

private theorem unsigned_bitfield_extract_by_shifts (pos width : Int)
    (c : Int32) (hpos : 0 ≤ pos) (hwidth : 0 < width)
    (hfit : pos + width ≤ 32) :
    I32.shru
        (I32.shl c (I32.repr ((I32.wordsize : Int) - pos - width)))
        (I32.repr ((I32.wordsize : Int) - width)) =
      I32.zero_ext width.toNat (I32.shru c (I32.repr pos)) := by
  obtain ⟨hp, ha₁, ha₂⟩ :=
    bitfield_shift_count_facts pos width hpos hwidth hfit
  have hsumNat : pos.toNat + width.toNat ≤ 32 := by omega
  apply I32.same_bits_eq
  intro i hi
  have hi32 : i < 32 := by simpa [I32.wordsize] using hi
  rw [I32.bits_shru _ _ i hi, ha₂, I32.bits_zero_ext]
  by_cases hiw : i < width.toNat
  · rw [if_pos (by simp only [I32.wordsize]; omega), if_pos hiw]
    have hj : i + (32 - width.toNat) < I32.wordsize := by
      simp only [I32.wordsize]
      omega
    rw [I32.bits_shl _ _ _ hj, ha₁, if_neg (by omega)]
    rw [I32.bits_shru _ _ _ hi, hp,
      if_pos (by simp only [I32.wordsize]; omega)]
    congr 1
    omega
  · rw [if_neg (by simp only [I32.wordsize]; omega), if_neg hiw]

private theorem signed_bitfield_extract_by_shifts (pos width : Int)
    (c : Int32) (hpos : 0 ≤ pos) (hwidth : 0 < width)
    (hfit : pos + width ≤ 32) :
    I32.shr
        (I32.shl c (I32.repr ((I32.wordsize : Int) - pos - width)))
        (I32.repr ((I32.wordsize : Int) - width)) =
      I32.sign_ext width.toNat (I32.shru c (I32.repr pos)) := by
  obtain ⟨hp, ha₁, ha₂⟩ :=
    bitfield_shift_count_facts pos width hpos hwidth hfit
  have hsumNat : pos.toNat + width.toNat ≤ 32 := by omega
  have hwNat : 0 < width.toNat := by omega
  apply I32.same_bits_eq
  intro i hi
  have hi32 : i < 32 := by simpa [I32.wordsize] using hi
  rw [I32.bits_shr _ _ i hi, ha₂,
    I32.bits_sign_ext _ _ _ hi hwNat]
  by_cases hiw : i < width.toNat
  · rw [if_pos (by simp only [I32.wordsize]; omega), if_pos hiw]
    have hj : i + (32 - width.toNat) < I32.wordsize := by
      simp only [I32.wordsize]
      omega
    rw [I32.bits_shl _ _ _ hj, ha₁, if_neg (by omega)]
    rw [I32.bits_shru _ _ _ hi, hp,
      if_pos (by simp only [I32.wordsize]; omega)]
    congr 1
    omega
  · rw [if_neg (by simp only [I32.wordsize]; omega), if_neg hiw]
    have hlast : I32.wordsize - 1 < I32.wordsize := by decide
    rw [I32.bits_shl _ _ _ hlast, ha₁,
      if_neg (by simp only [I32.wordsize]; omega)]
    have hwlast : width.toNat - 1 < I32.wordsize := by
      simp only [I32.wordsize]
      omega
    rw [I32.bits_shru _ _ _ hwlast, hp,
      if_pos (by simp only [I32.wordsize]; omega)]
    congr 1
    simp only [I32.wordsize]
    omega

theorem make_load_correct {addr code : Csharpminor.Expr}
    {ty : Ctypes.type} {bf : bitfield} {b : Block} {ofs : Ptrofs}
    {v : Val} {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem}
    (hmake : make_load addr ty bf = .ok code)
    (heval : Csharpminor.EvalExpr ge e le m addr (.Vptr b ofs))
    (hderef : Clight.deref_loc ty m b ofs bf v) :
    Csharpminor.EvalExpr ge e le m code v := by
  cases hderef with
  | deref_loc_value chunk value hmode hload =>
      simp [make_load, hmode] at hmake
      cases hmake
      exact Csharpminor.EvalExpr.eval_Eload heval hload
  | deref_loc_reference hmode =>
      simp [make_load, hmode] at hmake
      cases hmake
      exact heval
  | deref_loc_copy hmode =>
      simp [make_load, hmode] at hmake
      cases hmake
      exact heval
  | deref_loc_bitfield sz sg pos width value hload =>
      cases hload with
      | load_bitfield_intro sz sg₁ attr sg pos width m addrValue carrier
          hpos hwidth hfit hsg hmemload =>
          simp only [make_load] at hmake
          unfold make_extract_bitfield at hmake
          have hcond :
              (decide (0 ≤ pos) && decide (0 < width) &&
                decide (pos + width ≤ bitsize_carrier sz)) = true := by
            simp [hpos, hwidth.1, hfit]
          rw [hcond] at hmake
          cases hmake
          have hrange := first_bit_range sz pos width
            hpos hwidth.1 hfit
          have hcarrier : bitsize_carrier sz ≤ 32 := by
            cases sz <;> decide
          have hfit32 : pos + width ≤ 32 := by omega
          have hamount₂ :
              0 ≤ (I32.wordsize : Int) - width ∧
                (I32.wordsize : Int) - width < (I32.wordsize : Int) := by
            simp only [I32.wordsize]
            omega
          have hevalLoad : Csharpminor.EvalExpr ge e le m
              (.Eload (chunk_for_carrier sz) addr) (.Vint carrier) :=
            Csharpminor.EvalExpr.eval_Eload heval hmemload
          have hevalShift : Csharpminor.EvalExpr ge e le m
              (.Ebinop .Oshl (.Eload (chunk_for_carrier sz) addr)
                (make_intconst (I32.repr
                  ((I32.wordsize : Int) - first_bit sz pos width - width))))
              (.Vint (I32.shl carrier (I32.repr
                ((I32.wordsize : Int) - first_bit sz pos width - width)))) := by
            apply Csharpminor.EvalExpr.eval_Ebinop hevalLoad
              (make_intconst_correct ge _ e le m)
            simp [Cminor.eval_binop, Val.shl,
              int_ltu_true _ hrange.2]
          cases hkind :
              (decide (sz = .IBool) || decide (sg = .Unsigned)) with
          | false =>
              simp only [Bool.false_eq_true, if_false]
              apply Csharpminor.EvalExpr.eval_Ebinop hevalShift
                (make_intconst_correct ge _ e le m)
              simp only [Cminor.eval_binop, Val.shr,
                int_ltu_true _ hamount₂, if_true]
              have hcore := signed_bitfield_extract_by_shifts
                pos width carrier hpos hwidth.1 hfit32
              have hextract : I32.shr
                    (I32.shl carrier (I32.repr
                      ((I32.wordsize : Int) - first_bit sz pos width - width)))
                    (I32.repr ((I32.wordsize : Int) - width)) =
                  bitfield_extract sz sg pos width carrier := by
                have hnormalized : bitfield_extract sz sg pos width carrier =
                    I32.sign_ext width.toNat
                      (I32.shru carrier (I32.repr pos)) := by
                  unfold bitfield_extract
                  rw [hkind]
                  rfl
                rw [hnormalized]
                simpa [first_bit, Archi.big_endian] using hcore
              rw [hextract]
          | true =>
              simp only [if_true]
              apply Csharpminor.EvalExpr.eval_Ebinop hevalShift
                (make_intconst_correct ge _ e le m)
              simp only [Cminor.eval_binop, Val.shru,
                int_ltu_true _ hamount₂, if_true]
              have hcore := unsigned_bitfield_extract_by_shifts
                pos width carrier hpos hwidth.1 hfit32
              have hextract : I32.shru
                    (I32.shl carrier (I32.repr
                      ((I32.wordsize : Int) - first_bit sz pos width - width)))
                    (I32.repr ((I32.wordsize : Int) - width)) =
                  bitfield_extract sz sg pos width carrier := by
                have hnormalized : bitfield_extract sz sg pos width carrier =
                    I32.zero_ext width.toNat
                      (I32.shru carrier (I32.repr pos)) := by
                  unfold bitfield_extract
                  rw [hkind]
                  rfl
                rw [hnormalized]
                simpa [first_bit, Archi.big_endian] using hcore
              rw [hextract]

private theorem bitfield_insert_masked (pos width : Int)
    (oldValue newValue : Int32) :
    let amount := I32.repr pos
    let mask := I32.shl (I32.repr ((2 : Int) ^ width.toNat - 1)) amount
    I32.or (I32.and (I32.shl newValue amount) mask)
        (I32.and oldValue (I32.not mask)) =
      I32.or (I32.shl (I32.zero_ext width.toNat newValue) amount)
        (I32.and oldValue (I32.not mask)) := by
  dsimp only
  congr 1
  rw [show I32.repr ((2 : Int) ^ width.toNat - 1) =
      I32.repr (((2 ^ width.toNat - 1 : Nat) : Int)) by
        congr 1
        rw [Int.natCast_sub Nat.one_le_two_pow, Int.natCast_pow]
        rfl]
  rw [I32.and_shl, ← I32.zero_ext_and]

theorem make_store_bitfield_correct [ExternalCalls]
    {f : Csharpminor.Function} {sz : intsize} {sg : signedness}
    {pos width : Int} {dst src : Csharpminor.Expr} {ty : Ctypes.type}
    {k : Csharpminor.Cont} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {b : Block} {ofs : Ptrofs}
    {v : Val} {m' : Mem} {s : Csharpminor.Stmt}
    (hdst : Csharpminor.EvalExpr ge e le m dst (.Vptr b ofs))
    (hsrc : Csharpminor.EvalExpr ge e le m src v)
    (hassign : Clight.assign_loc prog.prog_comp_env ty m b ofs
      (.Bits sz sg pos width) v m')
    (hmake : make_store_bitfield sz sg pos width dst src = .ok s) :
    Csharpminor.Step ge (.State f s k e le m) E0
      (.State f .Sskip k e le m') := by
  cases hassign with
  | assign_loc_bitfield sz sg pos width value m' normalized hstore =>
      cases hstore with
      | store_bitfield_intro sz sg₁ attr sg pos width m addrValue
          oldValue newValue m' hpos hwidth hfit hsg hload hmemstore =>
          unfold make_store_bitfield at hmake
          have hcond :
              (decide (0 ≤ pos) && decide (0 < width) &&
                decide (pos + width ≤ bitsize_carrier sz)) = true := by
            simp [hpos, hwidth.1, hfit]
          rw [hcond] at hmake
          cases hmake
          let amount := first_bit sz pos width
          let mask := I32.shl (I32.repr ((2 : Int) ^ width.toNat - 1))
            (I32.repr amount)
          have hrange := first_bit_range sz pos width hpos hwidth.1 hfit
          have hamount : 0 ≤ amount ∧ amount < (I32.wordsize : Int) := by
            simpa [amount] using hrange.1
          have hamountLtu := int_ltu_true amount hamount
          have hevalLoad : Csharpminor.EvalExpr ge e le m
              (.Eload (chunk_for_carrier sz) dst) (.Vint oldValue) :=
            Csharpminor.EvalExpr.eval_Eload hdst hload
          have hevalShift : Csharpminor.EvalExpr ge e le m
              (.Ebinop .Oshl src (make_intconst (I32.repr amount)))
              (.Vint (I32.shl newValue (I32.repr amount))) := by
            apply Csharpminor.EvalExpr.eval_Ebinop hsrc
              (make_intconst_correct ge _ e le m)
            simp [Cminor.eval_binop, Val.shl, hamountLtu]
          have hevalNew : Csharpminor.EvalExpr ge e le m
              (.Ebinop .Oand
                (.Ebinop .Oshl src (make_intconst (I32.repr amount)))
                (make_intconst mask))
              (.Vint (I32.and
                (I32.shl newValue (I32.repr amount)) mask)) := by
            apply Csharpminor.EvalExpr.eval_Ebinop hevalShift
              (make_intconst_correct ge _ e le m)
            rfl
          have hevalOld : Csharpminor.EvalExpr ge e le m
              (.Ebinop .Oand (.Eload (chunk_for_carrier sz) dst)
                (make_intconst (I32.not mask)))
              (.Vint (I32.and oldValue (I32.not mask))) := by
            apply Csharpminor.EvalExpr.eval_Ebinop hevalLoad
              (make_intconst_correct ge _ e le m)
            rfl
          have hevalCombined : Csharpminor.EvalExpr ge e le m
              (.Ebinop .Oor
                (.Ebinop .Oand
                  (.Ebinop .Oshl src (make_intconst (I32.repr amount)))
                  (make_intconst mask))
                (.Ebinop .Oand (.Eload (chunk_for_carrier sz) dst)
                  (make_intconst (I32.not mask))))
              (.Vint (I32.or
                (I32.and (I32.shl newValue (I32.repr amount)) mask)
                (I32.and oldValue (I32.not mask)))) := by
            apply Csharpminor.EvalExpr.eval_Ebinop hevalNew hevalOld
            rfl
          have hinsert := bitfield_insert_masked amount width
            oldValue newValue
          change Mem.storev (chunk_for_carrier sz) m (.Vptr b ofs)
              (.Vint (I32.or
                (I32.shl (I32.zero_ext width.toNat newValue)
                  (I32.repr amount))
                (I32.and oldValue (I32.not mask)))) = some m' at hmemstore
          rw [← hinsert] at hmemstore
          exact Csharpminor.Step.step_store f (chunk_for_carrier sz) dst _
            k e le m (.Vptr b ofs)
            (.Vint (I32.or
              (I32.and (I32.shl newValue (I32.repr amount)) mask)
              (I32.and oldValue (I32.not mask)))) m'
            hdst hevalCombined hmemstore

theorem make_memcpy_correct [ExternalCalls]
    {f : Csharpminor.Function} {dst src : Csharpminor.Expr}
    {ty : Ctypes.type} {k : Csharpminor.Cont} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {b : Block} {ofs : Ptrofs}
    {v : Val} {m' : Mem} {s : Csharpminor.Stmt}
    (LINK : linkorder cunit prog)
    (hdst : Csharpminor.EvalExpr ge e le m dst (.Vptr b ofs))
    (hsrc : Csharpminor.EvalExpr ge e le m src v)
    (hassign : Clight.assign_loc prog.prog_comp_env ty m b ofs .Full v m')
    (hmode : access_mode ty = .By_copy)
    (hmake : make_memcpy cunit.prog_comp_env dst src ty = .ok s) :
    Csharpminor.Step ge (.State f s k e le m) E0
      (.State f .Sskip k e le m') := by
  cases hassign with
  | assign_loc_value value chunk m' hvalueMode hstore =>
      rw [hmode] at hvalueMode
      contradiction
  | assign_loc_copy srcBlock srcOfs bytes m' copyMode srcAlign dstAlign
      separated hload hstore =>
      unfold make_memcpy at hmake
      obtain ⟨size, hsize, hfinal⟩ := Res.bind_inversion hmake
      cases hfinal
      obtain ⟨hsizeEq, halignEq⟩ :=
        transl_alignof_blockcopy LINK hsize
      subst size
      rw [halignEq]
      apply Csharpminor.Step.step_builtin
        f none
        (.EF_memcpy (Ctypes.sizeof prog.prog_comp_env ty)
          (alignof_blockcopy prog.prog_comp_env ty))
        [dst, src] k e le m
        [.Vptr b ofs, .Vptr srcBlock srcOfs] E0 .Vundef m'
      · exact .eval_Econs hdst (.eval_Econs hsrc .eval_Enil)
      · change ExtcallMemcpySem
          (Ctypes.sizeof prog.prog_comp_env ty)
          (alignof_blockcopy prog.prog_comp_env ty)
          (Genv.to_senv ge)
          [.Vptr b ofs, .Vptr srcBlock srcOfs] m E0 .Vundef m'
        exact .intro b ofs srcBlock srcOfs m bytes m'
          (alignof_blockcopy_1248 prog.prog_comp_env ty)
          (sizeof_pos prog.prog_comp_env ty)
          (sizeof_alignof_blockcopy_compat prog.prog_comp_env ty)
          srcAlign dstAlign separated hload hstore

theorem make_store_correct [ExternalCalls]
    {addr rhs : Csharpminor.Expr} {ty : Ctypes.type} {bf : bitfield}
    {code : Csharpminor.Stmt} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {b : Block} {ofs : Ptrofs}
    {v : Val} {m' : Mem} {f : Csharpminor.Function} {k : Csharpminor.Cont}
    (LINK : linkorder cunit prog)
    (hmake : make_store cunit.prog_comp_env addr ty bf rhs = .ok code)
    (haddr : Csharpminor.EvalExpr ge e le m addr (.Vptr b ofs))
    (hrhs : Csharpminor.EvalExpr ge e le m rhs v)
    (hassign : Clight.assign_loc prog.prog_comp_env ty m b ofs bf v m') :
    Csharpminor.Step ge (.State f code k e le m) E0
      (.State f .Sskip k e le m') := by
  cases hassign with
  | assign_loc_value value chunk m' hmode hmemstore =>
      simp [make_store, hmode] at hmake
      cases hmake
      exact Csharpminor.Step.step_store f chunk addr rhs k e le m
        (.Vptr b ofs) v m' haddr hrhs hmemstore
  | assign_loc_copy srcBlock srcOfs bytes m' hmode srcAlign dstAlign
      separated hload hmemstore =>
      simp only [make_store, hmode] at hmake
      exact make_memcpy_correct cunit prog ge LINK haddr hrhs
        (.assign_loc_copy srcBlock srcOfs bytes m' hmode srcAlign dstAlign
          separated hload hmemstore) hmode hmake
  | assign_loc_bitfield sz sg pos width value m' normalized hstore =>
      simp only [make_store] at hmake
      exact make_store_bitfield_correct prog ge haddr hrhs
        (.assign_loc_bitfield sz sg pos width v m' normalized hstore)
        hmake

theorem make_normalization_correct {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {a : Csharpminor.Expr}
    {v : Val} {ty : Ctypes.type}
    (heval : Csharpminor.EvalExpr ge e le m a v)
    (hwt : Ctyping.wt_val v ty) :
    Csharpminor.EvalExpr ge e le m (make_normalization ty a) v := by
  cases hwt with
  | wt_val_int n sz sg attr hnormalized =>
      cases sz with
      | IBool =>
          cases hnormalized with
          | inl hzero => subst n; exact .eval_Eunop heval rfl
          | inr hone => subst n; exact .eval_Eunop heval rfl
      | I8 =>
          cases sg with
          | Signed =>
              change I32.sign_ext 8 n = n at hnormalized
              apply Csharpminor.EvalExpr.eval_Eunop heval
              simpa [Cminor.eval_unop, Val.sign_ext] using
                congrArg (fun x => some (Vint x)) hnormalized
          | Unsigned =>
              change I32.zero_ext 8 n = n at hnormalized
              apply Csharpminor.EvalExpr.eval_Eunop heval
              simpa [Cminor.eval_unop, Val.zero_ext] using
                congrArg (fun x => some (Vint x)) hnormalized
      | I16 =>
          cases sg with
          | Signed =>
              change I32.sign_ext 16 n = n at hnormalized
              apply Csharpminor.EvalExpr.eval_Eunop heval
              simpa [Cminor.eval_unop, Val.sign_ext] using
                congrArg (fun x => some (Vint x)) hnormalized
          | Unsigned =>
              change I32.zero_ext 16 n = n at hnormalized
              apply Csharpminor.EvalExpr.eval_Eunop heval
              simpa [Cminor.eval_unop, Val.zero_ext] using
                congrArg (fun x => some (Vint x)) hnormalized
      | I32 => exact heval
  | wt_val_undef ty =>
      cases ty with
      | Tint sz sg attr =>
          cases sz with
          | IBool => exact .eval_Eunop heval rfl
          | I8 => cases sg <;> exact .eval_Eunop heval rfl
          | I16 => cases sg <;> exact .eval_Eunop heval rfl
          | I32 => exact heval
      | _ => exact heval
  | _ => exact heval

end Constructors

/-! ## Basic preservation invariants -/

section Correctness

variable (prog : Clight.program) (tprog : Csharpminor.program)
variable (TRANSL : match_prog prog tprog)

private abbrev ge := Clight.globalenv prog
private abbrev tge := Genv.globalenv tprog

include TRANSL in
theorem symbols_preserved (id : Ident) :
    Genv.find_symbol (tge tprog) id =
      Genv.find_symbol (ge prog).genv_genv id := by
  exact Genv.find_symbol_match
    (Genv.globalenvs_match match_fundef match_varinfo prog
      (Ctypes.program_of_program prog) tprog TRANSL) id

include TRANSL in
theorem senv_preserved :
    Senv.equiv (Genv.to_senv (ge prog).genv_genv)
      (Genv.to_senv (tge tprog)) := by
  exact Genv.senv_match match_fundef match_varinfo prog
    (Ctypes.program_of_program prog) tprog TRANSL

include TRANSL in
theorem function_ptr_translated {b : Block} {f : Clight.fundef}
    (hfind : Genv.find_funct_ptr (ge prog).genv_genv b = some f) :
    ∃ cu tf, Genv.find_funct_ptr (tge tprog) b = some tf ∧
      match_fundef cu f tf ∧ linkorder cu prog := by
  exact Genv.find_funct_ptr_match match_fundef match_varinfo prog TRANSL hfind

include TRANSL in
theorem functions_translated {v : Val} {f : Clight.fundef}
    (hfind : Genv.find_funct (ge prog).genv_genv v = some f) :
    ∃ cu tf, Genv.find_funct (tge tprog) v = some tf ∧
      match_fundef cu f tf ∧ linkorder cu prog := by
  exact Genv.find_funct_match match_fundef match_varinfo prog TRANSL hfind

structure match_env (e : Clight.env) (te : Csharpminor.env) : Prop where
  me_local : ∀ id b ty, PTree.get id e = some (b, ty) →
    PTree.get id te = some (b, Ctypes.sizeof (ge prog).genv_cenv ty)
  me_local_inv : ∀ id b sz, PTree.get id te = some (b, sz) →
    ∃ ty, PTree.get id e = some (b, ty)

theorem match_env_globals {e : Clight.env} {te : Csharpminor.env}
    {id : Ident} (hmatch : match_env prog e te)
    (hlocal : PTree.get id e = none) : PTree.get id te = none := by
  cases htarget : PTree.get id te with
  | none => rfl
  | some pair =>
      rcases pair with ⟨b, sz⟩
      obtain ⟨ty, hsource⟩ := hmatch.me_local_inv id b sz htarget
      rw [hlocal] at hsource
      contradiction

theorem match_env_same_blocks {e : Clight.env} {te : Csharpminor.env}
    (hmatch : match_env prog e te) :
    Csharpminor.blocks_of_env te = Clight.blocks_of_env (ge prog) e := by
  let relation : (Block × Ctypes.type) → (Block × Int) → Prop :=
    fun source target => target.1 = source.1 ∧
      target.2 = Ctypes.sizeof (ge prog).genv_cenv source.2
  have helements : ListForall2
      (fun source target => source.1 = target.1 ∧
        relation source.2 target.2)
      (PTree.elements e) (PTree.elements te) := by
    apply PTree.elements_canonical_order relation
    · intro id source hget
      rcases source with ⟨b, ty⟩
      refine ⟨(b, Ctypes.sizeof (ge prog).genv_cenv ty),
        hmatch.me_local id b ty hget, ?_⟩
      exact ⟨rfl, rfl⟩
    · intro id target hget
      rcases target with ⟨b, sz⟩
      obtain ⟨ty, hsource⟩ := hmatch.me_local_inv id b sz hget
      refine ⟨(b, ty), hsource, rfl, ?_⟩
      have hpair :
          (b, Ctypes.sizeof (ge prog).genv_cenv ty) = (b, sz) :=
        Option.some.inj ((hmatch.me_local id b ty hsource).symm.trans hget)
      exact (congrArg Prod.snd hpair).symm
  change (PTree.elements te).map Csharpminor.block_of_binding =
    (PTree.elements e).map (Clight.block_of_binding (ge prog))
  generalize PTree.elements e = sourceElements at helements ⊢
  generalize PTree.elements te = targetElements at helements ⊢
  induction helements with
  | nil => rfl
  | @cons source target sources targets hhead htail ih =>
      rcases hhead with ⟨hkey, hvalue⟩
      rcases hvalue with ⟨hblock, hsize⟩
      rcases source with ⟨sourceId, sourceBlock, sourceTy⟩
      rcases target with ⟨targetId, targetBlock, targetSize⟩
      simp only at hkey hblock hsize
      subst targetId
      subst targetBlock
      subst targetSize
      simp [Csharpminor.block_of_binding, Clight.block_of_binding, ih]

theorem match_env_free_blocks {e : Clight.env} {te : Csharpminor.env}
    {m m' : Mem} (hmatch : match_env prog e te)
    (hfree : Mem.free_list m (Clight.blocks_of_env (ge prog) e) = some m') :
    Mem.free_list m (Csharpminor.blocks_of_env te) = some m' := by
  rw [match_env_same_blocks prog hmatch]
  exact hfree

theorem match_env_empty :
    match_env prog Clight.empty_env Csharpminor.empty_env := by
  constructor
  · intro id b ty hget
    simp [Clight.empty_env, PTree.gempty] at hget
  · intro id b sz hget
    simp [Csharpminor.empty_env, PTree.gempty] at hget

theorem match_env_alloc_variables {cunit : Clight.program}
    (LINK : linkorder cunit prog) {e₁ : Clight.env} {m₁ : Mem}
    {vars : List (Ident × Ctypes.type)} {e₂ : Clight.env} {m₂ : Mem}
    (halloc : Clight.alloc_variables (ge prog) e₁ m₁ vars e₂ m₂) :
    ∀ {tvars : List (Ident × Int)} {te₁ : Csharpminor.env},
      Res.mmap (transl_var cunit.prog_comp_env) vars = .ok tvars →
      match_env prog e₁ te₁ →
      ∃ te₂, Csharpminor.AllocVariables te₁ m₁ tvars te₂ m₂ ∧
        match_env prog e₂ te₂ := by
  induction halloc with
  | alloc_variables_nil e m =>
      intro tvars te₁ htrans hmatch
      simp only [Res.mmap] at htrans
      cases htrans
      exact ⟨te₁, .alloc_variables_nil te₁ m, hmatch⟩
  | alloc_variables_cons e m id ty vars m₁ block m₂ e₂
      hmem htail ih =>
      intro tvars te₁ htrans hmatch
      simp only [Res.mmap] at htrans
      obtain ⟨translatedVar, hvar, hrest⟩ := Res.bind_inversion htrans
      obtain ⟨translatedVars, hvars, hfinal⟩ := Res.bind_inversion hrest
      cases hfinal
      unfold transl_var at hvar
      obtain ⟨size, hsize, hpair⟩ := Res.bind_inversion hvar
      cases hpair
      have hsizeEq := transl_sizeof LINK hsize
      subst size
      have hset : match_env prog (PTree.set id (block, ty) e)
          (PTree.set id
            (block, Ctypes.sizeof (ge prog).genv_cenv ty) te₁) := by
        constructor
        · intro id' block' ty' hget
          by_cases hid : id' = id
          · subst id'
            simp only [PTree.gss] at hget ⊢
            cases Option.some.inj hget
            rfl
          · rw [PTree.gso id' id (block, ty) e hid] at hget
            rw [PTree.gso id' id
              (block, Ctypes.sizeof (ge prog).genv_cenv ty) te₁ hid]
            exact hmatch.me_local id' block' ty' hget
        · intro id' block' size' hget
          by_cases hid : id' = id
          · subst id'
            simp only [PTree.gss] at hget ⊢
            cases Option.some.inj hget
            exact ⟨ty, rfl⟩
          · rw [PTree.gso id' id
              (block, Ctypes.sizeof (ge prog).genv_cenv ty) te₁ hid] at hget
            rw [PTree.gso id' id (block, ty) e hid]
            exact hmatch.me_local_inv id' block' size' hget
      obtain ⟨te₂, htalloc, htmatch⟩ := ih hvars hset
      exact ⟨te₂,
        .alloc_variables_cons te₁ m id
          (Ctypes.sizeof (ge prog).genv_cenv ty) translatedVars
          m₁ block m₂ te₂ hmem htalloc,
        htmatch⟩

theorem create_undef_temps_match
    (temps : List (Ident × Ctypes.type)) :
    Csharpminor.create_undef_temps (temps.map Prod.fst) =
      Clight.create_undef_temps temps := by
  induction temps with
  | nil => rfl
  | cons head tail ih =>
      rcases head with ⟨id, ty⟩
      simp [Csharpminor.create_undef_temps, Clight.create_undef_temps, ih]

theorem bind_parameter_temps_match
    {vars : List (Ident × Ctypes.type)} {vals : List Val}
    {le₁ le₂ : Clight.temp_env}
    (hbind : Clight.bind_parameter_temps vars vals le₁ = some le₂) :
    Csharpminor.bind_parameters (vars.map Prod.fst) vals le₁ = some le₂ := by
  induction vars generalizing vals le₁ with
  | nil =>
      cases vals <;> simp [Clight.bind_parameter_temps,
        Csharpminor.bind_parameters] at hbind ⊢
      exact hbind
  | cons head tail ih =>
      rcases head with ⟨id, ty⟩
      cases vals with
      | nil => simp [Clight.bind_parameter_temps] at hbind
      | cons value values =>
          exact ih hbind

theorem transl_vars_names {ce : composite_env}
    {vars : List (Ident × Ctypes.type)} {tvars : List (Ident × Int)}
    (htrans : Res.mmap (transl_var ce) vars = .ok tvars) :
    tvars.map Prod.fst = Clight.var_names vars := by
  have hrel := Res.mmap_inversion (transl_var ce) htrans
  clear htrans
  induction hrel with
  | nil => rfl
  | @cons source target sources targets hhead htail ih =>
      rcases source with ⟨id, ty⟩
      unfold transl_var at hhead
      obtain ⟨size, hsize, hpair⟩ := Res.bind_inversion hhead
      cases hpair
      simp [Clight.var_names, ih]

/-! ## Semantic preservation for expressions -/

section Expr

variable (cunit : Clight.program) (LINK : linkorder cunit prog)
variable (e : Clight.env) (le : Clight.temp_env) (m : Mem)
variable (te : Csharpminor.env) (MENV : match_env prog e te)

include LINK in
theorem transl_expr_lvalue {a : Clight.expr} {loc : Block} {ofs : Ptrofs}
    {bf : bitfield} {ta : Csharpminor.Expr}
    (heval : Clight.eval_lvalue (ge prog) e le m a loc ofs bf)
    (htrans : transl_expr cunit.prog_comp_env a = .ok ta) :
    ∃ tb, transl_lvalue cunit.prog_comp_env a = .ok (tb, bf) ∧
      make_load tb (Clight.typeof a) bf = .ok ta := by
  cases heval with
  | eval_Evar_local id loc ty hget =>
      exact ⟨.Eaddrof id, rfl, htrans⟩
  | eval_Evar_global id loc ty hlocal hsymbol =>
      exact ⟨.Eaddrof id, rfl, htrans⟩
  | eval_Ederef arg ty loc ofs harg =>
      simp only [transl_expr] at htrans
      obtain ⟨targ, htarg, hload⟩ := Res.bind_inversion htrans
      refine ⟨targ, ?_, hload⟩
      simp [transl_lvalue, htarg]
  | eval_Efield_struct arg field ty loc ofs id co attr delta bf
      harg htype hcomp hoff =>
      simp only [transl_expr] at htrans
      obtain ⟨targ, htarg, hrest⟩ := Res.bind_inversion htrans
      obtain ⟨translated, hfield, hload⟩ := Res.bind_inversion hrest
      rcases translated with ⟨address, translatedBf⟩
      unfold make_field_access at hfield
      simp only [htype] at hfield
      cases hget : PTree.get id cunit.prog_comp_env with
      | none => simp [hget] at hfield
      | some sourceCo =>
          simp only [hget] at hfield
          obtain ⟨fieldResult, hsourceOffset, hfinal⟩ :=
            Res.bind_inversion hfield
          rcases fieldResult with ⟨sourceDelta, sourceBf⟩
          cases hfinal
          obtain ⟨htargetComp, hoffStable⟩ :=
            field_offset_stable (f := field) LINK hget
          have hco : sourceCo = co := Option.some.inj
            (htargetComp.symm.trans hcomp)
          subst sourceCo
          change field_offset prog.prog_comp_env field co.co_members =
            .ok (delta, bf) at hoff
          rw [hoffStable] at hoff
          have hpairs : (sourceDelta, sourceBf) = (delta, bf) :=
            Res.ok.inj (hsourceOffset.symm.trans hoff)
          cases hpairs
          refine ⟨_, ?_, hload⟩
          simp [transl_lvalue, htarg, make_field_access, htype, hget,
            hsourceOffset]
  | eval_Efield_union arg field ty loc ofs id co attr delta bf
      harg htype hcomp hoff =>
      simp only [transl_expr] at htrans
      obtain ⟨targ, htarg, hrest⟩ := Res.bind_inversion htrans
      obtain ⟨translated, hfield, hload⟩ := Res.bind_inversion hrest
      rcases translated with ⟨address, translatedBf⟩
      unfold make_field_access at hfield
      simp only [htype] at hfield
      cases hget : PTree.get id cunit.prog_comp_env with
      | none => simp [hget] at hfield
      | some sourceCo =>
          simp only [hget] at hfield
          obtain ⟨fieldResult, hsourceOffset, hfinal⟩ :=
            Res.bind_inversion hfield
          rcases fieldResult with ⟨sourceDelta, sourceBf⟩
          cases hfinal
          obtain ⟨htargetComp, hoffStable⟩ :=
            union_field_offset_stable (f := field) LINK hget
          have hco : sourceCo = co := Option.some.inj
            (htargetComp.symm.trans hcomp)
          subst sourceCo
          change union_field_offset prog.prog_comp_env field co.co_members =
            .ok (delta, bf) at hoff
          rw [hoffStable] at hoff
          have hpairs : (sourceDelta, sourceBf) = (delta, bf) :=
            Res.ok.inj (hsourceOffset.symm.trans hoff)
          cases hpairs
          refine ⟨_, ?_, hload⟩
          simp [transl_lvalue, htarg, make_field_access, htype, hget,
            hsourceOffset]

mutual
  private theorem transl_expr_correct_aux
      (prog : Clight.program) (tprog : Csharpminor.program)
      (TRANSL : match_prog prog tprog)
      (cunit : Clight.program) (LINK : linkorder cunit prog)
      (e : Clight.env) (le : Clight.temp_env) (m : Mem)
      (te : Csharpminor.env) (MENV : match_env prog e te)
      {a : Clight.expr} {v : Val}
      (heval : Clight.eval_expr (ge prog) e le m a v) :
      ∀ ta, transl_expr cunit.prog_comp_env a = .ok ta →
        Csharpminor.EvalExpr (tge tprog) te le m ta v := by
    intro ta htrans
    cases heval with
    | eval_Econst_int i ty =>
        simp only [transl_expr] at htrans
        cases htrans
        exact make_intconst_correct (tge tprog) i te le m
    | eval_Econst_float value ty =>
        simp only [transl_expr] at htrans
        cases htrans
        exact make_floatconst_correct (tge tprog) value te le m
    | eval_Econst_single value ty =>
        simp only [transl_expr] at htrans
        cases htrans
        exact make_singleconst_correct (tge tprog) value te le m
    | eval_Econst_long i ty =>
        simp only [transl_expr] at htrans
        cases htrans
        exact make_longconst_correct (tge tprog) i te le m
    | eval_Etempvar id ty value hget =>
        simp only [transl_expr] at htrans
        cases htrans
        exact .eval_Evar hget
    | eval_Eaddrof arg ty loc ofs hlvalue =>
        simp only [transl_expr] at htrans
        obtain ⟨translated, hlvalueTrans, hrest⟩ :=
          Res.bind_inversion htrans
        rcases translated with ⟨targ, translatedBf⟩
        cases translatedBf with
        | Full =>
            cases hrest
            exact (transl_lvalue_correct_aux prog tprog TRANSL cunit LINK
              e le m te MENV hlvalue targ .Full hlvalueTrans).2
        | Bits sz sg pos width => simp at hrest
    | eval_Eunop op arg ty value result harg hsem =>
        simp only [transl_expr] at htrans
        obtain ⟨targ, htarg, hop⟩ := Res.bind_inversion htrans
        exact transl_unop_correct (tge tprog) hop hsem
          (transl_expr_correct_aux prog tprog TRANSL cunit LINK e le m te
            MENV harg targ htarg)
    | eval_Ebinop op left right ty leftValue rightValue result
        hleft hright hsem =>
        simp only [transl_expr] at htrans
        obtain ⟨tleft, htleft, hrest⟩ := Res.bind_inversion htrans
        obtain ⟨tright, htright, hop⟩ := Res.bind_inversion hrest
        exact transl_binop_correct cunit prog (tge tprog) LINK hop hsem
          (transl_expr_correct_aux prog tprog TRANSL cunit LINK e le m te
            MENV hleft tleft htleft)
          (transl_expr_correct_aux prog tprog TRANSL cunit LINK e le m te
            MENV hright tright htright)
    | eval_Ecast arg ty value result harg hsem =>
        simp only [transl_expr] at htrans
        obtain ⟨targ, htarg, hcast⟩ := Res.bind_inversion htrans
        exact make_cast_correct (tge tprog) hcast
          (transl_expr_correct_aux prog tprog TRANSL cunit LINK e le m te
            MENV harg targ htarg) hsem
    | eval_Esizeof ty₁ ty =>
        simp only [transl_expr] at htrans
        obtain ⟨size, hsize, hresult⟩ := Res.bind_inversion htrans
        cases hresult
        rw [transl_sizeof LINK hsize]
        exact make_ptrofsconst_correct (tge tprog)
          (Ctypes.sizeof prog.prog_comp_env ty₁) te le m
    | eval_Ealignof ty₁ ty =>
        simp only [transl_expr] at htrans
        obtain ⟨align, halign, hresult⟩ := Res.bind_inversion htrans
        cases hresult
        rw [transl_alignof LINK halign]
        exact make_ptrofsconst_correct (tge tprog)
          (Ctypes.alignof prog.prog_comp_env ty₁) te le m
    | eval_Elvalue arg loc ofs bf value hlvalue hderef =>
        obtain ⟨targ, htarg, hload⟩ :=
          transl_expr_lvalue prog cunit LINK e le m hlvalue htrans
        exact make_load_correct (tge tprog) hload
          (transl_lvalue_correct_aux prog tprog TRANSL cunit LINK e le m te
            MENV hlvalue targ bf htarg).2 hderef
  termination_by (sizeOf a, 1)
  decreasing_by
    all_goals
      subst_vars
      first
      | exact Prod.Lex.right _ (by omega)
      | exact Prod.Lex.left _ _ (by simp <;> omega)

  private theorem transl_lvalue_correct_aux
      (prog : Clight.program) (tprog : Csharpminor.program)
      (TRANSL : match_prog prog tprog)
      (cunit : Clight.program) (LINK : linkorder cunit prog)
      (e : Clight.env) (le : Clight.temp_env) (m : Mem)
      (te : Csharpminor.env) (MENV : match_env prog e te)
      {a : Clight.expr} {b : Block} {ofs : Ptrofs} {bf : bitfield}
      (heval : Clight.eval_lvalue (ge prog) e le m a b ofs bf) :
      ∀ ta bf', transl_lvalue cunit.prog_comp_env a = .ok (ta, bf') →
        bf = bf' ∧
          Csharpminor.EvalExpr (tge tprog) te le m ta (.Vptr b ofs) := by
    intro ta bf' htrans
    cases heval with
    | eval_Evar_local id loc ty hget =>
        simp only [transl_lvalue] at htrans
        cases htrans
        refine ⟨rfl, .eval_Eaddrof (.eval_var_addr_local te id b _
          (MENV.me_local id b ty hget))⟩
    | eval_Evar_global id loc ty hlocal hsymbol =>
        simp only [transl_lvalue] at htrans
        cases htrans
        refine ⟨rfl, .eval_Eaddrof (.eval_var_addr_global te id b
          (match_env_globals prog MENV hlocal) ?_)⟩
        rw [symbols_preserved prog tprog TRANSL]
        exact hsymbol
    | eval_Ederef arg ty loc ofs harg =>
        simp only [transl_lvalue] at htrans
        obtain ⟨targ, htarg, hresult⟩ := Res.bind_inversion htrans
        cases hresult
        exact ⟨rfl, transl_expr_correct_aux prog tprog TRANSL cunit LINK
          e le m te MENV harg ta htarg⟩
    | eval_Efield_struct arg field ty loc ofs id co attr delta bf
        harg htype hcomp hoff =>
        simp only [transl_lvalue] at htrans
        obtain ⟨targ, htarg, hfield⟩ := Res.bind_inversion htrans
        unfold make_field_access at hfield
        simp only [htype] at hfield
        cases hget : PTree.get id cunit.prog_comp_env with
        | none => simp [hget] at hfield
        | some sourceCo =>
            simp only [hget] at hfield
            obtain ⟨fieldResult, hsourceOffset, hfinal⟩ :=
              Res.bind_inversion hfield
            rcases fieldResult with ⟨sourceDelta, sourceBf⟩
            cases hfinal
            obtain ⟨htargetComp, hoffStable⟩ :=
              field_offset_stable (f := field) LINK hget
            have hco : sourceCo = co := Option.some.inj
              (htargetComp.symm.trans hcomp)
            subst sourceCo
            change field_offset prog.prog_comp_env field co.co_members =
              .ok (delta, bf) at hoff
            rw [hoffStable] at hoff
            have hpairs : (sourceDelta, sourceBf) = (delta, bf) :=
              Res.ok.inj (hsourceOffset.symm.trans hoff)
            cases hpairs
            refine ⟨rfl, ?_⟩
            apply Csharpminor.EvalExpr.eval_Ebinop
              (transl_expr_correct_aux prog tprog TRANSL cunit LINK e le m
                te MENV harg targ htarg)
              (make_longconst_correct (tge tprog) (I64.repr delta) te le m)
            simp [Cminor.eval_binop, Val.addl, Archi.ptr64,
              POfs.of_int64_eq, POfs.repr]
    | eval_Efield_union arg field ty loc ofs id co attr delta bf
        harg htype hcomp hoff =>
        simp only [transl_lvalue] at htrans
        obtain ⟨targ, htarg, hfield⟩ := Res.bind_inversion htrans
        unfold make_field_access at hfield
        simp only [htype] at hfield
        cases hget : PTree.get id cunit.prog_comp_env with
        | none => simp [hget] at hfield
        | some sourceCo =>
            simp only [hget] at hfield
            obtain ⟨fieldResult, hsourceOffset, hfinal⟩ :=
              Res.bind_inversion hfield
            rcases fieldResult with ⟨sourceDelta, sourceBf⟩
            cases hfinal
            obtain ⟨htargetComp, hoffStable⟩ :=
              union_field_offset_stable (f := field) LINK hget
            have hco : sourceCo = co := Option.some.inj
              (htargetComp.symm.trans hcomp)
            subst sourceCo
            change union_field_offset prog.prog_comp_env field co.co_members =
              .ok (delta, bf) at hoff
            rw [hoffStable] at hoff
            have hpairs : (sourceDelta, sourceBf) = (delta, bf) :=
              Res.ok.inj (hsourceOffset.symm.trans hoff)
            cases hpairs
            refine ⟨rfl, ?_⟩
            apply Csharpminor.EvalExpr.eval_Ebinop
              (transl_expr_correct_aux prog tprog TRANSL cunit LINK e le m
                te MENV harg targ htarg)
              (make_longconst_correct (tge tprog) (I64.repr delta) te le m)
            simp [Cminor.eval_binop, Val.addl, Archi.ptr64,
              POfs.of_int64_eq, POfs.repr]
  termination_by (sizeOf a, 0)
  decreasing_by
    all_goals
      subst_vars
      exact Prod.Lex.left _ _ (by simp <;> omega)
end

include LINK MENV TRANSL in
theorem transl_expr_lvalue_correct :
    (∀ {a : Clight.expr} {v : Val},
      Clight.eval_expr (ge prog) e le m a v →
      ∀ ta, transl_expr cunit.prog_comp_env a = .ok ta →
        Csharpminor.EvalExpr (tge tprog) te le m ta v) ∧
    (∀ {a : Clight.expr} {b : Block} {ofs : Ptrofs} {bf : bitfield},
      Clight.eval_lvalue (ge prog) e le m a b ofs bf →
      ∀ ta bf', transl_lvalue cunit.prog_comp_env a = .ok (ta, bf') →
        bf = bf' ∧
          Csharpminor.EvalExpr (tge tprog) te le m ta (.Vptr b ofs)) := by
  constructor
  · exact fun heval => transl_expr_correct_aux prog tprog TRANSL cunit LINK
      e le m te MENV heval
  · exact fun heval => transl_lvalue_correct_aux prog tprog TRANSL cunit LINK
      e le m te MENV heval

include LINK MENV TRANSL in
theorem transl_expr_correct {a : Clight.expr} {v : Val}
    (heval : Clight.eval_expr (ge prog) e le m a v)
    {ta : Csharpminor.Expr}
    (htrans : transl_expr cunit.prog_comp_env a = .ok ta) :
    Csharpminor.EvalExpr (tge tprog) te le m ta v := by
  exact (transl_expr_lvalue_correct prog tprog TRANSL cunit LINK
    e le m te MENV).1 heval ta htrans

include LINK MENV TRANSL in
theorem transl_lvalue_correct {a : Clight.expr} {b : Block}
    {ofs : Ptrofs} {bf : bitfield}
    (heval : Clight.eval_lvalue (ge prog) e le m a b ofs bf)
    {ta : Csharpminor.Expr} {bf' : bitfield}
    (htrans : transl_lvalue cunit.prog_comp_env a = .ok (ta, bf')) :
    bf = bf' ∧
      Csharpminor.EvalExpr (tge tprog) te le m ta (.Vptr b ofs) := by
  exact (transl_expr_lvalue_correct prog tprog TRANSL cunit LINK
    e le m te MENV).2 heval ta bf' htrans

include LINK MENV TRANSL in
theorem transl_arglist_correct {al : List Clight.expr}
    {tyl : List Ctypes.type} {vl : List Val}
    (heval : Clight.eval_exprlist (ge prog) e le m al tyl vl)
    {tal : List Csharpminor.Expr}
    (htrans : transl_arglist cunit.prog_comp_env al tyl = .ok tal) :
    Csharpminor.EvalExprList (tge tprog) te le m tal vl := by
  induction heval generalizing tal with
  | eval_Enil =>
      simp only [transl_arglist] at htrans
      cases htrans
      exact .eval_Enil
  | eval_Econs arg args ty tys value castValue values harg hcast htail ih =>
      simp only [transl_arglist] at htrans
      obtain ⟨targ, htarg, hrest⟩ := Res.bind_inversion htrans
      obtain ⟨tcast, htcast, hrest⟩ := Res.bind_inversion hrest
      obtain ⟨targs, htargs, hresult⟩ := Res.bind_inversion hrest
      cases hresult
      exact .eval_Econs
        (make_cast_correct (tge tprog) htcast
          (transl_expr_correct prog tprog TRANSL cunit LINK e le m te MENV
            harg htarg) hcast)
        (ih htargs)

theorem transl_arglist_typed {al : List Clight.expr}
    {tyl : List Ctypes.type} {vl : List Val}
    (heval : Clight.eval_exprlist (ge prog) e le m al tyl vl) :
    Val.has_argtype_list vl (tyl.map argtype_of_type) := by
  induction heval with
  | eval_Enil => exact .nil
  | eval_Econs arg args ty tys value castValue values harg hcast htail ih =>
      exact .cons
        (val_casted_has_argtype castValue ty
          (cast_val_is_casted value (Clight.typeof arg) ty castValue m hcast))
        ih

theorem typlist_of_arglist_eq {al : List Clight.expr}
    {tyl : List Ctypes.type} {vl : List Val}
    (heval : Clight.eval_exprlist (ge prog) e le m al tyl vl) :
    typlist_of_arglist al tyl = tyl.map argtype_of_type := by
  induction heval with
  | eval_Enil => rfl
  | eval_Econs arg args ty tys value castValue values harg hcast htail ih =>
      simp [typlist_of_arglist, ih]

end Expr

/-! ## Semantic preservation for statements -/

inductive match_transl : Csharpminor.Stmt → Csharpminor.Cont →
    Csharpminor.Stmt → Csharpminor.Cont → Prop where
  | match_transl_0 (ts : Csharpminor.Stmt) (tk : Csharpminor.Cont) :
      match_transl ts tk ts tk
  | match_transl_1 (ts : Csharpminor.Stmt) (tk : Csharpminor.Cont) :
      match_transl (.Sblock ts) tk ts (.Kblock tk)

variable [ExternalCalls]

theorem match_transl_step {ts : Csharpminor.Stmt} {tk : Csharpminor.Cont}
    {ts' : Csharpminor.Stmt} {tk' : Csharpminor.Cont}
    {f : Csharpminor.Function} {te : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem}
    (hmatch : match_transl (.Sblock ts) tk ts' tk') :
    Smallstep.Star Csharpminor.Step (tge tprog)
      (.State f ts' tk' te le m) E0 (.State f ts (.Kblock tk) te le m) := by
  cases hmatch with
  | match_transl_0 =>
      exact Smallstep.star_one Csharpminor.Step
        (.step_block f ts tk te le m)
  | match_transl_1 => exact .refl _

inductive match_cont (prog : Clight.program) (tprog : Csharpminor.program) :
    composite_env → Ctypes.type → Nat → Nat → Clight.cont →
      Csharpminor.Cont → Prop where
  | match_Kstop (ce : composite_env) (tyret : Ctypes.type)
      (nbrk ncnt : Nat) :
      match_cont prog tprog ce tyret nbrk ncnt .Kstop .Kstop
  | match_Kseq {ce : composite_env} {tyret : Ctypes.type}
      {nbrk ncnt : Nat} {s : Clight.statement} {k : Clight.cont}
      {ts : Csharpminor.Stmt} {tk : Csharpminor.Cont}
      (htrans : transl_statement ce tyret nbrk ncnt s = .ok ts)
      (hcont : match_cont prog tprog ce tyret nbrk ncnt k tk) :
      match_cont prog tprog ce tyret nbrk ncnt (.Kseq s k) (.Kseq ts tk)
  | match_Kloop1 {ce : composite_env} {tyret : Ctypes.type}
      {s₁ s₂ : Clight.statement} {k : Clight.cont}
      {ts₁ ts₂ : Csharpminor.Stmt} {nbrk ncnt : Nat}
      {tk : Csharpminor.Cont}
      (htrans₁ : transl_statement ce tyret 1 0 s₁ = .ok ts₁)
      (htrans₂ : transl_statement ce tyret 0 (Nat.succ ncnt) s₂ = .ok ts₂)
      (hcont : match_cont prog tprog ce tyret nbrk ncnt k tk) :
      match_cont prog tprog ce tyret 1 0 (.Kloop1 s₁ s₂ k)
        (.Kblock (.Kseq ts₂
          (.Kseq (.Sloop (.Sseq (.Sblock ts₁) ts₂)) (.Kblock tk))))
  | match_Kloop2 {ce : composite_env} {tyret : Ctypes.type}
      {s₁ s₂ : Clight.statement} {k : Clight.cont}
      {ts₁ ts₂ : Csharpminor.Stmt} {nbrk ncnt : Nat}
      {tk : Csharpminor.Cont}
      (htrans₁ : transl_statement ce tyret 1 0 s₁ = .ok ts₁)
      (htrans₂ : transl_statement ce tyret 0 (Nat.succ ncnt) s₂ = .ok ts₂)
      (hcont : match_cont prog tprog ce tyret nbrk ncnt k tk) :
      match_cont prog tprog ce tyret 0 (Nat.succ ncnt) (.Kloop2 s₁ s₂ k)
        (.Kseq (.Sloop (.Sseq (.Sblock ts₁) ts₂)) (.Kblock tk))
  | match_Kswitch {ce : composite_env} {tyret : Ctypes.type}
      {nbrk ncnt : Nat} {k : Clight.cont} {tk : Csharpminor.Cont}
      (hcont : match_cont prog tprog ce tyret nbrk ncnt k tk) :
      match_cont prog tprog ce tyret 0 (Nat.succ ncnt) (.Kswitch k)
        (.Kblock tk)
  | match_Kcall {ce : composite_env} {tyret : Ctypes.type}
      {nbrk ncnt nbrk' ncnt' : Nat} {f : Clight.function}
      {e : Clight.env} {k : Clight.cont} {id : Option Ident}
      {tf : Csharpminor.Function} {te : Csharpminor.env}
      {le : Clight.temp_env} {tk : Csharpminor.Cont} {cu : Clight.program}
      (hlink : linkorder cu prog)
      (htrans : transl_function cu.prog_comp_env f = .ok tf)
      (henv : match_env prog e te)
      (hcont : match_cont prog tprog cu.prog_comp_env f.fn_return
        nbrk' ncnt' k tk) :
      match_cont prog tprog ce tyret nbrk ncnt (.Kcall id f e le k)
        (.Kcall id tf te le tk)
  | match_Kcall_normalize {ce : composite_env} {tyret : Ctypes.type}
      {nbrk ncnt nbrk' ncnt' : Nat} {f : Clight.function}
      {e : Clight.env} {k : Clight.cont} {id : Ident}
      {a : Csharpminor.Expr} {tf : Csharpminor.Function}
      {te : Csharpminor.env} {le : Clight.temp_env}
      {tk : Csharpminor.Cont} {cu : Clight.program}
      (hlink : linkorder cu prog)
      (htrans : transl_function cu.prog_comp_env f = .ok tf)
      (henv : match_env prog e te)
      (hcont : match_cont prog tprog cu.prog_comp_env f.fn_return
        nbrk' ncnt' k tk)
      (hnormalize : ∀ v e le m, wt_val v tyret → PTree.get id le = some v →
        Csharpminor.EvalExpr (tge tprog) e le m a v) :
      match_cont prog tprog ce tyret nbrk ncnt (.Kcall (some id) f e le k)
        (.Kcall (some id) tf te le (.Kseq (.Sset id a) tk))

inductive match_states (prog : Clight.program) (tprog : Csharpminor.program) :
    Clight.state → Csharpminor.State → Prop where
  | match_state {f : Clight.function} {nbrk ncnt : Nat}
      {s : Clight.statement} {k : Clight.cont} {e : Clight.env}
      {le : Clight.temp_env} {m : Mem} {tf : Csharpminor.Function}
      {ts : Csharpminor.Stmt} {tk : Csharpminor.Cont}
      {te : Csharpminor.env} {ts' : Csharpminor.Stmt}
      {tk' : Csharpminor.Cont} {cu : Clight.program}
      (hlink : linkorder cu prog)
      (htransFn : transl_function cu.prog_comp_env f = .ok tf)
      (htrans : transl_statement cu.prog_comp_env f.fn_return nbrk ncnt s =
        .ok ts)
      (htransMatch : match_transl ts tk ts' tk')
      (henv : match_env prog e te)
      (hcont : match_cont prog tprog cu.prog_comp_env f.fn_return
        nbrk ncnt k tk) :
      match_states prog tprog (.State f s k e le m)
        (.State tf ts' tk' te le m)
  | match_callstate {fd : Clight.fundef} {args : List Val}
      {k : Clight.cont} {m : Mem} {tfd : Csharpminor.fundef}
      {tk : Csharpminor.Cont} {targs : List Ctypes.type}
      {tres : Ctypes.type} {cconv : CallingConvention}
      {cu : Clight.program} {ce : composite_env}
      (hlink : linkorder cu prog)
      (htrans : match_fundef cu fd tfd)
      (hcont : match_cont prog tprog ce tres 0 0 k tk)
      (hcall : Clight.is_call_cont k)
      (htype : Clight.type_of_fundef fd = .Tfunction targs tres cconv)
      (hargs : Val.has_argtype_list args (targs.map argtype_of_type)) :
      match_states prog tprog (.Callstate fd args k m) (.Callstate tfd args tk m)
  | match_returnstate {result : Val} {tres : Ctypes.type}
      {k : Clight.cont} {m : Mem} {tk : Csharpminor.Cont}
      {ce : composite_env}
      (hcont : match_cont prog tprog ce tres 0 0 k tk)
      (hresult : wt_val result tres) :
      match_states prog tprog (.Returnstate result k m)
        (.Returnstate result tk m)

omit [ExternalCalls] in
theorem match_states_skip {f : Clight.function} {e : Clight.env}
    {le : Clight.temp_env} {te : Csharpminor.env} {nbrk ncnt : Nat}
    {k : Clight.cont} {tf : Csharpminor.Function} {tk : Csharpminor.Cont}
    {m : Mem} {cu : Clight.program} (hlink : linkorder cu prog)
    (htransFn : transl_function cu.prog_comp_env f = .ok tf)
    (henv : match_env prog e te)
    (hcont : match_cont prog tprog cu.prog_comp_env f.fn_return
      nbrk ncnt k tk) :
    match_states prog tprog (.State f .Sskip k e le m)
      (.State tf .Sskip tk te le m) := by
  exact .match_state hlink htransFn rfl (.match_transl_0 _ _) henv hcont

omit [ExternalCalls] in
private theorem find_label_make_store_none (lbl : Clight.label)
    {ce : composite_env} {addr rhs : Csharpminor.Expr}
    {ty : Ctypes.type} {bf : bitfield} {ts : Csharpminor.Stmt}
    {tk : Csharpminor.Cont}
    (hmake : make_store ce addr ty bf rhs = .ok ts) :
    Csharpminor.find_label lbl ts tk = none := by
  cases bf with
  | Full =>
      simp only [make_store] at hmake
      cases hmode : access_mode ty with
      | By_value chunk =>
          simp only [hmode] at hmake
          cases hmake
          rfl
      | By_reference => simp [hmode] at hmake
      | By_copy =>
          simp only [hmode, make_memcpy] at hmake
          obtain ⟨size, hsize, hresult⟩ := Res.bind_inversion hmake
          cases hresult
          rfl
      | By_nothing => simp [hmode] at hmake
  | Bits sz sg pos width =>
      simp only [make_store, make_store_bitfield] at hmake
      split at hmake
      · cases hmake
        rfl
      · contradiction

omit [ExternalCalls] in
private theorem make_store_ne_block {ce : composite_env}
    {addr rhs : Csharpminor.Expr} {ty : Ctypes.type} {bf : bitfield}
    {ts body : Csharpminor.Stmt}
    (hmake : make_store ce addr ty bf rhs = .ok ts) :
    ts ≠ .Sblock body := by
  intro hblock
  subst ts
  cases bf with
  | Full =>
      simp only [make_store] at hmake
      cases hmode : access_mode ty with
      | By_value chunk => simp [hmode] at hmake
      | By_reference => simp [hmode] at hmake
      | By_copy =>
          simp only [hmode, make_memcpy] at hmake
          obtain ⟨size, hsize, hresult⟩ := Res.bind_inversion hmake
          cases hresult
      | By_nothing => simp [hmode] at hmake
  | Bits sz sg pos width =>
      simp only [make_store, make_store_bitfield] at hmake
      split at hmake <;> simp_all

omit [ExternalCalls] in
private theorem find_label_make_funcall_none (lbl : Clight.label)
    (dst : Option Ident) (res : Ctypes.type) (sg : Signature)
    (fn : Csharpminor.Expr) (args : List Csharpminor.Expr)
    (tk : Csharpminor.Cont) :
    Csharpminor.find_label lbl (make_funcall dst res sg fn args) tk = none := by
  unfold make_funcall
  split <;> simp [Csharpminor.find_label]

omit [ExternalCalls] in
mutual
  theorem transl_find_label (lbl : Clight.label) (ce : composite_env)
      (tyret : Ctypes.type) {s : Clight.statement} {nbrk ncnt : Nat}
      {k : Clight.cont} {ts : Csharpminor.Stmt} {tk : Csharpminor.Cont}
      (htrans : transl_statement ce tyret nbrk ncnt s = .ok ts)
      (hcont : match_cont prog tprog ce tyret nbrk ncnt k tk) :
      match Clight.find_label lbl s k with
      | none => Csharpminor.find_label lbl ts tk = none
      | some (s', k') =>
          ∃ ts' tk' nbrk' ncnt',
            Csharpminor.find_label lbl ts tk = some (ts', tk') ∧
            transl_statement ce tyret nbrk' ncnt' s' = .ok ts' ∧
            match_cont prog tprog ce tyret nbrk' ncnt' k' tk' := by
    cases s with
    | Sskip =>
        cases htrans
        rfl
    | Sassign lhs rhs =>
        simp only [transl_statement] at htrans
        obtain ⟨translatedLhs, hlhs, hrest⟩ := Res.bind_inversion htrans
        rcases translatedLhs with ⟨tlhs, bf⟩
        obtain ⟨trhs, hrhs, hrest⟩ := Res.bind_inversion hrest
        obtain ⟨tcast, hcast, hstore⟩ := Res.bind_inversion hrest
        exact find_label_make_store_none lbl hstore
    | Sset id rhs =>
        simp only [transl_statement] at htrans
        obtain ⟨trhs, hrhs, hresult⟩ := Res.bind_inversion htrans
        cases hresult
        rfl
    | Scall dst fn args =>
        simp only [transl_statement] at htrans
        cases hclass : classify_fun (Clight.typeof fn) with
        | fun_case_f params res cc =>
            simp only [hclass] at htrans
            obtain ⟨tfn, htfn, hrest⟩ := Res.bind_inversion htrans
            obtain ⟨targs, htargs, hresult⟩ := Res.bind_inversion hrest
            cases hresult
            exact find_label_make_funcall_none lbl dst res
              { sig_args := typlist_of_arglist args params
                sig_res := rettype_of_type res
                sig_cc := cc } tfn targs tk
        | fun_default => simp [hclass] at htrans
    | Sbuiltin dst ef tyargs args =>
        simp only [transl_statement] at htrans
        obtain ⟨targs, htargs, hresult⟩ := Res.bind_inversion htrans
        cases hresult
        rfl
    | Ssequence first second =>
        simp only [transl_statement] at htrans
        obtain ⟨tfirst, hfirstTrans, hrest⟩ := Res.bind_inversion htrans
        obtain ⟨tsecond, hsecondTrans, hresult⟩ := Res.bind_inversion hrest
        cases hresult
        have hfirst := transl_find_label lbl ce tyret hfirstTrans
          (.match_Kseq hsecondTrans hcont)
        cases hsource : Clight.find_label lbl first (.Kseq second k) with
        | none =>
            rw [hsource] at hfirst
            have hsecond := transl_find_label lbl ce tyret hsecondTrans hcont
            simpa only [Clight.find_label, hsource, Csharpminor.find_label,
              hfirst] using hsecond
        | some result =>
            rcases result with ⟨s', k'⟩
            rw [hsource] at hfirst
            obtain ⟨ts', tk', nbrk', ncnt', hfind, hstmt, hmatch⟩ := hfirst
            simp only [Clight.find_label, hsource]
            refine ⟨ts', tk', nbrk', ncnt', ?_, hstmt, hmatch⟩
            simp only [Csharpminor.find_label]
            rw [hfind]
    | Sifthenelse cond ifso ifnot =>
        simp only [transl_statement] at htrans
        obtain ⟨tcond, htcond, hrest⟩ := Res.bind_inversion htrans
        obtain ⟨tifso, hifsoTrans, hrest⟩ := Res.bind_inversion hrest
        obtain ⟨tifnot, hifnotTrans, hresult⟩ := Res.bind_inversion hrest
        cases hresult
        have hifso := transl_find_label lbl ce tyret hifsoTrans hcont
        cases hsource : Clight.find_label lbl ifso k with
        | none =>
            rw [hsource] at hifso
            have hifnot := transl_find_label lbl ce tyret hifnotTrans hcont
            simpa only [Clight.find_label, hsource, Csharpminor.find_label,
              hifso] using hifnot
        | some result =>
            rcases result with ⟨s', k'⟩
            rw [hsource] at hifso
            obtain ⟨ts', tk', nbrk', ncnt', hfind, hstmt, hmatch⟩ := hifso
            simp only [Clight.find_label, hsource]
            refine ⟨ts', tk', nbrk', ncnt', ?_, hstmt, hmatch⟩
            simp only [Csharpminor.find_label]
            rw [hfind]
    | Sloop body iter =>
        simp only [transl_statement] at htrans
        obtain ⟨tbody, hbodyTrans, hrest⟩ := Res.bind_inversion htrans
        obtain ⟨titer, hiterTrans, hresult⟩ := Res.bind_inversion hrest
        cases hresult
        have hbody := transl_find_label lbl ce tyret hbodyTrans
          (.match_Kloop1 hbodyTrans hiterTrans hcont)
        cases hsource : Clight.find_label lbl body (.Kloop1 body iter k) with
        | none =>
            rw [hsource] at hbody
            have hiter := transl_find_label lbl ce tyret hiterTrans
              (.match_Kloop2 hbodyTrans hiterTrans hcont)
            simpa only [Clight.find_label, hsource, Csharpminor.find_label,
              hbody] using hiter
        | some result =>
            rcases result with ⟨s', k'⟩
            rw [hsource] at hbody
            obtain ⟨ts', tk', nbrk', ncnt', hfind, hstmt, hmatch⟩ := hbody
            simp only [Clight.find_label, hsource]
            refine ⟨ts', tk', nbrk', ncnt', ?_, hstmt, hmatch⟩
            simp only [Csharpminor.find_label]
            rw [hfind]
    | Sbreak =>
        cases htrans
        rfl
    | Scontinue =>
        cases htrans
        rfl
    | Sreturn result =>
        cases result with
        | none =>
            cases htrans
            rfl
        | some arg =>
            simp only [transl_statement] at htrans
            obtain ⟨targ, htarg, hrest⟩ := Res.bind_inversion htrans
            obtain ⟨tcast, htcast, hresult⟩ := Res.bind_inversion hrest
            cases hresult
            rfl
    | Sswitch arg cases =>
        simp only [transl_statement] at htrans
        obtain ⟨targ, htarg, hrest⟩ := Res.bind_inversion htrans
        obtain ⟨tcases, hcases, hresult⟩ := Res.bind_inversion hrest
        cases hclass : classify_switch (Clight.typeof arg) with
        | switch_case_i =>
            simp only [hclass] at hresult
            cases hresult
            simpa only [Clight.find_label, Csharpminor.find_label] using
              transl_find_label_ls lbl ce tyret hcases (.match_Kswitch hcont)
        | switch_case_l =>
            simp only [hclass] at hresult
            cases hresult
            simpa only [Clight.find_label, Csharpminor.find_label] using
              transl_find_label_ls lbl ce tyret hcases (.match_Kswitch hcont)
        | switch_default => simp [hclass] at hresult
    | Slabel label body =>
        simp only [transl_statement] at htrans
        obtain ⟨tbody, hbodyTrans, hresult⟩ := Res.bind_inversion htrans
        cases hresult
        by_cases heq : lbl = label
        · simp only [Clight.find_label, Csharpminor.find_label, if_pos heq]
          exact ⟨tbody, tk, nbrk, ncnt, rfl, hbodyTrans, hcont⟩
        · simpa only [Clight.find_label, Csharpminor.find_label,
            if_neg heq] using transl_find_label lbl ce tyret hbodyTrans hcont
    | Sgoto label =>
        cases htrans
        rfl
  termination_by (sizeOf s, 1)
  decreasing_by
    all_goals
      subst_vars
      first
      | exact Prod.Lex.right _ (by omega)
      | exact Prod.Lex.left _ _ (by simp <;> omega)

  theorem transl_find_label_ls (lbl : Clight.label) (ce : composite_env)
      (tyret : Ctypes.type) {ls : Clight.labeled_statements}
      {nbrk ncnt : Nat} {k : Clight.cont} {tls : Csharpminor.LblStmt}
      {tk : Csharpminor.Cont}
      (htrans : transl_lbl_stmt ce tyret nbrk ncnt ls = .ok tls)
      (hcont : match_cont prog tprog ce tyret nbrk ncnt k tk) :
      match Clight.find_label_ls lbl ls k with
      | none => Csharpminor.find_label_ls lbl tls tk = none
      | some (s', k') =>
          ∃ ts' tk' nbrk' ncnt',
            Csharpminor.find_label_ls lbl tls tk = some (ts', tk') ∧
            transl_statement ce tyret nbrk' ncnt' s' = .ok ts' ∧
            match_cont prog tprog ce tyret nbrk' ncnt' k' tk' := by
    cases ls with
    | LSnil =>
        cases htrans
        rfl
    | LScons key body tail =>
        simp only [transl_lbl_stmt] at htrans
        obtain ⟨tbody, hbodyTrans, hrest⟩ := Res.bind_inversion htrans
        obtain ⟨ttail, htailTrans, hresult⟩ := Res.bind_inversion hrest
        cases hresult
        have hbody := transl_find_label lbl ce tyret hbodyTrans
          (.match_Kseq (transl_lbl_stmt_2 htailTrans) hcont)
        cases hsource : Clight.find_label lbl body
            (.Kseq (Clight.seq_of_labeled_statement tail) k) with
        | none =>
            rw [hsource] at hbody
            have htail := transl_find_label_ls lbl ce tyret htailTrans hcont
            simpa only [Clight.find_label_ls, hsource,
              Csharpminor.find_label_ls, hbody] using htail
        | some result =>
            rcases result with ⟨s', k'⟩
            rw [hsource] at hbody
            obtain ⟨ts', tk', nbrk', ncnt', hfind, hstmt, hmatch⟩ := hbody
            simp only [Clight.find_label_ls, hsource]
            refine ⟨ts', tk', nbrk', ncnt', ?_, hstmt, hmatch⟩
            simp only [Csharpminor.find_label_ls]
            rw [hfind]
  termination_by (sizeOf ls, 0)
  decreasing_by
    all_goals
      subst_vars
      exact Prod.Lex.left _ _ (by simp <;> omega)
end

omit [ExternalCalls] in
theorem match_cont_call_cont {ce ce' : composite_env}
    {tyret : Ctypes.type} {nbrk ncnt nbrk' ncnt' : Nat}
    {k : Clight.cont} {tk : Csharpminor.Cont}
    (hcont : match_cont prog tprog ce tyret nbrk ncnt k tk) :
    match_cont prog tprog ce' tyret nbrk' ncnt'
      (Clight.call_cont k) (Csharpminor.call_cont tk) := by
  induction hcont with
  | match_Kstop => exact .match_Kstop ce' _ nbrk' ncnt'
  | match_Kseq htrans hinner ih =>
      simpa [Clight.call_cont, Csharpminor.call_cont] using ih
  | match_Kloop1 htrans₁ htrans₂ hinner ih =>
      simpa [Clight.call_cont, Csharpminor.call_cont] using ih
  | match_Kloop2 htrans₁ htrans₂ hinner ih =>
      simpa [Clight.call_cont, Csharpminor.call_cont] using ih
  | match_Kswitch hinner ih =>
      simpa [Clight.call_cont, Csharpminor.call_cont] using ih
  | match_Kcall hlink htrans henv hinner ih =>
      exact .match_Kcall hlink htrans henv hinner
  | match_Kcall_normalize hlink htrans henv hinner hnormalize ih =>
      exact .match_Kcall_normalize hlink htrans henv hinner hnormalize

omit [ExternalCalls] in
theorem match_cont_is_call_cont {ce ce' : composite_env}
    {tyret : Ctypes.type} {nbrk ncnt nbrk' ncnt' : Nat}
    {k : Clight.cont} {tk : Csharpminor.Cont}
    (hcont : match_cont prog tprog ce tyret nbrk ncnt k tk)
    (hcall : Clight.is_call_cont k) :
    match_cont prog tprog ce' tyret nbrk' ncnt' k tk ∧
      Csharpminor.is_call_cont tk := by
  cases hcont with
  | match_Kstop => exact ⟨.match_Kstop ce' tyret nbrk' ncnt', trivial⟩
  | match_Kseq => contradiction
  | match_Kloop1 => contradiction
  | match_Kloop2 => contradiction
  | match_Kswitch => contradiction
  | match_Kcall hlink htrans henv hinner =>
      exact ⟨.match_Kcall hlink htrans henv hinner, trivial⟩
  | match_Kcall_normalize hlink htrans henv hinner hnormalize =>
      exact ⟨.match_Kcall_normalize hlink htrans henv hinner hnormalize,
        trivial⟩

include TRANSL in
theorem transl_step {source₁ : Clight.state} {trace : Trace}
    {source₂ : Clight.state}
    (hstep : Clight.step2 (ge prog) source₁ trace source₂)
    {target₁ : Csharpminor.State}
    (hmatch : match_states prog tprog source₁ target₁) :
    ∃ target₂, Smallstep.Plus Csharpminor.Step (tge tprog)
      target₁ trace target₂ ∧ match_states prog tprog source₂ target₂ := by
  cases hstep <;> cases hmatch
  case step_assign.match_state =>
    rename_i f lhs rhs k e le m loc ofs sourceBf rawValue value m'
      hlvalue hrvalue hcast hassign nbrk ncnt tf ts tk te ts' tk' cu
      hlink htransMatch htransFn htrans hcont henv
    simp only [transl_statement] at htrans
    obtain ⟨translatedLhs, hlhs, hrest⟩ := Res.bind_inversion htrans
    rcases translatedLhs with ⟨tlhs, targetBf⟩
    obtain ⟨trhs, hrhs, hrest⟩ := Res.bind_inversion hrest
    obtain ⟨tcast, htcast, hstore⟩ := Res.bind_inversion hrest
    cases htransMatch with
    | match_transl_0 =>
        obtain ⟨hbf, hlhsEval⟩ := transl_lvalue_correct prog tprog TRANSL
          cu hlink e le m te henv hlvalue hlhs
        subst targetBf
        have hrhsEval := transl_expr_correct prog tprog TRANSL cu hlink
          e le m te henv hrvalue hrhs
        have hcastEval := make_cast_correct (tge tprog) htcast hrhsEval hcast
        refine ⟨_, Smallstep.plus_one Csharpminor.Step
          (make_store_correct cu prog (tge tprog) hlink hstore hlhsEval
            hcastEval hassign), ?_⟩
        exact match_states_skip prog tprog hlink htransFn henv hcont
    | match_transl_1 body tk =>
        exact (make_store_ne_block hstore rfl).elim
  case step_set.match_state =>
    rename_i f id rhs k e le m value heval nbrk ncnt tf ts tk te ts' tk'
      cu hlink htransMatch htransFn htrans hcont henv
    simp only [transl_statement] at htrans
    obtain ⟨trhs, hrhs, hresult⟩ := Res.bind_inversion htrans
    cases hresult
    cases htransMatch
    refine ⟨_, Smallstep.plus_one Csharpminor.Step
      (.step_set tf id trhs tk te le m value ?_), ?_⟩
    · exact transl_expr_correct prog tprog TRANSL cu hlink e le m te henv
        heval hrhs
    · exact match_states_skip prog tprog hlink htransFn henv hcont
  case step_call.match_state =>
    rename_i caller optid fn args k e le m params res cc vf vargs fd
      hclass hfn hargs hfind htype nbrk ncnt tf ts tk te ts' tk' cu
      hlink htransMatch htransFn htrans hcont henv
    simp only [transl_statement, hclass] at htrans
    obtain ⟨tfn, htfn, hrest⟩ := Res.bind_inversion htrans
    obtain ⟨targs, htargs, hresult⟩ := Res.bind_inversion hrest
    cases hresult
    obtain ⟨calleeUnit, tfd, hfindTarget, hfdTrans, hcalleeLink⟩ :=
      functions_translated prog tprog TRANSL hfind
    let sg : Signature :=
      { sig_args := typlist_of_arglist args params
        sig_res := rettype_of_type res
        sig_cc := cc }
    have hsig : Csharpminor.funsig tfd = sg := by
      unfold sg
      rw [typlist_of_arglist_eq prog e le m hargs]
      exact transl_fundef_sig2 hfdTrans htype
    have hfnEval := transl_expr_correct prog tprog TRANSL cu hlink
      e le m te henv hfn htfn
    have hargsEval := transl_arglist_correct prog tprog TRANSL cu hlink
      e le m te henv hargs htargs
    have hargsTyped := transl_arglist_typed prog e le m hargs
    cases optid with
    | none =>
        simp only [make_funcall] at htransMatch
        cases htransMatch
        refine ⟨_, Smallstep.plus_one Csharpminor.Step
          (.step_call tf none sg tfn targs tk te le m vf vargs tfd
            hfnEval hargsEval hfindTarget hsig), ?_⟩
        exact .match_callstate hcalleeLink hfdTrans
          (.match_Kcall (ce := calleeUnit.prog_comp_env)
            hlink htransFn henv hcont) trivial htype hargsTyped
    | some id =>
        cases hnormalize : return_value_needs_normalization sg.sig_res with
        | false =>
            change return_value_needs_normalization (rettype_of_type res) =
              false at hnormalize
            simp only [make_funcall, hnormalize] at htransMatch
            cases htransMatch
            refine ⟨_, Smallstep.plus_one Csharpminor.Step
              (.step_call tf (some id) sg tfn targs tk te le m vf vargs tfd
                hfnEval hargsEval hfindTarget hsig), ?_⟩
            exact .match_callstate hcalleeLink hfdTrans
              (.match_Kcall (ce := calleeUnit.prog_comp_env)
                hlink htransFn henv hcont) trivial htype hargsTyped
        | true =>
            change return_value_needs_normalization (rettype_of_type res) =
              true at hnormalize
            simp only [make_funcall, hnormalize] at htransMatch
            cases htransMatch
            refine ⟨_, Smallstep.plus_two Csharpminor.Step
              (.step_seq tf (.Scall (some id) sg tfn targs)
                (.Sset id (make_normalization res (.Evar id))) tk te le m)
              (.step_call tf (some id) sg tfn targs
                (.Kseq (.Sset id (make_normalization res (.Evar id))) tk)
                te le m vf vargs tfd hfnEval hargsEval hfindTarget hsig) rfl,
              ?_⟩
            exact .match_callstate hcalleeLink hfdTrans
              (.match_Kcall_normalize (ce := calleeUnit.prog_comp_env)
                hlink htransFn henv hcont (by
                  intro value targetEnv targetTemps targetMem hwt hget
                  exact make_normalization_correct (tge tprog)
                    (.eval_Evar hget) hwt)) trivial htype hargsTyped
  case step_builtin.match_state =>
    rename_i trace caller optid ef tyargs args k e le m vargs result m'
      hargs hext nbrk ncnt tf ts tk te ts' tk' cu hlink htransMatch
      htransFn htrans hcont henv
    simp only [transl_statement] at htrans
    obtain ⟨targs, htargs, hresult⟩ := Res.bind_inversion htrans
    cases hresult
    cases htransMatch
    have hargsEval := transl_arglist_correct prog tprog TRANSL cu hlink
      e le m te henv hargs htargs
    have hextTarget : external_call ef (Genv.to_senv (tge tprog))
        vargs m trace result m' :=
      external_call_symbols_preserved ef
        (Genv.to_senv (ge prog).genv_genv) (Genv.to_senv (tge tprog))
        vargs m trace result m' (senv_preserved prog tprog TRANSL) hext
    refine ⟨_, Smallstep.plus_one Csharpminor.Step
      (.step_builtin tf optid ef targs tk te le m vargs trace result m'
        hargsEval hextTarget), ?_⟩
    cases optid with
    | none => exact match_states_skip prog tprog hlink htransFn henv hcont
    | some id => exact match_states_skip prog tprog hlink htransFn henv hcont
  case step_seq.match_state =>
    rename_i f first second k e le m nbrk ncnt tf ts tk te ts' tk' cu
      hlink htransMatch htransFn htrans hcont henv
    simp only [transl_statement] at htrans
    obtain ⟨tfirst, hfirst, hrest⟩ := Res.bind_inversion htrans
    obtain ⟨tsecond, hsecond, hresult⟩ := Res.bind_inversion hrest
    cases hresult
    cases htransMatch
    refine ⟨_, Smallstep.plus_one Csharpminor.Step
      (.step_seq tf tfirst tsecond tk te le m), ?_⟩
    exact .match_state hlink htransFn hfirst (.match_transl_0 _ _) henv
      (.match_Kseq hsecond hcont)
  case step_skip_seq.match_state =>
    rename_i f s k e le m nbrk ncnt tf ts tk te ts' tk' cu hlink
      htransMatch htransFn htrans hcont henv
    cases htrans
    cases htransMatch
    cases hcont with
    | match_Kseq hstmt hinner =>
        refine ⟨_, Smallstep.plus_one Csharpminor.Step
          (.step_skip_seq tf _ _ te le m), ?_⟩
        exact .match_state hlink htransFn hstmt (.match_transl_0 _ _) henv
          hinner
  case step_continue_seq.match_state =>
    rename_i f s k e le m nbrk ncnt tf ts tk te ts' tk' cu hlink
      htransMatch htransFn htrans hcont henv
    cases htrans
    cases htransMatch
    cases hcont with
    | match_Kseq hstmt hinner =>
        refine ⟨_, Smallstep.plus_one Csharpminor.Step
          (.step_exit_seq tf ncnt _ _ te le m), ?_⟩
        exact .match_state hlink htransFn rfl (.match_transl_0 _ _) henv
          hinner
  case step_break_seq.match_state =>
    rename_i f s k e le m nbrk ncnt tf ts tk te ts' tk' cu hlink
      htransMatch htransFn htrans hcont henv
    cases htrans
    cases htransMatch
    cases hcont with
    | match_Kseq hstmt hinner =>
        refine ⟨_, Smallstep.plus_one Csharpminor.Step
          (.step_exit_seq tf nbrk _ _ te le m), ?_⟩
        exact .match_state hlink htransFn rfl (.match_transl_0 _ _) henv
          hinner
  case step_ifthenelse.match_state =>
    rename_i f cond ifso ifnot k e le m value choice heval hbool
      nbrk ncnt tf ts tk te ts' tk' cu hlink htransMatch htransFn htrans
      hcont henv
    simp only [transl_statement] at htrans
    obtain ⟨tcond, htcond, hrest⟩ := Res.bind_inversion htrans
    obtain ⟨tifso, hifso, hrest⟩ := Res.bind_inversion hrest
    obtain ⟨tifnot, hifnot, hresult⟩ := Res.bind_inversion hrest
    cases hresult
    cases htransMatch
    have hcondEval := transl_expr_correct prog tprog TRANSL cu hlink
      e le m te henv heval htcond
    obtain ⟨boolValue, hboolEval, htargetBool⟩ :=
      make_boolean_correct (tge tprog) hcondEval hbool
    refine ⟨_, Smallstep.plus_one Csharpminor.Step
      (.step_ifthenelse tf (make_boolean tcond (Clight.typeof cond))
        tifso tifnot tk te le m boolValue choice hboolEval htargetBool), ?_⟩
    cases choice <;>
      first
      | exact .match_state hlink htransFn hifnot (.match_transl_0 _ _)
          henv hcont
      | exact .match_state hlink htransFn hifso (.match_transl_0 _ _)
          henv hcont
  case step_loop.match_state =>
    rename_i f body iter k e le m nbrk ncnt tf ts tk te ts' tk' cu
      hlink htransMatch htransFn htrans hcont henv
    simp only [transl_statement] at htrans
    obtain ⟨tbody, hbody, hrest⟩ := Res.bind_inversion htrans
    obtain ⟨titer, hiter, hresult⟩ := Res.bind_inversion hrest
    cases hresult
    let tloop : Csharpminor.Stmt := .Sloop (.Sseq (.Sblock tbody) titer)
    have hnormalize : Smallstep.Star Csharpminor.Step (tge tprog)
        (.State tf ts' tk' te le m)
        E0 (.State tf tloop (.Kblock tk) te le m) := by
      simpa [tloop] using
        (match_transl_step tprog htransMatch)
    have hsteps : Smallstep.Plus Csharpminor.Step (tge tprog)
        (.State tf tloop (.Kblock tk) te le m) E0
        (.State tf tbody
          (.Kblock (.Kseq titer (.Kseq tloop (.Kblock tk)))) te le m) := by
      exact Smallstep.plus_three Csharpminor.Step
        (.step_loop tf (.Sseq (.Sblock tbody) titer) (.Kblock tk) te le m)
        (.step_seq tf (.Sblock tbody) titer
          (.Kseq tloop (.Kblock tk)) te le m)
        (.step_block tf tbody
          (.Kseq titer (.Kseq tloop (.Kblock tk))) te le m) rfl
    refine ⟨_, Smallstep.star_plus_trans Csharpminor.Step hnormalize hsteps rfl,
      ?_⟩
    exact .match_state hlink htransFn hbody (.match_transl_0 _ _) henv
      (.match_Kloop1 hbody hiter hcont)
  case step_skip_or_continue_loop1.match_state =>
    rename_i f body iter k e le m sourceStmt hsource nbrk ncnt tf ts tk
      te ts' tk' cu hlink htransMatch htransFn htrans hcont henv
    rcases hsource with hskip | hcontinue
    · subst sourceStmt
      cases htrans
      cases htransMatch
      cases hcont with
      | match_Kloop1 hbody hiter hinner =>
          refine ⟨_, Smallstep.plus_two Csharpminor.Step
            (.step_skip_block tf _ te le m)
            (.step_skip_seq tf _ _ te le m) rfl, ?_⟩
          exact .match_state hlink htransFn hiter (.match_transl_0 _ _) henv
            (.match_Kloop2 hbody hiter hinner)
    · subst sourceStmt
      cases htrans
      cases htransMatch
      cases hcont with
      | match_Kloop1 hbody hiter hinner =>
          refine ⟨_, Smallstep.plus_two Csharpminor.Step
            (.step_exit_block_0 tf _ te le m)
            (.step_skip_seq tf _ _ te le m) rfl, ?_⟩
          exact .match_state hlink htransFn hiter (.match_transl_0 _ _) henv
            (.match_Kloop2 hbody hiter hinner)
  case step_break_loop1.match_state =>
    rename_i f body iter k e le m nbrk ncnt tf ts tk te ts' tk' cu
      hlink htransMatch htransFn htrans hcont henv
    cases htrans
    cases htransMatch
    cases hcont with
    | match_Kloop1 hbody hiter hinner =>
        refine ⟨_, Smallstep.plus_left' Csharpminor.Step
          (.step_exit_block_succ tf 0 _ te le m)
          (Smallstep.plus_three Csharpminor.Step
            (.step_exit_seq tf 0 _ _ te le m)
            (.step_exit_seq tf 0 _ _ te le m)
            (.step_exit_block_0 tf _ te le m) rfl) rfl, ?_⟩
        exact match_states_skip prog tprog hlink htransFn henv hinner
  case step_skip_loop2.match_state =>
    rename_i f body iter k e le m nbrk ncnt tf ts tk te ts' tk' cu
      hlink htransMatch htransFn htrans hcont henv
    cases htrans
    cases htransMatch
    cases hcont with
    | match_Kloop2 hbody hiter hinner =>
        refine ⟨_, Smallstep.plus_one Csharpminor.Step
          (.step_skip_seq tf _ _ te le m), ?_⟩
        exact .match_state hlink htransFn
          (by simp [transl_statement, hbody, hiter])
          (.match_transl_1 _ _) henv hinner
  case step_break_loop2.match_state =>
    rename_i f body iter k e le m nbrk ncnt tf ts tk te ts' tk' cu
      hlink htransMatch htransFn htrans hcont henv
    cases htrans
    cases htransMatch
    cases hcont with
    | match_Kloop2 hbody hiter hinner =>
        refine ⟨_, Smallstep.plus_two Csharpminor.Step
          (.step_exit_seq tf 0 _ _ te le m)
          (.step_exit_block_0 tf _ te le m) rfl, ?_⟩
        exact match_states_skip prog tprog hlink htransFn henv hinner
  case step_return_0.match_state =>
    rename_i f k e le m m' hfree nbrk ncnt tf ts tk te ts' tk' cu
      hlink htransMatch htransFn htrans hcont henv
    cases htrans
    cases htransMatch
    have hfreeTarget := match_env_free_blocks prog henv hfree
    refine ⟨_, Smallstep.plus_one Csharpminor.Step
      (.step_return_0 tf tk te le m m' hfreeTarget), ?_⟩
    exact .match_returnstate
      (match_cont_call_cont (ce' := cu.prog_comp_env) prog tprog hcont)
      (.wt_val_undef _)
  case step_return_1.match_state =>
    rename_i f arg k e le m value result m' heval hcast hfree
      nbrk ncnt tf ts tk te ts' tk' cu hlink htransMatch htransFn htrans
      hcont henv
    simp only [transl_statement] at htrans
    obtain ⟨targ, htarg, hrest⟩ := Res.bind_inversion htrans
    obtain ⟨tcast, htcast, hresult⟩ := Res.bind_inversion hrest
    cases hresult
    cases htransMatch
    have hargEval := transl_expr_correct prog tprog TRANSL cu hlink
      e le m te henv heval htarg
    have hcastEval := make_cast_correct (tge tprog) htcast hargEval hcast
    have hfreeTarget := match_env_free_blocks prog henv hfree
    refine ⟨_, Smallstep.plus_one Csharpminor.Step
      (.step_return_1 tf tcast tk te le m result m' hcastEval hfreeTarget),
      ?_⟩
    exact .match_returnstate
      (match_cont_call_cont (ce' := cu.prog_comp_env) prog tprog hcont)
      (wt_val_casted (cast_val_is_casted value (Clight.typeof arg)
        f.fn_return result m hcast))
  case step_skip_call.match_state =>
    rename_i f k e le m m' hcall hfree nbrk ncnt tf ts tk te ts' tk' cu
      hlink htransMatch htransFn htrans hcont henv
    cases htrans
    cases htransMatch
    obtain ⟨hcont', htargetCall⟩ := match_cont_is_call_cont prog tprog
      (ce' := cu.prog_comp_env) (nbrk' := 0) (ncnt' := 0) hcont hcall
    have hfreeTarget := match_env_free_blocks prog henv hfree
    refine ⟨_, Smallstep.plus_one Csharpminor.Step
      (.step_skip_call tf tk te le m m' htargetCall hfreeTarget), ?_⟩
    exact .match_returnstate hcont' (.wt_val_undef _)
  case step_switch.match_state =>
    rename_i f arg cases k e le m value key heval hswitch nbrk ncnt
      tf ts tk te ts' tk' cu hlink htransMatch htransFn htrans hcont henv
    simp only [transl_statement] at htrans
    obtain ⟨targ, htarg, hrest⟩ := Res.bind_inversion htrans
    obtain ⟨tcases, hcases, hresult⟩ := Res.bind_inversion hrest
    have hargEval := transl_expr_correct prog tprog TRANSL cu hlink
      e le m te henv heval htarg
    cases hclass : classify_switch (Clight.typeof arg) with
    | switch_case_i =>
        simp only [hclass] at hresult
        cases hresult
        have hswitchArg : switch_argument false value key := by
          cases value with
          | Vint i =>
              simp only [sem_switch_arg, hclass] at hswitch
              cases hswitch
              exact .switch_argument_32 i
          | _ => simp [sem_switch_arg, hclass] at hswitch
        have hnormalize : Smallstep.Star Csharpminor.Step (tge tprog)
            (.State tf ts' tk' te le m) E0
            (.State tf (.Sswitch false targ tcases) (.Kblock tk) te le m) :=
          match_transl_step tprog htransMatch
        have htargetStep := Csharpminor.Step.step_switch tf false targ tcases
          (.Kblock tk) te le m value key hargEval hswitchArg
        refine ⟨_, Smallstep.star_plus_trans Csharpminor.Step hnormalize
          (Smallstep.plus_one Csharpminor.Step htargetStep) rfl, ?_⟩
        exact .match_state hlink htransFn
          (transl_lbl_stmt_2 (transl_lbl_stmt_1 key hcases))
          (.match_transl_0 _ _) henv (.match_Kswitch hcont)
    | switch_case_l =>
        simp only [hclass] at hresult
        cases hresult
        have hswitchArg : switch_argument true value key := by
          cases value with
          | Vlong i =>
              simp only [sem_switch_arg, hclass] at hswitch
              cases hswitch
              exact .switch_argument_64 i
          | _ => simp [sem_switch_arg, hclass] at hswitch
        have hnormalize : Smallstep.Star Csharpminor.Step (tge tprog)
            (.State tf ts' tk' te le m) E0
            (.State tf (.Sswitch true targ tcases) (.Kblock tk) te le m) :=
          match_transl_step tprog htransMatch
        have htargetStep := Csharpminor.Step.step_switch tf true targ tcases
          (.Kblock tk) te le m value key hargEval hswitchArg
        refine ⟨_, Smallstep.star_plus_trans Csharpminor.Step hnormalize
          (Smallstep.plus_one Csharpminor.Step htargetStep) rfl, ?_⟩
        exact .match_state hlink htransFn
          (transl_lbl_stmt_2 (transl_lbl_stmt_1 key hcases))
          (.match_transl_0 _ _) henv (.match_Kswitch hcont)
    | switch_default => simp [hclass] at hresult
  case step_skip_break_switch.match_state =>
    rename_i f sourceStmt k e le m hsource nbrk ncnt tf ts tk te ts' tk'
      cu hlink htransMatch htransFn htrans hcont henv
    rcases hsource with hskip | hbreak
    · subst sourceStmt
      cases htrans
      cases htransMatch
      cases hcont with
      | match_Kswitch hinner =>
          refine ⟨_, Smallstep.plus_one Csharpminor.Step
            (.step_skip_block tf _ te le m), ?_⟩
          exact match_states_skip prog tprog hlink htransFn henv hinner
    · subst sourceStmt
      cases htrans
      cases htransMatch
      cases hcont with
      | match_Kswitch hinner =>
          refine ⟨_, Smallstep.plus_one Csharpminor.Step
            (.step_exit_block_0 tf _ te le m), ?_⟩
          exact match_states_skip prog tprog hlink htransFn henv hinner
  case step_continue_switch.match_state =>
    rename_i f k e le m nbrk ncnt tf ts tk te ts' tk' cu hlink
      htransMatch htransFn htrans hcont henv
    cases htrans
    cases htransMatch
    cases hcont with
    | match_Kswitch hinner =>
        refine ⟨_, Smallstep.plus_one Csharpminor.Step
          (.step_exit_block_succ tf _ _ te le m), ?_⟩
        exact .match_state hlink htransFn rfl (.match_transl_0 _ _) henv
          hinner
  case step_label.match_state =>
    rename_i f label body k e le m nbrk ncnt tf ts tk te ts' tk' cu
      hlink htransMatch htransFn htrans hcont henv
    simp only [transl_statement] at htrans
    obtain ⟨tbody, hbody, hresult⟩ := Res.bind_inversion htrans
    cases hresult
    cases htransMatch
    refine ⟨_, Smallstep.plus_one Csharpminor.Step
      (.step_label tf label tbody tk te le m), ?_⟩
    exact .match_state hlink htransFn hbody (.match_transl_0 _ _) henv hcont
  case step_goto.match_state =>
    rename_i f label k e le m body k' hfind nbrk ncnt tf ts tk te ts' tk'
      cu hlink htransMatch htransFn htrans hcont henv
    cases htrans
    cases htransMatch
    have hfunction := htransFn
    unfold transl_function at hfunction
    obtain ⟨tbody, hbody, hrest⟩ := Res.bind_inversion hfunction
    obtain ⟨tvars, hvars, hresult⟩ := Res.bind_inversion hrest
    cases hresult
    have hlabel := transl_find_label (prog := prog) (tprog := tprog)
      label cu.prog_comp_env f.fn_return hbody
      (match_cont_call_cont prog tprog hcont)
    rw [hfind] at hlabel
    obtain ⟨tbody', tk', nbrk', ncnt', hfindTarget, hbody', hcont'⟩ :=
      hlabel
    refine ⟨_, Smallstep.plus_one Csharpminor.Step
      (.step_goto _ label _ te le m tbody' tk' hfindTarget), ?_⟩
    exact .match_state hlink htransFn hbody' (.match_transl_0 _ _) henv
      hcont'
  case step_internal_function.match_callstate =>
    rename_i f vargs k m e le m₁ hentry tfd tk targs tres cc cu ce
      hlink htrans htype hargs hcont hcall
    cases hentry
    cases htrans
    rename_i hvars hparams hdisjoint halloc hbind tf hfunction
    have hfunctionFull := hfunction
    unfold transl_function at hfunction
    obtain ⟨tbody, hbody, hrest⟩ := Res.bind_inversion hfunction
    obtain ⟨tvars, hvarsTrans, hresult⟩ := Res.bind_inversion hrest
    cases hresult
    simp only [Clight.type_of_fundef, Clight.type_of_function] at htype
    cases htype
    obtain ⟨hcont', htargetCall⟩ := match_cont_is_call_cont prog tprog
      (ce' := cu.prog_comp_env) (nbrk' := 1) (ncnt' := 0) hcont hcall
    obtain ⟨targetEnv, hallocTarget, henv⟩ :=
      match_env_alloc_variables prog hlink halloc hvarsTrans
        (match_env_empty prog)
    have htargetVars : ListNorepet (tvars.map Prod.fst) := by
      rw [transl_vars_names hvarsTrans]
      exact hvars
    have htargetParams : ListNorepet (f.fn_params.map Prod.fst) := by
      simpa [Clight.var_names] using hparams
    have htargetDisjoint : ListDisjoint (f.fn_params.map Prod.fst)
        (f.fn_temps.map Prod.fst) := by
      simpa [Clight.var_names] using hdisjoint
    have hbindTarget : Csharpminor.bind_parameters
        (f.fn_params.map Prod.fst) vargs
        (Csharpminor.create_undef_temps (f.fn_temps.map Prod.fst)) =
          some le := by
      rw [create_undef_temps_match]
      exact bind_parameter_temps_match hbind
    let targetFn : Csharpminor.Function :=
      { fn_sig := signature_of_function f
        fn_params := f.fn_params.map Prod.fst
        fn_vars := tvars
        fn_temps := f.fn_temps.map Prod.fst
        fn_body := tbody }
    have hargsTarget : Val.has_argtype_list vargs targetFn.fn_sig.sig_args := by
      simpa [targetFn, signature_of_function, type_of_params, List.map_map,
        Function.comp_def] using hargs
    refine ⟨_, Smallstep.plus_one Csharpminor.Step
      (.step_internal_function targetFn vargs tk m m₁ targetEnv le
        hargsTarget htargetVars htargetParams htargetDisjoint hallocTarget
        hbindTarget), ?_⟩
    exact .match_state hlink (by simpa [targetFn] using hfunctionFull) hbody
      (.match_transl_0 _ _) henv hcont'
  case step_external_function.match_callstate =>
    rename_i trace ef sourceArgs sourceRes sourceCc vargs k m result m'
      hext tfd tk targs tres cc cu ce hlink htrans htype hargs hcont hcall
    cases htrans
    rename_i hsig
    simp only [Clight.type_of_fundef] at htype
    cases htype
    have hextTarget : external_call ef (Genv.to_senv (tge tprog))
        vargs m trace result m' :=
      external_call_symbols_preserved ef
        (Genv.to_senv (ge prog).genv_genv) (Genv.to_senv (tge tprog))
        vargs m trace result m' (senv_preserved prog tprog TRANSL) hext
    refine ⟨_, Smallstep.plus_one Csharpminor.Step
      (.step_external_function ef vargs tk m trace result m' hextTarget), ?_⟩
    apply match_states.match_returnstate hcont
    apply has_rettype_wt_val
    have htyped := external_call_well_typed_gen ef
      (Genv.to_senv (ge prog).genv_genv) vargs m trace result m' hext
    rw [hsig] at htyped
    exact htyped
  case step_returnstate.match_returnstate =>
    rename_i value optid f e le k m tres tk ce hresult hcont
    cases hcont with
    | match_Kcall hlink htransFn henv hinner =>
        refine ⟨_, Smallstep.plus_one Csharpminor.Step
          (.step_return value optid _ _ _ _ m), ?_⟩
        cases optid with
        | none =>
            exact match_states.match_state hlink htransFn rfl
              (.match_transl_0 _ _) henv hinner
        | some id =>
            exact match_states.match_state hlink htransFn rfl
              (.match_transl_0 _ _) henv hinner
    | match_Kcall_normalize hlink htransFn henv hinner hnormalize =>
        rename_i nbrk' ncnt' id a tf te tk cu
        have hevalNormalize := hnormalize value te (PTree.set id value le) m
          hresult (PTree.gss id value le)
        refine ⟨_, Smallstep.plus_three Csharpminor.Step
          (.step_return value (some id) tf te le
            (.Kseq (.Sset id a) tk) m)
          (.step_skip_seq tf (.Sset id a) tk te (PTree.set id value le) m)
          (.step_set tf id a tk te (PTree.set id value le) m value
            hevalNormalize) rfl, ?_⟩
        simpa [Clight.set_opttemp, Cminor.set_optvar, PTree.set2] using
          (match_states.match_state hlink htransFn rfl
            (.match_transl_0 _ _) henv hinner)

omit [ExternalCalls] in
include TRANSL in
theorem transl_initial_states {source : Clight.state}
    (hinit : Clight.initial_state prog source) :
    ∃ target, Csharpminor.InitialState tprog target ∧
      match_states prog tprog source target := by
  cases hinit with
  | initial_state_intro block fd memory hmem hsymbol hfind htype =>
      obtain ⟨cu, tfd, hfindTarget, htrans, hlink⟩ :=
        function_ptr_translated prog tprog TRANSL hfind
      refine ⟨.Callstate tfd [] .Kstop memory, ?_, ?_⟩
      · apply Csharpminor.InitialState.initial_state_intro block tfd memory
        · exact Genv.init_mem_match match_fundef match_varinfo prog TRANSL hmem
        · rw [TRANSL.2.1,
            symbols_preserved prog tprog TRANSL]
          exact hsymbol
        · exact hfindTarget
        · simpa [signature_main, signature_of_type, type_int32s,
            rettype_of_type] using
            (transl_fundef_sig2 htrans htype)
      · exact .match_callstate hlink htrans
          (.match_Kstop cu.prog_comp_env type_int32s 0 0) trivial htype .nil

omit [ExternalCalls] in
theorem transl_final_states {source : Clight.state}
    {target : Csharpminor.State} {result : Int32}
    (hmatch : match_states prog tprog source target)
    (hfinal : Clight.final_state source result) :
    Csharpminor.FinalState target result := by
  cases hfinal
  cases hmatch with
  | match_returnstate hcont hresult =>
      cases hcont
      exact .final_state_intro result _

include TRANSL in
theorem transl_program_correct :
    Smallstep.ForwardSimulation (Clight.semantics2 prog)
      (Csharpminor.semantics tprog) := by
  apply Smallstep.forward_simulation_plus
    (senv_preserved prog tprog TRANSL).2.1 (match_states prog tprog)
  · intro source hinit
    exact transl_initial_states prog tprog TRANSL hinit
  · intro source target result hmatch hfinal
    exact transl_final_states prog tprog hmatch hfinal
  · intro source₁ trace source₂ hstep target₁ hmatch
    exact transl_step prog tprog TRANSL hstep hmatch

end Correctness

/-! ## Commutation with linking -/

private theorem link_match_fundef
    {ctx₁ ctx₂ : Clight.program}
    {f₁ f₂ f : Clight.fundef} {tf₁ tf₂ : Csharpminor.fundef}
    (hlink : link f₁ f₂ = some f)
    (hmatch₁ : match_fundef ctx₁ f₁ tf₁)
    (hmatch₂ : match_fundef ctx₂ f₂ tf₂) :
    ∃ tf, link tf₁ tf₂ = some tf ∧
      (match_fundef ctx₁ f tf ∨ match_fundef ctx₂ f tf) := by
  cases hmatch₁ with
  | match_fundef_internal fn₁ tfn₁ htrans₁ =>
      cases hmatch₂ with
      | match_fundef_internal fn₂ tfn₂ htrans₂ =>
          simp [link, Linker.link, Ctypes.link_fundef] at hlink
      | match_fundef_external ef₂ args₂ res₂ cc₂ hsig₂ =>
          cases ef₂ <;>
            simp [link, Linker.link, Ctypes.link_fundef] at hlink
          next name sg =>
            cases hlink
            exact ⟨.Internal tfn₁, rfl,
              Or.inl (.match_fundef_internal fn₁ tfn₁ htrans₁)⟩
  | match_fundef_external ef₁ args₁ res₁ cc₁ hsig₁ =>
      cases hmatch₂ with
      | match_fundef_internal fn₂ tfn₂ htrans₂ =>
          cases ef₁ <;>
            simp [link, Linker.link, Ctypes.link_fundef] at hlink
          next name sg =>
            cases hlink
            exact ⟨.Internal tfn₂, rfl,
              Or.inr (.match_fundef_internal fn₂ tfn₂ htrans₂)⟩
      | match_fundef_external ef₂ args₂ res₂ cc₂ hsig₂ =>
          simp only [link, Linker.link, Ctypes.link_fundef] at hlink
          split at hlink
          · rename_i heq
            rcases heq with ⟨hef, hargs, hres, hcc⟩
            subst ef₂
            subst args₂
            subst res₂
            subst cc₂
            cases hlink
            refine ⟨.External ef₁, ?_, Or.inl ?_⟩
            · simp [link, Linker.link, LCC.link_fundef]
            · exact .match_fundef_external ef₁ args₁ res₁ cc₁ hsig₁
          · contradiction

instance TransfCshmgenLink : TransfLink match_prog where
  transf_link := by
    intro p₁ p₂ tp₁ tp₂ p hlink hmatch₁ hmatch₂
    obtain ⟨horder₁, horder₂⟩ := link_linkorder hlink
    change Ctypes.link_program p₁ p₂ = some p at hlink
    unfold Ctypes.link_program at hlink
    cases hprogram : link (Ctypes.program_of_program p₁)
        (Ctypes.program_of_program p₂) with
    | none => simp [hprogram] at hlink
    | some linkedProgram =>
        simp only [hprogram] at hlink
        cases htypes : lift_option (link p₁.prog_types p₂.prog_types) with
        | inr hnone => simp [htypes] at hlink
        | inl linkedTypes =>
            simp only [htypes] at hlink
            cases hlink
            apply LCC.link_match_program match_fundef match_varinfo
              (by
                intro ctx₁ ctx₂ f₁ tf₁ f₂ tf₂ f hfun hfun₁ hfun₂
                exact link_match_fundef hfun hfun₁ hfun₂)
              (by
                intro v₁ tv₁ v₂ tv₂ v hvar hmatchV₁ hmatchV₂
                cases tv₁
                cases tv₂
                exact ⟨(), rfl, trivial⟩)
              hprogram hmatch₁ hmatch₂ horder₁ horder₂

end Cshmgenproof
end LCC
