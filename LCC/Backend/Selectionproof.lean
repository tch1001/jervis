/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Selectionproof.v`.
-/
import LCC.Backend.Selection
import LCC.Common.Smallstep
import LCC.X86.SelectOpproof
import LCC.X86.SelectDivproof
import LCC.X86.SplitLongproof
import LCC.X86.SelectLongproof

namespace LCC
namespace Selectionproof

open CminorSel Selection

section ProgramTranslation

variable [SelectOp.SymbolRelocationOracle] [CompilerOptions]
  [Selection.IfConversionHeuristic]

def helper_functions_declared {F V : Type}
    (p : Program (Fundef F) V) (hf : SplitLong.HelperFunctions) : Prop :=
  SplitLongproof.helper_declared p hf.i64_dtos "__compcert_i64_dtos" SplitLong.sig_f_l ∧
  SplitLongproof.helper_declared p hf.i64_dtou "__compcert_i64_dtou" SplitLong.sig_f_l ∧
  SplitLongproof.helper_declared p hf.i64_stod "__compcert_i64_stod" SplitLong.sig_l_f ∧
  SplitLongproof.helper_declared p hf.i64_utod "__compcert_i64_utod" SplitLong.sig_l_f ∧
  SplitLongproof.helper_declared p hf.i64_stof "__compcert_i64_stof" SplitLong.sig_l_s ∧
  SplitLongproof.helper_declared p hf.i64_utof "__compcert_i64_utof" SplitLong.sig_l_s ∧
  SplitLongproof.helper_declared p hf.i64_sdiv "__compcert_i64_sdiv" SplitLong.sig_ll_l ∧
  SplitLongproof.helper_declared p hf.i64_udiv "__compcert_i64_udiv" SplitLong.sig_ll_l ∧
  SplitLongproof.helper_declared p hf.i64_smod "__compcert_i64_smod" SplitLong.sig_ll_l ∧
  SplitLongproof.helper_declared p hf.i64_umod "__compcert_i64_umod" SplitLong.sig_ll_l ∧
  SplitLongproof.helper_declared p hf.i64_shl "__compcert_i64_shl" SplitLong.sig_li_l ∧
  SplitLongproof.helper_declared p hf.i64_shr "__compcert_i64_shr" SplitLong.sig_li_l ∧
  SplitLongproof.helper_declared p hf.i64_sar "__compcert_i64_sar" SplitLong.sig_li_l ∧
  SplitLongproof.helper_declared p hf.i64_umulh "__compcert_i64_umulh" SplitLong.sig_ll_l ∧
  SplitLongproof.helper_declared p hf.i64_smulh "__compcert_i64_smulh" SplitLong.sig_ll_l

def match_fundef (cunit : Cminor.program) (f : Cminor.fundef)
    (tf : CminorSel.fundef) : Prop :=
  ∃ hf, helper_functions_declared cunit hf ∧
    Selection.sel_fundef (prog_defmap cunit) hf f = .ok tf

def match_prog (p : Cminor.program) (tp : CminorSel.program) : Prop :=
  match_program match_fundef Eq p tp

omit [SelectOp.SymbolRelocationOracle] [CompilerOptions]
  [Selection.IfConversionHeuristic] in
theorem record_globdefs_sound (dm : PTree.t globdef) (id : Ident)
    (gd : globdef)
    (h : PTree.get id (Selection.record_globdefs dm) = some gd) :
    PTree.get id dm = some gd := by
  unfold Selection.record_globdefs at h
  rw [PTree.fold_spec] at h
  generalize heq : PTree.elements dm = entries at h
  have hstep : ∀ (acc : PTree.t globdef) (xs : List (Ident × globdef)),
      (∀ entry, entry ∈ xs → entry ∈ entries) →
      (∀ key value, PTree.get key acc = some value →
        PTree.get key dm = some value) →
      (∀ key value,
        PTree.get key
            (xs.foldl
              (fun result entry =>
                if Selection.globdef_of_interest entry.2 then
                  PTree.set entry.1 entry.2 result
                else result)
              acc) = some value →
        PTree.get key dm = some value) := by
    intro acc xs hentries hacc
    induction xs generalizing acc with
    | nil => simpa using hacc
    | cons entry xs ih =>
        apply ih
          (acc := if Selection.globdef_of_interest entry.2 then
            PTree.set entry.1 entry.2 acc else acc)
          (fun e he => hentries e (List.mem_cons_of_mem entry he))
        intro key value hget
        split at hget
        next hinterest =>
          by_cases hkey : key = entry.1
          · subst key
            rw [PTree.gss] at hget
            cases hget
            exact PTree.elements_complete dm entry.1 entry.2
              (by rw [heq]; exact hentries entry List.mem_cons_self)
          · rw [PTree.gso key entry.1 entry.2 acc hkey] at hget
            exact hacc key value hget
        next hnot => exact hacc key value hget
  exact hstep (PTree.empty globdef) entries
    (by intro entry hentry; exact hentry)
    (by intro key value hget; simp at hget) id gd h

omit [SelectOp.SymbolRelocationOracle] [CompilerOptions]
  [Selection.IfConversionHeuristic] in
theorem lookup_helper_correct_1 (globs : PTree.t globdef) (name : String)
    (sg : Signature) (id : Ident)
    (h : Selection.lookup_helper globs name sg = .ok id) :
    PTree.get id globs =
      some (.Gfun (.External (.EF_runtime name sg))) := by
  unfold Selection.lookup_helper at h
  generalize heq :
    PTree.fold (Selection.lookup_helper_aux name sg) globs none = result at h
  cases result with
  | none => simp at h
  | some found =>
      cases h
      rw [PTree.fold_spec] at heq
      generalize hentries : PTree.elements globs = entries at heq
      have hstep : ∀ (acc : Option Ident)
          (xs : List (Ident × globdef)),
          (∀ entry, entry ∈ xs → entry ∈ entries) →
          (acc = some id →
            PTree.get id globs =
              some (.Gfun (.External (.EF_runtime name sg)))) →
          xs.foldl
              (fun result entry =>
                Selection.lookup_helper_aux name sg result
                  entry.1 entry.2)
              acc = some id →
          PTree.get id globs =
            some (.Gfun (.External (.EF_runtime name sg))) := by
        intro acc xs hmem hacc hfold
        induction xs generalizing acc with
        | nil => exact hacc hfold
        | cons entry xs ih =>
            apply ih
              (acc := Selection.lookup_helper_aux name sg acc
                entry.1 entry.2)
              (fun e he => hmem e (List.mem_cons_of_mem entry he))
            · intro hnext
              rcases entry with ⟨key, gd⟩
              have hentrymem : (key, gd) ∈ PTree.elements globs := by
                rw [hentries]
                exact hmem (key, gd) List.mem_cons_self
              cases gd with
              | Gvar gv =>
                  exact hacc (by simpa [Selection.lookup_helper_aux] using hnext)
              | Gfun fd =>
                  cases fd with
                  | Internal f =>
                      exact hacc (by simpa [Selection.lookup_helper_aux] using hnext)
                  | External ef =>
                      cases ef <;>
                        simp only [Selection.lookup_helper_aux] at hnext
                      case EF_runtime name' sg' =>
                        split at hnext
                        next hmatch =>
                          cases hnext
                          rcases hmatch with ⟨rfl, rfl⟩
                          exact PTree.elements_complete globs _ _ hentrymem
                        next _ => exact hacc hnext
                      all_goals exact hacc hnext
            · exact hfold
      exact hstep none entries
        (by intro entry hentry; exact hentry)
        (by intro hnone; contradiction) heq

omit [SelectOp.SymbolRelocationOracle] [CompilerOptions]
  [Selection.IfConversionHeuristic] in
theorem lookup_helper_correct (p : Cminor.program) (name : String)
    (sg : Signature) (id : Ident)
    (h : Selection.lookup_helper
      (Selection.record_globdefs (prog_defmap p)) name sg = .ok id) :
    SplitLongproof.helper_declared p id name sg := by
  unfold SplitLongproof.helper_declared
  exact record_globdefs_sound (prog_defmap p) id _
    (lookup_helper_correct_1 _ name sg id h)

omit [SelectOp.SymbolRelocationOracle] [CompilerOptions]
  [Selection.IfConversionHeuristic] in
theorem get_helpers_correct (p : Cminor.program)
    (hf : SplitLong.HelperFunctions)
    (h : Selection.get_helpers (prog_defmap p) = .ok hf) :
    helper_functions_declared p hf := by
  unfold Selection.get_helpers at h
  obtain ⟨i64_dtos, hdtos, h⟩ := Res.bind_inversion h
  obtain ⟨i64_dtou, hdtou, h⟩ := Res.bind_inversion h
  obtain ⟨i64_stod, hstod, h⟩ := Res.bind_inversion h
  obtain ⟨i64_utod, hutod, h⟩ := Res.bind_inversion h
  obtain ⟨i64_stof, hstof, h⟩ := Res.bind_inversion h
  obtain ⟨i64_utof, hutof, h⟩ := Res.bind_inversion h
  obtain ⟨i64_sdiv, hsdiv, h⟩ := Res.bind_inversion h
  obtain ⟨i64_udiv, hudiv, h⟩ := Res.bind_inversion h
  obtain ⟨i64_smod, hsmod, h⟩ := Res.bind_inversion h
  obtain ⟨i64_umod, humod, h⟩ := Res.bind_inversion h
  obtain ⟨i64_shl, hshl, h⟩ := Res.bind_inversion h
  obtain ⟨i64_shr, hshr, h⟩ := Res.bind_inversion h
  obtain ⟨i64_sar, hsar, h⟩ := Res.bind_inversion h
  obtain ⟨i64_umulh, humulh, h⟩ := Res.bind_inversion h
  obtain ⟨i64_smulh, hsmulh, h⟩ := Res.bind_inversion h
  cases h
  exact ⟨lookup_helper_correct p _ _ _ hdtos,
    lookup_helper_correct p _ _ _ hdtou,
    lookup_helper_correct p _ _ _ hstod,
    lookup_helper_correct p _ _ _ hutod,
    lookup_helper_correct p _ _ _ hstof,
    lookup_helper_correct p _ _ _ hutof,
    lookup_helper_correct p _ _ _ hsdiv,
    lookup_helper_correct p _ _ _ hudiv,
    lookup_helper_correct p _ _ _ hsmod,
    lookup_helper_correct p _ _ _ humod,
    lookup_helper_correct p _ _ _ hshl,
    lookup_helper_correct p _ _ _ hshr,
    lookup_helper_correct p _ _ _ hsar,
    lookup_helper_correct p _ _ _ humulh,
    lookup_helper_correct p _ _ _ hsmulh⟩

theorem transf_program_match (p : Cminor.program) (tp : CminorSel.program)
    (h : Selection.sel_program p = .ok tp) : match_prog p tp := by
  unfold Selection.sel_program at h
  obtain ⟨hf, hhelpers, htrans⟩ := Res.bind_inversion h
  unfold match_prog
  apply match_transform_partial_program_contextual match_fundef
    (Selection.sel_fundef (prog_defmap p) hf) p tp htrans
  intro f tf hfun
  exact ⟨hf, get_helpers_correct p hf hhelpers, hfun⟩

omit [SelectOp.SymbolRelocationOracle] [CompilerOptions]
  [Selection.IfConversionHeuristic] in
theorem helper_functions_declared_linkorder
    (p p' : Cminor.program) (hf : SplitLong.HelperFunctions)
    (hdecl : helper_functions_declared p hf) (horder : linkorder p p') :
    helper_functions_declared p' hf := by
  have preserve : ∀ id name sg,
      SplitLongproof.helper_declared p id name sg →
      SplitLongproof.helper_declared p' id name sg := by
    intro id name sg hhelper
    unfold SplitLongproof.helper_declared at hhelper ⊢
    obtain ⟨gd', hget, hlo⟩ :=
      prog_defmap_linkorder p p' id _ horder hhelper
    cases hlo with
    | fun_def hf =>
        cases hf with
        | refl _ => exact hget
  rcases hdecl with
    ⟨hdtos, hdtou, hstod, hutod, hstof, hutof, hsdiv, hudiv,
      hsmod, humod, hshl, hshr, hsar, humulh, hsmulh⟩
  exact ⟨preserve _ _ _ hdtos, preserve _ _ _ hdtou,
    preserve _ _ _ hstod, preserve _ _ _ hutod,
    preserve _ _ _ hstof, preserve _ _ _ hutof,
    preserve _ _ _ hsdiv, preserve _ _ _ hudiv,
    preserve _ _ _ hsmod, preserve _ _ _ humod,
    preserve _ _ _ hshl, preserve _ _ _ hshr,
    preserve _ _ _ hsar, preserve _ _ _ humulh,
    preserve _ _ _ hsmulh⟩

section Preservation

variable (prog : Cminor.program) (tprog : CminorSel.program)
variable (TRANSF : match_prog prog tprog)
include TRANSF

private abbrev ge := Genv.globalenv prog
private abbrev tge := Genv.globalenv tprog

theorem wt_prog : Cminortyping.wt_program prog := by
  intro id fd hmem
  obtain ⟨entry, _hentryMem, hrel⟩ :=
    ListForall2.in_left TRANSF.1 hmem
  obtain ⟨id', gd⟩ := entry
  rcases hrel with ⟨hid, hglob⟩
  simp only at hid
  subst id'
  cases hglob with
  | fun_def _hlink hmatch =>
      cases fd with
      | External ef => exact .wt_fundef_external ef
      | Internal f =>
          rcases hmatch with ⟨hf, _hhelpers, hsel⟩
          simp only [Selection.sel_fundef, transf_partial_fundef] at hsel
          obtain ⟨tf, hfun, _hret⟩ := Res.bind_inversion hsel
          unfold Selection.sel_function at hfun
          obtain ⟨env, htype, _hrest⟩ := Res.bind_inversion hfun
          exact .wt_fundef_internal env f
            (Cminortyping.type_function_sound htype)

theorem symbols_preserved (s : Ident) :
    Genv.find_symbol (tge tprog) s = Genv.find_symbol (ge prog) s := by
  exact (Genv.globalenvs_match match_fundef Eq prog prog tprog TRANSF).mge_symb s

theorem senv_preserved :
    Senv.equiv (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog)) := by
  exact Genv.senv_match match_fundef Eq prog prog tprog TRANSF

theorem function_ptr_translated {b : Block} {f : Cminor.fundef}
    (h : Genv.find_funct_ptr (ge prog) b = some f) :
    ∃ cu tf, Genv.find_funct_ptr (tge tprog) b = some tf ∧
      match_fundef cu f tf ∧ linkorder cu prog := by
  exact Genv.find_funct_ptr_match match_fundef Eq prog TRANSF h

theorem functions_translated {v v' : Val} {f : Cminor.fundef}
    (hfind : Genv.find_funct (ge prog) v = some f)
    (hless : Val.lessdef v v') :
    ∃ cu tf, Genv.find_funct (tge tprog) v' = some tf ∧
      match_fundef cu f tf ∧ linkorder cu prog := by
  cases hless with
  | lessdef_refl _ =>
      exact Genv.find_funct_match match_fundef Eq prog TRANSF hfind
  | lessdef_undef _ => simp [Genv.find_funct] at hfind

omit TRANSF in
theorem sig_function_translated {cu : Cminor.program} {f : Cminor.fundef}
    {tf : CminorSel.fundef} (hmatch : match_fundef cu f tf) :
    CminorSel.funsig tf = Cminor.funsig f := by
  rcases hmatch with ⟨hf, _hhelpers, hsel⟩
  cases f with
  | External ef =>
      simp [Selection.sel_fundef, transf_partial_fundef] at hsel
      subst tf
      rfl
  | Internal f =>
      simp only [Selection.sel_fundef, transf_partial_fundef] at hsel
      obtain ⟨tf, hfun, hret⟩ := Res.bind_inversion hsel
      cases hret
      simp only [CminorSel.funsig, Cminor.funsig]
      unfold Selection.sel_function at hfun
      obtain ⟨env, htype, hrest⟩ := Res.bind_inversion hfun
      obtain ⟨body, hbody, hret⟩ := Res.bind_inversion hrest
      cases hret
      rfl

omit TRANSF in
theorem stackspace_function_translated (dm : PTree.t globdef)
    (hf : SplitLong.HelperFunctions) (f : Cminor.Function)
    (tf : CminorSel.Function)
    (h : Selection.sel_function dm hf f = .ok tf) :
    tf.fn_stackspace = f.fn_stackspace := by
  unfold Selection.sel_function at h
  obtain ⟨env, htype, hrest⟩ := Res.bind_inversion h
  obtain ⟨body, hbody, hret⟩ := Res.bind_inversion hrest
  cases hret
  rfl

theorem helper_functions_preserved (hf : SplitLong.HelperFunctions)
    (hdecl : helper_functions_declared prog hf) :
    helper_functions_declared tprog hf := by
  have preserve : ∀ id name sg,
      SplitLongproof.helper_declared prog id name sg →
      SplitLongproof.helper_declared tprog id name sg := by
    intro id name sg hhelper
    unfold SplitLongproof.helper_declared at hhelper ⊢
    have hrel := match_program_defmap match_fundef Eq TRANSF id
    rw [hhelper] at hrel
    generalize htarget : PTree.get id (prog_defmap tprog) = target at hrel
    cases target with
    | none => cases hrel
    | some gd =>
        cases hrel with
        | some hglob =>
            cases hglob with
            | fun_def _horder hmatch =>
                rcases hmatch with ⟨hf, _hhelpers, hsel⟩
                simp [Selection.sel_fundef, transf_partial_fundef] at hsel
                cases hsel
                rfl
  rcases hdecl with
    ⟨hdtos, hdtou, hstod, hutod, hstof, hutof, hsdiv, hudiv,
      hsmod, humod, hshl, hshr, hsar, humulh, hsmulh⟩
  exact ⟨preserve _ _ _ hdtos, preserve _ _ _ hdtou,
    preserve _ _ _ hstod, preserve _ _ _ hutod,
    preserve _ _ _ hstof, preserve _ _ _ hutof,
    preserve _ _ _ hsdiv, preserve _ _ _ hudiv,
    preserve _ _ _ hsmod, preserve _ _ _ humod,
    preserve _ _ _ hshl, preserve _ _ _ hshr,
    preserve _ _ _ hsar, preserve _ _ _ humulh,
    preserve _ _ _ hsmulh⟩

end Preservation

end ProgramTranslation

section EvalHelpers

variable [ExternalCalls]
variable (tprog : CminorSel.program)

private abbrev evalTge := Genv.globalenv tprog

private theorem eval_condexpr_default {sp : Val} {e : CminorSel.env}
    {m : Mem} {le : Letenv} {a : CminorSel.Expr} {v : Val} {b : Bool}
    (heval : EvalExpr (evalTge tprog) sp e m le a v)
    (hbool : Val.bool_of_val v b) :
    EvalCondExpr (evalTge tprog) sp e m le
      (.CEcond (.Ccompuimm .Cne I32.zero) (.Econs a .Enil)) b := by
  apply EvalCondExpr.eval_CEcond le (.Ccompuimm .Cne I32.zero)
      (.Econs a .Enil) [v] b
  · exact .eval_Econs le a .Enil v [] heval (.eval_Enil le)
  · cases hbool with
    | bool_of_val_int n =>
        rfl

/-- `Selectionproof.eval_condexpr_of_expr`. -/
theorem eval_condexpr_of_expr {sp : Val} {e : CminorSel.env} {m : Mem}
    {a : CminorSel.Expr} {le : Letenv} {v : Val} {b : Bool}
    (heval : EvalExpr (evalTge tprog) sp e m le a v)
    (hbool : Val.bool_of_val v b) :
    EvalCondExpr (evalTge tprog) sp e m le (condexpr_of_expr a) b := by
  induction heval using (EvalExpr.rec
    (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ => True)) with
  | @eval_Evar le id value hget =>
      exact eval_condexpr_default tprog (.eval_Evar le id value hget) hbool
  | @eval_Eop le op args values value hargs hop =>
      cases op with
      | Ocmp cond =>
          simp only [condexpr_of_expr]
          apply EvalCondExpr.eval_CEcond le cond args values b hargs
          have heq : eval_operation (evalTge tprog) sp (.Ocmp cond) values m =
              some (Val.of_optbool (eval_condition cond values m)) := by
            cases values <;> rfl
          rw [heq] at hop
          cases hop
          exact Val.bool_of_val_of_optbool _ _ hbool
      | _ =>
          exact eval_condexpr_default tprog
            (.eval_Eop le _ args values value hargs hop) hbool
  | @eval_Eload le chunk addr args values vaddr value hargs haddr hload _ =>
      exact eval_condexpr_default tprog
        (.eval_Eload le chunk addr args values vaddr value hargs haddr hload)
        hbool
  | @eval_Econdition le cond ifso ifnot choice value hcond hbranch ihcond
      ihbranch =>
      simp only [condexpr_of_expr]
      cases choice <;>
        exact .eval_CEcondition le cond
          (condexpr_of_expr ifso) (condexpr_of_expr ifnot) _ b hcond
          (ihbranch hbool)
  | @eval_Elet le bound body v₁ v₂ hbound hbody ihbound ihbody =>
      simp only [condexpr_of_expr]
      exact .eval_CElet le bound (condexpr_of_expr body) v₁ b hbound
        (ihbody hbool)
  | @eval_Eletvar le index value hlookup =>
      exact eval_condexpr_default tprog
        (.eval_Eletvar le index value hlookup) hbool
  | @eval_Ebuiltin le ef args values value hargs hcall _ =>
      exact eval_condexpr_default tprog
        (.eval_Ebuiltin le ef args values value hargs hcall) hbool
  | @eval_Eexternal le id sg args block ef values value hsymbol hfind hsig
      hargs hcall _ =>
      exact eval_condexpr_default tprog
        (.eval_Eexternal le id sg args block ef values value hsymbol hfind hsig
          hargs hcall) hbool
  | eval_Enil => trivial
  | eval_Econs => trivial
  | eval_CEcond => trivial
  | eval_CEcondition => trivial
  | eval_CElet => trivial

/-- `Selectionproof.eval_condition_of_expr`. -/
theorem eval_condition_of_expr {sp : Val} {e : CminorSel.env} {m : Mem}
    {a : CminorSel.Expr} {le : Letenv} {v : Val} {b : Bool}
    (heval : EvalExpr (evalTge tprog) sp e m le a v)
    (hbool : Val.bool_of_val v b) :
    ∃ values,
      EvalExprList (evalTge tprog) sp e m le (condition_of_expr a).2 values ∧
      eval_condition (condition_of_expr a).1 values m = some b := by
  cases a with
  | Eop op args =>
      cases op with
      | Ocmp cond =>
          cases heval with
          | eval_Eop _ _ _ values _ hargs hop =>
              refine ⟨values, hargs, ?_⟩
              have heq : eval_operation (evalTge tprog) sp (.Ocmp cond) values m =
                  some (Val.of_optbool (eval_condition cond values m)) := by
                cases values <;> rfl
              rw [heq] at hop
              cases hop
              exact Val.bool_of_val_of_optbool _ _ hbool
      | _ =>
          refine ⟨[v], .eval_Econs le _ .Enil v [] heval (.eval_Enil le), ?_⟩
          cases hbool with
          | bool_of_val_int n =>
              rfl
  | _ =>
      refine ⟨[v], .eval_Econs le _ .Enil v [] heval (.eval_Enil le), ?_⟩
      cases hbool with
      | bool_of_val_int n =>
          rfl

/-- `Selectionproof.eval_load`. -/
theorem eval_load {sp : Val} {e : CminorSel.env} {m : Mem}
    {le : Letenv} {a : CminorSel.Expr} {v : Val} {chunk : MemoryChunk}
    {v' : Val} (heval : EvalExpr (evalTge tprog) sp e m le a v)
    (hload : Mem.loadv chunk m v = some v') :
    EvalExpr (evalTge tprog) sp e m le (load chunk a) v' := by
  cases v <;> try { simp [Mem.loadv] at hload }
  case Vptr b ofs =>
    unfold load
    generalize hp : SelectOp.addressing chunk a = pair
    cases pair with
    | mk addr args =>
        have hadd := SelectOpproof.eval_addressing (evalTge tprog) sp e m le
          chunk a (.Vptr b ofs) b ofs heval rfl
        rw [hp] at hadd
        obtain ⟨values, hargs, haddr⟩ := hadd
        exact .eval_Eload le chunk addr args values (.Vptr b ofs) v'
          hargs haddr hload

/-- `Selectionproof.eval_store`. -/
theorem eval_store {sp : Val} {e : CminorSel.env} {m : Mem}
    {chunk : MemoryChunk} {a₁ a₂ : CminorSel.Expr} {v₁ v₂ : Val}
    {f : CminorSel.Function} {k : CminorSel.Cont} {m' : Mem}
    (heval₁ : EvalExpr (evalTge tprog) sp e m [] a₁ v₁)
    (heval₂ : EvalExpr (evalTge tprog) sp e m [] a₂ v₂)
    (hstore : Mem.storev chunk m v₁ v₂ = some m') :
    CminorSel.Step (evalTge tprog)
      (.State f (store chunk a₁ a₂) k sp e m) E0
      (.State f .Sskip k sp e m') := by
  cases v₁ <;> try { simp [Mem.storev] at hstore }
  case Vptr b ofs =>
    unfold store
    generalize hp : SelectOp.addressing chunk a₁ = pair
    cases pair with
    | mk addr args =>
        have hadd := SelectOpproof.eval_addressing (evalTge tprog) sp e m []
          chunk a₁ (.Vptr b ofs) b ofs heval₁ rfl
        rw [hp] at hadd
        obtain ⟨values, hargs, haddr⟩ := hadd
        exact .step_store f chunk addr args a₂ k sp e m values v₂
          (.Vptr b ofs) m' hargs heval₂ haddr hstore

end EvalHelpers

section Operators

variable [ExternalCalls] [SelectOp.SymbolRelocationOracle] [CompilerOptions]
variable (tprog : CminorSel.program) [hf : SplitLong.HelperFunctions]
variable (sp : Val) (e : CminorSel.env) (m : Mem)
variable (HELPERS : helper_functions_declared tprog hf)

private abbrev opsGe := Genv.globalenv tprog

omit [SelectOp.SymbolRelocationOracle] [CompilerOptions] hf in
private theorem eval_exprlist_one_inv {le : Letenv} {a : CminorSel.Expr}
    {values : List Val}
    (h : EvalExprList (opsGe tprog) sp e m le (.Econs a .Enil) values) :
    ∃ v, values = [v] ∧ EvalExpr (opsGe tprog) sp e m le a v := by
  cases h with
  | eval_Econs _ _ _ v _ hhead htail =>
      cases htail
      exact ⟨v, rfl, hhead⟩

omit [SelectOp.SymbolRelocationOracle] [CompilerOptions] hf in
private theorem eval_exprlist_three_inv {le : Letenv}
    {a₁ a₂ a₃ : CminorSel.Expr} {values : List Val}
    (h : EvalExprList (opsGe tprog) sp e m le
      (.Econs a₁ (.Econs a₂ (.Econs a₃ .Enil))) values) :
    ∃ v₁ v₂ v₃, values = [v₁, v₂, v₃] ∧
      EvalExpr (opsGe tprog) sp e m le a₁ v₁ ∧
      EvalExpr (opsGe tprog) sp e m le a₂ v₂ ∧
      EvalExpr (opsGe tprog) sp e m le a₃ v₃ := by
  cases h with
  | eval_Econs _ _ _ v₁ _ h₁ tail₁ =>
      cases tail₁ with
      | eval_Econs _ _ _ v₂ _ h₂ tail₂ =>
          cases tail₂ with
          | eval_Econs _ _ _ v₃ _ h₃ tail₃ =>
              cases tail₃
              exact ⟨v₁, v₂, v₃, rfl, h₁, h₂, h₃⟩

omit [CompilerOptions] hf in
/-- Convenient constant-selection wrapper used by the later expression proof. -/
theorem eval_sel_constant (sourceGe : Cminor.genv)
    (hsymbols : ∀ id, Genv.find_symbol (opsGe tprog) id =
      Genv.find_symbol sourceGe id)
    (le : Letenv) (cst : Cminor.Constant) (v : Val)
    (heval : Cminor.eval_constant sourceGe sp cst = some v) :
    ∃ v', EvalExpr (opsGe tprog) sp e m le (Selection.sel_constant cst) v' ∧
      Val.lessdef v v' := by
  cases cst with
  | Ointconst n =>
      simp only [Cminor.eval_constant, Option.some.injEq] at heval
      subst v
      exact ⟨.Vint n,
        .eval_Eop le (.Ointconst n) .Enil [] (.Vint n) (.eval_Enil le) rfl,
        .lessdef_refl _⟩
  | Ofloatconst n =>
      simp only [Cminor.eval_constant, Option.some.injEq] at heval
      subst v
      exact ⟨.Vfloat n,
        .eval_Eop le (.Ofloatconst n) .Enil [] (.Vfloat n) (.eval_Enil le) rfl,
        .lessdef_refl _⟩
  | Osingleconst n =>
      simp only [Cminor.eval_constant, Option.some.injEq] at heval
      subst v
      exact ⟨.Vsingle n,
        .eval_Eop le (.Osingleconst n) .Enil [] (.Vsingle n) (.eval_Enil le) rfl,
        .lessdef_refl _⟩
  | Olongconst n =>
      simp only [Cminor.eval_constant, Option.some.injEq] at heval
      subst v
      exact ⟨.Vlong n, SelectLongproof.eval_longconst tprog sp e m le n,
        .lessdef_refl _⟩
  | Oaddrsymbol id ofs =>
      simp only [Cminor.eval_constant, Option.some.injEq] at heval
      subst v
      have haddr : Genv.symbol_address sourceGe id ofs =
          Genv.symbol_address (opsGe tprog) id ofs := by
        unfold Genv.symbol_address
        rw [hsymbols id]
      rw [haddr]
      exact SelectOpproof.eval_addrsymbol (opsGe tprog) sp e m le id ofs
  | Oaddrstack ofs =>
      simp only [Cminor.eval_constant, Option.some.injEq] at heval
      subst v
      exact SelectOpproof.eval_addrstack (opsGe tprog) sp e m le ofs

include HELPERS
omit [SelectOp.SymbolRelocationOracle] [CompilerOptions] in
/-- `Selectionproof.eval_sel_unop`. -/
theorem eval_sel_unop (le : Letenv) (op : Cminor.UnaryOperation)
    (a₁ : CminorSel.Expr) (v₁ v : Val)
    (heval : EvalExpr (opsGe tprog) sp e m le a₁ v₁)
    (hsem : Cminor.eval_unop op v₁ = some v) :
    ∃ v', EvalExpr (opsGe tprog) sp e m le (Selection.sel_unop op a₁) v' ∧
      Val.lessdef v v' := by
  cases op with
  | Ocast8unsigned =>
      simp only [Cminor.eval_unop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_cast8unsigned (opsGe tprog) sp e m le a₁ v₁ heval
  | Ocast8signed =>
      simp only [Cminor.eval_unop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_cast8signed (opsGe tprog) sp e m le a₁ v₁ heval
  | Ocast16unsigned =>
      simp only [Cminor.eval_unop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_cast16unsigned (opsGe tprog) sp e m le a₁ v₁ heval
  | Ocast16signed =>
      simp only [Cminor.eval_unop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_cast16signed (opsGe tprog) sp e m le a₁ v₁ heval
  | Onegint =>
      simp only [Cminor.eval_unop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_negint (opsGe tprog) sp e m le a₁ v₁ heval
  | Onotint =>
      simp only [Cminor.eval_unop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_notint (opsGe tprog) sp e m le a₁ v₁ heval
  | Onegf =>
      simp only [Cminor.eval_unop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_negf (opsGe tprog) sp e m le a₁ v₁ heval
  | Oabsf =>
      simp only [Cminor.eval_unop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_absf (opsGe tprog) sp e m le a₁ v₁ heval
  | Onegfs =>
      simp only [Cminor.eval_unop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_negfs (opsGe tprog) sp e m le a₁ v₁ heval
  | Oabsfs =>
      simp only [Cminor.eval_unop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_absfs (opsGe tprog) sp e m le a₁ v₁ heval
  | Osingleoffloat =>
      simp only [Cminor.eval_unop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_singleoffloat (opsGe tprog) sp e m le a₁ v₁ heval
  | Ofloatofsingle =>
      simp only [Cminor.eval_unop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_floatofsingle (opsGe tprog) sp e m le a₁ v₁ heval
  | Ointoffloat =>
      exact SelectOpproof.eval_intoffloat (opsGe tprog) sp e m le a₁ v₁ v
        heval hsem
  | Ointuoffloat =>
      exact SelectOpproof.eval_intuoffloat (opsGe tprog) sp e m le a₁ v₁ v
        heval hsem
  | Ofloatofint =>
      exact SelectOpproof.eval_floatofint (opsGe tprog) sp e m le a₁ v₁ v
        heval hsem
  | Ofloatofintu =>
      exact SelectOpproof.eval_floatofintu (opsGe tprog) sp e m le a₁ v₁ v
        heval hsem
  | Ointofsingle =>
      exact SelectOpproof.eval_intofsingle (opsGe tprog) sp e m le a₁ v₁ v
        heval hsem
  | Ointuofsingle =>
      exact SelectOpproof.eval_intuofsingle (opsGe tprog) sp e m le a₁ v₁ v
        heval hsem
  | Osingleofint =>
      exact SelectOpproof.eval_singleofint (opsGe tprog) sp e m le a₁ v₁ v
        heval hsem
  | Osingleofintu =>
      exact SelectOpproof.eval_singleofintu (opsGe tprog) sp e m le a₁ v₁ v
        heval hsem
  | Onegl =>
      simp only [Cminor.eval_unop, Option.some.injEq] at hsem
      subst v
      exact SelectLongproof.eval_negl tprog sp e m le a₁ v₁ heval
  | Onotl =>
      simp only [Cminor.eval_unop, Option.some.injEq] at hsem
      subst v
      exact SelectLongproof.eval_notl tprog sp e m le a₁ v₁ heval
  | Ointoflong =>
      simp only [Cminor.eval_unop, Option.some.injEq] at hsem
      subst v
      exact SelectLongproof.eval_intoflong tprog sp e m le a₁ v₁ heval
  | Olongofint =>
      simp only [Cminor.eval_unop, Option.some.injEq] at hsem
      subst v
      exact SelectLongproof.eval_longofint tprog sp e m le a₁ v₁ heval
  | Olongofintu =>
      simp only [Cminor.eval_unop, Option.some.injEq] at hsem
      subst v
      exact SelectLongproof.eval_longofintu tprog sp e m le a₁ v₁ heval
  | Olongoffloat =>
      exact SelectLongproof.eval_longoffloat tprog sp e m HELPERS le a₁ v₁ v
        heval hsem
  | Olonguoffloat =>
      exact SplitLongproof.eval_longuoffloat tprog hf sp e m le a₁ v₁ v
        heval hsem HELPERS
  | Ofloatoflong =>
      exact SelectLongproof.eval_floatoflong tprog sp e m HELPERS le a₁ v₁ v
        heval hsem
  | Ofloatoflongu =>
      exact SplitLongproof.eval_floatoflongu tprog hf sp e m le a₁ v₁ v
        heval hsem HELPERS
  | Olongofsingle =>
      exact SelectLongproof.eval_longofsingle tprog sp e m HELPERS le a₁ v₁ v
        heval hsem
  | Olonguofsingle =>
      exact SplitLongproof.eval_longuofsingle tprog hf sp e m le a₁ v₁ v
        heval hsem HELPERS
  | Osingleoflong =>
      exact SelectLongproof.eval_singleoflong tprog sp e m HELPERS le a₁ v₁ v
        heval hsem
  | Osingleoflongu =>
      exact SplitLongproof.eval_singleoflongu tprog hf sp e m le a₁ v₁ v
        heval hsem HELPERS

omit [SelectOp.SymbolRelocationOracle] in
/-- `Selectionproof.eval_sel_binop`. -/
theorem eval_sel_binop (le : Letenv) (op : Cminor.BinaryOperation)
    (a₁ a₂ : CminorSel.Expr) (v₁ v₂ v : Val)
    (heval₁ : EvalExpr (opsGe tprog) sp e m le a₁ v₁)
    (heval₂ : EvalExpr (opsGe tprog) sp e m le a₂ v₂)
    (hsem : Cminor.eval_binop op v₁ v₂ m = some v) :
    ∃ v',
      EvalExpr (opsGe tprog) sp e m le (Selection.sel_binop op a₁ a₂) v' ∧
      Val.lessdef v v' := by
  cases op with
  | Oadd =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_add (opsGe tprog) sp e m le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Osub =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_sub (opsGe tprog) sp e m le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Omul =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_mul (opsGe tprog) sp e m le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Odiv =>
      exact SelectDivproof.eval_divs (opsGe tprog) sp e m le a₁ a₂ v₁ v₂ v
        heval₁ heval₂ hsem
  | Odivu =>
      exact SelectDivproof.eval_divu (opsGe tprog) sp e m le a₁ a₂ v₁ v₂ v
        heval₁ heval₂ hsem
  | Omod =>
      exact SelectDivproof.eval_mods (opsGe tprog) sp e m le a₁ a₂ v₁ v₂ v
        heval₁ heval₂ hsem
  | Omodu =>
      exact SelectDivproof.eval_modu (opsGe tprog) sp e m le a₁ a₂ v₁ v₂ v
        heval₁ heval₂ hsem
  | Oand =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_and (opsGe tprog) sp e m le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Oor =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_or (opsGe tprog) sp e m le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Oxor =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_xor (opsGe tprog) sp e m le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Oshl =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_shl (opsGe tprog) sp e m le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Oshr =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_shr (opsGe tprog) sp e m le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Oshru =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_shru (opsGe tprog) sp e m le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Oaddf =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_addf (opsGe tprog) sp e m le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Osubf =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_subf (opsGe tprog) sp e m le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Omulf =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_mulf (opsGe tprog) sp e m le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Odivf =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectDivproof.eval_divf (opsGe tprog) sp e m le a₁ a₂ v₁ v₂
        heval₁ heval₂
  | Oaddfs =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_addfs (opsGe tprog) sp e m le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Osubfs =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_subfs (opsGe tprog) sp e m le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Omulfs =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_mulfs (opsGe tprog) sp e m le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Odivfs =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectDivproof.eval_divfs (opsGe tprog) sp e m le a₁ a₂ v₁ v₂
        heval₁ heval₂
  | Oaddl =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectLongproof.eval_addl tprog sp e m le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Osubl =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectLongproof.eval_subl tprog sp e m le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Omull =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectLongproof.eval_mull tprog sp e m HELPERS le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Odivl =>
      exact SelectDivproof.eval_divls (opsGe tprog) sp e m le a₁ a₂ v₁ v₂ v
        heval₁ heval₂ hsem
  | Odivlu =>
      exact SelectDivproof.eval_divlu (opsGe tprog) sp e m le a₁ a₂ v₁ v₂ v
        heval₁ heval₂ hsem
  | Omodl =>
      exact SelectDivproof.eval_modls (opsGe tprog) sp e m le a₁ a₂ v₁ v₂ v
        heval₁ heval₂ hsem
  | Omodlu =>
      exact SelectDivproof.eval_modlu (opsGe tprog) sp e m le a₁ a₂ v₁ v₂ v
        heval₁ heval₂ hsem
  | Oandl =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectLongproof.eval_andl tprog sp e m le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Oorl =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectLongproof.eval_orl tprog sp e m le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Oxorl =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectLongproof.eval_xorl tprog sp e m le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Oshll =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectLongproof.eval_shll tprog sp e m HELPERS le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Oshrl =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectLongproof.eval_shrl tprog sp e m HELPERS le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Oshrlu =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectLongproof.eval_shrlu tprog sp e m HELPERS le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Ocmp c =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_comp (opsGe tprog) sp e m c le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Ocmpu c =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_compu (opsGe tprog) sp e m c le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Ocmpf c =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_compf (opsGe tprog) sp e m c le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Ocmpfs c =>
      simp only [Cminor.eval_binop, Option.some.injEq] at hsem
      subst v
      exact SelectOpproof.eval_compfs (opsGe tprog) sp e m c le a₁ v₁ a₂ v₂
        heval₁ heval₂
  | Ocmpl c =>
      refine ⟨v, ?_, .lessdef_refl _⟩
      exact SelectLongproof.eval_cmpl tprog sp e m c le a₁ v₁ a₂ v₂ v
        heval₁ heval₂ hsem
  | Ocmplu c =>
      refine ⟨v, ?_, .lessdef_refl _⟩
      exact SelectLongproof.eval_cmplu tprog sp e m c le a₁ v₁ a₂ v₂ v
        heval₁ heval₂ hsem

omit HELPERS [SelectOp.SymbolRelocationOracle] [CompilerOptions] hf in
/-- `Selectionproof.eval_sel_select`. -/
theorem eval_sel_select (le : Letenv) (a₁ a₂ a₃ : CminorSel.Expr)
    (v₁ v₂ v₃ : Val) (b : Bool) (ty : Typ)
    (heval₁ : EvalExpr (opsGe tprog) sp e m le a₁ v₁)
    (heval₂ : EvalExpr (opsGe tprog) sp e m le a₂ v₂)
    (heval₃ : EvalExpr (opsGe tprog) sp e m le a₃ v₃)
    (hbool : Val.bool_of_val v₁ b) :
    ∃ v, EvalExpr (opsGe tprog) sp e m le (Selection.sel_select ty a₁ a₂ a₃) v ∧
      Val.lessdef (Val.select (some b) v₂ v₃ ty) v := by
  unfold Selection.sel_select
  generalize hpair : Selection.condition_of_expr a₁ = pair
  cases pair with
  | mk cond args =>
      obtain ⟨values, hargs, hcond⟩ :=
        eval_condition_of_expr tprog heval₁ hbool
      rw [hpair] at hargs hcond
      simp only at hargs hcond
      cases hsupported : SelectOp.select_supported ty with
      | true =>
          simp only [if_true]
          obtain ⟨v, heval, hless⟩ :=
            SelectOpproof.eval_select (opsGe tprog) sp e m le ty cond args values
              a₂ v₂ a₃ v₃ hsupported hargs heval₂ heval₃
          rw [hcond] at hless
          exact ⟨v, heval, hless⟩
      | false =>
          simp only [Bool.false_eq_true, if_false]
          refine ⟨if b then v₂ else v₃, ?_, ?_⟩
          · apply EvalExpr.eval_Econdition le
              (Selection.condexpr_of_expr a₁) a₂ a₃ b
            · exact eval_condexpr_of_expr tprog heval₁ hbool
            · cases b
              · exact heval₃
              · exact heval₂
          · exact Val.lessdef_normalize (if b then v₂ else v₃) ty

omit HELPERS [SelectOp.SymbolRelocationOracle] [CompilerOptions] hf in
/-- `Selectionproof.eval_sel_known_builtin`. -/
theorem eval_sel_known_builtin (bf : builtin_function)
    (args : CminorSel.ExprList) (a : CminorSel.Expr)
    (values : List Val) (v : Val) (le : Letenv)
    (hselect : Selection.sel_known_builtin bf args = some a)
    (hargs : EvalExprList (opsGe tprog) sp e m le args values)
    (hsem : builtin_function_sem bf values = some v) :
    ∃ v', EvalExpr (opsGe tprog) sp e m le a v' ∧ Val.lessdef v v' := by
  cases bf with
  | BI_platform platform =>
      exact SelectOpproof.eval_platform_builtin (opsGe tprog) sp e m platform
        args a values v le (by simpa [Selection.sel_known_builtin] using hselect)
        hargs hsem
  | BI_standard standard =>
      cases standard with
      | BI_select ty =>
          cases args with
          | Enil => simp [Selection.sel_known_builtin] at hselect
          | Econs a₁ tail₁ =>
              cases tail₁ with
              | Enil => simp [Selection.sel_known_builtin] at hselect
              | Econs a₂ tail₂ =>
                  cases tail₂ with
                  | Enil => simp [Selection.sel_known_builtin] at hselect
                  | Econs a₃ tail₃ =>
                      cases tail₃ with
                      | Econs a₄ tail₄ =>
                          simp [Selection.sel_known_builtin] at hselect
                      | Enil =>
                          simp only [Selection.sel_known_builtin,
                            Option.some.injEq] at hselect
                          subst a
                          obtain ⟨v₁, v₂, v₃, rfl, heval₁, heval₂, heval₃⟩ :=
                            eval_exprlist_three_inv tprog sp e m hargs
                          cases v₁ with
                          | Vint n =>
                              change some (Val.normalize
                                (if I32.eq n I32.zero then v₃ else v₂) ty) =
                                  some v at hsem
                              cases hsem
                              have hresult := eval_sel_select tprog sp e m le
                                a₁ a₂ a₃ (.Vint n) v₂ v₃
                                (!(I32.eq n I32.zero)) ty heval₁ heval₂ heval₃
                                (.bool_of_val_int n)
                              cases heq : I32.eq n I32.zero <;>
                                simpa [Val.select, heq] using hresult
                          | Vundef => simp [builtin_function_sem,
                              standard_builtin_sem] at hsem
                          | Vlong n => simp [builtin_function_sem,
                              standard_builtin_sem] at hsem
                          | Vfloat f => simp [builtin_function_sem,
                              standard_builtin_sem] at hsem
                          | Vsingle f => simp [builtin_function_sem,
                              standard_builtin_sem] at hsem
                          | Vptr b ofs => simp [builtin_function_sem,
                              standard_builtin_sem] at hsem
      | BI_fabs =>
          cases args with
          | Enil => simp [Selection.sel_known_builtin] at hselect
          | Econs a₁ tail =>
              cases tail with
              | Econs a₂ tail₂ => simp [Selection.sel_known_builtin] at hselect
              | Enil =>
                  simp only [Selection.sel_known_builtin, Option.some.injEq] at hselect
                  subst a
                  obtain ⟨v₁, rfl, heval₁⟩ :=
                    eval_exprlist_one_inv tprog sp e m hargs
                  have hfab :
                      builtin_function_sem (.BI_standard .BI_fabs) [v₁] =
                        some (Val.absf v₁) := by
                    cases v₁ <;> rfl
                  rw [hfab] at hsem
                  cases hsem
                  exact SelectOpproof.eval_absf (opsGe tprog) sp e m le a₁ v₁ heval₁
      | BI_fabsf =>
          cases args with
          | Enil => simp [Selection.sel_known_builtin] at hselect
          | Econs a₁ tail =>
              cases tail with
              | Econs a₂ tail₂ => simp [Selection.sel_known_builtin] at hselect
              | Enil =>
                  simp only [Selection.sel_known_builtin, Option.some.injEq] at hselect
                  subst a
                  obtain ⟨v₁, rfl, heval₁⟩ :=
                    eval_exprlist_one_inv tprog sp e m hargs
                  have hfab :
                      builtin_function_sem (.BI_standard .BI_fabsf) [v₁] =
                        some (Val.absfs v₁) := by
                    cases v₁ <;> rfl
                  rw [hfab] at hsem
                  cases hsem
                  exact SelectOpproof.eval_absfs (opsGe tprog) sp e m le a₁ v₁ heval₁
      | _ => simp [Selection.sel_known_builtin] at hselect

end Operators

/-- `Selectionproof.expr_is_addrof_ident_correct`. -/
theorem expr_is_addrof_ident_correct (expr : Cminor.Expr) (id : Ident)
    (h : Selection.expr_is_addrof_ident expr = some id) :
    expr = .Econst (.Oaddrsymbol id POfs.zero) := by
  cases expr with
  | Econst cst =>
      cases cst <;> simp [Selection.expr_is_addrof_ident] at h
      next found ofs =>
        rcases h with ⟨rfl, rfl⟩
        rfl
  | _ => simp [Selection.expr_is_addrof_ident] at h

section CallClassification

variable (prog : Cminor.program)

private abbrev sourceGe := Genv.globalenv prog

/-- `Selectionproof.classify_call_correct`. -/
theorem classify_call_correct (unit : Cminor.program) {sp : Val}
    {e : Cminor.env} {m : Mem} {a : Cminor.Expr} {v : Val}
    {fd : Cminor.fundef} (hlink : linkorder unit prog)
    (heval : Cminor.EvalExpr (sourceGe prog) sp e m a v)
    (hfind : Genv.find_funct (sourceGe prog) v = some fd) :
    match Selection.classify_call (prog_defmap unit) a with
    | .Call_default => True
    | .Call_imm id => ∃ b, Genv.find_symbol (sourceGe prog) id = some b ∧
        v = .Vptr b POfs.zero
    | .Call_builtin ef => fd = .External ef := by
  unfold Selection.classify_call
  cases haddr : Selection.expr_is_addrof_ident a with
  | none => trivial
  | some id =>
      have ha := expr_is_addrof_ident_correct a id haddr
      subst a
      cases heval with
      | eval_Econst hconst =>
          simp only [Cminor.eval_constant, Option.some.injEq] at hconst
          subst v
          unfold Genv.symbol_address at hfind ⊢
          cases hsymbol : Genv.find_symbol (sourceGe prog) id with
          | none => simp [hsymbol, Genv.find_funct] at hfind
          | some b =>
              simp only [hsymbol] at hfind ⊢
              rw [Genv.find_funct_find_funct_ptr] at hfind
              cases hgd : PTree.get id (prog_defmap unit) with
              | none => exact ⟨b, hsymbol, rfl⟩
              | some gd =>
                  cases gd with
                  | Gvar gv => exact ⟨b, hsymbol, rfl⟩
                  | Gfun fundef =>
                      cases fundef with
                      | Internal f => exact ⟨b, hsymbol, rfl⟩
                      | External ef =>
                          cases hinline : ef_inline ef
                          next =>
                              simp only [hinline, Bool.false_eq_true,
                                if_false]
                              exact ⟨b, hsymbol, rfl⟩
                          next =>
                              simp only [hinline, if_true]
                              obtain ⟨gd', hgd', hlo⟩ :=
                                prog_defmap_linkorder unit prog id _ hlink hgd
                              cases hlo with
                              | fun_def hflo =>
                                  cases hflo with
                                  | refl _ =>
                                      obtain ⟨b', hsymbol', hdef'⟩ :=
                                        (Genv.find_def_symbol prog).mp hgd'
                                      have hb : b' = b :=
                                        Option.some.inj (hsymbol'.symm.trans hsymbol)
                                      subst b'
                                      have hdef := Genv.find_funct_ptr_iff.mp hfind
                                      exact Globdef.Gfun.inj
                                        (Option.some.inj (hdef.symm.trans hdef'))
                                  | ext_int f name sg =>
                                      simp [ef_inline] at hinline

end CallClassification

/-! ## Translation of switch statements -/

/-- `Selectionproof.Rint`. -/
inductive Rint : Int → Val → Prop where
  | intro (n : Int32) : Rint (I32.unsigned n) (.Vint n)

/-- `Selectionproof.Rlong`. -/
inductive Rlong : Int → Val → Prop where
  | intro (n : Int64) : Rlong (I64.unsigned n) (.Vlong n)

private theorem Rint.inv {i : Int} {v : Val} (h : Rint i v) :
    ∃ n : Int32, i = I32.unsigned n ∧ v = .Vint n := by
  cases h with
  | intro n => exact ⟨n, rfl, rfl⟩

section SelSwitch

variable [ExternalCalls]
variable (tprog : CminorSel.program)
variable (makeCmpEq makeCmpLtu makeSub : CminorSel.Expr → Int →
  CminorSel.Expr)
variable (makeToInt : CminorSel.Expr → CminorSel.Expr)
variable (modulus : Int) (R : Int → Val → Prop)

variable (evalMakeCmpEq : ∀ {sp e m le a v i n},
  EvalExpr (Genv.globalenv tprog) sp e m le a v → R i v →
  0 ≤ n → n < modulus →
  EvalExpr (Genv.globalenv tprog) sp e m le (makeCmpEq a n)
    (Val.of_bool (decide (i = n))))

variable (evalMakeCmpLtu : ∀ {sp e m le a v i n},
  EvalExpr (Genv.globalenv tprog) sp e m le a v → R i v →
  0 ≤ n → n < modulus →
  EvalExpr (Genv.globalenv tprog) sp e m le (makeCmpLtu a n)
    (Val.of_bool (decide (i < n))))

variable (evalMakeSub : ∀ {sp e m le a v i n},
  EvalExpr (Genv.globalenv tprog) sp e m le a v → R i v →
  0 ≤ n → n < modulus →
  ∃ v', EvalExpr (Genv.globalenv tprog) sp e m le (makeSub a n) v' ∧
    R ((i - n) % modulus) v')

variable (evalMakeToInt : ∀ {sp e m le a v i},
  EvalExpr (Genv.globalenv tprog) sp e m le a v → R i v →
  ∃ v', EvalExpr (Genv.globalenv tprog) sp e m le (makeToInt a) v' ∧
    Rint (i % I32.modulus) v')

include evalMakeCmpEq evalMakeCmpLtu evalMakeSub evalMakeToInt

/-- `Selectionproof.sel_switch_correct_rec`. -/
theorem sel_switch_correct_rec {sp : Val} {e : CminorSel.env} {m : Mem}
    {varg : Val} {i : Int} (hR : R i varg) :
    ∀ {t : Comptree} {arg : Nat} {le : Letenv} {x : Nat},
      wf_comptree modulus t → le[arg]? = some varg →
      comptree_match modulus i t = some x →
      EvalExitExpr (Genv.globalenv tprog) sp e m le
        (Selection.sel_switch makeCmpEq makeCmpLtu makeSub makeToInt arg t) x := by
  intro t
  induction t with
  | CTaction act =>
      intro arg le x _hwf _harg hmatch
      simp only [comptree_match] at hmatch
      cases hmatch
      exact .eval_XEexit le act
  | CTifeq key act cne ih =>
      intro arg le x hwf harg hmatch
      cases hwf with
      | wf_ifeq _ _ _ hkey0 hkeyMod hwfCne =>
          have hvar : EvalExpr (Genv.globalenv tprog) sp e m le
              (.Eletvar arg) varg := .eval_Eletvar le arg varg harg
          have heval := evalMakeCmpEq hvar hR hkey0 hkeyMod
          by_cases heq : i = key
          · have hbool : Val.bool_of_val (Val.of_bool (decide (i = key))) true := by
              simp [heq, Val.of_bool]
              constructor
            have hcond := eval_condexpr_of_expr tprog heval hbool
            simp only [comptree_match, if_pos heq] at hmatch
            cases hmatch
            exact .eval_XEcondition le _ _ _ true act hcond
              (.eval_XEexit le act)
          · have hbool : Val.bool_of_val (Val.of_bool (decide (i = key))) false := by
              simp [heq, Val.of_bool]
              constructor
            have hcond := eval_condexpr_of_expr tprog heval hbool
            simp only [comptree_match, if_neg heq] at hmatch
            exact .eval_XEcondition le _ _ _ false x hcond
              (ih hwfCne harg hmatch)
  | CTiflt key clt cge ihClt ihCge =>
      intro arg le x hwf harg hmatch
      cases hwf with
      | wf_iflt _ _ _ hkey0 hkeyMod hwfClt hwfCge =>
          have hvar : EvalExpr (Genv.globalenv tprog) sp e m le
              (.Eletvar arg) varg := .eval_Eletvar le arg varg harg
          have heval := evalMakeCmpLtu hvar hR hkey0 hkeyMod
          by_cases hlt : i < key
          · have hbool : Val.bool_of_val (Val.of_bool (decide (i < key))) true := by
              simp [hlt, Val.of_bool]
              constructor
            have hcond := eval_condexpr_of_expr tprog heval hbool
            simp only [comptree_match, if_pos hlt] at hmatch
            exact .eval_XEcondition le _ _ _ true x hcond
              (ihClt hwfClt harg hmatch)
          · have hbool : Val.bool_of_val (Val.of_bool (decide (i < key))) false := by
              simp [hlt, Val.of_bool]
              constructor
            have hcond := eval_condexpr_of_expr tprog heval hbool
            simp only [comptree_match, if_neg hlt] at hmatch
            exact .eval_XEcondition le _ _ _ false x hcond
              (ihCge hwfCge harg hmatch)
  | CTjumptable ofs size table cother ih =>
      intro arg le x hwf harg hmatch
      cases hwf with
      | wf_jumptable _ _ _ _ hofs0 hofsMod hsize0 hsizeMod hwfOther =>
          have hvar : EvalExpr (Genv.globalenv tprog) sp e m le
              (.Eletvar arg) varg := .eval_Eletvar le arg varg harg
          obtain ⟨v', hsub, hR'⟩ := evalMakeSub hvar hR hofs0 hofsMod
          let i' := (i - ofs) % modulus
          have hvar' : EvalExpr (Genv.globalenv tprog) sp e m (v' :: le)
              (.Eletvar 0) v' := .eval_Eletvar (v' :: le) 0 v' rfl
          have hltEval := evalMakeCmpLtu hvar' hR' hsize0 hsizeMod
          by_cases hlt : i' < size
          · have hbool : Val.bool_of_val (Val.of_bool (decide (i' < size))) true := by
              simp [hlt, Val.of_bool]
              constructor
            have hcond := eval_condexpr_of_expr tprog hltEval hbool
            obtain ⟨v'', htoInt, hRint⟩ := evalMakeToInt hvar' hR'
            obtain ⟨n, hi, hv⟩ := Rint.inv hRint
            subst v''
            have hmatch' : list_nth_z table (I32.unsigned n) = some x := by
              simpa [comptree_match, i', hlt, hi] using hmatch
            exact .eval_XElet le _ _ v' x hsub
              (.eval_XEcondition (v' :: le) _ _ _ true x hcond
                (.eval_XEjumptable (v' :: le) _ table n x htoInt hmatch'))
          · have hbool : Val.bool_of_val (Val.of_bool (decide (i' < size))) false := by
              simp [hlt, Val.of_bool]
              constructor
            have hcond := eval_condexpr_of_expr tprog hltEval hbool
            have hmatch' : comptree_match modulus i cother = some x := by
              simpa [comptree_match, i', hlt] using hmatch
            exact .eval_XElet le _ _ v' x hsub
              (.eval_XEcondition (v' :: le) _ _ _ false x hcond
                (ih hwfOther (by simpa using harg) hmatch'))

/-- `Selectionproof.sel_switch_correct`. -/
theorem sel_switch_correct {default : Nat} {cases : Table}
    {arg : CminorSel.Expr} {sp : Val} {e : CminorSel.env} {m : Mem}
    {varg : Val} {i : Int} {t : Comptree} {le : Letenv}
    (hvalidate : validate_switch modulus default cases t = true)
    (heval : EvalExpr (Genv.globalenv tprog) sp e m le arg varg)
    (hR : R i varg) (hi0 : 0 ≤ i) (hiMod : i < modulus) :
    EvalExitExpr (Genv.globalenv tprog) sp e m le
      (.XElet arg
        (Selection.sel_switch makeCmpEq makeCmpLtu makeSub makeToInt 0 t))
      (switch_target i default cases) := by
  have hmodulus : 0 < modulus := by omega
  obtain ⟨hwf, hagree⟩ :=
    validate_switch_correct modulus hmodulus default t cases hvalidate
  exact .eval_XElet le arg _ varg (switch_target i default cases) heval
    (sel_switch_correct_rec tprog makeCmpEq makeCmpLtu makeSub makeToInt
      modulus R evalMakeCmpEq evalMakeCmpLtu evalMakeSub evalMakeToInt hR
      hwf rfl (hagree i hi0 hiMod))

end SelSwitch

private theorem lessdef_defined_eq {v w : Val} (hne : v ≠ .Vundef)
    (h : Val.lessdef v w) : w = v := by
  cases h with
  | lessdef_refl _ => rfl
  | lessdef_undef _ => exact (hne rfl).elim

private theorem i32_eq_repr (x : Int32) (n : Int) (h0 : 0 ≤ n)
    (hm : n < I32.modulus) :
    I32.eq x (I32.repr n) = decide (I32.unsigned x = n) := by
  have hr : I32.unsigned (I32.repr n) = n :=
    I32.unsigned_repr n h0
      (by unfold I32.max_unsigned I32.modulus at *; omega)
  apply (Bool.eq_iff_iff).2
  constructor
  · intro h
    have hx : x = I32.repr n := beq_iff_eq.mp h
    apply decide_eq_true_eq.mpr
    rw [hx, hr]
  · intro h
    have hu : I32.unsigned x = n := decide_eq_true_eq.mp h
    apply beq_iff_eq.mpr
    rw [← I32.repr_unsigned x, hu]

private theorem i32_ltu_repr (x : Int32) (n : Int) (h0 : 0 ≤ n)
    (hm : n < I32.modulus) :
    I32.ltu x (I32.repr n) = decide (I32.unsigned x < n) := by
  have hr : I32.unsigned (I32.repr n) = n :=
    I32.unsigned_repr n h0
      (by unfold I32.max_unsigned I32.modulus at *; omega)
  simp only [I32.ltu, BitVec.ult_eq_decide]
  apply (decide_eq_decide).2
  simp only [I32.unsigned] at hr ⊢
  omega

private theorem i32_sub_repr_unsigned (x : Int32) (n : Int) :
    I32.unsigned (I32.sub x (I32.repr n)) =
      (I32.unsigned x - n) % I32.modulus := by
  rw [show I32.sub x (I32.repr n) =
      I32.repr (I32.unsigned x - n) by
    calc
      I32.sub x (I32.repr n) =
          I32.sub (I32.repr (I32.unsigned x)) (I32.repr n) := by
            rw [I32.repr_unsigned]
      _ = I32.repr (I32.unsigned x - n) := by
        simp [I32.sub, I32.repr, Int.sub_eq_add_neg, BitVec.ofInt_add,
          BitVec.ofInt_neg, BitVec.sub_eq_add_neg]]
  exact I32.unsigned_repr_eq _

section IntegerSwitch

variable [ExternalCalls]
variable (tprog : CminorSel.program)

/-- `Selectionproof.sel_switch_int_correct`. -/
theorem sel_switch_int_correct {default : Nat} {cases : Table}
    {arg : CminorSel.Expr} {sp : Val} {e : CminorSel.env} {m : Mem}
    {n : Int32} {t : Comptree} {le : Letenv}
    (hvalidate : validate_switch I32.modulus default cases t = true)
    (heval : EvalExpr (Genv.globalenv tprog) sp e m le arg (.Vint n)) :
    EvalExitExpr (Genv.globalenv tprog) sp e m le
      (.XElet arg (Selection.sel_switch_int 0 t))
      (switch_target (I32.unsigned n) default cases) := by
  let intconst : ∀ {sp' : Val} {e' : CminorSel.env} {m' : Mem}
      (le' : Letenv) (z : Int32),
      EvalExpr (Genv.globalenv tprog) sp' e' m' le'
        (.Eop (.Ointconst z) .Enil) (.Vint z) := fun le' z =>
    .eval_Eop le' _ _ [] _ (.eval_Enil le') rfl
  have evalEq : ∀ {sp' e' m' le' a v i key},
      EvalExpr (Genv.globalenv tprog) sp' e' m' le' a v → Rint i v →
      0 ≤ key → key < I32.modulus →
      EvalExpr (Genv.globalenv tprog) sp' e' m' le'
        (SelectOp.comp .Ceq a (.Eop (.Ointconst (I32.repr key)) .Enil))
        (Val.of_bool (decide (i = key))) := by
    intro sp' e' m' le' a v i key ha hri hkey0 hkeyMod
    obtain ⟨x, hi, hv⟩ := Rint.inv hri
    subst v
    obtain ⟨w, hw, hless⟩ := SelectOpproof.eval_comp
      (Genv.globalenv tprog) sp' e' m' .Ceq le' a (.Vint x)
      (.Eop (.Ointconst (I32.repr key)) .Enil) (.Vint (I32.repr key))
      ha (intconst le' (I32.repr key))
    have hsem : Val.cmp .Ceq (.Vint x) (.Vint (I32.repr key)) =
        Val.of_bool (decide (i = key)) := by
      rw [hi]
      simp only [Val.cmp, Val.cmp_bool, I32.cmp]
      rw [i32_eq_repr x key hkey0 hkeyMod]
      cases decide (I32.unsigned x = key) <;> rfl
    rw [hsem] at hless
    have hwEq : w = Val.of_bool (decide (i = key)) :=
      lessdef_defined_eq (by cases decide (i = key) <;> decide) hless
    rw [← hwEq]
    exact hw
  have evalLtu : ∀ {sp' e' m' le' a v i key},
      EvalExpr (Genv.globalenv tprog) sp' e' m' le' a v → Rint i v →
      0 ≤ key → key < I32.modulus →
      EvalExpr (Genv.globalenv tprog) sp' e' m' le'
        (SelectOp.compu .Clt a (.Eop (.Ointconst (I32.repr key)) .Enil))
        (Val.of_bool (decide (i < key))) := by
    intro sp' e' m' le' a v i key ha hri hkey0 hkeyMod
    obtain ⟨x, hi, hv⟩ := Rint.inv hri
    subst v
    obtain ⟨w, hw, hless⟩ := SelectOpproof.eval_compu
      (Genv.globalenv tprog) sp' e' m' .Clt le' a (.Vint x)
      (.Eop (.Ointconst (I32.repr key)) .Enil) (.Vint (I32.repr key))
      ha (intconst le' (I32.repr key))
    have hsem : Val.cmpu (Mem.valid_pointer m') .Clt (.Vint x)
        (.Vint (I32.repr key)) = Val.of_bool (decide (i < key)) := by
      rw [hi]
      simp only [Val.cmpu, Val.cmpu_bool, I32.cmpu]
      rw [i32_ltu_repr x key hkey0 hkeyMod]
      cases decide (I32.unsigned x < key) <;> rfl
    rw [hsem] at hless
    have hwEq : w = Val.of_bool (decide (i < key)) :=
      lessdef_defined_eq (by cases decide (i < key) <;> decide) hless
    rw [← hwEq]
    exact hw
  have evalSub : ∀ {sp' e' m' le' a v i key},
      EvalExpr (Genv.globalenv tprog) sp' e' m' le' a v → Rint i v →
      0 ≤ key → key < I32.modulus →
      ∃ v', EvalExpr (Genv.globalenv tprog) sp' e' m' le'
          (SelectOp.sub a (.Eop (.Ointconst (I32.repr key)) .Enil)) v' ∧
        Rint ((i - key) % I32.modulus) v' := by
    intro sp' e' m' le' a v i key ha hri _hkey0 _hkeyMod
    obtain ⟨x, hi, hv⟩ := Rint.inv hri
    subst v
    obtain ⟨w, hw, hless⟩ := SelectOpproof.eval_sub
      (Genv.globalenv tprog) sp' e' m' le' a (.Vint x)
      (.Eop (.Ointconst (I32.repr key)) .Enil) (.Vint (I32.repr key))
      ha (intconst le' (I32.repr key))
    have hwEq : w = .Vint (I32.sub x (I32.repr key)) :=
      lessdef_defined_eq (by simp) hless
    subst w
    refine ⟨.Vint (I32.sub x (I32.repr key)), hw, ?_⟩
    rw [hi, ← i32_sub_repr_unsigned x key]
    exact .intro _
  have evalToInt : ∀ {sp' e' m' le' a v i},
      EvalExpr (Genv.globalenv tprog) sp' e' m' le' a v → Rint i v →
      ∃ v', EvalExpr (Genv.globalenv tprog) sp' e' m' le' a v' ∧
        Rint (i % I32.modulus) v' := by
    intro sp' e' m' le' a v i ha hri
    obtain ⟨x, hi, hv⟩ := Rint.inv hri
    subst v
    refine ⟨.Vint x, ha, ?_⟩
    rw [hi, Int.emod_eq_of_lt (I32.unsigned_range x).1
      (I32.unsigned_range x).2]
    exact .intro x
  simpa only [Selection.sel_switch_int] using
    (sel_switch_correct tprog
      (fun a key => SelectOp.comp .Ceq a
        (.Eop (.Ointconst (I32.repr key)) .Enil))
      (fun a key => SelectOp.compu .Clt a
        (.Eop (.Ointconst (I32.repr key)) .Enil))
      (fun a key => SelectOp.sub a
        (.Eop (.Ointconst (I32.repr key)) .Enil))
      id I32.modulus Rint evalEq evalLtu evalSub evalToInt hvalidate heval
      (.intro n) (I32.unsigned_range n).1 (I32.unsigned_range n).2)

end IntegerSwitch

private theorem i64_eq_repr (x : Int64) (n : Int) (h0 : 0 ≤ n)
    (hm : n < I64.modulus) :
    I64.eq x (I64.repr n) = decide (I64.unsigned x = n) := by
  have hr : I64.unsigned (I64.repr n) = n :=
    I64.unsigned_repr n h0
      (by unfold I64.max_unsigned I64.modulus at *; omega)
  apply (Bool.eq_iff_iff).2
  constructor
  · intro h
    have hx : x = I64.repr n := beq_iff_eq.mp h
    apply decide_eq_true_eq.mpr
    rw [hx, hr]
  · intro h
    have hu : I64.unsigned x = n := decide_eq_true_eq.mp h
    apply beq_iff_eq.mpr
    rw [← I64.repr_unsigned x, hu]

private theorem i64_ltu_repr (x : Int64) (n : Int) (h0 : 0 ≤ n)
    (hm : n < I64.modulus) :
    I64.ltu x (I64.repr n) = decide (I64.unsigned x < n) := by
  have hr : I64.unsigned (I64.repr n) = n :=
    I64.unsigned_repr n h0
      (by unfold I64.max_unsigned I64.modulus at *; omega)
  simp only [I64.ltu, BitVec.ult_eq_decide]
  apply (decide_eq_decide).2
  simp only [I64.unsigned] at hr ⊢
  omega

private theorem i64_sub_repr_unsigned (x : Int64) (n : Int) :
    I64.unsigned (I64.sub x (I64.repr n)) =
      (I64.unsigned x - n) % I64.modulus := by
  rw [show I64.sub x (I64.repr n) =
      I64.repr (I64.unsigned x - n) by
    calc
      I64.sub x (I64.repr n) =
          I64.sub (I64.repr (I64.unsigned x)) (I64.repr n) := by
            rw [I64.repr_unsigned]
      _ = I64.repr (I64.unsigned x - n) := by
        simp [I64.sub, I64.repr, Int.sub_eq_add_neg, BitVec.ofInt_add,
          BitVec.ofInt_neg, BitVec.sub_eq_add_neg]]
  exact I64.unsigned_repr_eq _

private theorem loword_unsigned (x : Int64) :
    I32.unsigned (I64.loword x) = I64.unsigned x % I32.modulus := by
  simp [I32.unsigned, I64.unsigned, I64.loword, I32.modulus]

section LongSwitch

variable [ExternalCalls]
variable (tprog : CminorSel.program)

/-- `Selectionproof.sel_switch_long_correct`. -/
theorem sel_switch_long_correct {default : Nat} {cases : Table}
    {arg : CminorSel.Expr} {sp : Val} {e : CminorSel.env} {m : Mem}
    {n : Int64} {t : Comptree} {le : Letenv}
    (hvalidate : validate_switch I64.modulus default cases t = true)
    (heval : EvalExpr (Genv.globalenv tprog) sp e m le arg (.Vlong n)) :
    EvalExitExpr (Genv.globalenv tprog) sp e m le
      (.XElet arg (Selection.sel_switch_long 0 t))
      (switch_target (I64.unsigned n) default cases) := by
  let longconst : ∀ {sp' : Val} {e' : CminorSel.env} {m' : Mem}
      (le' : Letenv) (z : Int64),
      EvalExpr (Genv.globalenv tprog) sp' e' m' le'
        (SelectLong.longconst z) (.Vlong z) := fun le' z =>
    SelectLongproof.eval_longconst tprog _ _ _ le' z
  have evalEq : ∀ {sp' e' m' le' a v i key},
      EvalExpr (Genv.globalenv tprog) sp' e' m' le' a v → Rlong i v →
      0 ≤ key → key < I64.modulus →
      EvalExpr (Genv.globalenv tprog) sp' e' m' le'
        (SelectLong.cmpl .Ceq a (SelectLong.longconst (I64.repr key)))
        (Val.of_bool (decide (i = key))) := by
    intro sp' e' m' le' a v i key ha hri hkey0 hkeyMod
    cases hri with
    | intro x =>
        apply SelectLongproof.eval_cmpl tprog sp' e' m' .Ceq le' a
          (.Vlong x) (SelectLong.longconst (I64.repr key))
          (.Vlong (I64.repr key)) _ ha (longconst le' (I64.repr key))
        simp only [Val.cmpl, Val.cmpl_bool, I64.cmp]
        rw [i64_eq_repr x key hkey0 hkeyMod]
        cases decide (I64.unsigned x = key) <;> rfl
  have evalLtu : ∀ {sp' e' m' le' a v i key},
      EvalExpr (Genv.globalenv tprog) sp' e' m' le' a v → Rlong i v →
      0 ≤ key → key < I64.modulus →
      EvalExpr (Genv.globalenv tprog) sp' e' m' le'
        (SelectLong.cmplu .Clt a (SelectLong.longconst (I64.repr key)))
        (Val.of_bool (decide (i < key))) := by
    intro sp' e' m' le' a v i key ha hri hkey0 hkeyMod
    cases hri with
    | intro x =>
        apply SelectLongproof.eval_cmplu tprog sp' e' m' .Clt le' a
          (.Vlong x) (SelectLong.longconst (I64.repr key))
          (.Vlong (I64.repr key)) _ ha (longconst le' (I64.repr key))
        simp only [Val.cmplu, Val.cmplu_bool, I64.cmpu]
        rw [i64_ltu_repr x key hkey0 hkeyMod]
        cases decide (I64.unsigned x < key) <;> rfl
  have evalSub : ∀ {sp' e' m' le' a v i key},
      EvalExpr (Genv.globalenv tprog) sp' e' m' le' a v → Rlong i v →
      0 ≤ key → key < I64.modulus →
      ∃ v', EvalExpr (Genv.globalenv tprog) sp' e' m' le'
          (SelectLong.subl a (SelectLong.longconst (I64.repr key))) v' ∧
        Rlong ((i - key) % I64.modulus) v' := by
    intro sp' e' m' le' a v i key ha hri _hkey0 _hkeyMod
    cases hri with
    | intro x =>
        obtain ⟨w, hw, hless⟩ := SelectLongproof.eval_subl tprog sp' e' m'
          le' a (.Vlong x) (SelectLong.longconst (I64.repr key))
          (.Vlong (I64.repr key)) ha (longconst le' (I64.repr key))
        have hwEq : w = .Vlong (I64.sub x (I64.repr key)) :=
          lessdef_defined_eq (by simp) hless
        subst w
        refine ⟨.Vlong (I64.sub x (I64.repr key)), hw, ?_⟩
        rw [← i64_sub_repr_unsigned x key]
        exact .intro _
  have evalToInt : ∀ {sp' e' m' le' a v i},
      EvalExpr (Genv.globalenv tprog) sp' e' m' le' a v → Rlong i v →
      ∃ v', EvalExpr (Genv.globalenv tprog) sp' e' m' le'
          (SplitLong.lowlong a) v' ∧ Rint (i % I32.modulus) v' := by
    intro sp' e' m' le' a v i ha hri
    cases hri with
    | intro x =>
        obtain ⟨w, hw, hless⟩ :=
          SplitLongproof.eval_lowlong tprog sp' e' m' le' a (.Vlong x) ha
        have hwEq : w = .Vint (I64.loword x) :=
          lessdef_defined_eq (by simp) hless
        subst w
        refine ⟨.Vint (I64.loword x), hw, ?_⟩
        rw [← loword_unsigned x]
        exact .intro _
  simpa only [Selection.sel_switch_long] using
    (sel_switch_correct tprog
      (fun a key => SelectLong.cmpl .Ceq a
        (SelectLong.longconst (I64.repr key)))
      (fun a key => SelectLong.cmplu .Clt a
        (SelectLong.longconst (I64.repr key)))
      (fun a key => SelectLong.subl a
        (SelectLong.longconst (I64.repr key)))
      SplitLong.lowlong I64.modulus Rlong evalEq evalLtu evalSub evalToInt
      hvalidate heval (.intro n) (I64.unsigned_range n).1
      (I64.unsigned_range n).2)

end LongSwitch

/-! ## Compatibility with less-defined values -/

/-- `Selectionproof.env_lessdef`. -/
def env_lessdef (e₁ e₂ : Cminor.env) : Prop :=
  ∀ id v₁, PTree.get id e₁ = some v₁ →
    ∃ v₂, PTree.get id e₂ = some v₂ ∧ Val.lessdef v₁ v₂

/-- `Selectionproof.set_var_lessdef`. -/
theorem set_var_lessdef {e₁ e₂ : Cminor.env} {id : Ident} {v₁ v₂ : Val}
    (henv : env_lessdef e₁ e₂) (hval : Val.lessdef v₁ v₂) :
    env_lessdef (PTree.set id v₁ e₁) (PTree.set id v₂ e₂) := by
  intro id' value hget
  by_cases heq : id' = id
  · subst id'
    rw [PTree.gss] at hget
    cases hget
    exact ⟨v₂, PTree.gss id v₂ e₂, hval⟩
  · rw [PTree.gso id' id v₁ e₁ heq] at hget
    rw [PTree.gso id' id v₂ e₂ heq]
    exact henv id' value hget

/-- `Selectionproof.set_optvar_lessdef`. -/
theorem set_optvar_lessdef {e₁ e₂ : Cminor.env} {dst : Option Ident}
    {v₁ v₂ : Val} (henv : env_lessdef e₁ e₂)
    (hval : Val.lessdef v₁ v₂) :
    env_lessdef (Cminor.set_optvar dst v₁ e₁)
      (Cminor.set_optvar dst v₂ e₂) := by
  cases dst with
  | none => exact henv
  | some id => exact set_var_lessdef henv hval

/-- `Selectionproof.set_params_lessdef`. -/
theorem set_params_lessdef {ids : List Ident} {values₁ values₂ : List Val}
    (hvalues : Val.lessdef_list values₁ values₂) :
    env_lessdef (Cminor.set_params values₁ ids)
      (Cminor.set_params values₂ ids) := by
  induction ids generalizing values₁ values₂ with
  | nil =>
      intro id value hget
      simp [Cminor.set_params, PTree.gempty] at hget
  | cons id ids ih =>
      cases hvalues with
      | lessdef_list_nil =>
          simp only [Cminor.set_params]
          exact set_var_lessdef (ih .lessdef_list_nil)
            (.lessdef_refl .Vundef)
      | lessdef_list_cons hhead htail =>
          simp only [Cminor.set_params]
          exact set_var_lessdef (ih htail) hhead

/-- `Selectionproof.set_locals_lessdef`. -/
theorem set_locals_lessdef {e₁ e₂ : Cminor.env}
    (henv : env_lessdef e₁ e₂) (ids : List Ident) :
    env_lessdef (Cminor.set_locals ids e₁) (Cminor.set_locals ids e₂) := by
  induction ids with
  | nil => exact henv
  | cons id ids ih =>
      simp only [Cminor.set_locals]
      exact set_var_lessdef ih (.lessdef_refl .Vundef)

/-- `Selectionproof.eval_unop_lessdef`. -/
theorem eval_unop_lessdef {op : Cminor.UnaryOperation} {v₁ v₁' v : Val}
    (heval : Cminor.eval_unop op v₁ = some v)
    (hless : Val.lessdef v₁ v₁') :
    ∃ v', Cminor.eval_unop op v₁' = some v' ∧ Val.lessdef v v' := by
  cases hless with
  | lessdef_refl _ => exact ⟨v, heval, .lessdef_refl v⟩
  | lessdef_undef v₁' =>
      cases op <;> simp only [Cminor.eval_unop] at heval ⊢ <;> cases heval
      all_goals exact ⟨_, rfl, .lessdef_undef _⟩

/-- `Selectionproof.eval_binop_lessdef`. -/
theorem eval_binop_lessdef {op : Cminor.BinaryOperation}
    {v₁ v₁' v₂ v₂' v : Val} {m m' : Mem}
    (heval : Cminor.eval_binop op v₁ v₂ m = some v)
    (hless₁ : Val.lessdef v₁ v₁') (hless₂ : Val.lessdef v₂ v₂')
    (hext : Mem.extends m m') :
    ∃ v', Cminor.eval_binop op v₁' v₂' m' = some v' ∧
      Val.lessdef v v' := by
  have hsame : ∃ w, Cminor.eval_binop op v₁' v₂' m = some w ∧
      Val.lessdef v w := by
    cases hless₁ with
    | lessdef_refl _ =>
        cases hless₂ with
        | lessdef_refl _ => exact ⟨v, heval, .lessdef_refl v⟩
        | lessdef_undef v₂' =>
            cases op <;> cases v₁ <;>
              simp only [Cminor.eval_binop] at heval ⊢ <;> cases heval
            all_goals exact ⟨_, rfl, .lessdef_undef _⟩
    | lessdef_undef v₁' =>
        cases hless₂ with
        | lessdef_refl _ =>
            cases op <;> cases v₂ <;>
              simp only [Cminor.eval_binop] at heval ⊢ <;> cases heval
            all_goals exact ⟨_, rfl, .lessdef_undef _⟩
        | lessdef_undef v₂' =>
            cases op <;> simp only [Cminor.eval_binop] at heval ⊢ <;>
              cases heval
            all_goals exact ⟨_, rfl, .lessdef_undef _⟩
  cases op with
  | Ocmpu c =>
      simp only [Cminor.eval_binop, Option.some.injEq] at heval ⊢
      subst v
      refine ⟨Val.cmpu (Mem.valid_pointer m') c v₁' v₂', rfl, ?_⟩
      apply Val.of_optbool_lessdef
      intro b hb
      exact Val.cmpu_bool_lessdef (Mem.valid_pointer m)
        (Mem.valid_pointer m') c v₁ v₁' v₂ v₂' b
        (fun _ _ hp => Mem.valid_pointer_extends hext hp)
        hless₁ hless₂ hb
  | Ocmplu c =>
      simp only [Cminor.eval_binop] at heval ⊢
      unfold Val.cmplu at heval ⊢
      cases hb : Val.cmplu_bool (Mem.valid_pointer m) c v₁ v₂ with
      | none => simp [hb] at heval
      | some b =>
          simp only [hb, Option.map_some, Option.some.injEq] at heval
          subst v
          have hb' := Val.cmplu_bool_lessdef (Mem.valid_pointer m)
            (Mem.valid_pointer m') c v₁ v₁' v₂ v₂' b
            (fun _ _ hp => Mem.valid_pointer_extends hext hp)
            hless₁ hless₂ hb
          rw [hb']
          exact ⟨Val.of_bool b, rfl, .lessdef_refl _⟩
  | _ => simpa [Cminor.eval_binop] using hsame

/-! ## Expression and builtin selection correctness -/

section Expressions

variable [ExternalCalls] [SelectOp.SymbolRelocationOracle] [CompilerOptions]
  [Selection.IfConversionHeuristic]
variable (prog : Cminor.program) (tprog : CminorSel.program)
variable (TRANSF : Selectionproof.match_prog prog tprog)
variable (cunit : Cminor.program) [hf : SplitLong.HelperFunctions]
variable (LINK : linkorder cunit prog)
variable (HF : Selectionproof.helper_functions_declared cunit hf)

include TRANSF LINK HF

omit [ExternalCalls] in
private theorem target_helpers :
    Selectionproof.helper_functions_declared tprog hf := by
  apply Selectionproof.helper_functions_preserved prog tprog TRANSF hf
  exact Selectionproof.helper_functions_declared_linkorder cunit prog hf HF LINK

/-- `Selectionproof.sel_expr_correct`. -/
theorem sel_expr_correct {sp : Val} {e : Cminor.env} {m : Mem}
    {a : Cminor.Expr} {v : Val}
    (heval : Cminor.EvalExpr (ge prog) sp e m a v)
    {e' : CminorSel.env} {le : Letenv} {m' : Mem}
    (henv : Selectionproof.env_lessdef e e') (hext : Mem.extends m m') :
    ∃ v', EvalExpr (tge tprog) sp e' m' le (Selection.sel_expr a) v' ∧
      Val.lessdef v v' := by
  induction heval with
  | eval_Evar hget =>
      obtain ⟨v', hget', hless⟩ := henv _ _ hget
      exact ⟨v', .eval_Evar le _ _ hget', hless⟩
  | eval_Econst hcst =>
      exact Selectionproof.eval_sel_constant tprog sp e' m' (ge prog)
        (Selectionproof.symbols_preserved prog tprog TRANSF) le _ _ hcst
  | eval_Eunop harg hop ih =>
      obtain ⟨v₁', heval₁', hless₁⟩ := ih
      obtain ⟨v', hop', hless⟩ :=
        Selectionproof.eval_unop_lessdef hop hless₁
      obtain ⟨v'', heval'', hless'⟩ :=
        Selectionproof.eval_sel_unop tprog sp e' m'
          (target_helpers prog tprog TRANSF cunit LINK HF) le _ _ _ _
          heval₁' hop'
      exact ⟨v'', heval'', Val.lessdef_trans _ _ _ hless hless'⟩
  | eval_Ebinop harg₁ harg₂ hop ih₁ ih₂ =>
      obtain ⟨v₁', heval₁', hless₁⟩ := ih₁
      obtain ⟨v₂', heval₂', hless₂⟩ := ih₂
      obtain ⟨v', hop', hless⟩ :=
        Selectionproof.eval_binop_lessdef hop hless₁ hless₂ hext
      obtain ⟨v'', heval'', hless'⟩ :=
        Selectionproof.eval_sel_binop tprog sp e' m'
          (target_helpers prog tprog TRANSF cunit LINK HF) le _ _ _ _ _ _
          heval₁' heval₂' hop'
      exact ⟨v'', heval'', Val.lessdef_trans _ _ _ hless hless'⟩
  | eval_Eload haddr hload ih =>
      obtain ⟨vaddr', hevalAddr, hlessAddr⟩ := ih
      obtain ⟨v', hload', hless⟩ := Mem.loadv_extends hext hload hlessAddr
      exact ⟨v', Selectionproof.eval_load tprog hevalAddr hload', hless⟩

/-- `Selectionproof.sel_exprlist_correct`. -/
theorem sel_exprlist_correct {sp : Val} {e : Cminor.env} {m : Mem}
    {args : List Cminor.Expr} {values : List Val}
    (heval : Cminor.EvalExprList (ge prog) sp e m args values)
    {e' : CminorSel.env} {le : Letenv} {m' : Mem}
    (henv : Selectionproof.env_lessdef e e') (hext : Mem.extends m m') :
    ∃ values',
      EvalExprList (tge tprog) sp e' m' le (Selection.sel_exprlist args) values' ∧
      Val.lessdef_list values values' := by
  induction heval with
  | eval_Enil =>
      exact ⟨[], .eval_Enil le, .lessdef_list_nil⟩
  | eval_Econs hhead htail ih =>
      obtain ⟨v', hhead', hlessHead⟩ :=
        sel_expr_correct prog tprog TRANSF cunit LINK HF hhead henv hext
      obtain ⟨values', htail', hlessTail⟩ := ih
      exact ⟨v' :: values', .eval_Econs le _ _ _ _ hhead' htail',
        .lessdef_list_cons hlessHead hlessTail⟩

/-- `Selectionproof.sel_select_expr_correct`. -/
theorem sel_select_expr_correct (ty : Typ) {cond a₁ a₂ : Cminor.Expr}
    {sp : Val} {e : Cminor.env} {m : Mem} {vcond v₁ v₂ : Val}
    {b : Bool} {e' : CminorSel.env} {m' : Mem} {le : Letenv}
    (hsupported : SelectOp.select_supported ty = true)
    (hevalCond : Cminor.EvalExpr (ge prog) sp e m cond vcond)
    (heval₁ : Cminor.EvalExpr (ge prog) sp e m a₁ v₁)
    (heval₂ : Cminor.EvalExpr (ge prog) sp e m a₂ v₂)
    (hbool : Val.bool_of_val vcond b)
    (henv : Selectionproof.env_lessdef e e') (hext : Mem.extends m m') :
    ∃ v', EvalExpr (tge tprog) sp e' m' le
        (Selection.sel_select_expr ty cond a₁ a₂) v' ∧
      Val.lessdef (Val.select (some b) v₁ v₂ ty) v' := by
  obtain ⟨vcond', hcond', hlessCond⟩ :=
    sel_expr_correct prog tprog TRANSF cunit LINK HF hevalCond henv hext
  obtain ⟨v₁', heval₁', hless₁⟩ :=
    sel_expr_correct prog tprog TRANSF cunit LINK HF heval₁ henv hext
  obtain ⟨v₂', heval₂', hless₂⟩ :=
    sel_expr_correct prog tprog TRANSF cunit LINK HF heval₂ henv hext
  have hbool' : Val.bool_of_val vcond' b := by
    cases hbool with
    | bool_of_val_int n =>
        cases hlessCond with
        | lessdef_refl _ => exact .bool_of_val_int n
  unfold Selection.sel_select_expr
  generalize hpair : Selection.condition_of_expr (Selection.sel_expr cond) = pair
  cases pair with
  | mk condition args =>
      obtain ⟨argValues, hargs, hcondition⟩ :=
        Selectionproof.eval_condition_of_expr tprog hcond' hbool'
      rw [hpair] at hargs hcondition
      simp only at hargs hcondition
      obtain ⟨v', heval', hlessSelect⟩ :=
        SelectOpproof.eval_select (tge tprog) sp e' m' le ty condition args
          argValues (Selection.sel_expr a₁) v₁'
          (Selection.sel_expr a₂) v₂' hsupported hargs heval₁' heval₂'
      rw [hcondition] at hlessSelect
      have hbranch : Val.lessdef (if b then v₁ else v₂)
          (if b then v₁' else v₂') := by
        cases b
        · exact hless₂
        · exact hless₁
      have hnormalized := Val.normalize_lessdef
        (if b then v₁ else v₂) (if b then v₁' else v₂') ty hbranch
      change Val.lessdef (Val.select (some b) v₁ v₂ ty)
        (Val.select (some b) v₁' v₂' ty) at hnormalized
      exact ⟨v', heval',
        Val.lessdef_trans _ _ _ hnormalized hlessSelect⟩

/-- `Selectionproof.sel_builtin_arg_correct`. -/
theorem sel_builtin_arg_correct {sp : Val} {e : Cminor.env}
    {e' : CminorSel.env} {m m' : Mem} {a : Cminor.Expr} {v : Val}
    (constraint : BuiltinArgConstraint)
    (henv : Selectionproof.env_lessdef e e') (hext : Mem.extends m m')
    (heval : Cminor.EvalExpr (ge prog) sp e m a v) :
    ∃ v', CminorSel.EvalBuiltinArg (tge tprog) sp e' m'
        (Selection.sel_builtin_arg a constraint) v' ∧ Val.lessdef v v' := by
  obtain ⟨v', heval', hless⟩ :=
    sel_expr_correct prog tprog TRANSF cunit LINK HF heval henv hext
  simp only [Selection.sel_builtin_arg]
  split
  · exact ⟨v', SelectOpproof.eval_builtin_arg (tge tprog) sp e' m'
      (Selection.sel_expr a) v' heval', hless⟩
  · exact ⟨v', .eval_BA (Selection.sel_expr a) v' heval', hless⟩

/-- `Selectionproof.sel_builtin_args_correct`. -/
theorem sel_builtin_args_correct {sp : Val} {e : Cminor.env}
    {e' : CminorSel.env} {m m' : Mem}
    (henv : Selectionproof.env_lessdef e e') (hext : Mem.extends m m')
    {args : List Cminor.Expr} {values : List Val}
    (heval : Cminor.EvalExprList (ge prog) sp e m args values)
    (constraints : List BuiltinArgConstraint) :
    ∃ values',
      ListForall2 (CminorSel.EvalBuiltinArg (tge tprog) sp e' m')
        (Selection.sel_builtin_args args constraints) values' ∧
      Val.lessdef_list values values' := by
  induction heval generalizing constraints with
  | eval_Enil =>
      exact ⟨[], .nil, .lessdef_list_nil⟩
  | eval_Econs hhead htail ih =>
      cases constraints with
      | nil =>
          obtain ⟨v', harg', hlessHead⟩ :=
            sel_builtin_arg_correct prog tprog TRANSF cunit LINK HF
              .OK_default henv hext hhead
          obtain ⟨values', hargs', hlessTail⟩ := ih []
          exact ⟨v' :: values', .cons harg' hargs',
            .lessdef_list_cons hlessHead hlessTail⟩
      | cons constraint constraints =>
          obtain ⟨v', harg', hlessHead⟩ :=
            sel_builtin_arg_correct prog tprog TRANSF cunit LINK HF
              constraint henv hext hhead
          obtain ⟨values', hargs', hlessTail⟩ := ih constraints
          exact ⟨v' :: values', .cons harg' hargs',
            .lessdef_list_cons hlessHead hlessTail⟩

omit [ExternalCalls] [SelectOp.SymbolRelocationOracle] [CompilerOptions]
  [Selection.IfConversionHeuristic] hf TRANSF LINK HF in
/-- `Selectionproof.sel_builtin_res_correct`. -/
theorem sel_builtin_res_correct {dst : Option Ident} {v v' : Val}
    {e : Cminor.env} {e' : CminorSel.env}
    (henv : Selectionproof.env_lessdef e e') (hval : Val.lessdef v v') :
    Selectionproof.env_lessdef (Cminor.set_optvar dst v e)
      (CminorSel.set_builtin_res (Selection.sel_builtin_res dst) v' e') := by
  cases dst with
  | none => exact henv
  | some id => exact Selectionproof.set_var_lessdef henv hval

/-- `Selectionproof.sel_builtin_default_correct`. -/
theorem sel_builtin_default_correct {dst : Option Ident}
    {ef : ExternalFunction} {args : List Cminor.Expr} {sp : Val}
    {e₁ : Cminor.env} {m₁ : Mem} {values : List Val} {trace : Trace}
    {v : Val} {m₂ : Mem} {e₁' : CminorSel.env} {m₁' : Mem}
    {f : CminorSel.Function} {k : CminorSel.Cont}
    (hargs : Cminor.EvalExprList (ge prog) sp e₁ m₁ args values)
    (hcall : external_call ef (Genv.to_senv (ge prog)) values m₁ trace v m₂)
    (henv : Selectionproof.env_lessdef e₁ e₁')
    (hext : Mem.extends m₁ m₁') :
    ∃ e₂' m₂',
      Smallstep.Plus CminorSel.Step (tge tprog)
        (.State f (Selection.sel_builtin_default dst ef args) k sp e₁' m₁')
        trace (.State f .Sskip k sp e₂' m₂') ∧
      Selectionproof.env_lessdef (Cminor.set_optvar dst v e₁) e₂' ∧
      Mem.extends m₂ m₂' := by
  obtain ⟨values', hargs', hvalues⟩ :=
    sel_builtin_args_correct prog tprog TRANSF cunit LINK HF henv hext hargs
      (builtin_constraints ef)
  obtain ⟨v', m₂', hcall', hresult, hmext, _⟩ :=
    external_call_mem_extends ef (Genv.to_senv (ge prog)) values m₁ trace
      v m₂ m₁' values' hcall hext hvalues
  have hcallTarget : external_call ef (Genv.to_senv (tge tprog))
      values' m₁' trace v' m₂' :=
    external_call_symbols_preserved ef
      (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog))
      values' m₁' trace v' m₂'
      (Selectionproof.senv_preserved prog tprog TRANSF) hcall'
  refine ⟨CminorSel.set_builtin_res (Selection.sel_builtin_res dst) v' e₁',
    m₂', ?_, ?_, hmext⟩
  · exact Smallstep.plus_one CminorSel.Step
      (.step_builtin f (Selection.sel_builtin_res dst) ef
        (Selection.sel_builtin_args args (builtin_constraints ef)) k sp e₁'
        m₁' values' trace v' m₂' hargs' hcallTarget)
  · exact sel_builtin_res_correct henv hresult

/-- `Selectionproof.sel_builtin_correct`. -/
theorem sel_builtin_correct {dst : Option Ident}
    {ef : ExternalFunction} {args : List Cminor.Expr} {sp : Val}
    {e₁ : Cminor.env} {m₁ : Mem} {values : List Val} {trace : Trace}
    {v : Val} {m₂ : Mem} {e₁' : CminorSel.env} {m₁' : Mem}
    {f : CminorSel.Function} {k : CminorSel.Cont}
    (hargs : Cminor.EvalExprList (ge prog) sp e₁ m₁ args values)
    (hcall : external_call ef (Genv.to_senv (ge prog)) values m₁ trace v m₂)
    (henv : Selectionproof.env_lessdef e₁ e₁')
    (hext : Mem.extends m₁ m₁') :
    ∃ e₂' m₂',
      Smallstep.Plus CminorSel.Step (tge tprog)
        (.State f (Selection.sel_builtin dst ef args) k sp e₁' m₁')
        trace (.State f .Sskip k sp e₂' m₂') ∧
      Selectionproof.env_lessdef (Cminor.set_optvar dst v e₁) e₂' ∧
      Mem.extends m₂ m₂' := by
  have hdefault :=
    sel_builtin_default_correct prog tprog TRANSF cunit LINK HF
      (dst := dst) (f := f) (k := k) hargs hcall henv hext
  obtain ⟨values', hargs', hvalues⟩ :=
    sel_exprlist_correct prog tprog TRANSF cunit LINK HF hargs
      (le := []) henv hext
  obtain ⟨v', m₂', hcall', hresult, hmext, _⟩ :=
    external_call_mem_extends ef (Genv.to_senv (ge prog)) values m₁ trace
      v m₂ m₁' values' hcall hext hvalues
  cases ef with
  | EF_builtin name sg =>
      cases hlookup : lookup_builtin_function name sg with
      | none =>
          simpa [Selection.sel_builtin, hlookup] using hdefault
      | some bf =>
          have hknown : KnownBuiltinSem bf (Genv.to_senv (ge prog))
              values' m₁' trace v' m₂' := by
            simpa [external_call, builtin_or_external_sem, hlookup] using hcall'
          cases hknown with
          | intro _ _ hsem =>
              cases dst with
              | none =>
                  refine ⟨e₁', m₁', ?_, ?_, hmext⟩
                  · simpa [Selection.sel_builtin, hlookup, Selection.Sno_op] using
                      (Smallstep.plus_two CminorSel.Step
                        (.step_seq f .Sskip .Sskip k sp e₁' m₁')
                        (.step_skip_seq f .Sskip k sp e₁' m₁') rfl)
                  · exact henv
              | some id =>
                  cases hselect : Selection.sel_known_builtin bf
                      (Selection.sel_exprlist args) with
                  | none =>
                      simpa [Selection.sel_builtin, hlookup, hselect] using hdefault
                  | some selected =>
                      obtain ⟨v'', heval', hknownResult⟩ :=
                        Selectionproof.eval_sel_known_builtin tprog sp e₁' m₁'
                          bf (Selection.sel_exprlist args) selected values' v' []
                          hselect hargs' hsem
                      refine ⟨PTree.set id v'' e₁', m₁', ?_, ?_, hmext⟩
                      · simpa [Selection.sel_builtin, hlookup, hselect] using
                          (Smallstep.plus_one CminorSel.Step
                            (.step_assign f id selected k sp e₁' m₁' v'' heval'))
                      · exact Selectionproof.set_var_lessdef henv
                          (Val.lessdef_trans v v' v'' hresult hknownResult)
  | EF_external name sg =>
      simpa [Selection.sel_builtin] using hdefault
  | EF_runtime name sg =>
      simpa [Selection.sel_builtin] using hdefault
  | EF_vload chunk =>
      simpa [Selection.sel_builtin] using hdefault
  | EF_vstore chunk =>
      simpa [Selection.sel_builtin] using hdefault
  | EF_malloc =>
      simpa [Selection.sel_builtin] using hdefault
  | EF_free =>
      simpa [Selection.sel_builtin] using hdefault
  | EF_memcpy sz al =>
      simpa [Selection.sel_builtin] using hdefault
  | EF_annot kind text targs =>
      simpa [Selection.sel_builtin] using hdefault
  | EF_annot_val kind text targ =>
      simpa [Selection.sel_builtin] using hdefault
  | EF_inline_asm text sg clobbers =>
      simpa [Selection.sel_builtin] using hdefault
  | EF_debug kind text targs =>
      simpa [Selection.sel_builtin] using hdefault

end Expressions

/-! ## If-conversion correctness -/

section Classification

variable [ExternalCalls]

/-- Bounded silent execution in the source semantics. -/
def eventually (prog : Cminor.program) :=
  Smallstep.Eventually Cminor.Step Cminor.FinalState (Genv.globalenv prog)

theorem eventually_step (prog : Cminor.program) {f : Cminor.Function}
    {s : Cminor.Stmt} {k : Cminor.Cont} {sp : Val} {e : Cminor.env}
    {m : Mem} {n : Nat} {P : Cminor.State → Prop}
    (hstep : ∀ t state',
      Cminor.Step (Genv.globalenv prog) (.State f s k sp e m) t state' →
      t = E0 ∧ eventually prog n state' P) :
    eventually prog (n + 1) (.State f s k sp e m) P := by
  apply Smallstep.Eventually.later n
  · intro result hfinal
    cases hfinal
  · intro t state' h
    exact (hstep t state' h).1
  · intro t state' h
    exact (hstep t state' h).2

theorem classify_stmt_sound (prog : Cminor.program) (s : Cminor.Stmt) :
    match Selection.classify_stmt s with
    | .SCskip => ∃ n, ∀ f k sp e m,
        eventually prog n (.State f s k sp e m)
          (Eq (.State f .Sskip k sp e m))
    | .SCassign id a => ∃ n, ∀ f k sp e m v,
        Cminor.EvalExpr (Genv.globalenv prog) sp e m a v →
        eventually prog n (.State f s k sp e m)
          (Eq (.State f .Sskip k sp (PTree.set id v e) m))
    | .SCother => True := by
  induction s with
  | Sskip =>
      exact ⟨0, fun f k sp e m => .now _ _ rfl⟩
  | Sassign id rhs =>
      have base : ∃ n, ∀ f k sp e m v,
          Cminor.EvalExpr (Genv.globalenv prog) sp e m rhs v →
          eventually prog n (.State f (.Sassign id rhs) k sp e m)
            (Eq (.State f .Sskip k sp (PTree.set id v e) m)) := by
        refine ⟨1, ?_⟩
        intro f k sp e m v heval
        apply eventually_step prog
        intro t state' hstep
        cases hstep with
        | step_assign _ _ _ _ _ _ _ v' heval' =>
            have hv : v' = v :=
              (Cminor.eval_expr_determ heval' v heval).symm
            subst v'
            exact ⟨rfl, .now _ _ rfl⟩
      cases rhs with
      | Evar id' =>
          by_cases hid : id = id'
          · subst id'
            simp only [Selection.classify_stmt, ↓reduceIte]
            refine ⟨1, ?_⟩
            intro f k sp e m
            apply eventually_step prog
            intro t state' hstep
            cases hstep with
            | step_assign _ _ _ _ _ _ _ v' heval' =>
                cases heval' with
                | eval_Evar hget =>
                    have hset : PTree.set id v' e = e :=
                      PTree.gsident id e v' hget
                    rw [hset]
                    exact ⟨rfl, .now _ _ rfl⟩
          · simpa [Selection.classify_stmt, hid] using base
      | _ => simpa [Selection.classify_stmt] using base
  | Sbuiltin dst ef args =>
      cases dst with
      | some id => trivial
      | none =>
          cases ef <;> try trivial
          case EF_debug kind text tys =>
            refine ⟨1, ?_⟩
            intro f k sp e m
            apply eventually_step prog
            intro t state' hstep
            cases hstep with
            | step_builtin _ _ _ _ _ _ _ _ _ trace result m' _ hext =>
                cases hext
                exact ⟨rfl, .now _ _ rfl⟩
  | Sseq first second ih₁ ih₂ =>
      have sequence : ∀ n₁ n₂ f sp m e e' e'',
          (∀ k, eventually prog n₁ (.State f first k sp e m)
            (Eq (.State f .Sskip k sp e' m))) →
          (∀ k, eventually prog n₂ (.State f second k sp e' m)
            (Eq (.State f .Sskip k sp e'' m))) →
          ∀ k, eventually prog ((n₁ + (n₂ + 1)) + 1)
            (.State f (.Sseq first second) k sp e m)
            (Eq (.State f .Sskip k sp e'' m)) := by
        intro n₁ n₂ f sp m e e' e'' hfirst hsecond k
        apply eventually_step prog
        intro t state' hstep
        cases hstep with
        | step_seq =>
            refine ⟨rfl, ?_⟩
            apply Smallstep.eventually_trans Cminor.Step Cminor.FinalState
              (hfirst (.Kseq second k))
            intro stateMid hmid
            subst stateMid
            apply eventually_step prog
            intro t state' hstep
            cases hstep with
            | step_skip_seq => exact ⟨rfl, hsecond k⟩
            | step_skip_call _ _ _ _ _ _ hcall _ =>
                simp [Cminor.is_call_cont] at hcall
      generalize hfirst : Selection.classify_stmt first = firstClass at ih₁ ⊢
      generalize hsecond : Selection.classify_stmt second = secondClass at ih₂ ⊢
      cases firstClass <;> cases secondClass <;> simp_all [Selection.classify_stmt]
      · obtain ⟨n₁, h₁⟩ := ih₁
        obtain ⟨n₂, h₂⟩ := ih₂
        refine ⟨(n₁ + (n₂ + 1)) + 1, ?_⟩
        intro f k sp e m
        exact sequence n₁ n₂ f sp m e e e
          (h₁ f · sp e m) (h₂ f · sp e m) k
      · obtain ⟨n₁, h₁⟩ := ih₁
        obtain ⟨n₂, h₂⟩ := ih₂
        refine ⟨(n₁ + (n₂ + 1)) + 1, ?_⟩
        intro f k sp e m v heval
        exact sequence n₁ n₂ f sp m e e (PTree.set _ v e)
          (h₁ f · sp e m) (fun k' => h₂ f k' sp e m v heval) k
      · obtain ⟨n₁, h₁⟩ := ih₁
        obtain ⟨n₂, h₂⟩ := ih₂
        refine ⟨(n₁ + (n₂ + 1)) + 1, ?_⟩
        intro f k sp e m v heval
        exact sequence n₁ n₂ f sp m e (PTree.set _ v e)
          (PTree.set _ v e) (fun k' => h₁ f k' sp e m v heval)
          (h₂ f · sp (PTree.set _ v e) m) k
  | _ => trivial

omit [ExternalCalls] in
theorem classify_stmt_wt (env : Cminortyping.Typenv) (tyret : Xtype)
    (id : Ident) (a : Cminor.Expr) (s : Cminor.Stmt)
    (hclass : Selection.classify_stmt s = .SCassign id a)
    (hwt : Cminortyping.wt_stmt env tyret s) :
    Cminortyping.wt_expr env a (env id) := by
  induction s generalizing id a with
  | Sassign assigned rhs =>
      cases hwt with
      | wt_Sassign _ _ hrhs =>
          cases rhs with
          | Evar source =>
              simp only [Selection.classify_stmt] at hclass
              split at hclass
              · contradiction
              · cases hclass
                exact hrhs
          | Econst | Eunop | Ebinop | Eload =>
              cases hclass
              exact hrhs
  | Sbuiltin dst ef args =>
      cases dst <;> cases ef <;> simp [Selection.classify_stmt] at hclass
  | Sseq first second ih₁ ih₂ =>
      cases hwt with
      | wt_Sseq _ _ hwt₁ hwt₂ =>
          generalize hfirst : Selection.classify_stmt first = firstClass
            at hclass
          generalize hsecond : Selection.classify_stmt second = secondClass
            at hclass
          cases firstClass <;> cases secondClass <;>
            simp_all [Selection.classify_stmt]
  | _ => simp [Selection.classify_stmt] at hclass

end Classification

section IfConversion

variable [ExternalCalls] [SelectOp.SymbolRelocationOracle] [CompilerOptions]
  [Selection.IfConversionHeuristic]
variable (prog : Cminor.program) (tprog : CminorSel.program)
variable (TRANSF : LCC.Selectionproof.match_prog prog tprog)
variable (cunit : Cminor.program) [hf : SplitLong.HelperFunctions]
variable (LINK : linkorder cunit prog)
variable (HF : LCC.Selectionproof.helper_functions_declared cunit hf)

include TRANSF LINK HF

theorem if_conversion_base_correct {f : Cminor.Function}
    {env : Cminortyping.Typenv} {cond : Cminor.Expr} {id : Ident}
    {ifso ifnot : Cminor.Expr} {kont stmt : CminorSel.Stmt}
    {e : Cminor.env} {ty : Typ} {vb : Val} {b : Bool} {sp : Val}
    {m : Mem} {tf : CminorSel.Function} {tk : CminorSel.Cont}
    {e' : CminorSel.env} {m' : Mem}
    (hconvert : @Selection.if_conversion_base _ hf _ _
      (Selection.known_id f) env cond id ifso ifnot kont = some stmt)
    (hdef : Cminortyping.def_env f e)
    (hwtenv : Cminortyping.wt_env env e)
    (hty : env id = ty)
    (hwtso : Cminortyping.wt_expr env ifso ty)
    (hwtnot : Cminortyping.wt_expr env ifnot ty)
    (hevalCond : Cminor.EvalExpr (Genv.globalenv prog) sp e m cond vb)
    (hbool : Val.bool_of_val vb b)
    (henv : LCC.Selectionproof.env_lessdef e e')
    (hext : Mem.extends m m') :
    ∃ v₁ v₂ v',
      Cminor.EvalExpr (Genv.globalenv prog) sp e m ifso v₁ ∧
      Cminor.EvalExpr (Genv.globalenv prog) sp e m ifnot v₂ ∧
      Val.lessdef (if b then v₁ else v₂) v' ∧
      CminorSel.Step (Genv.globalenv tprog)
        (.State tf stmt tk sp e' m') E0
        (.State tf .Sskip tk sp (PTree.set id v' e') m') := by
  unfold Selection.if_conversion_base at hconvert
  dsimp only at hconvert
  rw [hty] at hconvert
  split at hconvert
  next hguard =>
    cases hconvert
    simp only [Bool.and_eq_true] at hguard
    obtain ⟨⟨⟨⟨hsupported, _hknown⟩, hsafeSo⟩, hsafeNot⟩,
      _hheuristic⟩ := hguard
    obtain ⟨v₁, heval₁⟩ :=
      Cminortyping.eval_safe_expr (Genv.globalenv prog) f sp e m ifso
        hdef hsafeSo
    obtain ⟨v₂, heval₂⟩ :=
      Cminortyping.eval_safe_expr (Genv.globalenv prog) f sp e m ifnot
        hdef hsafeNot
    have htype₁ : Val.has_type v₁ ty :=
      Cminortyping.wt_eval_expr heval₁ hwtso hwtenv
    have htype₂ : Val.has_type v₂ ty :=
      Cminortyping.wt_eval_expr heval₂ hwtnot hwtenv
    obtain ⟨v', heval', hless⟩ :=
      LCC.Selectionproof.sel_select_expr_correct prog tprog TRANSF cunit
        LINK HF ty hsupported hevalCond heval₁ heval₂ hbool henv hext
    have hbranchType : Val.has_type (if b then v₁ else v₂) ty := by
      cases b
      · exact htype₂
      · exact htype₁
    have hnormalize : Val.normalize (if b then v₁ else v₂) ty =
        (if b then v₁ else v₂) :=
      Val.normalize_idem _ _ hbranchType
    simp only [Val.select, hnormalize] at hless
    exact ⟨v₁, v₂, v', heval₁, heval₂, hless,
      .step_assign tf id (Selection.sel_select_expr ty cond ifso ifnot)
        tk sp e' m' v' heval'⟩
  next hguard => simp at hconvert

theorem if_conversion_correct {f : Cminor.Function}
    {env : Cminortyping.Typenv} {tyret : Xtype} {cond : Cminor.Expr}
    {ifso ifnot : Cminor.Stmt} {kont stmt : CminorSel.Stmt}
    {vb : Val} {b : Bool} {k : Cminor.Cont} {tf : CminorSel.Function}
    {tk : CminorSel.Cont} {sp : Val} {e : Cminor.env} {m : Mem}
    {e' : CminorSel.env} {m' : Mem}
    (hconvert : @Selection.if_conversion _ hf _ _
      (Selection.known_id f) env cond ifso ifnot kont = some stmt)
    (hdef : Cminortyping.def_env f e)
    (hwtenv : Cminortyping.wt_env env e)
    (hwtso : Cminortyping.wt_stmt env tyret ifso)
    (hwtnot : Cminortyping.wt_stmt env tyret ifnot)
    (hevalCond : Cminor.EvalExpr (Genv.globalenv prog) sp e m cond vb)
    (hbool : Val.bool_of_val vb b)
    (henv : LCC.Selectionproof.env_lessdef e e')
    (hext : Mem.extends m m') :
    let selected := if b then ifso else ifnot
    ∃ n e₁ e₁',
      CminorSel.Step (Genv.globalenv tprog)
        (.State tf stmt tk sp e' m') E0
        (.State tf .Sskip tk sp e₁' m') ∧
      eventually prog n (.State f selected k sp e m)
        (Eq (.State f .Sskip k sp e₁ m)) ∧
      LCC.Selectionproof.env_lessdef e₁ e₁' := by
  dsimp only
  unfold Selection.if_conversion at hconvert
  generalize hso : Selection.classify_stmt ifso = classSo at hconvert
  generalize hnot : Selection.classify_stmt ifnot = classNot at hconvert
  have soundSo := classify_stmt_sound prog ifso
  have soundNot := classify_stmt_sound prog ifnot
  rw [hso] at soundSo
  rw [hnot] at soundNot
  cases classSo with
  | SCskip =>
      cases classNot with
      | SCskip => simp at hconvert
      | SCassign id a =>
          obtain ⟨nso, hsoundSo⟩ := soundSo
          obtain ⟨nnot, hsoundNot⟩ := soundNot
          obtain ⟨v₁, v₂, v', heval₁, heval₂, hval, htarget⟩ :=
            if_conversion_base_correct prog tprog TRANSF cunit LINK HF
              (ty := env id) hconvert hdef hwtenv rfl
              (.wt_Evar id)
              (classify_stmt_wt env tyret id a ifnot hnot hwtnot)
              hevalCond hbool henv hext
          refine ⟨if b then nso else nnot,
            PTree.set id (if b then v₁ else v₂) e,
            PTree.set id v' e', htarget, ?_,
            LCC.Selectionproof.set_var_lessdef henv hval⟩
          cases b
          · exact hsoundNot f k sp e m v₂ heval₂
          · cases heval₁ with
            | eval_Evar hget =>
                have hset : PTree.set id v₁ e = e :=
                  PTree.gsident id e v₁ hget
                simpa [hset] using hsoundSo f k sp e m
      | SCother => simp at hconvert
  | SCassign idSo aSo =>
      cases classNot with
      | SCskip =>
          obtain ⟨nso, hsoundSo⟩ := soundSo
          obtain ⟨nnot, hsoundNot⟩ := soundNot
          obtain ⟨v₁, v₂, v', heval₁, heval₂, hval, htarget⟩ :=
            if_conversion_base_correct prog tprog TRANSF cunit LINK HF
              (ty := env idSo) hconvert hdef hwtenv rfl
              (classify_stmt_wt env tyret idSo aSo ifso hso hwtso)
              (.wt_Evar idSo) hevalCond hbool henv hext
          refine ⟨if b then nso else nnot,
            PTree.set idSo (if b then v₁ else v₂) e,
            PTree.set idSo v' e', htarget, ?_,
            LCC.Selectionproof.set_var_lessdef henv hval⟩
          cases b
          · cases heval₂ with
            | eval_Evar hget =>
                have hset : PTree.set idSo v₂ e = e :=
                  PTree.gsident idSo e v₂ hget
                simpa [hset] using hsoundNot f k sp e m
          · exact hsoundSo f k sp e m v₁ heval₁
      | SCassign idNot aNot =>
          simp only at hconvert
          by_cases hid : idSo = idNot
          · rw [if_pos hid] at hconvert
            subst idNot
            obtain ⟨nso, hsoundSo⟩ := soundSo
            obtain ⟨nnot, hsoundNot⟩ := soundNot
            obtain ⟨v₁, v₂, v', heval₁, heval₂, hval, htarget⟩ :=
              if_conversion_base_correct prog tprog TRANSF cunit LINK HF
                (ty := env idSo) hconvert hdef hwtenv rfl
                (classify_stmt_wt env tyret idSo aSo ifso hso hwtso)
                (classify_stmt_wt env tyret idSo aNot ifnot hnot hwtnot)
                hevalCond hbool henv hext
            refine ⟨if b then nso else nnot,
              PTree.set idSo (if b then v₁ else v₂) e,
              PTree.set idSo v' e', htarget, ?_,
              LCC.Selectionproof.set_var_lessdef henv hval⟩
            cases b
            · exact hsoundNot f k sp e m v₂ heval₂
            · exact hsoundSo f k sp e m v₁ heval₁
          · simp [hid] at hconvert
      | SCother => simp at hconvert
  | SCother =>
      cases classNot <;> simp at hconvert

end IfConversion

/-! ## Simulation relations -/

section SimulationRelations

variable [SelectOp.SymbolRelocationOracle] [CompilerOptions]
  [Selection.IfConversionHeuristic]

mutual
  /-- `Selectionproof.match_cont`. -/
  inductive match_cont (prog : Cminor.program) : Cminor.program →
      SplitLong.HelperFunctions → Cminortyping.known_idents →
      Cminortyping.Typenv → Cminor.Cont → CminorSel.Cont → Prop where
    | match_cont_seq (cunit : Cminor.program)
        (hf : SplitLong.HelperFunctions) (ki : Cminortyping.known_idents)
        (env : Cminortyping.Typenv) (s : Cminor.Stmt)
        (kont s' : CminorSel.Stmt) (k : Cminor.Cont) (k' : CminorSel.Cont)
        (hsel : @Selection.sel_stmt _ hf _ _ (prog_defmap cunit) ki env
          s kont = .ok s')
        (hcont : match_cont prog cunit hf ki env k k') :
        match_cont prog cunit hf ki env (.Kseq s k) (.Kseq s' k')
    | match_cont_block (cunit : Cminor.program)
        (hf : SplitLong.HelperFunctions) (ki : Cminortyping.known_idents)
        (env : Cminortyping.Typenv) (k : Cminor.Cont) (k' : CminorSel.Cont)
        (hcont : match_cont prog cunit hf ki env k k') :
        match_cont prog cunit hf ki env (.Kblock k) (.Kblock k')
    | match_cont_other (cunit : Cminor.program)
        (hf : SplitLong.HelperFunctions) (ki : Cminortyping.known_idents)
        (env : Cminortyping.Typenv) (k : Cminor.Cont) (k' : CminorSel.Cont)
        (hcont : match_call_cont prog k k') :
        match_cont prog cunit hf ki env k k'

  /-- `Selectionproof.match_call_cont`. -/
  inductive match_call_cont (prog : Cminor.program) :
      Cminor.Cont → CminorSel.Cont → Prop where
    | match_cont_stop : match_call_cont prog .Kstop .Kstop
    | match_cont_call (cunit : Cminor.program)
        (hf : SplitLong.HelperFunctions) (env : Cminortyping.Typenv)
        (dst : Option Ident) (f : Cminor.Function) (sp : Val)
        (e : Cminor.env) (k : Cminor.Cont) (f' : CminorSel.Function)
        (e' : CminorSel.env) (k' : CminorSel.Cont)
        (hlink : linkorder cunit prog)
        (hhelpers : helper_functions_declared cunit hf)
        (hfun : Selection.sel_function (prog_defmap cunit) hf f = .ok f')
        (htype : Cminortyping.type_function f = .ok env)
        (hcont : match_cont prog cunit hf (Selection.known_id f) env k k')
        (henv : env_lessdef e e') :
        match_call_cont prog (.Kcall dst f sp e k) (.Kcall dst f' sp e' k')
end

/-- `Selectionproof.match_states`. -/
inductive match_states (prog : Cminor.program) :
    Cminor.State → CminorSel.State → Prop where
  | match_state (cunit : Cminor.program) (hf : SplitLong.HelperFunctions)
      (f : Cminor.Function) (f' : CminorSel.Function) (s : Cminor.Stmt)
      (kont : CminorSel.Stmt) (k : Cminor.Cont) (s' : CminorSel.Stmt)
      (k' : CminorSel.Cont) (sp : Val) (e : Cminor.env) (m : Mem)
      (e' : CminorSel.env) (m' : Mem) (env : Cminortyping.Typenv)
      (hlink : linkorder cunit prog)
      (hhelpers : helper_functions_declared cunit hf)
      (hfun : Selection.sel_function (prog_defmap cunit) hf f = .ok f')
      (htype : Cminortyping.type_function f = .ok env)
      (hstmt : @Selection.sel_stmt _ hf _ _ (prog_defmap cunit)
        (Selection.known_id f) env s kont = .ok s')
      (hcont : match_cont prog cunit hf (Selection.known_id f) env k k')
      (henv : env_lessdef e e') (hmem : Mem.extends m m') :
      match_states prog (.State f s k sp e m) (.State f' s' k' sp e' m')
  | match_callstate (cunit : Cminor.program) (f : Cminor.fundef)
      (f' : CminorSel.fundef) (args args' : List Val) (k : Cminor.Cont)
      (k' : CminorSel.Cont) (m m' : Mem)
      (hlink : linkorder cunit prog) (hfun : match_fundef cunit f f')
      (hcont : match_call_cont prog k k')
      (hargs : Val.lessdef_list args args') (hmem : Mem.extends m m') :
      match_states prog (.Callstate f args k m) (.Callstate f' args' k' m')
  | match_returnstate (v v' : Val) (k : Cminor.Cont) (k' : CminorSel.Cont)
      (m m' : Mem) (hcont : match_call_cont prog k k')
      (hval : Val.lessdef v v') (hmem : Mem.extends m m') :
      match_states prog (.Returnstate v k m) (.Returnstate v' k' m')
  | match_builtin_1 (cunit : Cminor.program)
      (hf : SplitLong.HelperFunctions) (ef : ExternalFunction)
      (args : List Val) (dst : Option Ident) (f : Cminor.Function)
      (sp : Val) (e : Cminor.env) (k : Cminor.Cont) (m : Mem)
      (argExprs : List Cminor.Expr) (f' : CminorSel.Function)
      (e' : CminorSel.env) (k' : CminorSel.Cont) (m' : Mem)
      (env : Cminortyping.Typenv)
      (hlink : linkorder cunit prog)
      (hhelpers : helper_functions_declared cunit hf)
      (hfun : Selection.sel_function (prog_defmap cunit) hf f = .ok f')
      (htype : Cminortyping.type_function f = .ok env)
      (hcont : match_cont prog cunit hf (Selection.known_id f) env k k')
      (hargs : Cminor.EvalExprList (Genv.globalenv prog) sp e m
        argExprs args)
      (henv : env_lessdef e e') (hmem : Mem.extends m m') :
      match_states prog
        (.Callstate (.External ef) args (.Kcall dst f sp e k) m)
        (.State f' (@Selection.sel_builtin _ hf _ dst ef argExprs)
          k' sp e' m')
  | match_builtin_2 (cunit : Cminor.program)
      (hf : SplitLong.HelperFunctions) (v v' : Val) (dst : Option Ident)
      (f : Cminor.Function) (sp : Val) (e : Cminor.env)
      (k : Cminor.Cont) (m : Mem) (f' : CminorSel.Function)
      (e' : CminorSel.env) (m' : Mem) (k' : CminorSel.Cont)
      (env : Cminortyping.Typenv)
      (hlink : linkorder cunit prog)
      (hhelpers : helper_functions_declared cunit hf)
      (hfun : Selection.sel_function (prog_defmap cunit) hf f = .ok f')
      (htype : Cminortyping.type_function f = .ok env)
      (hcont : match_cont prog cunit hf (Selection.known_id f) env k k')
      (hval : Val.lessdef v v')
      (henv : env_lessdef (Cminor.set_optvar dst v e) e')
      (hmem : Mem.extends m m') :
      match_states prog
        (.Returnstate v (.Kcall dst f sp e k) m)
        (.State f' .Sskip k' sp e' m')

/-- `Selectionproof.match_states_skip`. -/
theorem match_states_skip (prog : Cminor.program) {cunit : Cminor.program}
    {hf : SplitLong.HelperFunctions} {f : Cminor.Function}
    {f' : CminorSel.Function} {k : Cminor.Cont} {k' : CminorSel.Cont}
    {sp : Val} {e : Cminor.env} {m : Mem} {e' : CminorSel.env} {m' : Mem}
    {env : Cminortyping.Typenv} (hlink : linkorder cunit prog)
    (hhelpers : helper_functions_declared cunit hf)
    (hfun : Selection.sel_function (prog_defmap cunit) hf f = .ok f')
    (htype : Cminortyping.type_function f = .ok env)
    (hcont : match_cont prog cunit hf (Selection.known_id f) env k k')
    (henv : env_lessdef e e') (hmem : Mem.extends m m') :
    match_states prog (.State f .Sskip k sp e m)
      (.State f' .Sskip k' sp e' m') := by
  exact .match_state cunit hf f f' .Sskip .Sskip k .Sskip k' sp e m e' m'
    env hlink hhelpers hfun htype rfl hcont henv hmem

/-- `Selectionproof.call_cont_commut`. -/
theorem call_cont_commut (prog : Cminor.program) {cunit : Cminor.program}
    {hf : SplitLong.HelperFunctions} {ki : Cminortyping.known_idents}
    {env : Cminortyping.Typenv} {k : Cminor.Cont} {k' : CminorSel.Cont}
    (hcont : match_cont prog cunit hf ki env k k') :
    match_call_cont prog (Cminor.call_cont k) (CminorSel.call_cont k') := by
  induction hcont using (match_cont.rec
    (motive_2 := fun k k' _ =>
      match_call_cont prog (Cminor.call_cont k) (CminorSel.call_cont k'))) with
  | match_cont_seq _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | match_cont_block _ _ _ _ _ _ _ ih => exact ih
  | match_cont_other _ _ _ _ _ _ _ ih => exact ih
  | match_cont_stop => exact .match_cont_stop
  | match_cont_call cunit hf env dst f sp e k f' e' k' hlink hhelpers
      hfun htype hinner henv ih =>
      exact .match_cont_call cunit hf env dst f sp e k f' e' k' hlink
        hhelpers hfun htype hinner henv

/-- `Selectionproof.match_is_call_cont`. -/
theorem match_is_call_cont (prog : Cminor.program) {cunit : Cminor.program}
    {hf : SplitLong.HelperFunctions} {ki : Cminortyping.known_idents}
    {env : Cminortyping.Typenv} {k : Cminor.Cont} {k' : CminorSel.Cont}
    (hcont : match_cont prog cunit hf ki env k k')
    (hcall : Cminor.is_call_cont k) :
    match_call_cont prog k k' ∧ CminorSel.is_call_cont k' := by
  cases hcont with
  | match_cont_seq => contradiction
  | match_cont_block => contradiction
  | match_cont_other _ _ _ _ _ _ hmatch =>
      constructor
      · exact hmatch
      · cases hmatch <;> trivial

end SimulationRelations

/-! ## Labels in if-converted statements -/

/-- `Selectionproof.nolabel`. -/
def nolabel (s : Cminor.Stmt) : Prop :=
  ∀ lbl k, Cminor.find_label lbl s k = none

/-- `Selectionproof.nolabel'`. -/
def nolabel' (s : CminorSel.Stmt) : Prop :=
  ∀ lbl k, CminorSel.find_label lbl s k = none

/-- `Selectionproof.classify_stmt_nolabel`. -/
theorem classify_stmt_nolabel (s : Cminor.Stmt)
    (hclass : Selection.classify_stmt s ≠ .SCother) : nolabel s := by
  induction s with
  | Sskip => simp [nolabel, Cminor.find_label]
  | Sassign id rhs => simp [nolabel, Cminor.find_label]
  | Sbuiltin dst ef args => simp [nolabel, Cminor.find_label]
  | Sseq first second ih₁ ih₂ =>
      have hboth : Selection.classify_stmt first ≠ .SCother ∧
          Selection.classify_stmt second ≠ .SCother := by
        generalize hfirst : Selection.classify_stmt first = firstClass
          at hclass ⊢
        generalize hsecond : Selection.classify_stmt second = secondClass
          at hclass ⊢
        cases firstClass <;> cases secondClass <;>
          simp_all [Selection.classify_stmt]
      obtain ⟨h₁, h₂⟩ := hboth
      intro lbl k
      simp only [Cminor.find_label]
      rw [ih₁ h₁, ih₂ h₂]
  | _ => simp [Selection.classify_stmt] at hclass

section IfConversionLabels

variable [SelectOp.SymbolRelocationOracle] [CompilerOptions]
  [Selection.IfConversionHeuristic]

/-- `Selectionproof.if_conversion_base_nolabel`. -/
theorem if_conversion_base_nolabel (hf : SplitLong.HelperFunctions)
    (ki : Cminortyping.known_idents) (env : Cminortyping.Typenv)
    (cond : Cminor.Expr) (id : Ident) (ifso ifnot : Cminor.Expr)
    (kont stmt : CminorSel.Stmt)
    (hconvert : @Selection.if_conversion_base _ hf _ _ ki env cond id
      ifso ifnot kont = some stmt) : nolabel' stmt := by
  unfold Selection.if_conversion_base at hconvert
  dsimp only at hconvert
  split at hconvert
  · cases hconvert
    intro lbl k
    rfl
  · simp at hconvert

/-- `Selectionproof.if_conversion_nolabel`. -/
theorem if_conversion_nolabel (hf : SplitLong.HelperFunctions)
    (ki : Cminortyping.known_idents) (env : Cminortyping.Typenv)
    (cond : Cminor.Expr) (ifso ifnot : Cminor.Stmt)
    (kont stmt : CminorSel.Stmt)
    (hconvert : @Selection.if_conversion _ hf _ _ ki env cond ifso ifnot
      kont = some stmt) :
    nolabel ifso ∧ nolabel ifnot ∧ nolabel' stmt := by
  unfold Selection.if_conversion at hconvert
  cases hso : Selection.classify_stmt ifso <;>
    cases hnot : Selection.classify_stmt ifnot <;>
    simp only [hso, hnot] at hconvert
  all_goals try { simp at hconvert }
  all_goals try {
    exact ⟨classify_stmt_nolabel ifso
        (by rw [hso]; intro h; cases h),
      classify_stmt_nolabel ifnot (by rw [hnot]; intro h; cases h),
      if_conversion_base_nolabel hf ki env cond _ _ _ kont stmt hconvert⟩ }
  split at hconvert
  · exact ⟨classify_stmt_nolabel ifso
        (by rw [hso]; intro h; cases h),
      classify_stmt_nolabel ifnot (by rw [hnot]; intro h; cases h),
      if_conversion_base_nolabel hf ki env cond _ _ _ kont stmt hconvert⟩
  · simp at hconvert

omit [Selection.IfConversionHeuristic] in
/-- `Selectionproof.sel_builtin_nolabel`. -/
theorem sel_builtin_nolabel (hf : SplitLong.HelperFunctions)
    (dst : Option Ident) (ef : ExternalFunction) (args : List Cminor.Expr) :
    nolabel' (@Selection.sel_builtin _ hf _ dst ef args) := by
  intro lbl k
  cases ef <;> try rfl
  case EF_builtin name sg =>
    cases hlookup : lookup_builtin_function name sg with
    | none => simp [Selection.sel_builtin, hlookup,
        Selection.sel_builtin_default, CminorSel.find_label]
    | some bf =>
        cases dst with
        | none => simp [Selection.sel_builtin, hlookup, Selection.Sno_op,
            CminorSel.find_label]
        | some id =>
            cases hknown : Selection.sel_known_builtin bf
                (Selection.sel_exprlist args) <;>
              simp [Selection.sel_builtin, hlookup, hknown,
                Selection.sel_builtin_default, CminorSel.find_label]


/-- `Selectionproof.find_label_commut`. -/
theorem find_label_commut
    (prog cunit : Cminor.program) [hf : SplitLong.HelperFunctions]
    (ki : Cminortyping.known_idents) (env : Cminortyping.Typenv)
    (lbl : Cminor.Label) (s : Cminor.Stmt) (kont : CminorSel.Stmt)
    (k : Cminor.Cont) (s' : CminorSel.Stmt) (k' : CminorSel.Cont)
    (hcont : match_cont prog cunit hf ki env k k')
    (hsel : Selection.sel_stmt (prog_defmap cunit) ki env s kont = .ok s') :
    match Cminor.find_label lbl s k, CminorSel.find_label lbl s' k' with
    | none, none => True
    | some (s₁, k₁), some (s₁', k₁') =>
        (∃ kont₁, (Selection.sel_stmt (prog_defmap cunit) ki env s₁ kont₁ = .ok s₁' ∧
          match_cont prog cunit hf ki env k₁ k₁'))
    | _, _ => False := by
  induction s generalizing kont k s' k' with
  | Sskip => simp [Selection.sel_stmt] at hsel; subst s'; simp [Cminor.find_label, CminorSel.find_label]
  | Sassign id rhs => simp [Selection.sel_stmt] at hsel; subst s'; simp [Cminor.find_label, CminorSel.find_label]
  | Sstore chunk addr rhs =>
      simp only [Selection.sel_stmt, Res.ok.injEq] at hsel
      subst s'
      simp only [Cminor.find_label]
      unfold Selection.store
      cases SelectOp.addressing chunk (Selection.sel_expr addr)
      simp [CminorSel.find_label]
  | Scall dst sg fn args =>
      simp only [Selection.sel_stmt, Res.ok.injEq] at hsel
      subst s'
      simp [Cminor.find_label]
      cases hclass : Selection.classify_call (prog_defmap cunit) fn with
      | Call_default => simp [CminorSel.find_label]
      | Call_imm id => simp [CminorSel.find_label]
      | Call_builtin ef =>
          have hn := sel_builtin_nolabel hf dst ef args
          rw [hn lbl k']
          exact True.intro
  | Stailcall sg fn args =>
      simp only [Selection.sel_stmt, Res.ok.injEq] at hsel
      subst s'
      simp [Cminor.find_label]
      cases hclass : Selection.classify_call (prog_defmap cunit) fn <;>
        simp [CminorSel.find_label]
  | Sbuiltin dst ef args =>
      simp only [Selection.sel_stmt, Res.ok.injEq] at hsel
      subst s'
      simp only [Cminor.find_label]
      have hn := sel_builtin_nolabel hf dst ef args
      rw [hn lbl k']
      exact True.intro
  | Sseq first second ihFirst ihSecond =>
      simp only [Selection.sel_stmt] at hsel
      obtain ⟨second', hsecond, hrest⟩ := Res.bind_inversion hsel
      obtain ⟨first', hfirst, hret⟩ := Res.bind_inversion hrest
      change Res.ok (.Sseq first' second') = Res.ok s' at hret
      cases hret
      have hc : match_cont prog cunit hf ki env (.Kseq second k)
          (.Kseq second' k') := .match_cont_seq cunit hf ki env second kont
            second' k k' hsecond hcont
      have h₁ := ihFirst second' (.Kseq second k) first' (.Kseq second' k') hc hfirst
      simp only [Cminor.find_label, CminorSel.find_label]
      cases hs : Cminor.find_label lbl first (.Kseq second k) with
      | none =>
          cases hts : CminorSel.find_label lbl first' (.Kseq second' k') with
          | none =>
              simp only [hs, hts] at h₁
              exact ihSecond kont k second' k' hcont hsecond
          | some pair => simp [hs, hts] at h₁
      | some pair =>
          cases hts : CminorSel.find_label lbl first' (.Kseq second' k') with
          | none => simp [hs, hts] at h₁
          | some tpair =>
              simpa [hs, hts] using h₁
  | Sifthenelse cond ifso ifnot ihSo ihNot =>
      cases hconvert : Selection.if_conversion ki env cond ifso ifnot kont with
      | some converted =>
          simp only [Selection.sel_stmt, hconvert, Res.ok.injEq] at hsel
          subst s'
          obtain ⟨hso, hnot, htarget⟩ :=
            if_conversion_nolabel hf ki env cond ifso ifnot kont converted hconvert
          simp only [Cminor.find_label]
          rw [hso lbl k, hnot lbl k, htarget lbl k']
          exact True.intro
      | none =>
          simp only [Selection.sel_stmt, hconvert] at hsel
          obtain ⟨ifso', hselSo, hrest⟩ := Res.bind_inversion hsel
          obtain ⟨ifnot', hselNot, hret⟩ := Res.bind_inversion hrest
          change Res.ok (.Sifthenelse
            (Selection.condexpr_of_expr (Selection.sel_expr cond)) ifso' ifnot') =
              Res.ok s' at hret
          cases hret
          have hso := ihSo kont k ifso' k' hcont hselSo
          simp only [Cminor.find_label, CminorSel.find_label]
          cases hs : Cminor.find_label lbl ifso k with
          | none =>
              cases hts : CminorSel.find_label lbl ifso' k' with
              | none =>
                  simp only [hs, hts] at hso
                  exact ihNot kont k ifnot' k' hcont hselNot
              | some pair => simp [hs, hts] at hso
          | some pair =>
              cases hts : CminorSel.find_label lbl ifso' k' with
              | none => simp [hs, hts] at hso
              | some tpair => simpa [hs, hts] using hso
  | Sloop body ih =>
      simp only [Selection.sel_stmt] at hsel
      obtain ⟨body', hbody, hret⟩ := Res.bind_inversion hsel
      change Res.ok (.Sloop body') = Res.ok s' at hret
      cases hret
      have hloop : Selection.sel_stmt (prog_defmap cunit) ki env
          (.Sloop body) .Sskip = .ok (.Sloop body') := by
        simp [Selection.sel_stmt, hbody]
      have hc : match_cont prog cunit hf ki env
          (.Kseq (.Sloop body) k) (.Kseq (.Sloop body') k') :=
        .match_cont_seq cunit hf ki env (.Sloop body) .Sskip
          (.Sloop body') k k' hloop hcont
      simpa [Cminor.find_label, CminorSel.find_label] using
        ih .Sskip (.Kseq (.Sloop body) k) body'
          (.Kseq (.Sloop body') k') hc hbody
  | Sblock body ih =>
      simp only [Selection.sel_stmt] at hsel
      obtain ⟨body', hbody, hret⟩ := Res.bind_inversion hsel
      change Res.ok (.Sblock body') = Res.ok s' at hret
      cases hret
      have hc : match_cont prog cunit hf ki env (.Kblock k) (.Kblock k') :=
        .match_cont_block cunit hf ki env k k' hcont
      simpa [Cminor.find_label, CminorSel.find_label] using
        ih kont (.Kblock k) body' (.Kblock k') hc hbody
  | Sexit depth => simp [Selection.sel_stmt] at hsel; subst s'; simp [Cminor.find_label, CminorSel.find_label]
  | Sswitch isLong arg cases default =>
      cases isLong with
      | false =>
          cases hvalid : validate_switch I32.modulus default cases
              (compile_switch I32.modulus default cases) with
          | false => simp [Selection.sel_stmt, hvalid] at hsel
          | true =>
              simp only [Selection.sel_stmt, hvalid, if_true,
                Res.ok.injEq] at hsel
              subst s'
              simp [Cminor.find_label, CminorSel.find_label]
      | true =>
          cases hvalid : validate_switch I64.modulus default cases
              (compile_switch I64.modulus default cases) with
          | false => simp [Selection.sel_stmt, hvalid] at hsel
          | true =>
              simp only [Selection.sel_stmt, hvalid, if_true,
                Res.ok.injEq] at hsel
              subst s'
              simp [Cminor.find_label, CminorSel.find_label]
  | Sreturn result =>
      cases result with
      | none =>
          simp only [Selection.sel_stmt, Res.ok.injEq] at hsel
          subst s'
          simp [Cminor.find_label, CminorSel.find_label]
      | some value =>
          simp only [Selection.sel_stmt, Res.ok.injEq] at hsel
          subst s'
          simp [Cminor.find_label, CminorSel.find_label]
  | Slabel label body ih =>
      simp only [Selection.sel_stmt] at hsel
      obtain ⟨body', hbody, hret⟩ := Res.bind_inversion hsel
      change Res.ok (.Slabel label body') = Res.ok s' at hret
      cases hret
      by_cases heq : lbl = label
      · simp [Cminor.find_label, CminorSel.find_label, heq]
        exact ⟨⟨kont, hbody⟩, hcont⟩
      · simpa [Cminor.find_label, CminorSel.find_label, heq] using
          ih kont k body' k' hcont hbody
  | Sgoto label => simp [Selection.sel_stmt] at hsel; subst s'; simp [Cminor.find_label, CminorSel.find_label]

end IfConversionLabels

/-! ## Simulation diagram -/

/-- `Selectionproof.measure`. -/
def measure : Cminor.State → Nat
  | .Callstate _ _ _ _ => 0
  | .State _ _ _ _ _ _ => 1
  | .Returnstate _ _ _ => 2



section Simulation

variable [ExternalCalls] [SelectOp.SymbolRelocationOracle] [CompilerOptions]
  [Selection.IfConversionHeuristic]
variable (prog : Cminor.program) (tprog : CminorSel.program)
variable (TRANSF : Selectionproof.match_prog prog tprog)

include TRANSF

private abbrev targetGe := Genv.globalenv tprog

omit [ExternalCalls] [SelectOp.SymbolRelocationOracle] [CompilerOptions]
  [Selection.IfConversionHeuristic] TRANSF in
private theorem map_eventually
    {G S : Type} {step : G → S → Trace → S → Prop}
    {finalState : S → Int32 → Prop} {ge : G} {n : Nat} {s : S}
    {P₁ P₂ : S → Prop}
    (hevent : Smallstep.Eventually step finalState ge n s P₁)
    (himp : ∀ state, P₁ state → P₂ state) :
    Smallstep.Eventually step finalState ge n s P₂ := by
  induction hevent with
  | now state _ hp => exact .now state P₂ (himp state hp)
  | later n state _ hfinal hsilent hnext ih =>
      exact .later n state P₂ hfinal hsilent
        (fun trace state' hstep => ih trace state' hstep himp)

/-- `Selectionproof.sel_step_correct`. -/
theorem sel_step_correct {source₁ : Cminor.State} {trace : Trace}
    {source₂ : Cminor.State}
    (hstep : Cminor.Step (sourceGe prog) source₁ trace source₂)
    {target₁ : CminorSel.State}
    (hmatch : match_states prog source₁ target₁)
    (hwt : Cminortyping.wt_state source₁) :
    (∃ target₂,
        Smallstep.Plus CminorSel.Step (targetGe tprog)
          target₁ trace target₂ ∧
        match_states prog source₂ target₂) ∨
    (measure source₂ < measure source₁ ∧ trace = E0 ∧
      match_states prog source₂ target₁) ∨
    (∃ target₂ n,
        CminorSel.Step (targetGe tprog) target₁ trace target₂ ∧
        eventually prog n source₂
          (fun source₃ => match_states prog source₃ target₂)) := by
  cases hstep with
  | step_skip_seq f s k sp e m =>
      cases hmatch with
      | match_state cunit hf _ tf _ kont _ ts tk _ _ _ te tm env hlink
          hhelpers hfun htype hstmt hcont henv hmem =>
          simp only [Selection.sel_stmt, Res.ok.injEq] at hstmt
          subst ts
          cases hcont with
          | match_cont_seq _ _ _ _ _ next translated _ targetK hsel hinner =>
              exact Or.inl ⟨.State tf translated targetK sp te tm,
                Smallstep.plus_one CminorSel.Step
                  (.step_skip_seq tf translated targetK sp te tm),
                .match_state cunit hf f tf s next k translated targetK sp
                  e m te tm env hlink hhelpers hfun htype hsel hinner henv
                  hmem⟩
          | match_cont_other _ _ _ _ _ _ hcall => cases hcall
  | step_skip_block f k sp e m =>
      cases hmatch with
      | match_state cunit hf _ tf _ kont _ ts tk _ _ _ te tm env hlink
          hhelpers hfun htype hstmt hcont henv hmem =>
          simp only [Selection.sel_stmt, Res.ok.injEq] at hstmt
          subst ts
          cases hcont with
          | match_cont_block _ _ _ _ _ targetK hinner =>
              exact Or.inl ⟨.State tf .Sskip targetK sp te tm,
                Smallstep.plus_one CminorSel.Step
                  (.step_skip_block tf targetK sp te tm),
                match_states_skip prog hlink hhelpers hfun htype hinner
                  henv hmem⟩
          | match_cont_other _ _ _ _ _ _ hcall => cases hcall
  | step_skip_call f k stackBlock e m sourceM hcall hfree =>
      cases hmatch with
      | match_state cunit hf _ tf _ kont _ ts tk _ _ _ te tm env hlink
          hhelpers hfun htype hstmt hcont henv hmem =>
          simp only [Selection.sel_stmt, Res.ok.injEq] at hstmt
          subst ts
          obtain ⟨hcallMatch, htargetCall⟩ :=
            match_is_call_cont prog hcont hcall
          obtain ⟨targetM, hfreeTarget, hmemTarget⟩ :=
            Mem.free_parallel_extends hmem hfree
          have hstack : tf.fn_stackspace = f.fn_stackspace :=
            stackspace_function_translated (prog_defmap cunit) hf f tf hfun
          have hfreeTarget' :
              Mem.free tm stackBlock 0 tf.fn_stackspace = some targetM := by
            rw [hstack]
            exact hfreeTarget
          exact Or.inl ⟨.Returnstate .Vundef tk targetM,
            Smallstep.plus_one CminorSel.Step
              (.step_skip_call tf tk stackBlock te tm targetM htargetCall
                hfreeTarget'),
            .match_returnstate .Vundef .Vundef k tk sourceM targetM
              hcallMatch (.lessdef_refl _) hmemTarget⟩
  | step_assign f id rhs k sp e m v heval =>
      cases hmatch with
      | match_state cunit hf _ tf _ kont _ ts tk _ _ _ te tm env hlink
          hhelpers hfun htype hstmt hcont henv hmem =>
          simp only [Selection.sel_stmt, Res.ok.injEq] at hstmt
          subst ts
          obtain ⟨v', heval', hval⟩ :=
            sel_expr_correct prog tprog TRANSF cunit hlink hhelpers heval
              (le := []) henv hmem
          exact Or.inl ⟨.State tf .Sskip tk sp (PTree.set id v' te) tm,
            Smallstep.plus_one CminorSel.Step
              (.step_assign tf id (Selection.sel_expr rhs) tk sp te tm v'
                heval'),
            match_states_skip prog hlink hhelpers hfun htype hcont
              (set_var_lessdef henv hval) hmem⟩
  | step_store f chunk addr rhs k sp e m vaddr v sourceM haddr hrhs hstore =>
      cases hmatch with
      | match_state cunit hf _ tf _ kont _ ts tk _ _ _ te tm env hlink
          hhelpers hfun htype hstmt hcont henv hmem =>
          simp only [Selection.sel_stmt, Res.ok.injEq] at hstmt
          subst ts
          obtain ⟨vaddr', haddr', haddrLess⟩ :=
            sel_expr_correct prog tprog TRANSF cunit hlink hhelpers haddr
              (le := []) henv hmem
          obtain ⟨v', hrhs', hvalLess⟩ :=
            sel_expr_correct prog tprog TRANSF cunit hlink hhelpers hrhs
              (le := []) henv hmem
          obtain ⟨targetM, hstoreTarget, hmemTarget⟩ :=
            Mem.storev_extends hmem hstore haddrLess hvalLess
          exact Or.inl ⟨.State tf .Sskip tk sp te targetM,
            Smallstep.plus_one CminorSel.Step
              (eval_store tprog haddr' hrhs' hstoreTarget),
            match_states_skip prog hlink hhelpers hfun htype hcont henv
              hmemTarget⟩
  | step_call f dst sg fn args k sp e m vf vargs fd hfn hargs hfind hsig =>
      cases hmatch with
      | match_state cunit hf _ tf _ kont _ ts tk _ _ _ te tm env hlink
          hhelpers hfun htype hstmt hcont henv hmem =>
          have hclass := classify_call_correct prog cunit hlink hfn hfind
          cases hkind : Selection.classify_call (prog_defmap cunit) fn with
          | Call_default =>
              rw [hkind] at hclass
              simp only [Selection.sel_stmt, hkind, Res.ok.injEq] at hstmt
              subst ts
              obtain ⟨vf', hfn', hvf⟩ :=
                sel_expr_correct prog tprog TRANSF cunit hlink hhelpers hfn
                  (le := []) henv hmem
              obtain ⟨vargs', hargs', hvargs⟩ :=
                sel_exprlist_correct prog tprog TRANSF cunit hlink hhelpers
                  hargs (le := []) henv hmem
              obtain ⟨targetUnit, targetFd, hfind', hfd, htargetLink⟩ :=
                functions_translated prog tprog TRANSF hfind hvf
              have hsig' : CminorSel.funsig targetFd = sg :=
                (sig_function_translated hfd).trans hsig
              let targetCont : CminorSel.Cont := .Kcall dst tf sp te tk
              refine Or.inl ⟨.Callstate targetFd vargs' targetCont tm,
                Smallstep.plus_one CminorSel.Step ?_, ?_⟩
              · exact .step_call tf dst sg (.inl (Selection.sel_expr fn))
                  (Selection.sel_exprlist args) tk sp te tm vf' vargs'
                  targetFd (.eval_eos_e [] _ _ hfn') hargs' hfind' hsig'
              · exact .match_callstate targetUnit fd targetFd vargs vargs'
                  (.Kcall dst f sp e k) targetCont m tm htargetLink hfd
                  (.match_cont_call cunit hf env dst f sp e k tf te tk
                    hlink hhelpers hfun htype hcont henv)
                  hvargs hmem
          | Call_imm id =>
              rw [hkind] at hclass
              obtain ⟨block, hsymbol, hvf⟩ := hclass
              simp only [Selection.sel_stmt, hkind, Res.ok.injEq] at hstmt
              subst ts
              obtain ⟨vargs', hargs', hvargs⟩ :=
                sel_exprlist_correct prog tprog TRANSF cunit hlink hhelpers
                  hargs (le := []) henv hmem
              obtain ⟨targetUnit, targetFd, hfind', hfd, htargetLink⟩ :=
                functions_translated prog tprog TRANSF hfind
                  (.lessdef_refl vf)
              have hsig' : CminorSel.funsig targetFd = sg :=
                (sig_function_translated hfd).trans hsig
              have hsymbol' :
                  Genv.find_symbol (targetGe tprog) id = some block := by
                rw [symbols_preserved prog tprog TRANSF id]
                exact hsymbol
              have hfn' : CminorSel.EvalExprOrSymbol (targetGe tprog) sp te
                  tm [] (.inr id) vf := by
                subst vf
                exact .eval_eos_s [] id block hsymbol'
              let targetCont : CminorSel.Cont := .Kcall dst tf sp te tk
              refine Or.inl ⟨.Callstate targetFd vargs' targetCont tm,
                Smallstep.plus_one CminorSel.Step ?_, ?_⟩
              · exact .step_call tf dst sg (.inr id)
                  (Selection.sel_exprlist args) tk sp te tm vf vargs'
                  targetFd hfn' hargs' hfind' hsig'
              · exact .match_callstate targetUnit fd targetFd vargs vargs'
                  (.Kcall dst f sp e k) targetCont m tm htargetLink hfd
                  (.match_cont_call cunit hf env dst f sp e k tf te tk
                    hlink hhelpers hfun htype hcont henv)
                  hvargs hmem
          | Call_builtin ef =>
              rw [hkind] at hclass
              subst fd
              simp only [Selection.sel_stmt, hkind, Res.ok.injEq] at hstmt
              subst ts
              exact Or.inr (Or.inl ⟨by simp [measure], rfl,
                .match_builtin_1 cunit hf ef vargs dst f sp e k m args tf te
                  tk tm env hlink hhelpers hfun htype hcont hargs henv hmem⟩)
  | step_tailcall f sg fn args k stackBlock e m vf vargs fd sourceM hfn
      hargs hfind hsig hfree =>
      cases hmatch with
      | match_state cunit hf _ tf _ kont _ ts tk _ _ _ te tm env hlink
          hhelpers hfun htype hstmt hcont henv hmem =>
          obtain ⟨targetM, hfreeTarget, hmemTarget⟩ :=
            Mem.free_parallel_extends hmem hfree
          have hstack : tf.fn_stackspace = f.fn_stackspace :=
            stackspace_function_translated (prog_defmap cunit) hf f tf hfun
          have hfreeTarget' :
              Mem.free tm stackBlock 0 tf.fn_stackspace = some targetM := by
            rw [hstack]
            exact hfreeTarget
          obtain ⟨vargs', hargs', hvargs⟩ :=
            sel_exprlist_correct prog tprog TRANSF cunit hlink hhelpers
              hargs (le := []) henv hmem
          have hclass := classify_call_correct prog cunit hlink hfn hfind
          cases hkind : Selection.classify_call (prog_defmap cunit) fn with
          | Call_default =>
              rw [hkind] at hclass
              simp only [Selection.sel_stmt, hkind, Res.ok.injEq] at hstmt
              subst ts
              obtain ⟨vf', hfn', hvf⟩ :=
                sel_expr_correct prog tprog TRANSF cunit hlink hhelpers hfn
                  (le := []) henv hmem
              obtain ⟨targetUnit, targetFd, hfind', hfd, htargetLink⟩ :=
                functions_translated prog tprog TRANSF hfind hvf
              have hsig' : CminorSel.funsig targetFd = sg :=
                (sig_function_translated hfd).trans hsig
              refine Or.inl ⟨.Callstate targetFd vargs'
                  (CminorSel.call_cont tk) targetM,
                Smallstep.plus_one CminorSel.Step ?_, ?_⟩
              · exact .step_tailcall tf sg (.inl (Selection.sel_expr fn))
                  (Selection.sel_exprlist args) tk stackBlock te tm vf'
                  vargs' targetFd targetM (.eval_eos_e [] _ _ hfn') hargs'
                  hfind' hsig' hfreeTarget'
              · exact .match_callstate targetUnit fd targetFd vargs vargs'
                  (Cminor.call_cont k) (CminorSel.call_cont tk) sourceM
                  targetM htargetLink hfd (call_cont_commut prog hcont)
                  hvargs hmemTarget
          | Call_imm id =>
              rw [hkind] at hclass
              obtain ⟨block, hsymbol, hvf⟩ := hclass
              simp only [Selection.sel_stmt, hkind, Res.ok.injEq] at hstmt
              subst ts
              obtain ⟨targetUnit, targetFd, hfind', hfd, htargetLink⟩ :=
                functions_translated prog tprog TRANSF hfind
                  (.lessdef_refl vf)
              have hsig' : CminorSel.funsig targetFd = sg :=
                (sig_function_translated hfd).trans hsig
              have hsymbol' :
                  Genv.find_symbol (targetGe tprog) id = some block := by
                rw [symbols_preserved prog tprog TRANSF id]
                exact hsymbol
              have hfn' : CminorSel.EvalExprOrSymbol (targetGe tprog)
                  (.Vptr stackBlock POfs.zero) te tm [] (.inr id) vf := by
                subst vf
                exact .eval_eos_s [] id block hsymbol'
              refine Or.inl ⟨.Callstate targetFd vargs'
                  (CminorSel.call_cont tk) targetM,
                Smallstep.plus_one CminorSel.Step ?_, ?_⟩
              · exact .step_tailcall tf sg (.inr id)
                  (Selection.sel_exprlist args) tk stackBlock te tm vf
                  vargs' targetFd targetM hfn' hargs' hfind' hsig'
                  hfreeTarget'
              · exact .match_callstate targetUnit fd targetFd vargs vargs'
                  (Cminor.call_cont k) (CminorSel.call_cont tk) sourceM
                  targetM htargetLink hfd (call_cont_commut prog hcont)
                  hvargs hmemTarget
          | Call_builtin ef =>
              rw [hkind] at hclass
              simp only [Selection.sel_stmt, hkind, Res.ok.injEq] at hstmt
              subst ts
              obtain ⟨vf', hfn', hvf⟩ :=
                sel_expr_correct prog tprog TRANSF cunit hlink hhelpers hfn
                  (le := []) henv hmem
              obtain ⟨targetUnit, targetFd, hfind', hfd, htargetLink⟩ :=
                functions_translated prog tprog TRANSF hfind hvf
              have hsig' : CminorSel.funsig targetFd = sg :=
                (sig_function_translated hfd).trans hsig
              refine Or.inl ⟨.Callstate targetFd vargs'
                  (CminorSel.call_cont tk) targetM,
                Smallstep.plus_one CminorSel.Step ?_, ?_⟩
              · exact .step_tailcall tf sg (.inl (Selection.sel_expr fn))
                  (Selection.sel_exprlist args) tk stackBlock te tm vf'
                  vargs' targetFd targetM (.eval_eos_e [] _ _ hfn') hargs'
                  hfind' hsig' hfreeTarget'
              · exact .match_callstate targetUnit fd targetFd vargs vargs'
                  (Cminor.call_cont k) (CminorSel.call_cont tk) sourceM
                  targetM htargetLink hfd (call_cont_commut prog hcont)
                  hvargs hmemTarget
  | step_builtin f dst ef args k sp e m vargs trace vres sourceM hargs hext =>
      cases hmatch with
      | match_state cunit hf _ tf _ kont _ ts tk _ _ _ te tm env hlink
          hhelpers hfun htype hstmt hcont henv hmem =>
          simp only [Selection.sel_stmt, Res.ok.injEq] at hstmt
          subst ts
          obtain ⟨te', targetM, hsteps, henv', hmem'⟩ :=
            sel_builtin_correct prog tprog TRANSF cunit hlink hhelpers
              hargs hext henv hmem
          exact Or.inl ⟨.State tf .Sskip tk sp te' targetM, hsteps,
            match_states_skip prog hlink hhelpers hfun htype hcont henv'
              hmem'⟩
  | step_seq f first second k sp e m =>
      cases hmatch with
      | match_state cunit hf _ tf _ kont _ ts tk _ _ _ te tm env hlink
          hhelpers hfun htype hstmt hcont henv hmem =>
          simp only [Selection.sel_stmt] at hstmt
          obtain ⟨second', hsecond, hrest⟩ := Res.bind_inversion hstmt
          obtain ⟨first', hfirst, hret⟩ := Res.bind_inversion hrest
          change Res.ok (.Sseq first' second') = Res.ok ts at hret
          cases hret
          exact Or.inl ⟨.State tf first' (.Kseq second' tk) sp te tm,
            Smallstep.plus_one CminorSel.Step
              (.step_seq tf first' second' tk sp te tm),
            .match_state cunit hf f tf first second' (.Kseq second k)
              first' (.Kseq second' tk) sp e m te tm env hlink hhelpers
              hfun htype hfirst
              (.match_cont_seq cunit hf (Selection.known_id f) env second
                kont second' k tk hsecond hcont)
              henv hmem⟩
  | step_ifthenelse f cond ifso ifnot k sp e m v b heval hbool =>
      cases hmatch with
      | match_state cunit hf _ tf _ kont _ ts tk _ _ _ te tm env hlink
          hhelpers hfun htype hstmt hcont henv hmem =>
          cases hconvert : @Selection.if_conversion _ hf _ _
              (Selection.known_id f) env cond ifso ifnot kont with
          | some converted =>
              simp only [Selection.sel_stmt, hconvert, Res.ok.injEq] at hstmt
              subst ts
              cases hwt with
              | wt_normal_state _ _ _ _ _ _ typedEnv hwtFun hwtStmt
                  hwtCont hwtEnv hdef =>
                  cases hwtFun with
                  | intro htype' hparams hbody =>
                      rw [htype] at htype'
                      cases htype'
                      cases hwtStmt with
                      | wt_Sifthenelse _ _ _ hwtCond hwtSo hwtNot =>
                          obtain ⟨n, sourceEnv, targetEnv, htargetStep,
                              hevent, henv'⟩ :=
                            if_conversion_correct prog tprog TRANSF cunit
                              hlink hhelpers (k := k) (tf := tf) (tk := tk)
                              hconvert hdef hwtEnv hwtSo hwtNot heval hbool
                              henv hmem
                          let target₂ : CminorSel.State :=
                            .State tf .Sskip tk sp targetEnv tm
                          refine Or.inr (Or.inr ⟨target₂, n, htargetStep, ?_⟩)
                          apply map_eventually hevent
                          intro state hstate
                          subst state
                          exact match_states_skip prog hlink hhelpers hfun
                            htype hcont henv' hmem
          | none =>
              simp only [Selection.sel_stmt, hconvert] at hstmt
              obtain ⟨ifso', hso, hrest⟩ := Res.bind_inversion hstmt
              obtain ⟨ifnot', hnot, hret⟩ := Res.bind_inversion hrest
              change Res.ok (.Sifthenelse
                (Selection.condexpr_of_expr (Selection.sel_expr cond))
                ifso' ifnot') = Res.ok ts at hret
              cases hret
              obtain ⟨v', heval', hval⟩ :=
                sel_expr_correct prog tprog TRANSF cunit hlink hhelpers heval
                  (le := []) henv hmem
              have hbool' : Val.bool_of_val v' b := by
                cases hbool with
                | bool_of_val_int n =>
                    cases hval with
                    | lessdef_refl _ => exact .bool_of_val_int n
              have hcond := eval_condexpr_of_expr tprog heval' hbool'
              cases b with
              | false =>
                  exact Or.inl ⟨.State tf ifnot' tk sp te tm,
                    Smallstep.plus_one CminorSel.Step
                      (.step_ifthenelse tf
                        (Selection.condexpr_of_expr
                          (Selection.sel_expr cond))
                        ifso' ifnot' tk sp te tm false hcond),
                    .match_state cunit hf f tf ifnot kont k ifnot' tk sp e
                      m te tm env hlink hhelpers hfun htype hnot hcont henv
                      hmem⟩
              | true =>
                  exact Or.inl ⟨.State tf ifso' tk sp te tm,
                    Smallstep.plus_one CminorSel.Step
                      (.step_ifthenelse tf
                        (Selection.condexpr_of_expr
                          (Selection.sel_expr cond))
                        ifso' ifnot' tk sp te tm true hcond),
                    .match_state cunit hf f tf ifso kont k ifso' tk sp e m
                      te tm env hlink hhelpers hfun htype hso hcont henv
                      hmem⟩
  | step_loop f body k sp e m =>
      cases hmatch with
      | match_state cunit hf _ tf _ kont _ ts tk _ _ _ te tm env hlink
          hhelpers hfun htype hstmt hcont henv hmem =>
          simp only [Selection.sel_stmt] at hstmt
          obtain ⟨body', hbody, hret⟩ := Res.bind_inversion hstmt
          change Res.ok (.Sloop body') = Res.ok ts at hret
          cases hret
          have hloop : Selection.sel_stmt (prog_defmap cunit)
              (Selection.known_id f) env (.Sloop body) .Sskip =
              .ok (.Sloop body') := by
            simp [Selection.sel_stmt, hbody]
          exact Or.inl ⟨.State tf body' (.Kseq (.Sloop body') tk) sp te tm,
            Smallstep.plus_one CminorSel.Step
              (.step_loop tf body' tk sp te tm),
            .match_state cunit hf f tf body .Sskip (.Kseq (.Sloop body) k)
              body' (.Kseq (.Sloop body') tk) sp e m te tm env hlink
              hhelpers hfun htype hbody
              (.match_cont_seq cunit hf (Selection.known_id f) env
                (.Sloop body) .Sskip (.Sloop body') k tk hloop hcont)
              henv hmem⟩
  | step_block f body k sp e m =>
      cases hmatch with
      | match_state cunit hf _ tf _ kont _ ts tk _ _ _ te tm env hlink
          hhelpers hfun htype hstmt hcont henv hmem =>
          simp only [Selection.sel_stmt] at hstmt
          obtain ⟨body', hbody, hret⟩ := Res.bind_inversion hstmt
          change Res.ok (.Sblock body') = Res.ok ts at hret
          cases hret
          exact Or.inl ⟨.State tf body' (.Kblock tk) sp te tm,
            Smallstep.plus_one CminorSel.Step
              (.step_block tf body' tk sp te tm),
            .match_state cunit hf f tf body kont (.Kblock k) body'
              (.Kblock tk) sp e m te tm env hlink hhelpers hfun htype hbody
              (.match_cont_block cunit hf (Selection.known_id f) env k tk
                hcont)
              henv hmem⟩
  | step_exit_seq f depth skipped k sp e m =>
      cases hmatch with
      | match_state cunit hf _ tf _ kont _ ts tk _ _ _ te tm env hlink
          hhelpers hfun htype hstmt hcont henv hmem =>
          simp only [Selection.sel_stmt, Res.ok.injEq] at hstmt
          subst ts
          cases hcont with
          | match_cont_seq _ _ _ _ _ next translated _ targetK hsel hinner =>
              exact Or.inl ⟨.State tf (.Sexit depth) targetK sp te tm,
                Smallstep.plus_one CminorSel.Step
                  (.step_exit_seq tf depth translated targetK sp te tm),
                .match_state cunit hf f tf (.Sexit depth) .Sskip k
                  (.Sexit depth) targetK sp e m te tm env hlink hhelpers
                  hfun htype rfl hinner henv hmem⟩
          | match_cont_other _ _ _ _ _ _ hcall => cases hcall
  | step_exit_block_0 f k sp e m =>
      cases hmatch with
      | match_state cunit hf _ tf _ kont _ ts tk _ _ _ te tm env hlink
          hhelpers hfun htype hstmt hcont henv hmem =>
          simp only [Selection.sel_stmt, Res.ok.injEq] at hstmt
          subst ts
          cases hcont with
          | match_cont_block _ _ _ _ _ targetK hinner =>
              exact Or.inl ⟨.State tf .Sskip targetK sp te tm,
                Smallstep.plus_one CminorSel.Step
                  (.step_exit_block_0 tf targetK sp te tm),
                match_states_skip prog hlink hhelpers hfun htype hinner
                  henv hmem⟩
          | match_cont_other _ _ _ _ _ _ hcall => cases hcall
  | step_exit_block_succ f depth k sp e m =>
      cases hmatch with
      | match_state cunit hf _ tf _ kont _ ts tk _ _ _ te tm env hlink
          hhelpers hfun htype hstmt hcont henv hmem =>
          simp only [Selection.sel_stmt, Res.ok.injEq] at hstmt
          subst ts
          cases hcont with
          | match_cont_block _ _ _ _ _ targetK hinner =>
              exact Or.inl ⟨.State tf (.Sexit depth) targetK sp te tm,
                Smallstep.plus_one CminorSel.Step
                  (.step_exit_block_succ tf depth targetK sp te tm),
                .match_state cunit hf f tf (.Sexit depth) .Sskip k
                  (.Sexit depth) targetK sp e m te tm env hlink hhelpers
                  hfun htype rfl hinner henv hmem⟩
          | match_cont_other _ _ _ _ _ _ hcall => cases hcall
  | step_switch f isLong arg cases default k sp e m v n heval harg =>
      cases hmatch with
      | match_state cunit hf _ tf _ kont _ ts tk _ _ _ te tm env hlink
          hhelpers hfun htype hstmt hcont henv hmem =>
          cases harg with
          | switch_argument_32 value =>
              cases hvalid : validate_switch I32.modulus default cases
                  (compile_switch I32.modulus default cases) with
              | false => simp [Selection.sel_stmt, hvalid] at hstmt
              | true =>
                  simp only [Selection.sel_stmt, hvalid, if_true,
                    Res.ok.injEq] at hstmt
                  subst ts
                  obtain ⟨v', heval', hval⟩ :=
                    sel_expr_correct prog tprog TRANSF cunit hlink hhelpers
                      heval (le := []) henv hmem
                  cases hval with
                  | lessdef_refl _ =>
                      have hexit := sel_switch_int_correct tprog hvalid heval'
                      exact Or.inl ⟨.State tf
                          (.Sexit (switch_target (I32.unsigned value)
                            default cases)) tk sp te tm,
                        Smallstep.plus_one CminorSel.Step
                          (.step_switch tf
                            (.XElet (Selection.sel_expr arg)
                              (Selection.sel_switch_int 0
                                (compile_switch I32.modulus default cases)))
                            tk sp te tm
                            (switch_target (I32.unsigned value) default cases)
                            hexit),
                        .match_state cunit hf f tf
                          (.Sexit (switch_target (I32.unsigned value)
                            default cases)) .Sskip k
                          (.Sexit (switch_target (I32.unsigned value)
                            default cases)) tk sp e m te tm env hlink
                          hhelpers hfun htype rfl hcont henv hmem⟩
          | switch_argument_64 value =>
              cases hvalid : validate_switch I64.modulus default cases
                  (compile_switch I64.modulus default cases) with
              | false => simp [Selection.sel_stmt, hvalid] at hstmt
              | true =>
                  simp only [Selection.sel_stmt, hvalid, if_true,
                    Res.ok.injEq] at hstmt
                  subst ts
                  obtain ⟨v', heval', hval⟩ :=
                    sel_expr_correct prog tprog TRANSF cunit hlink hhelpers
                      heval (le := []) henv hmem
                  cases hval with
                  | lessdef_refl _ =>
                      have hexit := sel_switch_long_correct tprog hvalid heval'
                      exact Or.inl ⟨.State tf
                          (.Sexit (switch_target (I64.unsigned value)
                            default cases)) tk sp te tm,
                        Smallstep.plus_one CminorSel.Step
                          (.step_switch tf
                            (.XElet (Selection.sel_expr arg)
                              (Selection.sel_switch_long 0
                                (compile_switch I64.modulus default cases)))
                            tk sp te tm
                            (switch_target (I64.unsigned value) default cases)
                            hexit),
                        .match_state cunit hf f tf
                          (.Sexit (switch_target (I64.unsigned value)
                            default cases)) .Sskip k
                          (.Sexit (switch_target (I64.unsigned value)
                            default cases)) tk sp e m te tm env hlink
                          hhelpers hfun htype rfl hcont henv hmem⟩
  | step_return_0 f k stackBlock e m sourceM hfree =>
      cases hmatch with
      | match_state cunit hf _ tf _ kont _ ts tk _ _ _ te tm env hlink
          hhelpers hfun htype hstmt hcont henv hmem =>
          simp only [Selection.sel_stmt, Res.ok.injEq] at hstmt
          subst ts
          obtain ⟨targetM, hfreeTarget, hmemTarget⟩ :=
            Mem.free_parallel_extends hmem hfree
          have hstack : tf.fn_stackspace = f.fn_stackspace :=
            stackspace_function_translated (prog_defmap cunit) hf f tf hfun
          have hfreeTarget' :
              Mem.free tm stackBlock 0 tf.fn_stackspace = some targetM := by
            rw [hstack]
            exact hfreeTarget
          exact Or.inl ⟨.Returnstate .Vundef (CminorSel.call_cont tk)
              targetM,
            Smallstep.plus_one CminorSel.Step
              (.step_return_0 tf tk stackBlock te tm targetM hfreeTarget'),
            .match_returnstate .Vundef .Vundef (Cminor.call_cont k)
              (CminorSel.call_cont tk) sourceM targetM
              (call_cont_commut prog hcont) (.lessdef_refl _)
              hmemTarget⟩
  | step_return_1 f arg k stackBlock e m v sourceM heval hfree =>
      cases hmatch with
      | match_state cunit hf _ tf _ kont _ ts tk _ _ _ te tm env hlink
          hhelpers hfun htype hstmt hcont henv hmem =>
          simp only [Selection.sel_stmt, Res.ok.injEq] at hstmt
          subst ts
          obtain ⟨targetM, hfreeTarget, hmemTarget⟩ :=
            Mem.free_parallel_extends hmem hfree
          have hstack : tf.fn_stackspace = f.fn_stackspace :=
            stackspace_function_translated (prog_defmap cunit) hf f tf hfun
          have hfreeTarget' :
              Mem.free tm stackBlock 0 tf.fn_stackspace = some targetM := by
            rw [hstack]
            exact hfreeTarget
          obtain ⟨v', heval', hval⟩ :=
            sel_expr_correct prog tprog TRANSF cunit hlink hhelpers heval
              (le := []) henv hmem
          exact Or.inl ⟨.Returnstate v' (CminorSel.call_cont tk) targetM,
            Smallstep.plus_one CminorSel.Step
              (.step_return_1 tf (Selection.sel_expr arg) tk stackBlock te
                tm v' targetM heval' hfreeTarget'),
            .match_returnstate v v' (Cminor.call_cont k)
              (CminorSel.call_cont tk) sourceM targetM
              (call_cont_commut prog hcont) hval hmemTarget⟩
  | step_label f lbl body k sp e m =>
      cases hmatch with
      | match_state cunit hf _ tf _ kont _ ts tk _ _ _ te tm env hlink
          hhelpers hfun htype hstmt hcont henv hmem =>
          simp only [Selection.sel_stmt] at hstmt
          obtain ⟨body', hbody, hret⟩ := Res.bind_inversion hstmt
          change Res.ok (.Slabel lbl body') = Res.ok ts at hret
          cases hret
          exact Or.inl ⟨.State tf body' tk sp te tm,
            Smallstep.plus_one CminorSel.Step
              (.step_label tf lbl body' tk sp te tm),
            .match_state cunit hf f tf body kont k body' tk sp e m te tm
              env hlink hhelpers hfun htype hbody hcont henv hmem⟩
  | step_goto f lbl k sp e m body sourceK hfind =>
      cases hmatch with
      | match_state cunit hf _ tf _ kont _ ts tk _ _ _ te tm env hlink
          hhelpers hfun htype hstmt hcont henv hmem =>
          simp only [Selection.sel_stmt, Res.ok.injEq] at hstmt
          subst ts
          have hfun' := hfun
          unfold Selection.sel_function at hfun'
          obtain ⟨typedEnv, htype', hrest⟩ := Res.bind_inversion hfun'
          rw [htype] at htype'
          cases htype'
          obtain ⟨targetBody, hbody, hret⟩ := Res.bind_inversion hrest
          have htargetBody : targetBody = tf.fn_body := by
            cases hret
            rfl
          subst targetBody
          have hcallMatch : match_cont prog cunit hf
              (Selection.known_id f) env (Cminor.call_cont k)
              (CminorSel.call_cont tk) :=
            .match_cont_other cunit hf (Selection.known_id f) env
              (Cminor.call_cont k) (CminorSel.call_cont tk)
              (call_cont_commut prog hcont)
          have hcomm := find_label_commut prog cunit
            (Selection.known_id f) env lbl f.fn_body .Sskip
            (Cminor.call_cont k) tf.fn_body (CminorSel.call_cont tk)
            hcallMatch hbody
          cases htarget : CminorSel.find_label lbl tf.fn_body
              (CminorSel.call_cont tk) with
          | none => simp [hfind, htarget] at hcomm
          | some pair =>
              rcases pair with ⟨targetBody, targetK⟩
              simp only [hfind, htarget] at hcomm
              obtain ⟨nextKont, hsel, hcont'⟩ := hcomm
              exact Or.inl ⟨.State tf targetBody targetK sp te tm,
                Smallstep.plus_one CminorSel.Step
                  (.step_goto tf lbl tk sp te tm targetBody targetK htarget),
                .match_state cunit hf f tf body nextKont sourceK targetBody
                  targetK sp e m te tm env hlink hhelpers hfun htype hsel
                  hcont' henv hmem⟩
  | step_internal_function f args k m sourceM stackBlock e hargsTyped
      halloc hsetEnv =>
      subst e
      cases hmatch with
      | match_callstate cunit _ targetFd _ targetArgs _ targetK _ targetM
          hlink hfun hcont hargs hmem =>
          obtain ⟨hf, hhelpers, htrans⟩ := hfun
          simp only [Selection.sel_fundef, transf_partial_fundef] at htrans
          obtain ⟨tf, hfun, hret⟩ := Res.bind_inversion htrans
          cases hret
          have hfunSaved := hfun
          unfold Selection.sel_function at hfun
          obtain ⟨env, htype, hrest⟩ := Res.bind_inversion hfun
          obtain ⟨body, hbody, hret⟩ := Res.bind_inversion hrest
          cases hret
          let tf : CminorSel.Function := {
            fn_sig := f.fn_sig
            fn_params := f.fn_params
            fn_vars := f.fn_vars
            fn_stackspace := f.fn_stackspace
            fn_body := body
          }
          obtain ⟨targetM', halloc', hmem'⟩ :=
            Mem.alloc_extends hmem halloc (lo₂ := 0)
              (hi₂ := f.fn_stackspace) (by omega) (by omega)
          have hargsTyped' :
              Val.has_argtype_list targetArgs f.fn_sig.sig_args :=
            Val.has_argtype_list_lessdef args f.fn_sig.sig_args targetArgs
              hargsTyped hargs
          let targetEnv := Cminor.set_locals f.fn_vars
            (Cminor.set_params targetArgs f.fn_params)
          refine Or.inl ⟨.State tf body targetK (.Vptr stackBlock POfs.zero)
              targetEnv targetM', Smallstep.plus_one CminorSel.Step ?_, ?_⟩
          · exact .step_internal_function tf targetArgs targetK targetM
              targetM' stackBlock targetEnv (by simpa using hargsTyped')
              (by simpa using halloc') rfl
          · exact .match_state cunit hf f tf f.fn_body .Sskip k body
              targetK (.Vptr stackBlock POfs.zero)
              (Cminor.set_locals f.fn_vars
                (Cminor.set_params args f.fn_params))
              sourceM targetEnv targetM' env hlink hhelpers
              (by simpa [tf] using hfunSaved) htype hbody
              (.match_cont_other cunit hf (Selection.known_id f) env k
                targetK hcont)
              (set_locals_lessdef (set_params_lessdef hargs) f.fn_vars) hmem'
  | step_external_function ef args k m trace value sourceM hext =>
      cases hmatch with
      | match_callstate cunit _ targetFd _ targetArgs _ targetK _ targetM
          hlink hfun hcont hargs hmem =>
          obtain ⟨hf, hhelpers, htrans⟩ := hfun
          simp only [Selection.sel_fundef, transf_partial_fundef] at htrans
          cases htrans
          obtain ⟨targetValue, targetM', hext', hvalue, hmem', _⟩ :=
            external_call_mem_extends ef (Genv.to_senv (sourceGe prog))
              args m trace value sourceM targetM targetArgs hext hmem hargs
          have hextTarget : external_call ef
              (Genv.to_senv (targetGe tprog)) targetArgs targetM trace
              targetValue targetM' :=
            external_call_symbols_preserved ef _ _ _ _ _ _ _
              (senv_preserved prog tprog TRANSF) hext'
          exact Or.inl ⟨.Returnstate targetValue targetK targetM',
            Smallstep.plus_one CminorSel.Step
              (.step_external_function ef targetArgs targetK targetM trace
                targetValue targetM' hextTarget),
            .match_returnstate value targetValue k targetK sourceM targetM'
              hcont hvalue hmem'⟩
      | match_builtin_1 cunit hf _ _ dst f sp e sourceK _ argExprs tf te
          targetK targetM env hlink hhelpers hfun htype hcont hargs henv
          hmem =>
          obtain ⟨te', targetM', hsteps, henv', hmem'⟩ :=
            sel_builtin_correct prog tprog TRANSF cunit hlink hhelpers hargs
              hext henv hmem
          exact Or.inl ⟨.State tf .Sskip targetK sp te' targetM', hsteps,
            .match_builtin_2 cunit hf value value dst f sp e sourceK sourceM
              tf te' targetM' targetK env hlink hhelpers hfun htype hcont
              (.lessdef_refl value) henv' hmem'⟩
  | step_return value dst f sp e k m =>
      cases hmatch with
      | match_returnstate _ targetValue _ targetK _ targetM hcont hvalue
          hmem =>
          cases hcont with
          | match_cont_call cunit hf env _ _ _ _ _ tf te targetK hlink
              hhelpers hfun htype hcont henv =>
              exact Or.inl ⟨.State tf .Sskip targetK sp
                  (Cminor.set_optvar dst targetValue te) targetM,
                Smallstep.plus_one CminorSel.Step
                  (.step_return targetValue dst tf sp te targetK targetM),
                match_states_skip prog hlink hhelpers hfun htype hcont
                  (set_optvar_lessdef henv hvalue) hmem⟩
      | match_builtin_2 cunit hf _ targetValue _ _ _ _ sourceK _ tf te
          targetM targetK env hlink hhelpers hfun htype hcont hvalue henv
          hmem =>
          exact Or.inr (Or.inl ⟨by simp [measure], rfl,
            match_states_skip prog hlink hhelpers hfun htype hcont henv
              hmem⟩)

end Simulation

/-! ## Initial and final states -/

section PreservationTail

variable [ExternalCalls] [SelectOp.SymbolRelocationOracle] [CompilerOptions]
  [Selection.IfConversionHeuristic]
variable (prog : Cminor.program) (tprog : CminorSel.program)
variable (TRANSF : match_prog prog tprog)

include TRANSF

omit [ExternalCalls] in
/-- `Selectionproof.sel_initial_states`. -/
theorem sel_initial_states {state : Cminor.State}
    (hinit : Cminor.InitialState prog state) :
    ∃ target, CminorSel.InitialState tprog target ∧
      match_states prog state target := by
  cases hinit with
  | initial_state_intro block f m₀ hmem hsymbol hfun hsig =>
      obtain ⟨cunit, tf, hfunTarget, hmatchFun, hlink⟩ :=
        function_ptr_translated prog tprog TRANSF hfun
      refine ⟨CminorSel.State.Callstate tf [] .Kstop m₀, ?_, ?_⟩
      · apply CminorSel.InitialState.initial_state_intro block tf m₀
        · exact Genv.init_mem_match match_fundef Eq prog TRANSF hmem
        · rw [match_program_main TRANSF,
              symbols_preserved prog tprog TRANSF]
          exact hsymbol
        · exact hfunTarget
        · exact (sig_function_translated hmatchFun).trans hsig
      · exact .match_callstate cunit f tf [] [] .Kstop .Kstop m₀ m₀
          hlink hmatchFun .match_cont_stop .lessdef_list_nil
          (Mem.extends_refl m₀)

omit [ExternalCalls] TRANSF in
/-- `Selectionproof.sel_final_states`. -/
theorem sel_final_states {state : Cminor.State}
    {target : CminorSel.State} {result : Int32}
    (hmatch : match_states prog state target)
    (hfinal : Cminor.FinalState state result) :
    CminorSel.FinalState target result := by
  cases hfinal with
  | final_state_intro result m =>
      cases hmatch with
      | match_returnstate value targetValue k targetK sourceMem targetMem
          hcont hvalue hmem =>
          cases hcont
          cases hvalue
          exact .final_state_intro result targetMem

end PreservationTail

/-! Compatibility infrastructure for bounded eventual simulation. -/

private theorem eventually_implies
    {G S : Type} {step : G → S → Trace → S → Prop}
    {finalState : S → Int32 → Prop} {ge : G} {n : Nat} {s : S}
    {P₁ P₂ : S → Prop}
    (hevent : Smallstep.Eventually step finalState ge n s P₁)
    (himp : ∀ state, P₁ state → P₂ state) :
    Smallstep.Eventually step finalState ge n s P₂ := by
  induction hevent with
  | now state _ hp => exact .now state P₂ (himp state hp)
  | later n state _ hfinal hsilent hnext ih =>
      exact .later n state P₂ hfinal hsilent
        (fun t state' hstep => ih t state' hstep himp)

private theorem eventually_and_invariant
    {G S : Type} {step : G → S → Trace → S → Prop}
    {finalState : S → Int32 → Prop} {ge : G}
    (invariant : S → Prop)
    (hpreserved : ∀ state t state', step ge state t state' →
      invariant state → invariant state')
    {n : Nat} {s : S} {P : S → Prop}
    (hevent : Smallstep.Eventually step finalState ge n s P)
    (hinvariant : invariant s) :
    Smallstep.Eventually step finalState ge n s
      (fun state => P state ∧ invariant state) := by
  induction hevent with
  | now state _ hp => exact .now state _ ⟨hp, hinvariant⟩
  | later n state _ hfinal hsilent hnext ih =>
      apply Smallstep.Eventually.later n state _ hfinal hsilent
      intro t state' hstep
      exact ih t state' hstep (hpreserved state t state' hstep hinvariant)

private theorem forward_simulation_eventually_star
    {L₁ L₂ : Smallstep.Semantics}
    (publicPreserved : ∀ id,
      L₂.symbolenv.public_symbol id = L₁.symbolenv.public_symbol id)
    (matchStates : L₁.State → L₂.State → Prop)
    (initialStates : ∀ state, L₁.initial_state state →
      ∃ target, L₂.initial_state target ∧ matchStates state target)
    (finalStates : ∀ state target result,
      matchStates state target → L₁.final_state state result →
      L₂.final_state target result)
    (measure : L₁.State → Nat)
    (simulation : ∀ state trace state', L₁.Step state trace state' →
      ∀ target, matchStates state target →
        (∃ target',
          (L₂.Plus target trace target' ∨
            (L₂.Star target trace target' ∧ measure state' < measure state)) ∧
          matchStates state' target') ∨
        (∃ n target', L₂.Plus target trace target' ∧
          Smallstep.Eventually L₁.step L₁.final_state L₁.globalenv
            n state' (fun future => matchStates future target'))) :
    Smallstep.ForwardSimulation L₁ L₂ := by
  let Index := Nat × L₁.State
  let indexMeasure : Index → Nat × Nat := fun idx => (idx.1, measure idx.2)
  let order : Index → Index → Prop :=
    InvImage (Prod.Lex (fun x y : Nat => x < y) (fun x y : Nat => x < y))
      indexMeasure
  let indexedMatch : Index → L₁.State → L₂.State → Prop :=
    fun idx state target => idx.2 = state ∧
      Smallstep.Eventually L₁.step L₁.final_state L₁.globalenv
        idx.1 state (fun future => matchStates future target)
  apply Smallstep.ForwardSimulation.intro Index order indexedMatch
  constructor
  · exact InvImage.wf indexMeasure
      (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  · intro state hinitial
    obtain ⟨target, htargetInitial, hmatch⟩ := initialStates state hinitial
    exact ⟨(0, state), target, htargetInitial, rfl,
      .now state _ hmatch⟩
  · intro idx state target result hindexed hfinal
    rcases idx with ⟨n, base⟩
    change base = state ∧
      Smallstep.Eventually L₁.step L₁.final_state L₁.globalenv n state
        (fun future => matchStates future target) at hindexed
    rcases hindexed with ⟨heq, hevent⟩
    subst base
    cases hevent with
    | now _ _ hmatch => exact finalStates state target result hmatch hfinal
    | later _ _ _ hnotFinal _ _ => exact (hnotFinal result hfinal).elim
  · intro state trace state' hstep idx target hindexed
    rcases idx with ⟨n₀, base⟩
    change base = state ∧
      Smallstep.Eventually L₁.step L₁.final_state L₁.globalenv n₀ state
        (fun future => matchStates future target) at hindexed
    rcases hindexed with ⟨heq, hevent⟩
    subst base
    cases hevent with
    | now _ _ hmatch =>
        rcases simulation state trace state' hstep target hmatch with
          hregular | heventual
        · obtain ⟨target', hrun, hmatch'⟩ := hregular
          refine ⟨(0, state'), target', ?_, rfl,
            Smallstep.Eventually.now state' _ hmatch'⟩
          cases hrun with
          | inl hplus => exact Or.inl hplus
          | inr hstar =>
              refine Or.inr ⟨hstar.1, ?_⟩
              change Prod.Lex (fun x y : Nat => x < y)
                (fun x y : Nat => x < y) (0, measure state')
                  (0, measure state)
              exact Prod.Lex.right 0 hstar.2
        · obtain ⟨n, target', hplus, hevent⟩ := heventual
          exact ⟨(n, state'), target', Or.inl hplus, rfl, hevent⟩
    | later n _ _ _ hsilent hnext =>
        have htrace : trace = E0 := hsilent trace state' hstep
        have hevent' := hnext trace state' hstep
        subst trace
        refine ⟨(n, state'), target, Or.inr ⟨.refl target, ?_⟩,
          rfl, hevent'⟩
        change Prod.Lex (fun x y : Nat => x < y)
          (fun x y : Nat => x < y) (n, measure state')
            (n + 1, measure state)
        exact Prod.Lex.left _ _ (Nat.lt_succ_self n)
  · exact publicPreserved

section ProgramCorrectness

variable [ExternalCalls] [SelectOp.SymbolRelocationOracle] [CompilerOptions]
  [Selection.IfConversionHeuristic]
variable (prog : Cminor.program) (tprog : CminorSel.program)
variable (TRANSF : match_prog prog tprog)

include TRANSF

private theorem transf_program_correct_of_step
    (selStepCorrect : ∀ {state trace state'},
      Cminor.Step (Genv.globalenv prog) state trace state' →
      ∀ {target}, match_states prog state target →
      Cminortyping.wt_state state →
      (∃ target',
        Smallstep.Plus CminorSel.Step (Genv.globalenv tprog)
          target trace target' ∧ match_states prog state' target') ∨
      (measure state' < measure state ∧ trace = E0 ∧
        match_states prog state' target) ∨
      (∃ target' n,
        CminorSel.Step (Genv.globalenv tprog) target trace target' ∧
        eventually prog n state'
          (fun future => match_states prog future target'))) :
    Smallstep.ForwardSimulation (Cminor.semantics prog)
      (CminorSel.semantics tprog) := by
  let matched : Cminor.State → CminorSel.State → Prop :=
    fun state target =>
      match_states prog state target ∧ Cminortyping.wt_state state
  have hinitial : ∀ state, Cminor.InitialState prog state →
      ∃ target, CminorSel.InitialState tprog target ∧
        matched state target := by
    intro state hinit
    obtain ⟨target, htarget, hmatch⟩ :=
      sel_initial_states prog tprog TRANSF hinit
    exact ⟨target, htarget, hmatch,
      Cminortyping.wt_initial_state prog (wt_prog prog tprog TRANSF) hinit⟩
  have hfinal : ∀ state target result, matched state target →
      Cminor.FinalState state result →
      CminorSel.FinalState target result := by
    intro state target result hmatch hstateFinal
    exact sel_final_states prog hmatch.1 hstateFinal
  apply forward_simulation_eventually_star
    (senv_preserved prog tprog TRANSF).2.1
    matched hinitial hfinal measure
  intro state trace state' hstep target hmatch
  change match_states prog state target ∧ Cminortyping.wt_state state
    at hmatch
  have hwt' : Cminortyping.wt_state state' :=
    Cminortyping.subject_reduction prog (wt_prog prog tprog TRANSF)
      hstep hmatch.2
  rcases selStepCorrect hstep hmatch.1 hmatch.2 with
    hprogress | hstutter | heventual
  · obtain ⟨target', hplus, hmatch'⟩ := hprogress
    exact Or.inl ⟨target', Or.inl hplus, hmatch', hwt'⟩
  · obtain ⟨hdecrease, rfl, hmatch'⟩ := hstutter
    exact Or.inl ⟨target, Or.inr ⟨Smallstep.Star.refl target,
      hdecrease⟩, hmatch', hwt'⟩
  · obtain ⟨target', n, htargetStep, hevent⟩ := heventual
    refine Or.inr ⟨n, target', Smallstep.plus_one CminorSel.Step
      htargetStep, ?_⟩
    exact eventually_and_invariant Cminortyping.wt_state
      (fun source event source' hsource hwt =>
        Cminortyping.subject_reduction prog (wt_prog prog tprog TRANSF)
          hsource hwt)
      hevent hwt'

/-- `Selectionproof.transf_program_correct`. -/
theorem transf_program_correct :
    Smallstep.ForwardSimulation (Cminor.semantics prog)
      (CminorSel.semantics tprog) :=
  transf_program_correct_of_step prog tprog TRANSF
    (fun {state trace state'} hstep {target} hmatch hwt =>
      sel_step_correct prog tprog TRANSF
        (source₁ := state) (trace := trace) (source₂ := state') hstep
        (target₁ := target) hmatch hwt)

end ProgramCorrectness

section LinkingTail

variable [SelectOp.SymbolRelocationOracle] [CompilerOptions]
  [Selection.IfConversionHeuristic]

/-- `Selectionproof.TransfSelectionLink`. -/
instance TransfSelectionLink : TransfLink match_prog where
  transf_link := by
    intro p₁ p₂ tp₁ tp₂ p hlink hmatch₁ hmatch₂
    obtain ⟨horder₁, horder₂⟩ := link_linkorder hlink
    apply link_match_program match_fundef Eq _ _ hlink hmatch₁ hmatch₂
      horder₁ horder₂
    · intro ctx₁ ctx₂ f₁ tf₁ f₂ tf₂ f hsource hmf₁ hmf₂
      rcases hmf₁ with ⟨hf₁, hhelpers₁, hsel₁⟩
      rcases hmf₂ with ⟨hf₂, hhelpers₂, hsel₂⟩
      cases f₁ with
      | Internal fn₁ =>
          cases f₂ with
          | Internal fn₂ =>
              simp [link, Linker.link, link_fundef] at hsource
          | External ef₂ =>
              cases ef₂ <;>
                simp [link, Linker.link, link_fundef] at hsource
              case EF_external name sg =>
                subst f
                simp only [Selection.sel_fundef, transf_partial_fundef]
                  at hsel₁ hsel₂
                obtain ⟨targetFn₁, htargetFn₁, hret₁⟩ :=
                  Res.bind_inversion hsel₁
                change Res.ok (.Internal targetFn₁) = Res.ok tf₁ at hret₁
                cases hret₁
                cases hsel₂
                refine ⟨.Internal targetFn₁, rfl, Or.inl ?_⟩
                exact ⟨hf₁, hhelpers₁, hsel₁⟩
      | External ef₁ =>
          cases f₂ with
          | Internal fn₂ =>
              cases ef₁ <;>
                simp [link, Linker.link, link_fundef] at hsource
              case EF_external name sg =>
                subst f
                simp only [Selection.sel_fundef, transf_partial_fundef]
                  at hsel₁ hsel₂
                cases hsel₁
                obtain ⟨targetFn₂, htargetFn₂, hret₂⟩ :=
                  Res.bind_inversion hsel₂
                change Res.ok (.Internal targetFn₂) = Res.ok tf₂ at hret₂
                cases hret₂
                refine ⟨.Internal targetFn₂, rfl, Or.inr ?_⟩
                exact ⟨hf₂, hhelpers₂, hsel₂⟩
          | External ef₂ =>
              simp only [Selection.sel_fundef, transf_partial_fundef]
                at hsel₁ hsel₂
              cases hsel₁
              cases hsel₂
              simp only [link, Linker.link, link_fundef] at hsource ⊢
              split at hsource
              · subst ef₂
                cases hsource
                exact ⟨.External ef₁, by simp,
                  Or.inl ⟨hf₁, hhelpers₁, rfl⟩⟩
              · contradiction
    · intro v₁ tv₁ v₂ tv₂ v hsource hv₁ hv₂
      subst tv₁
      subst tv₂
      exact ⟨v, hsource, rfl⟩

end LinkingTail

end Selectionproof
end LCC
