/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Inliningproof.v`.
-/
import LCC.Backend.Inliningspec
import LCC.Common.Smallstep

namespace LCC
namespace Inliningproof

open RTL Inlining Inliningspec

/-- `Inliningproof.match_prog`. -/
def match_prog [InliningOracle] (prog tprog : RTL.program) : Prop :=
  match_program
    (fun cunit f tf =>
      Inlining.transf_fundef (funenv_program cunit) f = .ok tf)
    Eq prog tprog

/-- `Inliningproof.transf_program_match`. -/
theorem transf_program_match [InliningOracle] {prog tprog : RTL.program}
    (h : Inlining.transf_program prog = .ok tprog) :
    match_prog prog tprog := by
  exact match_transform_partial_program_contextual
    (fun cunit f tf =>
      Inlining.transf_fundef (funenv_program cunit) f = .ok tf)
    (Inlining.transf_fundef (funenv_program prog)) prog tprog h
    (fun _ _ htf => htf)

section INLINING

variable [oracle : InliningOracle]
variable (prog tprog : RTL.program)
variable (TRANSF : match_prog prog tprog)
include TRANSF

private abbrev ge := Genv.globalenv prog
private abbrev tge := Genv.globalenv tprog

/-- `Inliningproof.symbols_preserved`. -/
theorem symbols_preserved (s : Ident) :
    Genv.find_symbol (tge tprog) s = Genv.find_symbol (ge prog) s := by
  exact (Genv.globalenvs_match
    (fun cunit f tf =>
      Inlining.transf_fundef (funenv_program cunit) f = .ok tf)
    Eq prog prog tprog TRANSF).mge_symb s

/-- `Inliningproof.senv_preserved`. -/
theorem senv_preserved :
    Senv.equiv (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog)) := by
  exact Genv.senv_match
    (fun cunit f tf =>
      Inlining.transf_fundef (funenv_program cunit) f = .ok tf)
    Eq prog prog tprog TRANSF

/-- `Inliningproof.functions_translated`. -/
theorem functions_translated {v : Val} {f : RTL.fundef}
    (h : Genv.find_funct (ge prog) v = some f) :
    ∃ cu f', Genv.find_funct (tge tprog) v = some f' ∧
      Inlining.transf_fundef (funenv_program cu) f = .ok f' ∧
      linkorder cu prog := by
  exact Genv.find_funct_match
    (fun cunit f tf =>
      Inlining.transf_fundef (funenv_program cunit) f = .ok tf)
    Eq prog TRANSF h

/-- `Inliningproof.function_ptr_translated`. -/
theorem function_ptr_translated {b : Block} {f : RTL.fundef}
    (h : Genv.find_funct_ptr (ge prog) b = some f) :
    ∃ cu f', Genv.find_funct_ptr (tge tprog) b = some f' ∧
      Inlining.transf_fundef (funenv_program cu) f = .ok f' ∧
      linkorder cu prog := by
  exact Genv.find_funct_ptr_match
    (fun cunit f tf =>
      Inlining.transf_fundef (funenv_program cunit) f = .ok tf)
    Eq prog TRANSF h

omit TRANSF in
/-- `Inliningproof.sig_function_translated`. -/
theorem sig_function_translated {cu : RTL.program} {f f' : RTL.fundef}
    (h : Inlining.transf_fundef (funenv_program cu) f = .ok f') :
    RTL.funsig f' = RTL.funsig f := by
  cases f with
  | External ef =>
      simp [Inlining.transf_fundef, LCC.transf_partial_fundef] at h
      cases h
      rfl
  | Internal fn =>
      simp only [Inlining.transf_fundef, LCC.transf_partial_fundef] at h
      cases hfn : Inlining.transf_function (funenv_program cu) fn with
      | error msg => simp [hfn] at h
      | ok tf =>
          simp only [hfn] at h
          cases h
          have hspec := Inliningspec.transf_function_spec hfn
          cases hspec
          assumption

/-! ## Properties of contexts and relocations -/

omit TRANSF oracle in
/-- `Inliningproof.sreg_below_diff`. -/
theorem sreg_below_diff (ctx : Context) {r r' : reg}
    (h : Pos.lt r' ctx.dreg) : sreg ctx r ≠ r' := by
  intro heq
  unfold Pos.lt at h
  have hs := congrArg Pos.toNat heq
  simp only [sreg, shiftpos_eq] at hs
  have hr := Pos.toNat_pos r
  have hd := Pos.toNat_pos ctx.dreg
  omega

omit TRANSF oracle in
/-- `Inliningproof.context_below_diff`. -/
theorem context_below_diff {ctx₁ ctx₂ : Context} {r₁ r₂ : reg}
    (hctx : context_below ctx₁ ctx₂) (hr : Pos.le r₁ ctx₁.mreg) :
    sreg ctx₁ r₁ ≠ sreg ctx₂ r₂ := by
  intro heq
  unfold context_below at hctx
  unfold Pos.le at hctx hr
  have hs := congrArg Pos.toNat heq
  simp only [sreg, shiftpos_eq, toNat_posAdd] at hs hctx
  have hr₁ := Pos.toNat_pos r₁
  have hr₂ := Pos.toNat_pos r₂
  have hd₁ := Pos.toNat_pos ctx₁.dreg
  have hd₂ := Pos.toNat_pos ctx₂.dreg
  omega

omit TRANSF oracle in
/-- `Inliningproof.context_below_lt`. -/
theorem context_below_lt {ctx₁ ctx₂ : Context} {r : reg}
    (hctx : context_below ctx₁ ctx₂) (hr : Pos.le r ctx₁.mreg) :
    Pos.lt (sreg ctx₁ r) ctx₂.dreg := by
  unfold context_below at hctx
  unfold Pos.le at hctx hr
  unfold Pos.lt
  simp only [sreg, shiftpos_eq, toNat_posAdd] at hctx ⊢
  have hrpos := Pos.toNat_pos r
  have hdpos := Pos.toNat_pos ctx₁.dreg
  omega

/-! ## Agreement between register sets before and after inlining -/

omit TRANSF oracle in
/-- `Inliningproof.agree_regs`. -/
def agree_regs (F : Meminj) (ctx : Context) (rs rs' : regset) : Prop :=
  (∀ r, Pos.le r ctx.mreg →
    Val.inject F (Regmap.get r rs) (Regmap.get (sreg ctx r) rs')) ∧
  (∀ r, Pos.lt ctx.mreg r → Regmap.get r rs = .Vundef)

omit TRANSF oracle in
/-- `Inliningproof.val_reg_charact`. -/
def val_reg_charact (F : Meminj) (ctx : Context) (rs' : regset)
    (v : Val) (r : reg) : Prop :=
  (Pos.lt ctx.mreg r ∧ v = .Vundef) ∨
  (Pos.le r ctx.mreg ∧ Val.inject F v (Regmap.get (sreg ctx r) rs'))

omit TRANSF oracle in
/-- `Inliningproof.Plt_Ple_dec`. -/
theorem Plt_Ple_dec (p q : Pos) : Pos.lt p q ∨ Pos.le q p := by
  unfold Pos.lt Pos.le
  omega

omit TRANSF oracle in
/-- `Inliningproof.agree_val_reg_gen`. -/
theorem agree_val_reg_gen {F : Meminj} {ctx : Context} {rs rs' : regset}
    {r : reg} (hagree : agree_regs F ctx rs rs') :
    val_reg_charact F ctx rs' (Regmap.get r rs) r := by
  rcases hagree with ⟨hlo, hhi⟩
  rcases Plt_Ple_dec ctx.mreg r with hlt | hle
  · exact Or.inl ⟨hlt, hhi r hlt⟩
  · exact Or.inr ⟨hle, hlo r hle⟩

omit TRANSF oracle in
/-- `Inliningproof.agree_val_regs_gen`. -/
theorem agree_val_regs_gen {F : Meminj} {ctx : Context} {rs rs' : regset}
    (rl : List reg) (hagree : agree_regs F ctx rs rs') :
    ListForall2 (val_reg_charact F ctx rs')
      (rl.map (fun r => Regmap.get r rs)) rl := by
  induction rl with
  | nil => exact .nil
  | cons r rl ih =>
      exact .cons (agree_val_reg_gen hagree) ih

omit TRANSF oracle in
/-- `Inliningproof.agree_val_reg`. -/
theorem agree_val_reg {F : Meminj} {ctx : Context} {rs rs' : regset}
    (r : reg) (hagree : agree_regs F ctx rs rs') :
    Val.inject F (Regmap.get r rs) (Regmap.get (sreg ctx r) rs') := by
  rcases agree_val_reg_gen (r := r) hagree with ⟨_, hv⟩ | ⟨_, hv⟩
  · rw [hv]
    exact .val_inject_undef _
  · exact hv

omit TRANSF oracle in
/-- `Inliningproof.agree_val_regs`. -/
theorem agree_val_regs {F : Meminj} {ctx : Context} {rs rs' : regset}
    (rl : List reg) (hagree : agree_regs F ctx rs rs') :
    Val.inject_list F (rl.map (fun r => Regmap.get r rs))
      ((sregs ctx rl).map (fun r => Regmap.get r rs')) := by
  induction rl with
  | nil => exact .inject_list_nil
  | cons r rl ih =>
      exact .inject_list_cons (agree_val_reg r hagree) ih

omit TRANSF oracle in
/-- `Inliningproof.agree_set_reg`. -/
theorem agree_set_reg {F : Meminj} {ctx : Context} {rs rs' : regset}
    {r : reg} {v v' : Val} (hagree : agree_regs F ctx rs rs')
    (hinj : Val.inject F v v') (hr : Pos.le r ctx.mreg) :
    agree_regs F ctx (Regmap.set r v rs)
      (Regmap.set (sreg ctx r) v' rs') := by
  rcases hagree with ⟨hlo, hhi⟩
  constructor
  · intro r₀ hr₀
    by_cases heq : r₀ = r
    · subst r₀
      simp only [Regmap.gss]
      exact hinj
    · rw [Regmap.gso r₀ r v rs heq,
          Regmap.gso (sreg ctx r₀) (sreg ctx r) v' rs'
            (shiftpos_diff heq)]
      exact hlo r₀ hr₀
  · intro r₀ hr₀
    have hne : r₀ ≠ r := by
      intro heq
      subst r₀
      unfold Pos.lt at hr₀
      unfold Pos.le at hr
      omega
    rw [Regmap.gso r₀ r v rs hne]
    exact hhi r₀ hr₀

omit TRANSF oracle in
/-- `Inliningproof.agree_set_reg_undef`. -/
theorem agree_set_reg_undef {F : Meminj} {ctx : Context} {rs rs' : regset}
    {r : reg} {v' : Val} (hagree : agree_regs F ctx rs rs') :
    agree_regs F ctx (Regmap.set r .Vundef rs)
      (Regmap.set (sreg ctx r) v' rs') := by
  rcases hagree with ⟨hlo, hhi⟩
  constructor
  · intro r₀ hr₀
    by_cases heq : r₀ = r
    · subst r₀
      simp only [Regmap.gss]
      exact .val_inject_undef _
    · rw [Regmap.gso r₀ r .Vundef rs heq,
          Regmap.gso (sreg ctx r₀) (sreg ctx r) v' rs'
            (shiftpos_diff heq)]
      exact hlo r₀ hr₀
  · intro r₀ hr₀
    by_cases heq : r₀ = r
    · subst r₀
      exact Regmap.gss r .Vundef rs
    · rw [Regmap.gso r₀ r .Vundef rs heq]
      exact hhi r₀ hr₀

omit TRANSF oracle in
/-- `Inliningproof.agree_set_reg_undef'`. -/
theorem agree_set_reg_undef' {F : Meminj} {ctx : Context} {rs rs' : regset}
    {r : reg} (hagree : agree_regs F ctx rs rs') :
    agree_regs F ctx (Regmap.set r .Vundef rs) rs' := by
  rcases hagree with ⟨hlo, hhi⟩
  constructor
  · intro r₀ hr₀
    by_cases heq : r₀ = r
    · subst r₀
      rw [Regmap.gss]
      exact .val_inject_undef _
    · rw [Regmap.gso r₀ r .Vundef rs heq]
      exact hlo r₀ hr₀
  · intro r₀ hr₀
    by_cases heq : r₀ = r
    · subst r₀
      exact Regmap.gss r .Vundef rs
    · rw [Regmap.gso r₀ r .Vundef rs heq]
      exact hhi r₀ hr₀

omit TRANSF oracle in
/-- `Inliningproof.agree_regs_invariant`. -/
theorem agree_regs_invariant {F : Meminj} {ctx : Context}
    {rs rs₁ rs₂ : regset} (hagree : agree_regs F ctx rs rs₁)
    (hinv : ∀ r, Pos.le ctx.dreg r →
      Pos.lt r (posAdd ctx.dreg ctx.mreg) →
      Regmap.get r rs₂ = Regmap.get r rs₁) :
    agree_regs F ctx rs rs₂ := by
  rcases hagree with ⟨hlo, hhi⟩
  constructor
  · intro r hr
    rw [hinv (sreg ctx r) (shiftpos_above r ctx.dreg)]
    · exact hlo r hr
    · unfold Pos.lt
      unfold Pos.le at hr
      simp only [sreg, shiftpos_eq, toNat_posAdd]
      have hrpos := Pos.toNat_pos r
      have hdpos := Pos.toNat_pos ctx.dreg
      omega
  · exact hhi

omit TRANSF oracle in
/-- `Inliningproof.agree_regs_incr`. -/
theorem agree_regs_incr {F F' : Meminj} {ctx : Context} {rs₁ rs₂ : regset}
    (hagree : agree_regs F ctx rs₁ rs₂) (hincr : inject_incr F F') :
    agree_regs F' ctx rs₁ rs₂ := by
  rcases hagree with ⟨hlo, hhi⟩
  exact ⟨fun r hr => val_inject_incr F F' _ _ hincr (hlo r hr), hhi⟩

omit TRANSF oracle in
/-- `Inliningproof.agree_regs_init`. -/
theorem agree_regs_init (F : Meminj) (ctx : Context) (rs : regset) :
    agree_regs F ctx (Regmap.init Val.Vundef) rs := by
  constructor
  · intro r _
    rw [Regmap.gi]
    exact .val_inject_undef _
  · intro r _
    exact Regmap.gi r Val.Vundef

omit TRANSF oracle in
/-- `Inliningproof.agree_regs_init_regs`. -/
theorem agree_regs_init_regs {F : Meminj} {ctx : Context}
    {rl : List reg} {vl vl' : List Val}
    (hinj : Val.inject_list F vl vl')
    (hbound : ∀ r, r ∈ rl → Pos.le r ctx.mreg) :
    agree_regs F ctx (RTL.init_regs vl rl)
      (RTL.init_regs vl' (sregs ctx rl)) := by
  induction rl generalizing vl vl' with
  | nil =>
      simp only [RTL.init_regs, sregs, List.map_nil]
      exact agree_regs_init F ctx _
  | cons r rl ih =>
      cases hinj with
      | inject_list_nil =>
          simp only [RTL.init_regs]
          exact agree_regs_init F ctx _
      | inject_list_cons hv hvs =>
          simp only [RTL.init_regs, sregs, List.map_cons]
          apply agree_set_reg (ih hvs (fun r' hr' =>
            hbound r' (List.mem_cons_of_mem r hr'))) hv
          exact hbound r List.mem_cons_self

/-! ## Executing sequences of moves -/

omit TRANSF oracle in
private theorem tr_moves_dst_nil {c : code} {pc₁ pc₂ : node}
    {srcs : List reg} (h : tr_moves c pc₁ srcs [] pc₂) : pc₁ = pc₂ := by
  cases h with
  | nil _ => rfl

omit TRANSF oracle in
private theorem tr_moves_src_nil {c : code} {pc₁ pc₂ : node}
    {dsts : List reg} (h : tr_moves c pc₁ [] dsts pc₂) : pc₁ = pc₂ := by
  cases h with
  | nil _ => rfl

omit TRANSF oracle in
/-- `Inliningproof.tr_moves_init_regs`. -/
theorem tr_moves_init_regs [ExternalCalls] {F : Meminj}
    {stk : List Stackframe} {f : Function} {sp : Val} {m : Mem}
    {ctx₁ ctx₂ : Context} (hctx : context_below ctx₁ ctx₂)
    {rdsts rsrcs : List reg} {vl : List Val} {pc₁ pc₂ : node}
    {rs₁ : regset}
    (hmoves : tr_moves f.fn_code pc₁ (sregs ctx₁ rsrcs)
      (sregs ctx₂ rdsts) pc₂)
    (hbound : ∀ r, r ∈ rdsts → Pos.le r ctx₂.mreg)
    (hvals : ListForall2 (val_reg_charact F ctx₁ rs₁) vl rsrcs) :
    ∃ rs₂,
      Smallstep.Star RTL.Step (tge tprog)
        (.State stk f sp pc₁ rs₁ m) E0
        (.State stk f sp pc₂ rs₂ m) ∧
      agree_regs F ctx₂ (RTL.init_regs vl rdsts) rs₂ ∧
      ∀ r, Pos.lt r ctx₂.dreg →
        Regmap.get r rs₂ = Regmap.get r rs₁ := by
  induction rdsts generalizing rsrcs vl pc₁ pc₂ rs₁ with
  | nil =>
      simp only [sregs, List.map_nil] at hmoves
      have heq := tr_moves_dst_nil hmoves
      subst pc₂
      refine ⟨rs₁, .refl _, ?_, fun _ _ => rfl⟩
      simp only [RTL.init_regs]
      exact agree_regs_init F ctx₂ rs₁
  | cons dst dsts ih =>
      cases rsrcs with
      | nil =>
          cases hvals with
          | nil =>
              simp only [sregs, List.map_nil, List.map_cons] at hmoves
              have heq := tr_moves_src_nil hmoves
              subst pc₂
              refine ⟨rs₁, .refl _, ?_, fun _ _ => rfl⟩
              simp only [RTL.init_regs]
              exact agree_regs_init F ctx₂ rs₁
      | cons src srcs =>
          cases hvals with
          | cons hhead htail =>
              simp only [sregs, List.map_cons] at hmoves
              cases hmoves with
              | nil hdone => simp at hdone
              | @cons pcStart _ _ _ _ pcMid _ hrest hinstr =>
                  obtain ⟨rs₂, hstar, hagree, hkeep⟩ :=
                    ih hrest
                      (fun r hr => hbound r
                        (List.mem_cons_of_mem dst hr)) htail
                  let rs₃ := Regmap.set (sreg ctx₂ dst)
                    (Regmap.get (sreg ctx₁ src) rs₂) rs₂
                  refine ⟨rs₃, ?_, ?_, ?_⟩
                  · apply Smallstep.star_right RTL.Step hstar
                      (.exec_Iop stk f sp pcMid rs₂ m .Omove
                        [sreg ctx₁ src] (sreg ctx₂ dst) pc₂
                        (Regmap.get (sreg ctx₁ src) rs₂) hinstr
                        (by rfl))
                    rfl
                  · rcases hhead with ⟨_, hv⟩ | ⟨hsrcBound, hv⟩
                    · subst hv
                      exact agree_set_reg_undef hagree
                    · apply agree_set_reg hagree
                      · rw [hkeep (sreg ctx₁ src)
                            (context_below_lt hctx hsrcBound)]
                        exact hv
                      · exact hbound dst List.mem_cons_self
                  · intro r hr
                    unfold rs₃
                    rw [Regmap.gso r (sreg ctx₂ dst)
                      (Regmap.get (sreg ctx₁ src) rs₂) rs₂]
                    · exact hkeep r hr
                    · exact (sreg_below_diff ctx₂ hr).symm

/-! ## Memory invariants -/

omit TRANSF oracle in
/-- `Inliningproof.loc_private`. -/
def loc_private (F : Meminj) (m m' : Mem) (sp : Block) (ofs : Int) : Prop :=
  Mem.perm m' sp ofs .Cur .Freeable ∧
  ∀ b delta, F b = some (sp, delta) →
    ¬Mem.perm m b (ofs - delta) .Max .Nonempty

omit TRANSF oracle in
/-- `Inliningproof.range_private`. -/
def range_private (F : Meminj) (m m' : Mem) (sp : Block)
    (lo hi : Int) : Prop :=
  ∀ ofs, lo ≤ ofs ∧ ofs < hi → loc_private F m m' sp ofs

omit TRANSF oracle in
/-- `Inliningproof.range_private_invariant`. -/
theorem range_private_invariant {F F₁ : Meminj} {m m' m₁ m₁' : Mem}
    {sp : Block} {lo hi : Int} (hprivate : range_private F m m' sp lo hi)
    (hsource : ∀ b delta ofs,
      F₁ b = some (sp, delta) →
      Mem.perm m₁ b ofs .Max .Nonempty →
      lo ≤ ofs + delta ∧ ofs + delta < hi →
      F b = some (sp, delta) ∧ Mem.perm m b ofs .Max .Nonempty)
    (htarget : ∀ ofs, Mem.perm m' sp ofs .Cur .Freeable →
      Mem.perm m₁' sp ofs .Cur .Freeable) :
    range_private F₁ m₁ m₁' sp lo hi := by
  intro ofs hofs
  rcases hprivate ofs hofs with ⟨hperm, hunreach⟩
  constructor
  · exact htarget ofs hperm
  · intro b delta hmap hperm₁
    have hrange : lo ≤ ofs - delta + delta ∧
        ofs - delta + delta < hi := by omega
    rcases hsource b delta (ofs - delta) hmap hperm₁ hrange with
      ⟨hmapOld, hpermOld⟩
    exact hunreach b delta hmapOld hpermOld

omit TRANSF oracle in
/-- `Inliningproof.range_private_perms`. -/
theorem range_private_perms {F : Meminj} {m m' : Mem} {sp : Block}
    {lo hi : Int} (h : range_private F m m' sp lo hi) :
    Mem.range_perm m' sp lo hi .Cur .Freeable := by
  intro ofs hofs
  exact (h ofs hofs).1

omit TRANSF oracle in
/-- `Inliningproof.range_private_alloc_left`. -/
theorem range_private_alloc_left {F F₁ : Meminj} {m m' m₁ : Mem}
    {sp' sp : Block} {base hi sz : Int}
    (hprivate : range_private F m m' sp' base hi)
    (halloc : Mem.alloc m 0 sz = (m₁, sp))
    (hmapNew : F₁ sp = some (sp', base))
    (hother : ∀ b, b ≠ sp → F₁ b = F b) :
    range_private F₁ m₁ m' sp' (base + max sz 0) hi := by
  intro ofs hofs
  have hmax : 0 ≤ max sz 0 := Int.le_max_right sz 0
  have hbase : base ≤ ofs := by omega
  rcases hprivate ofs ⟨hbase, hofs.2⟩ with ⟨hperm, hunreach⟩
  constructor
  · exact hperm
  · intro b delta hmap hperm₁
    have hinv := Mem.perm_alloc_inv m 0 sz m₁ sp halloc b
      (ofs - delta) .Max .Nonempty hperm₁
    by_cases hb : b = sp
    · subst b
      have hrange := Mem.perm_alloc_3 m 0 sz m₁ sp halloc
        (ofs - delta) .Max .Nonempty hperm₁
      rw [hmapNew] at hmap
      cases hmap
      omega
    · simp only [if_neg hb] at hinv
      have hmapOld : F b = some (sp', delta) := by
        rw [← hother b hb]
        exact hmap
      exact hunreach b delta hmapOld hinv

omit TRANSF oracle in
/-- `Inliningproof.range_private_free_left`. -/
theorem range_private_free_left {F : Meminj} {m m' m₁ : Mem}
    {sp b : Block} {base sz hi : Int}
    (hprivate : range_private F m m' sp (base + max sz 0) hi)
    (hfree : Mem.free m b 0 sz = some m₁)
    (hmap : F b = some (sp, base)) (hinj : Mem.inject F m m') :
    range_private F m₁ m' sp base hi := by
  intro ofs hofs
  by_cases hcut : ofs < base + max sz 0
  · have hsz : 0 < sz := by
      have hnle : ¬ sz ≤ 0 := by
        intro hle
        rw [Int.max_def, if_pos hle] at hcut
        omega
      omega
    have hmax : max sz 0 = sz := by
      rw [Int.max_def, if_neg (Int.not_le.mpr hsz)]
    have hrange : 0 ≤ ofs - base ∧ ofs - base < sz := by
      rw [hmax] at hcut
      omega
    have hpFree := Mem.free_range_perm m b 0 sz m₁ hfree
      (ofs - base) hrange
    have hpSource : Mem.perm m b (ofs - base) .Max .Nonempty :=
      Mem.perm_cur_max m b (ofs - base) .Nonempty
        (Mem.perm_implies m b (ofs - base) .Cur .Freeable .Nonempty
          hpFree (.perm_F_any _))
    constructor
    · have hpTarget := Mem.perm_inject hmap hinj hpFree
      have heq : ofs - base + base = ofs := by omega
      rwa [heq] at hpTarget
    · intro b₀ delta hmap₀ hp₀
      by_cases heq : b₀ = b
      · subst b₀
        rw [hmap] at hmap₀
        cases hmap₀
        exact (Mem.perm_free_2 m b 0 sz m₁ hfree (ofs - base)
          .Max .Nonempty hrange) hp₀
      · have hpOld := Mem.perm_free_3 m b 0 sz m₁ hfree b₀
          (ofs - delta) .Max .Nonempty hp₀
        rcases hinj.mi_no_overlap b sp base b₀ sp delta
            (ofs - base) (ofs - delta) (fun h => heq h.symm) hmap hmap₀
            hpSource hpOld with hblocks | hoffset
        · exact hblocks rfl
        · exact hoffset (by omega)
  · have hwithin : base + max sz 0 ≤ ofs ∧ ofs < hi := by
      exact ⟨Int.le_of_not_gt hcut, hofs.2⟩
    rcases hprivate ofs hwithin with ⟨hpTarget, hunreach⟩
    constructor
    · exact hpTarget
    · intro b₀ delta hmap₀ hp₀
      exact hunreach b₀ delta hmap₀
        (Mem.perm_free_3 m b 0 sz m₁ hfree b₀
          (ofs - delta) .Max .Nonempty hp₀)

omit TRANSF oracle in
/-- `Inliningproof.range_private_extcall`. -/
theorem range_private_extcall {F F' : Meminj}
    {m₁ m₂ m₁' m₂' : Mem} {sp : Block} {base hi : Int}
    (hprivate : range_private F m₁ m₁' sp base hi)
    (hperm : ∀ b ofs p, Mem.valid_block m₁ b →
      Mem.perm m₂ b ofs .Max p → Mem.perm m₁ b ofs .Max p)
    (hunch : Mem.unchanged_on (loc_out_of_reach F m₁) m₁' m₂')
    (hinj : Mem.inject F m₁ m₁') (hincr : inject_incr F F')
    (hsep : inject_separated F F' m₁ m₁')
    (hvalid : Mem.valid_block m₁' sp) :
    range_private F' m₂ m₂' sp base hi := by
  intro ofs hofs
  rcases hprivate ofs hofs with ⟨hpTarget, hunreach⟩
  constructor
  · exact Mem.perm_unchanged_on hunch hunreach hpTarget
  · intro b delta hnew hpNew
    cases hold : F b with
    | none =>
        rcases hsep b sp delta hold hnew with ⟨_, hnotTarget⟩
        exact hnotTarget hvalid
    | some image =>
        obtain ⟨sp₁, delta₁⟩ := image
        have hsame := hincr b sp₁ delta₁ hold
        rw [hnew] at hsame
        cases hsame
        apply hunreach b delta hold
        apply hperm b (ofs - delta) .Nonempty
        · by_cases hv : Mem.valid_block m₁ b
          · exact hv
          · have hnone := hinj.mi_freeblocks b hv
            rw [hold] at hnone
            contradiction
        · exact hpNew

/-! ## Relating global environments -/

omit TRANSF oracle in
/-- `Inliningproof.match_globalenvs`. -/
inductive match_globalenvs (F : Meminj) (bound : Block) : Prop where
  | intro
      (domain : ∀ b, Pos.lt b bound → F b = some (b, 0))
      (image : ∀ b₁ b₂ delta, F b₁ = some (b₂, delta) →
        Pos.lt b₂ bound → b₁ = b₂)
      (symbols : ∀ id b, Genv.find_symbol (ge prog) id = some b →
        Pos.lt b bound)
      (functions : ∀ b fd, Genv.find_funct_ptr (ge prog) b = some fd →
        Pos.lt b bound)
      (varinfos : ∀ b gv, Genv.find_var_info (ge prog) b = some gv →
        Pos.lt b bound) :
      match_globalenvs F bound

/-- `Inliningproof.find_function_agree`. -/
theorem find_function_agree {ros : Sum reg Ident} {rs rs' : regset}
    {fd : fundef} {F : Meminj} {ctx : Context} {bound : Block}
    (hfind : RTL.find_function (ge prog) ros rs = some fd)
    (hagree : agree_regs F ctx rs rs')
    (hgenv : match_globalenvs prog F bound) :
    ∃ cu fd', RTL.find_function (tge tprog) (sros ctx ros) rs' = some fd' ∧
      Inlining.transf_fundef (funenv_program cu) fd = .ok fd' ∧
      linkorder cu prog := by
  cases hgenv with
  | intro hdomain himage hsymbols hfunctions hvarinfos =>
  cases ros with
  | inl r =>
      have hsrc : Genv.find_funct (ge prog) (Regmap.get r rs) = some fd := hfind
      obtain ⟨b, hrs⟩ := Genv.find_funct_inv hsrc
      have hptr : Genv.find_funct_ptr (ge prog) b = some fd := by
        rw [← Genv.find_funct_find_funct_ptr]
        rw [← hrs]
        exact hsrc
      have hbound := hfunctions b fd hptr
      have hdomain := hdomain b hbound
      have hinj := agree_val_reg r hagree
      rw [hrs] at hinj
      generalize htarget : Regmap.get (sreg ctx r) rs' = target at hinj
      have heq : Regmap.get (sreg ctx r) rs' = Regmap.get r rs := by
        have htargetEq : target = .Vptr b POfs.zero := by
          cases hinj with
          | inject_ptr _ _ b₂ ofs₂ delta hmap hofs =>
              rw [hdomain] at hmap
              cases hmap
              have hz : POfs.repr (0 : Int) = POfs.zero := rfl
              rw [hz, POfs.add_zero] at hofs
              cases hofs
              exact rfl
        exact htarget.trans (htargetEq.trans hrs.symm)
      simp only [RTL.find_function, sros]
      rw [heq]
      exact functions_translated prog tprog TRANSF hfind
  | inr id =>
      simp only [RTL.find_function, sros] at hfind ⊢
      rw [symbols_preserved prog tprog TRANSF id]
      cases hs : Genv.find_symbol (ge prog) id with
      | none => simp [hs] at hfind
      | some b =>
          simp only [hs] at hfind ⊢
          exact function_ptr_translated prog tprog TRANSF hfind

omit TRANSF oracle in
/-- `Inliningproof.find_inlined_function`. -/
theorem find_inlined_function {fenv : funenv} {id : Ident} {rs : regset}
    {fd : fundef} {f : Function} (hcompat : fenv_compat prog fenv)
    (hfind : RTL.find_function (ge prog) (.inr id) rs = some fd)
    (hget : PTree.get id fenv = some f) : fd = .Internal f := by
  have hdefmap := hcompat id f hget
  obtain ⟨b, hsymbol, hdef⟩ := (Genv.find_def_symbol prog).mp hdefmap
  have hptr : Genv.find_funct_ptr (ge prog) b = some (.Internal f) :=
    Genv.find_funct_ptr_iff.mpr hdef
  simp only [RTL.find_function, hsymbol] at hfind
  rw [hptr] at hfind
  exact (Option.some.inj hfind).symm

private theorem symbol_address_agree {F : Meminj} {bound : Block}
    (hgenv : match_globalenvs prog F bound) (id : Ident) (ofs : Ptrofs) :
    Val.inject F
      (Senv.symbol_address (Genv.to_senv (ge prog)) id ofs)
      (Senv.symbol_address (Genv.to_senv (tge tprog)) id ofs) := by
  cases hgenv with
  | intro hdomain himage hsymbols hfunctions hvarinfos =>
      unfold Senv.symbol_address
      change Val.inject F
        (match Genv.find_symbol (ge prog) id with
          | some b => .Vptr b ofs
          | none => .Vundef)
        (match Genv.find_symbol (tge tprog) id with
          | some b => .Vptr b ofs
          | none => .Vundef)
      rw [symbols_preserved prog tprog TRANSF id]
      cases hs : Genv.find_symbol (ge prog) id with
      | none => exact .val_inject_undef _
      | some b =>
          have hz : POfs.repr (0 : Int) = POfs.zero := rfl
          exact .inject_ptr b ofs b ofs 0
            (hdomain b (hsymbols id b hs)) (by rw [hz, POfs.add_zero])

/-- `Inliningproof.tr_builtin_arg`. -/
theorem tr_builtin_arg {F : Meminj} {bound : Block} {ctx : Context}
    {rs rs' : regset} {sp sp' : Block} {m m' : Mem}
    (hgenv : match_globalenvs prog F bound)
    (hagree : agree_regs F ctx rs rs')
    (hsp : F sp = some (sp', ctx.dstk)) (hmem : Mem.inject F m m')
    {a : BuiltinArg reg} {v : Val}
    (heval : EvalBuiltinArg (Genv.to_senv (ge prog))
      (fun r => Regmap.get r rs) (.Vptr sp POfs.zero) m a v) :
    ∃ v', EvalBuiltinArg (Genv.to_senv (tge tprog))
        (fun r => Regmap.get r rs') (.Vptr sp' POfs.zero) m'
        (sbuiltinarg ctx a) v' ∧ Val.inject F v v' := by
  have hstack : ∀ ofs, Val.inject F
      (Val.offset_ptr (.Vptr sp POfs.zero) ofs)
      (Val.offset_ptr (.Vptr sp' POfs.zero)
        (POfs.add ofs (POfs.repr ctx.dstk))) := by
    intro ofs
    simpa only [Val.offset_ptr, POfs.add_commut POfs.zero,
      POfs.add_zero] using
      (Val.inject.inject_ptr sp ofs sp'
        (POfs.add ofs (POfs.repr ctx.dstk)) ctx.dstk hsp rfl)
  induction heval with
  | eval_BA x =>
      exact ⟨Regmap.get (sreg ctx x) rs', .eval_BA _,
        agree_val_reg x hagree⟩
  | eval_BA_int n => exact ⟨.Vint n, .eval_BA_int n, .inject_int n⟩
  | eval_BA_long n => exact ⟨.Vlong n, .eval_BA_long n, .inject_long n⟩
  | eval_BA_float n => exact ⟨.Vfloat n, .eval_BA_float n, .inject_float n⟩
  | eval_BA_single n => exact ⟨.Vsingle n, .eval_BA_single n, .inject_single n⟩
  | eval_BA_loadstack chunk ofs value hload =>
      obtain ⟨value', hload', hinj⟩ := Mem.loadv_inject hmem hload (hstack ofs)
      exact ⟨value', by
        simpa [sbuiltinarg] using
          (EvalBuiltinArg.eval_BA_loadstack chunk
            (POfs.add ofs (POfs.repr ctx.dstk)) value' hload'), hinj⟩
  | eval_BA_addrstack ofs =>
      exact ⟨Val.offset_ptr (.Vptr sp' POfs.zero)
          (POfs.add ofs (POfs.repr ctx.dstk)),
        by simpa [sbuiltinarg] using
          (EvalBuiltinArg.eval_BA_addrstack
            (POfs.add ofs (POfs.repr ctx.dstk))), hstack ofs⟩
  | eval_BA_loadglobal chunk id ofs value hload =>
      obtain ⟨value', hload', hinj⟩ := Mem.loadv_inject hmem hload
        (symbol_address_agree prog tprog TRANSF hgenv id ofs)
      exact ⟨value', by
        simpa [sbuiltinarg] using
          (EvalBuiltinArg.eval_BA_loadglobal chunk id ofs value' hload'), hinj⟩
  | eval_BA_addrglobal id ofs =>
      exact ⟨Senv.symbol_address (Genv.to_senv (tge tprog)) id ofs,
        by simpa [sbuiltinarg] using
          (EvalBuiltinArg.eval_BA_addrglobal
            (ge := Genv.to_senv (tge tprog)) id ofs),
        symbol_address_agree prog tprog TRANSF hgenv id ofs⟩
  | eval_BA_splitlong hi lo vhi vlo hhi hlo ihhi ihlo =>
      obtain ⟨vhi', hhi', hinjhi⟩ := ihhi
      obtain ⟨vlo', hlo', hinjlo⟩ := ihlo
      exact ⟨Val.longofwords vhi' vlo', by
        simpa [sbuiltinarg] using
          (EvalBuiltinArg.eval_BA_splitlong _ _ _ _ hhi' hlo'),
        Val.longofwords_inject F _ _ _ _ hinjhi hinjlo⟩
  | eval_BA_addptr a₁ a₂ v₁ v₂ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨v₁', heval₁, hinj₁⟩ := ih₁
      obtain ⟨v₂', heval₂, hinj₂⟩ := ih₂
      refine ⟨if Archi.ptr64 then Val.addl v₁' v₂' else Val.add v₁' v₂',
        ?_, ?_⟩
      · simpa [sbuiltinarg] using
          (EvalBuiltinArg.eval_BA_addptr _ _ _ _ heval₁ heval₂)
      · cases hptr : Archi.ptr64
        · simpa [hptr] using Val.add_inject F _ _ _ _ hinj₁ hinj₂
        · simpa [hptr] using Val.addl_inject F _ _ _ _ hinj₁ hinj₂

/-- `Inliningproof.tr_builtin_args`. -/
theorem tr_builtin_args {F : Meminj} {bound : Block} {ctx : Context}
    {rs rs' : regset} {sp sp' : Block} {m m' : Mem}
    (hgenv : match_globalenvs prog F bound)
    (hagree : agree_regs F ctx rs rs')
    (hsp : F sp = some (sp', ctx.dstk)) (hmem : Mem.inject F m m')
    {al : List (BuiltinArg reg)} {vl : List Val}
    (heval : EvalBuiltinArgs (Genv.to_senv (ge prog))
      (fun r => Regmap.get r rs) (.Vptr sp POfs.zero) m al vl) :
    ∃ vl', EvalBuiltinArgs (Genv.to_senv (tge tprog))
        (fun r => Regmap.get r rs') (.Vptr sp' POfs.zero) m'
        (al.map (sbuiltinarg ctx)) vl' ∧ Val.inject_list F vl vl' := by
  induction heval with
  | nil => exact ⟨[], .nil, .inject_list_nil⟩
  | cons harg hargs ih =>
      obtain ⟨v', harg', hinj⟩ :=
        tr_builtin_arg prog tprog TRANSF hgenv hagree hsp hmem harg
      obtain ⟨vl', hargs', hinjs⟩ := ih
      exact ⟨v' :: vl', .cons harg' hargs', .inject_list_cons hinj hinjs⟩

/-! ## Relating stacks -/

omit TRANSF oracle in
mutual

/-- `Inliningproof.match_stacks`. -/
inductive match_stacks (F : Meminj) (m m' : Mem) :
    List Stackframe → List Stackframe → Block → Prop where
  | nil {bound₁ bound : Block}
      (globalenvs : match_globalenvs prog F bound₁)
      (below : Pos.le bound₁ bound) :
      match_stacks F m m' [] [] bound
  | cons {res : reg} {f : Function} {sp : Block} {pc : node}
      {rs : regset} {stk : List Stackframe} {f' : Function}
      {sp' : Block} {rs' : regset} {stk' : List Stackframe}
      {bound : Block} {fenv : funenv} {ctx : Context}
      (stacks : match_stacks_inside F m m' stk stk' f' ctx sp' rs')
      (compat : fenv_compat prog fenv)
      (body : tr_funbody fenv f'.fn_stacksize ctx f f'.fn_code)
      (agree : agree_regs F ctx rs rs')
      (stackptr : F sp = some (sp', ctx.dstk))
      (privacy : range_private F m m' sp'
        (ctx.dstk + ctx.mstk) f'.fn_stacksize)
      (stacksize : 0 ≤ f'.fn_stacksize ∧
        f'.fn_stacksize < POfs.max_unsigned)
      (permissions : ∀ ofs, Mem.perm m' sp' ofs .Max .Nonempty →
        0 ≤ ofs ∧ ofs ≤ f'.fn_stacksize)
      (result : Pos.le res ctx.mreg)
      (below : Pos.lt sp' bound) :
      match_stacks F m m'
        (.Stackframe res f (.Vptr sp POfs.zero) pc rs :: stk)
        (.Stackframe (sreg ctx res) f' (.Vptr sp' POfs.zero)
          (spc ctx pc) rs' :: stk') bound
  | untailcall {stk : List Stackframe} {res : reg} {f' : Function}
      {sp' : Block} {rpc : node} {rs' : regset}
      {stk' : List Stackframe} {bound : Block} {ctx : Context}
      (stacks : match_stacks_inside F m m' stk stk' f' ctx sp' rs')
      (privacy : range_private F m m' sp' ctx.dstk f'.fn_stacksize)
      (stacksize : 0 ≤ f'.fn_stacksize ∧
        f'.fn_stacksize < POfs.max_unsigned)
      (permissions : ∀ ofs, Mem.perm m' sp' ofs .Max .Nonempty →
        0 ≤ ofs ∧ ofs ≤ f'.fn_stacksize)
      (retinfo : ctx.retinfo = some (rpc, res))
      (below : Pos.lt sp' bound) :
      match_stacks F m m' stk
        (.Stackframe res f' (.Vptr sp' POfs.zero) rpc rs' :: stk') bound

/-- `Inliningproof.match_stacks_inside`. -/
inductive match_stacks_inside (F : Meminj) (m m' : Mem) :
    List Stackframe → List Stackframe → Function → Context →
      Block → regset → Prop where
  | base {stk stk' : List Stackframe} {f' : Function} {ctx : Context}
      {sp' : Block} {rs' : regset}
      (stacks : match_stacks F m m' stk stk' sp')
      (retinfo : ctx.retinfo = none)
      (stackdelta : ctx.dstk = 0) :
      match_stacks_inside F m m' stk stk' f' ctx sp' rs'
  | inlined {res : reg} {f : Function} {sp : Block} {pc : node}
      {rs : regset} {stk stk' : List Stackframe} {f' : Function}
      {fenv : funenv} {ctx : Context} {sp' : Block} {rs' : regset}
      {ctx' : Context}
      (stacks : match_stacks_inside F m m' stk stk' f' ctx' sp' rs')
      (compat : fenv_compat prog fenv)
      (body : tr_funbody fenv f'.fn_stacksize ctx' f f'.fn_code)
      (agree : agree_regs F ctx' rs rs')
      (stackptr : F sp = some (sp', ctx'.dstk))
      (padding : range_private F m m' sp'
        (ctx'.dstk + ctx'.mstk) ctx.dstk)
      (result : Pos.le res ctx'.mreg)
      (retinfo : ctx.retinfo = some (spc ctx' pc, sreg ctx' res))
      (below : context_below ctx' ctx)
      (stack : context_stack_call ctx' ctx) :
      match_stacks_inside F m m'
        (.Stackframe res f (.Vptr sp POfs.zero) pc rs :: stk)
        stk' f' ctx sp' rs'

end

/-! ## Properties of matched stacks -/

omit TRANSF oracle in
/-- `Inliningproof.match_stacks_globalenvs`. -/
theorem match_stacks_globalenvs {F : Meminj} {m m' : Mem}
    {stk stk' : List Stackframe} {bound : Block}
    (h : match_stacks prog F m m' stk stk' bound) :
    ∃ b, match_globalenvs prog F b := by
  exact match_stacks.rec
    (motive_1 := fun _ _ _ _ => ∃ b, match_globalenvs prog F b)
    (motive_2 := fun _ _ _ _ _ _ _ => ∃ b, match_globalenvs prog F b)
    (fun hgenv _ => ⟨_, hgenv⟩)
    (fun _ _ _ _ _ _ _ _ _ _ ih => ih)
    (fun _ _ _ _ _ _ ih => ih)
    (fun _ _ _ ih => ih)
    (fun _ _ _ _ _ _ _ _ _ _ ih => ih)
    h

omit TRANSF oracle in
/-- `Inliningproof.match_stacks_inside_globalenvs`. -/
theorem match_stacks_inside_globalenvs {F : Meminj} {m m' : Mem}
    {stk stk' : List Stackframe} {f : Function} {ctx : Context}
    {sp : Block} {rs : regset}
    (h : match_stacks_inside prog F m m' stk stk' f ctx sp rs) :
    ∃ b, match_globalenvs prog F b := by
  exact match_stacks_inside.rec
    (motive_1 := fun _ _ _ _ => ∃ b, match_globalenvs prog F b)
    (motive_2 := fun _ _ _ _ _ _ _ => ∃ b, match_globalenvs prog F b)
    (fun hgenv _ => ⟨_, hgenv⟩)
    (fun _ _ _ _ _ _ _ _ _ _ ih => ih)
    (fun _ _ _ _ _ _ ih => ih)
    (fun _ _ _ ih => ih)
    (fun _ _ _ _ _ _ _ _ _ _ ih => ih)
    h

omit TRANSF oracle in
/-- `Inliningproof.match_globalenvs_preserves_globals`. -/
theorem match_globalenvs_preserves_globals {F : Meminj} {b : Block}
    (h : match_globalenvs prog F b) :
    meminj_preserves_globals (ge prog) F := by
  cases h with
  | intro hdomain himage hsymbols _ hvarinfos =>
      constructor
      · intro id block hsymbol
        exact hdomain block (hsymbols id block hsymbol)
      constructor
      · intro block gv hinfo
        exact hdomain block (hvarinfos block gv hinfo)
      · intro b₁ b₂ delta gv hinfo hmap
        exact (himage b₁ b₂ delta hmap
          (hvarinfos b₂ gv hinfo)).symm

omit TRANSF oracle in
/-- `Inliningproof.match_stacks_inside_globals`. -/
theorem match_stacks_inside_globals {F : Meminj} {m m' : Mem}
    {stk stk' : List Stackframe} {f : Function} {ctx : Context}
    {sp : Block} {rs : regset}
    (h : match_stacks_inside prog F m m' stk stk' f ctx sp rs) :
    meminj_preserves_globals (ge prog) F := by
  obtain ⟨b, hgenv⟩ := match_stacks_inside_globalenvs prog h
  exact match_globalenvs_preserves_globals prog hgenv

omit TRANSF oracle in
/-- `Inliningproof.match_stacks_bound`. -/
theorem match_stacks_bound {F : Meminj} {m m' : Mem}
    {stk stk' : List Stackframe} {bound bound₁ : Block}
    (h : match_stacks prog F m m' stk stk' bound)
    (hle : Pos.le bound bound₁) :
    match_stacks prog F m m' stk stk' bound₁ := by
  cases h with
  | nil hgenv hbelow =>
      exact .nil hgenv (Pos.le_trans hbelow hle)
  | cons hinside hcompat hbody hagree hsp hprivate hsize hperms
      hres hbelow =>
      exact .cons hinside hcompat hbody hagree hsp hprivate hsize hperms
        hres (Pos.lt_le_trans hbelow hle)
  | untailcall hinside hprivate hsize hperms hret hbelow =>
      exact .untailcall hinside hprivate hsize hperms hret
        (Pos.lt_le_trans hbelow hle)

omit TRANSF oracle in
private theorem pos_le_lt_trans {a b c : Pos}
    (hab : Pos.le a b) (hbc : Pos.lt b c) : Pos.lt a c := by
  unfold Pos.le at hab
  unfold Pos.lt at hbc ⊢
  omega

omit TRANSF oracle in
private theorem context_below_dreg {ctx₁ ctx₂ : Context} {r : reg}
    (hctx : context_below ctx₁ ctx₂) (hr : Pos.lt r ctx₁.dreg) :
    Pos.lt r ctx₂.dreg := by
  unfold context_below at hctx
  unfold Pos.le at hctx
  unfold Pos.lt at hr ⊢
  simp only [toNat_posAdd] at hctx
  have hm := Pos.toNat_pos ctx₁.mreg
  omega

omit TRANSF oracle in
mutual

/-- `Inliningproof.match_stacks_invariant`. -/
theorem match_stacks_invariant {F F₁ : Meminj} {m m' m₁ m₁' : Mem}
    (hincr : inject_incr F F₁) {stk stk' : List Stackframe}
    {bound : Block} (h : match_stacks prog F m m' stk stk' bound)
    (hinj : ∀ b₁ b₂ delta, F₁ b₁ = some (b₂, delta) →
      Pos.lt b₂ bound → F b₁ = some (b₂, delta))
    (hperm₁ : ∀ b₁ b₂ delta ofs, F₁ b₁ = some (b₂, delta) →
      Pos.lt b₂ bound → Mem.perm m₁ b₁ ofs .Max .Nonempty →
      Mem.perm m b₁ ofs .Max .Nonempty)
    (hperm₂ : ∀ b ofs, Pos.lt b bound →
      Mem.perm m' b ofs .Cur .Freeable →
      Mem.perm m₁' b ofs .Cur .Freeable)
    (hperm₃ : ∀ b ofs k p, Pos.lt b bound →
      Mem.perm m₁' b ofs k p → Mem.perm m' b ofs k p) :
    match_stacks prog F₁ m₁ m₁' stk stk' bound := by
  cases h with
  | nil hgenv hbelow =>
      cases hgenv with
      | intro hdomain himage hsymbols hfunctions hvarinfos =>
          apply match_stacks.nil
          · exact match_globalenvs.intro
              (fun b hb => hincr b b 0 (hdomain b hb))
              (fun b₁ b₂ delta hmap hb =>
                himage b₁ b₂ delta
                  (hinj b₁ b₂ delta hmap
                    (Pos.lt_le_trans hb hbelow)) hb)
              hsymbols hfunctions hvarinfos
          · exact hbelow
  | cons hinside hcompat hbody hagree hsp hprivate hsize hpermissions
      hresult hbelow =>
      apply match_stacks.cons
      · apply match_stacks_inside_invariant hincr hinside
          (rs₂ := _)
        · intro _ _
          rfl
        · intro b₁ b₂ delta hmap hle
          exact hinj b₁ b₂ delta hmap
            (pos_le_lt_trans hle hbelow)
        · intro b₁ b₂ delta ofs hmap hle hp
          exact hperm₁ b₁ b₂ delta ofs hmap
            (pos_le_lt_trans hle hbelow) hp
        · intro b ofs hle hp
          exact hperm₂ b ofs (pos_le_lt_trans hle hbelow) hp
        · intro b ofs k p hle hp
          exact hperm₃ b ofs k p (pos_le_lt_trans hle hbelow) hp
      · exact hcompat
      · exact hbody
      · exact agree_regs_incr hagree hincr
      · exact hincr _ _ _ hsp
      · apply range_private_invariant hprivate
        · intro b delta ofs hmap hp _
          exact ⟨hinj b _ delta hmap hbelow,
            hperm₁ b _ delta ofs hmap hbelow hp⟩
        · intro ofs hp
          exact hperm₂ _ ofs hbelow hp
      · exact hsize
      · intro ofs hp
        exact hpermissions ofs (hperm₃ _ ofs .Max .Nonempty hbelow hp)
      · exact hresult
      · exact hbelow
  | untailcall hinside hprivate hsize hpermissions hret hbelow =>
      apply match_stacks.untailcall
      · apply match_stacks_inside_invariant hincr hinside
          (rs₂ := _)
        · intro _ _
          rfl
        · intro b₁ b₂ delta hmap hle
          exact hinj b₁ b₂ delta hmap
            (pos_le_lt_trans hle hbelow)
        · intro b₁ b₂ delta ofs hmap hle hp
          exact hperm₁ b₁ b₂ delta ofs hmap
            (pos_le_lt_trans hle hbelow) hp
        · intro b ofs hle hp
          exact hperm₂ b ofs (pos_le_lt_trans hle hbelow) hp
        · intro b ofs k p hle hp
          exact hperm₃ b ofs k p (pos_le_lt_trans hle hbelow) hp
      · apply range_private_invariant hprivate
        · intro b delta ofs hmap hp _
          exact ⟨hinj b _ delta hmap hbelow,
            hperm₁ b _ delta ofs hmap hbelow hp⟩
        · intro ofs hp
          exact hperm₂ _ ofs hbelow hp
      · exact hsize
      · intro ofs hp
        exact hpermissions ofs (hperm₃ _ ofs .Max .Nonempty hbelow hp)
      · exact hret
      · exact hbelow
termination_by 2 * (stk.length + stk'.length)

/-- `Inliningproof.match_stacks_inside_invariant`. -/
theorem match_stacks_inside_invariant {F F₁ : Meminj}
    {m m' m₁ m₁' : Mem} (hincr : inject_incr F F₁)
    {stk stk' : List Stackframe} {f' : Function} {ctx : Context}
    {sp' : Block} {rs₁ : regset}
    (h : match_stacks_inside prog F m m' stk stk' f' ctx sp' rs₁)
    {rs₂ : regset}
    (hregs : ∀ r, Pos.lt r ctx.dreg →
      Regmap.get r rs₂ = Regmap.get r rs₁)
    (hinj : ∀ b₁ b₂ delta, F₁ b₁ = some (b₂, delta) →
      Pos.le b₂ sp' → F b₁ = some (b₂, delta))
    (hperm₁ : ∀ b₁ b₂ delta ofs, F₁ b₁ = some (b₂, delta) →
      Pos.le b₂ sp' → Mem.perm m₁ b₁ ofs .Max .Nonempty →
      Mem.perm m b₁ ofs .Max .Nonempty)
    (hperm₂ : ∀ b ofs, Pos.le b sp' →
      Mem.perm m' b ofs .Cur .Freeable →
      Mem.perm m₁' b ofs .Cur .Freeable)
    (hperm₃ : ∀ b ofs k p, Pos.le b sp' →
      Mem.perm m₁' b ofs k p → Mem.perm m' b ofs k p) :
    match_stacks_inside prog F₁ m₁ m₁' stk stk' f' ctx sp' rs₂ := by
  cases h with
  | base hstacks hret hdelta =>
      apply match_stacks_inside.base
      · apply match_stacks_invariant hincr hstacks
        · intro b₁ b₂ delta hmap hlt
          exact hinj b₁ b₂ delta hmap (Pos.lt_le hlt)
        · intro b₁ b₂ delta ofs hmap hlt hp
          exact hperm₁ b₁ b₂ delta ofs hmap (Pos.lt_le hlt) hp
        · intro b ofs hlt hp
          exact hperm₂ b ofs (Pos.lt_le hlt) hp
        · intro b ofs k p hlt hp
          exact hperm₃ b ofs k p (Pos.lt_le hlt) hp
      · exact hret
      · exact hdelta
  | inlined hinside hcompat hbody hagree hsp hpadding hresult hret hbelow
      hstack =>
      apply match_stacks_inside.inlined
      · apply match_stacks_inside_invariant hincr hinside
        · intro r hr
          exact hregs r (context_below_dreg hbelow hr)
        · exact hinj
        · exact hperm₁
        · exact hperm₂
        · exact hperm₃
      · exact hcompat
      · exact hbody
      · apply agree_regs_invariant (agree_regs_incr hagree hincr)
        intro r _ hr
        exact hregs r (Pos.lt_le_trans hr hbelow)
      · exact hincr _ _ _ hsp
      · apply range_private_invariant hpadding
        · intro b delta ofs hmap hp _
          exact ⟨hinj b _ delta hmap (Pos.le_refl _),
            hperm₁ b _ delta ofs hmap (Pos.le_refl _) hp⟩
        · intro ofs hp
          exact hperm₂ _ ofs (Pos.le_refl _) hp
      · exact hresult
      · exact hret
      · exact hbelow
      · exact hstack
termination_by 2 * (stk.length + stk'.length) + 1

end

omit TRANSF oracle in
/-- `Inliningproof.match_stacks_empty`. -/
theorem match_stacks_empty {F : Meminj} {m m' : Mem}
    {stk stk' : List Stackframe} {bound : Block}
    (h : match_stacks prog F m m' stk stk' bound) (hempty : stk = []) :
    stk' = [] := by
  refine match_stacks.rec
    (motive_1 := fun stk stk' _ _ => stk = [] → stk' = [])
    (motive_2 := fun stk stk' _ ctx _ _ _ =>
      stk = [] → stk' = [] ∧ ctx.retinfo = none)
    ?_ ?_ ?_ ?_ ?_ h hempty
  all_goals simp_all

omit TRANSF oracle in
/-- `Inliningproof.match_stacks_inside_empty`. -/
theorem match_stacks_inside_empty {F : Meminj} {m m' : Mem}
    {stk stk' : List Stackframe} {f : Function} {ctx : Context}
    {sp : Block} {rs : regset}
    (h : match_stacks_inside prog F m m' stk stk' f ctx sp rs)
    (hempty : stk = []) : stk' = [] ∧ ctx.retinfo = none := by
  refine match_stacks_inside.rec
    (motive_1 := fun stk stk' _ _ => stk = [] → stk' = [])
    (motive_2 := fun stk stk' _ ctx _ _ _ =>
      stk = [] → stk' = [] ∧ ctx.retinfo = none)
    ?_ ?_ ?_ ?_ ?_ h hempty
  all_goals simp_all

/-! ## Preservation by register assignment and memory stores -/

omit TRANSF oracle in
/-- `Inliningproof.match_stacks_inside_set_reg`. -/
theorem match_stacks_inside_set_reg {F : Meminj} {m m' : Mem}
    {stk stk' : List Stackframe} {f' : Function} {ctx : Context}
    {sp' : Block} {rs' : regset} {r : reg} {v : Val}
    (h : match_stacks_inside prog F m m' stk stk' f' ctx sp' rs') :
    match_stacks_inside prog F m m' stk stk' f' ctx sp'
      (Regmap.set (sreg ctx r) v rs') := by
  apply match_stacks_inside_invariant prog (inject_incr_refl F) h
  · intro r' hr
    exact Regmap.gso r' (sreg ctx r) v rs'
      (sreg_below_diff ctx hr).symm
  · intro _ _ _ hmap _
    exact hmap
  · intro _ _ _ _ _ _ hp
    exact hp
  · intro _ _ _ hp
    exact hp
  · intro _ _ _ _ _ hp
    exact hp

omit TRANSF oracle in
/-- `Inliningproof.match_stacks_inside_set_res`. -/
theorem match_stacks_inside_set_res {F : Meminj} {m m' : Mem}
    {stk stk' : List Stackframe} {f' : Function} {ctx : Context}
    {sp' : Block} {rs' : regset} {res : BuiltinRes reg} {v : Val}
    (h : match_stacks_inside prog F m m' stk stk' f' ctx sp' rs') :
    match_stacks_inside prog F m m' stk stk' f' ctx sp'
      (regmap_setres (sbuiltinres ctx res) v rs') := by
  cases res with
  | BR r => exact match_stacks_inside_set_reg prog h
  | BR_none => exact h
  | BR_splitlong _ _ => exact h

omit TRANSF oracle in
/-- `Inliningproof.match_stacks_inside_store`. -/
theorem match_stacks_inside_store {F : Meminj} {m m' m₁ m₁' : Mem}
    {stk stk' : List Stackframe} {f' : Function} {ctx : Context}
    {sp' : Block} {rs' : regset} {chunk chunk' : MemoryChunk}
    {addr addr' v v' : Val}
    (h : match_stacks_inside prog F m m' stk stk' f' ctx sp' rs')
    (hstore : Mem.storev chunk m addr v = some m₁)
    (hstore' : Mem.storev chunk' m' addr' v' = some m₁') :
    match_stacks_inside prog F m₁ m₁' stk stk' f' ctx sp' rs' := by
  cases addr <;> try { simp [Mem.storev] at hstore }
  case Vptr b ofs =>
    have hraw := Mem.storev_store chunk b ofs v m m₁ hstore
    cases addr' <;> try { simp [Mem.storev] at hstore' }
    case Vptr b' ofs' =>
      have hraw' := Mem.storev_store chunk' b' ofs' v' m' m₁' hstore'
      apply match_stacks_inside_invariant prog (inject_incr_refl F) h
      · intro _ _
        rfl
      · intro _ _ _ hmap _
        exact hmap
      · intro b₁ _ _ q _ _ hp
        exact Mem.perm_store_2 chunk m b (POfs.unsigned ofs) v m₁
          hraw b₁ q .Max .Nonempty hp
      · intro b₂ q _ hp
        exact Mem.perm_store_1 chunk' m' b' (POfs.unsigned ofs') v' m₁'
          hraw' b₂ q .Cur .Freeable hp
      · intro b₂ q k p _ hp
        exact Mem.perm_store_2 chunk' m' b' (POfs.unsigned ofs') v' m₁'
          hraw' b₂ q k p hp

/-! ## Preservation by allocation and freeing -/

omit TRANSF oracle in
/-- `Inliningproof.match_stacks_inside_alloc_left`. -/
theorem match_stacks_inside_alloc_left {F F₁ : Meminj} {m m' m₁ : Mem}
    {stk stk' : List Stackframe} {f' : Function} {ctx : Context}
    {sp' : Block} {rs' : regset}
    (h : match_stacks_inside prog F m m' stk stk' f' ctx sp' rs')
    {sz : Int} {b : Block} {delta : Int}
    (halloc : Mem.alloc m 0 sz = (m₁, b))
    (hincr : inject_incr F F₁)
    (hnew : F₁ b = some (sp', delta))
    (hother : ∀ b₁, b₁ ≠ b → F₁ b₁ = F b₁)
    (hdelta : ctx.dstk ≤ delta) :
    match_stacks_inside prog F₁ m₁ m' stk stk' f' ctx sp' rs' := by
  cases h with
  | base hstacks hret hdstk =>
      apply match_stacks_inside.base
      · apply match_stacks_invariant prog hincr hstacks
        · intro b₁ b₂ d hmap hlt
          by_cases heq : b₁ = b
          · subst b₁
            rw [hnew] at hmap
            cases hmap
            exact (Pos.lt_irrefl sp' hlt).elim
          · rw [← hother b₁ heq]
            exact hmap
        · intro b₁ b₂ d ofs hmap hlt hp
          have hp' := Mem.perm_alloc_inv m 0 sz m₁ b halloc b₁ ofs
            .Max .Nonempty hp
          by_cases heq : b₁ = b
          · subst b₁
            rw [hnew] at hmap
            cases hmap
            exact (Pos.lt_irrefl sp' hlt).elim
          · simpa [heq] using hp'
        · intro _ _ _ hp
          exact hp
        · intro _ _ _ _ _ hp
          exact hp
      · exact hret
      · exact hdstk
  | inlined hinside hcompat hbody hagree hsp hpadding hresult hret hbelow
      hstack =>
      apply match_stacks_inside.inlined
      · apply match_stacks_inside_alloc_left hinside halloc hincr hnew hother
        unfold context_stack_call at hstack
        omega
      · exact hcompat
      · exact hbody
      · exact agree_regs_incr hagree hincr
      · exact hincr _ _ _ hsp
      · apply range_private_invariant hpadding
        · intro b₁ d ofs hmap hp hrange
          have hp' := Mem.perm_alloc_inv m 0 sz m₁ b halloc b₁ ofs
            .Max .Nonempty hp
          by_cases heq : b₁ = b
          · subst b₁
            have hbounds := Mem.perm_alloc_3 m 0 sz m₁ b halloc ofs
              .Max .Nonempty hp
            rw [hnew] at hmap
            cases hmap
            omega
          · exact ⟨by simpa [hother b₁ heq] using hmap,
              by simpa [heq] using hp'⟩
        · intro _ hp
          exact hp
      · exact hresult
      · exact hret
      · exact hbelow
      · exact hstack
termination_by stk.length

omit TRANSF oracle in
/-- `Inliningproof.match_stacks_free_left`. -/
theorem match_stacks_free_left {F : Meminj} {m m' m₁ : Mem}
    {stk stk' : List Stackframe} {bound b : Block} {lo hi : Int}
    (h : match_stacks prog F m m' stk stk' bound)
    (hfree : Mem.free m b lo hi = some m₁) :
    match_stacks prog F m₁ m' stk stk' bound := by
  apply match_stacks_invariant prog (inject_incr_refl F) h
  · intro _ _ _ hmap _
    exact hmap
  · intro b₁ _ _ ofs _ _ hp
    exact Mem.perm_free_3 m b lo hi m₁ hfree b₁ ofs
      .Max .Nonempty hp
  · intro _ _ _ hp
    exact hp
  · intro _ _ _ _ _ hp
    exact hp

omit TRANSF oracle in
/-- `Inliningproof.match_stacks_free_right`. -/
theorem match_stacks_free_right {F : Meminj} {m m' m₁' : Mem}
    {stk stk' : List Stackframe} {bound : Block} {lo hi : Int}
    (h : match_stacks prog F m m' stk stk' bound)
    (hfree : Mem.free m' bound lo hi = some m₁') :
    match_stacks prog F m m₁' stk stk' bound := by
  apply match_stacks_invariant prog (inject_incr_refl F) h
  · intro _ _ _ hmap _
    exact hmap
  · intro _ _ _ _ _ _ hp
    exact hp
  · intro b ofs hlt hp
    apply Mem.perm_free_1 m' bound lo hi m₁' hfree b ofs
      .Cur .Freeable
    · left
      intro heq
      subst b
      exact Pos.lt_irrefl bound hlt
    · exact hp
  · intro b ofs k p _ hp
    exact Mem.perm_free_3 m' bound lo hi m₁' hfree b ofs k p hp

/-! ## Preservation by external calls -/

omit TRANSF oracle in
private theorem separated_mapping_old {F₁ F₂ : Meminj} {m₁ m₁' : Mem}
    (hincr : inject_incr F₁ F₂)
    (hsep : inject_separated F₁ F₂ m₁ m₁')
    {b₁ b₂ : Block} {delta : Int} (hmap : F₂ b₁ = some (b₂, delta))
    (hvalid : Mem.valid_block m₁' b₂) :
    F₁ b₁ = some (b₂, delta) := by
  cases hold : F₁ b₁ with
  | none =>
      exact ((hsep b₁ b₂ delta hold hmap).2 hvalid).elim
  | some image =>
      obtain ⟨b, d⟩ := image
      have hsame := hincr b₁ b d hold
      rw [hmap] at hsame
      cases hsame
      rfl

omit TRANSF oracle in
private theorem mapped_source_valid {F : Meminj} {m m' : Mem}
    (hinj : Mem.inject F m m') {b b' : Block} {delta : Int}
    (hmap : F b = some (b', delta)) : Mem.valid_block m b := by
  by_cases hvalid : Mem.valid_block m b
  · exact hvalid
  · have hnone := hinj.mi_freeblocks b hvalid
    rw [hmap] at hnone
    contradiction

omit TRANSF oracle in
mutual

/-- `Inliningproof.match_stacks_extcall`. -/
theorem match_stacks_extcall {F₁ F₂ : Meminj}
    {m₁ m₂ m₁' m₂' : Mem}
    (hmax : ∀ b ofs p, Mem.valid_block m₁ b →
      Mem.perm m₂ b ofs .Max p → Mem.perm m₁ b ofs .Max p)
    (hmax' : ∀ b ofs p, Mem.valid_block m₁' b →
      Mem.perm m₂' b ofs .Max p → Mem.perm m₁' b ofs .Max p)
    (hunch : Mem.unchanged_on (loc_out_of_reach F₁ m₁) m₁' m₂')
    (hmeminj : Mem.inject F₁ m₁ m₁')
    (hincr : inject_incr F₁ F₂)
    (hsep : inject_separated F₁ F₂ m₁ m₁')
    {stk stk' : List Stackframe} {bound : Block}
    (h : match_stacks prog F₁ m₁ m₁' stk stk' bound)
    (hbound : Pos.le bound m₁'.nextblock) :
    match_stacks prog F₂ m₂ m₂' stk stk' bound := by
  cases h with
  | nil hgenv hbelow =>
      cases hgenv with
      | intro hdomain himage hsymbols hfunctions hvarinfos =>
          apply match_stacks.nil
          · exact match_globalenvs.intro
              (fun b hb => hincr b b 0 (hdomain b hb))
              (fun b₁ b₂ delta hmap hb =>
                have hvalid : Mem.valid_block m₁' b₂ :=
                  Pos.lt_le_trans hb (Pos.le_trans hbelow hbound)
                himage b₁ b₂ delta
                  (separated_mapping_old hincr hsep hmap hvalid) hb)
              hsymbols hfunctions hvarinfos
          · exact hbelow
  | cons hinside hcompat hbody hagree hsp hprivate hsize hpermissions
      hresult hbelow =>
      have hvalid : Mem.valid_block m₁' _ :=
        Pos.lt_le_trans hbelow hbound
      apply match_stacks.cons
      · exact match_stacks_inside_extcall hmax hmax' hunch hmeminj hincr
          hsep hinside hvalid
      · exact hcompat
      · exact hbody
      · exact agree_regs_incr hagree hincr
      · exact hincr _ _ _ hsp
      · exact range_private_extcall hprivate hmax hunch hmeminj hincr hsep
          hvalid
      · exact hsize
      · intro ofs hp
        exact hpermissions ofs (hmax' _ ofs .Nonempty hvalid hp)
      · exact hresult
      · exact hbelow
  | untailcall hinside hprivate hsize hpermissions hret hbelow =>
      have hvalid : Mem.valid_block m₁' _ :=
        Pos.lt_le_trans hbelow hbound
      apply match_stacks.untailcall
      · exact match_stacks_inside_extcall hmax hmax' hunch hmeminj hincr
          hsep hinside hvalid
      · exact range_private_extcall hprivate hmax hunch hmeminj hincr hsep
          hvalid
      · exact hsize
      · intro ofs hp
        exact hpermissions ofs (hmax' _ ofs .Nonempty hvalid hp)
      · exact hret
      · exact hbelow
termination_by 2 * (stk.length + stk'.length)

/-- `Inliningproof.match_stacks_inside_extcall`. -/
theorem match_stacks_inside_extcall {F₁ F₂ : Meminj}
    {m₁ m₂ m₁' m₂' : Mem}
    (hmax : ∀ b ofs p, Mem.valid_block m₁ b →
      Mem.perm m₂ b ofs .Max p → Mem.perm m₁ b ofs .Max p)
    (hmax' : ∀ b ofs p, Mem.valid_block m₁' b →
      Mem.perm m₂' b ofs .Max p → Mem.perm m₁' b ofs .Max p)
    (hunch : Mem.unchanged_on (loc_out_of_reach F₁ m₁) m₁' m₂')
    (hmeminj : Mem.inject F₁ m₁ m₁')
    (hincr : inject_incr F₁ F₂)
    (hsep : inject_separated F₁ F₂ m₁ m₁')
    {stk stk' : List Stackframe} {f' : Function} {ctx : Context}
    {sp' : Block} {rs' : regset}
    (h : match_stacks_inside prog F₁ m₁ m₁' stk stk' f' ctx sp' rs')
    (hvalid : Mem.valid_block m₁' sp') :
    match_stacks_inside prog F₂ m₂ m₂' stk stk' f' ctx sp' rs' := by
  cases h with
  | base hstacks hret hdelta =>
      apply match_stacks_inside.base
      · exact match_stacks_extcall hmax hmax' hunch hmeminj hincr hsep
          hstacks (Pos.lt_le hvalid)
      · exact hret
      · exact hdelta
  | inlined hinside hcompat hbody hagree hsp hpadding hresult hret hbelow
      hstack =>
      apply match_stacks_inside.inlined
      · exact match_stacks_inside_extcall hmax hmax' hunch hmeminj hincr
          hsep hinside hvalid
      · exact hcompat
      · exact hbody
      · exact agree_regs_incr hagree hincr
      · exact hincr _ _ _ hsp
      · exact range_private_extcall hpadding hmax hunch hmeminj hincr hsep
          hvalid
      · exact hresult
      · exact hret
      · exact hbelow
      · exact hstack
termination_by 2 * (stk.length + stk'.length) + 1

end

/-! ## Context change for an inlined tail call -/

omit TRANSF oracle in
/-- `Inliningproof.align_unchanged`. -/
theorem align_unchanged (n amount : Int) (hpos : 0 < amount)
    (hdiv : amount ∣ n) : align n amount = n := by
  exact align_same n amount hpos hdiv

omit TRANSF oracle in
private theorem context_below_trans {ctx₁ ctx₂ ctx₃ : Context}
    (h₁₂ : context_below ctx₁ ctx₂)
    (h₂₃ : context_below ctx₂ ctx₃) :
    context_below ctx₁ ctx₃ := by
  unfold context_below at h₁₂ h₂₃ ⊢
  unfold Pos.le at h₁₂ h₂₃ ⊢
  simp only [toNat_posAdd] at h₁₂ h₂₃ ⊢
  have hd := Pos.toNat_pos ctx₂.dreg
  have hm := Pos.toNat_pos ctx₂.mreg
  omega

omit TRANSF oracle in
/-- `Inliningproof.match_stacks_inside_inlined_tailcall`. -/
theorem match_stacks_inside_inlined_tailcall {fenv : funenv} {F : Meminj}
    {m m' : Mem} {stk stk' : List Stackframe} {f' : Function}
    {ctx ctx' : Context} {sp' : Block} {rs' : regset} {f : Function}
    (h : match_stacks_inside prog F m m' stk stk' f' ctx sp' rs')
    (hbelow : context_below ctx ctx')
    (hstack : context_stack_tailcall ctx f ctx')
    (hretinfo : ctx'.retinfo = ctx.retinfo)
    (hprivate : range_private F m m' sp' ctx.dstk f'.fn_stacksize)
    (hbody : tr_funbody fenv f'.fn_stacksize ctx' f f'.fn_code) :
    match_stacks_inside prog F m m' stk stk' f' ctx' sp' rs' := by
  cases h with
  | base hstacks hret hdelta =>
      apply match_stacks_inside.base hstacks
      · exact hretinfo.trans hret
      · unfold context_stack_tailcall at hstack
        rw [hstack, hdelta]
        exact align_unchanged 0 (min_safe_alignment f.fn_stacksize)
          (min_safe_alignment_pos f.fn_stacksize)
          (Int.dvd_zero _)
  | inlined hinside hcompat hinnerbody hagree hsp hpadding hresult hret
      hinnerbelow hinnerstack =>
      have hdstk : ctx.dstk ≤ ctx'.dstk := by
        unfold context_stack_tailcall at hstack
        rw [hstack]
        exact align_le ctx.dstk (min_safe_alignment f.fn_stacksize)
          (min_safe_alignment_pos f.fn_stacksize)
      have hbound : ctx'.dstk ≤ f'.fn_stacksize := by
        cases hbody with
        | intro _ _ _ _ _ hstackbound => omega
      apply match_stacks_inside.inlined
      · exact hinside
      · exact hcompat
      · exact hinnerbody
      · exact hagree
      · exact hsp
      · intro ofs hofs
        by_cases hold : ofs < ctx.dstk
        · exact hpadding ofs ⟨hofs.1, hold⟩
        · apply hprivate ofs
          constructor
          · exact Int.le_of_not_gt hold
          · omega
      · exact hresult
      · exact hretinfo.trans hret
      · exact context_below_trans hinnerbelow hbelow
      · unfold context_stack_call at hinnerstack ⊢
        exact ⟨hinnerstack.1,
          Int.le_trans hinnerstack.2 hdstk⟩

/-! ## Relating states -/

omit TRANSF oracle in
/-- `Inliningproof.match_states`. -/
inductive match_states : RTL.State → RTL.State → Prop where
  | regular {stk : List Stackframe} {f : Function} {sp : Block}
      {pc : node} {rs : regset} {m : Mem} {stk' : List Stackframe}
      {f' : Function} {sp' : Block} {rs' : regset} {m' : Mem}
      {F : Meminj} {fenv : funenv} {ctx : Context}
      (stacks : match_stacks_inside prog F m m' stk stk' f' ctx sp' rs')
      (compat : fenv_compat prog fenv)
      (body : tr_funbody fenv f'.fn_stacksize ctx f f'.fn_code)
      (agree : agree_regs F ctx rs rs')
      (stackptr : F sp = some (sp', ctx.dstk))
      (meminj : Mem.inject F m m')
      (valid : Mem.valid_block m' sp')
      (privacy : range_private F m m' sp'
        (ctx.dstk + ctx.mstk) f'.fn_stacksize)
      (stacksize : 0 ≤ f'.fn_stacksize ∧
        f'.fn_stacksize < POfs.max_unsigned)
      (permissions : ∀ ofs, Mem.perm m' sp' ofs .Max .Nonempty →
        0 ≤ ofs ∧ ofs ≤ f'.fn_stacksize) :
      match_states
        (.State stk f (.Vptr sp POfs.zero) pc rs m)
        (.State stk' f' (.Vptr sp' POfs.zero) (spc ctx pc) rs' m')
  | call {stk : List Stackframe} {fd : fundef} {args : List Val}
      {m : Mem} {stk' : List Stackframe} {fd' : fundef}
      {args' : List Val} {m' : Mem} {cunit : RTL.program} {F : Meminj}
      (stacks : match_stacks prog F m m' stk stk' m'.nextblock)
      (linked : linkorder cunit prog)
      (fundef : Inlining.transf_fundef (funenv_program cunit) fd = .ok fd')
      (values : Val.inject_list F args args')
      (meminj : Mem.inject F m m') :
      match_states (.Callstate stk fd args m) (.Callstate stk' fd' args' m')
  | call_regular {stk : List Stackframe} {f : Function}
      {vargs : List Val} {m : Mem} {stk' : List Stackframe}
      {f' : Function} {sp' : Block} {rs' : regset} {m' : Mem}
      {F : Meminj} {fenv : funenv} {ctx ctx' : Context}
      {pc' pc₁' : node} {rargs : List reg}
      (stacks : match_stacks_inside prog F m m' stk stk' f' ctx sp' rs')
      (compat : fenv_compat prog fenv)
      (body : tr_funbody fenv f'.fn_stacksize ctx f f'.fn_code)
      (below : context_below ctx' ctx)
      (nop : PTree.get pc' f'.fn_code = some (.Inop pc₁'))
      (moves : tr_moves f'.fn_code pc₁' (sregs ctx' rargs)
        (sregs ctx f.fn_params) (spc ctx f.fn_entrypoint))
      (values : ListForall2 (val_reg_charact F ctx' rs') vargs rargs)
      (meminj : Mem.inject F m m')
      (valid : Mem.valid_block m' sp')
      (privacy : range_private F m m' sp' ctx.dstk f'.fn_stacksize)
      (stacksize : 0 ≤ f'.fn_stacksize ∧
        f'.fn_stacksize < POfs.max_unsigned)
      (permissions : ∀ ofs, Mem.perm m' sp' ofs .Max .Nonempty →
        0 ≤ ofs ∧ ofs ≤ f'.fn_stacksize) :
      match_states (.Callstate stk (.Internal f) vargs m)
        (.State stk' f' (.Vptr sp' POfs.zero) pc' rs' m')
  | return_ {stk : List Stackframe} {v : Val} {m : Mem}
      {stk' : List Stackframe} {v' : Val} {m' : Mem} {F : Meminj}
      (stacks : match_stacks prog F m m' stk stk' m'.nextblock)
      (value : Val.inject F v v') (meminj : Mem.inject F m m') :
      match_states (.Returnstate stk v m) (.Returnstate stk' v' m')
  | return_regular {stk : List Stackframe} {v : Val} {m : Mem}
      {stk' : List Stackframe} {f' : Function} {sp' : Block}
      {rs' : regset} {m' : Mem} {F : Meminj} {ctx : Context}
      {pc' : node} {ores : Option reg} {rinfo : node × reg}
      (stacks : match_stacks_inside prog F m m' stk stk' f' ctx sp' rs')
      (retinfo : ctx.retinfo = some rinfo)
      (instruction : PTree.get pc' f'.fn_code =
        some (inline_return ctx ores rinfo))
      (value : match ores with
        | none => v = .Vundef
        | some r => Val.inject F v (Regmap.get (sreg ctx r) rs'))
      (meminj : Mem.inject F m m')
      (valid : Mem.valid_block m' sp')
      (privacy : range_private F m m' sp' ctx.dstk f'.fn_stacksize)
      (stacksize : 0 ≤ f'.fn_stacksize ∧
        f'.fn_stacksize < POfs.max_unsigned)
      (permissions : ∀ ofs, Mem.perm m' sp' ofs .Max .Nonempty →
        0 ≤ ofs ∧ ofs ≤ f'.fn_stacksize) :
      match_states (.Returnstate stk v m)
        (.State stk' f' (.Vptr sp' POfs.zero) pc' rs' m')

omit TRANSF oracle in
/-- `Inliningproof.measure`. -/
def measure : RTL.State → Nat
  | .State _ _ _ _ _ _ => 1
  | .Callstate _ _ _ _ => 0
  | .Returnstate _ _ _ => 0

omit TRANSF oracle in
/-- `Inliningproof.tr_funbody_inv`. -/
theorem tr_funbody_inv {fenv : funenv} {sz : Int} {ctx : Context}
    {f : Function} {c : code} {pc : node} {i : Instruction}
    (hbody : tr_funbody fenv sz ctx f c)
    (hcode : PTree.get pc f.fn_code = some i) :
    tr_instr fenv sz ctx pc i c := by
  cases hbody with
  | intro _ hinstr _ _ _ _ => exact hinstr pc i hcode

omit TRANSF oracle in
private theorem stack_pointer_inject {F : Meminj} {sp sp' : Block}
    {delta : Int} (hmap : F sp = some (sp', delta)) :
    Val.inject F (.Vptr sp POfs.zero) (.Vptr sp' (POfs.repr delta)) := by
  apply Val.inject.inject_ptr sp POfs.zero sp' (POfs.repr delta) delta hmap
  rw [POfs.add_commut, POfs.add_zero]

private theorem eval_operation_match {F : Meminj} {m m' : Mem}
    {stk stk' : List Stackframe} {f' : Function} {ctx : Context}
    {sp sp' : Block} {rs rs' : regset} {op : Operation}
    {args : List reg} {v : Val}
    (hstacks : match_stacks_inside prog F m m' stk stk' f' ctx sp' rs')
    (hsp : F sp = some (sp', ctx.dstk))
    (hregs : agree_regs F ctx rs rs') (hmem : Mem.inject F m m')
    (heval : eval_operation (ge prog) (.Vptr sp POfs.zero) op
      (rs ## args) m = some v) :
    ∃ v', eval_operation (tge tprog) (.Vptr sp' POfs.zero) (sop ctx op)
        (rs' ## sregs ctx args) m' = some v' ∧ Val.inject F v v' := by
  obtain ⟨bound, hglobal⟩ := match_stacks_inside_globalenvs prog hstacks
  obtain ⟨v', heval', hinj⟩ := eval_operation_inj (ge prog) (tge tprog)
    (fun b₁ ofs b₂ delta hf hp =>
      Mem.valid_pointer_inject_val hmem hp
        (.inject_ptr b₁ ofs b₂ (POfs.add ofs (POfs.repr delta))
          delta hf rfl))
    (fun b₁ ofs b₂ delta hf hp =>
      Mem.weak_valid_pointer_inject_val hmem hp
        (.inject_ptr b₁ ofs b₂ (POfs.add ofs (POfs.repr delta))
          delta hf rfl))
    (fun _ _ _ _ hf hp =>
      Mem.weak_valid_pointer_inject_no_overflow hmem hp hf)
    (fun _ _ _ _ _ _ _ _ hne hp₁ hp₂ hf₁ hf₂ =>
      Mem.different_pointers_inject hmem hne hp₁ hp₂ hf₁ hf₂)
    (fun id ofs _ => symbol_address_agree prog tprog TRANSF hglobal id ofs)
    (stack_pointer_inject hsp) (agree_val_regs args hregs) heval
  refine ⟨v', ?_, hinj⟩
  unfold sop
  rw [eval_shift_stack_operation]
  simpa [sregs] using heval'

private theorem eval_addressing_match {F : Meminj} {m m' : Mem}
    {stk stk' : List Stackframe} {f' : Function} {ctx : Context}
    {sp sp' : Block} {rs rs' : regset} {addr : Addressing}
    {args : List reg} {v : Val}
    (hstacks : match_stacks_inside prog F m m' stk stk' f' ctx sp' rs')
    (hsp : F sp = some (sp', ctx.dstk))
    (hregs : agree_regs F ctx rs rs')
    (heval : eval_addressing (ge prog) (.Vptr sp POfs.zero) addr
      (rs ## args) = some v) :
    ∃ v', eval_addressing (tge tprog) (.Vptr sp' POfs.zero)
        (saddr ctx addr) (rs' ## sregs ctx args) = some v' ∧
      Val.inject F v v' := by
  obtain ⟨bound, hglobal⟩ := match_stacks_inside_globalenvs prog hstacks
  obtain ⟨v', heval', hinj⟩ := eval_addressing_inj (ge prog) (tge tprog)
    (fun id ofs _ => symbol_address_agree prog tprog TRANSF hglobal id ofs)
    (stack_pointer_inject hsp) (agree_val_regs args hregs) heval
  refine ⟨v', ?_, hinj⟩
  unfold saddr
  rw [eval_shift_stack_addressing]
  simpa [sregs] using heval'

omit TRANSF oracle in
private theorem eval_condition_match {F : Meminj} {m m' : Mem}
    {ctx : Context} {rs rs' : regset} {cond : Condition}
    {args : List reg} {b : Bool} (hregs : agree_regs F ctx rs rs')
    (hmem : Mem.inject F m m')
    (heval : eval_condition cond (rs ## args) m = some b) :
    eval_condition cond (rs' ## sregs ctx args) m' = some b := by
  apply eval_condition_inj
    (fun b₁ ofs b₂ delta hf hp =>
      Mem.valid_pointer_inject_val hmem hp
        (.inject_ptr b₁ ofs b₂ (POfs.add ofs (POfs.repr delta))
          delta hf rfl))
    (fun b₁ ofs b₂ delta hf hp =>
      Mem.weak_valid_pointer_inject_val hmem hp
        (.inject_ptr b₁ ofs b₂ (POfs.add ofs (POfs.repr delta))
          delta hf rfl))
    (fun _ _ _ _ hf hp =>
      Mem.weak_valid_pointer_inject_no_overflow hmem hp hf)
    (fun _ _ _ _ _ _ _ _ hne hp₁ hp₂ hf₁ hf₂ =>
      Mem.different_pointers_inject hmem hne hp₁ hp₂ hf₁ hf₂)
    (by simpa [sregs] using agree_val_regs args hregs) heval

omit TRANSF oracle in
private def simulation_result [ExternalCalls] (prog tprog : RTL.program)
    (S₁ : RTL.State) (t : Trace) (S₂ S₁' : RTL.State) : Prop :=
  (∃ S₂', Smallstep.Plus RTL.Step (tge tprog) S₁' t S₂' ∧
    match_states prog S₂ S₂') ∨
  (measure S₂ < measure S₁ ∧ t = E0 ∧ match_states prog S₂ S₁')

omit TRANSF oracle in
private theorem perm_storev_forward {chunk : MemoryChunk} {m m' : Mem}
    {addr v : Val} (hstore : Mem.storev chunk m addr v = some m')
    {b : Block} {ofs : Int} {k : PermKind} {p : Permission}
    (hp : Mem.perm m b ofs k p) : Mem.perm m' b ofs k p := by
  cases addr <;> try { simp [Mem.storev] at hstore }
  case Vptr block ptr =>
    exact Mem.perm_store_1 chunk m block (POfs.unsigned ptr) v m'
      (Mem.storev_store chunk block ptr v m m' hstore) b ofs k p hp

omit TRANSF oracle in
private theorem perm_storev_backward {chunk : MemoryChunk} {m m' : Mem}
    {addr v : Val} (hstore : Mem.storev chunk m addr v = some m')
    {b : Block} {ofs : Int} {k : PermKind} {p : Permission}
    (hp : Mem.perm m' b ofs k p) : Mem.perm m b ofs k p := by
  cases addr <;> try { simp [Mem.storev] at hstore }
  case Vptr block ptr =>
    exact Mem.perm_store_2 chunk m block (POfs.unsigned ptr) v m'
      (Mem.storev_store chunk block ptr v m m' hstore) b ofs k p hp

omit TRANSF oracle in
private theorem valid_block_storev {chunk : MemoryChunk} {m m' : Mem}
    {addr v : Val} (hstore : Mem.storev chunk m addr v = some m')
    {b : Block} (hvalid : Mem.valid_block m b) : Mem.valid_block m' b := by
  cases addr <;> try { simp [Mem.storev] at hstore }
  case Vptr block ptr =>
    exact Mem.store_valid_block_1 chunk m block (POfs.unsigned ptr) v m'
      (Mem.storev_store chunk block ptr v m m' hstore) b hvalid

omit TRANSF in
private theorem simulate_exec_Inop [ExternalCalls]
    {stk : List Stackframe} {f : Function} {sp : Val} {pc : node}
    {rs : regset} {m : Mem} {pc' : node}
    (hcode : PTree.get pc f.fn_code = some (.Inop pc'))
    {target : RTL.State}
    (hmatch : match_states prog (.State stk f sp pc rs m) target) :
    simulation_result prog tprog (.State stk f sp pc rs m) E0
      (.State stk f sp pc' rs m) target := by
  cases hmatch with
  | @regular _ _ _ _ _ _ _ _ _ _ _ _ _ ctx hstacks hcompat hbody
      hagree hsp hmem hvalid hprivate hsize hpermissions =>
      have htr := tr_funbody_inv hbody hcode
      cases htr with
      | nop hcode' =>
          apply Or.inl
          refine ⟨_, Smallstep.plus_one RTL.Step
            (.exec_Inop _ _ _ _ _ _ _ hcode'), ?_⟩
          exact .regular hstacks hcompat hbody hagree hsp hmem hvalid
            hprivate hsize hpermissions

private theorem simulate_exec_Iop [ExternalCalls]
    {stk : List Stackframe} {f : Function} {sp : Val} {pc : node}
    {rs : regset} {m : Mem} {op : Operation} {args : List reg}
    {res : reg} {pc' : node} {v : Val}
    (hcode : PTree.get pc f.fn_code = some (.Iop op args res pc'))
    (heval : eval_operation (ge prog) sp op (rs ## args) m = some v)
    {target : RTL.State}
    (hmatch : match_states prog (.State stk f sp pc rs m) target) :
    simulation_result prog tprog (.State stk f sp pc rs m) E0
      (.State stk f sp pc' (Regmap.set res v rs) m) target := by
  cases hmatch with
  | regular hstacks hcompat hbody hagree hsp hmem hvalid hprivate hsize
      hpermissions =>
      have htr := tr_funbody_inv hbody hcode
      cases htr with
      | op hbound hcode' =>
          obtain ⟨v', heval', hinj⟩ := eval_operation_match prog tprog TRANSF
            hstacks hsp hagree hmem heval
          apply Or.inl
          refine ⟨_, Smallstep.plus_one RTL.Step
            (.exec_Iop _ _ _ _ _ _ _ _ _ _ _ hcode' heval'), ?_⟩
          exact .regular (match_stacks_inside_set_reg prog hstacks)
            hcompat hbody (agree_set_reg hagree hinj hbound) hsp hmem hvalid
            hprivate hsize hpermissions

private theorem simulate_exec_Iload [ExternalCalls]
    {stk : List Stackframe} {f : Function} {sp : Val} {pc : node}
    {rs : regset} {m : Mem} {chunk : MemoryChunk} {addr : Addressing}
    {args : List reg} {dst : reg} {pc' : node} {a v : Val}
    (hcode : PTree.get pc f.fn_code = some (.Iload chunk addr args dst pc'))
    (haddr : eval_addressing (ge prog) sp addr (rs ## args) = some a)
    (hload : Mem.loadv chunk m a = some v) {target : RTL.State}
    (hmatch : match_states prog (.State stk f sp pc rs m) target) :
    simulation_result prog tprog (.State stk f sp pc rs m) E0
      (.State stk f sp pc' (Regmap.set dst v rs) m) target := by
  cases hmatch with
  | regular hstacks hcompat hbody hagree hsp hmem hvalid hprivate hsize
      hpermissions =>
      have htr := tr_funbody_inv hbody hcode
      cases htr with
      | load hbound hcode' =>
          obtain ⟨a', haddr', hainj⟩ := eval_addressing_match prog tprog
            TRANSF hstacks hsp hagree haddr
          obtain ⟨v', hload', hvinj⟩ := Mem.loadv_inject hmem hload hainj
          apply Or.inl
          refine ⟨_, Smallstep.plus_one RTL.Step
            (.exec_Iload _ _ _ _ _ _ _ _ _ _ _ _ _ hcode' haddr' hload'), ?_⟩
          exact .regular (match_stacks_inside_set_reg prog hstacks)
            hcompat hbody (agree_set_reg hagree hvinj hbound) hsp hmem hvalid
            hprivate hsize hpermissions

private theorem simulate_exec_Istore [ExternalCalls]
    {stk : List Stackframe} {f : Function} {sp : Val} {pc : node}
    {rs : regset} {m : Mem} {chunk : MemoryChunk} {addr : Addressing}
    {args : List reg} {src : reg} {pc' : node} {a : Val} {m₁ : Mem}
    (hcode : PTree.get pc f.fn_code = some (.Istore chunk addr args src pc'))
    (haddr : eval_addressing (ge prog) sp addr (rs ## args) = some a)
    (hstore : Mem.storev chunk m a (Regmap.get src rs) = some m₁)
    {target : RTL.State}
    (hmatch : match_states prog (.State stk f sp pc rs m) target) :
    simulation_result prog tprog (.State stk f sp pc rs m) E0
      (.State stk f sp pc' rs m₁) target := by
  cases hmatch with
  | regular hstacks hcompat hbody hagree hsp hmem hvalid hprivate hsize
      hpermissions =>
      have htr := tr_funbody_inv hbody hcode
      cases htr with
      | store hcode' =>
          obtain ⟨a', haddr', hainj⟩ := eval_addressing_match prog tprog
            TRANSF hstacks hsp hagree haddr
          obtain ⟨m₁', hstore', hmem'⟩ := Mem.storev_mapped_inject hmem
            hstore hainj (agree_val_reg src hagree)
          apply Or.inl
          refine ⟨_, Smallstep.plus_one RTL.Step
            (.exec_Istore _ _ _ _ _ _ _ _ _ _ _ _ _
              hcode' haddr' hstore'), ?_⟩
          apply match_states.regular
          · exact match_stacks_inside_store prog hstacks hstore hstore'
          · exact hcompat
          · exact hbody
          · exact hagree
          · exact hsp
          · exact hmem'
          · exact valid_block_storev hstore' hvalid
          · apply range_private_invariant hprivate
            · intro b delta ofs hmap hp _
              exact ⟨hmap, perm_storev_backward hstore hp⟩
            · intro _ hp
              exact perm_storev_forward hstore' hp
          · exact hsize
          · intro ofs hp
            exact hpermissions ofs (perm_storev_backward hstore' hp)

omit TRANSF in
private theorem simulate_exec_Icond [ExternalCalls]
    {stk : List Stackframe} {f : Function} {sp : Val} {pc : node}
    {rs : regset} {m : Mem} {cond : Condition} {args : List reg}
    {ifso ifnot : node} {b : Bool} {pc' : node}
    (hcode : PTree.get pc f.fn_code = some (.Icond cond args ifso ifnot))
    (heval : eval_condition cond (rs ## args) m = some b)
    (hpc : pc' = if b then ifso else ifnot) {target : RTL.State}
    (hmatch : match_states prog (.State stk f sp pc rs m) target) :
    simulation_result prog tprog (.State stk f sp pc rs m) E0
      (.State stk f sp pc' rs m) target := by
  cases hmatch with
  | @regular _ _ _ _ _ _ _ _ _ _ _ _ _ ctx hstacks hcompat hbody
      hagree hsp hmem hvalid hprivate hsize hpermissions =>
      have htr := tr_funbody_inv hbody hcode
      cases htr with
      | cond hcode' =>
          have heval' := eval_condition_match hagree hmem heval
          have hpc' : spc ctx pc' =
              (if b then spc ctx ifso else spc ctx ifnot) := by
            rw [hpc]
            cases b <;> rfl
          apply Or.inl
          refine ⟨_, Smallstep.plus_one RTL.Step
            (.exec_Icond _ _ _ _ _ _ _ _ _ _ _ (spc ctx pc')
              hcode' heval' hpc'), ?_⟩
          exact .regular hstacks hcompat hbody hagree hsp hmem hvalid
            hprivate hsize hpermissions

omit TRANSF in
private theorem simulate_exec_Ijumptable [ExternalCalls]
    {stk : List Stackframe} {f : Function} {sp : Val} {pc : node}
    {rs : regset} {m : Mem} {arg : reg} {table : List node}
    {n : Int32} {pc' : node}
    (hcode : PTree.get pc f.fn_code = some (.Ijumptable arg table))
    (harg : Regmap.get arg rs = .Vint n)
    (hnth : list_nth_z table (I32.unsigned n) = some pc')
    {target : RTL.State}
    (hmatch : match_states prog (.State stk f sp pc rs m) target) :
    simulation_result prog tprog (.State stk f sp pc rs m) E0
      (.State stk f sp pc' rs m) target := by
  cases hmatch with
  | @regular _ _ _ _ _ _ _ _ _ _ _ _ _ ctx hstacks hcompat hbody
      hagree hsp hmem hvalid hprivate hsize hpermissions =>
      have htr := tr_funbody_inv hbody hcode
      cases htr with
      | jumptable hcode' =>
          have hvinj := agree_val_reg arg hagree
          rw [harg] at hvinj
          generalize htarget : Regmap.get (sreg _ arg) _ = value at hvinj
          cases hvinj with
          | inject_int _ =>
              have hnth' : list_nth_z (table.map (spc ctx))
                  (I32.unsigned n) = some (spc ctx pc') := by
                rw [list_nth_z_map, hnth]
                rfl
              apply Or.inl
              refine ⟨_, Smallstep.plus_one RTL.Step
                (.exec_Ijumptable _ _ _ _ _ _ _ _ _ _
                  hcode' htarget hnth'), ?_⟩
              exact .regular hstacks hcompat hbody hagree hsp hmem hvalid
                hprivate hsize hpermissions

private theorem simulate_exec_Icall [ExternalCalls]
    {stk : List Stackframe} {f : Function} {sp : Val} {pc : node}
    {rs : regset} {m : Mem} {sig : Signature} {ros : Sum reg Ident}
    {args : List reg} {res : reg} {pc' : node} {fd : fundef}
    (hcode : PTree.get pc f.fn_code = some (.Icall sig ros args res pc'))
    (hfind : RTL.find_function (ge prog) ros rs = some fd)
    (hsig : RTL.funsig fd = sig) {target : RTL.State}
    (hmatch : match_states prog (.State stk f sp pc rs m) target) :
    simulation_result prog tprog (.State stk f sp pc rs m) E0
      (.Callstate (.Stackframe res f sp pc' rs :: stk) fd (rs ## args) m)
      target := by
  cases hmatch with
  | @regular _ _ _ _ _ _ stk' f' sp' rs' m' F fenv ctx hstacks hcompat
      hbody hagree hsp hmem hvalid hprivate hsize hpermissions =>
      obtain ⟨bound, hglobal⟩ := match_stacks_inside_globalenvs prog hstacks
      obtain ⟨cu, fd', hfind', htrans, hlink⟩ :=
        find_function_agree prog tprog TRANSF hfind hagree hglobal
      have htr := tr_funbody_inv hbody hcode
      cases htr with
      | call hres hcode' =>
          apply Or.inl
          refine ⟨_, Smallstep.plus_one RTL.Step
            (.exec_Icall _ _ _ _ _ _ _ _ _ _ _ _ hcode' hfind'
              ((sig_function_translated htrans).trans hsig)), ?_⟩
          apply match_states.call
          · exact match_stacks.cons hstacks hcompat hbody hagree hsp hprivate
              hsize hpermissions hres hvalid
          · exact hlink
          · exact htrans
          · exact agree_val_regs args hagree
          · exact hmem
      | @call_inlined _ _ _ _ _ _ _ _ called pc₁ innerctx hres hfound
          hnop hmoves hinnerbody hret hbelow hstack =>
          have hfd : fd = .Internal called :=
            find_inlined_function prog hcompat hfind hfound
          subst fd
          apply Or.inr
          refine ⟨by simp [measure], rfl, ?_⟩
          apply match_states.call_regular
          · apply match_stacks_inside.inlined (ctx := innerctx)
              hstacks hcompat hbody hagree hsp
            · intro ofs hofs
              apply hprivate ofs
              constructor
              · exact hofs.1
              · cases hinnerbody with
                | intro _ _ _ _ _ hbound => omega
            · exact hres
            · exact hret
            · exact hbelow
            · exact hstack
          · exact hcompat
          · exact hinnerbody
          · exact hbelow
          · exact hnop
          · exact hmoves
          · exact agree_val_regs_gen args hagree
          · exact hmem
          · exact hvalid
          · intro ofs hofs
            apply hprivate ofs
            unfold context_stack_call at hstack
            omega
          · exact hsize
          · exact hpermissions

omit TRANSF oracle in
private theorem match_stacks_inside_free_left {F : Meminj}
    {m m' m₁ : Mem} {stk stk' : List Stackframe} {f' : Function}
    {ctx : Context} {sp' : Block} {rs' : regset} {b : Block}
    {lo hi : Int}
    (hstacks : match_stacks_inside prog F m m' stk stk' f' ctx sp' rs')
    (hfree : Mem.free m b lo hi = some m₁) :
    match_stacks_inside prog F m₁ m' stk stk' f' ctx sp' rs' := by
  apply match_stacks_inside_invariant prog (inject_incr_refl F) hstacks
  · intro _ _
    rfl
  · intro _ _ _ hmap _
    exact hmap
  · intro b₁ _ _ ofs _ _ hp
    exact Mem.perm_free_3 m b lo hi m₁ hfree b₁ ofs
      .Max .Nonempty hp
  · intro _ _ _ hp
    exact hp
  · intro _ _ _ _ _ hp
    exact hp

private theorem simulate_exec_Itailcall [ExternalCalls]
    {stk : List Stackframe} {f : Function} {stackBlock : Block}
    {pc : node} {rs : regset} {m : Mem} {sig : Signature}
    {ros : Sum reg Ident} {args : List reg} {fd : fundef} {m₁ : Mem}
    (hcode : PTree.get pc f.fn_code = some (.Itailcall sig ros args))
    (hfind : RTL.find_function (ge prog) ros rs = some fd)
    (hsig : RTL.funsig fd = sig)
    (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m₁)
    {target : RTL.State}
    (hmatch : match_states prog
      (.State stk f (.Vptr stackBlock POfs.zero) pc rs m) target) :
    simulation_result prog tprog
      (.State stk f (.Vptr stackBlock POfs.zero) pc rs m) E0
      (.Callstate stk fd (rs ## args) m₁) target := by
  cases hmatch with
  | @regular _ _ _ _ _ _ stk' f' sp' rs' m' F fenv ctx hstacks hcompat
      hbody hagree hsp hmem hvalid hprivate hsize hpermissions =>
      obtain ⟨bound, hglobal⟩ := match_stacks_inside_globalenvs prog hstacks
      obtain ⟨cu, fd', hfind', htrans, hlink⟩ :=
        find_function_agree prog tprog TRANSF hfind hagree hglobal
      have hlocal : ctx.mstk = max f.fn_stacksize 0 := by
        cases hbody with
        | intro _ _ hlocal _ _ _ => exact hlocal
      have hprivate' :
          range_private F m₁ m' sp' ctx.dstk f'.fn_stacksize := by
        apply range_private_free_left (m := m) (b := stackBlock)
          (base := ctx.dstk) (sz := f.fn_stacksize)
        · simpa [hlocal] using hprivate
        · exact hfree
        · exact hsp
        · exact hmem
      have hmemLeft : Mem.inject F m₁ m' :=
        Mem.free_left_inject hmem hfree
      have hinsideLeft := match_stacks_inside_free_left prog hstacks hfree
      have htr := tr_funbody_inv hbody hcode
      cases htr with
      | tailcall hcode' hret =>
          cases hstacks with
          | base hstackFrames hbaseRet hdstk =>
              obtain ⟨m₁', hfree'⟩ := Mem.range_perm_free m' sp' 0
                f'.fn_stacksize (by
                  simpa [hdstk] using range_private_perms hprivate')
              have hout : ∀ b delta ofs k p,
                  F b = some (sp', delta) →
                  Mem.perm m₁ b ofs k p →
                  0 ≤ ofs + delta →
                  ofs + delta < f'.fn_stacksize → False := by
                intro b delta ofs k p hmap hp hlo hhi
                obtain ⟨_, hunmapped⟩ := hprivate' (ofs + delta) (by
                  constructor
                  · simpa [hdstk] using hlo
                  · exact hhi)
                apply hunmapped b delta hmap
                have hpmax := Mem.perm_max m₁ b ofs k p hp
                have hpnonempty := Mem.perm_implies m₁ b ofs .Max p
                  .Nonempty hpmax (.perm_any_N _)
                simpa using hpnonempty
              have hmem' : Mem.inject F m₁ m₁' :=
                Mem.free_right_inject hmemLeft hfree' hout
              apply Or.inl
              refine ⟨_, Smallstep.plus_one RTL.Step
                (.exec_Itailcall _ _ _ _ _ _ _ _ _ _ _
                  hcode' hfind' ((sig_function_translated htrans).trans hsig)
                  hfree'), ?_⟩
              apply match_states.call
              · apply match_stacks_bound prog
                  (match_stacks_free_right prog
                    (match_stacks_free_left prog hstackFrames hfree) hfree')
                rw [Mem.nextblock_free m' sp' 0 f'.fn_stacksize m₁' hfree']
                exact Pos.lt_le hvalid
              · exact hlink
              · exact htrans
              · exact agree_val_regs args hagree
              · exact hmem'
          | inlined _ _ _ _ _ _ _ hinnerRet _ _ =>
              rw [hret] at hinnerRet
              simp at hinnerRet
      | tailcall_call hcode' hret =>
          apply Or.inl
          refine ⟨_, Smallstep.plus_one RTL.Step
            (.exec_Icall _ _ _ _ _ _ _ _ _ _ _ _ hcode' hfind'
              ((sig_function_translated htrans).trans hsig)), ?_⟩
          apply match_states.call
          · exact match_stacks.untailcall hinsideLeft hprivate' hsize
              hpermissions hret hvalid
          · exact hlink
          · exact htrans
          · exact agree_val_regs args hagree
          · exact hmemLeft
      | @tailcall_inlined _ _ _ _ _ _ called pc₁ innerctx hfound hcode'
          hmoves hinnerbody hret hbelow hstack =>
          have hfd : fd = .Internal called :=
            find_inlined_function prog hcompat hfind hfound
          subst fd
          apply Or.inr
          refine ⟨by simp [measure], rfl, ?_⟩
          apply match_states.call_regular
          · exact match_stacks_inside_inlined_tailcall prog hinsideLeft hbelow
              hstack hret hprivate' hinnerbody
          · exact hcompat
          · exact hinnerbody
          · exact hbelow
          · exact hcode'
          · exact hmoves
          · exact agree_val_regs_gen args hagree
          · exact hmemLeft
          · exact hvalid
          · intro ofs hofs
            apply hprivate' ofs
            constructor
            · have hle : ctx.dstk ≤ innerctx.dstk := by
                unfold context_stack_tailcall at hstack
                rw [hstack]
                exact align_le ctx.dstk (min_safe_alignment called.fn_stacksize)
                  (min_safe_alignment_pos called.fn_stacksize)
              omega
            · exact hofs.2
          · exact hsize
          · exact hpermissions

omit TRANSF in
private theorem simulate_exec_Ireturn [ExternalCalls]
    {stk : List Stackframe} {f : Function} {stackBlock : Block}
    {pc : node} {rs : regset} {m : Mem} {result : Option reg} {m₁ : Mem}
    (hcode : PTree.get pc f.fn_code = some (.Ireturn result))
    (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m₁)
    {target : RTL.State}
    (hmatch : match_states prog
      (.State stk f (.Vptr stackBlock POfs.zero) pc rs m) target) :
    simulation_result prog tprog
      (.State stk f (.Vptr stackBlock POfs.zero) pc rs m) E0
      (.Returnstate stk (regmap_optget result .Vundef rs) m₁) target := by
  cases hmatch with
  | @regular _ _ _ _ _ _ stk' f' sp' rs' m' F fenv ctx hstacks hcompat
      hbody hagree hsp hmem hvalid hprivate hsize hpermissions =>
      have hlocal : ctx.mstk = max f.fn_stacksize 0 := by
        cases hbody with
        | intro _ _ hlocal _ _ _ => exact hlocal
      have hprivate' :
          range_private F m₁ m' sp' ctx.dstk f'.fn_stacksize := by
        apply range_private_free_left (m := m) (b := stackBlock)
          (base := ctx.dstk) (sz := f.fn_stacksize)
        · simpa [hlocal] using hprivate
        · exact hfree
        · exact hsp
        · exact hmem
      have hmemLeft : Mem.inject F m₁ m' :=
        Mem.free_left_inject hmem hfree
      have hinsideLeft := match_stacks_inside_free_left prog hstacks hfree
      have htr := tr_funbody_inv hbody hcode
      cases htr with
      | return_ hcode' hret =>
          cases hstacks with
          | base hstackFrames hbaseRet hdstk =>
              obtain ⟨m₁', hfree'⟩ := Mem.range_perm_free m' sp' 0
                f'.fn_stacksize (by
                  simpa [hdstk] using range_private_perms hprivate')
              have hout : ∀ b delta ofs k p,
                  F b = some (sp', delta) →
                  Mem.perm m₁ b ofs k p →
                  0 ≤ ofs + delta →
                  ofs + delta < f'.fn_stacksize → False := by
                intro b delta ofs k p hmap hp hlo hhi
                obtain ⟨_, hunmapped⟩ := hprivate' (ofs + delta) (by
                  constructor
                  · simpa [hdstk] using hlo
                  · exact hhi)
                apply hunmapped b delta hmap
                have hpmax := Mem.perm_max m₁ b ofs k p hp
                have hpnonempty := Mem.perm_implies m₁ b ofs .Max p
                  .Nonempty hpmax (.perm_any_N _)
                simpa using hpnonempty
              have hmem' : Mem.inject F m₁ m₁' :=
                Mem.free_right_inject hmemLeft hfree' hout
              have hvalue : Val.inject F
                  (regmap_optget result .Vundef rs)
                  (regmap_optget (result.map (sreg ctx)) .Vundef rs') := by
                cases result with
                | none => exact .val_inject_undef _
                | some r => exact agree_val_reg r hagree
              apply Or.inl
              refine ⟨_, Smallstep.plus_one RTL.Step
                (.exec_Ireturn _ _ _ _ _ _ _ _ hcode' hfree'), ?_⟩
              apply match_states.return_
              · apply match_stacks_bound prog
                  (match_stacks_free_right prog
                    (match_stacks_free_left prog hstackFrames hfree) hfree')
                rw [Mem.nextblock_free m' sp' 0 f'.fn_stacksize m₁' hfree']
                exact Pos.lt_le hvalid
              · exact hvalue
              · exact hmem'
          | inlined _ _ _ _ _ _ _ hinnerRet _ _ =>
              rw [hret] at hinnerRet
              simp at hinnerRet
      | return_inlined hcode' hret =>
          apply Or.inr
          refine ⟨by simp [measure], rfl, ?_⟩
          apply match_states.return_regular hinsideLeft hret hcode'
          · cases result with
            | none => rfl
            | some r => exact agree_val_reg r hagree
          · exact hmemLeft
          · exact hvalid
          · exact hprivate'
          · exact hsize
          · exact hpermissions

omit TRANSF in
private theorem simulate_exec_return [ExternalCalls]
    {res : reg} {f : Function} {sp : Val} {pc : node} {rs : regset}
    {stk : List Stackframe} {v : Val} {m : Mem} {target : RTL.State}
    (hmatch : match_states prog
      (.Returnstate (.Stackframe res f sp pc rs :: stk) v m) target) :
    simulation_result prog tprog
      (.Returnstate (.Stackframe res f sp pc rs :: stk) v m) E0
      (.State stk f sp pc (Regmap.set res v rs) m) target := by
  cases hmatch with
  | @return_ _ _ _ stk' v' m' F hstacks hvalue hmem =>
      cases hstacks with
      | cons hinside hcompat hbody hagree hsp hprivate hsize hpermissions
          hresult hvalid =>
          apply Or.inl
          refine ⟨_, Smallstep.plus_one RTL.Step (.exec_return _ _ _ _ _ _ _ _), ?_⟩
          exact match_states.regular
            (match_stacks_inside_set_reg prog hinside) hcompat hbody
            (agree_set_reg hagree hvalue hresult) hsp hmem hvalid hprivate
            hsize hpermissions
      | @untailcall _ _ _ _ _ _ _ _ currentCtx hinside hprivate hsize
          hpermissions hret hvalid =>
          cases hinside with
          | base _ hbaseRet _ =>
              rw [hret] at hbaseRet
              simp at hbaseRet
          | inlined hinner hcompat hbody hagree hsp hpadding hresult
              hinnerRet hbelow hstack =>
              rw [hret] at hinnerRet
              cases hinnerRet
              apply Or.inl
              refine ⟨_, Smallstep.plus_one RTL.Step
                (.exec_return _ _ _ _ _ _ _ _), ?_⟩
              apply match_states.regular
              · exact match_stacks_inside_set_reg prog hinner
              · exact hcompat
              · exact hbody
              · exact agree_set_reg hagree hvalue hresult
              · exact hsp
              · exact hmem
              · exact hvalid
              · intro ofs hofs
                by_cases hlt : ofs < currentCtx.dstk
                · exact hpadding ofs ⟨hofs.1, hlt⟩
                · exact hprivate ofs ⟨Int.le_of_not_gt hlt, hofs.2⟩
              · exact hsize
              · exact hpermissions
  | @return_regular _ _ _ stk' f' sp' rs' m' F ctx pc' result rinfo
      hinside hret hcode hvalue hmem hvalid hprivate hsize hpermissions =>
      cases hinside with
      | base _ hbaseRet _ =>
          rw [hret] at hbaseRet
          simp at hbaseRet
      | inlined hinner hcompat hbody hagree hsp hpadding hresult hinnerRet
          hbelow hstack =>
          rw [hret] at hinnerRet
          cases hinnerRet
          cases result with
          | some r =>
              apply Or.inl
              refine ⟨_, Smallstep.plus_one RTL.Step
                (.exec_Iop _ _ _ _ _ _ _ _ _ _ _
                  (by simpa [inline_return] using hcode) rfl), ?_⟩
              exact match_states.regular
                (match_stacks_inside_set_reg prog hinner) hcompat hbody
                (agree_set_reg hagree hvalue hresult) hsp hmem hvalid
                (by
                  intro ofs hofs
                  by_cases hlt : ofs < ctx.dstk
                  · exact hpadding ofs ⟨hofs.1, hlt⟩
                  · exact hprivate ofs
                      ⟨Int.le_of_not_gt hlt, hofs.2⟩)
                hsize hpermissions
          | none =>
              subst v
              apply Or.inl
              refine ⟨_, Smallstep.plus_one RTL.Step
                (.exec_Inop _ _ _ _ _ _ _
                  (by simpa [inline_return] using hcode)), ?_⟩
              exact match_states.regular hinner hcompat hbody
                (agree_set_reg_undef' hagree) hsp hmem hvalid
                (by
                  intro ofs hofs
                  by_cases hlt : ofs < ctx.dstk
                  · exact hpadding ofs ⟨hofs.1, hlt⟩
                  · exact hprivate ofs
                      ⟨Int.le_of_not_gt hlt, hofs.2⟩)
                hsize hpermissions

omit TRANSF in
private theorem simulate_exec_function_internal [ExternalCalls]
    {stk : List Stackframe} {f : Function} {args : List Val} {m m₁ : Mem}
    {stackBlock : Block}
    (hargs : Val.has_argtype_list args f.fn_sig.sig_args)
    (halloc : Mem.alloc m 0 f.fn_stacksize = (m₁, stackBlock))
    {target : RTL.State}
    (hmatch : match_states prog (.Callstate stk (.Internal f) args m) target) :
    simulation_result prog tprog (.Callstate stk (.Internal f) args m) E0
      (.State stk f (.Vptr stackBlock POfs.zero) f.fn_entrypoint
        (RTL.init_regs args f.fn_params) m₁) target := by
  cases hmatch with
  | @call _ _ _ _ stk' fd' args' m' cunit F hstacks hlink htrans hvalues
      hmem =>
      simp only [Inlining.transf_fundef, LCC.transf_partial_fundef] at htrans
      cases htf : Inlining.transf_function (funenv_program cunit) f with
      | error msg =>
          rw [htf] at htrans
          simp at htrans
      | ok f' =>
          simp only [htf] at htrans
          cases htrans
          have htrCu := Inliningspec.transf_function_spec htf
          have htr := Inliningspec.tr_function_linkorder hlink htrCu
          cases htr with
          | intro hcompat hbody hdstk hret hsig hparams hentry hsize =>
              have hstackLe : f.fn_stacksize ≤ f'.fn_stacksize := by
                cases hbody with
                | intro _ _ hlocal _ _ hbound => omega
              obtain ⟨F', m₁', sp', halloc', hmem', hincr, hsp, hother⟩ :=
                Mem.alloc_parallel_inject hmem halloc (Int.le_refl 0) hstackLe
              have hspResult : sp' = m'.nextblock :=
                Mem.alloc_result m' 0 f'.fn_stacksize m₁' sp' halloc'
              have hstacks' :
                  match_stacks prog F' m₁ m₁' stk stk' sp' := by
                rw [hspResult]
                apply match_stacks_invariant prog hincr hstacks
                · intro b₁ b₂ delta hmap hlt
                  by_cases hb : b₁ = stackBlock
                  · subst b₁
                    rw [hsp] at hmap
                    cases hmap
                    rw [hspResult] at hlt
                    exact (Pos.lt_irrefl _ hlt).elim
                  · rw [← hother b₁ hb]
                    exact hmap
                · intro b₁ b₂ delta ofs hmap hlt hp
                  have hpInv := Mem.perm_alloc_inv m 0 f.fn_stacksize m₁
                    stackBlock halloc b₁ ofs .Max .Nonempty hp
                  by_cases hb : b₁ = stackBlock
                  · subst b₁
                    rw [hsp] at hmap
                    cases hmap
                    rw [hspResult] at hlt
                    exact (Pos.lt_irrefl _ hlt).elim
                  · simpa [hb] using hpInv
                · intro b ofs _ hp
                  exact Mem.perm_alloc_1 m' 0 f'.fn_stacksize m₁' sp'
                    halloc' b ofs .Cur .Freeable hp
                · intro b ofs k p hlt hp
                  have hb : b ≠ sp' := by
                    intro heq
                    subst b
                    rw [hspResult] at hlt
                    exact Pos.lt_irrefl _ hlt
                  exact Mem.perm_alloc_4 m' 0 f'.fn_stacksize m₁' sp'
                    halloc' b ofs k p hp hb
              have hvalues' : Val.inject_list F' args args' :=
                val_inject_list_incr F F' args args' hincr hvalues
              have hargs' : Val.has_argtype_list args' f'.fn_sig.sig_args := by
                rw [hsig]
                exact Val.has_argtype_list_inject F args f.fn_sig.sig_args args'
                  hargs hvalues
              apply Or.inl
              refine ⟨_, Smallstep.plus_one RTL.Step
                (.exec_function_internal _ _ _ _ _ _ hargs' halloc'), ?_⟩
              rw [hentry, hparams]
              apply match_states.regular
              · exact match_stacks_inside.base hstacks' hret hdstk
              · exact hcompat
              · exact hbody
              · apply agree_regs_init_regs hvalues'
                cases hbody with
                | intro hparamsBound _ _ _ _ _ => exact hparamsBound
              · simpa [hdstk] using hsp
              · exact hmem'
              · exact Mem.valid_new_block _ 0 f'.fn_stacksize _ sp' halloc'
              · intro ofs hofs
                constructor
                · exact Mem.perm_alloc_2 _ 0 f'.fn_stacksize _ sp' halloc'
                    ofs .Cur (by
                      cases hbody with
                      | intro _ _ hlocal _ _ hbound => omega)
                · intro b delta hmap hp
                  by_cases hb : b = stackBlock
                  · subst b
                    rw [hsp] at hmap
                    cases hmap
                    have hrange := Mem.perm_alloc_3 m 0 f.fn_stacksize m₁
                      stackBlock halloc ofs .Max .Nonempty (by simpa using hp)
                    cases hbody with
                    | intro _ _ hlocal _ _ _ => omega
                  · have hold : F b = some (sp', delta) := by
                      rw [← hother b hb]
                      exact hmap
                    have hv := hmem.mi_mappedblocks b sp' delta hold
                    exact (Mem.fresh_block_alloc _ 0 f'.fn_stacksize _ sp'
                      halloc') hv
              · exact hsize
              · intro ofs hp
                have hrange := Mem.perm_alloc_3 _ 0 f'.fn_stacksize _ sp'
                  halloc' ofs .Max .Nonempty hp
                omega
  | @call_regular _ _ _ _ stk' f' sp' rs' m' F fenv ctx ctx' pcTarget
      pcMoves rargs hstacks hcompat hbody hbelow hnop hmoves hvalues hmem
      hvalid hprivate hsize hpermissions =>
      have hparamsBound : ∀ r, r ∈ f.fn_params → Pos.le r ctx.mreg := by
        cases hbody with
        | intro hparams _ _ _ _ _ => exact hparams
      have hlocal : ctx.mstk = max f.fn_stacksize 0 := by
        cases hbody with
        | intro _ _ hlocal _ _ _ => exact hlocal
      have haligned : min_safe_alignment f.fn_stacksize ∣ ctx.dstk := by
        cases hbody with
        | intro _ _ _ haligned _ _ => exact haligned
      have hnonnegative : 0 ≤ ctx.dstk := by
        cases hbody with
        | intro _ _ _ _ hnonnegative _ => exact hnonnegative
      have hstackBound : ctx.dstk + ctx.mstk ≤ f'.fn_stacksize := by
        cases hbody with
        | intro _ _ _ _ _ hstackBound => exact hstackBound
      obtain ⟨F', hmem', hincr, hsp, hother⟩ :=
        Mem.alloc_left_mapped_inject hmem halloc hvalid
          ⟨hnonnegative, by omega⟩
          (by
            intro ofs k p hp
            right
            have hpmax := Mem.perm_max m' sp' ofs k p hp
            have hpnonempty := Mem.perm_implies m' sp' ofs .Max p
              .Nonempty hpmax (.perm_any_N _)
            obtain ⟨hlo, hhi⟩ := hpermissions ofs hpnonempty
            exact ⟨hlo, Int.lt_of_le_of_lt hhi hsize.2⟩)
          (by
            intro ofs k p hlo hhi
            apply Mem.perm_implies m' sp' (ofs + ctx.dstk) k
              .Freeable p
            · apply Mem.perm_cur m' sp' (ofs + ctx.dstk) k .Freeable
              apply range_private_perms hprivate
              constructor <;> omega
            · exact .perm_F_any _)
          (by
            show min_safe_alignment (f.fn_stacksize - 0) ∣ ctx.dstk
            simpa using haligned)
          (by
            intro b delta ofs k p hmap hp hlo hhi
            obtain ⟨_, hunmapped⟩ := hprivate (ofs + delta) (by
              constructor <;> omega)
            apply hunmapped b delta hmap
            have hpmax := Mem.perm_max m b ofs k p hp
            have hpnonempty := Mem.perm_implies m b ofs .Max p
              .Nonempty hpmax (.perm_any_N _)
            simpa using hpnonempty)
      obtain ⟨rs'', hstar, hagree, hkeep⟩ :=
        tr_moves_init_regs tprog hbelow hmoves hparamsBound hvalues
      have hstacksRegs :
          match_stacks_inside prog F m m' stk stk' f' ctx sp' rs'' := by
        apply match_stacks_inside_invariant prog (inject_incr_refl F) hstacks
        · exact hkeep
        · intro _ _ _ hmap _
          exact hmap
        · intro _ _ _ _ _ _ hp
          exact hp
        · intro _ _ _ hp
          exact hp
        · intro _ _ _ _ _ hp
          exact hp
      apply Or.inl
      refine ⟨_, Smallstep.Plus.left
        (.exec_Inop _ _ _ _ _ _ _ hnop) hstar rfl, ?_⟩
      apply match_states.regular
      · exact match_stacks_inside_alloc_left prog hstacksRegs halloc hincr
          hsp hother (Int.le_refl _)
      · exact hcompat
      · exact hbody
      · exact agree_regs_incr hagree hincr
      · exact hsp
      · exact hmem'
      · exact hvalid
      · rw [hlocal]
        exact range_private_alloc_left hprivate halloc hsp hother
      · exact hsize
      · exact hpermissions

private theorem simulate_exec_Ibuiltin [ExternalCalls]
    {stk : List Stackframe} {f : Function} {sp : Val} {pc : node}
    {rs : regset} {m : Mem} {ef : ExternalFunction}
    {args : List (BuiltinArg reg)} {res : BuiltinRes reg} {pc' : node}
    {vargs : List Val} {t : Trace} {vres : Val} {m₁ : Mem}
    (hcode : PTree.get pc f.fn_code = some (.Ibuiltin ef args res pc'))
    (hargs : EvalBuiltinArgs (Genv.to_senv (ge prog))
      (fun r => Regmap.get r rs) sp m args vargs)
    (hcall : external_call ef (Genv.to_senv (ge prog))
      vargs m t vres m₁) {target : RTL.State}
    (hmatch : match_states prog (.State stk f sp pc rs m) target) :
    simulation_result prog tprog (.State stk f sp pc rs m) t
      (.State stk f sp pc' (regmap_setres res vres rs) m₁) target := by
  cases hmatch with
  | @regular _ _ _ _ _ _ stk' f' sp' rs' m' F fenv ctx hstacks hcompat
      hbody hagree hsp hmem hvalid hprivate hsize hpermissions =>
      have htr := tr_funbody_inv hbody hcode
      cases htr with
      | builtin hbound hcode' =>
          obtain ⟨bound, hglobal⟩ :=
            match_stacks_inside_globalenvs prog hstacks
          obtain ⟨vargs', hargs', hargsinj⟩ :=
            tr_builtin_args prog tprog TRANSF hglobal hagree hsp hmem hargs
          obtain ⟨F', vres', m₁', hcall', hvinj, hmem', hunchSrc,
              hunchTgt, hincr, hsep⟩ :=
            external_call_mem_inject
              (match_stacks_inside_globals prog hstacks)
              hcall hmem hargsinj
          have hmaxSrc : ∀ b ofs p, Mem.valid_block m b →
              Mem.perm m₁ b ofs .Max p → Mem.perm m b ofs .Max p := by
            intro b ofs p hb hp
            exact external_call_max_perm ef _ vargs m t vres m₁ b ofs p
              hcall hb hp
          have hmaxTgt : ∀ b ofs p, Mem.valid_block m' b →
              Mem.perm m₁' b ofs .Max p → Mem.perm m' b ofs .Max p := by
            intro b ofs p hb hp
            exact external_call_max_perm ef _ vargs' m' t vres' m₁' b ofs p
              hcall' hb hp
          have hstacks' := match_stacks_inside_extcall prog hmaxSrc hmaxTgt
            hunchTgt hmem hincr hsep hstacks hvalid
          have hcallTarget : external_call ef (Genv.to_senv (tge tprog))
              vargs' m' t vres' m₁' :=
            external_call_symbols_preserved ef
              (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog))
              vargs' m' t vres' m₁' (senv_preserved prog tprog TRANSF) hcall'
          apply Or.inl
          refine ⟨.State stk' f' (.Vptr sp' POfs.zero) (spc ctx pc')
              (regmap_setres (sbuiltinres ctx res) vres' rs') m₁',
            Smallstep.plus_one RTL.Step
              (.exec_Ibuiltin stk' f' (.Vptr sp' POfs.zero) (spc ctx pc)
                rs' m' ef (args.map (sbuiltinarg ctx)) (sbuiltinres ctx res)
                (spc ctx pc') vargs' t vres' m₁' hcode' hargs' hcallTarget), ?_⟩
          apply match_states.regular
          · exact match_stacks_inside_set_res prog hstacks'
          · exact hcompat
          · exact hbody
          · cases res with
            | BR r =>
                exact agree_set_reg (agree_regs_incr hagree hincr)
                  hvinj hbound
            | BR_none => exact agree_regs_incr hagree hincr
            | BR_splitlong hi lo => exact agree_regs_incr hagree hincr
          · exact hincr _ _ _ hsp
          · exact hmem'
          · exact external_call_valid_block ef _ vargs' m' t vres' m₁'
              sp' hcall' hvalid
          · exact range_private_extcall hprivate hmaxSrc hunchTgt hmem
              hincr hsep hvalid
          · exact hsize
          · intro ofs hp
            apply hpermissions ofs
            exact hmaxTgt sp' ofs .Nonempty hvalid hp

private theorem simulate_exec_function_external [ExternalCalls]
    {stk : List Stackframe} {ef : ExternalFunction} {args : List Val}
    {res : Val} {t : Trace} {m m₁ : Mem}
    (hcall : external_call ef (Genv.to_senv (ge prog)) args m t res m₁)
    {target : RTL.State}
    (hmatch : match_states prog (.Callstate stk (.External ef) args m) target) :
    simulation_result prog tprog (.Callstate stk (.External ef) args m) t
      (.Returnstate stk res m₁) target := by
  cases hmatch with
  | @call _ _ _ _ stk' fd' args' m' cu F hstacks hlinked htrans hvalues
      hmem =>
      have hfd : fd' = .External ef := by
        simpa [Inlining.transf_fundef, LCC.transf_partial_fundef] using
          htrans.symm
      subst fd'
      obtain ⟨bound, hglobal⟩ := match_stacks_globalenvs prog hstacks
      obtain ⟨F', res', m₁', hcall', hvinj, hmem', hunchSrc,
          hunchTgt, hincr, hsep⟩ :=
        external_call_mem_inject
          (match_globalenvs_preserves_globals prog hglobal)
          hcall hmem hvalues
      have hmaxSrc : ∀ b ofs p, Mem.valid_block m b →
          Mem.perm m₁ b ofs .Max p → Mem.perm m b ofs .Max p := by
        intro b ofs p hb hp
        exact external_call_max_perm ef _ args m t res m₁ b ofs p
          hcall hb hp
      have hmaxTgt : ∀ b ofs p, Mem.valid_block m' b →
          Mem.perm m₁' b ofs .Max p → Mem.perm m' b ofs .Max p := by
        intro b ofs p hb hp
        exact external_call_max_perm ef _ args' m' t res' m₁' b ofs p
          hcall' hb hp
      have hstacks' := match_stacks_extcall prog hmaxSrc hmaxTgt
        hunchTgt hmem hincr hsep hstacks (Pos.le_refl m'.nextblock)
      have hcallTarget : external_call ef (Genv.to_senv (tge tprog))
          args' m' t res' m₁' :=
        external_call_symbols_preserved ef
          (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog))
          args' m' t res' m₁' (senv_preserved prog tprog TRANSF) hcall'
      apply Or.inl
      refine ⟨.Returnstate stk' res' m₁',
        Smallstep.plus_one RTL.Step
          (.exec_function_external stk' ef args' res' t m' m₁' hcallTarget), ?_⟩
      apply match_states.return_
      · exact match_stacks_bound prog hstacks' (external_call_nextblock hcall')
      · exact hvinj
      · exact hmem'

/-- `Inliningproof.step_simulation`. -/
theorem step_simulation [ExternalCalls] {S₁ S₂ : RTL.State} {t : Trace}
    (hstep : RTL.Step (ge prog) S₁ t S₂) {target : RTL.State}
    (hmatch : match_states prog S₁ target) :
    (∃ target', Smallstep.Plus RTL.Step (tge tprog) target t target' ∧
      match_states prog S₂ target') ∨
    (measure S₂ < measure S₁ ∧ t = E0 ∧
      match_states prog S₂ target) := by
  cases hstep with
  | exec_Inop stack f sp pc rs m pc' hcode =>
      exact simulate_exec_Inop prog (tprog := tprog) hcode hmatch
  | exec_Iop stack f sp pc rs m op args res pc' v hcode heval =>
      exact simulate_exec_Iop prog tprog TRANSF hcode heval hmatch
  | exec_Iload stack f sp pc rs m chunk addr args dst pc' a v hcode haddr
      hload =>
      exact simulate_exec_Iload prog tprog TRANSF hcode haddr hload hmatch
  | exec_Istore stack f sp pc rs m chunk addr args src pc' a m' hcode haddr
      hstore =>
      exact simulate_exec_Istore prog tprog TRANSF hcode haddr hstore hmatch
  | exec_Icall stack f sp pc rs m sig ros args res pc' fd hcode hfind hsig =>
      exact simulate_exec_Icall prog tprog TRANSF hcode hfind hsig hmatch
  | exec_Itailcall stack f stackBlock pc rs m sig ros args fd m' hcode hfind
      hsig hfree =>
      exact simulate_exec_Itailcall prog tprog TRANSF hcode hfind hsig hfree
        hmatch
  | exec_Ibuiltin stack f sp pc rs m ef args res pc' vargs trace vres m'
      hcode hargs hcall =>
      exact simulate_exec_Ibuiltin prog tprog TRANSF hcode hargs hcall hmatch
  | exec_Icond stack f sp pc rs m cond args ifso ifnot b pc' hcode heval hpc =>
      exact simulate_exec_Icond prog (tprog := tprog) hcode heval hpc hmatch
  | exec_Ijumptable stack f sp pc rs m arg table n pc' hcode harg hnth =>
      exact simulate_exec_Ijumptable prog (tprog := tprog) hcode harg hnth hmatch
  | exec_Ireturn stack f stackBlock pc rs m result m' hcode hfree =>
      exact simulate_exec_Ireturn prog (tprog := tprog) hcode hfree hmatch
  | exec_function_internal stack f args m m' stackBlock hargs halloc =>
      exact simulate_exec_function_internal prog (tprog := tprog) hargs halloc
        hmatch
  | exec_function_external stack ef args res trace m m' hcall =>
      exact simulate_exec_function_external prog tprog TRANSF hcall hmatch
  | exec_return res f sp pc rs stack v m =>
      exact simulate_exec_return prog (tprog := tprog) hmatch

/-- `Inliningproof.transf_initial_states`. -/
theorem transf_initial_states {S₁ : RTL.State}
    (hinit : RTL.InitialState prog S₁) :
    ∃ S₂, RTL.InitialState tprog S₂ ∧ match_states prog S₁ S₂ := by
  cases hinit with
  | initial_state_intro b f m₀ hmem hsymbol hfun hsig =>
      obtain ⟨cu, tf, hfun', htrans, hlink⟩ :=
        function_ptr_translated prog tprog TRANSF hfun
      refine ⟨.Callstate [] tf [] m₀, ?_, ?_⟩
      · apply RTL.InitialState.initial_state_intro b tf m₀
        · exact Genv.init_mem_match
            (fun cunit f tf =>
              Inlining.transf_fundef (funenv_program cunit) f = .ok tf)
            Eq prog TRANSF hmem
        · rw [match_program_main TRANSF,
              symbols_preserved prog tprog TRANSF]
          exact hsymbol
        · exact hfun'
        · exact (sig_function_translated htrans).trans hsig
      · apply match_states.call (F := Mem.flat_inj m₀.nextblock)
        · apply match_stacks.nil (bound₁ := m₀.nextblock)
          · apply match_globalenvs.intro
            · intro block hvalid
              simp [Mem.flat_inj, hvalid]
            · intro b₁ b₂ delta hmap hvalid
              unfold Mem.flat_inj at hmap
              by_cases hb₁ : Pos.lt b₁ m₀.nextblock
              · simp [hb₁] at hmap
                exact hmap.1
              · simp [hb₁] at hmap
            · intro id block hfind
              exact Genv.find_symbol_not_fresh prog hmem hfind
            · intro block fd hfind
              exact Genv.find_funct_ptr_not_fresh prog hmem hfind
            · intro block gv hfind
              exact Genv.find_var_info_not_fresh prog hmem hfind
          · exact Pos.le_refl _
        · exact hlink
        · exact htrans
        · exact .inject_list_nil
        · exact Genv.initmem_inject prog hmem

omit TRANSF in
/-- `Inliningproof.transf_final_states`. -/
theorem transf_final_states {S₁ S₂ : RTL.State} {r : Int32}
    (hmatch : match_states prog S₁ S₂)
    (hfinal : RTL.FinalState S₁ r) : RTL.FinalState S₂ r := by
  cases hfinal with
  | final_state_intro result m =>
      cases hmatch with
      | return_ hstacks hvalue hmem =>
          have hempty := match_stacks_empty prog hstacks rfl
          subst hempty
          cases hvalue
          exact .final_state_intro _ _
      | return_regular hstacks hret hcode hvalue hmem hvalid hprivate hsize
          hpermissions =>
          obtain ⟨hempty, hnone⟩ := match_stacks_inside_empty prog hstacks rfl
          rw [hnone] at hret
          contradiction

/-- `Inliningproof.transf_program_correct`. -/
theorem transf_program_correct [ExternalCalls] :
    Smallstep.ForwardSimulation (RTL.semantics prog) (RTL.semantics tprog) := by
  exact Smallstep.forward_simulation_star
    (senv_preserved prog tprog TRANSF).2.1 (match_states prog)
    (fun _ hinit => transf_initial_states prog tprog TRANSF hinit)
    (fun _ _ _ hmatch hfinal => transf_final_states prog hmatch hfinal)
    measure
    (fun _ _ _ hstep _ hmatch =>
      step_simulation prog tprog TRANSF hstep hmatch)

end INLINING
end Inliningproof
end LCC
