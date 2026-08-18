/-
  LCC — Lean C Compiler
  Port of CompCert `x86/Asmgenproof.v` (including the machine-independent
  code-correspondence material from `backend/Asmgenproof0.v`).
-/
import LCC.X86.Asmgen
import LCC.Common.Linking

namespace LCC
namespace Asmgenproof

open Asm Asmgen

/-! ## Relational characterization of the transformation -/

/-- `Asmgenproof.match_prog`. -/
def match_prog (p : Mach.program) (tp : Asm.program) : Prop :=
  match_program (fun _ f tf => Asmgen.transf_fundef f = .ok tf) Eq p tp

/-- `Asmgenproof.transf_program_match`. -/
theorem transf_program_match {p : Mach.program} {tp : Asm.program}
    (h : Asmgen.transf_program p = .ok tp) : match_prog p tp := by
  exact match_transform_partial_program Asmgen.transf_fundef p tp h

section Preservation

variable (prog : Mach.program) (tprog : Asm.program)
variable (TRANSF : match_prog prog tprog)
include TRANSF

private abbrev ge := Genv.globalenv prog
private abbrev tge := Genv.globalenv tprog

/-- `Asmgenproof.symbols_preserved`. -/
theorem symbols_preserved (id : Ident) :
    Genv.find_symbol (tge tprog) id = Genv.find_symbol (ge prog) id := by
  exact Genv.find_symbol_transf_partial Asmgen.transf_fundef TRANSF id

/-- `Asmgenproof.senv_preserved`. -/
theorem senv_preserved :
    Senv.equiv (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog)) := by
  exact Genv.senv_transf_partial Asmgen.transf_fundef TRANSF

/-- `Asmgenproof.functions_translated`. -/
theorem functions_translated {b : Block} {f : Mach.fundef}
    (h : Genv.find_funct_ptr (ge prog) b = some f) :
    ∃ tf, Genv.find_funct_ptr (tge tprog) b = some tf ∧
      Asmgen.transf_fundef f = .ok tf := by
  exact Genv.find_funct_ptr_transf_partial Asmgen.transf_fundef TRANSF h

/-- `Asmgenproof.functions_transl`. -/
theorem functions_transl {b : Block} {f : Mach.Function}
    {tf : Asm.Function}
    (hfind : Genv.find_funct_ptr (ge prog) b = some (.Internal f))
    (htrans : Asmgen.transf_function f = .ok tf) :
    Genv.find_funct_ptr (tge tprog) b = some (.Internal tf) := by
  obtain ⟨tf', hfind', htrans'⟩ :=
    functions_translated prog tprog TRANSF hfind
  simp only [Asmgen.transf_fundef, transf_partial_fundef, htrans] at htrans'
  cases htrans'
  exact hfind'

/-! ## Processor-register facts -/

omit TRANSF in
/-- `Asmgenproof.ireg_of_eq`. -/
theorem ireg_of_eq {r : mreg} {r' : Asm.ireg}
    (h : Asmgen.ireg_of r = .ok r') : Asm.preg_of r = .IR r' := by
  simp only [Asmgen.ireg_of] at h
  split at h <;> simp_all

omit TRANSF in
/-- `Asmgenproof.freg_of_eq`. -/
theorem freg_of_eq {r : mreg} {r' : Asm.freg}
    (h : Asmgen.freg_of r = .ok r') : Asm.preg_of r = .FR r' := by
  simp only [Asmgen.freg_of] at h
  split at h <;> simp_all

omit TRANSF in
/-- `Asmgenproof.preg_of_injective`. -/
theorem preg_of_injective {r₁ r₂ : mreg}
    (h : Asm.preg_of r₁ = Asm.preg_of r₂) : r₁ = r₂ := by
  cases r₁ <;> cases r₂ <;> simp_all [Asm.preg_of]

omit TRANSF in
/-- `Asmgenproof.preg_of_data`. -/
theorem preg_of_data (r : mreg) : Asm.data_preg (Asm.preg_of r) = true := by
  cases r <;> rfl

omit TRANSF in
/-- `Asmgenproof.preg_of_not_SP`. -/
theorem preg_of_not_SP (r : mreg) :
    Asm.preg_of r ≠ .IR .RSP := by
  cases r <;> simp [Asm.preg_of]

omit TRANSF in
/-- `Asmgenproof.preg_of_not_PC`. -/
theorem preg_of_not_PC (r : mreg) : Asm.preg_of r ≠ .PC := by
  cases r <;> simp [Asm.preg_of]

omit TRANSF in
/-- `Asmgenproof.data_diff`. -/
theorem data_diff {r r' : Asm.preg}
    (hr : Asm.data_preg r = true) (hr' : Asm.data_preg r' = false) :
    r ≠ r' := by
  intro heq
  subst r'
  simp_all

omit TRANSF in
/-- `Asmgenproof.nextinstr_pc`. -/
theorem nextinstr_pc (rs : Asm.regset) :
    Asm.nextinstr rs .PC = Val.offset_ptr (rs .PC) POfs.one := by
  simp [Asm.nextinstr]

omit TRANSF in
/-- `Asmgenproof.nextinstr_inv`. -/
theorem nextinstr_inv {r : Asm.preg} {rs : Asm.regset} (h : r ≠ .PC) :
    Asm.nextinstr rs r = rs r := by
  unfold Asm.nextinstr
  exact Asm.Pregmap.gso r .PC _ rs h

omit TRANSF in
/-- `Asmgenproof.nextinstr_inv1`. -/
theorem nextinstr_inv1 {r : Asm.preg} {rs : Asm.regset}
    (h : Asm.data_preg r = true) : Asm.nextinstr rs r = rs r := by
  apply nextinstr_inv
  intro heq
  subst r
  simp [Asm.data_preg] at h

omit TRANSF in
/-- `Asmgenproof.nextinstr_set_preg`. -/
theorem nextinstr_set_preg (rs : Asm.regset) (mr : mreg) (v : Val) :
    Asm.nextinstr (Asm.Pregmap.set (Asm.preg_of mr) v rs) .PC =
      Val.offset_ptr (rs .PC) POfs.one := by
  rw [nextinstr_pc]
  have hne : (.PC : Asm.preg) ≠ Asm.preg_of mr :=
    fun h => preg_of_not_PC mr h.symm
  simp [Asm.Pregmap.set, hne]

omit TRANSF in
/-- `Asmgenproof.undef_regs_other`. -/
theorem undef_regs_other {r : Asm.preg} {rl : List Asm.preg}
    {rs : Asm.regset} (h : ∀ r' ∈ rl, r ≠ r') :
    Asm.undef_regs rl rs r = rs r := by
  induction rl generalizing rs with
  | nil => rfl
  | cons head tail ih =>
      simp only [Asm.undef_regs]
      rw [ih]
      · exact Asm.Pregmap.gso r head _ rs (h head (List.Mem.head _))
      · intro r' hr'
        exact h r' (List.Mem.tail head hr')

/-! ## Agreement between Mach and processor registers -/

omit TRANSF in
/-- `Asmgenproof.agree`. -/
structure agree (ms : Mach.regset) (sp : Val) (rs : Asm.regset) : Prop where
  agree_sp : rs (.IR .RSP) = sp
  agree_sp_def : sp ≠ .Vundef
  agree_mregs : ∀ r : mreg, Val.lessdef (ms r) (rs (Asm.preg_of r))

omit TRANSF in
private theorem lessdef_eq_of_ne_undef {v v' : Val} (hdef : v ≠ .Vundef)
    (h : Val.lessdef v v') : v' = v := by
  cases h with
  | lessdef_refl => rfl
  | lessdef_undef => exact (hdef rfl).elim

omit TRANSF in
/-- `Asmgenproof.preg_val`. -/
theorem preg_val {ms : Mach.regset} {sp : Val} {rs : Asm.regset}
    (h : agree ms sp rs) (r : mreg) :
    Val.lessdef (ms r) (rs (Asm.preg_of r)) := h.agree_mregs r

omit TRANSF in
/-- `Asmgenproof.preg_vals`. -/
theorem preg_vals {ms : Mach.regset} {sp : Val} {rs : Asm.regset}
    (h : agree ms sp rs) : ∀ l : List mreg,
    Val.lessdef_list (l.map ms) (l.map Asm.preg_of |>.map rs)
  | [] => .lessdef_list_nil
  | r :: l => .lessdef_list_cons (h.agree_mregs r) (preg_vals h l)

omit TRANSF in
/-- `Asmgenproof.sp_val`. -/
theorem sp_val {ms : Mach.regset} {sp : Val} {rs : Asm.regset}
    (h : agree ms sp rs) : sp = rs (.IR .RSP) := h.agree_sp.symm

omit TRANSF in
/-- `Asmgenproof.ireg_val`. -/
theorem ireg_val {ms : Mach.regset} {sp : Val} {rs : Asm.regset}
    {r : mreg} {r' : Asm.ireg} (ha : agree ms sp rs)
    (hr : Asmgen.ireg_of r = .ok r') :
    Val.lessdef (ms r) (rs (.IR r')) := by
  have h := ha.agree_mregs r
  rw [ireg_of_eq hr] at h
  exact h

omit TRANSF in
/-- `Asmgenproof.freg_val`. -/
theorem freg_val {ms : Mach.regset} {sp : Val} {rs : Asm.regset}
    {r : mreg} {r' : Asm.freg} (ha : agree ms sp rs)
    (hr : Asmgen.freg_of r = .ok r') :
    Val.lessdef (ms r) (rs (.FR r')) := by
  have h := ha.agree_mregs r
  rw [freg_of_eq hr] at h
  exact h

omit TRANSF in
/-- `Asmgenproof.agree_exten`. -/
theorem agree_exten {ms : Mach.regset} {sp : Val} {rs rs' : Asm.regset}
    (ha : agree ms sp rs)
    (hsame : ∀ r, Asm.data_preg r = true → rs' r = rs r) :
    agree ms sp rs' := by
  constructor
  · rw [hsame (.IR .RSP) rfl]
    exact ha.agree_sp
  · exact ha.agree_sp_def
  · intro r
    rw [hsame (Asm.preg_of r) (preg_of_data r)]
    exact ha.agree_mregs r

omit TRANSF in
/-- `Asmgenproof.agree_set_mreg`. -/
theorem agree_set_mreg {ms : Mach.regset} {sp : Val} {rs rs' : Asm.regset}
    {r : mreg} {v : Val} (ha : agree ms sp rs)
    (hv : Val.lessdef v (rs' (Asm.preg_of r)))
    (hsame : ∀ r', Asm.data_preg r' = true → r' ≠ Asm.preg_of r →
      rs' r' = rs r') : agree (Mach.Regmap.set r v ms) sp rs' := by
  constructor
  · have hne : (.IR .RSP : Asm.preg) ≠ Asm.preg_of r :=
      fun h => preg_of_not_SP r h.symm
    rw [hsame (.IR .RSP) rfl hne]
    exact ha.agree_sp
  · exact ha.agree_sp_def
  · intro r'
    by_cases heq : r' = r
    · subst r'
      simpa [Mach.Regmap.set] using hv
    · change Val.lessdef (Mach.Regmap.get r'
        (Mach.Regmap.set r v ms)) (rs' (Asm.preg_of r'))
      rw [Mach.Regmap.gso r' r v ms heq]
      have hpneq : Asm.preg_of r' ≠ Asm.preg_of r :=
        fun hpreg => heq (preg_of_injective hpreg)
      rw [hsame (Asm.preg_of r') (preg_of_data r') hpneq]
      exact ha.agree_mregs r'

omit TRANSF in
/-- `Asmgenproof.agree_set_mreg_parallel`. -/
theorem agree_set_mreg_parallel {ms : Mach.regset} {sp : Val}
    {rs : Asm.regset} {r : mreg} {v v' : Val}
    (ha : agree ms sp rs) (hv : Val.lessdef v v') :
    agree (Mach.Regmap.set r v ms) sp
      (Asm.Pregmap.set (Asm.preg_of r) v' rs) := by
  apply agree_set_mreg ha
  · simpa using hv
  · intro r' hdata hne
    exact Asm.Pregmap.gso r' (Asm.preg_of r) v' rs hne

omit TRANSF in
/-- `Asmgenproof.agree_set_other`. -/
theorem agree_set_other {ms : Mach.regset} {sp : Val} {rs : Asm.regset}
    {r : Asm.preg} {v : Val} (ha : agree ms sp rs)
    (hdata : Asm.data_preg r = false) :
    agree ms sp (Asm.Pregmap.set r v rs) := by
  apply agree_exten ha
  intro r' hdata'
  exact Asm.Pregmap.gso r' r v rs (data_diff hdata' hdata)

omit TRANSF in
/-- `Asmgenproof.agree_nextinstr`. -/
theorem agree_nextinstr {ms : Mach.regset} {sp : Val} {rs : Asm.regset}
    (ha : agree ms sp rs) : agree ms sp (Asm.nextinstr rs) := by
  exact agree_set_other ha rfl

omit TRANSF in
/-- `Asmgenproof.agree_set_pair`. -/
theorem agree_set_pair {sp : Val} {p : Rpair mreg} {v v' : Val}
    {ms : Mach.regset} {rs : Asm.regset} (ha : agree ms sp rs)
    (hv : Val.lessdef v v') :
    agree (Mach.set_pair p v ms) sp
      (Asm.set_pair (map_rpair Asm.preg_of p) v' rs) := by
  cases p with
  | One r =>
      exact agree_set_mreg_parallel ha hv
  | Twolong hi lo =>
      exact agree_set_mreg_parallel
        (agree_set_mreg_parallel ha (Val.hiword_lessdef v v' hv))
        (Val.loword_lessdef v v' hv)

omit TRANSF in
/-- `Asmgenproof.agree_undef_nondata_regs`. -/
theorem agree_undef_nondata_regs {ms : Mach.regset} {sp : Val}
    {rl : List Asm.preg} {rs : Asm.regset} (ha : agree ms sp rs)
    (hnondata : ∀ r ∈ rl, Asm.data_preg r = false) :
    agree ms sp (Asm.undef_regs rl rs) := by
  induction rl generalizing rs with
  | nil => exact ha
  | cons r rl ih =>
      simp only [Asm.undef_regs]
      apply ih (agree_set_other ha (hnondata r (List.Mem.head _)))
      intro r' hr'
      exact hnondata r' (List.Mem.tail r hr')

omit TRANSF in
/-- `Asmgenproof.preg_notin`. -/
def preg_notin (r : Asm.preg) : List mreg → Prop
  | [] => True
  | [r₁] => r ≠ Asm.preg_of r₁
  | r₁ :: r₂ :: rl =>
      r ≠ Asm.preg_of r₁ ∧ preg_notin r (r₂ :: rl)

omit TRANSF in
/-- `Asmgenproof.preg_notin_charact`. -/
theorem preg_notin_charact (r : Asm.preg) (rl : List mreg) :
    preg_notin r rl ↔ ∀ mr ∈ rl, r ≠ Asm.preg_of mr := by
  induction rl with
  | nil => simp [preg_notin]
  | cons head tail ih =>
      cases tail with
      | nil => simp [preg_notin]
      | cons head₂ tail =>
          simp only [preg_notin]
          rw [ih]
          simp only [List.mem_cons, forall_eq_or_imp]

omit TRANSF in
/-- `Asmgenproof.undef_regs_other_2`. -/
theorem undef_regs_other_2 {r : Asm.preg} {rl : List mreg}
    {rs : Asm.regset} (h : preg_notin r rl) :
    Asm.undef_regs (rl.map Asm.preg_of) rs r = rs r := by
  apply undef_regs_other
  intro r' hr'
  obtain ⟨mr, hmr, rfl⟩ := List.mem_map.mp hr'
  exact (preg_notin_charact r rl).mp h mr hmr

omit TRANSF in
/-- `Asmgenproof.agree_undef_regs`. -/
theorem agree_undef_regs {ms : Mach.regset} {sp : Val}
    {rl : List mreg} {rs rs' : Asm.regset} (ha : agree ms sp rs)
    (hsame : ∀ r', Asm.data_preg r' = true → preg_notin r' rl →
      rs' r' = rs r') : agree (Mach.undef_regs rl ms) sp rs' := by
  constructor
  · have hnot : preg_notin (.IR .RSP) rl :=
      (preg_notin_charact (.IR .RSP) rl).mpr (by
        intro mr hmr
        exact fun heq => preg_of_not_SP mr heq.symm)
    rw [hsame (.IR .RSP) rfl hnot]
    exact ha.agree_sp
  · exact ha.agree_sp_def
  · intro r
    by_cases hmem : r ∈ rl
    · rw [Mach.undef_regs_same r rl ms hmem]
      exact .lessdef_undef _
    · rw [Mach.undef_regs_other r rl ms hmem]
      have hnot : preg_notin (Asm.preg_of r) rl :=
        (preg_notin_charact (Asm.preg_of r) rl).mpr (by
          intro mr hmr heq
          exact hmem (by simpa [preg_of_injective heq] using hmr))
      rw [hsame (Asm.preg_of r) (preg_of_data r) hnot]
      exact ha.agree_mregs r

omit TRANSF in
/-- `Asmgenproof.agree_undef_regs2`. -/
theorem agree_undef_regs2 {ms : Mach.regset} {sp : Val}
    {rl : List mreg} {rs rs' : Asm.regset}
    (ha : agree (Mach.undef_regs rl ms) sp rs)
    (hsame : ∀ r', Asm.data_preg r' = true → preg_notin r' rl →
      rs' r' = rs r') : agree (Mach.undef_regs rl ms) sp rs' := by
  constructor
  · have hnot : preg_notin (.IR .RSP) rl :=
      (preg_notin_charact (.IR .RSP) rl).mpr (by
        intro mr hmr
        exact fun heq => preg_of_not_SP mr heq.symm)
    rw [hsame (.IR .RSP) rfl hnot]
    exact ha.agree_sp
  · exact ha.agree_sp_def
  · intro r
    by_cases hmem : r ∈ rl
    · rw [Mach.undef_regs_same r rl ms hmem]
      exact .lessdef_undef _
    · have hnot : preg_notin (Asm.preg_of r) rl :=
        (preg_notin_charact (Asm.preg_of r) rl).mpr (by
          intro mr hmr heq
          exact hmem (by simpa [preg_of_injective heq] using hmr))
      rw [hsame (Asm.preg_of r) (preg_of_data r) hnot]
      exact ha.agree_mregs r

omit TRANSF in
/-- `Asmgenproof.agree_set_undef_mreg`. -/
theorem agree_set_undef_mreg {ms : Mach.regset} {sp : Val}
    {rs rs' : Asm.regset} {r : mreg} {v : Val} {rl : List mreg}
    (ha : agree ms sp rs) (hv : Val.lessdef v (rs' (Asm.preg_of r)))
    (hsame : ∀ r', Asm.data_preg r' = true → r' ≠ Asm.preg_of r →
      preg_notin r' rl → rs' r' = rs r') :
    agree (Mach.Regmap.set r v (Mach.undef_regs rl ms)) sp rs' := by
  constructor
  · have hrsp : (.IR .RSP : Asm.preg) ≠ Asm.preg_of r :=
      fun heq => preg_of_not_SP r heq.symm
    have hnot : preg_notin (.IR .RSP) rl :=
      (preg_notin_charact (.IR .RSP) rl).mpr (by
        intro mr hmr
        exact fun heq => preg_of_not_SP mr heq.symm)
    rw [hsame (.IR .RSP) rfl hrsp hnot]
    exact ha.agree_sp
  · exact ha.agree_sp_def
  · intro r'
    by_cases heq : r' = r
    · subst r'
      simpa [Mach.Regmap.set] using hv
    · change Val.lessdef (Mach.Regmap.get r'
        (Mach.Regmap.set r v (Mach.undef_regs rl ms)))
        (rs' (Asm.preg_of r'))
      rw [Mach.Regmap.gso r' r v _ heq]
      change Val.lessdef (Mach.undef_regs rl ms r') (rs' (Asm.preg_of r'))
      by_cases hmem : r' ∈ rl
      · rw [Mach.undef_regs_same r' rl ms hmem]
        exact .lessdef_undef _
      · rw [Mach.undef_regs_other r' rl ms hmem]
        have hpneq : Asm.preg_of r' ≠ Asm.preg_of r :=
          fun hp => heq (preg_of_injective hp)
        have hnot : preg_notin (Asm.preg_of r') rl :=
          (preg_notin_charact (Asm.preg_of r') rl).mpr (by
            intro mr hmr hp
            exact hmem (by simpa [preg_of_injective hp] using hmr))
        rw [hsame (Asm.preg_of r') (preg_of_data r') hpneq hnot]
        exact ha.agree_mregs r'

omit TRANSF in
/-- `Asmgenproof.agree_change_sp`. -/
theorem agree_change_sp {ms : Mach.regset} {sp sp' : Val}
    {rs : Asm.regset} (ha : agree ms sp rs) (hdef : sp' ≠ .Vundef) :
    agree ms sp' (Asm.Pregmap.set (.IR .RSP) sp' rs) := by
  constructor
  · simp
  · exact hdef
  · intro r
    change Val.lessdef (ms r)
      (Asm.Pregmap.get (Asm.preg_of r)
        (Asm.Pregmap.set (.IR .RSP) sp' rs))
    rw [Asm.Pregmap.gso]
    · exact ha.agree_mregs r
    · exact preg_of_not_SP r

omit TRANSF in
private theorem preg_of_mem_callee_save (r : mreg) :
    Asm.preg_of r ∈ (all_mregs.filter is_callee_save).map Asm.preg_of ↔
      is_callee_save r = true := by
  constructor
  · intro hmem
    obtain ⟨mr, hmr, heq⟩ := List.mem_map.mp hmem
    have hf := (List.mem_filter.mp hmr).2
    have hr : r = mr := preg_of_injective heq.symm
    simpa [hr] using hf
  · intro hcallee
    apply List.mem_map.mpr
    exact ⟨r, List.mem_filter.mpr ⟨all_mregs_complete r, hcallee⟩, rfl⟩

omit TRANSF in
/-- `Asmgenproof.agree_undef_caller_save_regs`. -/
theorem agree_undef_caller_save_regs {ms : Mach.regset} {sp : Val}
    {rs : Asm.regset} (ha : agree ms sp rs) :
    agree (Mach.undef_caller_save_regs ms) sp
      (Asm.undef_caller_save_regs rs) := by
  constructor
  · simp [Asm.undef_caller_save_regs]
    exact ha.agree_sp
  · exact ha.agree_sp_def
  · intro r
    by_cases hc : is_callee_save r = true
    · have hmem := (preg_of_mem_callee_save r).2 hc
      simp [Mach.undef_caller_save_regs, Asm.undef_caller_save_regs,
        hc, hmem, preg_of_not_SP r]
      exact ha.agree_mregs r
    · have hnotmem :
          Asm.preg_of r ∉ (all_mregs.filter is_callee_save).map Asm.preg_of :=
        fun hmem => hc ((preg_of_mem_callee_save r).1 hmem)
      have hfalse : is_callee_save r = false := by
        cases hval : is_callee_save r <;> simp_all
      simp [Mach.undef_caller_save_regs, Asm.undef_caller_save_regs,
        hfalse, hnotmem, preg_of_not_SP r]
      exact Val.lessdef.lessdef_undef _

omit TRANSF in
/-- `Asmgenproof1.agree_nextinstr_nf`. -/
theorem agree_nextinstr_nf {ms : Mach.regset} {sp : Val}
    {rs : Asm.regset} (ha : agree ms sp rs) :
    agree ms sp (Asm.nextinstr_nf rs) := by
  unfold Asm.nextinstr_nf
  apply agree_nextinstr
  apply agree_undef_nondata_regs ha
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

omit TRANSF in
/-- `Asmgenproof1.nextinstr_nf_inv`. -/
theorem nextinstr_nf_inv {r : Asm.preg} {rs : Asm.regset}
    (h : match r with
      | .PC | .CR _ => False
      | _ => True) : Asm.nextinstr_nf rs r = rs r := by
  cases r <;>
    simp_all [Asm.nextinstr_nf, Asm.nextinstr, Asm.undef_regs,
      Asm.Pregmap.set]

omit TRANSF in
/-- `Asmgenproof1.nextinstr_nf_inv1`. -/
theorem nextinstr_nf_inv1 {r : Asm.preg} {rs : Asm.regset}
    (h : Asm.data_preg r = true) : Asm.nextinstr_nf rs r = rs r := by
  apply nextinstr_nf_inv
  cases r <;> simp_all [Asm.data_preg]

omit TRANSF in
/-- `Asmgenproof1.nextinstr_nf_set_preg`. -/
theorem nextinstr_nf_set_preg (rs : Asm.regset) (mr : mreg) (v : Val) :
    Asm.nextinstr_nf (Asm.Pregmap.set (Asm.preg_of mr) v rs) .PC =
      Val.offset_ptr (rs .PC) POfs.one := by
  unfold Asm.nextinstr_nf
  rw [nextinstr_pc]
  rw [undef_regs_other]
  · have hpc : Asm.Pregmap.set (Asm.preg_of mr) v rs .PC = rs .PC :=
      Asm.Pregmap.gso .PC (Asm.preg_of mr) v rs (preg_of_not_PC mr).symm
    rw [hpc]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp

omit TRANSF in
/-- `Asmgenproof0.extcall_arg_match`. -/
theorem extcall_arg_match {ms : Mach.regset} {sp : Val}
    {rs : Asm.regset} {m m' : Mem} {l : Loc} {v : Val}
    (hag : agree ms sp rs) (hext : Mem.extends m m')
    (harg : Mach.ExtcallArg ms m sp l v) :
    ∃ v', Asm.ExtcallArg rs m' l v' ∧ Val.lessdef v v' := by
  cases harg with
  | extcall_arg_reg r =>
      exact ⟨rs (Asm.preg_of r), .extcall_arg_reg r, hag.agree_mregs r⟩
  | extcall_arg_stack ofs ty v hload =>
      simp only [Mach.load_stack] at hload
      obtain ⟨v', hload', hv⟩ := Mem.loadv_extends hext hload
        (.lessdef_refl _)
      refine ⟨v', ?_, hv⟩
      apply Asm.ExtcallArg.extcall_arg_stack ofs ty
        (Stacklayout.fe_ofs_arg + 4 * ofs) v' rfl
      simpa [hag.agree_sp] using hload'

omit TRANSF in
/-- `Asmgenproof0.extcall_arg_pair_match`. -/
theorem extcall_arg_pair_match {ms : Mach.regset} {sp : Val}
    {rs : Asm.regset} {m m' : Mem} {p : Rpair Loc} {v : Val}
    (hag : agree ms sp rs) (hext : Mem.extends m m')
    (harg : Mach.ExtcallArgPair ms m sp p v) :
    ∃ v', Asm.ExtcallArgPair rs m' p v' ∧ Val.lessdef v v' := by
  cases harg with
  | extcall_arg_one l v h =>
      obtain ⟨v', harg', hv⟩ := extcall_arg_match hag hext h
      exact ⟨v', .extcall_arg_one l v' harg', hv⟩
  | extcall_arg_twolong hi lo vhi vlo hhi hlo =>
      obtain ⟨vhi', hhi', hvhi⟩ := extcall_arg_match hag hext hhi
      obtain ⟨vlo', hlo', hvlo⟩ := extcall_arg_match hag hext hlo
      exact ⟨Val.longofwords vhi' vlo',
        .extcall_arg_twolong hi lo vhi' vlo' hhi' hlo',
        Val.longofwords_lessdef vhi vlo vhi' vlo' hvhi hvlo⟩

omit TRANSF in
/-- `Asmgenproof0.extcall_args_match`. -/
theorem extcall_args_match {ms : Mach.regset} {sp : Val}
    {rs : Asm.regset} {m m' : Mem}
    (hag : agree ms sp rs) (hext : Mem.extends m m')
    {ll : List (Rpair Loc)} {vl : List Val}
    (hargs : ListForall2 (Mach.ExtcallArgPair ms m sp) ll vl) :
    ∃ vl', ListForall2 (Asm.ExtcallArgPair rs m') ll vl' ∧
      Val.lessdef_list vl vl' := by
  induction hargs with
  | nil => exact ⟨[], .nil, .lessdef_list_nil⟩
  | cons hhead htail ih =>
      obtain ⟨v', hhead', hv⟩ := extcall_arg_pair_match hag hext hhead
      obtain ⟨vl', htail', hvl⟩ := ih
      exact ⟨v' :: vl', .cons hhead' htail', .lessdef_list_cons hv hvl⟩

omit TRANSF in
/-- `Asmgenproof0.extcall_arguments_match`. -/
theorem extcall_arguments_match {ms : Mach.regset} {sp : Val}
    {rs : Asm.regset} {m m' : Mem} {sg : Signature} {args : List Val}
    (hag : agree ms sp rs) (hext : Mem.extends m m')
    (hargs : Mach.extcall_arguments ms m sp sg args) :
    ∃ args', Asm.extcall_arguments rs m' sg args' ∧
      Val.lessdef_list args args' :=
  extcall_args_match hag hext hargs

omit TRANSF in
private theorem builtin_arg_match {genv : Senv.T} {rs : Asm.regset}
    {sp : Val} {m : Mem} {a : BuiltinArg mreg} {v : Val}
    (h : EvalBuiltinArg genv (fun r => rs (Asm.preg_of r)) sp m a v) :
    EvalBuiltinArg genv rs sp m (map_builtin_arg Asm.preg_of a) v := by
  induction h with
  | eval_BA x => exact .eval_BA (Asm.preg_of x)
  | eval_BA_int n => exact .eval_BA_int n
  | eval_BA_long n => exact .eval_BA_long n
  | eval_BA_float n => exact .eval_BA_float n
  | eval_BA_single n => exact .eval_BA_single n
  | eval_BA_loadstack chunk ofs v hload =>
      exact .eval_BA_loadstack chunk ofs v hload
  | eval_BA_addrstack ofs => exact .eval_BA_addrstack ofs
  | eval_BA_loadglobal chunk id ofs v hload =>
      exact .eval_BA_loadglobal chunk id ofs v hload
  | eval_BA_addrglobal id ofs => exact .eval_BA_addrglobal id ofs
  | eval_BA_splitlong hi lo vhi vlo hhi hlo ihhi ihlo =>
      exact .eval_BA_splitlong _ _ _ _ ihhi ihlo
  | eval_BA_addptr a₁ a₂ v₁ v₂ h₁ h₂ ih₁ ih₂ =>
      exact .eval_BA_addptr _ _ _ _ ih₁ ih₂

omit TRANSF in
/-- `Asmgenproof0.builtin_args_match`. -/
theorem builtin_args_match {genv : Senv.T} {ms : Mach.regset}
    {sp : Val} {rs : Asm.regset} {m m' : Mem}
    (hag : agree ms sp rs) (hext : Mem.extends m m')
    {al : List (BuiltinArg mreg)} {vl : List Val}
    (hargs : EvalBuiltinArgs genv ms sp m al vl) :
    ∃ vl', EvalBuiltinArgs genv rs sp m'
        (al.map (map_builtin_arg Asm.preg_of)) vl' ∧
      Val.lessdef_list vl vl' := by
  induction hargs with
  | nil => exact ⟨[], .nil, .lessdef_list_nil⟩
  | cons hhead htail ih =>
      obtain ⟨v', hhead', hv⟩ :=
        eval_builtin_arg_lessdef hag.agree_mregs hext hhead
      obtain ⟨vl', htail', hvl⟩ := ih
      exact ⟨v' :: vl', .cons (builtin_arg_match hhead') htail',
        .lessdef_list_cons hv hvl⟩

/-! ## Correspondence between Mach and assembly code -/

omit TRANSF in
/-- `Asmgenproof.agree_set_res`. -/
theorem agree_set_res {res : BuiltinRes mreg} {ms : Mach.regset}
    {sp : Val} {rs : Asm.regset} {v v' : Val}
    (ha : agree ms sp rs) (hv : Val.lessdef v v') :
    agree (Mach.set_res res v ms) sp
      (Asm.set_res (map_builtin_res Asm.preg_of res) v' rs) := by
  induction res generalizing ms rs v v' with
  | BR r =>
      exact agree_set_mreg_parallel ha hv
  | BR_none => exact ha
  | BR_splitlong hi lo ihhi ihlo =>
      exact ihlo (ihhi ha (Val.hiword_lessdef v v' hv))
        (Val.loword_lessdef v v' hv)

omit TRANSF in
/-- `Asmgenproof.set_res_other`. -/
theorem set_res_other {r : Asm.preg} {res : BuiltinRes mreg}
    {v : Val} {rs : Asm.regset} (hdata : Asm.data_preg r = false) :
    Asm.set_res (map_builtin_res Asm.preg_of res) v rs r = rs r := by
  induction res generalizing v rs with
  | BR mr =>
      simp only [map_builtin_res, Asm.set_res]
      apply Asm.Pregmap.gso
      exact fun heq => data_diff (preg_of_data mr) hdata heq.symm
  | BR_none => rfl
  | BR_splitlong hi lo ihhi ihlo =>
      simp only [map_builtin_res, Asm.set_res]
      rw [ihlo, ihhi]

omit TRANSF in
/-- `Asmgenproof.find_instr_in`. -/
theorem find_instr_in {c : Asm.code} {pos : Int} {i : Asm.Instruction}
    (h : Asm.find_instr pos c = some i) : i ∈ c := by
  induction c generalizing pos with
  | nil => simp [Asm.find_instr] at h
  | cons head tail ih =>
      simp only [Asm.find_instr] at h
      by_cases hp : pos = 0
      · rw [if_pos hp] at h
        cases h
        exact List.Mem.head _
      · rw [if_neg hp] at h
        exact List.Mem.tail head (ih h)

/-- `Asmgenproof.code_tail`: the suffix beginning at the given instruction
offset. -/
inductive code_tail : Int → Asm.code → Asm.code → Prop where
  | code_tail_0 (c : Asm.code) : code_tail 0 c c
  | code_tail_S (pos : Int) (i : Asm.Instruction) (c₁ c₂ : Asm.code)
      (h : code_tail pos c₁ c₂) :
      code_tail (pos + 1) (i :: c₁) c₂

omit TRANSF in
/-- `Asmgenproof.code_tail_pos`. -/
theorem code_tail_pos {pos : Int} {c₁ c₂ : Asm.code}
    (h : code_tail pos c₁ c₂) : 0 ≤ pos := by
  induction h <;> omega

omit TRANSF in
private theorem find_instr_tail_aux {c₁ tail : Asm.code} {pos : Int}
    (h : code_tail pos c₁ tail) : ∀ {i : Asm.Instruction} {c₂},
      tail = i :: c₂ → Asm.find_instr pos c₁ = some i := by
  induction h with
  | code_tail_0 c =>
      intro i c₂ heq
      subst c
      simp [Asm.find_instr]
  | code_tail_S p head c₁ tail ht ih =>
      intro i c₂ heq
      have hp := code_tail_pos ht
      simp only [Asm.find_instr]
      have hn : p + 1 ≠ 0 := by omega
      rw [if_neg hn]
      have hs : p + 1 - 1 = p := by omega
      rw [hs]
      exact ih heq

omit TRANSF in
/-- `Asmgenproof.find_instr_tail`. -/
theorem find_instr_tail {c₁ c₂ : Asm.code} {i : Asm.Instruction}
    {pos : Int} (h : code_tail pos c₁ (i :: c₂)) :
    Asm.find_instr pos c₁ = some i := by
  exact find_instr_tail_aux h rfl

omit TRANSF in
private theorem code_tail_length {fn c : Asm.code} {ofs : Int}
    (h : code_tail ofs fn c) :
    list_length_z c + ofs = list_length_z fn := by
  induction h with
  | code_tail_0 => omega
  | code_tail_S pos head c₁ c₂ ht ih =>
      rw [list_length_z_cons]
      omega

omit TRANSF in
/-- `Asmgenproof.code_tail_bounds_1`. -/
theorem code_tail_bounds_1 {fn c : Asm.code} {ofs : Int}
    (h : code_tail ofs fn c) : 0 ≤ ofs ∧ ofs ≤ list_length_z fn := by
  induction h with
  | code_tail_0 c => simp [list_length_z]
  | code_tail_S pos i c₁ c₂ h ih =>
      rw [list_length_z_cons]
      omega

omit TRANSF in
/-- `Asmgenproof.code_tail_bounds_2`. -/
theorem code_tail_bounds_2 {fn c : Asm.code} {ofs : Int}
    {i : Asm.Instruction} (h : code_tail ofs fn (i :: c)) :
    0 ≤ ofs ∧ ofs < list_length_z fn := by
  have hb := code_tail_bounds_1 h
  have hlen := code_tail_length h
  have hcpos : 0 ≤ list_length_z c := by simp [list_length_z]
  rw [list_length_z_cons] at hlen
  omega

omit TRANSF in
/-- `Asmgenproof.code_tail_next`. -/
theorem code_tail_next {fn c : Asm.code} {ofs : Int}
    {i : Asm.Instruction} (h : code_tail ofs fn (i :: c)) :
    code_tail (ofs + 1) fn c := by
  generalize heq : i :: c = tail at h
  induction h with
  | code_tail_0 tail =>
      subst tail
      exact .code_tail_S 0 i c c (.code_tail_0 c)
  | code_tail_S pos head c₁ tail ht ih =>
      subst tail
      exact .code_tail_S (pos + 1) head c₁ c (ih rfl)

omit TRANSF in
/-- `Asmgenproof.is_tail_code_tail`. -/
theorem is_tail_code_tail {c₁ c₂ : Asm.code} (h : c₁ <:+ c₂) :
    ∃ ofs, code_tail ofs c₂ c₁ := by
  obtain ⟨pre, rfl⟩ := h
  induction pre with
  | nil => exact ⟨0, .code_tail_0 c₁⟩
  | cons i pre ih =>
      obtain ⟨ofs, htail⟩ := ih
      exact ⟨ofs + 1, .code_tail_S ofs i (pre ++ c₁) c₁ htail⟩

omit TRANSF in
/-- `Asmgenproof.transl_code_rec_transl_code`. -/
theorem transl_code_rec_transl_code (f : Mach.Function)
    (il : List Mach.Instruction) (ep : Bool) (k : Asm.code → Res Asm.code) :
    Asmgen.transl_code_rec f il ep k = (do
      let c ← Asmgen.transl_code f il ep
      k c) := by
  induction il generalizing ep k with
  | nil => simp [Asmgen.transl_code_rec, Asmgen.transl_code]
  | cons i il ih =>
      simp only [Asmgen.transl_code_rec, Asmgen.transl_code]
      rw [ih]
      cases hc : Asmgen.transl_code f il (Asmgen.it1_is_parent ep i) with
      | error msg => rfl
      | ok c =>
          cases hi : Asmgen.transl_instr f i ep c <;> rfl

omit TRANSF in
/-- `Asmgenproof.transl_code'_transl_code`. -/
theorem transl_code'_transl_code (f : Mach.Function)
    (il : List Mach.Instruction) (ep : Bool) :
    Asmgen.transl_code' f il ep = Asmgen.transl_code f il ep := by
  unfold Asmgen.transl_code'
  rw [transl_code_rec_transl_code]
  cases Asmgen.transl_code f il ep <;> rfl

omit TRANSF in
/-- Concrete inversion property used by the generic return-address proof in
`backend/Asmgenproof0.v`. -/
theorem transf_function_inv {f : Mach.Function} {tf : Asm.Function}
    (h : Asmgen.transf_function f = .ok tf) :
    ∃ tc ep, Asmgen.transl_code f f.fn_code ep = .ok tc ∧ tc <:+ tf.fn_code := by
  simp only [Asmgen.transf_function] at h
  cases ht : Asmgen.transl_function f with
  | error msg => simp [ht] at h
  | ok tf' =>
      by_cases hover : POfs.max_unsigned < list_length_z tf'.fn_code
      · simp [ht, hover] at h
      · simp [ht, hover] at h
        cases h
        simp only [Asmgen.transl_function] at ht
        cases hc : Asmgen.transl_code' f f.fn_code true with
        | error msg => simp [hc] at ht
        | ok tc =>
            simp [hc] at ht
            cases ht
            refine ⟨tc, true, ?_, List.suffix_cons _ _⟩
            rw [← transl_code'_transl_code]
            exact hc

omit TRANSF in
/-- Generic compositionality lemma from `backend/Asmgenproof0.v`. -/
theorem transl_code_tail
    (hinstr : ∀ f i ep k c,
      Asmgen.transl_instr f i ep k = .ok c → k <:+ c)
    {f : Mach.Function} {c₁ c₂ : Mach.code} (htail : c₁ <:+ c₂)
    {tc₂ : Asm.code} {ep₂ : Bool}
    (htrans : Asmgen.transl_code f c₂ ep₂ = .ok tc₂) :
    ∃ tc₁ ep₁, Asmgen.transl_code f c₁ ep₁ = .ok tc₁ ∧ tc₁ <:+ tc₂ := by
  obtain ⟨pre, rfl⟩ := htail
  induction pre generalizing ep₂ tc₂ with
  | nil => exact ⟨tc₂, ep₂, htrans, List.suffix_refl tc₂⟩
  | cons i pre ih =>
      simp only [List.cons_append, Asmgen.transl_code] at htrans
      obtain ⟨tc, htailTrans, hinstrTrans⟩ := Res.bind_inversion htrans
      obtain ⟨tc₁, ep₁, hc₁, hsuffix⟩ := ih htailTrans
      exact ⟨tc₁, ep₁, hc₁, hsuffix.trans
        (hinstr f i ep₂ tc tc₂ hinstrTrans)⟩

omit TRANSF in
/-- `Asmgenproof.transf_function_no_overflow`. -/
theorem transf_function_no_overflow {f : Mach.Function} {tf : Asm.Function}
    (h : Asmgen.transf_function f = .ok tf) :
    list_length_z tf.fn_code ≤ POfs.max_unsigned := by
  simp only [Asmgen.transf_function] at h
  cases ht : Asmgen.transl_function f with
  | error msg => simp [ht] at h
  | ok tf' =>
      by_cases hover : POfs.max_unsigned < list_length_z tf'.fn_code
      · simp [ht, hover] at h
      · simp [ht, hover] at h
        cases h
        omega

omit TRANSF in
/-- `Asmgenproof.code_tail_next_int`. -/
theorem code_tail_next_int {fn c : Asm.code} {ofs : Ptrofs}
    {i : Asm.Instruction}
    (hlen : list_length_z fn ≤ POfs.max_unsigned)
    (htail : code_tail (POfs.unsigned ofs) fn (i :: c)) :
    code_tail (POfs.unsigned (POfs.add ofs POfs.one)) fn c := by
  have hb := code_tail_bounds_2 htail
  have hrange : 0 ≤ POfs.unsigned ofs ∧
      POfs.unsigned ofs ≤ POfs.max_unsigned := by
    simpa [POfs.unsigned, POfs.max_unsigned] using
      (I64.unsigned_range_2 ofs)
  have haddlo : 0 ≤ POfs.unsigned ofs + 1 := by omega
  have haddhi : POfs.unsigned ofs + 1 ≤ POfs.max_unsigned := by omega
  have hrepr : POfs.repr (POfs.unsigned ofs) = ofs := by
    exact I64.repr_unsigned ofs
  have hone : POfs.repr 1 = POfs.one := by decide
  have haddrepr : POfs.repr (POfs.unsigned ofs + 1) =
      POfs.add ofs POfs.one := by
    rw [POfs.repr_add, hrepr, hone]
  have huadd :
      POfs.unsigned (POfs.add ofs POfs.one) = POfs.unsigned ofs + 1 := by
    rw [← haddrepr]
    exact I64.unsigned_repr _ haddlo haddhi
  rw [huadd]
  exact code_tail_next htail

omit TRANSF in
/-- `Asmgenproof.transl_code_at_pc`. -/
inductive transl_code_at_pc (genv : Mach.genv) :
    Val → Block → Mach.Function → Mach.code → Bool →
      Asm.Function → Asm.code → Prop where
  | transl_code_at_pc_intro (b : Block) (ofs : Ptrofs)
      (f : Mach.Function) (c : Mach.code) (ep : Bool)
      (tf : Asm.Function) (tc : Asm.code)
      (hfind : Genv.find_funct_ptr genv b = some (.Internal f))
      (hfun : Asmgen.transf_function f = .ok tf)
      (hcode : Asmgen.transl_code f c ep = .ok tc)
      (htail : code_tail (POfs.unsigned ofs) tf.fn_code tc) :
      transl_code_at_pc genv (.Vptr b ofs) b f c ep tf tc

omit TRANSF in
/-- `Asmgenproof.return_address_offset`. -/
def return_address_offset (f : Mach.Function) (c : Mach.code)
    (ofs : Ptrofs) : Prop :=
  ∀ tf tc, Asmgen.transf_function f = .ok tf →
    Asmgen.transl_code f c false = .ok tc →
    code_tail (POfs.unsigned ofs) tf.fn_code tc

omit TRANSF in
/-- Generic `Asmgenproof0.return_address_exists`, parameterized by the
instruction-level suffix property. -/
private theorem return_address_exists_of_instr_suffix
    (hinstr : ∀ f i ep k c,
      Asmgen.transl_instr f i ep k = .ok c → k <:+ c)
    {f : Mach.Function} {sg : Signature} {ros : Sum mreg Ident}
    {c : Mach.code} (htail : (.Mcall sg ros :: c) <:+ f.fn_code) :
    ∃ ra, return_address_offset f c ra := by
  cases htf : Asmgen.transf_function f with
  | error msg =>
      refine ⟨POfs.zero, ?_⟩
      intro tf tc hbad
      rw [htf] at hbad
      cases hbad
  | ok tf =>
      obtain ⟨tcFull, epFull, hfull, hsFull⟩ := transf_function_inv htf
      obtain ⟨tcCall, epCall, hcall, hsCall⟩ :=
        transl_code_tail hinstr htail hfull
      simp only [Asmgen.transl_code] at hcall
      obtain ⟨tc, htc, hcallInstr⟩ := Res.bind_inversion hcall
      have htcFalse : Asmgen.transl_code f c false = .ok tc := by
        simpa [Asmgen.it1_is_parent] using htc
      have hsuffix : tc <:+ tf.fn_code :=
        (hinstr f (.Mcall sg ros) epCall tc tcCall hcallInstr).trans
          (hsCall.trans hsFull)
      obtain ⟨ofs, hcodeTail⟩ := is_tail_code_tail hsuffix
      refine ⟨POfs.repr ofs, ?_⟩
      intro tf' tc' htf' htc'
      rw [htf] at htf'
      cases htf'
      rw [htcFalse] at htc'
      cases htc'
      have hb := code_tail_bounds_1 hcodeTail
      have hlen := transf_function_no_overflow htf
      have hu : POfs.unsigned (POfs.repr ofs) = ofs :=
        I64.unsigned_repr ofs hb.1 (Int.le_trans hb.2 hlen)
      rw [hu]
      exact hcodeTail

/-! ## Label preservation -/

omit TRANSF in
/-- `Asmgenproof.find_label`. -/
def find_label (lbl : Asm.label) : Asm.code → Option Asm.code
  | [] => none
  | instr :: c =>
      if Asm.is_label lbl instr then some c else find_label lbl c

omit TRANSF in
/-- `Asmgenproof.tail_nolabel`. -/
def tail_nolabel (k c : Asm.code) : Prop :=
  k <:+ c ∧ ∀ lbl, find_label lbl c = find_label lbl k

omit TRANSF in
/-- `Asmgenproof.nolabel`. -/
def nolabel (i : Asm.Instruction) : Prop :=
  match i with
  | .Plabel _ => False
  | _ => True

omit TRANSF in
/-- `Asmgenproof.tail_nolabel_refl`. -/
theorem tail_nolabel_refl (c : Asm.code) : tail_nolabel c c := by
  exact ⟨List.suffix_refl c, fun _ => rfl⟩

omit TRANSF in
/-- `Asmgenproof.tail_nolabel_trans`. -/
theorem tail_nolabel_trans {c₁ c₂ c₃ : Asm.code}
    (h₂₃ : tail_nolabel c₂ c₃) (h₁₂ : tail_nolabel c₁ c₂) :
    tail_nolabel c₁ c₃ := by
  exact ⟨h₁₂.1.trans h₂₃.1, fun lbl =>
    (h₂₃.2 lbl).trans (h₁₂.2 lbl)⟩

omit TRANSF in
private theorem nolabel_is_label_false {i : Asm.Instruction}
    (h : nolabel i) (lbl : Asm.label) : Asm.is_label lbl i = false := by
  cases i <;> simp_all [nolabel, Asm.is_label]

omit TRANSF in
/-- `Asmgenproof.tail_nolabel_cons`. -/
theorem tail_nolabel_cons {i : Asm.Instruction} {c k : Asm.code}
    (hi : nolabel i) (h : tail_nolabel k c) :
    tail_nolabel k (i :: c) := by
  constructor
  · exact h.1.trans (List.suffix_cons i c)
  · intro lbl
    simp only [find_label, nolabel_is_label_false hi lbl, Bool.false_eq_true,
      if_false]
    exact h.2 lbl

omit TRANSF in
private theorem tail_nolabel_append {pre k : Asm.code}
    (h : ∀ i ∈ pre, nolabel i) :
    tail_nolabel k (pre ++ k) := by
  induction pre with
  | nil => simpa using tail_nolabel_refl k
  | cons i pre ih =>
      rw [List.cons_append]
      apply tail_nolabel_cons
      · exact h i (List.Mem.head _)
      · apply ih
        intro j hj
        exact h j (List.Mem.tail i hj)

omit TRANSF in
/-- `Asmgenproof.tail_nolabel_find_label`. -/
theorem tail_nolabel_find_label {lbl : Asm.label} {k c : Asm.code}
    (h : tail_nolabel k c) : find_label lbl c = find_label lbl k :=
  h.2 lbl

omit TRANSF in
/-- `Asmgenproof.tail_nolabel_is_tail`. -/
theorem tail_nolabel_is_tail {k c : Asm.code}
    (h : tail_nolabel k c) : k <:+ c := h.1

omit TRANSF in
/-- `Asmgenproof.mk_mov_label`. -/
theorem mk_mov_label {rd rs : Asm.preg} {k c : Asm.code}
    (h : Asmgen.mk_mov rd rs k = .ok c) : tail_nolabel k c := by
  cases rd <;> cases rs <;> simp [Asmgen.mk_mov] at h
  all_goals try { cases h; apply tail_nolabel_cons <;>
    simp [nolabel, tail_nolabel_refl] }

omit TRANSF in
/-- `Asmgenproof.mk_shrximm_label`. -/
theorem mk_shrximm_label {n : Int32} {k c : Asm.code}
    (h : Asmgen.mk_shrximm n k = .ok c) : tail_nolabel k c := by
  simp only [Asmgen.mk_shrximm, Res.ok.injEq] at h
  subst c
  apply tail_nolabel_append
  simp [nolabel]

omit TRANSF in
/-- `Asmgenproof.mk_shrxlimm_label`. -/
theorem mk_shrxlimm_label {n : Int32} {k c : Asm.code}
    (h : Asmgen.mk_shrxlimm n k = .ok c) : tail_nolabel k c := by
  simp only [Asmgen.mk_shrxlimm, Res.ok.injEq] at h
  split at h
  · subst c
    apply tail_nolabel_cons <;> simp [nolabel, tail_nolabel_refl]
  · subst c
    apply tail_nolabel_append
    simp [nolabel]

omit TRANSF in
/-- `Asmgenproof.mk_intconv_label`. -/
theorem mk_intconv_label
    {mk : Asm.ireg → Asm.ireg → Asm.Instruction}
    {r₁ r₂ : Asm.ireg} {k c : Asm.code}
    (h : Asmgen.mk_intconv mk r₁ r₂ k = .ok c)
    (hmk : ∀ r r', nolabel (mk r r')) : tail_nolabel k c := by
  simp only [Asmgen.mk_intconv] at h
  split at h
  · cases h
    exact tail_nolabel_cons (hmk _ _) (tail_nolabel_refl k)
  · cases h
    exact tail_nolabel_cons (by simp [nolabel])
      (tail_nolabel_cons (hmk _ _) (tail_nolabel_refl k))

omit TRANSF in
/-- `Asmgenproof.mk_storebyte_label`. -/
theorem mk_storebyte_label {addr : Asm.addrmode} {r : Asm.ireg}
    {k c : Asm.code} (h : Asmgen.mk_storebyte addr r k = .ok c) :
    tail_nolabel k c := by
  simp only [Asmgen.mk_storebyte] at h
  split at h
  · cases h
    apply tail_nolabel_cons <;> simp [nolabel, tail_nolabel_refl]
  · split at h
    · cases h
      exact tail_nolabel_cons (by simp [nolabel])
        (tail_nolabel_cons (by simp [nolabel])
          (tail_nolabel_cons (by simp [nolabel]) (tail_nolabel_refl k)))
    · cases h
      exact tail_nolabel_cons (by simp [nolabel])
        (tail_nolabel_cons (by simp [nolabel]) (tail_nolabel_refl k))

omit TRANSF in
/-- `Asmgenproof.loadind_label`. -/
theorem loadind_label {base : Asm.ireg} {ofs : Ptrofs} {ty : Typ}
    {dst : mreg} {k c : Asm.code}
    (h : Asmgen.loadind base ofs ty dst k = .ok c) :
    tail_nolabel k c := by
  cases ty <;> cases hp : Asm.preg_of dst <;>
    simp [Asmgen.loadind, hp] at h
  all_goals
    try (by_cases h64 : Archi.ptr64 = true <;> simp [h64] at h)
  all_goals
    subst c
    exact tail_nolabel_cons (by simp [nolabel]) (tail_nolabel_refl k)

omit TRANSF in
/-- `Asmgenproof.storeind_label`. -/
theorem storeind_label {src : mreg} {base : Asm.ireg} {ofs : Ptrofs}
    {ty : Typ} {k c : Asm.code}
    (h : Asmgen.storeind src base ofs ty k = .ok c) :
    tail_nolabel k c := by
  cases ty <;> cases hp : Asm.preg_of src <;>
    simp [Asmgen.storeind, hp] at h
  all_goals
    try (by_cases h64 : Archi.ptr64 = true <;> simp [h64] at h)
  all_goals
    subst c
    exact tail_nolabel_cons (by simp [nolabel]) (tail_nolabel_refl k)

omit TRANSF in
/-- `Asmgenproof.mk_setcc_base_label`. -/
theorem mk_setcc_base_label (xc : Asmgen.extcond) (rd : Asm.ireg)
    (k : Asm.code) : tail_nolabel k (Asmgen.mk_setcc_base xc rd k) := by
  cases xc with
  | Cond_base c =>
      exact tail_nolabel_cons (by simp [nolabel]) (tail_nolabel_refl k)
  | Cond_or c₁ c₂ =>
      simp only [Asmgen.mk_setcc_base]
      split
      all_goals
        exact tail_nolabel_cons (by simp [nolabel])
          (tail_nolabel_cons (by simp [nolabel])
            (tail_nolabel_cons (by simp [nolabel]) (tail_nolabel_refl k)))
  | Cond_and c₁ c₂ =>
      simp only [Asmgen.mk_setcc_base]
      split
      all_goals
        exact tail_nolabel_cons (by simp [nolabel])
          (tail_nolabel_cons (by simp [nolabel])
            (tail_nolabel_cons (by simp [nolabel]) (tail_nolabel_refl k)))

omit TRANSF in
/-- `Asmgenproof.mk_setcc_label`. -/
theorem mk_setcc_label (xc : Asmgen.extcond) (rd : Asm.ireg)
    (k : Asm.code) : tail_nolabel k (Asmgen.mk_setcc xc rd k) := by
  simp only [Asmgen.mk_setcc]
  split
  · exact mk_setcc_base_label xc rd k
  · exact tail_nolabel_trans (mk_setcc_base_label xc .RAX _)
      (tail_nolabel_cons (by simp [nolabel]) (tail_nolabel_refl k))

omit TRANSF in
/-- `Asmgenproof.mk_jcc_label`. -/
theorem mk_jcc_label (xc : Asmgen.extcond) (lbl : Asm.label)
    (k : Asm.code) : tail_nolabel k (Asmgen.mk_jcc xc lbl k) := by
  cases xc with
  | Cond_base c =>
      exact tail_nolabel_cons (by simp [nolabel])
        (tail_nolabel_refl k)
  | Cond_or c₁ c₂ =>
      exact tail_nolabel_cons (by simp [nolabel])
        (tail_nolabel_cons (by simp [nolabel]) (tail_nolabel_refl k))
  | Cond_and c₁ c₂ =>
      exact tail_nolabel_cons (by simp [nolabel]) (tail_nolabel_refl k)

omit TRANSF in
/-- `Asmgenproof.mk_sel_label`. -/
theorem mk_sel_label {xc : Asmgen.extcond} {rd r₂ : Asm.ireg}
    {k c : Asm.code} (h : Asmgen.mk_sel xc rd r₂ k = .ok c) :
    tail_nolabel k c := by
  cases xc <;> simp [Asmgen.mk_sel] at h
  · cases h
    apply tail_nolabel_cons <;> simp [nolabel, tail_nolabel_refl]
  · cases h
    exact tail_nolabel_cons (by simp [nolabel])
      (tail_nolabel_cons (by simp [nolabel]) (tail_nolabel_refl k))

omit TRANSF in
private theorem res_bind_one_label {A : Type} {x : Res A}
    {mk : A → Asm.Instruction} {k c : Asm.code}
    (hmk : ∀ a, nolabel (mk a))
    (h : (do let a ← x; return mk a :: k) = .ok c) :
    tail_nolabel k c := by
  cases x <;> simp_all
  subst c
  exact tail_nolabel_cons (hmk _) (tail_nolabel_refl k)

omit TRANSF in
private theorem res_bind_two_label {A B : Type} {x : Res A}
    {y : A → Res B} {mk : A → B → Asm.Instruction} {k c : Asm.code}
    (hmk : ∀ a b, nolabel (mk a b))
    (h : (do
      let a ← x
      let b ← y a
      return mk a b :: k) = .ok c) : tail_nolabel k c := by
  cases x with
  | error msg => simp at h
  | ok a =>
      cases hy : y a with
      | error msg => simp [hy] at h
      | ok b =>
          simp [hy] at h
          subst c
          exact tail_nolabel_cons (hmk _ _) (tail_nolabel_refl k)

omit TRANSF in
private theorem floatcomp_nolabel (cmp : Comparison) (r₁ r₂ : Asm.freg) :
    nolabel (Asmgen.floatcomp cmp r₁ r₂) := by
  cases cmp <;> trivial

omit TRANSF in
private theorem floatcomp32_nolabel (cmp : Comparison) (r₁ r₂ : Asm.freg) :
    nolabel (Asmgen.floatcomp32 cmp r₁ r₂) := by
  cases cmp <;> trivial

omit TRANSF in
/-- `Asmgenproof.transl_cond_label`. -/
theorem transl_cond_label {cond : Condition} {args : List mreg}
    {k c : Asm.code} (h : Asmgen.transl_cond cond args k = .ok c) :
    tail_nolabel k c := by
  cases args with
  | nil => cases cond <;> simp [Asmgen.transl_cond] at h
  | cons a rest =>
      cases rest with
      | nil =>
          cases cond <;> simp only [Asmgen.transl_cond] at h
          all_goals try simp at h
          all_goals
            apply res_bind_one_label (h := h)
            intro r
            first
            | exact True.intro
            | split <;> exact True.intro
      | cons b rest =>
          cases rest with
          | nil =>
              cases cond <;> simp only [Asmgen.transl_cond] at h
              all_goals try simp at h
              all_goals
                apply res_bind_two_label (h := h)
                intro r₁ r₂
                first
                | exact True.intro
                | exact floatcomp_nolabel _ _ _
                | exact floatcomp32_nolabel _ _ _
          | cons d rest => cases cond <;> simp [Asmgen.transl_cond] at h

omit TRANSF in
private theorem transl_sel_label {cond : Condition} {args : List mreg}
    {rd r₂ : Asm.ireg} {k c : Asm.code}
    (h : Asmgen.transl_sel cond args rd r₂ k = .ok c) :
    tail_nolabel k c := by
  simp only [Asmgen.transl_sel] at h
  split at h
  · cases h
    exact tail_nolabel_cons (by simp [nolabel]) (tail_nolabel_refl k)
  · obtain ⟨k₁, hsel, hcond⟩ := Res.bind_inversion h
    exact tail_nolabel_trans (transl_cond_label hcond) (mk_sel_label hsel)

omit TRANSF in
private theorem transl_cond_setcc_label {cond : Condition} {args : List mreg}
    {rd : Asm.ireg} {k c : Asm.code}
    (h : Asmgen.transl_cond cond args
      (Asmgen.mk_setcc (Asmgen.testcond_for_condition cond) rd k) = .ok c) :
    tail_nolabel k c :=
  tail_nolabel_trans (transl_cond_label h)
    (mk_setcc_label (Asmgen.testcond_for_condition cond) rd k)

omit TRANSF in
private inductive tail_res (k : Asm.code) : Res Asm.code → Prop where
  | ok {c : Asm.code} (h : tail_nolabel k c) : tail_res k (.ok c)
  | error (msg : Errmsg) : tail_res k (.error msg)

omit TRANSF in
private theorem tail_res_bind {A : Type} {k : Asm.code} {r : Res A}
    {f : A → Res Asm.code} (hf : ∀ a, tail_res k (f a)) :
    tail_res k (r >>= f) := by
  cases r with
  | ok a => exact hf a
  | error msg => exact .error msg

omit TRANSF in
private theorem tail_res_ok {k c : Asm.code} (h : tail_nolabel k c) :
    tail_res k (.ok c) := .ok h

omit TRANSF in
private theorem tail_res_error {k : Asm.code} {msg : Errmsg} :
    tail_res k (.error msg) := .error msg

omit TRANSF in
private theorem tail_res_of_success {k : Asm.code} {r : Res Asm.code}
    (h : ∀ c, r = .ok c → tail_nolabel k c) : tail_res k r := by
  cases r with
  | error msg => exact .error msg
  | ok c => exact .ok (h c rfl)

omit TRANSF in
private theorem tail_res_sound {k c : Asm.code} {r : Res Asm.code}
    (hr : tail_res k r) (h : r = .ok c) : tail_nolabel k c := by
  cases hr with
  | ok htail =>
      cases h
      exact htail
  | error msg => cases h

omit TRANSF in
private theorem tail_res_assert {A : Type} [DecidableEq A] {a b : A}
    {k : Asm.code} {r : Res Asm.code} (hr : tail_res k r) :
    tail_res k (if a = b then r else Res.assertionFailed) := by
  by_cases h : a = b
  · simpa [h] using hr
  · simpa [h, Res.assertionFailed] using (tail_res_error (k := k)
      (msg := msg "Assertion failed"))

omit TRANSF in
private theorem tail_res_bind_one_instr {A : Type} {x : Res A}
    {mk : A → Asm.Instruction} {k : Asm.code}
    (hmk : ∀ a, nolabel (mk a)) :
    tail_res k (do let a ← x; return mk a :: k) := by
  apply tail_res_bind
  intro a
  exact tail_res_ok (tail_nolabel_cons (hmk a) (tail_nolabel_refl k))

omit TRANSF in
private theorem tail_res_bind_two_instr {A B : Type} {x : Res A}
    {y : A → Res B} {mk : A → B → Asm.Instruction} {k : Asm.code}
    (hmk : ∀ a b, nolabel (mk a b)) :
    tail_res k (do
      let a ← x
      let b ← y a
      return mk a b :: k) := by
  apply tail_res_bind
  intro a
  apply tail_res_bind
  intro b
  exact tail_res_ok (tail_nolabel_cons (hmk a b) (tail_nolabel_refl k))

omit TRANSF in
private theorem transl_op_tail_res_move (args : List mreg) (res : mreg)
    (k : Asm.code) : tail_res k (Asmgen.transl_op .Omove args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a rest =>
      cases rest with
      | nil =>
          apply tail_res_of_success
          intro c h
          exact mk_mov_label h
      | cons b rest => exact tail_res_error

omit TRANSF in
private theorem transl_op_tail_res_intconst (n : Int32) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Ointconst n) args res k) := by
  cases args with
  | cons a rest => exact tail_res_error
  | nil =>
      apply tail_res_bind
      intro r
      apply tail_res_ok
      exact tail_nolabel_cons (by split <;> trivial) (tail_nolabel_refl k)

omit TRANSF in
private theorem transl_op_tail_res_longconst (n : Int64) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Olongconst n) args res k) := by
  cases args with
  | cons a rest => exact tail_res_error
  | nil =>
      apply tail_res_bind
      intro r
      apply tail_res_ok
      exact tail_nolabel_cons (by split <;> trivial) (tail_nolabel_refl k)

omit TRANSF in
private theorem transl_op_tail_res_floatconst (n : Float) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Ofloatconst n) args res k) := by
  cases args with
  | cons a rest => exact tail_res_error
  | nil =>
      apply tail_res_bind
      intro r
      apply tail_res_ok
      exact tail_nolabel_cons (by split <;> trivial) (tail_nolabel_refl k)

omit TRANSF in
private theorem transl_op_tail_res_singleconst (n : Float32')
    (args : List mreg) (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Osingleconst n) args res k) := by
  cases args with
  | cons a rest => exact tail_res_error
  | nil =>
      apply tail_res_bind
      intro r
      apply tail_res_ok
      exact tail_nolabel_cons (by split <;> trivial) (tail_nolabel_refl k)

omit TRANSF in
private theorem transl_op_tail_res_indirectsymbol (id : Ident)
    (args : List mreg) (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Oindirectsymbol id) args res k) := by
  cases args with
  | cons a rest => exact tail_res_error
  | nil =>
      apply tail_res_bind
      intro r
      apply tail_res_ok
      exact tail_nolabel_cons True.intro (tail_nolabel_refl k)

omit TRANSF in
private theorem transl_op_tail_res_cast8signed (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Ocast8signed args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a rest =>
      cases rest with
      | cons b rest => exact tail_res_error
      | nil =>
          apply tail_res_bind
          intro r₁
          apply tail_res_bind
          intro r
          apply tail_res_of_success
          intro c h
          exact mk_intconv_label h (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_cast8unsigned (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Ocast8unsigned args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a rest =>
      cases rest with
      | cons b rest => exact tail_res_error
      | nil =>
          apply tail_res_bind
          intro r₁
          apply tail_res_bind
          intro r
          apply tail_res_of_success
          intro c h
          exact mk_intconv_label h (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_cast16signed (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Ocast16signed args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a rest =>
      cases rest with
      | cons b rest => exact tail_res_error
      | nil =>
          apply tail_res_bind
          intro r₁
          apply tail_res_bind
          intro r
          apply tail_res_ok
          exact tail_nolabel_cons True.intro (tail_nolabel_refl k)

omit TRANSF in
private theorem transl_op_tail_res_cast16unsigned (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Ocast16unsigned args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a rest =>
      cases rest with
      | cons b rest => exact tail_res_error
      | nil =>
          apply tail_res_bind
          intro r₁
          apply tail_res_bind
          intro r
          apply tail_res_ok
          exact tail_nolabel_cons True.intro (tail_nolabel_refl k)

omit TRANSF in
private theorem transl_op_tail_res_neg (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Oneg args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a rest =>
      cases rest with
      | cons b rest => exact tail_res_error
      | nil =>
          change tail_res k (if a = res then (do
            let r ← Asmgen.ireg_of res
            return .Pnegl r :: k) else Res.assertionFailed)
          by_cases heq : a = res
          · rw [if_pos heq]
            apply tail_res_bind
            intro r
            apply tail_res_ok
            exact tail_nolabel_cons True.intro (tail_nolabel_refl k)
          · rw [if_neg heq]
            exact tail_res_error

omit TRANSF in
private theorem transl_op_tail_res_sub (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Osub args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.ireg_of res
                let r₂ ← Asmgen.ireg_of a₂
                return .Psubl_rr r r₂ :: k) else Res.assertionFailed)
              apply tail_res_assert
              apply tail_res_bind_two_instr
              intro r r₂
              exact True.intro

omit TRANSF in
private theorem transl_op_tail_res_mul (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Omul args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.ireg_of res
                let r₂ ← Asmgen.ireg_of a₂
                return .Pimull_rr r r₂ :: k) else Res.assertionFailed)
              apply tail_res_assert
              apply tail_res_bind_two_instr
              intro r r₂
              exact True.intro

omit TRANSF in
private theorem transl_op_tail_res_mulimm (n : Int32) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Omulimm n) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Pimull_ri r n :: k) else Res.assertionFailed)
          apply tail_res_assert
          apply tail_res_bind_one_instr
          intro r
          exact True.intro

omit TRANSF in
private theorem transl_op_tail_res_mulhs (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Omulhs args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = .AX then
                (if res = .DX then (do
                  let r₂ ← Asmgen.ireg_of a₂
                  return .Pimull_r r₂ :: k) else Res.assertionFailed)
                else Res.assertionFailed)
              apply tail_res_assert
              apply tail_res_assert
              apply tail_res_bind_one_instr
              intro r₂
              exact True.intro

omit TRANSF in
private theorem transl_op_tail_res_mulhu (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Omulhu args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = .AX then
                (if res = .DX then (do
                  let r₂ ← Asmgen.ireg_of a₂
                  return .Pmull_r r₂ :: k) else Res.assertionFailed)
                else Res.assertionFailed)
              apply tail_res_assert
              apply tail_res_assert
              apply tail_res_bind_one_instr
              intro r₂
              exact True.intro

omit TRANSF in
private theorem transl_op_tail_res_div (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Odiv args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = .AX then
                (if a₂ = .CX then (if res = .AX then
                  .ok (.Pcltd :: .Pidivl .RCX :: k)
                else Res.assertionFailed) else Res.assertionFailed)
                else Res.assertionFailed)
              apply tail_res_assert
              apply tail_res_assert
              apply tail_res_assert
              apply tail_res_ok
              exact tail_nolabel_cons True.intro
                (tail_nolabel_cons True.intro (tail_nolabel_refl k))

omit TRANSF in
private theorem transl_op_tail_res_divu (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Odivu args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = .AX then
                (if a₂ = .CX then (if res = .AX then
                  .ok (.Pxorl_r .RDX :: .Pdivl .RCX :: k)
                else Res.assertionFailed) else Res.assertionFailed)
                else Res.assertionFailed)
              apply tail_res_assert
              apply tail_res_assert
              apply tail_res_assert
              apply tail_res_ok
              exact tail_nolabel_cons True.intro
                (tail_nolabel_cons True.intro (tail_nolabel_refl k))

omit TRANSF in
private theorem transl_op_tail_res_mod (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Omod args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = .AX then
                (if a₂ = .CX then (if res = .DX then
                  .ok (.Pcltd :: .Pidivl .RCX :: k)
                else Res.assertionFailed) else Res.assertionFailed)
                else Res.assertionFailed)
              apply tail_res_assert
              apply tail_res_assert
              apply tail_res_assert
              apply tail_res_ok
              exact tail_nolabel_cons True.intro
                (tail_nolabel_cons True.intro (tail_nolabel_refl k))

omit TRANSF in
private theorem transl_op_tail_res_modu (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Omodu args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = .AX then
                (if a₂ = .CX then (if res = .DX then
                  .ok (.Pxorl_r .RDX :: .Pdivl .RCX :: k)
                else Res.assertionFailed) else Res.assertionFailed)
                else Res.assertionFailed)
              apply tail_res_assert
              apply tail_res_assert
              apply tail_res_assert
              apply tail_res_ok
              exact tail_nolabel_cons True.intro
                (tail_nolabel_cons True.intro (tail_nolabel_refl k))

omit TRANSF in
private theorem transl_op_tail_res_and (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Oand args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.ireg_of res
                let r₂ ← Asmgen.ireg_of a₂
                return .Pandl_rr r r₂ :: k) else Res.assertionFailed)
              apply tail_res_assert
              exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_andimm (n : Int32) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Oandimm n) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Pandl_ri r n :: k) else Res.assertionFailed)
          apply tail_res_assert
          exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_or (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Oor args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.ireg_of res
                let r₂ ← Asmgen.ireg_of a₂
                return .Porl_rr r r₂ :: k) else Res.assertionFailed)
              apply tail_res_assert
              exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_orimm (n : Int32) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Oorimm n) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Porl_ri r n :: k) else Res.assertionFailed)
          apply tail_res_assert
          exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_xor (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Oxor args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.ireg_of res
                let r₂ ← Asmgen.ireg_of a₂
                return .Pxorl_rr r r₂ :: k) else Res.assertionFailed)
              apply tail_res_assert
              exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_xorimm (n : Int32) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Oxorimm n) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Pxorl_ri r n :: k) else Res.assertionFailed)
          apply tail_res_assert
          exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_not (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Onot args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Pnotl r :: k) else Res.assertionFailed)
          apply tail_res_assert
          exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_shl (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Oshl args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then
                (if a₂ = .CX then (do
                  let r ← Asmgen.ireg_of res
                  return .Psall_rcl r :: k) else Res.assertionFailed)
                else Res.assertionFailed)
              apply tail_res_assert
              apply tail_res_assert
              exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_shlimm (n : Int32) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Oshlimm n) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Psall_ri r n :: k) else Res.assertionFailed)
          apply tail_res_assert
          exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_shr (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Oshr args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then
                (if a₂ = .CX then (do
                  let r ← Asmgen.ireg_of res
                  return .Psarl_rcl r :: k) else Res.assertionFailed)
                else Res.assertionFailed)
              apply tail_res_assert
              apply tail_res_assert
              exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_shrimm (n : Int32) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Oshrimm n) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Psarl_ri r n :: k) else Res.assertionFailed)
          apply tail_res_assert
          exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_shrximm (n : Int32) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Oshrximm n) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = .AX then
            (if res = .AX then Asmgen.mk_shrximm n k
              else Res.assertionFailed) else Res.assertionFailed)
          apply tail_res_assert
          apply tail_res_assert
          apply tail_res_of_success
          intro c h
          exact mk_shrximm_label h

omit TRANSF in
private theorem transl_op_tail_res_shru (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Oshru args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then
                (if a₂ = .CX then (do
                  let r ← Asmgen.ireg_of res
                  return .Pshrl_rcl r :: k) else Res.assertionFailed)
                else Res.assertionFailed)
              apply tail_res_assert
              apply tail_res_assert
              exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_shruimm (n : Int32) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Oshruimm n) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Pshrl_ri r n :: k) else Res.assertionFailed)
          apply tail_res_assert
          exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_rorimm (n : Int32) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Ororimm n) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Prorl_ri r n :: k) else Res.assertionFailed)
          apply tail_res_assert
          exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_shldimm (n : Int32) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Oshldimm n) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.ireg_of res
                let r₂ ← Asmgen.ireg_of a₂
                return .Pshld_ri r r₂ n :: k) else Res.assertionFailed)
              apply tail_res_assert
              exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_lea (addr : Addressing)
    (args : List mreg) (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Olea addr) args res k) := by
  change tail_res k (do
    let am ← Asmgen.transl_addressing addr args
    let r ← Asmgen.ireg_of res
    return .Pleal r (Asmgen.normalize_addrmode_32 am) :: k)
  exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_makelong (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Omakelong args res k) := by
  exact tail_res_error

omit TRANSF in
private theorem transl_op_tail_res_lowlong (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Olowlong args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Pmovls_rr r :: k) else Res.assertionFailed)
          apply tail_res_assert
          exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_highlong (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Ohighlong args res k) := by
  exact tail_res_error

omit TRANSF in
private theorem transl_op_tail_res_cast32signed (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Ocast32signed args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (do
            let r₁ ← Asmgen.ireg_of a₁
            let r ← Asmgen.ireg_of res
            return .Pmovsl_rr r r₁ :: k)
          exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_cast32unsigned (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Ocast32unsigned args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (do
            let r₁ ← Asmgen.ireg_of a₁
            let r ← Asmgen.ireg_of res
            return .Pmovzl_rr r r₁ :: k)
          exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_negl (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Onegl args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Pnegq r :: k) else Res.assertionFailed)
          apply tail_res_assert
          exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_addlimm (n : Int64) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Oaddlimm n) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Paddq_ri r n :: k) else Res.assertionFailed)
          apply tail_res_assert
          exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_subl (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Osubl args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.ireg_of res
                let r₂ ← Asmgen.ireg_of a₂
                return .Psubq_rr r r₂ :: k) else Res.assertionFailed)
              apply tail_res_assert
              exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_mull (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Omull args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.ireg_of res
                let r₂ ← Asmgen.ireg_of a₂
                return .Pimulq_rr r r₂ :: k) else Res.assertionFailed)
              apply tail_res_assert
              exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_mullimm (n : Int64) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Omullimm n) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Pimulq_ri r n :: k) else Res.assertionFailed)
          apply tail_res_assert
          exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_mullhs (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Omullhs args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = .AX then
                (if res = .DX then (do
                  let r₂ ← Asmgen.ireg_of a₂
                  return .Pimulq_r r₂ :: k) else Res.assertionFailed)
                else Res.assertionFailed)
              apply tail_res_assert
              apply tail_res_assert
              exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_mullhu (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Omullhu args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = .AX then
                (if res = .DX then (do
                  let r₂ ← Asmgen.ireg_of a₂
                  return .Pmulq_r r₂ :: k) else Res.assertionFailed)
                else Res.assertionFailed)
              apply tail_res_assert
              apply tail_res_assert
              exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_divl (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Odivl args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = .AX then
                (if a₂ = .CX then (if res = .AX then
                  .ok (.Pcqto :: .Pidivq .RCX :: k)
                else Res.assertionFailed) else Res.assertionFailed)
                else Res.assertionFailed)
              apply tail_res_assert
              apply tail_res_assert
              apply tail_res_assert
              apply tail_res_ok
              exact tail_nolabel_cons True.intro
                (tail_nolabel_cons True.intro (tail_nolabel_refl k))

omit TRANSF in
private theorem transl_op_tail_res_divlu (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Odivlu args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = .AX then
                (if a₂ = .CX then (if res = .AX then
                  .ok (.Pxorq_r .RDX :: .Pdivq .RCX :: k)
                else Res.assertionFailed) else Res.assertionFailed)
                else Res.assertionFailed)
              apply tail_res_assert
              apply tail_res_assert
              apply tail_res_assert
              apply tail_res_ok
              exact tail_nolabel_cons True.intro
                (tail_nolabel_cons True.intro (tail_nolabel_refl k))

omit TRANSF in
private theorem transl_op_tail_res_modl (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Omodl args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = .AX then
                (if a₂ = .CX then (if res = .DX then
                  .ok (.Pcqto :: .Pidivq .RCX :: k)
                else Res.assertionFailed) else Res.assertionFailed)
                else Res.assertionFailed)
              apply tail_res_assert
              apply tail_res_assert
              apply tail_res_assert
              apply tail_res_ok
              exact tail_nolabel_cons True.intro
                (tail_nolabel_cons True.intro (tail_nolabel_refl k))

omit TRANSF in
private theorem transl_op_tail_res_modlu (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Omodlu args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = .AX then
                (if a₂ = .CX then (if res = .DX then
                  .ok (.Pxorq_r .RDX :: .Pdivq .RCX :: k)
                else Res.assertionFailed) else Res.assertionFailed)
                else Res.assertionFailed)
              apply tail_res_assert
              apply tail_res_assert
              apply tail_res_assert
              apply tail_res_ok
              exact tail_nolabel_cons True.intro
                (tail_nolabel_cons True.intro (tail_nolabel_refl k))

omit TRANSF in
private theorem transl_op_tail_res_andl (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Oandl args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.ireg_of res
                let r₂ ← Asmgen.ireg_of a₂
                return .Pandq_rr r r₂ :: k) else Res.assertionFailed)
              apply tail_res_assert
              exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_andlimm (n : Int64) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Oandlimm n) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Pandq_ri r n :: k) else Res.assertionFailed)
          apply tail_res_assert
          exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_orl (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Oorl args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.ireg_of res
                let r₂ ← Asmgen.ireg_of a₂
                return .Porq_rr r r₂ :: k) else Res.assertionFailed)
              apply tail_res_assert
              exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_orlimm (n : Int64) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Oorlimm n) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Porq_ri r n :: k) else Res.assertionFailed)
          apply tail_res_assert
          exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_xorl (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Oxorl args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.ireg_of res
                let r₂ ← Asmgen.ireg_of a₂
                return .Pxorq_rr r r₂ :: k) else Res.assertionFailed)
              apply tail_res_assert
              exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_xorlimm (n : Int64) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Oxorlimm n) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Pxorq_ri r n :: k) else Res.assertionFailed)
          apply tail_res_assert
          exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_notl (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Onotl args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Pnotq r :: k) else Res.assertionFailed)
          apply tail_res_assert
          exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_shll (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Oshll args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then
                (if a₂ = .CX then (do
                  let r ← Asmgen.ireg_of res
                  return .Psalq_rcl r :: k) else Res.assertionFailed)
                else Res.assertionFailed)
              apply tail_res_assert
              apply tail_res_assert
              exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_shllimm (n : Int32) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Oshllimm n) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Psalq_ri r n :: k) else Res.assertionFailed)
          apply tail_res_assert
          exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_shrl (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Oshrl args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then
                (if a₂ = .CX then (do
                  let r ← Asmgen.ireg_of res
                  return .Psarq_rcl r :: k) else Res.assertionFailed)
                else Res.assertionFailed)
              apply tail_res_assert
              apply tail_res_assert
              exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_shrlimm (n : Int32) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Oshrlimm n) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Psarq_ri r n :: k) else Res.assertionFailed)
          apply tail_res_assert
          exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_shrxlimm (n : Int32) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Oshrxlimm n) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = .AX then
            (if res = .AX then Asmgen.mk_shrxlimm n k
              else Res.assertionFailed) else Res.assertionFailed)
          apply tail_res_assert
          apply tail_res_assert
          apply tail_res_of_success
          intro c h
          exact mk_shrxlimm_label h

omit TRANSF in
private theorem transl_op_tail_res_shrlu (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Oshrlu args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then
                (if a₂ = .CX then (do
                  let r ← Asmgen.ireg_of res
                  return .Pshrq_rcl r :: k) else Res.assertionFailed)
                else Res.assertionFailed)
              apply tail_res_assert
              apply tail_res_assert
              exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_shrluimm (n : Int32) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Oshrluimm n) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Pshrq_ri r n :: k) else Res.assertionFailed)
          apply tail_res_assert
          exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_rorlimm (n : Int32) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Ororlimm n) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | cons a₂ rest => exact tail_res_error
      | nil =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            return .Prorq_ri r n :: k) else Res.assertionFailed)
          apply tail_res_assert
          exact tail_res_bind_one_instr (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_leal (addr : Addressing)
    (args : List mreg) (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Oleal addr) args res k) := by
  change tail_res k (do
    let am ← Asmgen.transl_addressing addr args
    let r ← Asmgen.ireg_of res
    match Asmgen.normalize_addrmode_64 am with
    | (am', none) => return .Pleaq r am' :: k
    | (am', some delta) => return .Pleaq r am' :: .Paddq_ri r delta :: k)
  apply tail_res_bind
  intro am
  apply tail_res_bind
  intro r
  cases Asmgen.normalize_addrmode_64 am with
  | mk am' delta =>
      cases delta with
      | none =>
          exact tail_res_ok (tail_nolabel_cons True.intro
            (tail_nolabel_refl k))
      | some d =>
          exact tail_res_ok (tail_nolabel_cons True.intro
            (tail_nolabel_cons True.intro (tail_nolabel_refl k)))

omit TRANSF in
private theorem tail_res_float_unary {a res : mreg} {k : Asm.code}
    {mk : Asm.freg → Asm.Instruction} (hmk : ∀ r, nolabel (mk r)) :
    tail_res k (if a = res then (do
      let r ← Asmgen.freg_of res
      return mk r :: k) else Res.assertionFailed) := by
  apply tail_res_assert
  exact tail_res_bind_one_instr hmk

omit TRANSF in
private theorem tail_res_float_binary {a₁ a₂ res : mreg} {k : Asm.code}
    {mk : Asm.freg → Asm.freg → Asm.Instruction}
    (hmk : ∀ r r₂, nolabel (mk r r₂)) :
    tail_res k (if a₁ = res then (do
      let r ← Asmgen.freg_of res
      let r₂ ← Asmgen.freg_of a₂
      return mk r r₂ :: k) else Res.assertionFailed) := by
  apply tail_res_assert
  exact tail_res_bind_two_instr hmk

omit TRANSF in
private theorem transl_op_tail_res_negf (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Onegf args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a rest =>
      cases rest with
      | cons b rest => exact tail_res_error
      | nil =>
          change tail_res k (if a = res then (do
            let r ← Asmgen.freg_of res
            return .Pnegd r :: k) else Res.assertionFailed)
          exact tail_res_float_unary (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_absf (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Oabsf args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a rest =>
      cases rest with
      | cons b rest => exact tail_res_error
      | nil =>
          change tail_res k (if a = res then (do
            let r ← Asmgen.freg_of res
            return .Pabsd r :: k) else Res.assertionFailed)
          exact tail_res_float_unary (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_addf (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Oaddf args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.freg_of res
                let r₂ ← Asmgen.freg_of a₂
                return .Paddd_ff r r₂ :: k) else Res.assertionFailed)
              exact tail_res_float_binary (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_subf (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Osubf args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.freg_of res
                let r₂ ← Asmgen.freg_of a₂
                return .Psubd_ff r r₂ :: k) else Res.assertionFailed)
              exact tail_res_float_binary (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_mulf (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Omulf args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.freg_of res
                let r₂ ← Asmgen.freg_of a₂
                return .Pmuld_ff r r₂ :: k) else Res.assertionFailed)
              exact tail_res_float_binary (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_divf (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Odivf args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.freg_of res
                let r₂ ← Asmgen.freg_of a₂
                return .Pdivd_ff r r₂ :: k) else Res.assertionFailed)
              exact tail_res_float_binary (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_maxf (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Omaxf args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.freg_of res
                let r₂ ← Asmgen.freg_of a₂
                return .Pmaxsd r r₂ :: k) else Res.assertionFailed)
              exact tail_res_float_binary (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_minf (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Ominf args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.freg_of res
                let r₂ ← Asmgen.freg_of a₂
                return .Pminsd r r₂ :: k) else Res.assertionFailed)
              exact tail_res_float_binary (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_negfs (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Onegfs args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a rest =>
      cases rest with
      | cons b rest => exact tail_res_error
      | nil =>
          change tail_res k (if a = res then (do
            let r ← Asmgen.freg_of res
            return .Pnegs r :: k) else Res.assertionFailed)
          exact tail_res_float_unary (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_absfs (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Oabsfs args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a rest =>
      cases rest with
      | cons b rest => exact tail_res_error
      | nil =>
          change tail_res k (if a = res then (do
            let r ← Asmgen.freg_of res
            return .Pabss r :: k) else Res.assertionFailed)
          exact tail_res_float_unary (fun _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_addfs (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Oaddfs args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.freg_of res
                let r₂ ← Asmgen.freg_of a₂
                return .Padds_ff r r₂ :: k) else Res.assertionFailed)
              exact tail_res_float_binary (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_subfs (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Osubfs args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.freg_of res
                let r₂ ← Asmgen.freg_of a₂
                return .Psubs_ff r r₂ :: k) else Res.assertionFailed)
              exact tail_res_float_binary (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_mulfs (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Omulfs args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.freg_of res
                let r₂ ← Asmgen.freg_of a₂
                return .Pmuls_ff r r₂ :: k) else Res.assertionFailed)
              exact tail_res_float_binary (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_divfs (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Odivfs args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ rest =>
          cases rest with
          | cons a₃ rest => exact tail_res_error
          | nil =>
              change tail_res k (if a₁ = res then (do
                let r ← Asmgen.freg_of res
                let r₂ ← Asmgen.freg_of a₂
                return .Pdivs_ff r r₂ :: k) else Res.assertionFailed)
              exact tail_res_float_binary (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_singleoffloat (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Osingleoffloat args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a rest =>
      cases rest with
      | cons b rest => exact tail_res_error
      | nil =>
          change tail_res k (do
            let r ← Asmgen.freg_of res
            let r₁ ← Asmgen.freg_of a
            return .Pcvtsd2ss_ff r r₁ :: k)
          exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_floatofsingle (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Ofloatofsingle args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a rest =>
      cases rest with
      | cons b rest => exact tail_res_error
      | nil =>
          change tail_res k (do
            let r ← Asmgen.freg_of res
            let r₁ ← Asmgen.freg_of a
            return .Pcvtss2sd_ff r r₁ :: k)
          exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_intoffloat (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Ointoffloat args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a rest =>
      cases rest with
      | cons b rest => exact tail_res_error
      | nil =>
          change tail_res k (do
            let r ← Asmgen.ireg_of res
            let r₁ ← Asmgen.freg_of a
            return .Pcvttsd2si_rf r r₁ :: k)
          exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_floatofint (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Ofloatofint args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a rest =>
      cases rest with
      | cons b rest => exact tail_res_error
      | nil =>
          change tail_res k (do
            let r ← Asmgen.freg_of res
            let r₁ ← Asmgen.ireg_of a
            return .Pcvtsi2sd_fr r r₁ :: k)
          exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_intofsingle (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Ointofsingle args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a rest =>
      cases rest with
      | cons b rest => exact tail_res_error
      | nil =>
          change tail_res k (do
            let r ← Asmgen.ireg_of res
            let r₁ ← Asmgen.freg_of a
            return .Pcvttss2si_rf r r₁ :: k)
          exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_singleofint (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Osingleofint args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a rest =>
      cases rest with
      | cons b rest => exact tail_res_error
      | nil =>
          change tail_res k (do
            let r ← Asmgen.freg_of res
            let r₁ ← Asmgen.ireg_of a
            return .Pcvtsi2ss_fr r r₁ :: k)
          exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_longoffloat (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Olongoffloat args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a rest =>
      cases rest with
      | cons b rest => exact tail_res_error
      | nil =>
          change tail_res k (do
            let r ← Asmgen.ireg_of res
            let r₁ ← Asmgen.freg_of a
            return .Pcvttsd2sl_rf r r₁ :: k)
          exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_floatoflong (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Ofloatoflong args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a rest =>
      cases rest with
      | cons b rest => exact tail_res_error
      | nil =>
          change tail_res k (do
            let r ← Asmgen.freg_of res
            let r₁ ← Asmgen.ireg_of a
            return .Pcvtsl2sd_fr r r₁ :: k)
          exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_longofsingle (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Olongofsingle args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a rest =>
      cases rest with
      | cons b rest => exact tail_res_error
      | nil =>
          change tail_res k (do
            let r ← Asmgen.ireg_of res
            let r₁ ← Asmgen.freg_of a
            return .Pcvttss2sl_rf r r₁ :: k)
          exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_singleoflong (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op .Osingleoflong args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a rest =>
      cases rest with
      | cons b rest => exact tail_res_error
      | nil =>
          change tail_res k (do
            let r ← Asmgen.freg_of res
            let r₁ ← Asmgen.ireg_of a
            return .Pcvtsl2ss_fr r r₁ :: k)
          exact tail_res_bind_two_instr (fun _ _ => True.intro)

omit TRANSF in
private theorem transl_op_tail_res_cmp (cond : Condition) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Ocmp cond) args res k) := by
  change tail_res k (do
    let r ← Asmgen.ireg_of res
    Asmgen.transl_cond cond args
      (Asmgen.mk_setcc (Asmgen.testcond_for_condition cond) r k))
  apply tail_res_bind
  intro r
  apply tail_res_of_success
  intro c h
  exact transl_cond_setcc_label h

omit TRANSF in
private theorem transl_op_tail_res_sel (cond : Condition) (ty : Typ)
    (args : List mreg) (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op (.Osel cond ty) args res k) := by
  cases args with
  | nil => exact tail_res_error
  | cons a₁ rest =>
      cases rest with
      | nil => exact tail_res_error
      | cons a₂ tail =>
          change tail_res k (if a₁ = res then (do
            let r ← Asmgen.ireg_of res
            let r₂ ← Asmgen.ireg_of a₂
            Asmgen.transl_sel cond tail r r₂ k) else Res.assertionFailed)
          apply tail_res_assert
          apply tail_res_bind
          intro r
          apply tail_res_bind
          intro r₂
          apply tail_res_of_success
          intro c h
          exact transl_sel_label h

omit TRANSF in
private theorem transl_op_tail_res (op : Operation) (args : List mreg)
    (res : mreg) (k : Asm.code) :
    tail_res k (Asmgen.transl_op op args res k) := by
  cases op with
  | Omove => exact transl_op_tail_res_move args res k
  | Ointconst n => exact transl_op_tail_res_intconst n args res k
  | Olongconst n => exact transl_op_tail_res_longconst n args res k
  | Ofloatconst n => exact transl_op_tail_res_floatconst n args res k
  | Osingleconst n => exact transl_op_tail_res_singleconst n args res k
  | Oindirectsymbol id => exact transl_op_tail_res_indirectsymbol id args res k
  | Ocast8signed => exact transl_op_tail_res_cast8signed args res k
  | Ocast8unsigned => exact transl_op_tail_res_cast8unsigned args res k
  | Ocast16signed => exact transl_op_tail_res_cast16signed args res k
  | Ocast16unsigned => exact transl_op_tail_res_cast16unsigned args res k
  | Oneg => exact transl_op_tail_res_neg args res k
  | Osub => exact transl_op_tail_res_sub args res k
  | Omul => exact transl_op_tail_res_mul args res k
  | Omulimm n => exact transl_op_tail_res_mulimm n args res k
  | Omulhs => exact transl_op_tail_res_mulhs args res k
  | Omulhu => exact transl_op_tail_res_mulhu args res k
  | Odiv => exact transl_op_tail_res_div args res k
  | Odivu => exact transl_op_tail_res_divu args res k
  | Omod => exact transl_op_tail_res_mod args res k
  | Omodu => exact transl_op_tail_res_modu args res k
  | Oand => exact transl_op_tail_res_and args res k
  | Oandimm n => exact transl_op_tail_res_andimm n args res k
  | Oor => exact transl_op_tail_res_or args res k
  | Oorimm n => exact transl_op_tail_res_orimm n args res k
  | Oxor => exact transl_op_tail_res_xor args res k
  | Oxorimm n => exact transl_op_tail_res_xorimm n args res k
  | Onot => exact transl_op_tail_res_not args res k
  | Oshl => exact transl_op_tail_res_shl args res k
  | Oshlimm n => exact transl_op_tail_res_shlimm n args res k
  | Oshr => exact transl_op_tail_res_shr args res k
  | Oshrimm n => exact transl_op_tail_res_shrimm n args res k
  | Oshrximm n => exact transl_op_tail_res_shrximm n args res k
  | Oshru => exact transl_op_tail_res_shru args res k
  | Oshruimm n => exact transl_op_tail_res_shruimm n args res k
  | Ororimm n => exact transl_op_tail_res_rorimm n args res k
  | Oshldimm n => exact transl_op_tail_res_shldimm n args res k
  | Olea addr => exact transl_op_tail_res_lea addr args res k
  | Omakelong => exact transl_op_tail_res_makelong args res k
  | Olowlong => exact transl_op_tail_res_lowlong args res k
  | Ohighlong => exact transl_op_tail_res_highlong args res k
  | Ocast32signed => exact transl_op_tail_res_cast32signed args res k
  | Ocast32unsigned => exact transl_op_tail_res_cast32unsigned args res k
  | Onegl => exact transl_op_tail_res_negl args res k
  | Oaddlimm n => exact transl_op_tail_res_addlimm n args res k
  | Osubl => exact transl_op_tail_res_subl args res k
  | Omull => exact transl_op_tail_res_mull args res k
  | Omullimm n => exact transl_op_tail_res_mullimm n args res k
  | Omullhs => exact transl_op_tail_res_mullhs args res k
  | Omullhu => exact transl_op_tail_res_mullhu args res k
  | Odivl => exact transl_op_tail_res_divl args res k
  | Odivlu => exact transl_op_tail_res_divlu args res k
  | Omodl => exact transl_op_tail_res_modl args res k
  | Omodlu => exact transl_op_tail_res_modlu args res k
  | Oandl => exact transl_op_tail_res_andl args res k
  | Oandlimm n => exact transl_op_tail_res_andlimm n args res k
  | Oorl => exact transl_op_tail_res_orl args res k
  | Oorlimm n => exact transl_op_tail_res_orlimm n args res k
  | Oxorl => exact transl_op_tail_res_xorl args res k
  | Oxorlimm n => exact transl_op_tail_res_xorlimm n args res k
  | Onotl => exact transl_op_tail_res_notl args res k
  | Oshll => exact transl_op_tail_res_shll args res k
  | Oshllimm n => exact transl_op_tail_res_shllimm n args res k
  | Oshrl => exact transl_op_tail_res_shrl args res k
  | Oshrlimm n => exact transl_op_tail_res_shrlimm n args res k
  | Oshrxlimm n => exact transl_op_tail_res_shrxlimm n args res k
  | Oshrlu => exact transl_op_tail_res_shrlu args res k
  | Oshrluimm n => exact transl_op_tail_res_shrluimm n args res k
  | Ororlimm n => exact transl_op_tail_res_rorlimm n args res k
  | Oleal addr => exact transl_op_tail_res_leal addr args res k
  | Onegf => exact transl_op_tail_res_negf args res k
  | Oabsf => exact transl_op_tail_res_absf args res k
  | Oaddf => exact transl_op_tail_res_addf args res k
  | Osubf => exact transl_op_tail_res_subf args res k
  | Omulf => exact transl_op_tail_res_mulf args res k
  | Odivf => exact transl_op_tail_res_divf args res k
  | Omaxf => exact transl_op_tail_res_maxf args res k
  | Ominf => exact transl_op_tail_res_minf args res k
  | Onegfs => exact transl_op_tail_res_negfs args res k
  | Oabsfs => exact transl_op_tail_res_absfs args res k
  | Oaddfs => exact transl_op_tail_res_addfs args res k
  | Osubfs => exact transl_op_tail_res_subfs args res k
  | Omulfs => exact transl_op_tail_res_mulfs args res k
  | Odivfs => exact transl_op_tail_res_divfs args res k
  | Osingleoffloat => exact transl_op_tail_res_singleoffloat args res k
  | Ofloatofsingle => exact transl_op_tail_res_floatofsingle args res k
  | Ointoffloat => exact transl_op_tail_res_intoffloat args res k
  | Ofloatofint => exact transl_op_tail_res_floatofint args res k
  | Ointofsingle => exact transl_op_tail_res_intofsingle args res k
  | Osingleofint => exact transl_op_tail_res_singleofint args res k
  | Olongoffloat => exact transl_op_tail_res_longoffloat args res k
  | Ofloatoflong => exact transl_op_tail_res_floatoflong args res k
  | Olongofsingle => exact transl_op_tail_res_longofsingle args res k
  | Osingleoflong => exact transl_op_tail_res_singleoflong args res k
  | Ocmp cond => exact transl_op_tail_res_cmp cond args res k
  | Osel cond ty => exact transl_op_tail_res_sel cond ty args res k

omit TRANSF in
/-- `Asmgenproof.transl_op_label`. -/
theorem transl_op_label {op : Operation} {args : List mreg} {r : mreg}
    {k c : Asm.code} (h : Asmgen.transl_op op args r k = .ok c) :
    tail_nolabel k c :=
  tail_res_sound (transl_op_tail_res op args r k) h

omit TRANSF in
/-- `Asmgenproof.code_tail_no_bigger`. -/
theorem code_tail_no_bigger {pos : Int} {c₁ c₂ : Asm.code}
    (h : code_tail pos c₁ c₂) : c₂.length ≤ c₁.length := by
  induction h with
  | code_tail_0 => exact Nat.le_refl _
  | code_tail_S pos i c₁ c₂ ht ih =>
      simp only [List.length_cons]
      exact Nat.le.step ih

omit TRANSF in
/-- `Asmgenproof.code_tail_unique`. -/
theorem code_tail_unique {fn c : Asm.code} {pos pos' : Int}
    (h : code_tail pos fn c) (h' : code_tail pos' fn c) : pos = pos' := by
  have hlen := code_tail_length h
  have hlen' := code_tail_length h'
  omega

omit TRANSF in
/-- `Asmgenproof.return_address_offset_correct`. -/
theorem return_address_offset_correct {genv : Mach.genv} {b fb : Block}
    {ofs ofs' : Ptrofs} {f : Mach.Function} {c : Mach.code}
    {tf : Asm.Function} {tc : Asm.code}
    (hat : transl_code_at_pc genv (.Vptr b ofs) fb f c false tf tc)
    (hra : return_address_offset f c ofs') : ofs' = ofs := by
  cases hat with
  | transl_code_at_pc_intro _ _ _ _ _ _ _ hfind hfun hcode htail =>
      have hu : POfs.unsigned ofs = POfs.unsigned ofs' :=
        code_tail_unique htail (hra tf tc hfun hcode)
      have hr := congrArg POfs.repr hu
      simpa [POfs.repr, POfs.unsigned, I64.repr_unsigned] using hr.symm

omit TRANSF in
/-- `Asmgenproof.label_pos_code_tail`. -/
theorem label_pos_code_tail {lbl : Asm.label} {c c' : Asm.code}
    {pos : Int} (h : find_label lbl c = some c') :
    ∃ pos', Asm.label_pos lbl pos c = some pos' ∧
      code_tail (pos' - pos) c c' ∧
      pos < pos' ∧ pos' ≤ pos + list_length_z c := by
  induction c generalizing pos with
  | nil => simp [find_label] at h
  | cons instr c ih =>
      simp only [find_label] at h
      cases hl : Asm.is_label lbl instr with
      | true =>
          simp only [hl, if_true, Option.some.injEq] at h
          subst c'
          refine ⟨pos + 1, ?_, ?_, ?_, ?_⟩
          · simp [Asm.label_pos, hl]
          · have ht : code_tail (0 + 1) (instr :: c) c :=
              .code_tail_S 0 instr c c (.code_tail_0 c)
            have heq : pos + 1 - pos = 0 + 1 := by omega
            rw [heq]
            exact ht
          · omega
          · rw [list_length_z_cons]
            have hc : 0 ≤ list_length_z c := by simp [list_length_z]
            omega
      | false =>
          simp only [hl, Bool.false_eq_true, if_false] at h
          obtain ⟨pos', hpos, htail, hlo, hhi⟩ := ih h (pos := pos + 1)
          refine ⟨pos', ?_, ?_, ?_, ?_⟩
          · simp [Asm.label_pos, hl, hpos]
          · have ht : code_tail ((pos' - (pos + 1)) + 1)
                (instr :: c) c' := .code_tail_S _ instr c c' htail
            have heq : pos' - pos = (pos' - (pos + 1)) + 1 := by omega
            rw [heq]
            exact ht
          · omega
          · rw [list_length_z_cons]
            omega

omit TRANSF in
/-- `Asmgenproof.transl_load_label`. -/
theorem transl_load_label {chunk : MemoryChunk} {addr : Addressing}
    {args : List mreg} {dest : mreg} {k c : Asm.code}
    (h : Asmgen.transl_load chunk addr args dest k = .ok c) :
    tail_nolabel k c := by
  cases chunk <;> simp only [Asmgen.transl_load] at h
  case Mbool | Many32 | Many64 =>
    obtain ⟨am, ham, hbad⟩ := Res.bind_inversion h
    simp at hbad
  all_goals
    apply res_bind_two_label (h := h)
    intro am r
    exact True.intro

omit TRANSF in
/-- `Asmgenproof.transl_store_label`. -/
theorem transl_store_label {chunk : MemoryChunk} {addr : Addressing}
    {args : List mreg} {src : mreg} {k c : Asm.code}
    (h : Asmgen.transl_store chunk addr args src k = .ok c) :
    tail_nolabel k c := by
  cases chunk <;> simp only [Asmgen.transl_store] at h
  case Mbool | Mint8signed | Mint16signed | Many32 | Many64 =>
    obtain ⟨am, ham, hbad⟩ := Res.bind_inversion h
    simp at hbad
  case Mint8unsigned =>
    obtain ⟨am, ham, hrest⟩ := Res.bind_inversion h
    obtain ⟨r, hr, hstore⟩ := Res.bind_inversion hrest
    exact mk_storebyte_label hstore
  all_goals
    apply res_bind_two_label (h := h)
    intro am r
    exact True.intro

omit TRANSF in
/-- `Asmgenproof.transl_instr_label`. -/
theorem transl_instr_label {f : Mach.Function} {i : Mach.Instruction}
    {ep : Bool} {k c : Asm.code}
    (h : Asmgen.transl_instr f i ep k = .ok c) :
    match i with
    | .Mlabel lbl => c = .Plabel lbl :: k
    | _ => tail_nolabel k c := by
  cases i with
  | Mgetstack ofs ty dst =>
      exact loadind_label h
  | Msetstack src ofs ty =>
      exact storeind_label h
  | Mgetparam ofs ty dst =>
      simp only [Asmgen.transl_instr] at h
      cases ep with
      | true => exact loadind_label h
      | false =>
          obtain ⟨k₁, hload₁, hload₂⟩ := Res.bind_inversion h
          exact tail_nolabel_trans (loadind_label hload₂)
            (loadind_label hload₁)
  | Mop op args res =>
      exact transl_op_label h
  | Mload chunk addr args dst =>
      exact transl_load_label h
  | Mstore chunk addr args src =>
      exact transl_store_label h
  | Mcall sig ros =>
      cases ros with
      | inl reg =>
          apply res_bind_one_label (h := h)
          intro r
          exact True.intro
      | inr symb =>
          simp only [Asmgen.transl_instr, Res.ok.injEq] at h
          subst c
          exact tail_nolabel_cons True.intro (tail_nolabel_refl k)
  | Mtailcall sig ros =>
      cases ros with
      | inl reg =>
          simp only [Asmgen.transl_instr] at h
          obtain ⟨r, hr, hc⟩ := Res.bind_inversion h
          cases hc
          exact tail_nolabel_cons True.intro
            (tail_nolabel_cons True.intro (tail_nolabel_refl k))
      | inr symb =>
          simp only [Asmgen.transl_instr, Res.ok.injEq] at h
          subst c
          exact tail_nolabel_cons True.intro
            (tail_nolabel_cons True.intro (tail_nolabel_refl k))
  | Mbuiltin ef args res =>
      simp only [Asmgen.transl_instr, Res.ok.injEq] at h
      subst c
      exact tail_nolabel_cons True.intro (tail_nolabel_refl k)
  | Mlabel lbl =>
      simpa [Asmgen.transl_instr] using h.symm
  | Mgoto lbl =>
      simp only [Asmgen.transl_instr, Res.ok.injEq] at h
      subst c
      exact tail_nolabel_cons True.intro (tail_nolabel_refl k)
  | Mcond cond args lbl =>
      exact tail_nolabel_trans (transl_cond_label h)
        (mk_jcc_label (Asmgen.testcond_for_condition cond) lbl k)
  | Mjumptable arg table =>
      apply res_bind_one_label (h := h)
      intro r
      exact True.intro
  | Mreturn =>
      simp only [Asmgen.transl_instr, Res.ok.injEq] at h
      subst c
      exact tail_nolabel_cons True.intro
        (tail_nolabel_cons True.intro (tail_nolabel_refl k))

omit TRANSF in
private theorem transl_instr_is_tail {f : Mach.Function}
    {i : Mach.Instruction} {ep : Bool} {k c : Asm.code}
    (h : Asmgen.transl_instr f i ep k = .ok c) : k <:+ c := by
  have hi := transl_instr_label h
  cases i <;> simp only at hi
  all_goals first
    | exact tail_nolabel_is_tail hi
    | (subst c; exact List.suffix_cons _ _)

omit TRANSF in
/-- `Asmgenproof.return_address_exists`. -/
theorem return_address_exists {f : Mach.Function} {sg : Signature}
    {ros : Sum mreg Ident} {c : Mach.code}
    (htail : (.Mcall sg ros :: c) <:+ f.fn_code) :
    ∃ ra, return_address_offset f c ra :=
  return_address_exists_of_instr_suffix
    (fun _ _ _ _ _ h => transl_instr_is_tail h) htail

omit TRANSF in
/-- `Asmgenproof.transl_instr_label'`. -/
theorem transl_instr_label' (lbl : Mach.label) {f : Mach.Function}
    {i : Mach.Instruction} {ep : Bool} {k c : Asm.code}
    (h : Asmgen.transl_instr f i ep k = .ok c) :
    find_label lbl c =
      if Mach.is_label lbl i then some k else find_label lbl k := by
  have hi := transl_instr_label h
  cases i <;> simp only [Mach.is_label] at hi ⊢
  all_goals first
    | exact tail_nolabel_find_label hi
    | (subst c; simp [find_label, Asm.is_label])

omit TRANSF in
/-- `Asmgenproof.transl_code_label`. -/
theorem transl_code_label (lbl : Mach.label) {f : Mach.Function}
    {c : Mach.code} {ep : Bool} {tc : Asm.code}
    (h : Asmgen.transl_code f c ep = .ok tc) :
    match Mach.find_label lbl c with
    | none => find_label lbl tc = none
    | some c' => ∃ tc', find_label lbl tc = some tc' ∧
        Asmgen.transl_code f c' false = .ok tc' := by
  induction c generalizing ep tc with
  | nil =>
      simp [Asmgen.transl_code] at h
      subst tc
      rfl
  | cons i rest ih =>
      simp only [Asmgen.transl_code] at h
      obtain ⟨tcRest, hrest, hinstr⟩ := Res.bind_inversion h
      rw [transl_instr_label' lbl hinstr]
      simp only [Mach.find_label]
      cases hil : Mach.is_label lbl i with
      | true =>
          simp only [if_true]
          have hlabel := Mach.is_label_correct lbl i
          simp [hil] at hlabel
          subst i
          refine ⟨tcRest, rfl, ?_⟩
          simpa [Asmgen.it1_is_parent] using hrest
      | false =>
          simp only [Bool.false_eq_true, if_false]
          exact ih hrest

omit TRANSF in
/-- `Asmgenproof.transl_find_label`. -/
theorem transl_find_label (lbl : Mach.label) {f : Mach.Function}
    {tf : Asm.Function} (h : Asmgen.transf_function f = .ok tf) :
    match Mach.find_label lbl f.fn_code with
    | none => find_label lbl tf.fn_code = none
    | some c => ∃ tc, find_label lbl tf.fn_code = some tc ∧
        Asmgen.transl_code f c false = .ok tc := by
  simp only [Asmgen.transf_function] at h
  cases ht : Asmgen.transl_function f with
  | error msg => simp [ht] at h
  | ok tf' =>
      by_cases hover : POfs.max_unsigned < list_length_z tf'.fn_code
      · simp [ht, hover] at h
      · simp [ht, hover] at h
        cases h
        simp only [Asmgen.transl_function] at ht
        cases hc : Asmgen.transl_code' f f.fn_code true with
        | error msg => simp [hc] at ht
        | ok tc =>
            simp [hc] at ht
            cases ht
            have hcode : Asmgen.transl_code f f.fn_code true = .ok tc := by
              rw [← transl_code'_transl_code]
              exact hc
            simpa [find_label, Asm.is_label] using
              (transl_code_label lbl hcode)

omit TRANSF in
/-- `Asmgenproof.find_label_goto_label`. -/
theorem find_label_goto_label {f : Mach.Function} {tf : Asm.Function}
    {lbl : Mach.label} {rs : Asm.regset} {m : Mem} {c' : Mach.code}
    {b : Block} {ofs : Ptrofs}
    (hfind : Genv.find_funct_ptr (ge prog) b = some (.Internal f))
    (htrans : Asmgen.transf_function f = .ok tf)
    (hpc : rs .PC = .Vptr b ofs)
    (hlabel : Mach.find_label lbl f.fn_code = some c') :
    ∃ tc' rs',
      Asm.goto_label tf lbl rs m = .Next rs' m ∧
      transl_code_at_pc (ge prog) (rs' .PC) b f c' false tf tc' ∧
      ∀ r, r ≠ .PC → rs' r = rs r := by
  have htranslated := transl_find_label lbl htrans
  rw [hlabel] at htranslated
  obtain ⟨tc', hfindLabel, hcode⟩ := htranslated
  obtain ⟨pos, hpos, htail, hlo, hhi⟩ :=
    label_pos_code_tail (pos := 0) hfindLabel
  let rs' := Asm.Pregmap.set .PC (.Vptr b (POfs.repr pos)) rs
  refine ⟨tc', rs', ?_, ?_, ?_⟩
  · simp [Asm.goto_label, hpos, hpc, rs']
  · have hover := transf_function_no_overflow htrans
    have hmax : pos ≤ POfs.max_unsigned := by omega
    have hmax64 : pos ≤ I64.max_unsigned := by
      simpa [POfs.max_unsigned] using hmax
    have hu : POfs.unsigned (POfs.repr pos) = pos :=
      I64.unsigned_repr pos (by omega) hmax64
    have hpc' : rs' .PC = .Vptr b (POfs.repr pos) := by
      simp [rs']
    rw [hpc']
    exact .transl_code_at_pc_intro b (POfs.repr pos) f c' false tf tc'
      hfind htrans hcode (by
        rw [hu]
        simpa using htail)
  · intro r hr
    exact Asm.Pregmap.gso r .PC (.Vptr b (POfs.repr pos)) rs hr

/-! ## Execution of straight-line assembly code -/

section Straightline

omit TRANSF in
/-- `Asmgenproof0.exec_straight`. -/
inductive exec_straight (genv : Asm.genv) (fn : Asm.Function) :
    Asm.code → Asm.regset → Mem → Asm.code → Asm.regset → Mem → Prop where
  | exec_straight_one {i : Asm.Instruction} {c : Asm.code}
      {rs₁ rs₂ : Asm.regset} {m₁ m₂ : Mem}
      (hexec : Asm.exec_instr genv fn i rs₁ m₁ = .Next rs₂ m₂)
      (hpc : rs₂ .PC = Val.offset_ptr (rs₁ .PC) POfs.one) :
      exec_straight genv fn (i :: c) rs₁ m₁ c rs₂ m₂
  | exec_straight_step {i : Asm.Instruction} {c c' : Asm.code}
      {rs₁ rs₂ rs₃ : Asm.regset} {m₁ m₂ m₃ : Mem}
      (hexec : Asm.exec_instr genv fn i rs₁ m₁ = .Next rs₂ m₂)
      (hpc : rs₂ .PC = Val.offset_ptr (rs₁ .PC) POfs.one)
      (hrest : exec_straight genv fn c rs₂ m₂ c' rs₃ m₃) :
      exec_straight genv fn (i :: c) rs₁ m₁ c' rs₃ m₃

omit TRANSF in
/-- `Asmgenproof0.exec_straight_trans`. -/
theorem exec_straight_trans {genv : Asm.genv} {fn : Asm.Function}
    {c₁ c₂ c₃ : Asm.code} {rs₁ rs₂ rs₃ : Asm.regset}
    {m₁ m₂ m₃ : Mem}
    (h₁₂ : exec_straight genv fn c₁ rs₁ m₁ c₂ rs₂ m₂)
    (h₂₃ : exec_straight genv fn c₂ rs₂ m₂ c₃ rs₃ m₃) :
    exec_straight genv fn c₁ rs₁ m₁ c₃ rs₃ m₃ := by
  induction h₁₂ with
  | exec_straight_one hexec hpc =>
      exact .exec_straight_step hexec hpc h₂₃
  | exec_straight_step hexec hpc hrest ih =>
      exact .exec_straight_step hexec hpc (ih h₂₃)

omit TRANSF in
/-- `Asmgenproof0.exec_straight_two`. -/
theorem exec_straight_two {genv : Asm.genv} {fn : Asm.Function}
    {i₁ i₂ : Asm.Instruction} {c : Asm.code}
    {rs₁ rs₂ rs₃ : Asm.regset} {m₁ m₂ m₃ : Mem}
    (h₁ : Asm.exec_instr genv fn i₁ rs₁ m₁ = .Next rs₂ m₂)
    (h₂ : Asm.exec_instr genv fn i₂ rs₂ m₂ = .Next rs₃ m₃)
    (hpc₁ : rs₂ .PC = Val.offset_ptr (rs₁ .PC) POfs.one)
    (hpc₂ : rs₃ .PC = Val.offset_ptr (rs₂ .PC) POfs.one) :
    exec_straight genv fn (i₁ :: i₂ :: c) rs₁ m₁ c rs₃ m₃ :=
  .exec_straight_step h₁ hpc₁ (.exec_straight_one h₂ hpc₂)

omit TRANSF in
/-- `Asmgenproof0.exec_straight_three`. -/
theorem exec_straight_three {genv : Asm.genv} {fn : Asm.Function}
    {i₁ i₂ i₃ : Asm.Instruction} {c : Asm.code}
    {rs₁ rs₂ rs₃ rs₄ : Asm.regset} {m₁ m₂ m₃ m₄ : Mem}
    (h₁ : Asm.exec_instr genv fn i₁ rs₁ m₁ = .Next rs₂ m₂)
    (h₂ : Asm.exec_instr genv fn i₂ rs₂ m₂ = .Next rs₃ m₃)
    (h₃ : Asm.exec_instr genv fn i₃ rs₃ m₃ = .Next rs₄ m₄)
    (hpc₁ : rs₂ .PC = Val.offset_ptr (rs₁ .PC) POfs.one)
    (hpc₂ : rs₃ .PC = Val.offset_ptr (rs₂ .PC) POfs.one)
    (hpc₃ : rs₄ .PC = Val.offset_ptr (rs₃ .PC) POfs.one) :
    exec_straight genv fn (i₁ :: i₂ :: i₃ :: c) rs₁ m₁ c rs₄ m₄ :=
  .exec_straight_step h₁ hpc₁ (exec_straight_two h₂ h₃ hpc₂ hpc₃)

omit TRANSF in
/-- `Asmgenproof0.exec_straight_opt`. -/
inductive exec_straight_opt (genv : Asm.genv) (fn : Asm.Function) :
    Asm.code → Asm.regset → Mem → Asm.code → Asm.regset → Mem → Prop where
  | exec_straight_opt_refl (c : Asm.code) (rs : Asm.regset) (m : Mem) :
      exec_straight_opt genv fn c rs m c rs m
  | exec_straight_opt_intro {c₁ c₂ : Asm.code} {rs₁ rs₂ : Asm.regset}
      {m₁ m₂ : Mem} (h : exec_straight genv fn c₁ rs₁ m₁ c₂ rs₂ m₂) :
      exec_straight_opt genv fn c₁ rs₁ m₁ c₂ rs₂ m₂

omit TRANSF in
/-- `Asmgenproof0.exec_straight_opt_left`. -/
theorem exec_straight_opt_left {genv : Asm.genv} {fn : Asm.Function}
    {c₁ c₂ c₃ : Asm.code} {rs₁ rs₂ rs₃ : Asm.regset}
    {m₁ m₂ m₃ : Mem}
    (h₁₂ : exec_straight genv fn c₁ rs₁ m₁ c₂ rs₂ m₂)
    (h₂₃ : exec_straight_opt genv fn c₂ rs₂ m₂ c₃ rs₃ m₃) :
    exec_straight genv fn c₁ rs₁ m₁ c₃ rs₃ m₃ := by
  cases h₂₃ with
  | exec_straight_opt_refl => exact h₁₂
  | exec_straight_opt_intro h => exact exec_straight_trans h₁₂ h

omit TRANSF in
/-- `Asmgenproof0.exec_straight_opt_right`. -/
theorem exec_straight_opt_right {genv : Asm.genv} {fn : Asm.Function}
    {c₁ c₂ c₃ : Asm.code} {rs₁ rs₂ rs₃ : Asm.regset}
    {m₁ m₂ m₃ : Mem}
    (h₁₂ : exec_straight_opt genv fn c₁ rs₁ m₁ c₂ rs₂ m₂)
    (h₂₃ : exec_straight genv fn c₂ rs₂ m₂ c₃ rs₃ m₃) :
    exec_straight genv fn c₁ rs₁ m₁ c₃ rs₃ m₃ := by
  cases h₁₂ with
  | exec_straight_opt_refl => exact h₂₃
  | exec_straight_opt_intro h => exact exec_straight_trans h h₂₃

omit TRANSF in
/-- `Asmgenproof0.exec_straight_opt_step`. -/
theorem exec_straight_opt_step {genv : Asm.genv} {fn : Asm.Function}
    {i : Asm.Instruction} {c c' : Asm.code}
    {rs₁ rs₂ rs₃ : Asm.regset} {m₁ m₂ m₃ : Mem}
    (hexec : Asm.exec_instr genv fn i rs₁ m₁ = .Next rs₂ m₂)
    (hpc : rs₂ .PC = Val.offset_ptr (rs₁ .PC) POfs.one)
    (hrest : exec_straight_opt genv fn c rs₂ m₂ c' rs₃ m₃) :
    exec_straight genv fn (i :: c) rs₁ m₁ c' rs₃ m₃ := by
  cases hrest with
  | exec_straight_opt_refl => exact .exec_straight_one hexec hpc
  | exec_straight_opt_intro h => exact .exec_straight_step hexec hpc h

omit TRANSF in
/-- `Asmgenproof0.exec_straight_opt_step_opt`. -/
theorem exec_straight_opt_step_opt {genv : Asm.genv} {fn : Asm.Function}
    {i : Asm.Instruction} {c c' : Asm.code}
    {rs₁ rs₂ rs₃ : Asm.regset} {m₁ m₂ m₃ : Mem}
    (hexec : Asm.exec_instr genv fn i rs₁ m₁ = .Next rs₂ m₂)
    (hpc : rs₂ .PC = Val.offset_ptr (rs₁ .PC) POfs.one)
    (hrest : exec_straight_opt genv fn c rs₂ m₂ c' rs₃ m₃) :
    exec_straight_opt genv fn (i :: c) rs₁ m₁ c' rs₃ m₃ :=
  .exec_straight_opt_intro (exec_straight_opt_step hexec hpc hrest)

variable [ExternalCalls]

omit TRANSF in
/-- `Asmgenproof0.exec_straight_steps_1`. -/
theorem exec_straight_steps_1 {genv : Asm.genv} {fn : Asm.Function}
    {c c' : Asm.code} {rs rs' : Asm.regset} {m m' : Mem}
    (hstraight : exec_straight genv fn c rs m c' rs' m')
    (hlen : list_length_z fn.fn_code ≤ POfs.max_unsigned)
    {b : Block} {ofs : Ptrofs}
    (hpc : rs .PC = .Vptr b ofs)
    (hfind : Genv.find_funct_ptr genv b = some (.Internal fn))
    (htail : code_tail (POfs.unsigned ofs) fn.fn_code c) :
    Smallstep.Plus Asm.Step genv (.State rs m) E0 (.State rs' m') := by
  induction hstraight generalizing b ofs with
  | exec_straight_one hexec hnext =>
      apply Smallstep.plus_one Asm.Step
      exact .exec_step_internal b ofs fn _ _ _ _ _ hpc hfind
        (find_instr_tail htail) hexec
  | exec_straight_step hexec hnext hrest ih =>
      have hstep := Asm.Step.exec_step_internal (ge := genv)
        (b := b) (ofs := ofs) (f := fn) (hpc := hpc) (hfun := hfind)
        (hinstr := find_instr_tail htail) (hexec := hexec)
      have hplus := ih (b := b) (ofs := POfs.add ofs POfs.one)
        (by simpa [hpc, Val.offset_ptr] using hnext) hfind
        (code_tail_next_int hlen htail)
      exact Smallstep.plus_left' Asm.Step hstep hplus (by simp)

omit TRANSF [ExternalCalls] in
/-- `Asmgenproof0.exec_straight_steps_2`. -/
theorem exec_straight_steps_2 {genv : Asm.genv} {fn : Asm.Function}
    {c c' : Asm.code} {rs rs' : Asm.regset} {m m' : Mem}
    (hstraight : exec_straight genv fn c rs m c' rs' m')
    (hlen : list_length_z fn.fn_code ≤ POfs.max_unsigned)
    {b : Block} {ofs : Ptrofs}
    (hpc : rs .PC = .Vptr b ofs)
    (hfind : Genv.find_funct_ptr genv b = some (.Internal fn))
    (htail : code_tail (POfs.unsigned ofs) fn.fn_code c) :
    ∃ ofs', rs' .PC = .Vptr b ofs' ∧
      code_tail (POfs.unsigned ofs') fn.fn_code c' := by
  induction hstraight generalizing b ofs with
  | exec_straight_one hexec hnext =>
      refine ⟨POfs.add ofs POfs.one, ?_, code_tail_next_int hlen htail⟩
      simpa [hpc, Val.offset_ptr] using hnext
  | exec_straight_step hexec hnext hrest ih =>
      exact ih (b := b) (ofs := POfs.add ofs POfs.one)
        (by simpa [hpc, Val.offset_ptr] using hnext) hfind
        (code_tail_next_int hlen htail)

end Straightline

omit TRANSF in
/-- `Asmgenproof1.mk_mov_correct`. -/
theorem mk_mov_correct {genv : Asm.genv} {fn : Asm.Function}
    {rd src : Asm.preg} {k c : Asm.code} {rs₁ : Asm.regset} {m : Mem}
    (h : Asmgen.mk_mov rd src k = .ok c) :
    ∃ rs₂,
      exec_straight genv fn c rs₁ m k rs₂ m ∧
      rs₂ rd = rs₁ src ∧
      ∀ r, Asm.data_preg r = true → r ≠ rd → rs₂ r = rs₁ r := by
  cases rd with
  | PC => cases src <;> simp [Asmgen.mk_mov] at h
  | IR rd =>
      cases src with
      | IR src =>
          simp only [Asmgen.mk_mov, Res.ok.injEq] at h
          subst c
          refine ⟨Asm.nextinstr
            (Asm.Pregmap.set (.IR rd) (rs₁ (.IR src)) rs₁), ?_, ?_, ?_⟩
          · exact .exec_straight_one rfl rfl
          · rw [nextinstr_inv1 rfl]
            exact Asm.Pregmap.gss _ _ _
          · intro r hdata hne
            rw [nextinstr_inv1 hdata]
            exact Asm.Pregmap.gso r (.IR rd) (rs₁ (.IR src)) rs₁ hne
      | PC | FR _ | ST0 | CR _ | RA => simp [Asmgen.mk_mov] at h
  | FR rd =>
      cases src with
      | FR src =>
          simp only [Asmgen.mk_mov, Res.ok.injEq] at h
          subst c
          refine ⟨Asm.nextinstr
            (Asm.Pregmap.set (.FR rd) (rs₁ (.FR src)) rs₁), ?_, ?_, ?_⟩
          · exact .exec_straight_one rfl rfl
          · rw [nextinstr_inv1 rfl]
            exact Asm.Pregmap.gss _ _ _
          · intro r hdata hne
            rw [nextinstr_inv1 hdata]
            exact Asm.Pregmap.gso r (.FR rd) (rs₁ (.FR src)) rs₁ hne
      | PC | IR _ | ST0 | CR _ | RA => simp [Asmgen.mk_mov] at h
  | ST0 => cases src <;> simp [Asmgen.mk_mov] at h
  | CR bit => cases src <;> simp [Asmgen.mk_mov] at h
  | RA => cases src <;> simp [Asmgen.mk_mov] at h

omit TRANSF in
private theorem eval_addrmode_indexed (genv : Asm.genv) (base : Asm.ireg)
    (ofs : Ptrofs) (rs : Asm.regset)
    (hptr : match rs (.IR base) with
      | .Vptr _ _ => True
      | _ => False) :
    Asm.eval_addrmode genv
        (.Addrmode (some base) none (.inl (POfs.unsigned ofs))) rs =
      Val.offset_ptr (rs (.IR base)) ofs := by
  cases hbase : rs (.IR base) <;>
    simp_all [Asm.eval_addrmode, Asm.eval_addrmode64, Val.offset_ptr,
      Val.addl, Archi.ptr64, POfs.unsigned, I64.repr_unsigned]
  case Vptr => rw [I64.add_zero_l, POfs.of_int64_eq]

omit TRANSF in
private theorem exec_load_result {genv : Asm.genv} {fn : Asm.Function}
    {i : Asm.Instruction} {k : Asm.code} {rs : Asm.regset} {m : Mem}
    {dst : mreg} {v : Val}
    (hexec : Asm.exec_instr genv fn i rs m =
      .Next (Asm.nextinstr_nf
        (Asm.Pregmap.set (Asm.preg_of dst) v rs)) m) :
    ∃ rs',
      exec_straight genv fn (i :: k) rs m k rs' m ∧
      rs' (Asm.preg_of dst) = v ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of dst →
        rs' r = rs r := by
  let rs' := Asm.nextinstr_nf
    (Asm.Pregmap.set (Asm.preg_of dst) v rs)
  refine ⟨rs', .exec_straight_one hexec ?_, ?_, ?_⟩
  · exact nextinstr_nf_set_preg rs dst v
  · dsimp [rs']
    rw [nextinstr_nf_inv1 (preg_of_data dst)]
    exact Asm.Pregmap.gss _ _ _
  · intro r hdata hne
    dsimp [rs']
    rw [nextinstr_nf_inv1 hdata]
    exact Asm.Pregmap.gso r (Asm.preg_of dst) v rs hne

omit TRANSF in
private theorem exec_load_success {genv : Asm.genv} {chunk : MemoryChunk}
    {m : Mem} {addr : Asm.addrmode} {rs : Asm.regset} {rd : Asm.preg}
    {a v : Val} (heval : Asm.eval_addrmode genv addr rs = a)
    (hload : Mem.loadv chunk m a = some v) :
    Asm.exec_load genv chunk m addr rs rd =
      .Next (Asm.nextinstr_nf (Asm.Pregmap.set rd v rs)) m := by
  unfold Asm.exec_load
  rw [heval, hload]

omit TRANSF in
/-- `Asmgenproof1.loadind_correct`. -/
theorem loadind_correct {genv : Asm.genv} {fn : Asm.Function}
    {base : Asm.ireg} {ofs : Ptrofs} {ty : Typ} {dst : mreg}
    {k c : Asm.code} {rs : Asm.regset} {m : Mem} {v : Val}
    (htrans : Asmgen.loadind base ofs ty dst k = .ok c)
    (hload : Mem.loadv (chunk_of_type ty) m
      (Val.offset_ptr (rs (.IR base)) ofs) = some v) :
    ∃ rs',
      exec_straight genv fn c rs m k rs' m ∧
      rs' (Asm.preg_of dst) = v ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of dst →
        rs' r = rs r := by
  have hptr : match rs (.IR base) with
      | .Vptr _ _ => True
      | _ => False := by
    cases hbase : rs (.IR base) <;>
      simp_all [Val.offset_ptr, Mem.loadv]
  have heval := eval_addrmode_indexed genv base ofs rs hptr
  cases ty with
  | Tint =>
      cases hp : Asm.preg_of dst with
      | IR r =>
          simp only [Asmgen.loadind, hp, Res.ok.injEq] at htrans
          subst c
          rw [← hp]
          apply exec_load_result (dst := dst)
          rw [hp]
          change Asm.exec_load genv .Mint32 m _ rs (.IR r) = _
          exact exec_load_success heval (by simpa [chunk_of_type] using hload)
      | PC | FR _ | ST0 | CR _ | RA =>
          simp [Asmgen.loadind, hp] at htrans
  | Tfloat =>
      cases hp : Asm.preg_of dst with
      | FR r =>
          simp only [Asmgen.loadind, hp, Res.ok.injEq] at htrans
          subst c
          rw [← hp]
          apply exec_load_result (dst := dst)
          rw [hp]
          change Asm.exec_load genv .Mfloat64 m _ rs (.FR r) = _
          exact exec_load_success heval (by simpa [chunk_of_type] using hload)
      | ST0 =>
          simp only [Asmgen.loadind, hp, Res.ok.injEq] at htrans
          subst c
          rw [← hp]
          apply exec_load_result (dst := dst)
          rw [hp]
          change Asm.exec_load genv .Mfloat64 m _ rs .ST0 = _
          exact exec_load_success heval (by simpa [chunk_of_type] using hload)
      | PC | IR _ | CR _ | RA => simp [Asmgen.loadind, hp] at htrans
  | Tlong =>
      cases hp : Asm.preg_of dst with
      | IR r =>
          simp only [Asmgen.loadind, hp, Res.ok.injEq] at htrans
          subst c
          rw [← hp]
          apply exec_load_result (dst := dst)
          rw [hp]
          change Asm.exec_load genv .Mint64 m _ rs (.IR r) = _
          exact exec_load_success heval (by simpa [chunk_of_type] using hload)
      | PC | FR _ | ST0 | CR _ | RA =>
          simp [Asmgen.loadind, hp] at htrans
  | Tsingle =>
      cases hp : Asm.preg_of dst with
      | FR r =>
          simp only [Asmgen.loadind, hp, Res.ok.injEq] at htrans
          subst c
          rw [← hp]
          apply exec_load_result (dst := dst)
          rw [hp]
          change Asm.exec_load genv .Mfloat32 m _ rs (.FR r) = _
          exact exec_load_success heval (by simpa [chunk_of_type] using hload)
      | ST0 =>
          simp only [Asmgen.loadind, hp, Res.ok.injEq] at htrans
          subst c
          rw [← hp]
          apply exec_load_result (dst := dst)
          rw [hp]
          change Asm.exec_load genv .Mfloat32 m _ rs .ST0 = _
          exact exec_load_success heval (by simpa [chunk_of_type] using hload)
      | PC | IR _ | CR _ | RA => simp [Asmgen.loadind, hp] at htrans
  | Tany32 =>
      cases hp : Asm.preg_of dst <;>
        simp [Asmgen.loadind, hp, Archi.ptr64] at htrans
  | Tany64 =>
      cases hp : Asm.preg_of dst with
      | IR r =>
          simp only [Asmgen.loadind, hp, Archi.ptr64, if_true,
            Res.ok.injEq] at htrans
          subst c
          rw [← hp]
          apply exec_load_result (dst := dst)
          rw [hp]
          change Asm.exec_load genv .Many64 m _ rs (.IR r) = _
          exact exec_load_success heval (by simpa [chunk_of_type] using hload)
      | FR r =>
          simp only [Asmgen.loadind, hp, Res.ok.injEq] at htrans
          subst c
          rw [← hp]
          apply exec_load_result (dst := dst)
          rw [hp]
          change Asm.exec_load genv .Many64 m _ rs (.FR r) = _
          exact exec_load_success heval (by simpa [chunk_of_type] using hload)
      | PC | ST0 | CR _ | RA => simp [Asmgen.loadind, hp] at htrans

omit TRANSF in
private theorem transl_code_at_pc_inv {genv : Mach.genv} {pc : Val}
    {fb : Block} {f : Mach.Function} {c : Mach.code} {ep : Bool}
    {tf : Asm.Function} {tc : Asm.code}
    (hat : transl_code_at_pc genv pc fb f c ep tf tc) :
    ∃ ofs, pc = .Vptr fb ofs ∧
      Genv.find_funct_ptr genv fb = some (.Internal f) ∧
      Asmgen.transf_function f = .ok tf ∧
      Asmgen.transl_code f c ep = .ok tc ∧
      code_tail (POfs.unsigned ofs) tf.fn_code tc := by
  cases hat with
  | transl_code_at_pc_intro b ofs f c ep tf tc hfind hfun hcode htail =>
      exact ⟨ofs, rfl, hfind, hfun, hcode, htail⟩

section SemanticControl

variable [ExternalCalls]

/-- `Asmgenproof.exec_straight_exec`. -/
theorem exec_straight_exec {fb : Block} {f : Mach.Function}
    {c : Mach.code} {ep : Bool} {tf : Asm.Function} {tc c' : Asm.code}
    {rs rs' : Asm.regset} {m m' : Mem}
    (hat : transl_code_at_pc (ge prog) (rs .PC) fb f c ep tf tc)
    (hstraight : exec_straight (tge tprog) tf tc rs m c' rs' m') :
    Smallstep.Plus Asm.Step (tge tprog) (.State rs m) E0 (.State rs' m') := by
  obtain ⟨ofs, hpc, hfind, hfun, hcode, htail⟩ :=
    transl_code_at_pc_inv hat
  exact exec_straight_steps_1 hstraight
    (transf_function_no_overflow hfun) hpc
    (functions_transl prog tprog TRANSF hfind hfun) htail

omit [ExternalCalls] in
/-- `Asmgenproof.exec_straight_at`. -/
theorem exec_straight_at {fb : Block} {f : Mach.Function}
    {c c' : Mach.code} {ep ep' : Bool} {tf : Asm.Function}
    {tc tc' : Asm.code} {rs rs' : Asm.regset} {m m' : Mem}
    (hat : transl_code_at_pc (ge prog) (rs .PC) fb f c ep tf tc)
    (hcode' : Asmgen.transl_code f c' ep' = .ok tc')
    (hstraight : exec_straight (tge tprog) tf tc rs m tc' rs' m') :
    transl_code_at_pc (ge prog) (rs' .PC) fb f c' ep' tf tc' := by
  obtain ⟨ofs, hpc, hfind, hfun, hcode, htail⟩ :=
    transl_code_at_pc_inv hat
  obtain ⟨ofs', hpc', htail'⟩ := exec_straight_steps_2 hstraight
    (transf_function_no_overflow hfun) hpc
    (functions_transl prog tprog TRANSF hfind hfun) htail
  rw [hpc']
  exact .transl_code_at_pc_intro fb ofs' f c' ep' tf tc'
    hfind hfun hcode' htail'

end SemanticControl

/-! ## Mach stack and simulation invariants -/

omit TRANSF in
/-- `Asmgenproof0.match_stack`. -/
inductive match_stack (genv : Mach.genv) : List Mach.Stackframe → Prop where
  | match_stack_nil : match_stack genv []
  | match_stack_cons (fb : Block) (sp ra : Val) (c : Mach.code)
      (s : List Mach.Stackframe) (f : Mach.Function) (tf : Asm.Function)
      (tc : Asm.code)
      (hfind : Genv.find_funct_ptr genv fb = some (.Internal f))
      (hat : transl_code_at_pc genv ra fb f c false tf tc)
      (hsp : sp ≠ .Vundef)
      (hstack : match_stack genv s) :
      match_stack genv (.Stackframe fb sp ra c :: s)

omit TRANSF in
/-- `Asmgenproof0.parent_sp_def`. -/
theorem parent_sp_def {genv : Mach.genv} {s : List Mach.Stackframe}
    (h : match_stack genv s) : Mach.parent_sp s ≠ .Vundef := by
  cases h with
  | match_stack_nil => simp [Mach.parent_sp, Vnullptr, Archi.ptr64]
  | match_stack_cons fb sp ra c s f tf tc hfind hat hsp hstack =>
      simpa [Mach.parent_sp] using hsp

omit TRANSF in
/-- `Asmgenproof0.parent_ra_def`. -/
theorem parent_ra_def {genv : Mach.genv} {s : List Mach.Stackframe}
    (h : match_stack genv s) : Mach.parent_ra s ≠ .Vundef := by
  cases h with
  | match_stack_nil => simp [Mach.parent_ra, Vnullptr, Archi.ptr64]
  | match_stack_cons fb sp ra c s f tf tc hfind hat hsp hstack =>
      cases hat
      simp [Mach.parent_ra]

omit TRANSF in
/-- `Asmgenproof0.lessdef_parent_sp`. -/
theorem lessdef_parent_sp {genv : Mach.genv} {s : List Mach.Stackframe}
    {v : Val} (hstack : match_stack genv s)
    (h : Val.lessdef (Mach.parent_sp s) v) : v = Mach.parent_sp s := by
  generalize hx : Mach.parent_sp s = x at h ⊢
  cases h with
  | lessdef_refl => rfl
  | lessdef_undef => exact (parent_sp_def hstack hx).elim

omit TRANSF in
/-- `Asmgenproof0.lessdef_parent_ra`. -/
theorem lessdef_parent_ra {genv : Mach.genv} {s : List Mach.Stackframe}
    {v : Val} (hstack : match_stack genv s)
    (h : Val.lessdef (Mach.parent_ra s) v) : v = Mach.parent_ra s := by
  generalize hx : Mach.parent_ra s = x at h ⊢
  cases h with
  | lessdef_refl => rfl
  | lessdef_undef => exact (parent_ra_def hstack hx).elim

/-- `Asmgenproof.match_states`. -/
inductive match_states : Mach.State → Asm.State → Prop where
  | match_states_intro (s : List Mach.Stackframe) (fb : Block) (sp : Val)
      (c : Mach.code) (ep : Bool) (ms : Mach.regset) (m m' : Mem)
      (rs : Asm.regset) (f : Mach.Function) (tf : Asm.Function)
      (tc : Asm.code)
      (hstack : match_stack (ge prog) s)
      (hfind : Genv.find_funct_ptr (ge prog) fb = some (.Internal f))
      (hext : Mem.extends m m')
      (hat : transl_code_at_pc (ge prog) (rs .PC) fb f c ep tf tc)
      (hag : agree ms sp rs)
      (haxp : ep = true → rs (.IR .RAX) = Mach.parent_sp s) :
      match_states (.State s fb sp c ms m) (.State rs m')
  | match_states_call (s : List Mach.Stackframe) (fb : Block)
      (ms : Mach.regset) (m m' : Mem) (rs : Asm.regset)
      (hstack : match_stack (ge prog) s)
      (hext : Mem.extends m m')
      (hag : agree ms (Mach.parent_sp s) rs)
      (hatpc : rs .PC = .Vptr fb POfs.zero)
      (hatlr : rs .RA = Mach.parent_ra s) :
      match_states (.Callstate s fb ms m) (.State rs m')
  | match_states_return (s : List Mach.Stackframe) (ms : Mach.regset)
      (m m' : Mem) (rs : Asm.regset)
      (hstack : match_stack (ge prog) s)
      (hext : Mem.extends m m')
      (hag : agree ms (Mach.parent_sp s) rs)
      (hatpc : rs .PC = Mach.parent_ra s) :
      match_states (.Returnstate s ms m) (.State rs m')

/-- First straight-line simulation diagram in `Asmgenproof.v`. -/
theorem exec_straight_steps [ExternalCalls]
    {s : List Mach.Stackframe} {fb : Block} {f : Mach.Function}
    {rs₁ : Asm.regset} {i : Mach.Instruction} {c : Mach.code}
    {ep : Bool} {tf : Asm.Function} {tc : Asm.code}
    {m₁' m₂ m₂' : Mem} {sp : Val} {ms₂ : Mach.regset}
    (hstack : match_stack (ge prog) s)
    (hext : Mem.extends m₂ m₂')
    (hfind : Genv.find_funct_ptr (ge prog) fb = some (.Internal f))
    (hat : transl_code_at_pc (ge prog) (rs₁ .PC) fb f (i :: c) ep tf tc)
    (hinstr : ∀ {k cAsm}, Asmgen.transl_instr f i ep k = .ok cAsm →
      ∃ rs₂,
        exec_straight (tge tprog) tf cAsm rs₁ m₁' k rs₂ m₂' ∧
        agree ms₂ sp rs₂ ∧
        (Asmgen.it1_is_parent ep i = true →
          rs₂ (.IR .RAX) = Mach.parent_sp s)) :
    ∃ st', Smallstep.Plus Asm.Step (tge tprog) (.State rs₁ m₁') E0 st' ∧
      match_states prog (.State s fb sp c ms₂ m₂) st' := by
  obtain ⟨ofs, hpc, hfind', hfun, hcode, htail⟩ :=
    transl_code_at_pc_inv hat
  simp only [Asmgen.transl_code] at hcode
  obtain ⟨k, hrest, hi⟩ := Res.bind_inversion hcode
  obtain ⟨rs₂, hstraight, hag, haxp⟩ := hinstr hi
  refine ⟨.State rs₂ m₂', exec_straight_exec prog tprog TRANSF hat hstraight, ?_⟩
  exact .match_states_intro s fb sp c (Asmgen.it1_is_parent ep i) ms₂ m₂ m₂'
    rs₂ f tf k hstack hfind hext
    (exec_straight_at prog tprog TRANSF hat hrest hstraight) hag haxp

/-- Label-jump straight-line simulation diagram in `Asmgenproof.v`. -/
theorem exec_straight_steps_goto [ExternalCalls]
    {s : List Mach.Stackframe} {fb : Block} {f : Mach.Function}
    {rs₁ : Asm.regset} {i : Mach.Instruction} {c : Mach.code}
    {ep : Bool} {tf : Asm.Function} {tc : Asm.code}
    {m₁' m₂ m₂' : Mem} {sp : Val} {ms₂ : Mach.regset}
    {lbl : Mach.label} {c' : Mach.code}
    (hstack : match_stack (ge prog) s)
    (hext : Mem.extends m₂ m₂')
    (hfind : Genv.find_funct_ptr (ge prog) fb = some (.Internal f))
    (hlabel : Mach.find_label lbl f.fn_code = some c')
    (hat : transl_code_at_pc (ge prog) (rs₁ .PC) fb f (i :: c) ep tf tc)
    (_hparent : Asmgen.it1_is_parent ep i = false)
    (hinstr : ∀ {k cAsm}, Asmgen.transl_instr f i ep k = .ok cAsm →
      ∃ jmp k' rs₂,
        exec_straight (tge tprog) tf cAsm rs₁ m₁' (jmp :: k') rs₂ m₂' ∧
        agree ms₂ sp rs₂ ∧
        Asm.exec_instr (tge tprog) tf jmp rs₂ m₂' =
          Asm.goto_label tf lbl rs₂ m₂') :
    ∃ st', Smallstep.Plus Asm.Step (tge tprog) (.State rs₁ m₁') E0 st' ∧
      match_states prog (.State s fb sp c' ms₂ m₂) st' := by
  obtain ⟨ofs, hpc, hfind', hfun, hcode, htail⟩ :=
    transl_code_at_pc_inv hat
  simp only [Asmgen.transl_code] at hcode
  obtain ⟨k, hrest, hi⟩ := Res.bind_inversion hcode
  obtain ⟨jmp, k', rs₂, hstraight, hag, hjmp⟩ := hinstr hi
  have htfind := functions_transl prog tprog TRANSF hfind hfun
  obtain ⟨ofs₂, hpc₂, htail₂⟩ := exec_straight_steps_2 hstraight
    (transf_function_no_overflow hfun) hpc htfind htail
  obtain ⟨tc', rs₃, hgoto, hat', hother⟩ :=
    find_label_goto_label (prog := prog) hfind hfun hpc₂ hlabel
  have hplus := exec_straight_exec prog tprog TRANSF hat hstraight
  have hstep : Asm.Step (tge tprog) (.State rs₂ m₂') E0 (.State rs₃ m₂') :=
    .exec_step_internal fb ofs₂ tf jmp rs₂ m₂' rs₃ m₂' hpc₂ htfind
      (find_instr_tail htail₂) (hjmp.trans hgoto)
  refine ⟨.State rs₃ m₂',
    Smallstep.plus_right' Asm.Step hplus hstep (by simp), ?_⟩
  exact .match_states_intro s fb sp c' false ms₂ m₂ m₂' rs₃ f tf tc'
    hstack hfind hext hat'
    (agree_exten hag (by
      intro r hdata
      apply hother r
      intro hr
      subst r
      simp [Asm.data_preg] at hdata))
    (by simp)

omit TRANSF in
/-- `Asmgenproof.measure`. -/
def measure : Mach.State → Nat
  | .State _ _ _ _ _ _ => 0
  | .Callstate _ _ _ _ => 0
  | .Returnstate _ _ _ => 1

/-- `Asmgenproof.transf_initial_states`. -/
theorem transf_initial_states {st₁ : Mach.State}
    (hinit : Mach.InitialState prog st₁) :
    ∃ st₂, Asm.InitialState tprog st₂ ∧ match_states prog st₁ st₂ := by
  cases hinit with
  | initial_state_intro fb m₀ hmem hsymbol =>
      let rs : Asm.regset :=
        Asm.Pregmap.set (.IR .RSP) Vnullptr
          (Asm.Pregmap.set .RA Vnullptr
            (Asm.Pregmap.set .PC
              (Genv.symbol_address (tge tprog) tprog.prog_main POfs.zero)
              (Asm.Pregmap.init .Vundef)))
      refine ⟨.State rs m₀, ?_, ?_⟩
      · exact Asm.InitialState.initial_state_intro m₀
          (Genv.init_mem_transf_partial Asmgen.transf_fundef TRANSF hmem)
      · apply match_states.match_states_call [] fb (Mach.Regmap.init .Vundef)
          m₀ m₀ rs
        · exact .match_stack_nil
        · exact Mem.extends_refl m₀
        · constructor
          · simp [rs, Mach.parent_sp]
          · simp [Mach.parent_sp, Vnullptr, Archi.ptr64]
          · intro mr
            exact .lessdef_undef _
        · simp only [rs, Asm.Pregmap.set]
          unfold Genv.symbol_address
          rw [match_program_main TRANSF,
            symbols_preserved prog tprog TRANSF, hsymbol]
          simp
        · simp [rs, Mach.parent_ra, Asm.Pregmap.set]

omit TRANSF in
/-- `Asmgenproof.transf_final_states`. -/
theorem transf_final_states {st₁ : Mach.State} {st₂ : Asm.State}
    {r : Int32} (hmatch : match_states prog st₁ st₂)
    (hfinal : Mach.FinalState st₁ r) : Asm.FinalState st₂ r := by
  cases hfinal with
  | final_state_intro ms m mr retcode hloc hres =>
      cases hmatch with
      | match_states_return s ms m m' rs hstack hext hag hatpc =>
          have hmr : mr = .AX := by
            symm
            simpa [loc_result, loc_result_64, signature_main, proj_sig_res,
              proj_xtype, Archi.ptr64] using hloc
          subst mr
          apply Asm.FinalState.final_state_intro rs m' r
          · simpa [Mach.parent_ra] using hatpc
          · have hv := hag.agree_mregs .AX
            rw [hres] at hv
            change rs (Asm.preg_of (.AX : mreg)) = .Vint r
            exact lessdef_eq_of_ne_undef (v := (.Vint r)) (by simp) hv

end Preservation

end Asmgenproof
end LCC
