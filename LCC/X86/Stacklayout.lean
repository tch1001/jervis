/-
  LCC — Lean C Compiler
  Port of CompCert `x86/Stacklayout.v`.

  Machine- and ABI-dependent activation-record layout for x86.
-/
import LCC.Backend.Bounds
import LCC.Common.Separation

namespace LCC
namespace Stacklayout

open Bounds Separation

/-- Start of the outgoing-argument area.  Win64 reserves 32 bytes of
    shadow space; the selected ELF ABI reserves none. -/
def fe_ofs_arg : Int := if Archi.win64 then 32 else 0

/-- Construct the concrete x86 activation-record layout. -/
def make_env (b : bounds) : frame_env :=
  let w : Int := if Archi.ptr64 then 8 else 4
  let olink := align (fe_ofs_arg + 4 * b.bound_outgoing) w
  let ocs := olink + w
  let ol := align (size_callee_save_area b ocs) 8
  let ostkdata := align (ol + 4 * b.bound_local) 8
  let oretaddr := align (ostkdata + b.bound_stack_data) w
  let sz := oretaddr + w
  { fe_size := sz
    fe_ofs_link := olink
    fe_ofs_retaddr := oretaddr
    fe_ofs_local := ol
    fe_ofs_callee_save := ocs
    fe_stack_data := ostkdata
    fe_used_callee_save := b.used_callee_save }

/-! ### Range transformations used by frame separation -/

private theorem range_drop_left_imp {b : Block} {lo mid hi : Int}
    (hm : lo ≤ mid ∧ mid ≤ hi) :
    massert_imp (range b lo hi) (range b mid hi) := by
  constructor
  · intro m h
    exact ⟨Int.le_trans h.1 hm.1, h.2.1,
      fun i k p hmid hhi => h.2.2 i k p (Int.le_trans hm.1 hmid) hhi⟩
  · intro b' ofs h
    exact ⟨h.1, Int.le_trans hm.1 h.2.1, h.2.2⟩

private theorem range_drop_right_imp {b : Block} {lo mid hi : Int}
    (hm : lo ≤ mid ∧ mid ≤ hi) :
    massert_imp (range b lo hi) (range b lo mid) := by
  constructor
  · intro m h
    exact ⟨h.1, Int.le_trans hm.2 h.2.1,
      fun i k p hlo hmid => h.2.2 i k p hlo (Int.lt_of_lt_of_le hmid hm.2)⟩
  · intro b' ofs h
    exact ⟨h.1, h.2.1, Int.lt_of_lt_of_le h.2.2 hm.2⟩

private theorem range_split_imp {b : Block} {lo mid hi : Int}
    (hm : lo ≤ mid ∧ mid ≤ hi) :
    massert_imp (range b lo hi)
      (sepconj (range b lo mid) (range b mid hi)) := by
  constructor
  · intro m h
    refine ⟨⟨h.1, Int.le_trans hm.2 h.2.1,
        fun i k p hlo hmid => h.2.2 i k p hlo
          (Int.lt_of_lt_of_le hmid hm.2)⟩,
      ⟨Int.le_trans h.1 hm.1, h.2.1,
        fun i k p hmid hhi => h.2.2 i k p
          (Int.le_trans hm.1 hmid) hhi⟩, ?_⟩
    intro _ ofs hleft hright
    rcases hleft with ⟨_, _, hlt⟩
    rcases hright with ⟨_, hge, _⟩
    omega
  · intro b' ofs h
    rcases h with hleft | hright
    · exact ⟨hleft.1, hleft.2.1,
        Int.lt_of_lt_of_le hleft.2.2 hm.2⟩
    · exact ⟨hright.1, Int.le_trans hm.1 hright.2.1, hright.2.2⟩

private theorem range_split_gap_imp {b : Block} {lo mid hi al : Int}
    (hm : lo ≤ align mid al ∧ align mid al ≤ hi) (hal : 0 < al) :
    massert_imp (range b lo hi)
      (sepconj (range b lo mid) (range b (align mid al) hi)) := by
  have hmid : mid ≤ align mid al := align_le mid al hal
  constructor
  · intro m h
    refine ⟨⟨h.1, Int.le_trans (Int.le_trans hmid hm.2) h.2.1,
        fun i k p hlo hlt => h.2.2 i k p hlo
          (Int.lt_of_lt_of_le hlt (Int.le_trans hmid hm.2))⟩,
      ⟨Int.le_trans h.1 hm.1, h.2.1,
        fun i k p hlo hhi => h.2.2 i k p
          (Int.le_trans hm.1 hlo) hhi⟩, ?_⟩
    intro _ ofs hleft hright
    rcases hleft with ⟨_, _, hlt⟩
    rcases hright with ⟨_, hge, _⟩
    omega
  · intro b' ofs h
    rcases h with hleft | hright
    · exact ⟨hleft.1, hleft.2.1,
        Int.lt_of_lt_of_le hleft.2.2 (Int.le_trans hmid hm.2)⟩
    · exact ⟨hright.1, Int.le_trans hm.1 hright.2.1, hright.2.2⟩

/-! ## Separation of activation-record regions -/

theorem frame_env_separated (b : bounds) (sp : Block) (m : Mem)
    (P : Massert)
    (h : let fe := make_env b
      (sepconj (range sp 0 fe.fe_stack_data)
        (sepconj
          (range sp (fe.fe_stack_data + b.bound_stack_data) fe.fe_size)
          P)).m_pred m) :
    let fe := make_env b
    (sepconj
      (range sp fe.fe_ofs_local (fe.fe_ofs_local + 4 * b.bound_local))
      (sepconj
        (range sp fe_ofs_arg (fe_ofs_arg + 4 * b.bound_outgoing))
        (sepconj
          (range sp fe.fe_ofs_link
            (fe.fe_ofs_link + size_chunk Mptr))
          (sepconj
            (range sp fe.fe_ofs_retaddr
              (fe.fe_ofs_retaddr + size_chunk Mptr))
            (sepconj
              (range sp fe.fe_ofs_callee_save
                (size_callee_save_area b fe.fe_ofs_callee_save))
              P))))).m_pred m := by
  let w : Int := if Archi.ptr64 then 8 else 4
  let olink := align (fe_ofs_arg + 4 * b.bound_outgoing) w
  let ocs := olink + w
  let osave := size_callee_save_area b ocs
  let ol := align osave 8
  let ostkdata := align (ol + 4 * b.bound_local) 8
  let oretaddr := align (ostkdata + b.bound_stack_data) w
  change (sepconj (range sp 0 ostkdata)
    (sepconj (range sp (ostkdata + b.bound_stack_data) (oretaddr + w)) P)).m_pred m at h
  change (sepconj (range sp ol (ol + 4 * b.bound_local))
    (sepconj (range sp fe_ofs_arg (fe_ofs_arg + 4 * b.bound_outgoing))
      (sepconj (range sp olink (olink + size_chunk Mptr))
        (sepconj (range sp oretaddr (oretaddr + size_chunk Mptr))
          (sepconj (range sp ocs osave) P))))).m_pred m
  have hsize : size_chunk Mptr = w := by
    simp [size_chunk_Mptr, w]
  rw [hsize]
  have hw : 0 < w := by
    unfold w
    cases Archi.ptr64 <;> omega
  have harg : 0 ≤ fe_ofs_arg := by
    unfold fe_ofs_arg
    cases Archi.win64 <;> omega
  have hout : 0 ≤ 4 * b.bound_outgoing := by
    have := b.bound_outgoing_pos
    omega
  have hlink : fe_ofs_arg + 4 * b.bound_outgoing ≤ olink := by
    exact align_le _ _ hw
  have hsave : ocs ≤ osave := by
    exact size_callee_save_area_incr b ocs
  have hlocal : osave ≤ ol := by
    exact align_le _ 8 (by omega)
  have hdata : ol + 4 * b.bound_local ≤ ostkdata := by
    exact align_le _ 8 (by omega)
  have hret : ostkdata + b.bound_stack_data ≤ oretaddr := by
    exact align_le _ _ hw
  have hlocalpos := b.bound_local_pos
  have hdatapos := b.bound_stack_data_pos
  have harg_to_stack : fe_ofs_arg ≤ ostkdata := by omega
  have hlink_to_stack : olink ≤ ostkdata := by omega
  have hocs_to_stack : ocs ≤ ostkdata := by
    simp only [ocs]
    omega
  have hol_to_stack : ol ≤ ostkdata := by omega

  let tail : Massert :=
    sepconj (range sp (ostkdata + b.bound_stack_data) (oretaddr + w)) P

  have h₁ :
      (sepconj (range sp fe_ofs_arg ostkdata) tail).m_pred m :=
    m_pred_morph_imp
      (sepconj_morph_imp
        (range_drop_left_imp ⟨harg, harg_to_stack⟩)
        (massert_imp_refl tail)) h

  have h₂left :
      (sepconj
        (sepconj
          (range sp fe_ofs_arg (fe_ofs_arg + 4 * b.bound_outgoing))
          (range sp olink ostkdata)) tail).m_pred m := by
    apply m_pred_morph_imp
      (sepconj_morph_imp
        (range_split_gap_imp (al := w)
          (show fe_ofs_arg ≤
              align (fe_ofs_arg + 4 * b.bound_outgoing) w ∧
              align (fe_ofs_arg + 4 * b.bound_outgoing) w ≤ ostkdata by
            change fe_ofs_arg ≤ olink ∧ olink ≤ ostkdata
            omega) hw)
        (massert_imp_refl tail))
    exact h₁
  have h₂ :
      (sepconj
        (range sp fe_ofs_arg (fe_ofs_arg + 4 * b.bound_outgoing))
        (sepconj (range sp olink ostkdata) tail)).m_pred m :=
    m_pred_morph_imp
      (sep_assoc_imp₁
        (range sp fe_ofs_arg (fe_ofs_arg + 4 * b.bound_outgoing))
        (range sp olink ostkdata) tail) h₂left

  have h₃left :
      (sepconj
        (range sp fe_ofs_arg (fe_ofs_arg + 4 * b.bound_outgoing))
        (sepconj
          (sepconj (range sp olink ocs) (range sp ocs ostkdata))
          tail)).m_pred m := by
    apply m_pred_morph_imp
      (sepconj_morph_imp (massert_imp_refl _)
        (sepconj_morph_imp
          (range_split_imp (show olink ≤ ocs ∧ ocs ≤ ostkdata by
            simp only [ocs]
            constructor <;> omega))
          (massert_imp_refl tail)))
    exact h₂
  have h₃ :
      (sepconj
        (range sp fe_ofs_arg (fe_ofs_arg + 4 * b.bound_outgoing))
        (sepconj (range sp olink ocs)
          (sepconj (range sp ocs ostkdata) tail))).m_pred m :=
    m_pred_morph_imp
      (sepconj_morph_imp (massert_imp_refl _)
        (sep_assoc_imp₁ (range sp olink ocs) (range sp ocs ostkdata) tail))
      h₃left

  have h₄left :
      (sepconj
        (range sp fe_ofs_arg (fe_ofs_arg + 4 * b.bound_outgoing))
        (sepconj (range sp olink ocs)
          (sepconj
            (sepconj (range sp ocs osave) (range sp ol ostkdata))
            tail))).m_pred m := by
    apply m_pred_morph_imp
      (sepconj_morph_imp (massert_imp_refl _)
        (sepconj_morph_imp (massert_imp_refl _)
          (sepconj_morph_imp
            (range_split_gap_imp (al := 8)
              (show ocs ≤ align osave 8 ∧ align osave 8 ≤ ostkdata by
                change ocs ≤ ol ∧ ol ≤ ostkdata
                omega) (by omega))
            (massert_imp_refl tail))))
    exact h₃
  have h₄ :
      (sepconj
        (range sp fe_ofs_arg (fe_ofs_arg + 4 * b.bound_outgoing))
        (sepconj (range sp olink ocs)
          (sepconj (range sp ocs osave)
            (sepconj (range sp ol ostkdata) tail)))).m_pred m :=
    m_pred_morph_imp
      (sepconj_morph_imp (massert_imp_refl _)
        (sepconj_morph_imp (massert_imp_refl _)
          (sep_assoc_imp₁ (range sp ocs osave) (range sp ol ostkdata) tail)))
      h₄left

  have h₅ :
      (sepconj
        (range sp fe_ofs_arg (fe_ofs_arg + 4 * b.bound_outgoing))
        (sepconj (range sp olink ocs)
          (sepconj (range sp ocs osave)
            (sepconj (range sp ol (ol + 4 * b.bound_local)) tail)))).m_pred m := by
    apply m_pred_morph_imp
      (sepconj_morph_imp (massert_imp_refl _)
        (sepconj_morph_imp (massert_imp_refl _)
          (sepconj_morph_imp (massert_imp_refl _)
            (sepconj_morph_imp
              (range_drop_right_imp ⟨by omega, hdata⟩)
              (massert_imp_refl tail)))))
    exact h₄

  have hnat :
      (sepconj
        (range sp fe_ofs_arg (fe_ofs_arg + 4 * b.bound_outgoing))
        (sepconj (range sp olink ocs)
          (sepconj (range sp ocs osave)
            (sepconj (range sp ol (ol + 4 * b.bound_local))
              (sepconj (range sp oretaddr (oretaddr + w)) P))))).m_pred m := by
    apply m_pred_morph_imp
      (sepconj_morph_imp (massert_imp_refl _)
        (sepconj_morph_imp (massert_imp_refl _)
          (sepconj_morph_imp (massert_imp_refl _)
            (sepconj_morph_imp (massert_imp_refl _)
              (sepconj_morph_imp
                (range_drop_left_imp ⟨hret, by omega⟩)
                (massert_imp_refl P))))))
    exact h₅

  apply (m_pred_morph_eqv
    (sep_swap12
      (range sp ol (ol + 4 * b.bound_local))
      (range sp fe_ofs_arg (fe_ofs_arg + 4 * b.bound_outgoing))
      (sepconj (range sp olink (olink + w))
        (sepconj (range sp oretaddr (oretaddr + w))
          (sepconj (range sp ocs osave) P)))) m).2
  apply (m_pred_morph_eqv
    (sep_swap23
      (range sp fe_ofs_arg (fe_ofs_arg + 4 * b.bound_outgoing))
      (range sp ol (ol + 4 * b.bound_local))
      (range sp olink (olink + w))
      (sepconj (range sp oretaddr (oretaddr + w))
        (sepconj (range sp ocs osave) P))) m).2
  apply (m_pred_morph_eqv
    (sep_swap45
      (range sp fe_ofs_arg (fe_ofs_arg + 4 * b.bound_outgoing))
      (range sp olink (olink + w))
      (range sp ol (ol + 4 * b.bound_local))
      (range sp oretaddr (oretaddr + w))
      (range sp ocs osave) P) m).2
  apply (m_pred_morph_eqv
    (sep_swap34
      (range sp fe_ofs_arg (fe_ofs_arg + 4 * b.bound_outgoing))
      (range sp olink (olink + w))
      (range sp ol (ol + 4 * b.bound_local))
      (range sp ocs osave)
      (sepconj (range sp oretaddr (oretaddr + w)) P)) m).2
  exact hnat

/-! ## Numeric layout properties -/

theorem frame_env_range (b : bounds) :
    let fe := make_env b
    0 ≤ fe.fe_stack_data ∧
      fe.fe_stack_data + b.bound_stack_data ≤ fe.fe_size := by
  let w : Int := if Archi.ptr64 then 8 else 4
  let olink := align (fe_ofs_arg + 4 * b.bound_outgoing) w
  let ocs := olink + w
  let ol := align (size_callee_save_area b ocs) 8
  let ostkdata := align (ol + 4 * b.bound_local) 8
  let oretaddr := align (ostkdata + b.bound_stack_data) w
  change 0 ≤ ostkdata ∧
    ostkdata + b.bound_stack_data ≤ oretaddr + w
  have hw : 0 < w := by
    unfold w
    cases Archi.ptr64 <;> omega
  have harg : 0 ≤ fe_ofs_arg := by
    unfold fe_ofs_arg
    cases Archi.win64 <;> omega
  have hout : 0 ≤ 4 * b.bound_outgoing := by
    have := b.bound_outgoing_pos
    omega
  have hlink : fe_ofs_arg + 4 * b.bound_outgoing ≤ olink := by
    exact align_le _ _ hw
  have hocs : olink + w ≤ ocs := by simp [ocs]
  have hsave : ocs ≤ size_callee_save_area b ocs :=
    size_callee_save_area_incr b ocs
  have hlocal : size_callee_save_area b ocs ≤ ol := by
    exact align_le _ 8 (by omega)
  have hdata : ol + 4 * b.bound_local ≤ ostkdata := by
    exact align_le _ 8 (by omega)
  have hret : ostkdata + b.bound_stack_data ≤ oretaddr := by
    exact align_le _ _ hw
  have hlocalpos := b.bound_local_pos
  have hdatapos := b.bound_stack_data_pos
  constructor <;> omega

theorem frame_env_aligned (b : bounds) :
    let fe := make_env b
    (8 : Int) ∣ fe_ofs_arg ∧
    (8 : Int) ∣ fe.fe_ofs_local ∧
    (8 : Int) ∣ fe.fe_stack_data ∧
    align_chunk Mptr ∣ fe.fe_ofs_link ∧
    align_chunk Mptr ∣ fe.fe_ofs_retaddr := by
  let w : Int := if Archi.ptr64 then 8 else 4
  let olink := align (fe_ofs_arg + 4 * b.bound_outgoing) w
  let ocs := olink + w
  let ol := align (size_callee_save_area b ocs) 8
  let ostkdata := align (ol + 4 * b.bound_local) 8
  let oretaddr := align (ostkdata + b.bound_stack_data) w
  change (8 : Int) ∣ fe_ofs_arg ∧
    (8 : Int) ∣ ol ∧
    (8 : Int) ∣ ostkdata ∧
    align_chunk Mptr ∣ olink ∧
    align_chunk Mptr ∣ oretaddr
  have hw : 0 < w := by
    unfold w
    cases Archi.ptr64 <;> omega
  have halignptr : align_chunk Mptr = w := by
    simp [align_chunk_Mptr, w]
  have hargdiv : (8 : Int) ∣ fe_ofs_arg := by
    unfold fe_ofs_arg
    cases Archi.win64 <;> simp
  have hlocaldiv : (8 : Int) ∣ ol := align_divides _ 8 (by omega)
  have hstackdiv : (8 : Int) ∣ ostkdata := align_divides _ 8 (by omega)
  have hlinkdiv : align_chunk Mptr ∣ olink := by
    rw [halignptr]
    exact align_divides _ w hw
  have hretdiv : align_chunk Mptr ∣ oretaddr := by
    rw [halignptr]
    exact align_divides _ w hw
  exact ⟨hargdiv, hlocaldiv, hstackdiv, hlinkdiv, hretdiv⟩

end Stacklayout
end LCC
