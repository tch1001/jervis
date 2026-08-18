/-
  LCC — Lean C Compiler
  Port of CompCert `common/Separation.v`.

  Memory assertions pair a predicate with its footprint and carry the two
  invariants needed by CompCert's lightweight separation logic.
-/
import LCC.Common.Events

namespace LCC
namespace Separation

/-- `Separation.massert`. -/
structure Massert where
  m_pred : Mem → Prop
  m_footprint : Block → Int → Prop
  m_invar : ∀ m m', m_pred m → Mem.unchanged_on m_footprint m m' → m_pred m'
  m_valid : ∀ m b ofs, m_pred m → m_footprint b ofs → Mem.valid_block m b

/-- Compatibility spelling for CompCert's `Separation.massert`. -/
abbrev massert := Massert

/-- `Separation.massert_imp`. -/
def massert_imp (P Q : Massert) : Prop :=
  (∀ m, P.m_pred m → Q.m_pred m) ∧
    (∀ b ofs, Q.m_footprint b ofs → P.m_footprint b ofs)

/-- `Separation.massert_eqv`. -/
def massert_eqv (P Q : Massert) : Prop :=
  massert_imp P Q ∧ massert_imp Q P

/-- `Separation.massert_imp_refl`. -/
theorem massert_imp_refl (P : Massert) : massert_imp P P :=
  ⟨fun _ h => h, fun _ _ h => h⟩

/-- `Separation.massert_imp_trans`. -/
theorem massert_imp_trans {P Q R : Massert}
    (hpq : massert_imp P Q) (hqr : massert_imp Q R) :
    massert_imp P R :=
  ⟨fun m hp => hqr.1 m (hpq.1 m hp),
    fun b ofs hr => hpq.2 b ofs (hqr.2 b ofs hr)⟩

/-- `Separation.massert_eqv_refl`. -/
theorem massert_eqv_refl (P : Massert) : massert_eqv P P :=
  ⟨massert_imp_refl P, massert_imp_refl P⟩

/-- `Separation.massert_eqv_sym`. -/
theorem massert_eqv_sym {P Q : Massert} (h : massert_eqv P Q) :
    massert_eqv Q P := ⟨h.2, h.1⟩

/-- `Separation.massert_eqv_trans`. -/
theorem massert_eqv_trans {P Q R : Massert}
    (hpq : massert_eqv P Q) (hqr : massert_eqv Q R) :
    massert_eqv P R :=
  ⟨massert_imp_trans hpq.1 hqr.1, massert_imp_trans hqr.2 hpq.2⟩

/-- `Separation.m_pred_morph_1`. -/
theorem m_pred_morph_imp {P Q : Massert} (h : massert_imp P Q)
    {m : Mem} (hp : P.m_pred m) : Q.m_pred m := h.1 m hp

/-- `Separation.m_pred_morph_2`. -/
theorem m_pred_morph_eqv {P Q : Massert} (h : massert_eqv P Q)
    (m : Mem) : P.m_pred m ↔ Q.m_pred m :=
  ⟨h.1.1 m, h.2.1 m⟩

/-- `Separation.disjoint_footprint`. -/
def disjoint_footprint (P Q : Massert) : Prop :=
  ∀ b ofs, P.m_footprint b ofs → Q.m_footprint b ofs → False

/-- `Separation.sepconj`. -/
def sepconj (P Q : Massert) : Massert where
  m_pred m := P.m_pred m ∧ Q.m_pred m ∧ disjoint_footprint P Q
  m_footprint b ofs := P.m_footprint b ofs ∨ Q.m_footprint b ofs
  m_invar := by
    intro m m' h hunch
    refine ⟨P.m_invar m m' h.1 ?_, Q.m_invar m m' h.2.1 ?_, h.2.2⟩
    · exact Mem.unchanged_on_implies
        (fun b ofs => P.m_footprint b ofs ∨ Q.m_footprint b ofs)
        P.m_footprint m m' hunch (fun _ _ hp _ => Or.inl hp)
    · exact Mem.unchanged_on_implies
        (fun b ofs => P.m_footprint b ofs ∨ Q.m_footprint b ofs)
        Q.m_footprint m m' hunch (fun _ _ hq _ => Or.inr hq)
  m_valid := by
    intro m b ofs h hpq
    rcases hpq with hp | hq
    · exact P.m_valid m b ofs h.1 hp
    · exact Q.m_valid m b ofs h.2.1 hq

/-- `Separation.sepconj_morph_1`. -/
theorem sepconj_morph_imp {P₁ P₂ Q₁ Q₂ : Massert}
    (hp : massert_imp P₁ P₂) (hq : massert_imp Q₁ Q₂) :
    massert_imp (sepconj P₁ Q₁) (sepconj P₂ Q₂) := by
  constructor
  · intro m h
    refine ⟨hp.1 m h.1, hq.1 m h.2.1, ?_⟩
    intro b ofs hP hQ
    exact h.2.2 b ofs (hp.2 b ofs hP) (hq.2 b ofs hQ)
  · intro b ofs h
    exact h.elim (fun hp' => Or.inl (hp.2 b ofs hp'))
      (fun hq' => Or.inr (hq.2 b ofs hq'))

/-- `Separation.sepconj_morph_2`. -/
theorem sepconj_morph_eqv {P₁ P₂ Q₁ Q₂ : Massert}
    (hp : massert_eqv P₁ P₂) (hq : massert_eqv Q₁ Q₂) :
    massert_eqv (sepconj P₁ Q₁) (sepconj P₂ Q₂) :=
  ⟨sepconj_morph_imp hp.1 hq.1, sepconj_morph_imp hp.2 hq.2⟩

/-- `Separation.sep_imp`. -/
theorem sep_imp {P P' Q Q' : Massert} {m : Mem}
    (h : (sepconj P Q).m_pred m) (hp : massert_imp P P')
    (hq : massert_imp Q Q') : (sepconj P' Q').m_pred m :=
  (sepconj_morph_imp hp hq).1 m h

/-- `Separation.sep_comm_1`. -/
theorem sep_comm_imp (P Q : Massert) :
    massert_imp (sepconj P Q) (sepconj Q P) := by
  constructor
  · intro m h
    exact ⟨h.2.1, h.1, fun b ofs hq hp => h.2.2 b ofs hp hq⟩
  · intro _ _ h
    exact h.symm

/-- `Separation.sep_comm_1`. -/
theorem sep_comm_1 (P Q : Massert) :
    massert_imp (sepconj P Q) (sepconj Q P) :=
  sep_comm_imp P Q

/-- `Separation.sep_comm`. -/
theorem sep_comm (P Q : Massert) :
    massert_eqv (sepconj P Q) (sepconj Q P) :=
  ⟨sep_comm_imp P Q, sep_comm_imp Q P⟩

/-- `Separation.sep_assoc_1`. -/
theorem sep_assoc_imp₁ (P Q R : Massert) :
    massert_imp (sepconj (sepconj P Q) R) (sepconj P (sepconj Q R)) := by
  constructor
  · intro m h
    refine ⟨h.1.1, ⟨h.1.2.1, h.2.1, ?_⟩, ?_⟩
    · intro b ofs hq hr
      exact h.2.2 b ofs (Or.inr hq) hr
    · intro b ofs hp hqr
      rcases hqr with hq | hr
      · exact h.1.2.2 b ofs hp hq
      · exact h.2.2 b ofs (Or.inl hp) hr
  · intro b ofs h
    change P.m_footprint b ofs ∨
      (Q.m_footprint b ofs ∨ R.m_footprint b ofs) at h
    change (P.m_footprint b ofs ∨ Q.m_footprint b ofs) ∨
      R.m_footprint b ofs
    rcases h with hp | hqr
    · exact Or.inl (Or.inl hp)
    · exact hqr.elim (fun hq => Or.inl (Or.inr hq)) Or.inr

/-- `Separation.sep_assoc_2`. -/
theorem sep_assoc_imp₂ (P Q R : Massert) :
    massert_imp (sepconj P (sepconj Q R)) (sepconj (sepconj P Q) R) := by
  constructor
  · intro m h
    refine ⟨⟨h.1, h.2.1.1, ?_⟩, h.2.1.2.1, ?_⟩
    · intro b ofs hp hq
      exact h.2.2 b ofs hp (Or.inl hq)
    · intro b ofs hpq hr
      rcases hpq with hp | hq
      · exact h.2.2 b ofs hp (Or.inr hr)
      · exact h.2.1.2.2 b ofs hq hr
  · intro b ofs h
    change (P.m_footprint b ofs ∨ Q.m_footprint b ofs) ∨
      R.m_footprint b ofs at h
    change P.m_footprint b ofs ∨
      (Q.m_footprint b ofs ∨ R.m_footprint b ofs)
    rcases h with hpq | hr
    · exact hpq.elim Or.inl (fun hq => Or.inr (Or.inl hq))
    · exact Or.inr (Or.inr hr)

/-- `Separation.sep_assoc_1`. -/
theorem sep_assoc_1 (P Q R : Massert) :
    massert_imp (sepconj (sepconj P Q) R) (sepconj P (sepconj Q R)) :=
  sep_assoc_imp₁ P Q R

/-- `Separation.sep_assoc_2`. -/
theorem sep_assoc_2 (P Q R : Massert) :
    massert_imp (sepconj P (sepconj Q R)) (sepconj (sepconj P Q) R) :=
  sep_assoc_imp₂ P Q R

/-- `Separation.sep_assoc`. -/
theorem sep_assoc (P Q R : Massert) :
    massert_eqv (sepconj (sepconj P Q) R) (sepconj P (sepconj Q R)) :=
  ⟨sep_assoc_imp₁ P Q R, sep_assoc_imp₂ P Q R⟩

/-- `Separation.sep_swap`: exchange the first two assertions of a
    right-associated separating conjunction. -/
theorem sep_swap (P Q R : Massert) :
    massert_eqv (sepconj P (sepconj Q R)) (sepconj Q (sepconj P R)) :=
  massert_eqv_trans (massert_eqv_sym (sep_assoc P Q R))
    (massert_eqv_trans
      (sepconj_morph_eqv (sep_comm P Q) (massert_eqv_refl R))
      (sep_assoc Q P R))

/-- `Separation.sep_swap12`. -/
theorem sep_swap12 (P Q R : Massert) :
    massert_eqv (sepconj P (sepconj Q R)) (sepconj Q (sepconj P R)) :=
  sep_swap P Q R

/-- `Separation.sep_swap23`. -/
theorem sep_swap23 (P Q R S : Massert) :
    massert_eqv (sepconj P (sepconj Q (sepconj R S)))
      (sepconj P (sepconj R (sepconj Q S))) :=
  sepconj_morph_eqv (massert_eqv_refl P) (sep_swap Q R S)

/-- `Separation.sep_swap34`. -/
theorem sep_swap34 (P Q R S T : Massert) :
    massert_eqv (sepconj P (sepconj Q (sepconj R (sepconj S T))))
      (sepconj P (sepconj Q (sepconj S (sepconj R T)))) :=
  sepconj_morph_eqv (massert_eqv_refl P)
    (sepconj_morph_eqv (massert_eqv_refl Q) (sep_swap R S T))

/-- `Separation.sep_swap45`. -/
theorem sep_swap45 (P Q R S T U : Massert) :
    massert_eqv
      (sepconj P (sepconj Q (sepconj R (sepconj S (sepconj T U)))))
      (sepconj P (sepconj Q (sepconj R (sepconj T (sepconj S U))))) :=
  sepconj_morph_eqv (massert_eqv_refl P)
    (sepconj_morph_eqv (massert_eqv_refl Q)
      (sepconj_morph_eqv (massert_eqv_refl R) (sep_swap S T U)))

/-- `Separation.sep_swap2`. -/
theorem sep_swap2 (P Q R : Massert) :
    massert_eqv (sepconj P (sepconj Q R)) (sepconj Q (sepconj P R)) :=
  sep_swap P Q R

/-- `Separation.sep_swap3`. -/
theorem sep_swap3 (P Q R S : Massert) :
    massert_eqv (sepconj P (sepconj Q (sepconj R S)))
      (sepconj R (sepconj Q (sepconj P S))) := by
  exact massert_eqv_trans (sep_swap23 P Q R S)
    (massert_eqv_trans (sep_swap P R (sepconj Q S))
      (sepconj_morph_eqv (massert_eqv_refl R) (sep_swap P Q S)))

/-- `Separation.sep_swap4`. -/
theorem sep_swap4 (P Q R S T : Massert) :
    massert_eqv (sepconj P (sepconj Q (sepconj R (sepconj S T))))
      (sepconj S (sepconj Q (sepconj R (sepconj P T)))) := by
  exact massert_eqv_trans (sep_swap P Q (sepconj R (sepconj S T)))
    (massert_eqv_trans
      (sepconj_morph_eqv (massert_eqv_refl Q) (sep_swap3 P R S T))
      (sep_swap Q S (sepconj R (sepconj P T))))

/-- `Separation.sep_swap5`. -/
theorem sep_swap5 (P Q R S T U : Massert) :
    massert_eqv
      (sepconj P (sepconj Q (sepconj R (sepconj S (sepconj T U)))))
      (sepconj T (sepconj Q (sepconj R (sepconj S (sepconj P U))))) := by
  exact massert_eqv_trans
    (sep_swap P Q (sepconj R (sepconj S (sepconj T U))))
    (massert_eqv_trans
      (sepconj_morph_eqv (massert_eqv_refl Q) (sep_swap4 P R S T U))
      (sep_swap Q T (sepconj R (sepconj S (sepconj P U)))))

/-- `Separation.sep_drop`. -/
theorem sep_drop {P Q : Massert} {m : Mem}
    (h : (sepconj P Q).m_pred m) : Q.m_pred m := h.2.1

/-- `Separation.sep_drop2`. -/
theorem sep_drop2 {P Q R : Massert} {m : Mem}
    (h : (sepconj P (sepconj Q R)).m_pred m) :
    (sepconj P R).m_pred m := by
  refine ⟨h.1, h.2.1.2.1, ?_⟩
  intro b ofs hp hr
  exact h.2.2 b ofs hp (Or.inr hr)

/-- `Separation.sep_proj1`. -/
theorem sep_proj1 {P Q : Massert} {m : Mem}
    (h : (sepconj P Q).m_pred m) : P.m_pred m := h.1

/-- `Separation.sep_proj2`. -/
theorem sep_proj2 {P Q : Massert} {m : Mem}
    (h : (sepconj P Q).m_pred m) : Q.m_pred m := h.2.1

/-- `Separation.sep_pick1`. -/
theorem sep_pick1 {P Q : Massert} {m : Mem}
    (h : (sepconj P Q).m_pred m) : P.m_pred m := sep_proj1 h

/-- `Separation.sep_pick2`. -/
theorem sep_pick2 {P Q R : Massert} {m : Mem}
    (h : (sepconj P (sepconj Q R)).m_pred m) : Q.m_pred m :=
  sep_proj1 (sep_proj2 h)

/-- `Separation.sep_pick3`. -/
theorem sep_pick3 {P Q R S : Massert} {m : Mem}
    (h : (sepconj P (sepconj Q (sepconj R S))).m_pred m) : R.m_pred m :=
  sep_pick2 (sep_proj2 h)

/-- `Separation.sep_pick4`. -/
theorem sep_pick4 {P Q R S T : Massert} {m : Mem}
    (h : (sepconj P (sepconj Q (sepconj R (sepconj S T)))).m_pred m) :
    S.m_pred m :=
  sep_pick3 (sep_proj2 h)

/-- `Separation.sep_pick5`. -/
theorem sep_pick5 {P Q R S T U : Massert} {m : Mem}
    (h :
      (sepconj P (sepconj Q (sepconj R (sepconj S (sepconj T U))))).m_pred m) :
    T.m_pred m :=
  sep_pick4 (sep_proj2 h)

/-- `Separation.sep_preserved`. -/
theorem sep_preserved {m m' : Mem} {P Q : Massert}
    (h : (sepconj P Q).m_pred m)
    (hp : P.m_pred m → P.m_pred m') (hq : Q.m_pred m → Q.m_pred m') :
    (sepconj P Q).m_pred m' := ⟨hp h.1, hq h.2.1, h.2.2⟩

/-- `Separation.pure`. -/
def pure (P : Prop) : Massert where
  m_pred _ := P
  m_footprint _ _ := False
  m_invar := by intros; assumption
  m_valid := by intros; contradiction

/-- `Separation.sep_pure`. -/
theorem sep_pure (P : Prop) (Q : Massert) (m : Mem) :
    (sepconj (pure P) Q).m_pred m ↔ P ∧ Q.m_pred m := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · intro h
    exact ⟨h.1, h.2, fun _ _ hf _ => hf.elim⟩

/-- `Separation.range`: a fully-permitted byte range with unspecified
    contents. -/
def range (b : Block) (lo hi : Int) : Massert where
  m_pred m := 0 ≤ lo ∧ hi ≤ I64.modulus ∧
    ∀ i k p, lo ≤ i → i < hi → Mem.perm m b i k p
  m_footprint b' ofs := b' = b ∧ lo ≤ ofs ∧ ofs < hi
  m_invar := by
    intro m m' h hunch
    refine ⟨h.1, h.2.1, ?_⟩
    intro i k p hlo hhi
    exact Mem.perm_unchanged_on hunch ⟨rfl, hlo, hhi⟩
      (h.2.2 i k p hlo hhi)
  m_valid := by
    intro m b' ofs h hfp
    rw [hfp.1]
    exact Mem.perm_valid_block m b ofs .Cur .Freeable
      (h.2.2 ofs .Cur .Freeable hfp.2.1 hfp.2.2)

/-- `Separation.alloc_rule`. -/
theorem alloc_rule {m m' : Mem} {lo hi : Int} {b : Block} {P : Massert}
    (ha : Mem.alloc m lo hi = (m', b)) (hlo : 0 ≤ lo)
    (hhi : hi ≤ I64.modulus) (hP : P.m_pred m) :
    (sepconj (range b lo hi) P).m_pred m' := by
  refine ⟨?_, P.m_invar m m' hP (Mem.alloc_unchanged_on P.m_footprint ha), ?_⟩
  · refine ⟨hlo, hhi, ?_⟩
    intro i k p hil hih
    exact Mem.perm_implies m' b i k .Freeable p
      (Mem.perm_alloc_2 m lo hi m' b ha i k ⟨hil, hih⟩)
      (.perm_F_any _)
  · intro b' ofs hrange hfoot
    rw [hrange.1] at hfoot
    exact Mem.fresh_block_alloc m lo hi m' b ha
      (P.m_valid m b ofs hP hfoot)

/-- `Separation.range_split`. -/
theorem range_split {b : Block} {lo mid hi : Int} {P : Massert} {m : Mem}
    (hm : lo ≤ mid ∧ mid ≤ hi)
    (h : (sepconj (range b lo hi) P).m_pred m) :
    (sepconj (sepconj (range b lo mid) (range b mid hi)) P).m_pred m := by
  refine ⟨⟨?_, ?_, ?_⟩, h.2.1, ?_⟩
  · exact ⟨h.1.1, Int.le_trans hm.2 h.1.2.1, fun i k p hil him =>
      h.1.2.2 i k p hil (by omega)⟩
  · exact ⟨Int.le_trans h.1.1 hm.1, h.1.2.1, fun i k p hmi hih =>
      h.1.2.2 i k p (by omega) hih⟩
  · intro _ ofs hleft hright
    rcases hleft with ⟨_, _, hlt⟩
    rcases hright with ⟨_, hge, _⟩
    omega
  · intro b' ofs hranges hp
    apply h.2.2 b' ofs
    · rcases hranges with hr | hr
      · exact ⟨hr.1, hr.2.1, Int.lt_of_lt_of_le hr.2.2 hm.2⟩
      · exact ⟨hr.1, Int.le_trans hm.1 hr.2.1, hr.2.2⟩
    · exact hp

/-- `Separation.range_drop_left`. -/
theorem range_drop_left {b : Block} {lo mid hi : Int} {P : Massert} {m : Mem}
    (hm : lo ≤ mid ∧ mid ≤ hi)
    (h : (sepconj (range b lo hi) P).m_pred m) :
    (sepconj (range b mid hi) P).m_pred m := by
  have hs := range_split hm h
  exact ⟨hs.1.2.1, hs.2.1, fun b' ofs hr hp => hs.2.2 b' ofs (Or.inr hr) hp⟩

/-- `Separation.range_drop_right`. -/
theorem range_drop_right {b : Block} {lo mid hi : Int} {P : Massert} {m : Mem}
    (hm : lo ≤ mid ∧ mid ≤ hi)
    (h : (sepconj (range b lo hi) P).m_pred m) :
    (sepconj (range b lo mid) P).m_pred m := by
  have hs := range_split hm h
  exact ⟨hs.1.1, hs.2.1, fun b' ofs hr hp => hs.2.2 b' ofs (Or.inl hr) hp⟩

/-- `Separation.range_split_2`: split a range around an alignment gap. -/
theorem range_split_2 {b : Block} {lo mid hi al : Int}
    {P : Massert} {m : Mem}
    (hm : lo ≤ align mid al ∧ align mid al ≤ hi) (hal : 0 < al)
    (h : (sepconj (range b lo hi) P).m_pred m) :
    (sepconj (range b lo mid) (sepconj (range b (align mid al) hi) P)).m_pred m := by
  have hmid : mid ≤ align mid al := align_le mid al hal
  refine ⟨?_, ⟨?_, h.2.1, ?_⟩, ?_⟩
  · exact ⟨h.1.1, Int.le_trans (Int.le_trans hmid hm.2) h.1.2.1,
      fun i k p hil him => h.1.2.2 i k p hil (by omega)⟩
  · exact ⟨Int.le_trans h.1.1 hm.1, h.1.2.1,
      fun i k p hai hih => h.1.2.2 i k p (by omega) hih⟩
  · intro b' ofs hr hp
    exact h.2.2 b' ofs
      ⟨hr.1, Int.le_trans hm.1 hr.2.1, hr.2.2⟩ hp
  · intro b' ofs hleft hright
    rcases hright with hright | hp
    · rcases hleft with ⟨_, _, hlt⟩
      rcases hright with ⟨_, hge, _⟩
      omega
    · exact h.2.2 b' ofs
        ⟨hleft.1, hleft.2.1, Int.lt_of_lt_of_le hleft.2.2
          (Int.le_trans hmid hm.2)⟩ hp

/-- `Separation.range_preserved`. -/
theorem range_preserved {m m' : Mem} {b : Block} {lo hi : Int}
    (h : (range b lo hi).m_pred m)
    (hp : ∀ i k p, lo ≤ i → i < hi →
      Mem.perm m b i k p → Mem.perm m' b i k p) :
    (range b lo hi).m_pred m' := by
  exact ⟨h.1, h.2.1,
    fun i k p hlo hhi => hp i k p hlo hhi (h.2.2 i k p hlo hhi)⟩

/-! ### Memory areas containing values -/

/-- `Separation.contains`: a fully-permitted memory area containing a value
    satisfying `spec`. -/
def contains (chunk : MemoryChunk) (b : Block) (ofs : Int)
    (spec : Val → Prop) : Massert where
  m_pred m :=
    0 ≤ ofs ∧ ofs + size_chunk chunk ≤ I64.modulus ∧
      Mem.valid_access m chunk b ofs .Freeable ∧
      ∃ v, Mem.load chunk m b ofs = some v ∧ spec v
  m_footprint b' ofs' :=
    b' = b ∧ ofs ≤ ofs' ∧ ofs' < ofs + size_chunk chunk
  m_invar := by
    intro m m' h hunch
    obtain ⟨hlo, hhi, hvalid, v, hload, hspec⟩ := h
    refine ⟨hlo, hhi, ?_, v, ?_, hspec⟩
    · exact ⟨fun i hi =>
        Mem.perm_unchanged_on hunch ⟨rfl, hi.1, hi.2⟩ (hvalid.1 i hi),
        hvalid.2⟩
    · exact Mem.load_unchanged_on hunch
        (fun i hil hih => ⟨rfl, hil, hih⟩) hload
  m_valid := by
    intro m b' ofs' h hfoot
    rw [hfoot.1]
    exact Mem.valid_access_valid_block m chunk b ofs
      (Mem.valid_access_freeable_any m chunk b ofs .Nonempty h.2.2.1)

/-- `Separation.contains_no_overflow`. -/
theorem contains_no_overflow {spec : Val → Prop} {m : Mem}
    {chunk : MemoryChunk} {b : Block} {ofs : Int}
    (h : (contains chunk b ofs spec).m_pred m) :
    0 ≤ ofs ∧ ofs ≤ POfs.max_unsigned := by
  refine ⟨h.1, ?_⟩
  have hsz := size_chunk_pos chunk
  have hbound := h.2.1
  simp only [POfs.max_unsigned, I64.max_unsigned, I64.modulus] at hbound ⊢
  omega

/-- `Separation.load_rule`. -/
theorem load_rule {spec : Val → Prop} {m : Mem}
    {chunk : MemoryChunk} {b : Block} {ofs : Int}
    (h : (contains chunk b ofs spec).m_pred m) :
    ∃ v, Mem.load chunk m b ofs = some v ∧ spec v :=
  h.2.2.2

/-- `Separation.loadv_rule`. -/
theorem loadv_rule {spec : Val → Prop} {m : Mem}
    {chunk : MemoryChunk} {b : Block} {ofs : Int}
    (h : (contains chunk b ofs spec).m_pred m) :
    ∃ v, Mem.loadv chunk m (.Vptr b (POfs.repr ofs)) = some v ∧ spec v := by
  obtain ⟨v, hload, hspec⟩ := load_rule h
  have hrange := contains_no_overflow h
  have heq : POfs.unsigned (POfs.repr ofs) = ofs :=
    I64.unsigned_repr ofs hrange.1 hrange.2
  refine ⟨v, ?_, hspec⟩
  change (if POfs.unsigned (POfs.repr ofs) + size_chunk chunk ≤ I64.modulus
    then Mem.load chunk m b (POfs.unsigned (POfs.repr ofs)) else none) = some v
  rw [heq, if_pos h.2.1]
  exact hload

/-- `Separation.store_rule`. -/
theorem store_rule {chunk : MemoryChunk} {m : Mem} {b : Block} {ofs : Int}
    {v : Val} {spec₁ spec : Val → Prop} {P : Massert}
    (h : (sepconj (contains chunk b ofs spec₁) P).m_pred m)
    (hspec : spec (Val.load_result chunk v)) :
    ∃ m', Mem.store chunk m b ofs v = some m' ∧
      (sepconj (contains chunk b ofs spec) P).m_pred m' := by
  obtain ⟨hcontains, hP, hdisj⟩ := h
  have hwritable : Mem.valid_access m chunk b ofs .Writable :=
    Mem.valid_access_freeable_any m chunk b ofs .Writable hcontains.2.2.1
  obtain ⟨m', hstore⟩ := Mem.valid_access_store m chunk b ofs v hwritable
  refine ⟨m', hstore, ?_, ?_, hdisj⟩
  · refine ⟨hcontains.1, hcontains.2.1, ?_, ?_⟩
    · exact Mem.store_valid_access_1 chunk m b ofs v m' hstore
        chunk b ofs .Freeable hcontains.2.2.1
    · exact ⟨Val.load_result chunk v,
        Mem.load_store_same chunk m b ofs v m' hstore, hspec⟩
  · apply P.m_invar m m' hP
    apply Mem.store_unchanged_on P.m_footprint hstore
    intro i hil hih hfoot
    exact hdisj b i ⟨rfl, hil, hih⟩ hfoot

/-- `Separation.storev_rule`. -/
theorem storev_rule {chunk : MemoryChunk} {m : Mem} {b : Block} {ofs : Int}
    {v : Val} {spec₁ spec : Val → Prop} {P : Massert}
    (h : (sepconj (contains chunk b ofs spec₁) P).m_pred m)
    (hspec : spec (Val.load_result chunk v)) :
    ∃ m', Mem.storev chunk m (.Vptr b (POfs.repr ofs)) v = some m' ∧
      (sepconj (contains chunk b ofs spec) P).m_pred m' := by
  obtain ⟨m', hstore, hout⟩ := store_rule h hspec
  have hrange := contains_no_overflow h.1
  have heq : POfs.unsigned (POfs.repr ofs) = ofs :=
    I64.unsigned_repr ofs hrange.1 hrange.2
  refine ⟨m', ?_, hout⟩
  change (if POfs.unsigned (POfs.repr ofs) + size_chunk chunk ≤ I64.modulus
    then Mem.store chunk m b (POfs.unsigned (POfs.repr ofs)) v else none) = some m'
  rw [heq, if_pos h.1.2.1]
  exact hstore

/-- `Separation.range_contains`. -/
theorem range_contains {chunk : MemoryChunk} {b : Block} {ofs : Int}
    {P : Massert} {m : Mem}
    (h : (sepconj (range b ofs (ofs + size_chunk chunk)) P).m_pred m)
    (halign : align_chunk chunk ∣ ofs) :
    (sepconj (contains chunk b ofs (fun _ => True)) P).m_pred m := by
  obtain ⟨hrange, hP, hdisj⟩ := h
  have hvalid : Mem.valid_access m chunk b ofs .Freeable :=
    ⟨fun i hi => hrange.2.2 i .Cur .Freeable hi.1 hi.2, halign⟩
  obtain ⟨v, hload⟩ := Mem.valid_access_load m chunk b ofs
    (Mem.valid_access_freeable_any m chunk b ofs .Readable hvalid)
  refine ⟨⟨hrange.1, hrange.2.1, hvalid, v, hload, trivial⟩,
    hP, ?_⟩
  intro b' ofs' hcontains hfoot
  exact hdisj b' ofs' hcontains hfoot

/-- `Separation.contains_imp`. -/
theorem contains_imp {spec₁ spec₂ : Val → Prop}
    {chunk : MemoryChunk} {b : Block} {ofs : Int}
    (himp : ∀ v, spec₁ v → spec₂ v) :
    massert_imp (contains chunk b ofs spec₁) (contains chunk b ofs spec₂) := by
  constructor
  · intro m h
    obtain ⟨hlo, hhi, hvalid, v, hload, hspec⟩ := h
    exact ⟨hlo, hhi, hvalid, v, hload, himp v hspec⟩
  · intro b' ofs' h
    exact h

/-- `Separation.hasvalue`. -/
def hasvalue (chunk : MemoryChunk) (b : Block) (ofs : Int) (v : Val) : Massert :=
  contains chunk b ofs (fun v' => v' = v)

/-- `Separation.store_rule'`. -/
theorem store_rule' {chunk : MemoryChunk} {m : Mem} {b : Block} {ofs : Int}
    {v : Val} {spec₁ : Val → Prop} {P : Massert}
    (h : (sepconj (contains chunk b ofs spec₁) P).m_pred m) :
    ∃ m', Mem.store chunk m b ofs v = some m' ∧
      (sepconj (hasvalue chunk b ofs (Val.load_result chunk v)) P).m_pred m' := by
  exact store_rule h rfl

/-- `Separation.storev_rule'`. -/
theorem storev_rule' {chunk : MemoryChunk} {m : Mem} {b : Block} {ofs : Int}
    {v : Val} {spec₁ : Val → Prop} {P : Massert}
    (h : (sepconj (contains chunk b ofs spec₁) P).m_pred m) :
    ∃ m', Mem.storev chunk m (.Vptr b (POfs.repr ofs)) v = some m' ∧
      (sepconj (hasvalue chunk b ofs (Val.load_result chunk v)) P).m_pred m' := by
  exact storev_rule h rfl

/-! ## Non-separating conjunction -/

/-- `Separation.mconj`: conjunction of assertions whose footprints are
    allowed to overlap. -/
def mconj (P Q : Massert) : Massert where
  m_pred m := P.m_pred m ∧ Q.m_pred m
  m_footprint b ofs := P.m_footprint b ofs ∨ Q.m_footprint b ofs
  m_invar := by
    intro m m' h hunch
    refine ⟨P.m_invar m m' h.1 ?_, Q.m_invar m m' h.2 ?_⟩
    · exact Mem.unchanged_on_implies
        (fun b ofs => P.m_footprint b ofs ∨ Q.m_footprint b ofs)
        P.m_footprint m m' hunch (fun _ _ hp _ => Or.inl hp)
    · exact Mem.unchanged_on_implies
        (fun b ofs => P.m_footprint b ofs ∨ Q.m_footprint b ofs)
        Q.m_footprint m m' hunch (fun _ _ hq _ => Or.inr hq)
  m_valid := by
    intro m b ofs h hpq
    rcases hpq with hp | hq
    · exact P.m_valid m b ofs h.1 hp
    · exact Q.m_valid m b ofs h.2 hq

/-- `Separation.mconj_intro`. -/
theorem mconj_intro {P Q R : Massert} {m : Mem}
    (hp : (sepconj P R).m_pred m) (hq : (sepconj Q R).m_pred m) :
    (sepconj (mconj P Q) R).m_pred m := by
  refine ⟨⟨hp.1, hq.1⟩, hp.2.1, ?_⟩
  intro b ofs hpq hr
  rcases hpq with hp' | hq'
  · exact hp.2.2 b ofs hp' hr
  · exact hq.2.2 b ofs hq' hr

/-- `Separation.mconj_proj1`. -/
theorem mconj_proj1 {P Q R : Massert} {m : Mem}
    (h : (sepconj (mconj P Q) R).m_pred m) :
    (sepconj P R).m_pred m := by
  refine ⟨h.1.1, h.2.1, ?_⟩
  intro b ofs hp hr
  exact h.2.2 b ofs (Or.inl hp) hr

/-- `Separation.mconj_proj2`. -/
theorem mconj_proj2 {P Q R : Massert} {m : Mem}
    (h : (sepconj (mconj P Q) R).m_pred m) :
    (sepconj Q R).m_pred m := by
  refine ⟨h.1.2, h.2.1, ?_⟩
  intro b ofs hq hr
  exact h.2.2 b ofs (Or.inr hq) hr

/-- `Separation.frame_mconj`. -/
theorem frame_mconj {P P' Q R : Massert} {m m' : Mem}
    (hold : (sepconj (mconj P Q) R).m_pred m)
    (hnew : (sepconj P' R).m_pred m') (hq : Q.m_pred m') :
    (sepconj (mconj P' Q) R).m_pred m' := by
  refine ⟨⟨hnew.1, hq⟩, hnew.2.1, ?_⟩
  intro b ofs hpq hr
  rcases hpq with hp | hq'
  · exact hnew.2.2 b ofs hp hr
  · exact hold.2.2 b ofs (Or.inr hq') hr

/-- `Separation.mconj_morph_1`. -/
theorem mconj_morph_imp {P₁ P₂ Q₁ Q₂ : Massert}
    (hp : massert_imp P₁ P₂) (hq : massert_imp Q₁ Q₂) :
    massert_imp (mconj P₁ Q₁) (mconj P₂ Q₂) := by
  constructor
  · intro m h
    exact ⟨hp.1 m h.1, hq.1 m h.2⟩
  · intro b ofs h
    exact h.elim (fun hp' => Or.inl (hp.2 b ofs hp'))
      (fun hq' => Or.inr (hq.2 b ofs hq'))

/-- `Separation.mconj_morph_2`. -/
theorem mconj_morph_eqv {P₁ P₂ Q₁ Q₂ : Massert}
    (hp : massert_eqv P₁ P₂) (hq : massert_eqv Q₁ Q₂) :
    massert_eqv (mconj P₁ Q₁) (mconj P₂ Q₂) :=
  ⟨mconj_morph_imp hp.1 hq.1, mconj_morph_imp hp.2 hq.2⟩

/-! ## Memory injections as assertions -/

/-- `Separation.minjection`: the image footprint of a source memory under a
    memory injection. -/
def minjection (j : Meminj) (m₀ : Mem) : Massert where
  m_pred m := Mem.inject j m₀ m
  m_footprint b ofs :=
    ∃ b₀ delta, j b₀ = some (b, delta) ∧
      Mem.perm m₀ b₀ (ofs - delta) .Max .Nonempty
  m_invar := by
    intro m m' hinj hunch
    have image_of_perm : ∀ b₁ b₂ delta ofs k p,
        j b₁ = some (b₂, delta) → Mem.perm m₀ b₁ ofs k p →
        ∃ b₀ d, j b₀ = some (b₂, d) ∧
          Mem.perm m₀ b₀ (ofs + delta - d) .Max .Nonempty := by
      intro b₁ b₂ delta ofs k p hj hp
      refine ⟨b₁, delta, hj, ?_⟩
      have hn := Mem.perm_implies m₀ b₁ ofs .Max p .Nonempty
        (Mem.perm_max m₀ b₁ ofs k p hp) (.perm_any_N p)
      have heq : ofs + delta - delta = ofs := by omega
      rwa [heq]
    constructor
    · constructor
      · intro b₁ b₂ delta ofs k p hj hp
        exact Mem.perm_unchanged_on hunch
          (image_of_perm b₁ b₂ delta ofs k p hj hp)
          (hinj.mi_inj.mi_perm b₁ b₂ delta ofs k p hj hp)
      · exact hinj.mi_inj.mi_align
      · intro b₁ ofs b₂ delta hj hp
        have himg := image_of_perm b₁ b₂ delta ofs .Cur .Readable hj hp
        have hread := hinj.mi_inj.mi_perm b₁ b₂ delta ofs .Cur .Readable hj hp
        have hcontents := hunch.unchanged_on_contents b₂ (ofs + delta) himg hread
        rw [hcontents]
        exact hinj.mi_inj.mi_memval b₁ ofs b₂ delta hj hp
    · exact hinj.mi_freeblocks
    · intro b b' delta hj
      exact Mem.valid_block_unchanged_on hunch
        (hinj.mi_mappedblocks b b' delta hj)
    · exact hinj.mi_no_overlap
    · exact hinj.mi_representable
    · intro b₁ ofs b₂ delta k p hj hp
      by_cases hs : Mem.perm m₀ b₁ ofs .Max .Nonempty
      · have himg : ∃ b₀ d, j b₀ = some (b₂, d) ∧
            Mem.perm m₀ b₀ (ofs + delta - d) .Max .Nonempty := by
          refine ⟨b₁, delta, hj, ?_⟩
          have heq : ofs + delta - delta = ofs := by omega
          rwa [heq]
        have hpold := Mem.perm_unchanged_on_2 hunch himg
          (hinj.mi_mappedblocks b₁ b₂ delta hj) hp
        rcases hinj.mi_perm_inv b₁ ofs b₂ delta k p hj hpold with hsrc | hn
        · exact Or.inl hsrc
        · exact False.elim (hn hs)
      · exact Or.inr hs
  m_valid := by
    intro m b ofs hinj hfoot
    obtain ⟨b₀, delta, hj, _⟩ := hfoot
    exact Mem.valid_block_inject_2 hj hinj

/-- `Separation.loadv_parallel_rule`. -/
theorem loadv_parallel_rule {j : Meminj} {m₁ m₂ : Mem}
    {chunk : MemoryChunk} {addr₁ v₁ addr₂ : Val}
    (hinj : (minjection j m₁).m_pred m₂)
    (hload : Mem.loadv chunk m₁ addr₁ = some v₁)
    (haddr : Val.inject j addr₁ addr₂) :
    ∃ v₂, Mem.loadv chunk m₂ addr₂ = some v₂ ∧ Val.inject j v₁ v₂ :=
  Mem.loadv_inject hinj hload haddr

/-- `Separation.storev_parallel_rule`. -/
theorem storev_parallel_rule {j : Meminj} {m₁ m₂ m₁' : Mem}
    {P : Massert} {chunk : MemoryChunk} {addr₁ v₁ addr₂ v₂ : Val}
    (hsep : (sepconj (minjection j m₁) P).m_pred m₂)
    (hstore₁ : Mem.storev chunk m₁ addr₁ v₁ = some m₁')
    (haddr : Val.inject j addr₁ addr₂) (hval : Val.inject j v₁ v₂) :
    ∃ m₂', Mem.storev chunk m₂ addr₂ v₂ = some m₂' ∧
      (sepconj (minjection j m₁') P).m_pred m₂' := by
  obtain ⟨m₂', hstore₂, hinj'⟩ :=
    Mem.storev_mapped_inject hsep.1 hstore₁ haddr hval
  cases haddr with
  | inject_int i => simp [Mem.storev] at hstore₁
  | inject_long i => simp [Mem.storev] at hstore₁
  | inject_float f => simp [Mem.storev] at hstore₁
  | inject_single f => simp [Mem.storev] at hstore₁
  | val_inject_undef v => simp [Mem.storev] at hstore₁
  | inject_ptr b₁ ofs₁ b₂ ofs₂ delta hj heq =>
      subst ofs₂
      have hraw₁ := Mem.storev_store chunk b₁ ofs₁ v₁ m₁ m₁' hstore₁
      have hvalid := Mem.store_valid_access_3 chunk m₁ b₁
        (POfs.unsigned ofs₁) v₁ m₁' hraw₁
      have hvalidN := Mem.valid_access_implies m₁ chunk b₁
        (POfs.unsigned ofs₁) .Writable .Nonempty hvalid (.perm_any_N _)
      have haddrEq := Mem.address_inject' hsep.1 hvalidN hj
      refine ⟨m₂', hstore₂, hinj', ?_, ?_⟩
      · apply P.m_invar m₂ m₂' hsep.2.1
        apply Mem.storev_unchanged_on P.m_footprint hstore₂
        intro i hlo hhi hfoot
        apply hsep.2.2 b₂ i
        · refine ⟨b₁, delta, hj, ?_⟩
          have hpw := hvalid.1 (i - delta) (by rw [haddrEq] at hlo hhi; omega)
          exact Mem.perm_implies m₁ b₁ (i - delta) .Max .Writable .Nonempty
            (Mem.perm_cur_max m₁ b₁ (i - delta) .Writable hpw)
            (.perm_any_N _)
        · exact hfoot
      · intro b ofs himage hfoot
        obtain ⟨b₀, d, hb₀, hp⟩ := himage
        apply hsep.2.2 b ofs
        · refine ⟨b₀, d, hb₀, ?_⟩
          exact Mem.perm_store_2 chunk m₁ b₁ (POfs.unsigned ofs₁) v₁ m₁'
            hraw₁ b₀ (ofs - d) .Max .Nonempty hp
        · exact hfoot

/-- `Separation.alloc_parallel_rule`: allocate source and target frames in
    parallel and extend the memory injection with the fresh source block. -/
theorem alloc_parallel_rule {m₁ m₁' m₂ m₂' : Mem} {sz₁ sz₂ : Int}
    {b₁ b₂ : Block} {P : Massert} {j : Meminj} {lo hi delta : Int}
    (hsep : (sepconj (minjection j m₁) P).m_pred m₂)
    (ha₁ : Mem.alloc m₁ 0 sz₁ = (m₁', b₁))
    (ha₂ : Mem.alloc m₂ 0 sz₂ = (m₂', b₂))
    (halign : (8 : Int) ∣ delta) (hlo : lo = delta)
    (hhi : hi = delta + max 0 sz₁)
    (hsz₂ : 0 ≤ sz₂ ∧ sz₂ ≤ POfs.max_unsigned)
    (hdelta : 0 ≤ delta) (hhisz : hi ≤ sz₂) :
    ∃ j',
      (sepconj (range b₂ 0 lo)
        (sepconj (range b₂ hi sz₂)
          (sepconj (minjection j' m₁') P))).m_pred m₂' ∧
      inject_incr j j' ∧ j' b₁ = some (b₂, delta) ∧
      ∀ b, b ≠ b₁ → j' b = j b := by
  have hmax0 : 0 ≤ max 0 sz₁ := Int.le_max_left _ _
  have hszmax : sz₁ ≤ max 0 sz₁ := Int.le_max_right _ _
  have hszmod : sz₂ ≤ I64.modulus := by
    have h := hsz₂.2
    unfold POfs.max_unsigned I64.max_unsigned at h
    unfold I64.modulus
    omega
  have hlohi : lo ≤ hi := by omega
  have hfresh₁ := Mem.fresh_block_alloc m₁ 0 sz₁ m₁' b₁ ha₁
  have hfresh₂ := Mem.fresh_block_alloc m₂ 0 sz₂ m₂' b₂ ha₂
  have hright : Mem.inject j m₁ m₂' := Mem.alloc_right_inject hsep.1 ha₂
  have hb₂valid : Mem.valid_block m₂' b₂ :=
    Mem.valid_new_block m₂ 0 sz₂ m₂' b₂ ha₂
  have hdeltaBound : 0 ≤ delta ∧ delta ≤ POfs.max_unsigned := by
    constructor
    · exact hdelta
    · omega
  have htarget : ∀ ofs k p, Mem.perm m₂' b₂ ofs k p →
      delta = 0 ∨ (0 ≤ ofs ∧ ofs < POfs.max_unsigned) := by
    intro ofs k p hp
    right
    have hr := Mem.perm_alloc_3 m₂ 0 sz₂ m₂' b₂ ha₂ ofs k p hp
    omega
  have hperm : ∀ ofs k p, 0 ≤ ofs → ofs < sz₁ →
      Mem.perm m₂' b₂ (ofs + delta) k p := by
    intro ofs k p hofs₀ hofshi
    apply Mem.perm_implies m₂' b₂ (ofs + delta) k .Freeable p
    · apply Mem.perm_alloc_2 m₂ 0 sz₂ m₂' b₂ ha₂ (ofs + delta) k
      constructor <;> omega
    · exact .perm_F_any p
  have haligned : Mem.inj_offset_aligned delta (sz₁ - 0) := by
    unfold Mem.inj_offset_aligned
    simpa using Int.dvd_trans (min_safe_alignment_8 sz₁) halign
  have hno : ∀ b d ofs k p, j b = some (b₂, d) →
      Mem.perm m₁ b ofs k p → 0 + delta ≤ ofs + d →
      ofs + d < sz₁ + delta → False := by
    intro b d ofs k p hj _ _ _
    exact hfresh₂ (hsep.1.mi_mappedblocks b b₂ d hj)
  obtain ⟨j', hinj', hincr, hjnew, hsame⟩ :=
    Mem.alloc_left_mapped_inject hright ha₁ hb₂valid hdeltaBound
      htarget hperm haligned hno
  have hp' : P.m_pred m₂' :=
    P.m_invar m₂ m₂' hsep.2.1 (Mem.alloc_unchanged_on P.m_footprint ha₂)
  have hrlo : (range b₂ 0 lo).m_pred m₂' := by
    refine ⟨by omega, by omega, ?_⟩
    intro i k p hi₀ hilo
    apply Mem.perm_implies m₂' b₂ i k .Freeable p
    · exact Mem.perm_alloc_2 m₂ 0 sz₂ m₂' b₂ ha₂ i k ⟨hi₀, by omega⟩
    · exact .perm_F_any p
  have hrhi : (range b₂ hi sz₂).m_pred m₂' := by
    refine ⟨by omega, hszmod, ?_⟩
    intro i k p hhil hisz
    apply Mem.perm_implies m₂' b₂ i k .Freeable p
    · exact Mem.perm_alloc_2 m₂ 0 sz₂ m₂' b₂ ha₂ i k ⟨by omega, hisz⟩
    · exact .perm_F_any p
  have hpFresh : ∀ ofs, P.m_footprint b₂ ofs → False := by
    intro ofs hpfoot
    exact hfresh₂ (P.m_valid m₂ b₂ ofs hsep.2.1 hpfoot)
  have imageNew : ∀ {b₀ d ofs}, j' b₀ = some (b₂, d) →
      Mem.perm m₁' b₀ (ofs - d) .Max .Nonempty →
      b₀ = b₁ ∧ d = delta := by
    intro b₀ d ofs hj' _
    by_cases hb : b₀ = b₁
    · subst b₀
      rw [hjnew] at hj'
      injection hj' with hd
      exact ⟨rfl, (congrArg Prod.snd hd).symm⟩
    · have hold : j b₀ = some (b₂, d) := by
        rw [hsame b₀ hb] at hj'
        exact hj'
      exact False.elim (hfresh₂ (hsep.1.mi_mappedblocks b₀ b₂ d hold))
  have hInjP : disjoint_footprint (minjection j' m₁') P := by
    intro b ofs himg hpfoot
    obtain ⟨b₀, d, hj', hsrc⟩ := himg
    by_cases hb : b₀ = b₁
    · subst b₀
      rw [hjnew] at hj'
      injection hj' with hd
      have hbeq : b = b₂ := (congrArg Prod.fst hd).symm
      have hdeq : d = delta := (congrArg Prod.snd hd).symm
      subst b
      subst d
      exact hpFresh ofs hpfoot
    · apply hsep.2.2 b ofs
      · refine ⟨b₀, d, ?_, ?_⟩
        · simpa [hsame b₀ hb] using hj'
        · exact Mem.perm_alloc_4 m₁ 0 sz₁ m₁' b₁ ha₁ b₀ (ofs - d)
            .Max .Nonempty hsrc hb
      · exact hpfoot
  have hHiRest :
      disjoint_footprint (range b₂ hi sz₂) (sepconj (minjection j' m₁') P) := by
    intro b ofs hr hrest
    obtain ⟨rfl, hofshi, _⟩ := hr
    rcases hrest with himg | hpfoot
    · obtain ⟨b₀, d, hj', hsrc⟩ := himg
      obtain ⟨hb, hd⟩ := imageNew hj' hsrc
      subst b₀
      subst d
      have hsourceRange := Mem.perm_alloc_3 m₁ 0 sz₁ m₁' b₁ ha₁
        (ofs - delta) .Max .Nonempty hsrc
      omega
    · exact hpFresh ofs hpfoot
  have hLoRest : disjoint_footprint (range b₂ 0 lo)
      (sepconj (range b₂ hi sz₂) (sepconj (minjection j' m₁') P)) := by
    intro b ofs hr hrest
    obtain ⟨rfl, _, hofslo⟩ := hr
    rcases hrest with hrhi' | himgp
    · exact (by obtain ⟨_, hofsHi, _⟩ := hrhi'; omega)
    · rcases himgp with himg | hpfoot
      · obtain ⟨b₀, d, hj', hsrc⟩ := himg
        obtain ⟨hb, hd⟩ := imageNew hj' hsrc
        subst b₀
        subst d
        have hsourceRange := Mem.perm_alloc_3 m₁ 0 sz₁ m₁' b₁ ha₁
          (ofs - delta) .Max .Nonempty hsrc
        omega
      · exact hpFresh ofs hpfoot
  refine ⟨j', ?_, hincr, hjnew, hsame⟩
  exact ⟨hrlo, ⟨hrhi, ⟨hinj', hp', hInjP⟩, hHiRest⟩, hLoRest⟩

/-- `Separation.free_parallel_rule`: release matching source and target
    frames while preserving the framed injection assertion. -/
theorem free_parallel_rule {j : Meminj} {m₁ m₁' m₂ : Mem}
    {b₁ b₂ : Block} {sz₁ sz₂ lo hi delta : Int} {P : Massert}
    (hsep : (sepconj (range b₂ 0 lo)
      (sepconj (range b₂ hi sz₂) (sepconj (minjection j m₁) P))).m_pred m₂)
    (hfree₁ : Mem.free m₁ b₁ 0 sz₁ = some m₁')
    (hj : j b₁ = some (b₂, delta))
    (hlo : lo = delta) (hhi : hi = delta + max 0 sz₁) :
    ∃ m₂', Mem.free m₂ b₂ 0 sz₂ = some m₂' ∧
      (sepconj (minjection j m₁') P).m_pred m₂' := by
  let hrlo := hsep.1
  let hrest := hsep.2.1
  let hrhi := hrest.1
  let hrest₂ := hrest.2.1
  let hinj := hrest₂.1
  let hp := hrest₂.2.1
  let hdisj₀ := hsep.2.2
  let hdisjHi := hrest.2.2
  let hdisjIP := hrest₂.2.2
  have hmax0 : 0 ≤ max 0 sz₁ := Int.le_max_left _ _
  have hszmax : sz₁ ≤ max 0 sz₁ := Int.le_max_right _ _
  have hrTarget : Mem.range_perm m₂ b₂ 0 sz₂ .Cur .Freeable := by
    intro ofs hofs
    by_cases hlt : ofs < lo
    · exact hrlo.2.2 ofs .Cur .Freeable hofs.1 hlt
    by_cases hge : hi ≤ ofs
    · exact hrhi.2.2 ofs .Cur .Freeable hge hofs.2
    · have hs := Mem.free_range_perm m₁ b₁ 0 sz₁ m₁' hfree₁
        (ofs - delta) (by omega)
      have ht := Mem.perm_inject hj hinj hs
      have heq : ofs - delta + delta = ofs := by omega
      rwa [heq] at ht
  obtain ⟨m₂', hfree₂⟩ := Mem.range_perm_free m₂ b₂ 0 sz₂ hrTarget
  have hleft : Mem.inject j m₁' m₂ := Mem.free_left_inject hinj hfree₁
  have hfinal : Mem.inject j m₁' m₂' := by
    apply Mem.free_right_inject hleft hfree₂
    intro b₀ d ofs k p hmap hperm hofs₀ hofssz
    have hpold := Mem.perm_free_3 m₁ b₁ 0 sz₁ m₁' hfree₁
      b₀ ofs k p hperm
    have hpnon : Mem.perm m₁ b₀ ofs .Max .Nonempty :=
      Mem.perm_implies m₁ b₀ ofs .Max p .Nonempty
        (Mem.perm_max m₁ b₀ ofs k p hpold) (.perm_any_N _)
    by_cases hlt : ofs + d < lo
    · apply hdisj₀ b₂ (ofs + d)
      · exact ⟨rfl, hofs₀, hlt⟩
      · exact Or.inr (Or.inl ⟨b₀, d, hmap, by simpa using hpnon⟩)
    by_cases hge : hi ≤ ofs + d
    · apply hdisjHi b₂ (ofs + d)
      · exact ⟨rfl, hge, hofssz⟩
      · exact Or.inl ⟨b₀, d, hmap, by simpa using hpnon⟩
    by_cases hb : b₀ = b₁
    · subst b₀
      have hpair : (b₂, delta) = (b₂, d) :=
        Option.some.inj (hj.symm.trans hmap)
      have hd : d = delta := (congrArg Prod.snd hpair).symm
      subst d
      exact Mem.perm_free_2 m₁ b₁ 0 sz₁ m₁' hfree₁ ofs k p
        (by constructor <;> omega) hperm
    · have hs₁ := Mem.free_range_perm m₁ b₁ 0 sz₁ m₁' hfree₁
        (ofs + d - delta) (by omega)
      have hs₁n : Mem.perm m₁ b₁ (ofs + d - delta) .Max .Nonempty :=
        Mem.perm_implies m₁ b₁ (ofs + d - delta) .Max .Freeable .Nonempty
          (Mem.perm_cur_max m₁ b₁ (ofs + d - delta) .Freeable hs₁)
          (.perm_F_any _)
      rcases hinj.mi_no_overlap b₀ b₂ d b₁ b₂ delta ofs
          (ofs + d - delta) hb hmap hj hpnon hs₁n with hblocks | hoffsets
      · exact hblocks rfl
      · exact hoffsets (by omega)
  have hp' : P.m_pred m₂' := by
    apply P.m_invar m₂ m₂' hp
    apply Mem.free_unchanged_on P.m_footprint hfree₂
    intro i hi₀ hisz hpfoot
    by_cases hlt : i < lo
    · apply hdisj₀ b₂ i
      · exact ⟨rfl, hi₀, hlt⟩
      · exact Or.inr (Or.inr hpfoot)
    by_cases hge : hi ≤ i
    · apply hdisjHi b₂ i
      · exact ⟨rfl, hge, hisz⟩
      · exact Or.inr hpfoot
    · apply hdisjIP b₂ i
      · refine ⟨b₁, delta, hj, ?_⟩
        have hs := Mem.free_range_perm m₁ b₁ 0 sz₁ m₁' hfree₁
          (i - delta) (by omega)
        exact Mem.perm_implies m₁ b₁ (i - delta) .Max .Freeable .Nonempty
          (Mem.perm_cur_max m₁ b₁ (i - delta) .Freeable hs) (.perm_F_any _)
      · exact hpfoot
  have hdisj' : disjoint_footprint (minjection j m₁') P := by
    intro b ofs himg hpfoot
    obtain ⟨b₀, d, hmap, hperm⟩ := himg
    apply hdisjIP b ofs
    · exact ⟨b₀, d, hmap,
        Mem.perm_free_3 m₁ b₁ 0 sz₁ m₁' hfree₁ b₀ (ofs - d)
          .Max .Nonempty hperm⟩
    · exact hpfoot
  exact ⟨m₂', hfree₂, hfinal, hp', hdisj'⟩

/-! ## Preservation of global environments -/

/-- `Separation.globalenv_preserved`. -/
inductive GlobalenvPreserved {F V : Type} (ge : Genv.T F V)
    (j : Meminj) (bound : Block) : Prop where
  | intro
      (domain : ∀ b, Pos.lt b bound → j b = some (b, 0))
      (image : ∀ b₁ b₂ delta, j b₁ = some (b₂, delta) →
        Pos.lt b₂ bound → b₁ = b₂)
      (symbols : ∀ id b, Genv.find_symbol ge id = some b → Pos.lt b bound)
      (functions : ∀ b fd, Genv.find_funct_ptr ge b = some fd → Pos.lt b bound)
      (varinfos : ∀ b gv, Genv.find_var_info ge b = some gv → Pos.lt b bound)

/-- Compatibility spelling for CompCert's `globalenv_preserved`. -/
abbrev globalenv_preserved {F V : Type} (ge : Genv.T F V)
    (j : Meminj) (bound : Block) := GlobalenvPreserved ge j bound

/-- `Separation.globalenv_inject`. -/
def globalenv_inject {F V : Type} (ge : Genv.T F V) (j : Meminj) : Massert where
  m_pred m := ∃ bound, Pos.le bound m.nextblock ∧ GlobalenvPreserved ge j bound
  m_footprint _ _ := False
  m_invar := by
    intro m m' h hunch
    obtain ⟨bound, hbound, hp⟩ := h
    exact ⟨bound, Pos.le_trans hbound hunch.unchanged_on_nextblock, hp⟩
  m_valid := by intros; contradiction

/-- `Separation.globalenv_inject_preserves_globals`, expressed against the
    current `symbols_inject` contract. -/
theorem globalenv_inject_preserves_globals {F V : Type}
    {ge : Genv.T F V} {j : Meminj} {m : Mem}
    (h : (globalenv_inject ge j).m_pred m) :
    symbols_inject j (Genv.to_senv ge) (Genv.to_senv ge) := by
  obtain ⟨bound, _, hp⟩ := h
  cases hp with
  | intro hdomain himage hsymbols _ hvarinfos =>
    refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
    · intro id b₁ b₂ delta hj hs
      have hb₁ := hsymbols id b₁ hs
      have hself := hdomain b₁ hb₁
      have hpairs : (b₁, 0) = (b₂, delta) :=
        Option.some.inj (hself.symm.trans hj)
      exact ⟨(congrArg Prod.snd hpairs).symm, by
        have hb : b₁ = b₂ := congrArg Prod.fst hpairs
        simpa [Genv.to_senv, hb] using hs⟩
    · intro id b₁ _ hs
      refine ⟨b₁, hdomain b₁ (hsymbols id b₁ hs), hs⟩
    · intro b₁ b₂ delta hj
      change Genv.block_is_volatile ge b₂ = Genv.block_is_volatile ge b₁
      cases hs : Genv.block_is_volatile ge b₁ <;>
        cases ht : Genv.block_is_volatile ge b₂
      · rfl
      · have htTrue := ht
        simp only [Genv.block_is_volatile] at ht
        split at ht
        next gv hfind₂ =>
          have hb₂ := hvarinfos b₂ gv hfind₂
          have heq := himage b₁ b₂ delta hj hb₂
          subst b₂
          exact Bool.noConfusion (hs.symm.trans htTrue)
        next => contradiction
      · have hsTrue := hs
        simp only [Genv.block_is_volatile] at hs
        split at hs
        next gv hfind₁ =>
          have hb₁ := hvarinfos b₁ gv hfind₁
          have hself := hdomain b₁ hb₁
          have hpairs : (b₁, 0) = (b₂, delta) :=
            Option.some.inj (hself.symm.trans hj)
          have heq : b₁ = b₂ := congrArg Prod.fst hpairs
          subst b₂
          exact Bool.noConfusion (hsTrue.symm.trans ht)
        next => contradiction
      · rfl

/-- `Separation.globalenv_inject_incr`. -/
theorem globalenv_inject_incr {j j' : Meminj} {m₀ : Mem}
    {F V : Type} {ge : Genv.T F V} {m : Mem} {P : Massert}
    (hincr : inject_incr j j') (hsepmap : inject_separated j j' m₀ m)
    (h : (sepconj (globalenv_inject ge j) P).m_pred m) :
    (sepconj (globalenv_inject ge j') P).m_pred m := by
  obtain ⟨bound, hbound, hp⟩ := h.1
  have hp' : GlobalenvPreserved ge j' bound := by
    cases hp with
    | intro hdomain himage hsymbols hfunctions hvarinfos =>
      constructor
      · intro b hb
        exact hincr b b 0 (hdomain b hb)
      · intro b₁ b₂ delta hj' hb₂
        cases hold : j b₁ with
        | some pair =>
            obtain ⟨b₀, d₀⟩ := pair
            have hnew := hincr b₁ b₀ d₀ hold
            have hpairs : (b₀, d₀) = (b₂, delta) :=
              Option.some.inj (hnew.symm.trans hj')
            have hb : b₀ = b₂ := congrArg Prod.fst hpairs
            subst b₀
            exact himage b₁ b₂ d₀ hold hb₂
        | none =>
            obtain ⟨_, htargetInvalid⟩ := hsepmap b₁ b₂ delta hold hj'
            exact False.elim (htargetInvalid (Pos.lt_le_trans hb₂ hbound))
      · exact hsymbols
      · exact hfunctions
      · exact hvarinfos
  exact ⟨⟨bound, hbound, hp'⟩, h.2.1, h.2.2⟩

/-- `Separation.external_call_parallel_rule`. -/
theorem external_call_parallel_rule [ExternalCalls]
    {F V : Type} {ef : ExternalFunction} {ge : Genv.T F V}
    {vargs₁ : List Val} {m₁ : Mem} {t : Trace} {vres₁ : Val} {m₁' m₂ : Mem}
    {j : Meminj} {P : Massert} {vargs₂ : List Val}
    (hcall : external_call ef (Genv.to_senv ge) vargs₁ m₁ t vres₁ m₁')
    (hsep : (sepconj (minjection j m₁)
      (sepconj (globalenv_inject ge j) P)).m_pred m₂)
    (hargs : Val.inject_list j vargs₁ vargs₂) :
    ∃ j' vres₂ m₂',
      external_call ef (Genv.to_senv ge) vargs₂ m₂ t vres₂ m₂' ∧
      Val.inject j' vres₁ vres₂ ∧
      (sepconj (minjection j' m₁')
        (sepconj (globalenv_inject ge j') P)).m_pred m₂' ∧
      inject_incr j j' ∧ inject_separated j j' m₁ m₂ := by
  have hsymbols := globalenv_inject_preserves_globals hsep.2.1.1
  obtain ⟨j', vres₂, m₂', hcall', hres, hinj', _hunch₁, hunch₂,
      hincr, hseparated⟩ :=
    external_call_mem_inject_gen ef (Genv.to_senv ge) (Genv.to_senv ge)
      vargs₁ m₁ t vres₁ m₁' j m₂ vargs₂ hsymbols hcall hsep.1 hargs
  have hglobalOld :
      (sepconj (globalenv_inject ge j') P).m_pred m₂ :=
    globalenv_inject_incr hincr hseparated hsep.2.1
  have hglobalNew : (globalenv_inject ge j').m_pred m₂' := by
    apply (globalenv_inject ge j').m_invar m₂ m₂' hglobalOld.1
    exact Mem.unchanged_on_implies (loc_out_of_reach j m₁)
      (globalenv_inject ge j').m_footprint m₂ m₂' hunch₂
      (fun _ _ hfalse _ => hfalse.elim)
  have hpNew : P.m_pred m₂' := by
    apply P.m_invar m₂ m₂' hsep.2.1.2.1
    apply Mem.unchanged_on_implies (loc_out_of_reach j m₁)
      P.m_footprint m₂ m₂' hunch₂
    intro b ofs hpfoot _
    intro b₀ delta hj hperm
    apply hsep.2.2 b ofs
    · exact ⟨b₀, delta, hj, hperm⟩
    · exact Or.inr hpfoot
  have hnewDisj : disjoint_footprint (minjection j' m₁')
      (sepconj (globalenv_inject ge j') P) := by
    intro b ofs himage hrest
    rcases hrest with hglobalFoot | hpfoot
    · exact hglobalFoot.elim
    · obtain ⟨b₀, delta, hj', hperm'⟩ := himage
      cases hjold : j b₀ with
      | some pair =>
          obtain ⟨bold, dold⟩ := pair
          have hjnew := hincr b₀ bold dold hjold
          have hpairs : (bold, dold) = (b, delta) :=
            Option.some.inj (hjnew.symm.trans hj')
          have hb : bold = b := congrArg Prod.fst hpairs
          have hd : dold = delta := congrArg Prod.snd hpairs
          subst bold
          subst dold
          have hvb := Mem.valid_block_inject_1 hjold hsep.1
          have hpold := external_call_max_perm ef (Genv.to_senv ge) vargs₁
            m₁ t vres₁ m₁' b₀ (ofs - delta) .Nonempty hcall hvb hperm'
          apply hsep.2.2 b ofs
          · exact ⟨b₀, delta, hjold, hpold⟩
          · exact Or.inr hpfoot
      | none =>
          obtain ⟨_, htargetInvalid⟩ :=
            hseparated b₀ b delta hjold hj'
          exact htargetInvalid (P.m_valid m₂ b ofs hsep.2.1.2.1 hpfoot)
  have hglobalPDisj :
      disjoint_footprint (globalenv_inject ge j') P := by
    intro _ _ hfalse _
    exact hfalse.elim
  refine ⟨j', vres₂, m₂', hcall', hres, ?_, hincr, hseparated⟩
  exact ⟨hinj', ⟨hglobalNew, hpNew, hglobalPDisj⟩, hnewDisj⟩

/-- `Separation.alloc_parallel_rule_2`: allocation while framing a preserved
    global environment. -/
theorem alloc_parallel_rule_2 {F V : Type} {ge : Genv.T F V}
    {m₁ m₁' m₂ m₂' : Mem} {sz₁ sz₂ : Int} {b₁ b₂ : Block}
    {P : Massert} {j : Meminj} {lo hi delta : Int}
    (hsep : (sepconj (minjection j m₁)
      (sepconj (globalenv_inject ge j) P)).m_pred m₂)
    (ha₁ : Mem.alloc m₁ 0 sz₁ = (m₁', b₁))
    (ha₂ : Mem.alloc m₂ 0 sz₂ = (m₂', b₂))
    (halign : (8 : Int) ∣ delta) (hlo : lo = delta)
    (hhi : hi = delta + max 0 sz₁)
    (hsz₂ : 0 ≤ sz₂ ∧ sz₂ ≤ POfs.max_unsigned)
    (hdelta : 0 ≤ delta) (hhisz : hi ≤ sz₂) :
    ∃ j',
      (sepconj (range b₂ 0 lo)
        (sepconj (range b₂ hi sz₂)
          (sepconj (minjection j' m₁')
            (sepconj (globalenv_inject ge j') P)))).m_pred m₂' ∧
      inject_incr j j' ∧ j' b₁ = some (b₂, delta) := by
  let j₁ : Meminj := fun b => if b = b₁ then some (b₂, delta) else j b
  have hfresh₁ := Mem.fresh_block_alloc m₁ 0 sz₁ m₁' b₁ ha₁
  have hfresh₂ := Mem.fresh_block_alloc m₂ 0 sz₂ m₂' b₂ ha₂
  have hincr₁ : inject_incr j j₁ := by
    intro b b' d hj
    have hne : b ≠ b₁ := by
      intro hb
      subst b
      exact hfresh₁ (Mem.valid_block_inject_1 hj hsep.1)
    simp [j₁, hne, hj]
  have hsep₁ : inject_separated j j₁ m₁ m₂ := by
    intro b b' d hjnone hjnew
    by_cases hb : b = b₁
    · subst b
      simp [j₁] at hjnew
      have hb' : b' = b₂ := hjnew.1.symm
      subst b'
      exact ⟨hfresh₁, hfresh₂⟩
    · simp [j₁, hb] at hjnew
      rw [hjnone] at hjnew
      contradiction
  have hswapped : (sepconj (globalenv_inject ge j)
      (sepconj (minjection j m₁) P)).m_pred m₂ :=
    (m_pred_morph_eqv (sep_swap (minjection j m₁)
      (globalenv_inject ge j) P) m₂).mp hsep
  have hglobal₁ : (sepconj (globalenv_inject ge j₁)
      (sepconj (minjection j m₁) P)).m_pred m₂ :=
    globalenv_inject_incr hincr₁ hsep₁ hswapped
  have hready : (sepconj (minjection j m₁)
      (sepconj (globalenv_inject ge j₁) P)).m_pred m₂ :=
    (m_pred_morph_eqv (sep_swap (globalenv_inject ge j₁)
      (minjection j m₁) P) m₂).mp hglobal₁
  obtain ⟨j', halloc, hincr, hjnew, hsame⟩ :=
    alloc_parallel_rule hready ha₁ ha₂ halign hlo hhi hsz₂ hdelta hhisz
  have hincrFinal : inject_incr j₁ j' := by
    intro b b' d hj₁
    by_cases hb : b = b₁
    · subst b
      simp [j₁] at hj₁
      have hb' : b' = b₂ := hj₁.1.symm
      have hd : d = delta := hj₁.2.symm
      subst b'
      subst d
      exact hjnew
    · have hjold : j b = some (b', d) := by simpa [j₁, hb] using hj₁
      exact hincr b b' d hjold
  have hsepFinal : inject_separated j₁ j' m₁ m₂' := by
    intro b b' d hjnone hj'
    by_cases hb : b = b₁
    · subst b
      simp [j₁] at hjnone
    · have hsame' := hsame b hb
      have hjold : j b = none := by simpa [j₁, hb] using hjnone
      rw [hsame'] at hj'
      rw [hjold] at hj'
      contradiction
  let hrest₀ := halloc.2.1
  let hrest₁ := hrest₀.2.1
  let hglobalP := hrest₁.2.1
  have hglobalP' :
      (sepconj (globalenv_inject ge j') P).m_pred m₂' :=
    globalenv_inject_incr hincrFinal hsepFinal hglobalP
  have hminjDisj : disjoint_footprint (minjection j' m₁')
      (sepconj (globalenv_inject ge j') P) := by
    intro b ofs himg hrest
    rcases hrest with hfalse | hpfoot
    · exact hfalse.elim
    · exact hrest₁.2.2 b ofs himg (Or.inr hpfoot)
  have hhiDisj : disjoint_footprint (range b₂ hi sz₂)
      (sepconj (minjection j' m₁') (sepconj (globalenv_inject ge j') P)) := by
    intro b ofs hr hrest
    rcases hrest with himg | hglobalp
    · exact hrest₀.2.2 b ofs hr (Or.inl himg)
    · rcases hglobalp with hfalse | hpfoot
      · exact hfalse.elim
      · exact hrest₀.2.2 b ofs hr (Or.inr (Or.inr hpfoot))
  have hloDisj : disjoint_footprint (range b₂ 0 lo)
      (sepconj (range b₂ hi sz₂)
        (sepconj (minjection j' m₁') (sepconj (globalenv_inject ge j') P))) := by
    intro b ofs hr hrest
    rcases hrest with hrhi | himrest
    · exact halloc.2.2 b ofs hr (Or.inl hrhi)
    · rcases himrest with himg | hglobalp
      · exact halloc.2.2 b ofs hr (Or.inr (Or.inl himg))
      · rcases hglobalp with hfalse | hpfoot
        · exact hfalse.elim
        · exact halloc.2.2 b ofs hr (Or.inr (Or.inr (Or.inr hpfoot)))
  refine ⟨j', ?_, hincr, hjnew⟩
  exact ⟨halloc.1,
    ⟨hrest₀.1, ⟨hrest₁.1, hglobalP', hminjDisj⟩, hhiDisj⟩,
    hloDisj⟩

end Separation
end LCC
