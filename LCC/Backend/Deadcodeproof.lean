/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Deadcodeproof.v`.
-/
import LCC.Backend.Deadcode

namespace LCC
namespace Deadcodeproof

open RTL ValueDomain ValueAnalysis NeedDomain NeedOp Deadcode

/-! ## Program matching -/

/-- `Deadcodeproof.match_prog`. -/
def match_prog [CompilerOptions] (prog tprog : RTL.program) : Prop :=
  match_program
    (fun cu f tf =>
      Deadcode.transf_fundef (prog_defmap cu) (romem_for cu) f = .ok tf)
    Eq prog tprog

/-- `Deadcodeproof.transf_program_match`. -/
theorem transf_program_match [CompilerOptions] {prog tprog : RTL.program}
    (h : Deadcode.transf_program prog = .ok tprog) :
    match_prog prog tprog := by
  exact match_transform_partial_program_contextual
    (fun cu f tf =>
      Deadcode.transf_fundef (prog_defmap cu) (romem_for cu) f = .ok tf)
    (Deadcode.transf_fundef (prog_defmap prog) (romem_for prog)) prog tprog h
    (fun _ _ htf => htf)

/-! ## Relating memory states -/

/-- `Deadcodeproof.locset`. -/
def locset := Block → Int → Prop

/-- `Deadcodeproof.magree`. -/
structure magree (m₁ m₂ : Mem) (P : locset) : Prop where
  ma_perm : ∀ b ofs k p,
    Mem.perm m₁ b ofs k p → Mem.perm m₂ b ofs k p
  ma_perm_inv : ∀ b ofs k p,
    Mem.perm m₂ b ofs k p →
      Mem.perm m₁ b ofs k p ∨ ¬ Mem.perm m₁ b ofs .Max .Nonempty
  ma_memval : ∀ b ofs,
    Mem.perm m₁ b ofs .Cur .Readable → P b ofs →
      memval_lessdef
        (ZMap.get ofs (PMap.get b m₁.mem_contents))
        (ZMap.get ofs (PMap.get b m₂.mem_contents))
  ma_nextblock : m₂.nextblock = m₁.nextblock

/-- `Deadcodeproof.magree_monotone`. -/
theorem magree_monotone {m₁ m₂ : Mem} {P Q : locset}
    (hagree : magree m₁ m₂ P)
    (hmono : ∀ b ofs, Q b ofs → P b ofs) :
    magree m₁ m₂ Q := by
  exact
    { ma_perm := hagree.ma_perm
      ma_perm_inv := hagree.ma_perm_inv
      ma_memval := fun b ofs hperm hq =>
        hagree.ma_memval b ofs hperm (hmono b ofs hq)
      ma_nextblock := hagree.ma_nextblock }

/-- `Deadcodeproof.mextends_agree`. -/
theorem mextends_agree {m₁ m₂ : Mem} (P : locset)
    (hext : Mem.extends m₁ m₂) :
    magree m₁ m₂ P := by
  constructor
  · intro b ofs k p hperm
    have hp := hext.mext_inj.mi_perm b b 0 ofs k p (by rfl) hperm
    simpa using hp
  · exact hext.mext_perm_inv
  · intro b ofs hperm _
    have hm := hext.mext_inj.mi_memval b ofs b 0 (by rfl) hperm
    simpa [memval_lessdef] using hm
  · exact hext.mext_next.symm

/-- `Deadcodeproof.magree_extends`. -/
theorem magree_extends {m₁ m₂ : Mem} {P : locset}
    (hall : ∀ b ofs, P b ofs) (hagree : magree m₁ m₂ P) :
    Mem.extends m₁ m₂ := by
  constructor
  · exact hagree.ma_nextblock.symm
  · constructor
    · intro b₁ b₂ delta ofs k p hmap hperm
      simp [inject_id] at hmap
      obtain ⟨rfl, rfl⟩ := hmap
      simpa using hagree.ma_perm b₁ ofs k p hperm
    · intro b₁ b₂ delta ofs sz p hmap _ _
      simp [inject_id] at hmap
      obtain ⟨rfl, rfl⟩ := hmap
      exact ⟨0, by simp⟩
    · intro b₁ ofs b₂ delta hmap hperm
      simp [inject_id] at hmap
      obtain ⟨rfl, rfl⟩ := hmap
      simpa [memval_lessdef] using
        hagree.ma_memval b₁ ofs hperm (hall b₁ ofs)
  · exact hagree.ma_perm_inv

/-- `Deadcodeproof.magree_loadbytes`. -/
theorem magree_loadbytes {m₁ m₂ : Mem} {P : locset} {b : Block}
    {ofs n : Int} {bytes : List Memval}
    (hagree : magree m₁ m₂ P)
    (hload : Mem.loadbytes m₁ b ofs n = some bytes)
    (hlive : ∀ i, ofs ≤ i → i < ofs + n → P b i) :
    ∃ bytes', Mem.loadbytes m₂ b ofs n = some bytes' ∧
      ListForall2 memval_lessdef bytes bytes' := by
  have hr₁ := Mem.loadbytes_range_perm m₁ b ofs n bytes hload
  have hr₂ : Mem.range_perm m₂ b ofs (ofs + n) .Cur .Readable := by
    intro i hi
    exact hagree.ma_perm b i .Cur .Readable (hr₁ i hi)
  let bytes' := Mem.getN n.toNat ofs (PMap.get b m₂.mem_contents)
  refine ⟨bytes', ?_, ?_⟩
  · unfold Mem.loadbytes
    rw [if_pos hr₂]
  · unfold Mem.loadbytes at hload
    rw [if_pos hr₁] at hload
    cases hload
    by_cases hn : 0 ≤ n
    · have hgetN : ∀ (count : Nat) (pos : Int),
          ofs ≤ pos → pos + count ≤ ofs + n →
          ListForall2 memval_lessdef
            (Mem.getN count pos (PMap.get b m₁.mem_contents))
            (Mem.getN count pos (PMap.get b m₂.mem_contents)) := by
        intro count
        induction count with
        | zero =>
            intro pos hlo hhi
            exact .nil
        | succ count ih =>
            intro pos hlo hhi
            simp only [Mem.getN]
            constructor
            · apply hagree.ma_memval b pos
              · apply hr₁ pos
                constructor <;> omega
              · exact hlive pos hlo (by omega)
            · apply ih (pos + 1) <;> omega
      apply hgetN n.toNat ofs
      · exact Int.le_refl _
      · rw [Int.toNat_of_nonneg hn]
        exact Int.le_refl _
    · have hz : n.toNat = 0 := Int.toNat_of_nonpos (by omega)
      simp only [bytes', hz, Mem.getN]
      exact .nil

/-- `Deadcodeproof.magree_load`. -/
theorem magree_load {m₁ m₂ : Mem} {P : locset}
    {chunk : MemoryChunk} {b : Block} {ofs : Int} {v : Val}
    (hagree : magree m₁ m₂ P)
    (hload : Mem.load chunk m₁ b ofs = some v)
    (hlive : ∀ i, ofs ≤ i → i < ofs + size_chunk chunk → P b i) :
    ∃ v', Mem.load chunk m₂ b ofs = some v' ∧ Val.lessdef v v' := by
  have halign := (Mem.load_valid_access m₁ chunk b ofs v hload).2
  obtain ⟨bytes, hbytes, hdecode⟩ :=
    Mem.load_loadbytes chunk m₁ b ofs v hload
  obtain ⟨bytes', hbytes', hless⟩ :=
    magree_loadbytes hagree hbytes hlive
  refine ⟨decode_val chunk bytes', Mem.loadbytes_load chunk m₂ b ofs
    bytes' hbytes' halign, ?_⟩
  subst v
  exact (val_inject_id _ _).mp
    (decode_val_inject inject_id bytes bytes' chunk (by
      simpa [memval_lessdef] using hless))

/-- `Deadcodeproof.magree_loadv`. -/
theorem magree_loadv {m₁ m₂ : Mem} {P : locset}
    {chunk : MemoryChunk} {b : Block} {ofs : Ptrofs} {v : Val}
    (hagree : magree m₁ m₂ P)
    (hload : Mem.loadv chunk m₁ (.Vptr b ofs) = some v)
    (hlive : ∀ i, POfs.unsigned ofs ≤ i →
      i < POfs.unsigned ofs + size_chunk chunk → P b i) :
    ∃ v', Mem.loadv chunk m₂ (.Vptr b ofs) = some v' ∧
      Val.lessdef v v' := by
  have hbound : POfs.unsigned ofs + size_chunk chunk ≤ I64.modulus := by
    simp only [Mem.loadv] at hload
    split at hload
    · assumption
    · contradiction
  obtain ⟨v', hload', hless⟩ := magree_load hagree
    (Mem.loadv_load chunk b ofs v m₁ hload) hlive
  refine ⟨v', ?_, hless⟩
  simpa [Mem.loadv, hbound] using hload'

/-- `Deadcodeproof.magree_storebytes_parallel`. -/
theorem magree_storebytes_parallel {m₁ m₂ : Mem} {P Q : locset}
    {b : Block} {ofs : Int} {bytes₁ : List Memval} {m₁' : Mem}
    {bytes₂ : List Memval}
    (hagree : magree m₁ m₂ P)
    (hstore₁ : Mem.storebytes m₁ b ofs bytes₁ = some m₁')
    (hpreserve : ∀ b' i, Q b' i →
      b' ≠ b ∨ i < ofs ∨ ofs + bytes₁.length ≤ i → P b' i)
    (hbytes : ListForall2 memval_lessdef bytes₁ bytes₂) :
    ∃ m₂', Mem.storebytes m₂ b ofs bytes₂ = some m₂' ∧
      magree m₁' m₂' Q := by
  have setNLessdef (access : Int → Prop) {bs₁ bs₂ : List Memval}
      (hbs : ListForall2 memval_lessdef bs₁ bs₂) :
      ∀ (p : Int) (c₁ c₂ : ZMap.t Memval),
        (∀ i, access i → i < p ∨ p + bs₁.length ≤ i →
          memval_lessdef (ZMap.get i c₁) (ZMap.get i c₂)) →
        ∀ q, access q →
          memval_lessdef (ZMap.get q (Mem.setN bs₁ p c₁))
            (ZMap.get q (Mem.setN bs₂ p c₂)) := by
    induction hbs with
    | nil =>
        intro p c₁ c₂ hold q hq
        simp only [Mem.setN]
        apply hold q hq
        simp
        omega
    | @cons x₁ x₂ xs₁ xs₂ hhead htail ih =>
        intro p c₁ c₂ hold q hq
        simp only [Mem.setN]
        apply ih (p + 1) (ZMap.set p x₁ c₁) (ZMap.set p x₂ c₂)
        · intro i hi hout
          rw [ZMap.gsspec, ZMap.gsspec]
          by_cases heq : i = p
          · subst i
            simpa using hhead
          · simp only [if_neg heq]
            apply hold i hi
            rcases hout with hout | hout
            · exact Or.inl (by omega)
            · right
              simp at hout ⊢
              omega
        · exact hq
  have hlen : bytes₁.length = bytes₂.length :=
    ListForall2.length_eq hbytes
  have hr₁ := Mem.storebytes_range_perm m₁ b ofs bytes₁ m₁' hstore₁
  have hr₂ : Mem.range_perm m₂ b ofs (ofs + bytes₂.length)
      .Cur .Writable := by
    intro i hi
    apply hagree.ma_perm b i .Cur .Writable
    apply hr₁ i
    rwa [← hlen] at hi
  obtain ⟨m₂', hstore₂⟩ := Mem.range_perm_storebytes m₂ b ofs bytes₂ hr₂
  refine ⟨m₂', hstore₂, ?_⟩
  constructor
  · intro b' i k p hperm
    apply Mem.perm_storebytes_1 m₂ b ofs bytes₂ m₂' hstore₂
    apply hagree.ma_perm b' i k p
    exact Mem.perm_storebytes_2 m₁ b ofs bytes₁ m₁' hstore₁
      b' i k p hperm
  · intro b' i k p hperm
    have hbefore₂ := Mem.perm_storebytes_2 m₂ b ofs bytes₂ m₂'
      hstore₂ b' i k p hperm
    rcases hagree.ma_perm_inv b' i k p hbefore₂ with hbefore₁ | hnone
    · exact Or.inl (Mem.perm_storebytes_1 m₁ b ofs bytes₁ m₁'
        hstore₁ b' i k p hbefore₁)
    · exact Or.inr fun hpost => hnone
        (Mem.perm_storebytes_2 m₁ b ofs bytes₁ m₁' hstore₁
          b' i .Max .Nonempty hpost)
  · intro b' i hperm hq
    rw [Mem.storebytes_mem_contents m₁ b ofs bytes₁ m₁' hstore₁,
      Mem.storebytes_mem_contents m₂ b ofs bytes₂ m₂' hstore₂,
      PMap.gsspec, PMap.gsspec]
    by_cases hb : b' = b
    · subst b'
      simp
      apply setNLessdef
        (fun q => Mem.perm m₁' b q .Cur .Readable ∧ Q b q)
        hbytes ofs (PMap.get b m₁.mem_contents)
          (PMap.get b m₂.mem_contents)
      · intro q haccess hout
        apply hagree.ma_memval b q
        · exact Mem.perm_storebytes_2 m₁ b ofs bytes₁ m₁'
            hstore₁ b q .Cur .Readable haccess.1
        · exact hpreserve b q haccess.2
            (Or.inr (by exact hout))
      · exact ⟨hperm, hq⟩
    · simp only [if_neg hb]
      apply hagree.ma_memval b' i
      · exact Mem.perm_storebytes_2 m₁ b ofs bytes₁ m₁' hstore₁
          b' i .Cur .Readable hperm
      · exact hpreserve b' i hq (Or.inl hb)
  · rw [Mem.nextblock_storebytes m₂ b ofs bytes₂ m₂' hstore₂,
      Mem.nextblock_storebytes m₁ b ofs bytes₁ m₁' hstore₁]
    exact hagree.ma_nextblock

/-- `Deadcodeproof.magree_store_parallel`. -/
theorem magree_store_parallel {m₁ m₂ : Mem} {P Q : locset}
    {chunk : MemoryChunk} {b : Block} {ofs : Int} {v₁ : Val}
    {m₁' : Mem} {v₂ : Val}
    (hagree : magree m₁ m₂ P)
    (hstore₁ : Mem.store chunk m₁ b ofs v₁ = some m₁')
    (hvalue : vagree v₁ v₂ (store_argument chunk))
    (hpreserve : ∀ b' i, Q b' i →
      b' ≠ b ∨ i < ofs ∨ ofs + size_chunk chunk ≤ i → P b' i) :
    ∃ m₂', Mem.store chunk m₂ b ofs v₂ = some m₂' ∧
      magree m₁' m₂' Q := by
  have halign := (Mem.store_valid_access_3 chunk m₁ b ofs v₁ m₁' hstore₁).2
  have hbytes₁ := Mem.store_storebytes m₁ b ofs chunk v₁ m₁' hstore₁
  obtain ⟨m₂', hbytes₂, hagree'⟩ := magree_storebytes_parallel
    hagree hbytes₁ (Q := Q) (by
      intro b' i hq hout
      apply hpreserve b' i hq
      simpa [encode_val_length, size_chunk_conv] using hout)
    (store_argument_sound chunk hvalue)
  exact ⟨m₂', Mem.storebytes_store m₂ b ofs chunk v₂ m₂'
    hbytes₂ halign, hagree'⟩

/-- `Deadcodeproof.magree_storev_parallel`. -/
theorem magree_storev_parallel {m₁ m₂ : Mem} {P Q : locset}
    {chunk : MemoryChunk} {b : Block} {ofs : Ptrofs} {v₁ : Val}
    {m₁' : Mem} {v₂ : Val}
    (hagree : magree m₁ m₂ P)
    (hstore₁ : Mem.storev chunk m₁ (.Vptr b ofs) v₁ = some m₁')
    (hvalue : vagree v₁ v₂ (store_argument chunk))
    (hpreserve : ∀ b' i, Q b' i →
      b' ≠ b ∨ i < POfs.unsigned ofs ∨
        POfs.unsigned ofs + size_chunk chunk ≤ i → P b' i) :
    ∃ m₂', Mem.storev chunk m₂ (.Vptr b ofs) v₂ = some m₂' ∧
      magree m₁' m₂' Q := by
  have hbound : POfs.unsigned ofs + size_chunk chunk ≤ I64.modulus := by
    simp only [Mem.storev] at hstore₁
    split at hstore₁
    · assumption
    · contradiction
  obtain ⟨m₂', hstore₂, hagree'⟩ := magree_store_parallel
    hagree (Mem.storev_store chunk b ofs v₁ m₁ m₁' hstore₁)
      hvalue hpreserve
  refine ⟨m₂', ?_, hagree'⟩
  simpa [Mem.storev, hbound] using hstore₂

/-- `Deadcodeproof.magree_storebytes_left`. -/
theorem magree_storebytes_left {m₁ m₂ : Mem} {P : locset}
    {b : Block} {ofs : Int} {bytes₁ : List Memval} {m₁' : Mem}
    (hagree : magree m₁ m₂ P)
    (hstore₁ : Mem.storebytes m₁ b ofs bytes₁ = some m₁')
    (hdead : ∀ i, ofs ≤ i → i < ofs + bytes₁.length → ¬ P b i) :
    magree m₁' m₂ P := by
  have hunchanged := Mem.storebytes_unchanged_on P hstore₁ hdead
  constructor
  · intro b' i k p hperm
    apply hagree.ma_perm b' i k p
    exact Mem.perm_storebytes_2 m₁ b ofs bytes₁ m₁' hstore₁
      b' i k p hperm
  · intro b' i k p hperm
    rcases hagree.ma_perm_inv b' i k p hperm with hbefore | hnone
    · exact Or.inl (Mem.perm_storebytes_1 m₁ b ofs bytes₁ m₁'
        hstore₁ b' i k p hbefore)
    · exact Or.inr fun hpost => hnone
        (Mem.perm_storebytes_2 m₁ b ofs bytes₁ m₁' hstore₁
          b' i .Max .Nonempty hpost)
  · intro b' i hperm hlive
    have hbefore := Mem.perm_storebytes_2 m₁ b ofs bytes₁ m₁'
      hstore₁ b' i .Cur .Readable hperm
    rw [hunchanged.unchanged_on_contents b' i hlive hbefore]
    exact hagree.ma_memval b' i hbefore hlive
  · rw [Mem.nextblock_storebytes m₁ b ofs bytes₁ m₁' hstore₁]
    exact hagree.ma_nextblock

/-- `Deadcodeproof.magree_store_left`. -/
theorem magree_store_left {m₁ m₂ : Mem} {P : locset}
    {chunk : MemoryChunk} {b : Block} {ofs : Int} {v₁ : Val} {m₁' : Mem}
    (hagree : magree m₁ m₂ P)
    (hstore₁ : Mem.store chunk m₁ b ofs v₁ = some m₁')
    (hdead : ∀ i, ofs ≤ i → i < ofs + size_chunk chunk → ¬ P b i) :
    magree m₁' m₂ P := by
  apply magree_storebytes_left hagree
    (Mem.store_storebytes m₁ b ofs chunk v₁ m₁' hstore₁)
  intro i hlo hhi
  apply hdead i hlo
  simpa [encode_val_length, size_chunk_conv] using hhi

/-- `Deadcodeproof.magree_free`. -/
theorem magree_free {m₁ m₂ : Mem} {P Q : locset}
    {b : Block} {lo hi : Int} {m₁' : Mem}
    (hagree : magree m₁ m₂ P)
    (hfree₁ : Mem.free m₁ b lo hi = some m₁')
    (hpreserve : ∀ b' i, Q b' i →
      b' ≠ b ∨ ¬ (lo ≤ i ∧ i < hi) → P b' i) :
    ∃ m₂', Mem.free m₂ b lo hi = some m₂' ∧
      magree m₁' m₂' Q := by
  have hr₁ := Mem.free_range_perm m₁ b lo hi m₁' hfree₁
  have hr₂ : Mem.range_perm m₂ b lo hi .Cur .Freeable := by
    intro i hirange
    exact hagree.ma_perm b i .Cur .Freeable (hr₁ i hirange)
  obtain ⟨m₂', hfree₂⟩ := Mem.range_perm_free m₂ b lo hi hr₂
  have outside₁ {b' : Block} {i : Int} {k : PermKind} {p : Permission}
      (hperm : Mem.perm m₁' b' i k p) :
      b' ≠ b ∨ i < lo ∨ hi ≤ i := by
    by_cases hb : b' = b
    · subst b'
      by_cases hlo : i < lo
      · exact Or.inr (Or.inl hlo)
      · by_cases hhi : hi ≤ i
        · exact Or.inr (Or.inr hhi)
        · exact False.elim
            (Mem.perm_free_2 m₁ b lo hi m₁' hfree₁ i k p
              ⟨by omega, by omega⟩ hperm)
    · exact Or.inl hb
  have outside₂ {b' : Block} {i : Int} {k : PermKind} {p : Permission}
      (hperm : Mem.perm m₂' b' i k p) :
      b' ≠ b ∨ i < lo ∨ hi ≤ i := by
    by_cases hb : b' = b
    · subst b'
      by_cases hlo : i < lo
      · exact Or.inr (Or.inl hlo)
      · by_cases hhi : hi ≤ i
        · exact Or.inr (Or.inr hhi)
        · exact False.elim
            (Mem.perm_free_2 m₂ b lo hi m₂' hfree₂ i k p
              ⟨by omega, by omega⟩ hperm)
    · exact Or.inl hb
  refine ⟨m₂', hfree₂, ?_⟩
  constructor
  · intro b' i k p hperm
    apply Mem.perm_free_1 m₂ b lo hi m₂' hfree₂ b' i k p
      (outside₁ hperm)
    apply hagree.ma_perm b' i k p
    exact Mem.perm_free_3 m₁ b lo hi m₁' hfree₁ b' i k p hperm
  · intro b' i k p hperm
    have hbefore₂ := Mem.perm_free_3 m₂ b lo hi m₂' hfree₂
      b' i k p hperm
    rcases hagree.ma_perm_inv b' i k p hbefore₂ with hbefore₁ | hnone
    · rcases Mem.perm_free_inv m₁ b lo hi m₁' hfree₁ b' i k p
          hbefore₁ with hin | hpost
      · rcases hin with ⟨rfl, hin⟩
        exact False.elim
          (Mem.perm_free_2 m₂ b' lo hi m₂' hfree₂ i k p hin hperm)
      · exact Or.inl hpost
    · exact Or.inr fun hpost => hnone
        (Mem.perm_free_3 m₁ b lo hi m₁' hfree₁ b' i .Max
          .Nonempty hpost)
  · intro b' i hperm hq
    rw [Mem.free_contents m₁ b lo hi m₁' hfree₁,
      Mem.free_contents m₂ b lo hi m₂' hfree₂]
    apply hagree.ma_memval b' i
    · exact Mem.perm_free_3 m₁ b lo hi m₁' hfree₁ b' i .Cur
        .Readable hperm
    · apply hpreserve b' i hq
      rcases outside₁ hperm with hb | hlo | hhi
      · exact Or.inl hb
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
  · rw [Mem.nextblock_free m₂ b lo hi m₂' hfree₂,
      Mem.nextblock_free m₁ b lo hi m₁' hfree₁]
    exact hagree.ma_nextblock

/-- `Deadcodeproof.magree_valid_access`. -/
theorem magree_valid_access {m₁ m₂ : Mem} {P : locset}
    {chunk : MemoryChunk} {b : Block} {ofs : Int} {p : Permission}
    (hagree : magree m₁ m₂ P)
    (haccess : Mem.valid_access m₁ chunk b ofs p) :
    Mem.valid_access m₂ chunk b ofs p := by
  exact ⟨fun i hi => hagree.ma_perm b i .Cur p (haccess.1 i hi), haccess.2⟩

/-! ## Properties of the need environment -/

/-- `Deadcodeproof.add_need_all_eagree`. -/
theorem add_need_all_eagree {e e' : RTL.regset} {r : reg} {ne : nenv}
    (hagree : eagree e e' (add_need_all r ne)) :
    eagree e e' ne := by
  intro r'
  have h := hagree r'
  unfold add_need_all at h
  rw [NE.gsspec] at h
  by_cases hr : r' = r
  · subst r'
    rw [if_pos rfl] at h
    exact nge_agree (.nothing _) h
  · rw [if_neg hr] at h
    exact h

/-- `Deadcodeproof.add_need_all_lessdef`. -/
theorem add_need_all_lessdef {e e' : RTL.regset} {r : reg} {ne : nenv}
    (hagree : eagree e e' (add_need_all r ne)) :
    Val.lessdef (Regmap.get r e) (Regmap.get r e') := by
  have h := hagree r
  unfold add_need_all at h
  rw [NE.gsspec, if_pos rfl] at h
  exact lessdef_vagree h

/-- `Deadcodeproof.add_need_eagree`. -/
theorem add_need_eagree {e e' : RTL.regset} {r : reg} {nv : nval}
    {ne : nenv} (hagree : eagree e e' (add_need r nv ne)) :
    eagree e e' ne := by
  intro r'
  have h := hagree r'
  unfold add_need at h
  rw [NE.gsspec] at h
  by_cases hr : r' = r
  · subst r'
    rw [if_pos rfl] at h
    exact nge_agree (nge_lub_r nv (NE.get r ne)) h
  · rw [if_neg hr] at h
    exact h

/-- `Deadcodeproof.add_need_vagree`. -/
theorem add_need_vagree {e e' : RTL.regset} {r : reg} {nv : nval}
    {ne : nenv} (hagree : eagree e e' (add_need r nv ne)) :
    vagree (Regmap.get r e) (Regmap.get r e') nv := by
  have h := hagree r
  unfold add_need at h
  rw [NE.gsspec, if_pos rfl] at h
  exact nge_agree (nge_lub_l nv (NE.get r ne)) h

/-- `Deadcodeproof.add_needs_all_eagree`. -/
theorem add_needs_all_eagree (rl : List reg) {e e' : RTL.regset} {ne : nenv}
    (hagree : eagree e e' (add_needs_all rl ne)) :
    eagree e e' ne := by
  induction rl with
  | nil => exact hagree
  | cons r rs ih =>
      exact ih (add_need_all_eagree hagree)

/-- `Deadcodeproof.add_needs_all_lessdef`. -/
theorem add_needs_all_lessdef (rl : List reg) {e e' : RTL.regset} {ne : nenv}
    (hagree : eagree e e' (add_needs_all rl ne)) :
    Val.lessdef_list (e ## rl) (e' ## rl) := by
  induction rl with
  | nil => exact .lessdef_list_nil
  | cons r rs ih =>
      exact .lessdef_list_cons (add_need_all_lessdef hagree)
        (ih (add_need_all_eagree hagree))

/-- `Deadcodeproof.add_needs_eagree`. -/
theorem add_needs_eagree (rl : List reg) (nvl : List nval)
    {e e' : RTL.regset} {ne : nenv}
    (hagree : eagree e e' (add_needs rl nvl ne)) :
    eagree e e' ne := by
  induction rl generalizing nvl with
  | nil => exact hagree
  | cons r rs ih =>
      cases nvl with
      | nil => exact add_needs_all_eagree (r :: rs) hagree
      | cons nv nvs => exact ih nvs (add_need_eagree hagree)

/-- `Deadcodeproof.add_needs_vagree`. -/
theorem add_needs_vagree (rl : List reg) (nvl : List nval)
    {e e' : RTL.regset} {ne : nenv}
    (hagree : eagree e e' (add_needs rl nvl ne)) :
    vagree_list (e ## rl) (e' ## rl) nvl := by
  induction rl generalizing nvl with
  | nil => exact .nil nvl
  | cons r rs ih =>
      cases nvl with
      | nil =>
          exact vagree_lessdef_list
            (add_needs_all_lessdef (r :: rs) hagree) []
      | cons nv nvs =>
          exact .cons (add_need_vagree hagree)
            (ih nvs (add_need_eagree hagree))

/-- `Deadcodeproof.add_ros_need_eagree`. -/
theorem add_ros_need_eagree {e e' : RTL.regset} {ros : Sum reg Ident}
    {ne : nenv} (hagree : eagree e e' (add_ros_need_all ros ne)) :
    eagree e e' ne := by
  cases ros with
  | inl r => exact add_need_all_eagree hagree
  | inr id => exact hagree

/-- `Deadcodeproof.eagree_init_regs`. -/
theorem eagree_init_regs (rl : List reg) {vl₁ vl₂ : List Val} (ne : nenv)
    (hless : Val.lessdef_list vl₁ vl₂) :
    eagree (RTL.init_regs vl₁ rl) (RTL.init_regs vl₂ rl) ne := by
  induction rl generalizing vl₁ vl₂ ne with
  | nil =>
      simpa [RTL.init_regs] using
        (eagree_same (Regmap.init .Vundef) ne)
  | cons r rs ih =>
      cases hless with
      | lessdef_list_nil =>
          simpa [RTL.init_regs] using
            (eagree_same (Regmap.init .Vundef) ne)
      | lessdef_list_cons hhead htail =>
          apply eagree_update
          · exact vagree_lessdef _ hhead
          · exact ih (NE.set r .Nothing ne) htail

/-! ## Basic properties of the translation -/

section Preservation

variable [CompilerOptions]
variable (prog tprog : RTL.program)
variable (TRANSF : match_prog prog tprog)
include TRANSF

private abbrev ge := Genv.globalenv prog
private abbrev tge := Genv.globalenv tprog

/-- `Deadcodeproof.symbols_preserved`. -/
theorem symbols_preserved (id : Ident) :
    Genv.find_symbol (tge tprog) id = Genv.find_symbol (ge prog) id := by
  exact (Genv.globalenvs_match
    (fun cu f tf =>
      Deadcode.transf_fundef (prog_defmap cu) (romem_for cu) f = .ok tf)
    Eq prog prog tprog TRANSF).mge_symb id

/-- `Deadcodeproof.senv_preserved`. -/
theorem senv_preserved :
    Senv.equiv (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog)) := by
  exact Genv.senv_match
    (fun cu f tf =>
      Deadcode.transf_fundef (prog_defmap cu) (romem_for cu) f = .ok tf)
    Eq prog prog tprog TRANSF

/-- `Deadcodeproof.functions_translated`. -/
theorem functions_translated {v : Val} {f : RTL.fundef}
    (hfind : Genv.find_funct (ge prog) v = some f) :
    ∃ cunit tf,
      Genv.find_funct (tge tprog) v = some tf ∧
      Deadcode.transf_fundef (prog_defmap cunit) (romem_for cunit) f = .ok tf ∧
      linkorder cunit prog := by
  exact Genv.find_funct_match
    (fun cu f tf =>
      Deadcode.transf_fundef (prog_defmap cu) (romem_for cu) f = .ok tf)
    Eq prog TRANSF hfind

/-- `Deadcodeproof.function_ptr_translated`. -/
theorem function_ptr_translated {b : Block} {f : RTL.fundef}
    (hfind : Genv.find_funct_ptr (ge prog) b = some f) :
    ∃ cunit tf,
      Genv.find_funct_ptr (tge tprog) b = some tf ∧
      Deadcode.transf_fundef (prog_defmap cunit) (romem_for cunit) f = .ok tf ∧
      linkorder cunit prog := by
  exact Genv.find_funct_ptr_match
    (fun cu f tf =>
      Deadcode.transf_fundef (prog_defmap cu) (romem_for cu) f = .ok tf)
    Eq prog TRANSF hfind

omit TRANSF in
/-- `Deadcodeproof.sig_function_translated`. -/
theorem sig_function_translated (dm : defmap) (rm : romem)
    {f tf : RTL.fundef}
    (htrans : Deadcode.transf_fundef dm rm f = .ok tf) :
    RTL.funsig tf = RTL.funsig f := by
  cases f with
  | External ef =>
      simp [Deadcode.transf_fundef, LCC.transf_partial_fundef] at htrans
      cases htrans
      rfl
  | Internal fn =>
      simp only [Deadcode.transf_fundef, LCC.transf_partial_fundef] at htrans
      cases ht : Deadcode.transf_function dm rm fn with
      | error msg => simp [ht] at htrans
      | ok tfn =>
          simp only [ht] at htrans
          cases htrans
          unfold Deadcode.transf_function at ht
          cases ha : Deadcode.analyze fn dm (ValueAnalysis.analyze rm fn) with
          | none => simp [ha] at ht
          | some an =>
              simp only [ha] at ht
              cases ht
              rfl

omit TRANSF in
/-- `Deadcodeproof.stacksize_translated`. -/
theorem stacksize_translated (dm : defmap) (rm : romem)
    {f tf : RTL.Function}
    (htrans : Deadcode.transf_function dm rm f = .ok tf) :
    tf.fn_stacksize = f.fn_stacksize := by
  unfold Deadcode.transf_function at htrans
  cases ha : Deadcode.analyze f dm (ValueAnalysis.analyze rm f) with
  | none => simp [ha] at htrans
  | some an =>
      simp only [ha] at htrans
      cases htrans
      rfl

/-- `Deadcodeproof.vanalyze`. -/
def vanalyze (cunit : RTL.program) (f : RTL.Function) : PMap.t VA.t :=
  ValueAnalysis.analyze (romem_for cunit) f

omit TRANSF in
/-- `Deadcodeproof.transf_function_at`. -/
theorem transf_function_at (cunit : RTL.program) {f tf : RTL.Function}
    {an : PMap.t NA.t} {pc : node} {instr : RTL.Instruction}
    (htrans : Deadcode.transf_function (prog_defmap cunit)
      (romem_for cunit) f = .ok tf)
    (hanalyze : Deadcode.analyze f (prog_defmap cunit) (vanalyze cunit f) =
      some an)
    (hcode : PTree.get pc f.fn_code = some instr) :
    PTree.get pc tf.fn_code =
      some (Deadcode.transf_instr (prog_defmap cunit) (vanalyze cunit f)
        an pc instr) := by
  have ha : Deadcode.analyze f (prog_defmap cunit)
      (ValueAnalysis.analyze (romem_for cunit) f) = some an := by
    simpa [vanalyze] using hanalyze
  simp only [Deadcode.transf_function] at htrans
  rw [ha] at htrans
  cases htrans
  rw [PTree.gmap, hcode]
  rfl

omit TRANSF [CompilerOptions] in
/-- `Deadcodeproof.is_dead_sound_1`. -/
theorem is_dead_sound_1 {nv : nval} (hdead : is_dead nv = true) :
    nv = .Nothing := by
  cases nv <;> simp [is_dead] at hdead ⊢

omit TRANSF [CompilerOptions] in
/-- `Deadcodeproof.is_dead_sound_2`. -/
theorem is_dead_sound_2 {nv : nval} (hdead : is_dead nv = false) :
    nv ≠ .Nothing := by
  intro heq
  subst nv
  simp [is_dead] at hdead

omit TRANSF [CompilerOptions] in
/-- `Deadcodeproof.is_int_zero_sound`. -/
theorem is_int_zero_sound {nv : nval} (hzero : is_int_zero nv = true) :
    nv = .I I32.zero := by
  cases nv with
  | Nothing => simp [is_int_zero] at hzero
  | I mask =>
      by_cases heq : mask = I32.zero
      · subst mask
        rfl
      · rw [show is_int_zero (.I mask) = I32.eq mask I32.zero from rfl,
          I32.eq_false mask I32.zero heq] at hzero
        contradiction
  | L mask => simp [is_int_zero] at hzero
  | All => simp [is_int_zero] at hzero

omit TRANSF [CompilerOptions] in
private theorem lessdef_eq_of_ne_undef {v v' : Val} (hne : v ≠ .Vundef)
    (hless : Val.lessdef v v') : v = v' := by
  cases hless with
  | lessdef_refl => rfl
  | lessdef_undef => exact (hne rfl).elim

/-- `Deadcodeproof.find_function_translated`. -/
theorem find_function_translated {ros : Sum reg Ident} {rs trs : RTL.regset}
    {fd : RTL.fundef} {ne : nenv}
    (hfind : RTL.find_function (ge prog) ros rs = some fd)
    (hagree : eagree rs trs (add_ros_need_all ros ne)) :
    ∃ cunit tfd,
      RTL.find_function (tge tprog) ros trs = some tfd ∧
      Deadcode.transf_fundef (prog_defmap cunit) (romem_for cunit) fd = .ok tfd ∧
      linkorder cunit prog := by
  cases ros with
  | inl r =>
      simp only [RTL.find_function] at hfind ⊢
      have hless := add_need_all_lessdef hagree
      have hdefined : Regmap.get r rs ≠ .Vundef := by
        intro hu
        rw [hu] at hfind
        simp [Genv.find_funct] at hfind
      have heq := lessdef_eq_of_ne_undef hdefined hless
      rw [← heq]
      exact functions_translated prog tprog TRANSF hfind
  | inr id =>
      simp only [RTL.find_function] at hfind ⊢
      rw [symbols_preserved prog tprog TRANSF id]
      cases hs : Genv.find_symbol (ge prog) id with
      | none => simp [hs] at hfind
      | some b =>
          rw [hs] at hfind
          exact function_ptr_translated prog tprog TRANSF hfind

/-! ## Semantic invariant -/

omit TRANSF in
/-- `Deadcodeproof.match_stackframes`. -/
inductive match_stackframes : RTL.Stackframe → RTL.Stackframe → Prop where
  | match_stackframes_intro
      (res : reg) (f : RTL.Function) (sp : Block) (pc : node)
      (e : RTL.regset) (tf : RTL.Function) (te : RTL.regset)
      (cunit : RTL.program) (an : PMap.t NA.t)
      (hlink : linkorder cunit prog)
      (hfun : Deadcode.transf_function (prog_defmap cunit)
        (romem_for cunit) f = .ok tf)
      (hanalyze : Deadcode.analyze f (prog_defmap cunit)
        (vanalyze cunit f) = some an)
      (hres : ∀ v tv, Val.lessdef v tv →
        eagree (e # res <- v) (te # res <- tv)
          (Deadcode.transfer f (prog_defmap cunit) (vanalyze cunit f) pc
            (PMap.get pc an)).1) :
      match_stackframes
        (.Stackframe res f (.Vptr sp POfs.zero) pc e)
        (.Stackframe res tf (.Vptr sp POfs.zero) pc te)

omit TRANSF in
/-- `Deadcodeproof.match_states`. -/
inductive match_states : RTL.State → RTL.State → Prop where
  | match_regular_states
      (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block) (pc : node)
      (e : RTL.regset) (m : Mem) (ts : List RTL.Stackframe)
      (tf : RTL.Function) (te : RTL.regset) (tm : Mem)
      (cunit : RTL.program) (an : PMap.t NA.t)
      (hstacks : ListForall2 (match_stackframes prog) s ts)
      (hlink : linkorder cunit prog)
      (hfun : Deadcode.transf_function (prog_defmap cunit)
        (romem_for cunit) f = .ok tf)
      (hanalyze : Deadcode.analyze f (prog_defmap cunit)
        (vanalyze cunit f) = some an)
      (henv : eagree e te
        (Deadcode.transfer f (prog_defmap cunit) (vanalyze cunit f) pc
          (PMap.get pc an)).1)
      (hmem : magree m tm
        (nlive (ge prog) sp
          (Deadcode.transfer f (prog_defmap cunit) (vanalyze cunit f) pc
            (PMap.get pc an)).2)) :
      match_states
        (.State s f (.Vptr sp POfs.zero) pc e m)
        (.State ts tf (.Vptr sp POfs.zero) pc te tm)
  | match_call_states
      (s : List RTL.Stackframe) (f : RTL.fundef) (args : List Val) (m : Mem)
      (ts : List RTL.Stackframe) (tf : RTL.fundef) (targs : List Val)
      (tm : Mem) (cunit : RTL.program)
      (hstacks : ListForall2 (match_stackframes prog) s ts)
      (hlink : linkorder cunit prog)
      (hfun : Deadcode.transf_fundef (prog_defmap cunit)
        (romem_for cunit) f = .ok tf)
      (hargs : Val.lessdef_list args targs)
      (hmem : Mem.extends m tm) :
      match_states (.Callstate s f args m) (.Callstate ts tf targs tm)
  | match_return_states
      (s : List RTL.Stackframe) (v : Val) (m : Mem)
      (ts : List RTL.Stackframe) (tv : Val) (tm : Mem)
      (hstacks : ListForall2 (match_stackframes prog) s ts)
      (hres : Val.lessdef v tv) (hmem : Mem.extends m tm) :
      match_states (.Returnstate s v m) (.Returnstate ts tv tm)

/-! ### CFG successors -/

omit TRANSF in
/-- `Deadcodeproof.analyze_successors`. -/
theorem analyze_successors (cunit : RTL.program) (f : RTL.Function)
    (an : PMap.t NA.t) (pc : node) (instr : RTL.Instruction) (pc' : node)
    (hanalyze : Deadcode.analyze f (prog_defmap cunit)
      (vanalyze cunit f) = some an)
    (hcode : PTree.get pc f.fn_code = some instr)
    (hsucc : pc' ∈ successors_instr instr) :
    NA.ge (PMap.get pc an)
      (Deadcode.transfer f (prog_defmap cunit) (vanalyze cunit f) pc'
        (PMap.get pc' an)) := by
  apply BackwardDataflowSolver.fixpoint_solution
    (sigma := NodeSetBackward) f.fn_code successors_instr
    (Deadcode.transfer f (prog_defmap cunit) (vanalyze cunit f))
    an pc instr pc' hanalyze hcode hsucc
  intro n a hnone
  unfold Deadcode.transfer
  rw [hnone]
  exact NA.eq_refl NA.bot

omit TRANSF in
/-- `Deadcodeproof.match_succ_states`. -/
theorem match_succ_states
    (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block) (pc : node)
    (e : RTL.regset) (m : Mem) (ts : List RTL.Stackframe)
    (tf : RTL.Function) (te : RTL.regset) (tm : Mem) (an : PMap.t NA.t)
    (pc' : node) (cunit : RTL.program) (instr : RTL.Instruction)
    (ne : nenv) (nm : nmem)
    (hlink : linkorder cunit prog)
    (hstacks : ListForall2 (match_stackframes prog) s ts)
    (hfun : Deadcode.transf_function (prog_defmap cunit)
      (romem_for cunit) f = .ok tf)
    (hanalyze : Deadcode.analyze f (prog_defmap cunit)
      (vanalyze cunit f) = some an)
    (hinstr : PTree.get pc f.fn_code = some instr)
    (hsucc : pc' ∈ successors_instr instr)
    (hanpc : PMap.get pc an = (ne, nm))
    (henv : eagree e te ne)
    (hmem : magree m tm (nlive (ge prog) sp nm)) :
    match_states prog
      (.State s f (.Vptr sp POfs.zero) pc' e m)
      (.State ts tf (.Vptr sp POfs.zero) pc' te tm) := by
  have hge := analyze_successors cunit f an pc instr pc'
    hanalyze hinstr hsucc
  rw [hanpc] at hge
  exact .match_regular_states s f sp pc' e m ts tf te tm cunit an
    hstacks hlink hfun hanalyze (eagree_ge henv hge.1)
    (magree_monotone hmem (fun b ofs hlive =>
      hge.2 (ge prog) sp b ofs hlive))

/-! ### Builtin arguments and results -/

omit TRANSF [CompilerOptions] in
/-- `Deadcodeproof.eagree_set_res`. -/
theorem eagree_set_res (e₁ e₂ : RTL.regset) (v₁ v₂ : Val)
    (res : BuiltinRes reg) (ne : nenv)
    (hless : Val.lessdef v₁ v₂)
    (hagree : eagree e₁ e₂ (kill_builtin_res res ne)) :
    eagree (regmap_setres res v₁ e₁) (regmap_setres res v₂ e₂) ne := by
  cases res with
  | BR r =>
      exact eagree_update (vagree_lessdef (nreg ne r) hless) hagree
  | BR_none => exact hagree
  | BR_splitlong hi lo => exact hagree

omit TRANSF [CompilerOptions] in
/-- `Deadcodeproof.transfer_builtin_arg_sound`. -/
theorem transfer_builtin_arg_sound
    (bc : block_classification) (e e' : RTL.regset) (sp : Block)
    (m m' : Mem) (a : BuiltinArg reg) (v : Val)
    (heval : EvalBuiltinArg (Genv.to_senv (ge prog))
      (fun r => e # r) (.Vptr sp POfs.zero) m a v) :
    ∀ (nv : nval) (ne₁ : nenv) (nm₁ : nmem) (ne₂ : nenv) (nm₂ : nmem),
      transfer_builtin_arg nv (ne₁, nm₁) a = (ne₂, nm₂) →
      eagree e e' ne₂ → magree m m' (nlive (ge prog) sp nm₂) →
      genv_match bc (ge prog) → bc sp = .BCstack →
      ∃ v',
        EvalBuiltinArg (Genv.to_senv (ge prog))
          (fun r => e' # r) (.Vptr sp POfs.zero) m' a v' ∧
        vagree v v' nv ∧ eagree e e' ne₁ ∧
        magree m m' (nlive (ge prog) sp nm₁) := by
  induction heval with
  | eval_BA x =>
      intro nv ne₁ nm₁ ne₂ nm₂ htrans henv hmem hgenv hsp
      simp only [transfer_builtin_arg] at htrans
      cases htrans
      exact ⟨e' # x, .eval_BA x, add_need_vagree henv,
        add_need_eagree henv, hmem⟩
  | eval_BA_int n =>
      intro nv ne₁ nm₁ ne₂ nm₂ htrans henv hmem hgenv hsp
      simp only [transfer_builtin_arg] at htrans
      cases htrans
      exact ⟨.Vint n, .eval_BA_int n, vagree_same _ _, henv, hmem⟩
  | eval_BA_long n =>
      intro nv ne₁ nm₁ ne₂ nm₂ htrans henv hmem hgenv hsp
      simp only [transfer_builtin_arg] at htrans
      cases htrans
      exact ⟨.Vlong n, .eval_BA_long n, vagree_same _ _, henv, hmem⟩
  | eval_BA_float n =>
      intro nv ne₁ nm₁ ne₂ nm₂ htrans henv hmem hgenv hsp
      simp only [transfer_builtin_arg] at htrans
      cases htrans
      exact ⟨.Vfloat n, .eval_BA_float n, vagree_same _ _, henv, hmem⟩
  | eval_BA_single n =>
      intro nv ne₁ nm₁ ne₂ nm₂ htrans henv hmem hgenv hsp
      simp only [transfer_builtin_arg] at htrans
      cases htrans
      exact ⟨.Vsingle n, .eval_BA_single n, vagree_same _ _, henv, hmem⟩
  | eval_BA_loadstack chunk ofs value hload =>
      intro nv ne₁ nm₁ ne₂ nm₂ htrans henv hmem hgenv hsp
      simp only [transfer_builtin_arg] at htrans
      cases htrans
      have hload' : Mem.loadv chunk m (.Vptr sp ofs) = some value := by
        simpa [Val.offset_ptr, POfs.add_commut, POfs.add_zero] using hload
      obtain ⟨value', hloadTarget, hless⟩ := magree_loadv hmem hload' (by
        intro i hlo hhi
        apply nlive_add (ge := ge prog) (sp := sp) hgenv hsp
          (.pmatch_stk hsp)
        exact ⟨hlo, hhi⟩)
      refine ⟨value', ?_, vagree_lessdef nv hless, henv, ?_⟩
      · exact .eval_BA_loadstack chunk ofs value' (by
          simpa [Val.offset_ptr, POfs.add_commut, POfs.add_zero] using
            hloadTarget)
      · exact magree_monotone hmem (fun b i hlive =>
          incl_nmem_add (ge := ge prog) (sp := sp) (.Stk ofs)
            (size_chunk chunk) hlive)
  | eval_BA_addrstack ofs =>
      intro nv ne₁ nm₁ ne₂ nm₂ htrans henv hmem hgenv hsp
      simp only [transfer_builtin_arg] at htrans
      cases htrans
      exact ⟨Val.offset_ptr (.Vptr sp POfs.zero) ofs,
        .eval_BA_addrstack ofs, vagree_same _ _, henv, hmem⟩
  | eval_BA_loadglobal chunk id ofs value hload =>
      intro nv ne₁ nm₁ ne₂ nm₂ htrans henv hmem hgenv hsp
      simp only [transfer_builtin_arg] at htrans
      cases htrans
      cases hsymbol : Genv.find_symbol (ge prog) id with
      | none =>
          simp [Senv.symbol_address, Genv.to_senv, hsymbol, Mem.loadv] at hload
      | some b =>
          have hload' : Mem.loadv chunk m (.Vptr b ofs) = some value := by
            simpa [Senv.symbol_address, Genv.to_senv, hsymbol] using hload
          obtain ⟨value', hloadTarget, hless⟩ := magree_loadv hmem hload' (by
            intro i hlo hhi
            apply nlive_add (ge := ge prog) (sp := sp) hgenv hsp
              (.pmatch_gl id ((hgenv.1 id b).mp hsymbol))
            exact ⟨hlo, hhi⟩)
          refine ⟨value', ?_, vagree_lessdef nv hless, henv, ?_⟩
          · exact .eval_BA_loadglobal chunk id ofs value' (by
              simpa [Senv.symbol_address, Genv.to_senv, hsymbol] using
                hloadTarget)
          · exact magree_monotone hmem (fun b' i hlive =>
              incl_nmem_add (ge := ge prog) (sp := sp) (.Gl id ofs)
                (size_chunk chunk) hlive)
  | eval_BA_addrglobal id ofs =>
      intro nv ne₁ nm₁ ne₂ nm₂ htrans henv hmem hgenv hsp
      simp only [transfer_builtin_arg] at htrans
      cases htrans
      exact ⟨Senv.symbol_address (Genv.to_senv (ge prog)) id ofs,
        .eval_BA_addrglobal id ofs, vagree_same _ _, henv, hmem⟩
  | eval_BA_splitlong hi lo vhi vlo hhi hlo ihhi ihlo =>
      intro nv ne₁ nm₁ ne₂ nm₂ htrans henv hmem hgenv hsp
      simp only [transfer_builtin_arg] at htrans
      cases hinter : transfer_builtin_arg .All (ne₁, nm₁) hi with
      | mk ne' nm' =>
          rw [hinter] at htrans
          obtain ⟨vlo', hevalLo, hagreeLo, henv', hmem'⟩ :=
            ihlo .All ne' nm' ne₂ nm₂ htrans henv hmem hgenv hsp
          obtain ⟨vhi', hevalHi, hagreeHi, henv₁, hmem₁⟩ :=
            ihhi .All ne₁ nm₁ ne' nm' hinter henv' hmem' hgenv hsp
          exact ⟨Val.longofwords vhi' vlo',
            .eval_BA_splitlong hi lo vhi' vlo' hevalHi hevalLo,
            vagree_lessdef nv (Val.longofwords_lessdef vhi vlo vhi' vlo'
              (lessdef_vagree hagreeHi) (lessdef_vagree hagreeLo)),
            henv₁, hmem₁⟩
  | eval_BA_addptr a₁ a₂ v₁ v₂ heval₁ heval₂ ih₁ ih₂ =>
      intro nv ne₁ nm₁ ne₂ nm₂ htrans henv hmem hgenv hsp
      simp only [transfer_builtin_arg] at htrans
      cases hinter : transfer_builtin_arg .All (ne₁, nm₁) a₁ with
      | mk ne' nm' =>
          rw [hinter] at htrans
          obtain ⟨v₂', heval₂', hagree₂, henv', hmem'⟩ :=
            ih₂ .All ne' nm' ne₂ nm₂ htrans henv hmem hgenv hsp
          obtain ⟨v₁', heval₁', hagree₁, henv₁, hmem₁⟩ :=
            ih₁ .All ne₁ nm₁ ne' nm' hinter henv' hmem' hgenv hsp
          refine ⟨if Archi.ptr64 then Val.addl v₁' v₂'
              else Val.add v₁' v₂',
            .eval_BA_addptr a₁ a₂ v₁' v₂' heval₁' heval₂', ?_,
            henv₁, hmem₁⟩
          apply vagree_lessdef nv
          cases hptr : Archi.ptr64
          · exact Val.add_lessdef v₁ v₁' v₂ v₂'
              (lessdef_vagree hagree₁) (lessdef_vagree hagree₂)
          · exact Val.addl_lessdef v₁ v₁' v₂ v₂'
              (lessdef_vagree hagree₁) (lessdef_vagree hagree₂)

omit TRANSF [CompilerOptions] in
/-- `Deadcodeproof.transfer_builtin_args_sound`. -/
theorem transfer_builtin_args_sound
    (e : RTL.regset) (sp : Block) (m : Mem) (e' : RTL.regset) (m' : Mem)
    (bc : block_classification) (al : List (BuiltinArg reg)) (vl : List Val)
    (heval : EvalBuiltinArgs (Genv.to_senv (ge prog))
      (fun r => e # r) (.Vptr sp POfs.zero) m al vl) :
    ∀ (ne₁ : nenv) (nm₁ : nmem) (ne₂ : nenv) (nm₂ : nmem),
      transfer_builtin_args (ne₁, nm₁) al = (ne₂, nm₂) →
      eagree e e' ne₂ → magree m m' (nlive (ge prog) sp nm₂) →
      genv_match bc (ge prog) → bc sp = .BCstack →
      ∃ vl',
        EvalBuiltinArgs (Genv.to_senv (ge prog))
          (fun r => e' # r) (.Vptr sp POfs.zero) m' al vl' ∧
        Val.lessdef_list vl vl' ∧ eagree e e' ne₁ ∧
        magree m m' (nlive (ge prog) sp nm₁) := by
  induction heval with
  | nil =>
      intro ne₁ nm₁ ne₂ nm₂ htrans henv hmem hgenv hsp
      simp only [transfer_builtin_args, List.foldl_nil] at htrans
      cases htrans
      exact ⟨[], .nil, .lessdef_list_nil, henv, hmem⟩
  | cons ha ht ih =>
      intro ne₁ nm₁ ne₂ nm₂ htrans henv hmem hgenv hsp
      simp only [transfer_builtin_args, List.foldl_cons] at htrans
      cases hinter : transfer_builtin_arg .All (ne₁, nm₁) _ with
      | mk ne' nm' =>
          rw [hinter] at htrans
          obtain ⟨vl', hevalTail, hlessTail, henv', hmem'⟩ :=
            ih ne' nm' ne₂ nm₂ htrans henv hmem hgenv hsp
          obtain ⟨v', hevalHead, hagreeHead, henv₁, hmem₁⟩ :=
            transfer_builtin_arg_sound prog bc e e' sp m m' _ _ ha
              .All ne₁ nm₁ ne' nm' hinter henv' hmem' hgenv hsp
          exact ⟨v' :: vl', .cons hevalHead hevalTail,
            .lessdef_list_cons (lessdef_vagree hagreeHead) hlessTail,
            henv₁, hmem₁⟩

/-- `Deadcodeproof.can_eval_builtin_arg`. -/
theorem can_eval_builtin_arg
    (sp : Block) (e : RTL.regset) (m : Mem) (e' : RTL.regset) (m' : Mem)
    (P : locset) (hagree : magree m m' P) (a : BuiltinArg reg) (v : Val)
    (heval : EvalBuiltinArg (Genv.to_senv (ge prog))
      (fun r => e # r) (.Vptr sp POfs.zero) m a v) :
    ∃ v', EvalBuiltinArg (Genv.to_senv (tge tprog))
      (fun r => e' # r) (.Vptr sp POfs.zero) m' a v' := by
  have hload : ∀ chunk addr value,
      Mem.loadv chunk m addr = some value →
      ∃ value', Mem.loadv chunk m' addr = some value' := by
    intro chunk addr value hs
    cases addr with
    | Vptr b ofs =>
        have hbound : POfs.unsigned ofs + size_chunk chunk ≤ I64.modulus := by
          simp only [Mem.loadv] at hs
          split at hs
          · assumption
          · contradiction
        have hsource := Mem.loadv_load chunk b ofs value m hs
        have hvalid := Mem.load_valid_access m chunk b (POfs.unsigned ofs)
          value hsource
        obtain ⟨value', htarget⟩ := Mem.valid_access_load m' chunk b
          (POfs.unsigned ofs) (magree_valid_access hagree hvalid)
        refine ⟨value', ?_⟩
        simpa [Mem.loadv, hbound] using htarget
    | Vundef | Vint _ | Vlong _ | Vfloat _ | Vsingle _ =>
        simp [Mem.loadv] at hs
  have hsymbols : ∀ id,
      Genv.find_symbol (tge tprog) id = Genv.find_symbol (ge prog) id :=
    symbols_preserved prog tprog TRANSF
  induction heval with
  | eval_BA x => exact ⟨e' # x, .eval_BA x⟩
  | eval_BA_int n => exact ⟨.Vint n, .eval_BA_int n⟩
  | eval_BA_long n => exact ⟨.Vlong n, .eval_BA_long n⟩
  | eval_BA_float n => exact ⟨.Vfloat n, .eval_BA_float n⟩
  | eval_BA_single n => exact ⟨.Vsingle n, .eval_BA_single n⟩
  | eval_BA_loadstack chunk ofs value hs =>
      obtain ⟨value', hs'⟩ := hload chunk
        (Val.offset_ptr (.Vptr sp POfs.zero) ofs) value hs
      exact ⟨value', .eval_BA_loadstack chunk ofs value' hs'⟩
  | eval_BA_addrstack ofs =>
      exact ⟨Val.offset_ptr (.Vptr sp POfs.zero) ofs, .eval_BA_addrstack ofs⟩
  | eval_BA_loadglobal chunk id ofs value hs =>
      obtain ⟨value', hs'⟩ := hload chunk
        (Senv.symbol_address (Genv.to_senv (ge prog)) id ofs) value hs
      refine ⟨value', .eval_BA_loadglobal chunk id ofs value' ?_⟩
      simpa [Senv.symbol_address, Genv.to_senv, hsymbols id] using hs'
  | eval_BA_addrglobal id ofs =>
      exact ⟨Senv.symbol_address (Genv.to_senv (tge tprog)) id ofs,
        .eval_BA_addrglobal id ofs⟩
  | eval_BA_splitlong hi lo vhi vlo hhi hlo ihhi ihlo =>
      obtain ⟨vhi', hevalHi⟩ := ihhi
      obtain ⟨vlo', hevalLo⟩ := ihlo
      exact ⟨Val.longofwords vhi' vlo',
        .eval_BA_splitlong hi lo vhi' vlo' hevalHi hevalLo⟩
  | eval_BA_addptr a₁ a₂ v₁ v₂ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨v₁', heval₁⟩ := ih₁
      obtain ⟨v₂', heval₂⟩ := ih₂
      exact ⟨if Archi.ptr64 then Val.addl v₁' v₂' else Val.add v₁' v₂',
        .eval_BA_addptr a₁ a₂ v₁' v₂' heval₁ heval₂⟩

/-- `Deadcodeproof.can_eval_builtin_args`. -/
theorem can_eval_builtin_args
    (sp : Block) (e : RTL.regset) (m : Mem) (e' : RTL.regset) (m' : Mem)
    (P : locset) (hagree : magree m m' P)
    (al : List (BuiltinArg reg)) (vl : List Val)
    (heval : EvalBuiltinArgs (Genv.to_senv (ge prog))
      (fun r => e # r) (.Vptr sp POfs.zero) m al vl) :
    ∃ vl', EvalBuiltinArgs (Genv.to_senv (tge tprog))
      (fun r => e' # r) (.Vptr sp POfs.zero) m' al vl' := by
  induction heval with
  | nil => exact ⟨[], .nil⟩
  | cons ha ht ih =>
      obtain ⟨v', ha'⟩ := can_eval_builtin_arg prog tprog TRANSF
        sp e m e' m' P hagree _ _ ha
      obtain ⟨vl', ht'⟩ := ih
      exact ⟨v' :: vl', .cons ha' ht'⟩

omit TRANSF [CompilerOptions] in
/-- `Deadcodeproof.transf_volatile_store`. -/
theorem transf_volatile_store
    (v₁ v₂ v₁' v₂' : Val) (m tm : Mem) (chunk : MemoryChunk)
    (sp : Block) (nm : nmem) (t : Trace) (v : Val) (m' : Mem)
    (hstore : VolatileStoreSem chunk (Genv.to_senv (ge prog))
      [v₁, v₂] m t v m')
    (haddr : Val.lessdef v₁ v₁')
    (hvalue : vagree v₂ v₂' (store_argument chunk))
    (hagree : magree m tm (nlive (ge prog) sp nm)) :
    v = .Vundef ∧
      ∃ tm',
        VolatileStoreSem chunk (Genv.to_senv (ge prog))
          [v₁', v₂'] tm t .Vundef tm' ∧
        magree m' tm' (nlive (ge prog) sp nm) := by
  cases hstore with
  | intro b ofs _ value _ _ hvolatile =>
      have haddrEq : (.Vptr b ofs : Val) = v₁' :=
        lessdef_eq_of_ne_undef (by simp) haddr
      subst v₁'
      constructor
      · rfl
      · cases hvolatile with
        | volatile_store_vol id ev sourceValue hvol hfind hmatch =>
            refine ⟨tm, .intro b ofs tm v₂' _ tm ?_, hagree⟩
            exact .volatile_store_vol chunk tm b ofs id ev v₂' hvol hfind
              (eventval_match_lessdef hmatch
                (store_argument_load_result chunk hvalue))
        | volatile_store_nonvol sourceValue targetMem hvol hwrite =>
            obtain ⟨tm', hwrite', hagree'⟩ := magree_storev_parallel
              hagree hwrite hvalue (fun _ _ hlive _ => hlive)
            refine ⟨tm', .intro b ofs tm v₂' _ tm' ?_, hagree'⟩
            exact .volatile_store_nonvol chunk tm b ofs v₂' tm' hvol hwrite'

omit TRANSF [CompilerOptions] in
/-- `Deadcodeproof.eagree_set_undef`. -/
theorem eagree_set_undef (e₁ e₂ : RTL.regset) (ne : nenv) (r : reg)
    (hagree : eagree e₁ e₂ ne) :
    eagree (e₁ # r <- .Vundef) e₂ ne := by
  intro r'
  by_cases heq : r' = r
  · subst r'
    simp only [Regmap.gsspec, if_pos]
    exact vagree_lessdef _ (.lessdef_undef _)
  · simpa [Regmap.gsspec, heq] using hagree r'

/-! ### Preservation of external calls -/

/-- `Deadcodeproof.transf_external_call`. -/
theorem transf_external_call [ExternalCalls]
    (e : RTL.regset) (sp : Block) (m : Mem) (args : List (BuiltinArg reg))
    (vargs : List Val) (ef : ExternalFunction) (t : Trace) (vres : Val)
    (m' : Mem) (res : BuiltinRes reg) (ne₂ : nenv) (nm₂ : nmem)
    (ne₁ : nenv) (nm₁ : nmem) (bc : block_classification)
    (te : RTL.regset) (tm : Mem)
    (hargs : EvalBuiltinArgs (Genv.to_senv (ge prog))
      (fun r => e # r) (.Vptr sp POfs.zero) m args vargs)
    (hcall : external_call ef (Genv.to_senv (ge prog))
      vargs m t vres m')
    (htransfer : transfer_builtin_args
      (kill_builtin_res res ne₂, nmem_all) args = (ne₁, nm₁))
    (henv : eagree e te ne₁)
    (hmem : magree m tm (nlive (ge prog) sp nm₁))
    (hgenv : genv_match bc (ge prog)) (hsp : bc sp = .BCstack) :
    ∃ tvargs tvres tm',
      EvalBuiltinArgs (Genv.to_senv (tge tprog))
        (fun r => te # r) (.Vptr sp POfs.zero) tm args tvargs ∧
      external_call ef (Genv.to_senv (tge tprog))
        tvargs tm t tvres tm' ∧
      eagree (regmap_setres res vres e) (regmap_setres res tvres te) ne₂ ∧
      magree m' tm' (nlive (ge prog) sp nm₂) := by
  obtain ⟨tvargs, hargsSource, hargsLess, henvKilled, hmemAll⟩ :=
    transfer_builtin_args_sound prog e sp m te tm bc args vargs hargs
      (kill_builtin_res res ne₂) nmem_all ne₁ nm₁ htransfer
      henv hmem hgenv hsp
  have hext : Mem.extends m tm :=
    magree_extends (fun b ofs => nlive_all (ge prog) sp b ofs) hmemAll
  obtain ⟨tvres, tm', hcallSource, hresLess, hmext, _⟩ :=
    external_call_mem_extends ef (Genv.to_senv (ge prog))
      vargs m t vres m' tm tvargs hcall hext hargsLess
  have hargsTarget : EvalBuiltinArgs (Genv.to_senv (tge tprog))
      (fun r => te # r) (.Vptr sp POfs.zero) tm args tvargs :=
    eval_builtin_args_preserved (symbols_preserved prog tprog TRANSF)
      hargsSource
  have hcallTarget : external_call ef (Genv.to_senv (tge tprog))
      tvargs tm t tvres tm' :=
    external_call_symbols_preserved ef _ _ _ _ _ _ _
      (senv_preserved prog tprog TRANSF) hcallSource
  exact ⟨tvargs, tvres, tm', hargsTarget, hcallTarget,
    eagree_set_res e te vres tvres res ne₂ hresLess henvKilled,
    mextends_agree (nlive (ge prog) sp nm₂) hmext⟩

/-! ## The simulation diagram -/

/-- `Deadcodeproof.eventually`. -/
def eventually [ExternalCalls] (prog : RTL.program) :=
  Smallstep.Eventually RTL.Step RTL.FinalState (Genv.globalenv prog)

private abbrev simulation_result [ExternalCalls]
    (prog tprog : RTL.program) (source' target : RTL.State) (trace : Trace) :
    Prop :=
  (∃ target', RTL.Step (Genv.globalenv tprog) target trace target' ∧
    match_states prog source' target') ∨
  (∃ target' n, Smallstep.Plus RTL.Step (Genv.globalenv tprog)
      target trace target' ∧
    eventually prog n source' (fun future => match_states prog future target'))

omit TRANSF [CompilerOptions] in
private theorem eval_addressing_lessdef {F V : Type}
    {genv : Genv.T F V} {sp : Val} {addr : Addressing}
    {values₁ values₂ : List Val} {result₁ : Val}
    (hvalues : Val.lessdef_list values₁ values₂)
    (heval : eval_addressing genv sp addr values₁ = some result₁) :
    ∃ result₂, eval_addressing genv sp addr values₂ = some result₂ ∧
      Val.lessdef result₁ result₂ := by
  obtain ⟨result₂, heval₂, hinject⟩ := eval_addressing_inj genv genv
    (fun _ _ _ => (val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_list_lessdef _ _).mp hvalues) heval
  exact ⟨result₂, heval₂, (val_inject_lessdef _ _).mpr hinject⟩

omit TRANSF [CompilerOptions] in
private theorem runtime_eventually [ExternalCalls]
    (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block) (pc' : node)
    (e : RTL.regset) (m : Mem) (res : reg) (args : List reg)
    (name : String) (sg : Signature) (bf : builtin_function)
    (hlookup : lookup_builtin_function name sg = some bf)
    (P : RTL.State → Prop)
    (hresult : ∀ vres, builtin_function_sem bf (e ## args) = some vres →
      P (.State s f (.Vptr sp POfs.zero) pc' (e # res <- vres) m)) :
    eventually prog 2
      (.Callstate
        (.Stackframe res f (.Vptr sp POfs.zero) pc' e :: s)
        (.External (.EF_runtime name sg)) (e ## args) m) P := by
  apply Smallstep.Eventually.later 1 _ P
  · intro r hfinal
    cases hfinal
  · intro trace state hstep
    cases hstep with
    | exec_function_external _ _ _ _ _ _ _ hext =>
        change builtin_or_external_sem name sg
          (Genv.to_senv (ge prog)) (e ## args) m trace _ _ at hext
        simp only [builtin_or_external_sem, hlookup] at hext
        cases hext
        rfl
  · intro trace state hstep
    cases hstep with
    | exec_function_external _ _ _ vres _ _ _ hext =>
        change builtin_or_external_sem name sg
          (Genv.to_senv (ge prog)) (e ## args) m trace vres _ at hext
        simp only [builtin_or_external_sem, hlookup] at hext
        cases hext
        rename_i hsem
        apply Smallstep.Eventually.later 0 _ P
        · intro r hfinal
          cases hfinal
        · intro trace' state' hstep'
          cases hstep'
          rfl
        · intro trace' state' hstep'
          cases hstep'
          exact .now _ P (hresult vres hsem)

omit TRANSF in
private theorem simulate_Inop [ExternalCalls]
    (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block) (pc : node)
    (e : RTL.regset) (m : Mem) (pc' : node)
    (hcode : PTree.get pc f.fn_code = some (.Inop pc'))
    (target : RTL.State)
    (hmatch : match_states prog
      (.State s f (.Vptr sp POfs.zero) pc e m) target) :
    simulation_result prog tprog
      (.State s f (.Vptr sp POfs.zero) pc' e m) target E0 := by
  cases hmatch
  rename_i ts tf te tm cunit an hlink hstacks hfun hanalyze henv hmem
  cases hanpc : PMap.get pc an with
  | mk ne nm =>
      have htcode := transf_function_at cunit hfun hanalyze hcode
      have htcode' : PTree.get pc tf.fn_code = some (.Inop pc') := by
        simpa [Deadcode.transf_instr, hanpc] using htcode
      have henv' : eagree e te ne := by
        simpa [Deadcode.transfer, hcode, hanpc] using henv
      have hmem' : magree m tm (nlive (ge prog) sp nm) := by
        simpa [Deadcode.transfer, hcode, hanpc] using hmem
      exact Or.inl ⟨.State ts tf (.Vptr sp POfs.zero) pc' te tm,
        .exec_Inop ts tf (.Vptr sp POfs.zero) pc te tm pc' htcode',
        match_succ_states prog s f sp pc e m ts tf te tm an pc' cunit
          (.Inop pc') ne nm hlink hstacks hfun hanalyze hcode
          (by simp [successors_instr]) hanpc henv' hmem'⟩

private theorem simulate_Iop [ExternalCalls]
    (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block) (pc : node)
    (e : RTL.regset) (m : Mem) (op : Operation) (args : List reg)
    (res : reg) (pc' : node) (v : Val)
    (hcode : PTree.get pc f.fn_code = some (.Iop op args res pc'))
    (heval : eval_operation (ge prog) (.Vptr sp POfs.zero)
      op (e ## args) m = some v)
    (target : RTL.State)
    (hmatch : match_states prog
      (.State s f (.Vptr sp POfs.zero) pc e m) target) :
    simulation_result prog tprog
      (.State s f (.Vptr sp POfs.zero) pc' (e # res <- v) m)
      target E0 := by
  cases hmatch
  rename_i ts tf te tm cunit an hlink hstacks hfun hanalyze henv hmem
  cases hanpc : PMap.get pc an with
  | mk ne nm =>
      have htcode := transf_function_at cunit hfun hanalyze hcode
      cases hdead : is_dead (nreg ne res) with
      | true =>
          have htcode' : PTree.get pc tf.fn_code = some (.Inop pc') := by
            simpa [Deadcode.transf_instr, hanpc, hdead] using htcode
          have henv' : eagree e te ne := by
            simpa [Deadcode.transfer, hcode, hanpc, hdead] using henv
          have hmem' : magree m tm (nlive (ge prog) sp nm) := by
            simpa [Deadcode.transfer, hcode, hanpc, hdead] using hmem
          have henvAfter : eagree (e # res <- v) te ne := by
            apply eagree_update_dead (r := res) (v₁ := v)
            · exact is_dead_sound_1 hdead
            · exact henv'
          exact Or.inl ⟨.State ts tf (.Vptr sp POfs.zero) pc' te tm,
            .exec_Inop ts tf (.Vptr sp POfs.zero) pc te tm pc' htcode',
            match_succ_states prog s f sp pc (e # res <- v) m ts tf te tm
              an pc' cunit (.Iop op args res pc') ne nm hlink hstacks hfun
              hanalyze hcode (by simp [successors_instr]) hanpc henvAfter hmem'⟩
      | false =>
          cases hzero : is_int_zero (nreg ne res) with
          | true =>
              have htcode' : PTree.get pc tf.fn_code =
                  some (.Iop (.Ointconst I32.zero) [] res pc') := by
                simpa [Deadcode.transf_instr, hanpc, hdead, hzero] using htcode
              have henv' : eagree e te (kill res ne) := by
                simpa [Deadcode.transfer, hcode, hanpc, hdead, hzero]
                  using henv
              have hmem' : magree m tm (nlive (ge prog) sp nm) := by
                simpa [Deadcode.transfer, hcode, hanpc, hdead, hzero]
                  using hmem
              have hvagree : vagree v (.Vint I32.zero) (nreg ne res) := by
                rw [is_int_zero_sound hzero]
                cases v with
                | Vint i => exact iagree_zero i I32.zero
                | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ => trivial
              have henvAfter : eagree (e # res <- v)
                  (te # res <- .Vint I32.zero) ne :=
                eagree_update hvagree henv'
              exact Or.inl ⟨
                .State ts tf (.Vptr sp POfs.zero) pc'
                  (te # res <- .Vint I32.zero) tm,
                .exec_Iop ts tf (.Vptr sp POfs.zero) pc te tm
                  (.Ointconst I32.zero) [] res pc' (.Vint I32.zero) htcode'
                  rfl,
                match_succ_states prog s f sp pc (e # res <- v) m ts tf
                  (te # res <- .Vint I32.zero) tm an pc' cunit
                  (.Iop op args res pc') ne nm hlink hstacks hfun hanalyze
                  hcode (by simp [successors_instr]) hanpc henvAfter hmem'⟩
          | false =>
              cases hredundant : operation_is_redundant op (nreg ne res) with
              | true =>
                  cases args with
                  | nil =>
                      have htcode' : PTree.get pc tf.fn_code =
                          some (.Iop op [] res pc') := by
                        simpa [Deadcode.transf_instr, hanpc, hdead, hzero,
                          hredundant] using htcode
                      have henv' : eagree e te (kill res ne) := by
                        simpa [Deadcode.transfer, hcode, hanpc, hdead, hzero,
                          Deadcode.add_needs]
                          using henv
                      have hmem' : magree m tm (nlive (ge prog) sp nm) := by
                        simpa [Deadcode.transfer, hcode, hanpc, hdead, hzero]
                          using hmem
                      obtain ⟨tv, hevalSource, hvagree⟩ :=
                        needs_of_operation_sound (ge prog) sp m tm
                          hmem'.ma_perm op [] v (nreg ne res) [] heval
                          (add_needs_vagree [] (needs_of_operation op
                            (nreg ne res)) henv')
                          (is_dead_sound_2 hdead)
                      have hevalTarget : eval_operation (tge tprog)
                          (.Vptr sp POfs.zero) op [] tm = some tv := by
                        rw [eval_operation_preserved (ge prog) (tge tprog)
                          (symbols_preserved prog tprog TRANSF)]
                        exact hevalSource
                      have henvAfter : eagree (e # res <- v)
                          (te # res <- tv) ne := eagree_update hvagree henv'
                      exact Or.inl ⟨
                        .State ts tf (.Vptr sp POfs.zero) pc'
                          (te # res <- tv) tm,
                        .exec_Iop ts tf (.Vptr sp POfs.zero) pc te tm op []
                          res pc' tv htcode' hevalTarget,
                        match_succ_states prog s f sp pc (e # res <- v) m ts
                          tf (te # res <- tv) tm an pc' cunit
                          (.Iop op [] res pc') ne nm hlink hstacks hfun
                          hanalyze hcode (by simp [successors_instr]) hanpc
                          henvAfter hmem'⟩
                  | cons arg rest =>
                      have htcode' : PTree.get pc tf.fn_code =
                          some (.Iop .Omove [arg] res pc') := by
                        simpa [Deadcode.transf_instr, hanpc, hdead, hzero,
                          hredundant] using htcode
                      have henv' : eagree e te
                          (add_needs (arg :: rest)
                            (needs_of_operation op (nreg ne res))
                            (kill res ne)) := by
                        simpa [Deadcode.transfer, hcode, hanpc, hdead, hzero]
                          using henv
                      have hmem' : magree m tm (nlive (ge prog) sp nm) := by
                        simpa [Deadcode.transfer, hcode, hanpc, hdead, hzero]
                          using hmem
                      have hvagree : vagree v (te # arg) (nreg ne res) :=
                        operation_is_redundant_sound (ge prog) sp m op
                          (nreg ne res) (e # arg) (e ## rest) v (te # arg)
                          (te ## rest) hredundant heval
                          (add_needs_vagree (arg :: rest)
                            (needs_of_operation op (nreg ne res)) henv')
                      have henvAfter : eagree (e # res <- v)
                          (te # res <- te # arg) ne :=
                        eagree_update hvagree
                          (add_needs_eagree (arg :: rest)
                            (needs_of_operation op (nreg ne res)) henv')
                      exact Or.inl ⟨
                        .State ts tf (.Vptr sp POfs.zero) pc'
                          (te # res <- te # arg) tm,
                        .exec_Iop ts tf (.Vptr sp POfs.zero) pc te tm .Omove
                          [arg] res pc' (te # arg) htcode'
                          rfl,
                        match_succ_states prog s f sp pc (e # res <- v) m ts
                          tf (te # res <- te # arg) tm an pc' cunit
                          (.Iop op (arg :: rest) res pc') ne nm hlink hstacks
                          hfun hanalyze hcode (by simp [successors_instr])
                          hanpc henvAfter hmem'⟩
              | false =>
                  have htcode' : PTree.get pc tf.fn_code =
                      some (.Iop op args res pc') := by
                    simpa [Deadcode.transf_instr, hanpc, hdead, hzero,
                      hredundant] using htcode
                  have henv' : eagree e te
                      (add_needs args (needs_of_operation op (nreg ne res))
                        (kill res ne)) := by
                    simpa [Deadcode.transfer, hcode, hanpc, hdead, hzero]
                      using henv
                  have hmem' : magree m tm (nlive (ge prog) sp nm) := by
                    simpa [Deadcode.transfer, hcode, hanpc, hdead, hzero]
                      using hmem
                  obtain ⟨tv, hevalSource, hvagree⟩ :=
                    needs_of_operation_sound (ge prog) sp m tm hmem'.ma_perm
                      op (e ## args) v (nreg ne res) (te ## args) heval
                      (add_needs_vagree args
                        (needs_of_operation op (nreg ne res)) henv')
                      (is_dead_sound_2 hdead)
                  have hevalTarget : eval_operation (tge tprog)
                      (.Vptr sp POfs.zero) op (te ## args) tm = some tv := by
                    rw [eval_operation_preserved (ge prog) (tge tprog)
                      (symbols_preserved prog tprog TRANSF)]
                    exact hevalSource
                  have henvAfter : eagree (e # res <- v)
                      (te # res <- tv) ne := eagree_update hvagree
                    (add_needs_eagree args
                      (needs_of_operation op (nreg ne res)) henv')
                  exact Or.inl ⟨
                    .State ts tf (.Vptr sp POfs.zero) pc'
                      (te # res <- tv) tm,
                    .exec_Iop ts tf (.Vptr sp POfs.zero) pc te tm op args
                      res pc' tv htcode' hevalTarget,
                    match_succ_states prog s f sp pc (e # res <- v) m ts tf
                      (te # res <- tv) tm an pc' cunit
                      (.Iop op args res pc') ne nm hlink hstacks hfun
                      hanalyze hcode (by simp [successors_instr]) hanpc
                      henvAfter hmem'⟩

private theorem simulate_Iload [ExternalCalls]
    (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block) (pc : node)
    (e : RTL.regset) (m : Mem) (chunk : MemoryChunk) (addr : Addressing)
    (args : List reg) (dst : reg) (pc' : node) (a v : Val)
    (hcode : PTree.get pc f.fn_code =
      some (.Iload chunk addr args dst pc'))
    (haddr : eval_addressing (ge prog) (.Vptr sp POfs.zero)
      addr (e ## args) = some a)
    (hload : Mem.loadv chunk m a = some v)
    (target : RTL.State)
    (hmatch : match_states prog
      (.State s f (.Vptr sp POfs.zero) pc e m) target)
    (hsound : sound_state prog
      (.State s f (.Vptr sp POfs.zero) pc e m)) :
    simulation_result prog tprog
      (.State s f (.Vptr sp POfs.zero) pc' (e # dst <- v) m)
      target E0 := by
  cases hmatch
  rename_i ts tf te tm cunit an hlink hstacks hfun hanalyze henv hmem
  cases hanpc : PMap.get pc an with
  | mk ne nm =>
      have htcode := transf_function_at cunit hfun hanalyze hcode
      cases hdead : is_dead (nreg ne dst) with
      | true =>
          have htcode' : PTree.get pc tf.fn_code = some (.Inop pc') := by
            simpa [Deadcode.transf_instr, hanpc, hdead] using htcode
          have henv' : eagree e te ne := by
            simpa [Deadcode.transfer, hcode, hanpc, hdead] using henv
          have hmem' : magree m tm (nlive (ge prog) sp nm) := by
            simpa [Deadcode.transfer, hcode, hanpc, hdead] using hmem
          have henvAfter : eagree (e # dst <- v) te ne :=
            eagree_update_dead (is_dead_sound_1 hdead) henv'
          exact Or.inl ⟨.State ts tf (.Vptr sp POfs.zero) pc' te tm,
            .exec_Inop ts tf (.Vptr sp POfs.zero) pc te tm pc' htcode',
            match_succ_states prog s f sp pc (e # dst <- v) m ts tf te tm
              an pc' cunit (.Iload chunk addr args dst pc') ne nm hlink
              hstacks hfun hanalyze hcode (by simp [successors_instr]) hanpc
              henvAfter hmem'⟩
      | false =>
          cases hzero : is_int_zero (nreg ne dst) with
          | true =>
              have htcode' : PTree.get pc tf.fn_code =
                  some (.Iop (.Ointconst I32.zero) [] dst pc') := by
                simpa [Deadcode.transf_instr, hanpc, hdead, hzero] using htcode
              have henv' : eagree e te (kill dst ne) := by
                simpa [Deadcode.transfer, hcode, hanpc, hdead, hzero]
                  using henv
              have hmem' : magree m tm (nlive (ge prog) sp nm) := by
                simpa [Deadcode.transfer, hcode, hanpc, hdead, hzero]
                  using hmem
              have hvagree : vagree v (.Vint I32.zero) (nreg ne dst) := by
                rw [is_int_zero_sound hzero]
                cases v with
                | Vint i => exact iagree_zero i I32.zero
                | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ => trivial
              have henvAfter : eagree (e # dst <- v)
                  (te # dst <- .Vint I32.zero) ne :=
                eagree_update hvagree henv'
              exact Or.inl ⟨
                .State ts tf (.Vptr sp POfs.zero) pc'
                  (te # dst <- .Vint I32.zero) tm,
                .exec_Iop ts tf (.Vptr sp POfs.zero) pc te tm
                  (.Ointconst I32.zero) [] dst pc' (.Vint I32.zero)
                  htcode' rfl,
                match_succ_states prog s f sp pc (e # dst <- v) m ts tf
                  (te # dst <- .Vint I32.zero) tm an pc' cunit
                  (.Iload chunk addr args dst pc') ne nm hlink hstacks hfun
                  hanalyze hcode (by simp [successors_instr]) hanpc henvAfter
                  hmem'⟩
          | false =>
              have htcode' : PTree.get pc tf.fn_code =
                  some (.Iload chunk addr args dst pc') := by
                simpa [Deadcode.transf_instr, hanpc, hdead, hzero] using htcode
              have henv' : eagree e te
                  (add_needs_all args (kill dst ne)) := by
                simpa [Deadcode.transfer, hcode, hanpc, hdead, hzero]
                  using henv
              have hmem' : magree m tm
                  (nlive (ge prog) sp
                    (nmem_add nm
                      (aaddressing (PMap.get pc (vanalyze cunit f)) addr args)
                      (size_chunk chunk))) := by
                simpa [Deadcode.transfer, hcode, hanpc, hdead, hzero]
                  using hmem
              obtain ⟨ta, haddrSource, haddrLess⟩ :=
                eval_addressing_lessdef (add_needs_all_lessdef args henv') haddr
              cases a with
              | Vundef | Vint _ | Vlong _ | Vfloat _ | Vsingle _ =>
                  simp [Mem.loadv] at hload
              | Vptr b ofs =>
                  have hta : ta = .Vptr b ofs :=
                    (lessdef_eq_of_ne_undef (by simp) haddrLess).symm
                  subst ta
                  have haddrTarget : eval_addressing (tge tprog)
                      (.Vptr sp POfs.zero) addr (te ## args) =
                        some (.Vptr b ofs) := by
                    rw [eval_addressing_preserved (ge prog) (tge tprog)
                      (symbols_preserved prog tprog TRANSF)]
                    exact haddrSource
                  obtain ⟨bc, hpmatch, hgenv, hstack⟩ :=
                    ValueAnalysis.aaddressing_sound cunit prog s f sp pc e m
                      addr args b ofs hsound hlink haddr
                  obtain ⟨tv, hloadTarget, hvalue⟩ := magree_loadv hmem'
                    hload (by
                      intro i hlo hhi
                      exact nlive_add (ge := ge prog) (sp := sp) hgenv hstack
                        hpmatch ⟨hlo, hhi⟩)
                  have henvAfter : eagree (e # dst <- v) (te # dst <- tv) ne :=
                    eagree_update (vagree_lessdef (nreg ne dst) hvalue)
                      (add_needs_all_eagree args henv')
                  have hmemAfter : magree m tm (nlive (ge prog) sp nm) :=
                    magree_monotone hmem' (fun block i hlive =>
                      incl_nmem_add (ge := ge prog) (sp := sp)
                        (aaddressing (PMap.get pc (vanalyze cunit f)) addr args)
                        (size_chunk chunk) hlive)
                  exact Or.inl ⟨
                    .State ts tf (.Vptr sp POfs.zero) pc'
                      (te # dst <- tv) tm,
                    .exec_Iload ts tf (.Vptr sp POfs.zero) pc te tm chunk addr
                      args dst pc' (.Vptr b ofs) tv htcode' haddrTarget
                      hloadTarget,
                    match_succ_states prog s f sp pc (e # dst <- v) m ts tf
                      (te # dst <- tv) tm an pc' cunit
                      (.Iload chunk addr args dst pc') ne nm hlink hstacks hfun
                      hanalyze hcode (by simp [successors_instr]) hanpc
                      henvAfter hmemAfter⟩

private theorem simulate_Istore [ExternalCalls]
    (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block) (pc : node)
    (e : RTL.regset) (m : Mem) (chunk : MemoryChunk) (addr : Addressing)
    (args : List reg) (src : reg) (pc' : node) (a : Val) (m' : Mem)
    (hcode : PTree.get pc f.fn_code =
      some (.Istore chunk addr args src pc'))
    (haddr : eval_addressing (ge prog) (.Vptr sp POfs.zero)
      addr (e ## args) = some a)
    (hstore : Mem.storev chunk m a (e # src) = some m')
    (target : RTL.State)
    (hmatch : match_states prog
      (.State s f (.Vptr sp POfs.zero) pc e m) target)
    (hsound : sound_state prog
      (.State s f (.Vptr sp POfs.zero) pc e m)) :
    simulation_result prog tprog
      (.State s f (.Vptr sp POfs.zero) pc' e m') target E0 := by
  cases hmatch
  rename_i ts tf te tm cunit an hlink hstacks hfun hanalyze henv hmem
  cases hanpc : PMap.get pc an with
  | mk ne nm =>
      let p := aaddressing (PMap.get pc (vanalyze cunit f)) addr args
      have htcode := transf_function_at cunit hfun hanalyze hcode
      cases hcontains : nmem_contains nm p (size_chunk chunk) with
      | true =>
          have htcode' : PTree.get pc tf.fn_code =
              some (.Istore chunk addr args src pc') := by
            simpa [Deadcode.transf_instr, hanpc, p, hcontains] using htcode
          have henv' : eagree e te
              (add_needs_all args
                (add_need src (store_argument chunk) ne)) := by
            simpa [Deadcode.transfer, hcode, hanpc, p, hcontains] using henv
          have hmem' : magree m tm
              (nlive (ge prog) sp
                (nmem_remove nm p (size_chunk chunk))) := by
            simpa [Deadcode.transfer, hcode, hanpc, p, hcontains] using hmem
          obtain ⟨ta, haddrSource, haddrLess⟩ :=
            eval_addressing_lessdef (add_needs_all_lessdef args henv') haddr
          cases a with
          | Vundef | Vint _ | Vlong _ | Vfloat _ | Vsingle _ =>
              simp [Mem.storev] at hstore
          | Vptr b ofs =>
              have hta : ta = .Vptr b ofs :=
                (lessdef_eq_of_ne_undef (by simp) haddrLess).symm
              subst ta
              have haddrTarget : eval_addressing (tge tprog)
                  (.Vptr sp POfs.zero) addr (te ## args) =
                    some (.Vptr b ofs) := by
                rw [eval_addressing_preserved (ge prog) (tge tprog)
                  (symbols_preserved prog tprog TRANSF)]
                exact haddrSource
              obtain ⟨bc, hpmatch, hgenv, hstack⟩ :=
                ValueAnalysis.aaddressing_sound cunit prog s f sp pc e m
                  addr args b ofs hsound hlink haddr
              have henvMid : eagree e te
                  (add_need src (store_argument chunk) ne) :=
                add_needs_all_eagree args henv'
              obtain ⟨tm', hstoreTarget, hmemAfter⟩ :=
                magree_storev_parallel hmem' hstore
                  (add_need_vagree henvMid) (by
                    intro b' i hlive hout
                    exact nlive_remove (ge := ge prog) (sp := sp) hgenv
                      hstack hpmatch hlive hout)
              have henvAfter : eagree e te ne :=
                add_need_eagree henvMid
              exact Or.inl ⟨.State ts tf (.Vptr sp POfs.zero) pc' te tm',
                .exec_Istore ts tf (.Vptr sp POfs.zero) pc te tm chunk addr
                  args src pc' (.Vptr b ofs) tm' htcode' haddrTarget
                  hstoreTarget,
                match_succ_states prog s f sp pc e m' ts tf te tm' an pc'
                  cunit (.Istore chunk addr args src pc') ne nm hlink hstacks
                  hfun hanalyze hcode (by simp [successors_instr]) hanpc
                  henvAfter hmemAfter⟩
      | false =>
          have htcode' : PTree.get pc tf.fn_code = some (.Inop pc') := by
            simpa [Deadcode.transf_instr, hanpc, p, hcontains] using htcode
          have henv' : eagree e te ne := by
            simpa [Deadcode.transfer, hcode, hanpc, p, hcontains] using henv
          have hmem' : magree m tm (nlive (ge prog) sp nm) := by
            simpa [Deadcode.transfer, hcode, hanpc, p, hcontains] using hmem
          cases a with
          | Vundef | Vint _ | Vlong _ | Vfloat _ | Vsingle _ =>
              simp [Mem.storev] at hstore
          | Vptr b ofs =>
              obtain ⟨bc, hpmatch, hgenv, hstack⟩ :=
                ValueAnalysis.aaddressing_sound cunit prog s f sp pc e m
                  addr args b ofs hsound hlink haddr
              have hmemAfter : magree m' tm (nlive (ge prog) sp nm) :=
                magree_store_left hmem'
                  (Mem.storev_store chunk b ofs (e # src) m m' hstore) (by
                    intro i hlo hhi
                    exact nlive_contains (ge := ge prog) (sp := sp) hgenv
                      hstack hpmatch hcontains ⟨hlo, hhi⟩)
              exact Or.inl ⟨.State ts tf (.Vptr sp POfs.zero) pc' te tm,
                .exec_Inop ts tf (.Vptr sp POfs.zero) pc te tm pc' htcode',
                match_succ_states prog s f sp pc e m' ts tf te tm an pc'
                  cunit (.Istore chunk addr args src pc') ne nm hlink hstacks
                  hfun hanalyze hcode (by simp [successors_instr]) hanpc henv'
                  hmemAfter⟩

private theorem simulate_Icall [ExternalCalls]
    (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block) (pc : node)
    (e : RTL.regset) (m : Mem) (sig : Signature) (ros : Sum reg Ident)
    (args : List reg) (res : reg) (pc' : node) (fd : RTL.fundef)
    (hcode : PTree.get pc f.fn_code =
      some (.Icall sig ros args res pc'))
    (hfind : RTL.find_function (ge prog) ros e = some fd)
    (hsig : RTL.funsig fd = sig) (target : RTL.State)
    (hmatch : match_states prog
      (.State s f (.Vptr sp POfs.zero) pc e m) target) :
    simulation_result prog tprog
      (.Callstate
        (.Stackframe res f (.Vptr sp POfs.zero) pc' e :: s)
        fd (e ## args) m) target E0 := by
  cases hmatch
  rename_i ts tf te tm cunit an hlink hstacks hfun hanalyze henv hmem
  cases hanpc : PMap.get pc an with
  | mk ne nm =>
      have htcode := transf_function_at cunit hfun hanalyze hcode
      cases hknown : is_known_runtime_function (prog_defmap cunit) ros with
      | none =>
          have htcode' : PTree.get pc tf.fn_code =
              some (.Icall sig ros args res pc') := by
            simpa [Deadcode.transf_instr, hanpc, hknown] using htcode
          have henv' : eagree e te
              (add_needs_all args (add_ros_need_all ros (kill res ne))) := by
            simpa [Deadcode.transfer, hcode, hanpc, hknown] using henv
          have hmem' : magree m tm (nlive (ge prog) sp nmem_all) := by
            simpa [Deadcode.transfer, hcode, hanpc, hknown] using hmem
          have hros : eagree e te (add_ros_need_all ros (kill res ne)) :=
            add_needs_all_eagree args henv'
          have hbase : eagree e te (kill res ne) :=
            add_ros_need_eagree hros
          obtain ⟨cunit', tfd, hfindTarget, htransTarget, hlinkTarget⟩ :=
            find_function_translated prog tprog TRANSF hfind
              hros
          have hframe : match_stackframes prog
              (.Stackframe res f (.Vptr sp POfs.zero) pc' e)
              (.Stackframe res tf (.Vptr sp POfs.zero) pc' te) := by
            apply match_stackframes.match_stackframes_intro res f sp pc' e tf
              te cunit an hlink hfun hanalyze
            intro rv trv hless
            have hge := analyze_successors cunit f an pc
              (.Icall sig ros args res pc') pc' hanalyze hcode
              (by simp [successors_instr])
            rw [hanpc] at hge
            apply eagree_ge _ hge.1
            exact eagree_update (vagree_lessdef (nreg ne res) hless)
              hbase
          have htargetSig : RTL.funsig tfd = sig :=
            (sig_function_translated (prog_defmap cunit')
              (romem_for cunit') htransTarget).trans hsig
          exact Or.inl ⟨
            .Callstate
              (.Stackframe res tf (.Vptr sp POfs.zero) pc' te :: ts)
              tfd (te ## args) tm,
            .exec_Icall ts tf (.Vptr sp POfs.zero) pc te tm sig ros args res
              pc' tfd htcode' hfindTarget htargetSig,
            .match_call_states
              (.Stackframe res f (.Vptr sp POfs.zero) pc' e :: s)
              fd (e ## args) m
              (.Stackframe res tf (.Vptr sp POfs.zero) pc' te :: ts)
              tfd (te ## args) tm cunit'
              (.cons hframe hstacks) hlinkTarget htransTarget
              (add_needs_all_lessdef args henv')
              (magree_extends
                (fun b ofs => nlive_all (ge prog) sp b ofs) hmem')⟩
      | some bf =>
          obtain ⟨name, sg, hfd, hlookup⟩ :=
            RTL.is_known_runtime_function_sound cunit prog ros bf e fd
              hknown hlink hfind
          subst fd
          cases hdead : is_dead (nreg ne res) with
          | true =>
              have htcode' : PTree.get pc tf.fn_code = some (.Inop pc') := by
                simpa [Deadcode.transf_instr, hanpc, hknown, hdead] using htcode
              have henv' : eagree e te ne := by
                simpa [Deadcode.transfer, hcode, hanpc, hknown, hdead]
                  using henv
              have hmem' : magree m tm (nlive (ge prog) sp nm) := by
                simpa [Deadcode.transfer, hcode, hanpc, hknown, hdead]
                  using hmem
              let target' := RTL.State.State ts tf
                (.Vptr sp POfs.zero) pc' te tm
              refine Or.inr ⟨target', 2,
                Smallstep.plus_one RTL.Step
                  (.exec_Inop ts tf (.Vptr sp POfs.zero) pc te tm pc'
                    htcode'), ?_⟩
              apply runtime_eventually prog s f sp pc' e m res args name sg bf
                hlookup (fun future => match_states prog future target')
              intro vres hsem
              apply match_succ_states prog s f sp pc (e # res <- vres) m ts
                tf te tm an pc' cunit
                (.Icall sig ros args res pc') ne nm hlink hstacks hfun
                hanalyze hcode (by simp [successors_instr]) hanpc
              · exact eagree_update_dead (is_dead_sound_1 hdead) henv'
              · exact hmem'
          | false =>
              have htcode' : PTree.get pc tf.fn_code =
                  some (.Icall sig ros args res pc') := by
                simpa [Deadcode.transf_instr, hanpc, hknown, hdead] using htcode
              have henv' : eagree e te
                  (add_needs_all args (add_ros_need_all ros (kill res ne))) := by
                simpa [Deadcode.transfer, hcode, hanpc, hknown, hdead]
                  using henv
              have hmem' : magree m tm (nlive (ge prog) sp nm) := by
                simpa [Deadcode.transfer, hcode, hanpc, hknown, hdead]
                  using hmem
              have hros : eagree e te
                  (add_ros_need_all ros (kill res ne)) :=
                add_needs_all_eagree args henv'
              have hbase : eagree e te (kill res ne) :=
                add_ros_need_eagree hros
              obtain ⟨cunit', tfd, hfindTarget, htransTarget, hlinkTarget⟩ :=
                find_function_translated prog tprog TRANSF hfind
                  hros
              have htfd : tfd = .External (.EF_runtime name sg) := by
                simpa [Deadcode.transf_fundef, LCC.transf_partial_fundef]
                  using htransTarget.symm
              subst tfd
              have htargetSig : RTL.funsig (.External (.EF_runtime name sg)) =
                  sig := (sig_function_translated (prog_defmap cunit')
                    (romem_for cunit') htransTarget).trans hsig
              have hargsLess : Val.lessdef_list (e ## args) (te ## args) :=
                add_needs_all_lessdef args henv'
              cases hbf : builtin_function_sem bf (e ## args) with
              | none =>
                  let target' := RTL.State.Callstate
                    (.Stackframe res tf (.Vptr sp POfs.zero) pc' te :: ts)
                    (.External (.EF_runtime name sg)) (te ## args) tm
                  refine Or.inr ⟨target', 2,
                    Smallstep.plus_one RTL.Step
                      (.exec_Icall ts tf (.Vptr sp POfs.zero) pc te tm sig ros
                        args res pc' (.External (.EF_runtime name sg)) htcode'
                        hfindTarget htargetSig), ?_⟩
                  apply runtime_eventually prog s f sp pc' e m res args name sg
                    bf hlookup (fun future => match_states prog future target')
                  intro vres hsem
                  rw [hbf] at hsem
                  contradiction
              | some vres =>
                  obtain ⟨tvres, hbfTarget, hresLess⟩ :=
                    builtin_function_sem_lessdef bf (e ## args) vres
                      (te ## args) hbf hargsLess
                  have hextTarget : external_call (.EF_runtime name sg)
                      (Genv.to_senv (tge tprog)) (te ## args) tm E0 tvres tm := by
                    change builtin_or_external_sem name sg
                      (Genv.to_senv (tge tprog)) (te ## args) tm E0 tvres tm
                    simp only [builtin_or_external_sem, hlookup]
                    exact .intro (te ## args) tvres tm hbfTarget
                  let target' := RTL.State.State ts tf (.Vptr sp POfs.zero) pc'
                    (te # res <- tvres) tm
                  refine Or.inr ⟨target', 2,
                    Smallstep.plus_three RTL.Step
                      (.exec_Icall ts tf (.Vptr sp POfs.zero) pc te tm sig ros
                        args res pc' (.External (.EF_runtime name sg)) htcode'
                        hfindTarget htargetSig)
                      (.exec_function_external
                        (.Stackframe res tf (.Vptr sp POfs.zero) pc' te :: ts)
                        (.EF_runtime name sg) (te ## args) tvres E0 tm tm
                        hextTarget)
                      (.exec_return res tf (.Vptr sp POfs.zero) pc' te ts
                        tvres tm) rfl, ?_⟩
                  apply runtime_eventually prog s f sp pc' e m res args name sg
                    bf hlookup (fun future => match_states prog future target')
                  intro sourceResult hsem
                  rw [hbf] at hsem
                  cases hsem
                  apply match_succ_states prog s f sp pc (e # res <- vres) m
                    ts tf (te # res <- tvres) tm an pc' cunit
                    (.Icall sig ros args res pc') ne nm hlink hstacks hfun
                    hanalyze hcode (by simp [successors_instr]) hanpc
                  · exact eagree_update (vagree_lessdef (nreg ne res)
                      hresLess)
                      hbase
                  · exact hmem'

private theorem simulate_Itailcall [ExternalCalls]
    (s : List RTL.Stackframe) (f : RTL.Function) (stackBlock : Block)
    (pc : node) (e : RTL.regset) (m : Mem) (sig : Signature)
    (ros : Sum reg Ident) (args : List reg) (fd : RTL.fundef) (m' : Mem)
    (hcode : PTree.get pc f.fn_code = some (.Itailcall sig ros args))
    (hfind : RTL.find_function (ge prog) ros e = some fd)
    (hsig : RTL.funsig fd = sig)
    (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m')
    (target : RTL.State)
    (hmatch : match_states prog
      (.State s f (.Vptr stackBlock POfs.zero) pc e m) target) :
    simulation_result prog tprog (.Callstate s fd (e ## args) m') target E0 := by
  cases hmatch
  rename_i ts tf te tm cunit an hlink hstacks hfun hanalyze henv hmem
  cases hanpc : PMap.get pc an with
  | mk ne nm =>
      have htcode := transf_function_at cunit hfun hanalyze hcode
      have htcode' : PTree.get pc tf.fn_code =
          some (.Itailcall sig ros args) := by
        simpa [Deadcode.transf_instr, hanpc] using htcode
      have henv' : eagree e te
          (add_needs_all args (add_ros_need_all ros NE.bot)) := by
        simpa [Deadcode.transfer, hcode, hanpc] using henv
      have hmem' : magree m tm
          (nlive (ge prog) stackBlock (nmem_dead_stack f.fn_stacksize)) := by
        simpa [Deadcode.transfer, hcode, hanpc] using hmem
      have hros : eagree e te (add_ros_need_all ros NE.bot) :=
        add_needs_all_eagree args henv'
      obtain ⟨cunit', tfd, hfindTarget, htransTarget, hlinkTarget⟩ :=
        find_function_translated prog tprog TRANSF hfind hros
      obtain ⟨tm', hfreeTarget, hmemAfter⟩ := magree_free hmem' hfree (by
        intro b i hlive hout
        exact nlive_dead_stack (ge := ge prog) (sp := stackBlock)
          f.fn_stacksize hout)
      have hfreeTarget' : Mem.free tm stackBlock 0 tf.fn_stacksize = some tm' := by
        rw [stacksize_translated (prog_defmap cunit) (romem_for cunit) hfun]
        exact hfreeTarget
      have htargetSig : RTL.funsig tfd = sig :=
        (sig_function_translated (prog_defmap cunit')
          (romem_for cunit') htransTarget).trans hsig
      exact Or.inl ⟨.Callstate ts tfd (te ## args) tm',
        .exec_Itailcall ts tf stackBlock pc te tm sig ros args tfd tm'
          htcode' hfindTarget htargetSig hfreeTarget',
        .match_call_states s fd (e ## args) m' ts tfd (te ## args) tm'
          cunit' hstacks hlinkTarget htransTarget
          (add_needs_all_lessdef args henv')
          (magree_extends
            (fun b ofs => nlive_all (ge prog) stackBlock b ofs) hmemAfter)⟩

private theorem simulate_Ibuiltin_default [ExternalCalls]
    (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block) (pc : node)
    (e : RTL.regset) (m : Mem) (ef : ExternalFunction)
    (args : List (BuiltinArg reg)) (res : BuiltinRes reg) (pc' : node)
    (vargs : List Val) (t : Trace) (vres : Val) (m' : Mem)
    (hcode : PTree.get pc f.fn_code = some (.Ibuiltin ef args res pc'))
    (hargs : EvalBuiltinArgs (Genv.to_senv (ge prog))
      (fun r => e # r) (.Vptr sp POfs.zero) m args vargs)
    (hcall : external_call ef (Genv.to_senv (ge prog))
      vargs m t vres m')
    (htransferShape : ∀ (app : VA.t) (ne : nenv) (nm : nmem),
      transfer_builtin app ef args res ne nm =
        transfer_builtin_args (kill_builtin_res res ne, nmem_all) args)
    (hkeep : ∀ (dm : defmap) (app : PMap.t VA.t) (an : PMap.t NA.t),
      Deadcode.transf_instr dm app an pc (.Ibuiltin ef args res pc') =
        .Ibuiltin ef args res pc')
    (target : RTL.State)
    (hmatch : match_states prog
      (.State s f (.Vptr sp POfs.zero) pc e m) target)
    (hsound : sound_state prog
      (.State s f (.Vptr sp POfs.zero) pc e m)) :
    simulation_result prog tprog
      (.State s f (.Vptr sp POfs.zero) pc'
        (regmap_setres res vres e) m') target t := by
  cases hmatch
  rename_i ts tf te tm cunit an hlink hstacks hfun hanalyze henv hmem
  cases hanpc : PMap.get pc an with
  | mk ne nm =>
      cases htrans : transfer_builtin_args
          (kill_builtin_res res ne, nmem_all) args with
      | mk ne₁ nm₁ =>
          have htcode := transf_function_at cunit hfun hanalyze hcode
          have htcode' : PTree.get pc tf.fn_code =
              some (.Ibuiltin ef args res pc') := by
            simpa [hkeep] using htcode
          have henv' : eagree e te ne₁ := by
            simpa [Deadcode.transfer, hcode, hanpc,
              htransferShape (PMap.get pc (vanalyze cunit f)) ne nm, htrans]
              using henv
          have hmem' : magree m tm (nlive (ge prog) sp nm₁) := by
            simpa [Deadcode.transfer, hcode, hanpc,
              htransferShape (PMap.get pc (vanalyze cunit f)) ne nm, htrans]
              using hmem
          have hinv := sound_state_inv prog
            (.State s f (.Vptr sp POfs.zero) pc e m) cunit hsound hlink
          cases hinv with
          | sound_regular_state _ _ _ _ _ _ ae am bc hstack hanalyzeValue
              henvValue hrom hmatchMem hgenv hstackClass =>
          obtain ⟨tvargs, tvres, tm', hargsTarget, hcallTarget, henvAfter,
              hmemAfter⟩ :=
            transf_external_call prog tprog TRANSF e sp m args vargs ef t vres
              m' res ne nm ne₁ nm₁ bc te tm hargs hcall htrans henv'
              hmem' hgenv hstackClass
          exact Or.inl ⟨
            .State ts tf (.Vptr sp POfs.zero) pc'
              (regmap_setres res tvres te) tm',
            .exec_Ibuiltin ts tf (.Vptr sp POfs.zero) pc te tm ef args res pc'
              tvargs t tvres tm' htcode' hargsTarget hcallTarget,
            match_succ_states prog s f sp pc (regmap_setres res vres e) m'
              ts tf (regmap_setres res tvres te) tm' an pc' cunit
              (.Ibuiltin ef args res pc') ne nm hlink hstacks hfun hanalyze
              hcode (by simp [successors_instr]) hanpc henvAfter hmemAfter⟩

private theorem simulate_Ibuiltin_annot [ExternalCalls]
    (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block) (pc : node)
    (e : RTL.regset) (m : Mem) (kind : Pos) (text : String)
    (tys : List Typ) (args : List (BuiltinArg reg)) (res : BuiltinRes reg)
    (pc' : node) (vargs : List Val) (t : Trace) (vres : Val) (m' : Mem)
    (hcode : PTree.get pc f.fn_code =
      some (.Ibuiltin (.EF_annot kind text tys) args res pc'))
    (hargs : EvalBuiltinArgs (Genv.to_senv (ge prog))
      (fun r => e # r) (.Vptr sp POfs.zero) m args vargs)
    (hcall : external_call (.EF_annot kind text tys)
      (Genv.to_senv (ge prog)) vargs m t vres m')
    (target : RTL.State)
    (hmatch : match_states prog
      (.State s f (.Vptr sp POfs.zero) pc e m) target)
    (hsound : sound_state prog
      (.State s f (.Vptr sp POfs.zero) pc e m)) :
    simulation_result prog tprog
      (.State s f (.Vptr sp POfs.zero) pc'
        (regmap_setres res vres e) m') target t := by
  change ExtcallAnnotSem text tys (Genv.to_senv (ge prog))
    vargs m t vres m' at hcall
  cases hcall with
  | intro eventArgs hmatchEvent =>
      cases hmatch
      rename_i ts tf te tm cunit an hlink hstacks hfun hanalyze henv hmem
      cases hanpc : PMap.get pc an with
      | mk ne nm =>
          cases htrans : transfer_builtin_args (kill_builtin_res res ne, nm)
              args with
          | mk ne₁ nm₁ =>
              have htcode := transf_function_at cunit hfun hanalyze hcode
              have htcode' : PTree.get pc tf.fn_code =
                  some (.Ibuiltin (.EF_annot kind text tys) args res pc') := by
                simpa [Deadcode.transf_instr] using htcode
              have henv' : eagree e te ne₁ := by
                simpa [Deadcode.transfer, hcode, hanpc, Deadcode.transfer_builtin,
                  htrans] using henv
              have hmem' : magree m tm (nlive (ge prog) sp nm₁) := by
                simpa [Deadcode.transfer, hcode, hanpc, Deadcode.transfer_builtin,
                  htrans] using hmem
              have hinv := sound_state_inv prog
                (.State s f (.Vptr sp POfs.zero) pc e m) cunit hsound hlink
              cases hinv with
              | sound_regular_state _ _ _ _ _ _ ae am bc hstack
                  hanalyzeValue henvValue hrom hmatchMem hgenv hstackClass =>
                  obtain ⟨tvargs, hargsSource, hargsLess, henvKilled,
                      hmemBase⟩ :=
                    transfer_builtin_args_sound prog e sp m te tm bc args
                      vargs hargs (kill_builtin_res res ne) nm ne₁ nm₁
                      htrans henv' hmem' hgenv hstackClass
                  have hargsTarget : EvalBuiltinArgs
                      (Genv.to_senv (tge tprog)) (fun r => te # r)
                      (.Vptr sp POfs.zero) tm args tvargs :=
                    eval_builtin_args_preserved
                      (symbols_preserved prog tprog TRANSF) hargsSource
                  have hcallSource : ExtcallAnnotSem text tys
                      (Genv.to_senv (ge prog)) tvargs tm
                      [.Event_annot text eventArgs] .Vundef tm :=
                    .intro tvargs tm eventArgs
                      (eventval_list_match_lessdef hmatchEvent hargsLess)
                  have hcallTarget : external_call (.EF_annot kind text tys)
                      (Genv.to_senv (tge tprog)) tvargs tm
                      [.Event_annot text eventArgs] .Vundef tm :=
                    external_call_symbols_preserved _ _ _ _ _ _ _ _
                      (senv_preserved prog tprog TRANSF) hcallSource
                  have henvAfter : eagree
                      (regmap_setres res .Vundef e)
                      (regmap_setres res .Vundef te) ne :=
                    eagree_set_res e te .Vundef .Vundef res ne
                      (.lessdef_refl _) henvKilled
                  exact Or.inl ⟨
                    .State ts tf (.Vptr sp POfs.zero) pc'
                      (regmap_setres res .Vundef te) tm,
                    .exec_Ibuiltin ts tf (.Vptr sp POfs.zero) pc te tm
                      (.EF_annot kind text tys) args res pc' tvargs
                      [.Event_annot text eventArgs] .Vundef tm htcode'
                      hargsTarget hcallTarget,
                    match_succ_states prog s f sp pc
                      (regmap_setres res .Vundef e) m ts tf
                      (regmap_setres res .Vundef te) tm an pc' cunit
                      (.Ibuiltin (.EF_annot kind text tys) args res pc') ne nm
                      hlink hstacks hfun hanalyze hcode
                      (by simp [successors_instr]) hanpc henvAfter hmemBase⟩

private theorem simulate_Ibuiltin_annot_val [ExternalCalls]
    (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block) (pc : node)
    (e : RTL.regset) (m : Mem) (kind : Pos) (text : String) (ty : Typ)
    (arg : BuiltinArg reg) (res : BuiltinRes reg) (pc' : node)
    (vargs : List Val) (t : Trace) (vres : Val) (m' : Mem)
    (hcode : PTree.get pc f.fn_code =
      some (.Ibuiltin (.EF_annot_val kind text ty) [arg] res pc'))
    (hargs : EvalBuiltinArgs (Genv.to_senv (ge prog))
      (fun r => e # r) (.Vptr sp POfs.zero) m [arg] vargs)
    (hcall : external_call (.EF_annot_val kind text ty)
      (Genv.to_senv (ge prog)) vargs m t vres m')
    (target : RTL.State)
    (hmatch : match_states prog
      (.State s f (.Vptr sp POfs.zero) pc e m) target)
    (hsound : sound_state prog
      (.State s f (.Vptr sp POfs.zero) pc e m)) :
    simulation_result prog tprog
      (.State s f (.Vptr sp POfs.zero) pc'
        (regmap_setres res vres e) m') target t := by
  change ExtcallAnnotValSem text ty (Genv.to_senv (ge prog))
    vargs m t vres m' at hcall
  cases hcall
  case intro eventArg hmatchEvent =>
      cases hmatch
      rename_i ts tf te tm cunit an hlink hstacks hfun hanalyze henv hmem
      cases hanpc : PMap.get pc an with
      | mk ne nm =>
          cases htrans : transfer_builtin_args (kill_builtin_res res ne, nm)
              [arg] with
          | mk ne₁ nm₁ =>
              have htcode := transf_function_at cunit hfun hanalyze hcode
              have htcode' : PTree.get pc tf.fn_code =
                  some (.Ibuiltin (.EF_annot_val kind text ty) [arg] res pc') := by
                simpa [Deadcode.transf_instr] using htcode
              have henv' : eagree e te ne₁ := by
                simpa [Deadcode.transfer, hcode, hanpc,
                  Deadcode.transfer_builtin, htrans] using henv
              have hmem' : magree m tm (nlive (ge prog) sp nm₁) := by
                simpa [Deadcode.transfer, hcode, hanpc,
                  Deadcode.transfer_builtin, htrans] using hmem
              have hinv := sound_state_inv prog
                (.State s f (.Vptr sp POfs.zero) pc e m) cunit hsound hlink
              cases hinv with
              | sound_regular_state _ _ _ _ _ _ ae am bc hstack
                  hanalyzeValue henvValue hrom hmatchMem hgenv hstackClass =>
                  obtain ⟨tvargs, hargsSource, hargsLess, henvKilled,
                      hmemBase⟩ :=
                    transfer_builtin_args_sound prog e sp m te tm bc [arg]
                      [vres] hargs (kill_builtin_res res ne) nm ne₁ nm₁
                      htrans henv' hmem' hgenv hstackClass
                  cases hargsSource with
                  | cons hargTarget htail =>
                      cases htail
                      cases hargsLess with
                      | lessdef_list_cons hvalueLess htailLess =>
                          cases htailLess
                          have hargsTarget : EvalBuiltinArgs
                              (Genv.to_senv (tge tprog)) (fun r => te # r)
                              (.Vptr sp POfs.zero) tm [arg] [_] :=
                            .cons
                              (eval_builtin_arg_preserved
                                (symbols_preserved prog tprog TRANSF)
                                hargTarget)
                              .nil
                          have hcallSource : ExtcallAnnotValSem text ty
                              (Genv.to_senv (ge prog)) [_] tm
                              [.Event_annot text [eventArg]] _ tm :=
                            .intro _ tm eventArg
                              (eventval_match_lessdef hmatchEvent hvalueLess)
                          have hcallTarget : external_call
                              (.EF_annot_val kind text ty)
                              (Genv.to_senv (tge tprog)) [_] tm
                              [.Event_annot text [eventArg]] _ tm :=
                            external_call_symbols_preserved _ _ _ _ _ _ _ _
                              (senv_preserved prog tprog TRANSF) hcallSource
                          have henvAfter : eagree
                              (regmap_setres res vres e)
                              (regmap_setres res _ te) ne :=
                            eagree_set_res e te vres _ res ne
                              hvalueLess henvKilled
                          exact Or.inl ⟨
                            .State ts tf (.Vptr sp POfs.zero) pc'
                              (regmap_setres res _ te) tm,
                            .exec_Ibuiltin ts tf (.Vptr sp POfs.zero) pc te tm
                              (.EF_annot_val kind text ty) [arg] res pc' [_]
                              [.Event_annot text [eventArg]] _ tm htcode'
                              hargsTarget hcallTarget,
                            match_succ_states prog s f sp pc
                              (regmap_setres res vres e) m ts tf
                              (regmap_setres res _ te) tm an pc' cunit
                              (.Ibuiltin (.EF_annot_val kind text ty) [arg] res pc')
                              ne nm hlink hstacks hfun hanalyze hcode
                              (by simp [successors_instr]) hanpc henvAfter
                              hmemBase⟩

private theorem simulate_Ibuiltin_debug [ExternalCalls]
    (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block) (pc : node)
    (e : RTL.regset) (m : Mem) (kind : Pos) (text : Ident) (tys : List Typ)
    (args : List (BuiltinArg reg)) (res : BuiltinRes reg) (pc' : node)
    (vargs : List Val) (t : Trace) (vres : Val) (m' : Mem)
    (hcode : PTree.get pc f.fn_code =
      some (.Ibuiltin (.EF_debug kind text tys) args res pc'))
    (hargs : EvalBuiltinArgs (Genv.to_senv (ge prog))
      (fun r => e # r) (.Vptr sp POfs.zero) m args vargs)
    (hcall : external_call (.EF_debug kind text tys)
      (Genv.to_senv (ge prog)) vargs m t vres m')
    (target : RTL.State)
    (hmatch : match_states prog
      (.State s f (.Vptr sp POfs.zero) pc e m) target) :
    simulation_result prog tprog
      (.State s f (.Vptr sp POfs.zero) pc'
        (regmap_setres res vres e) m') target t := by
  change ExtcallDebugSem (Genv.to_senv (ge prog))
    vargs m t vres m' at hcall
  cases hcall
  cases hmatch
  rename_i ts tf te tm cunit an hlink hstacks hfun hanalyze henv hmem
  cases hanpc : PMap.get pc an with
  | mk ne nm =>
      have htcode := transf_function_at cunit hfun hanalyze hcode
      have htcode' : PTree.get pc tf.fn_code =
          some (.Ibuiltin (.EF_debug kind text tys) args res pc') := by
        simpa [Deadcode.transf_instr] using htcode
      have henv' : eagree e te (kill_builtin_res res ne) := by
        simpa [Deadcode.transfer, hcode, hanpc, Deadcode.transfer_builtin]
          using henv
      have hmem' : magree m tm (nlive (ge prog) sp nm) := by
        simpa [Deadcode.transfer, hcode, hanpc, Deadcode.transfer_builtin]
          using hmem
      obtain ⟨tvargs, hargsTarget⟩ := can_eval_builtin_args
        prog tprog TRANSF sp e m te tm (nlive (ge prog) sp nm) hmem'
          args vargs hargs
      have hcallTarget : external_call (.EF_debug kind text tys)
          (Genv.to_senv (tge tprog)) tvargs tm E0 .Vundef tm :=
        ExtcallDebugSem.intro tvargs tm
      have henvAfter : eagree (regmap_setres res .Vundef e)
          (regmap_setres res .Vundef te) ne :=
        eagree_set_res e te .Vundef .Vundef res ne (.lessdef_refl _) henv'
      exact Or.inl ⟨
        .State ts tf (.Vptr sp POfs.zero) pc'
          (regmap_setres res .Vundef te) tm,
        .exec_Ibuiltin ts tf (.Vptr sp POfs.zero) pc te tm
          (.EF_debug kind text tys) args res pc' tvargs E0 .Vundef tm htcode'
          hargsTarget hcallTarget,
        match_succ_states prog s f sp pc (regmap_setres res .Vundef e) m ts
          tf (regmap_setres res .Vundef te) tm an pc' cunit
          (.Ibuiltin (.EF_debug kind text tys) args res pc') ne nm hlink
          hstacks hfun hanalyze hcode (by simp [successors_instr]) hanpc
          henvAfter hmem'⟩

private theorem simulate_Ibuiltin_vload [ExternalCalls]
    (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block) (pc : node)
    (e : RTL.regset) (m : Mem) (chunk : MemoryChunk) (arg : BuiltinArg reg)
    (res : BuiltinRes reg) (pc' : node) (vargs : List Val) (t : Trace)
    (vres : Val) (m' : Mem)
    (hcode : PTree.get pc f.fn_code =
      some (.Ibuiltin (.EF_vload chunk) [arg] res pc'))
    (hargs : EvalBuiltinArgs (Genv.to_senv (ge prog))
      (fun r => e # r) (.Vptr sp POfs.zero) m [arg] vargs)
    (hcall : external_call (.EF_vload chunk) (Genv.to_senv (ge prog))
      vargs m t vres m')
    (target : RTL.State)
    (hmatch : match_states prog
      (.State s f (.Vptr sp POfs.zero) pc e m) target)
    (hsound : sound_state prog
      (.State s f (.Vptr sp POfs.zero) pc e m)) :
    simulation_result prog tprog
      (.State s f (.Vptr sp POfs.zero) pc'
        (regmap_setres res vres e) m') target t := by
  change VolatileLoadSem chunk (Genv.to_senv (ge prog))
    vargs m t vres m' at hcall
  cases hcall
  case intro b ofs hvolatile =>
      cases hargs with
      | cons harg htail =>
          cases htail
          cases hmatch
          rename_i ts tf te tm cunit an hlink hstacks hfun hanalyze henv hmem
          cases hanpc : PMap.get pc an with
          | mk ne nm =>
              let p := aaddr_arg (PMap.get pc (vanalyze cunit f)) arg
              cases htrans : transfer_builtin_arg .All
                  (kill_builtin_res res ne,
                    nmem_add nm p (size_chunk chunk)) arg with
              | mk ne₁ nm₁ =>
                  have htcode := transf_function_at cunit hfun hanalyze hcode
                  have htcode' : PTree.get pc tf.fn_code =
                      some (.Ibuiltin (.EF_vload chunk) [arg] res pc') := by
                    simpa [Deadcode.transf_instr] using htcode
                  have henv' : eagree e te ne₁ := by
                    simpa [Deadcode.transfer, hcode, hanpc,
                      Deadcode.transfer_builtin, p, htrans] using henv
                  have hmem' : magree m tm (nlive (ge prog) sp nm₁) := by
                    simpa [Deadcode.transfer, hcode, hanpc,
                      Deadcode.transfer_builtin, p, htrans] using hmem
                  have hinv := sound_state_inv prog
                    (.State s f (.Vptr sp POfs.zero) pc e m) cunit hsound hlink
                  cases hinv with
                  | sound_regular_state _ _ _ _ _ _ ae am bc hstack
                      hanalyzeValue henvValue hrom hmatchMem hgenv hstackClass =>
                      obtain ⟨taddr, hargSource, haddrAgree, henvKilled,
                          hmemAdded⟩ :=
                        transfer_builtin_arg_sound prog bc e te sp m tm arg
                          (.Vptr b ofs) harg .All (kill_builtin_res res ne)
                          (nmem_add nm p (size_chunk chunk)) ne₁ nm₁ htrans
                          henv' hmem' hgenv hstackClass
                      have haddrEq : taddr = .Vptr b ofs :=
                        (lessdef_eq_of_ne_undef (by simp)
                          (lessdef_vagree haddrAgree)).symm
                      subst taddr
                      have hpmatch : pmatch bc b ofs p := by
                        unfold p vanalyze
                        rw [hanalyzeValue]
                        exact ValueAnalysis.aaddr_arg_sound_1 bc e ae m
                          (romem_for cunit) am (ge prog) sp arg b ofs henvValue
                          hrom hmatchMem hgenv hstackClass harg
                      have hvolatileTarget : ∃ tvres,
                          VolatileLoad (Genv.to_senv (ge prog)) chunk tm b ofs
                            t tvres ∧ Val.lessdef vres tvres := by
                        cases hvolatile with
                        | volatile_load_vol id ev value hvol hfind hmatchEvent =>
                            exact ⟨Val.load_result chunk value,
                              .volatile_load_vol chunk tm b ofs id ev value
                                hvol hfind hmatchEvent,
                              .lessdef_refl _⟩
                        | volatile_load_nonvol value hvol hload =>
                            obtain ⟨tvres, hloadTarget, hless⟩ :=
                              magree_loadv hmemAdded hload (by
                                intro i hlo hhi
                                exact nlive_add (ge := ge prog) (sp := sp)
                                  hgenv hstackClass hpmatch ⟨hlo, hhi⟩)
                            exact ⟨tvres,
                              .volatile_load_nonvol chunk tm b ofs tvres hvol
                                hloadTarget,
                              hless⟩
                      obtain ⟨tvres, hvolatileTarget, hresLess⟩ :=
                        hvolatileTarget
                      have hargsTarget : EvalBuiltinArgs
                          (Genv.to_senv (tge tprog)) (fun r => te # r)
                          (.Vptr sp POfs.zero) tm [arg] [.Vptr b ofs] :=
                        .cons
                          (eval_builtin_arg_preserved
                            (symbols_preserved prog tprog TRANSF) hargSource)
                          .nil
                      have hcallSource : VolatileLoadSem chunk
                          (Genv.to_senv (ge prog)) [.Vptr b ofs] tm t tvres tm :=
                        .intro b ofs tm t tvres hvolatileTarget
                      have hcallTarget : external_call (.EF_vload chunk)
                          (Genv.to_senv (tge tprog)) [.Vptr b ofs] tm t
                            tvres tm :=
                        external_call_symbols_preserved _ _ _ _ _ _ _ _
                          (senv_preserved prog tprog TRANSF) hcallSource
                      have henvAfter : eagree (regmap_setres res vres e)
                          (regmap_setres res tvres te) ne :=
                        eagree_set_res e te vres tvres res ne hresLess
                          henvKilled
                      have hmemAfter : magree m tm (nlive (ge prog) sp nm) :=
                        magree_monotone hmemAdded (fun block i hlive =>
                          incl_nmem_add (ge := ge prog) (sp := sp) p
                            (size_chunk chunk) hlive)
                      exact Or.inl ⟨
                        .State ts tf (.Vptr sp POfs.zero) pc'
                          (regmap_setres res tvres te) tm,
                        .exec_Ibuiltin ts tf (.Vptr sp POfs.zero) pc te tm
                          (.EF_vload chunk) [arg] res pc' [.Vptr b ofs] t tvres
                          tm htcode' hargsTarget hcallTarget,
                        match_succ_states prog s f sp pc
                          (regmap_setres res vres e) m ts tf
                          (regmap_setres res tvres te) tm an pc' cunit
                          (.Ibuiltin (.EF_vload chunk) [arg] res pc') ne nm
                          hlink hstacks hfun hanalyze hcode
                          (by simp [successors_instr]) hanpc henvAfter
                          hmemAfter⟩

private theorem simulate_Ibuiltin_vstore [ExternalCalls]
    (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block) (pc : node)
    (e : RTL.regset) (m : Mem) (chunk : MemoryChunk)
    (addr value : BuiltinArg reg) (res : BuiltinRes reg) (pc' : node)
    (vargs : List Val) (t : Trace) (vres : Val) (m' : Mem)
    (hcode : PTree.get pc f.fn_code =
      some (.Ibuiltin (.EF_vstore chunk) [addr, value] res pc'))
    (hargs : EvalBuiltinArgs (Genv.to_senv (ge prog))
      (fun r => e # r) (.Vptr sp POfs.zero) m [addr, value] vargs)
    (hcall : external_call (.EF_vstore chunk) (Genv.to_senv (ge prog))
      vargs m t vres m')
    (target : RTL.State)
    (hmatch : match_states prog
      (.State s f (.Vptr sp POfs.zero) pc e m) target)
    (hsound : sound_state prog
      (.State s f (.Vptr sp POfs.zero) pc e m)) :
    simulation_result prog tprog
      (.State s f (.Vptr sp POfs.zero) pc'
        (regmap_setres res vres e) m') target t := by
  change VolatileStoreSem chunk (Genv.to_senv (ge prog))
    vargs m t vres m' at hcall
  cases hcall
  case intro b ofs sourceValue hstore =>
      cases hargs with
      | cons hargAddr htail =>
          cases htail with
          | cons hargValue hnil =>
              cases hnil
              cases hmatch
              rename_i ts tf te tm cunit an hlink hstacks hfun hanalyze henv
                hmem
              cases hanpc : PMap.get pc an with
              | mk ne nm =>
                  cases htransValue : transfer_builtin_arg
                      (store_argument chunk) (kill_builtin_res res ne, nm)
                      value with
                  | mk ne₂ nm₂ =>
                      cases htransAddr : transfer_builtin_arg .All (ne₂, nm₂)
                          addr with
                      | mk ne₁ nm₁ =>
                          have htcode := transf_function_at cunit hfun hanalyze
                            hcode
                          have htcode' : PTree.get pc tf.fn_code = some
                              (.Ibuiltin (.EF_vstore chunk) [addr, value] res
                                pc') := by
                            simpa [Deadcode.transf_instr] using htcode
                          have henv' : eagree e te ne₁ := by
                            simpa [Deadcode.transfer, hcode, hanpc,
                              Deadcode.transfer_builtin, htransValue,
                              htransAddr] using henv
                          have hmem' : magree m tm
                              (nlive (ge prog) sp nm₁) := by
                            simpa [Deadcode.transfer, hcode, hanpc,
                              Deadcode.transfer_builtin, htransValue,
                              htransAddr] using hmem
                          have hinv := sound_state_inv prog
                            (.State s f (.Vptr sp POfs.zero) pc e m) cunit
                            hsound hlink
                          cases hinv with
                          | sound_regular_state _ _ _ _ _ _ ae am bc hstack
                              hanalyzeValue henvValue hrom hmatchMem hgenv
                              hstackClass =>
                              obtain ⟨taddr, hargAddrSource, haddrAgree,
                                  henv₂, hmem₂⟩ :=
                                transfer_builtin_arg_sound prog bc e te sp m tm
                                  addr (.Vptr b ofs) hargAddr .All ne₂ nm₂ ne₁
                                  nm₁ htransAddr henv' hmem' hgenv hstackClass
                              obtain ⟨tvalue, hargValueSource, hvalueAgree,
                                  henvKilled, hmemBase⟩ :=
                                transfer_builtin_arg_sound prog bc e te sp m tm
                                  value sourceValue hargValue
                                  (store_argument chunk)
                                  (kill_builtin_res res ne) nm ne₂ nm₂
                                  htransValue henv₂ hmem₂ hgenv hstackClass
                              obtain ⟨hres, tm', hcallSource, hmemAfter⟩ :=
                                transf_volatile_store prog (.Vptr b ofs)
                                  sourceValue taddr tvalue m tm chunk sp nm t
                                  .Vundef m'
                                  (.intro b ofs m sourceValue t m' hstore)
                                  (lessdef_vagree haddrAgree) hvalueAgree
                                  hmemBase
                              have hargsTarget : EvalBuiltinArgs
                                  (Genv.to_senv (tge tprog)) (fun r => te # r)
                                  (.Vptr sp POfs.zero) tm [addr, value]
                                  [taddr, tvalue] :=
                                .cons
                                  (eval_builtin_arg_preserved
                                    (symbols_preserved prog tprog TRANSF)
                                    hargAddrSource)
                                  (.cons
                                    (eval_builtin_arg_preserved
                                      (symbols_preserved prog tprog TRANSF)
                                      hargValueSource)
                                    .nil)
                              have hcallTarget : external_call
                                  (.EF_vstore chunk) (Genv.to_senv (tge tprog))
                                  [taddr, tvalue] tm t .Vundef tm' :=
                                external_call_symbols_preserved _ _ _ _ _ _ _ _
                                  (senv_preserved prog tprog TRANSF) hcallSource
                              have henvAfter : eagree
                                  (regmap_setres res .Vundef e)
                                  (regmap_setres res .Vundef te) ne :=
                                eagree_set_res e te .Vundef .Vundef res ne
                                  (.lessdef_refl _) henvKilled
                              exact Or.inl ⟨
                                .State ts tf (.Vptr sp POfs.zero) pc'
                                  (regmap_setres res .Vundef te) tm',
                                .exec_Ibuiltin ts tf (.Vptr sp POfs.zero) pc te
                                  tm (.EF_vstore chunk) [addr, value] res pc'
                                  [taddr, tvalue] t .Vundef tm' htcode'
                                  hargsTarget hcallTarget,
                                match_succ_states prog s f sp pc
                                  (regmap_setres res .Vundef e) m' ts tf
                                  (regmap_setres res .Vundef te) tm' an pc'
                                  cunit
                                  (.Ibuiltin (.EF_vstore chunk) [addr, value]
                                    res pc') ne nm hlink hstacks hfun hanalyze
                                  hcode (by simp [successors_instr]) hanpc
                                  henvAfter hmemAfter⟩

private theorem simulate_Ibuiltin_memcpy [ExternalCalls]
    (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block) (pc : node)
    (e : RTL.regset) (m : Mem) (sz al : Int)
    (dst src : BuiltinArg reg) (res : BuiltinRes reg) (pc' : node)
    (vargs : List Val) (t : Trace) (vres : Val) (m' : Mem)
    (hcode : PTree.get pc f.fn_code =
      some (.Ibuiltin (.EF_memcpy sz al) [dst, src] res pc'))
    (hargs : EvalBuiltinArgs (Genv.to_senv (ge prog))
      (fun r => e # r) (.Vptr sp POfs.zero) m [dst, src] vargs)
    (hcall : external_call (.EF_memcpy sz al) (Genv.to_senv (ge prog))
      vargs m t vres m')
    (target : RTL.State)
    (hmatch : match_states prog
      (.State s f (.Vptr sp POfs.zero) pc e m) target)
    (hsound : sound_state prog
      (.State s f (.Vptr sp POfs.zero) pc e m)) :
    simulation_result prog tprog
      (.State s f (.Vptr sp POfs.zero) pc'
        (regmap_setres res vres e) m') target t := by
  change ExtcallMemcpySem sz al (Genv.to_senv (ge prog))
    vargs m t vres m' at hcall
  cases hcall
  case intro bdst odst bsrc osrc bytes hal hsz halSz hsrcAl hdstAl hsep
      hload hstore =>
      cases hargs with
      | cons hargDst htail =>
          cases htail with
          | cons hargSrc hnil =>
              cases hnil
              cases hmatch
              rename_i ts tf te tm cunit an hlink hstacks hfun hanalyze henv
                hmem
              cases hanpc : PMap.get pc an with
              | mk ne nm =>
                  let pdst := aaddr_arg (PMap.get pc (vanalyze cunit f)) dst
                  let psrc := aaddr_arg (PMap.get pc (vanalyze cunit f)) src
                  have hinv := sound_state_inv prog
                    (.State s f (.Vptr sp POfs.zero) pc e m) cunit hsound hlink
                  cases hinv with
                  | sound_regular_state _ _ _ _ _ _ ae am bc hstack
                      hanalyzeValue henvValue hrom hmatchMem hgenv hstackClass =>
                      have hdstMatch : pmatch bc bdst odst pdst := by
                        unfold pdst vanalyze
                        rw [hanalyzeValue]
                        exact ValueAnalysis.aaddr_arg_sound_1 bc e ae m
                          (romem_for cunit) am (ge prog) sp dst bdst odst
                          henvValue hrom hmatchMem hgenv hstackClass hargDst
                      have hsrcMatch : pmatch bc bsrc osrc psrc := by
                        unfold psrc vanalyze
                        rw [hanalyzeValue]
                        exact ValueAnalysis.aaddr_arg_sound_1 bc e ae m
                          (romem_for cunit) am (ge prog) sp src bsrc osrc
                          henvValue hrom hmatchMem hgenv hstackClass hargSrc
                      have hlen : (bytes.length : Int) = sz := by
                        rw [Mem.loadbytes_length m bsrc (POfs.unsigned osrc) sz
                          bytes hload]
                        exact Int.toNat_of_nonneg hsz
                      have htcode := transf_function_at cunit hfun hanalyze hcode
                      cases hcontains : nmem_contains nm pdst sz with
                      | true =>
                          have htcode' : PTree.get pc tf.fn_code = some
                              (.Ibuiltin (.EF_memcpy sz al) [dst, src] res
                                pc') := by
                            simpa [Deadcode.transf_instr, hanpc, pdst,
                              hcontains] using htcode
                          cases htransDst : transfer_builtin_arg .All
                              (kill_builtin_res res ne,
                                nmem_add (nmem_remove nm pdst sz) psrc sz)
                              dst with
                          | mk ne₂ nm₂ =>
                              cases htransSrc : transfer_builtin_arg .All
                                  (ne₂, nm₂) src with
                              | mk ne₁ nm₁ =>
                                  have henv' : eagree e te ne₁ := by
                                    simpa [Deadcode.transfer, hcode, hanpc,
                                      Deadcode.transfer_builtin, pdst, psrc,
                                      hcontains, transfer_builtin_args,
                                      htransDst, htransSrc] using henv
                                  have hmem' : magree m tm
                                      (nlive (ge prog) sp nm₁) := by
                                    simpa [Deadcode.transfer, hcode, hanpc,
                                      Deadcode.transfer_builtin, pdst, psrc,
                                      hcontains, transfer_builtin_args,
                                      htransDst, htransSrc] using hmem
                                  obtain ⟨tsrc, hargSrcSource, hsrcAgree,
                                      henv₂, hmem₂⟩ :=
                                    transfer_builtin_arg_sound prog bc e te sp
                                      m tm src (.Vptr bsrc osrc) hargSrc .All
                                      ne₂ nm₂ ne₁ nm₁ htransSrc henv'
                                      hmem' hgenv hstackClass
                                  obtain ⟨tdst, hargDstSource, hdstAgree,
                                      henvKilled, hmemWork⟩ :=
                                    transfer_builtin_arg_sound prog bc e te sp
                                      m tm dst (.Vptr bdst odst) hargDst .All
                                      (kill_builtin_res res ne)
                                      (nmem_add (nmem_remove nm pdst sz) psrc sz)
                                      ne₂ nm₂ htransDst henv₂ hmem₂ hgenv
                                      hstackClass
                                  have hsrcEq : tsrc = .Vptr bsrc osrc :=
                                    (lessdef_eq_of_ne_undef (by simp)
                                      (lessdef_vagree hsrcAgree)).symm
                                  have hdstEq : tdst = .Vptr bdst odst :=
                                    (lessdef_eq_of_ne_undef (by simp)
                                      (lessdef_vagree hdstAgree)).symm
                                  subst tsrc
                                  subst tdst
                                  obtain ⟨tbytes, hloadTarget, hbytes⟩ :=
                                    magree_loadbytes hmemWork hload (by
                                      intro i hlo hhi
                                      exact nlive_add (ge := ge prog) (sp := sp)
                                        hgenv hstackClass hsrcMatch ⟨hlo, hhi⟩)
                                  have hmemRemoved : magree m tm
                                      (nlive (ge prog) sp
                                        (nmem_remove nm pdst sz)) :=
                                    magree_monotone hmemWork
                                      (fun block i hlive =>
                                        incl_nmem_add (ge := ge prog) (sp := sp)
                                          psrc sz hlive)
                                  obtain ⟨tm', hstoreTarget, hmemAfter⟩ :=
                                    magree_storebytes_parallel hmemRemoved hstore
                                      (by
                                        intro b i hlive hout
                                        apply nlive_remove (ge := ge prog)
                                          (sp := sp) hgenv hstackClass hdstMatch
                                          hlive
                                        rw [hlen] at hout
                                        exact hout)
                                      hbytes
                                  have hargsTarget : EvalBuiltinArgs
                                      (Genv.to_senv (tge tprog))
                                      (fun r => te # r) (.Vptr sp POfs.zero) tm
                                      [dst, src]
                                      [.Vptr bdst odst, .Vptr bsrc osrc] :=
                                    .cons
                                      (eval_builtin_arg_preserved
                                        (symbols_preserved prog tprog TRANSF)
                                        hargDstSource)
                                      (.cons
                                        (eval_builtin_arg_preserved
                                          (symbols_preserved prog tprog TRANSF)
                                          hargSrcSource)
                                        .nil)
                                  have hcallTarget : external_call
                                      (.EF_memcpy sz al)
                                      (Genv.to_senv (tge tprog))
                                      [.Vptr bdst odst, .Vptr bsrc osrc] tm E0
                                      .Vundef tm' :=
                                    .intro bdst odst bsrc osrc tm tbytes tm' hal
                                      hsz halSz hsrcAl hdstAl hsep hloadTarget
                                      hstoreTarget
                                  have henvAfter : eagree
                                      (regmap_setres res .Vundef e)
                                      (regmap_setres res .Vundef te) ne :=
                                    eagree_set_res e te .Vundef .Vundef res ne
                                      (.lessdef_refl _) henvKilled
                                  exact Or.inl ⟨
                                    .State ts tf (.Vptr sp POfs.zero) pc'
                                      (regmap_setres res .Vundef te) tm',
                                    .exec_Ibuiltin ts tf (.Vptr sp POfs.zero)
                                      pc te tm (.EF_memcpy sz al) [dst, src] res
                                      pc' [.Vptr bdst odst, .Vptr bsrc osrc] E0
                                      .Vundef tm' htcode' hargsTarget hcallTarget,
                                    match_succ_states prog s f sp pc
                                      (regmap_setres res .Vundef e) m' ts tf
                                      (regmap_setres res .Vundef te) tm' an pc'
                                      cunit
                                      (.Ibuiltin (.EF_memcpy sz al) [dst, src]
                                        res pc') ne nm hlink hstacks hfun
                                      hanalyze hcode (by simp [successors_instr])
                                      hanpc henvAfter hmemAfter⟩
                      | false =>
                          have htcode' : PTree.get pc tf.fn_code =
                              some (.Inop pc') := by
                            simpa [Deadcode.transf_instr, hanpc, pdst,
                              hcontains] using htcode
                          have henv' : eagree e te ne := by
                            simpa [Deadcode.transfer, hcode, hanpc,
                              Deadcode.transfer_builtin, pdst, hcontains]
                              using henv
                          have hmem' : magree m tm
                              (nlive (ge prog) sp nm) := by
                            simpa [Deadcode.transfer, hcode, hanpc,
                              Deadcode.transfer_builtin, pdst, hcontains]
                              using hmem
                          have henvAfter : eagree
                              (regmap_setres res .Vundef e) te ne := by
                            cases res with
                            | BR r =>
                                exact eagree_set_undef e te ne r henv'
                            | BR_none | BR_splitlong _ _ => exact henv'
                          have hmemAfter : magree m' tm
                              (nlive (ge prog) sp nm) :=
                            magree_storebytes_left hmem' hstore (by
                              intro i hlo hhi
                              apply nlive_contains (ge := ge prog) (sp := sp)
                                hgenv hstackClass hdstMatch hcontains
                              rw [← hlen]
                              exact ⟨hlo, hhi⟩)
                          exact Or.inl ⟨
                            .State ts tf (.Vptr sp POfs.zero) pc' te tm,
                            .exec_Inop ts tf (.Vptr sp POfs.zero) pc te tm pc'
                              htcode',
                            match_succ_states prog s f sp pc
                              (regmap_setres res .Vundef e) m' ts tf te tm an
                              pc' cunit
                              (.Ibuiltin (.EF_memcpy sz al) [dst, src] res pc')
                              ne nm hlink hstacks hfun hanalyze hcode
                              (by simp [successors_instr]) hanpc henvAfter
                              hmemAfter⟩

omit TRANSF in
private theorem simulate_Ibuiltin_known [ExternalCalls]
    (hprogram : match_prog prog tprog)
    (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block) (pc : node)
    (e : RTL.regset) (m : Mem) (name : String) (sig : Signature)
    (bf : builtin_function) (hlookup : lookup_builtin_function name sig = some bf)
    (args : List (BuiltinArg reg)) (res : BuiltinRes reg) (pc' : node)
    (vargs : List Val) (t : Trace) (vres : Val) (m' : Mem)
    (hcode : PTree.get pc f.fn_code =
      some (.Ibuiltin (.EF_builtin name sig) args res pc'))
    (hargs : EvalBuiltinArgs (Genv.to_senv (ge prog))
      (fun r => e # r) (.Vptr sp POfs.zero) m args vargs)
    (hcall : external_call (.EF_builtin name sig) (Genv.to_senv (ge prog))
      vargs m t vres m')
    (target : RTL.State)
    (hmatch : match_states prog
      (.State s f (.Vptr sp POfs.zero) pc e m) target)
    (hsound : sound_state prog
      (.State s f (.Vptr sp POfs.zero) pc e m)) :
    simulation_result prog tprog
      (.State s f (.Vptr sp POfs.zero) pc'
        (regmap_setres res vres e) m') target t := by
  change builtin_or_external_sem name sig (Genv.to_senv (ge prog))
    vargs m t vres m' at hcall
  simp only [builtin_or_external_sem, hlookup] at hcall
  cases hcall
  rename_i hsem
  cases hmatch
  rename_i ts tf te tm cunit an hlink hstacks hfun hanalyze henv hmem
  cases hanpc : PMap.get pc an with
  | mk ne nm =>
      have htcode := transf_function_at cunit hfun hanalyze hcode
      cases hdead : builtin_res_dead res ne with
      | true =>
          have htcode' : PTree.get pc tf.fn_code = some (.Inop pc') := by
            simpa [Deadcode.transf_instr, hanpc, hlookup, hdead] using htcode
          have henv' : eagree e te ne := by
            simpa [Deadcode.transfer, hcode, hanpc, Deadcode.transfer_builtin,
              hlookup, hdead] using henv
          have hmem' : magree m tm (nlive (ge prog) sp nm) := by
            simpa [Deadcode.transfer, hcode, hanpc, Deadcode.transfer_builtin,
              hlookup, hdead] using hmem
          have henvAfter : eagree (regmap_setres res vres e) te ne := by
            cases res with
            | BR r =>
                exact eagree_update_dead
                  (is_dead_sound_1 (by
                    simpa [builtin_res_dead] using hdead)) henv'
            | BR_none | BR_splitlong _ _ =>
                simp [builtin_res_dead] at hdead
          exact Or.inl ⟨.State ts tf (.Vptr sp POfs.zero) pc' te tm,
            .exec_Inop ts tf (.Vptr sp POfs.zero) pc te tm pc' htcode',
            match_succ_states prog s f sp pc (regmap_setres res vres e) m ts
              tf te tm an pc' cunit
              (.Ibuiltin (.EF_builtin name sig) args res pc') ne nm hlink
              hstacks hfun hanalyze hcode (by simp [successors_instr]) hanpc
              henvAfter hmem'⟩
      | false =>
          have htcode' : PTree.get pc tf.fn_code =
              some (.Ibuiltin (.EF_builtin name sig) args res pc') := by
            simpa [Deadcode.transf_instr, hanpc, hlookup, hdead] using htcode
          cases htrans : transfer_builtin_args (kill_builtin_res res ne, nm)
              args with
          | mk ne₁ nm₁ =>
              have henv' : eagree e te ne₁ := by
                simpa [Deadcode.transfer, hcode, hanpc,
                  Deadcode.transfer_builtin, hlookup, hdead, htrans] using henv
              have hmem' : magree m tm (nlive (ge prog) sp nm₁) := by
                simpa [Deadcode.transfer, hcode, hanpc,
                  Deadcode.transfer_builtin, hlookup, hdead, htrans] using hmem
              have hinv := sound_state_inv prog
                (.State s f (.Vptr sp POfs.zero) pc e m) cunit hsound hlink
              cases hinv with
              | sound_regular_state _ _ _ _ _ _ ae am bc hstack
                  hanalyzeValue henvValue hrom hmatchMem hgenv hstackClass =>
                  obtain ⟨tvargs, hargsSource, hargsLess, henvKilled,
                      hmemBase⟩ :=
                    transfer_builtin_args_sound prog e sp m te tm bc args
                      vargs hargs (kill_builtin_res res ne) nm ne₁ nm₁
                      htrans henv' hmem' hgenv hstackClass
                  obtain ⟨tvres, hsemTarget, hresLess⟩ :=
                    known_builtin_sem_lessdef
                      (ge := Genv.to_senv (ge prog))
                      (ge' := Genv.to_senv (tge tprog)) (m' := tm)
                      (.intro ( _ge := Genv.to_senv (ge prog))
                        vargs vres m hsem) hargsLess
                  have hargsTarget : EvalBuiltinArgs
                      (Genv.to_senv (tge tprog)) (fun r => te # r)
                      (.Vptr sp POfs.zero) tm args tvargs :=
                    eval_builtin_args_preserved
                      (symbols_preserved prog tprog hprogram) hargsSource
                  have hcallTarget : external_call (.EF_builtin name sig)
                      (Genv.to_senv (tge tprog)) tvargs tm E0 tvres tm := by
                    change builtin_or_external_sem name sig
                      (Genv.to_senv (tge tprog)) tvargs tm E0 tvres tm
                    simp only [builtin_or_external_sem, hlookup]
                    exact hsemTarget
                  have henvAfter : eagree (regmap_setres res vres e)
                      (regmap_setres res tvres te) ne :=
                    eagree_set_res e te vres tvres res ne hresLess henvKilled
                  exact Or.inl ⟨
                    .State ts tf (.Vptr sp POfs.zero) pc'
                      (regmap_setres res tvres te) tm,
                    .exec_Ibuiltin ts tf (.Vptr sp POfs.zero) pc te tm
                      (.EF_builtin name sig) args res pc' tvargs E0 tvres tm
                      htcode' hargsTarget hcallTarget,
                    match_succ_states prog s f sp pc
                      (regmap_setres res vres e) m ts tf
                      (regmap_setres res tvres te) tm an pc' cunit
                      (.Ibuiltin (.EF_builtin name sig) args res pc') ne nm
                      hlink hstacks hfun hanalyze hcode
                      (by simp [successors_instr]) hanpc henvAfter hmemBase⟩

private theorem simulate_Ibuiltin [ExternalCalls]
    (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block) (pc : node)
    (e : RTL.regset) (m : Mem) (ef : ExternalFunction)
    (args : List (BuiltinArg reg)) (res : BuiltinRes reg) (pc' : node)
    (vargs : List Val) (t : Trace) (vres : Val) (m' : Mem)
    (hcode : PTree.get pc f.fn_code = some (.Ibuiltin ef args res pc'))
    (hargs : EvalBuiltinArgs (Genv.to_senv (ge prog))
      (fun r => e # r) (.Vptr sp POfs.zero) m args vargs)
    (hcall : external_call ef (Genv.to_senv (ge prog))
      vargs m t vres m')
    (target : RTL.State)
    (hmatch : match_states prog
      (.State s f (.Vptr sp POfs.zero) pc e m) target)
    (hsound : sound_state prog
      (.State s f (.Vptr sp POfs.zero) pc e m)) :
    simulation_result prog tprog
      (.State s f (.Vptr sp POfs.zero) pc'
        (regmap_setres res vres e) m') target t := by
  have defaultCase
      (htransferShape : ∀ (app : VA.t) (ne : nenv) (nm : nmem),
        transfer_builtin app ef args res ne nm =
          transfer_builtin_args (kill_builtin_res res ne, nmem_all) args)
      (hkeep : ∀ (dm : defmap) (app : PMap.t VA.t) (an : PMap.t NA.t),
        Deadcode.transf_instr dm app an pc (.Ibuiltin ef args res pc') =
          .Ibuiltin ef args res pc') :
      simulation_result prog tprog
        (.State s f (.Vptr sp POfs.zero) pc'
          (regmap_setres res vres e) m') target t :=
    simulate_Ibuiltin_default prog tprog TRANSF s f sp pc e m ef args res pc'
      vargs t vres m' hcode hargs hcall htransferShape hkeep target hmatch hsound
  cases ef with
  | EF_external name sig =>
      exact defaultCase (by intros; rfl) (by intros; rfl)
  | EF_runtime name sig =>
      exact defaultCase (by intros; rfl) (by intros; rfl)
  | EF_malloc =>
      exact defaultCase (by intros; rfl) (by intros; rfl)
  | EF_free =>
      exact defaultCase (by intros; rfl) (by intros; rfl)
  | EF_inline_asm text sig clobbers =>
      exact defaultCase (by intros; rfl) (by intros; rfl)
  | EF_vload chunk =>
      cases args with
      | nil => exact defaultCase (by intros; rfl) (by intros; rfl)
      | cons arg rest =>
          cases rest with
          | nil =>
              exact simulate_Ibuiltin_vload prog tprog TRANSF s f sp pc e m
                chunk arg res pc' vargs t vres m' hcode hargs hcall target
                hmatch hsound
          | cons extra tail =>
              exact defaultCase (by intros; rfl) (by intros; rfl)
  | EF_vstore chunk =>
      cases args with
      | nil => exact defaultCase (by intros; rfl) (by intros; rfl)
      | cons addr rest =>
          cases rest with
          | nil => exact defaultCase (by intros; rfl) (by intros; rfl)
          | cons value tail =>
              cases tail with
              | nil =>
                  exact simulate_Ibuiltin_vstore prog tprog TRANSF s f sp pc e
                    m chunk addr value res pc' vargs t vres m' hcode hargs
                    hcall target hmatch hsound
              | cons extra tail =>
                  exact defaultCase (by intros; rfl) (by intros; rfl)
  | EF_memcpy sz al =>
      cases args with
      | nil => exact defaultCase (by intros; rfl) (by intros; rfl)
      | cons dst rest =>
          cases rest with
          | nil => exact defaultCase (by intros; rfl) (by intros; rfl)
          | cons src tail =>
              cases tail with
              | nil =>
                  exact simulate_Ibuiltin_memcpy prog tprog TRANSF s f sp pc e
                    m sz al dst src res pc' vargs t vres m' hcode hargs hcall
                    target hmatch hsound
              | cons extra tail =>
                  exact defaultCase (by intros; rfl) (by intros; rfl)
  | EF_annot kind text tys =>
      exact simulate_Ibuiltin_annot prog tprog TRANSF s f sp pc e m kind text
        tys args res pc' vargs t vres m' hcode hargs hcall target hmatch hsound
  | EF_annot_val kind text ty =>
      cases args with
      | nil =>
          change ExtcallAnnotValSem text ty (Genv.to_senv (ge prog))
            vargs m t vres m' at hcall
          cases hcall
          have hlen := ListForall2.length_eq hargs
          simp at hlen
      | cons arg rest =>
          cases rest with
          | nil =>
              exact simulate_Ibuiltin_annot_val prog tprog TRANSF s f sp pc e
                m kind text ty arg res pc' vargs t vres m' hcode hargs hcall
                target hmatch hsound
          | cons extra tail =>
              change ExtcallAnnotValSem text ty (Genv.to_senv (ge prog))
                vargs m t vres m' at hcall
              cases hcall
              have hlen := ListForall2.length_eq hargs
              simp at hlen
  | EF_debug kind text tys =>
      exact simulate_Ibuiltin_debug prog tprog TRANSF s f sp pc e m kind text
        tys args res pc' vargs t vres m' hcode hargs hcall target hmatch
  | EF_builtin name sig =>
      cases hlookup : lookup_builtin_function name sig with
      | none =>
          exact defaultCase
            (by intros; simp [Deadcode.transfer_builtin, hlookup])
            (by intros; simp [Deadcode.transf_instr, hlookup])
      | some bf =>
          exact simulate_Ibuiltin_known prog tprog TRANSF s f sp pc e m name
            sig bf hlookup args res pc' vargs t vres m' hcode hargs hcall
            target hmatch hsound

omit TRANSF in
private theorem simulate_Icond [ExternalCalls]
    (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block) (pc : node)
    (e : RTL.regset) (m : Mem) (cond : Condition) (args : List reg)
    (ifso ifnot : node) (b : Bool) (pc' : node)
    (hcode : PTree.get pc f.fn_code =
      some (.Icond cond args ifso ifnot))
    (heval : eval_condition cond (e ## args) m = some b)
    (hpc : pc' = if b then ifso else ifnot) (target : RTL.State)
    (hmatch : match_states prog
      (.State s f (.Vptr sp POfs.zero) pc e m) target) :
    simulation_result prog tprog
      (.State s f (.Vptr sp POfs.zero) pc' e m) target E0 := by
  subst pc'
  cases hmatch
  rename_i ts tf te tm cunit an hlink hstacks hfun hanalyze henv hmem
  cases hanpc : PMap.get pc an with
  | mk ne nm =>
      have htcode := transf_function_at cunit hfun hanalyze hcode
      by_cases hsame : ifso = ifnot
      · subst ifnot
        have htcode' : PTree.get pc tf.fn_code = some (.Inop ifso) := by
          simpa [Deadcode.transf_instr, hanpc] using htcode
        have henv' : eagree e te ne := by
          simpa [Deadcode.transfer, hcode, hanpc] using henv
        have hmem' : magree m tm (nlive (ge prog) sp nm) := by
          simpa [Deadcode.transfer, hcode, hanpc] using hmem
        refine Or.inl ⟨.State ts tf (.Vptr sp POfs.zero) ifso te tm,
          .exec_Inop ts tf (.Vptr sp POfs.zero) pc te tm ifso htcode', ?_⟩
        simpa using
          (match_succ_states prog s f sp pc e m ts tf te tm an ifso cunit
            (.Icond cond args ifso ifso) ne nm hlink hstacks hfun hanalyze
            hcode (by simp [successors_instr]) hanpc henv' hmem')
      · have htcode' : PTree.get pc tf.fn_code =
            some (.Icond cond args ifso ifnot) := by
          simpa [Deadcode.transf_instr, hanpc, hsame] using htcode
        have henv' : eagree e te
            (add_needs args (needs_of_condition cond) ne) := by
          simpa [Deadcode.transfer, hcode, hanpc, hsame] using henv
        have hmem' : magree m tm (nlive (ge prog) sp nm) := by
          simpa [Deadcode.transfer, hcode, hanpc, hsame] using hmem
        have hevalTarget : eval_condition cond (te ## args) tm = some b :=
          needs_of_condition_sound m tm hmem'.ma_perm cond
            (e ## args) b (te ## args) heval
            (add_needs_vagree args (needs_of_condition cond) henv')
        have henvAfter : eagree e te ne :=
          add_needs_eagree args (needs_of_condition cond) henv'
        exact Or.inl ⟨
          .State ts tf (.Vptr sp POfs.zero)
            (if b then ifso else ifnot) te tm,
          .exec_Icond ts tf (.Vptr sp POfs.zero) pc te tm cond args ifso
            ifnot b (if b then ifso else ifnot) htcode' hevalTarget rfl,
          match_succ_states prog s f sp pc e m ts tf te tm an
            (if b then ifso else ifnot) cunit
            (.Icond cond args ifso ifnot) ne nm hlink hstacks hfun hanalyze
            hcode (by cases b <;> simp [successors_instr]) hanpc henvAfter
            hmem'⟩

omit TRANSF in
private theorem simulate_Ijumptable [ExternalCalls]
    (s : List RTL.Stackframe) (f : RTL.Function) (sp : Block) (pc : node)
    (e : RTL.regset) (m : Mem) (arg : reg) (table : List node)
    (n : Int32) (pc' : node)
    (hcode : PTree.get pc f.fn_code = some (.Ijumptable arg table))
    (harg : e # arg = .Vint n)
    (hnth : list_nth_z table (I32.unsigned n) = some pc')
    (target : RTL.State)
    (hmatch : match_states prog
      (.State s f (.Vptr sp POfs.zero) pc e m) target) :
    simulation_result prog tprog
      (.State s f (.Vptr sp POfs.zero) pc' e m) target E0 := by
  cases hmatch
  rename_i ts tf te tm cunit an hlink hstacks hfun hanalyze henv hmem
  cases hanpc : PMap.get pc an with
  | mk ne nm =>
      have htcode := transf_function_at cunit hfun hanalyze hcode
      have htcode' : PTree.get pc tf.fn_code =
          some (.Ijumptable arg table) := by
        simpa [Deadcode.transf_instr] using htcode
      have henv' : eagree e te (add_need_all arg ne) := by
        simpa [Deadcode.transfer, hcode, hanpc] using henv
      have hmem' : magree m tm (nlive (ge prog) sp nm) := by
        simpa [Deadcode.transfer, hcode, hanpc] using hmem
      have hargTarget : te # arg = .Vint n := by
        have hless := add_need_all_lessdef henv'
        rw [harg] at hless
        exact (lessdef_eq_of_ne_undef (by simp) hless).symm
      exact Or.inl ⟨.State ts tf (.Vptr sp POfs.zero) pc' te tm,
        .exec_Ijumptable ts tf (.Vptr sp POfs.zero) pc te tm arg table n pc'
          htcode' hargTarget hnth,
        match_succ_states prog s f sp pc e m ts tf te tm an pc' cunit
          (.Ijumptable arg table) ne nm hlink hstacks hfun hanalyze hcode
          (by simpa [successors_instr] using list_nth_z_in hnth) hanpc
          (add_need_all_eagree henv') hmem'⟩

omit TRANSF in
private theorem simulate_Ireturn [ExternalCalls]
    (s : List RTL.Stackframe) (f : RTL.Function) (stackBlock : Block)
    (pc : node) (e : RTL.regset) (m : Mem) (result : Option reg) (m' : Mem)
    (hcode : PTree.get pc f.fn_code = some (.Ireturn result))
    (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m')
    (target : RTL.State)
    (hmatch : match_states prog
      (.State s f (.Vptr stackBlock POfs.zero) pc e m) target) :
    simulation_result prog tprog
      (.Returnstate s (regmap_optget result .Vundef e) m') target E0 := by
  cases hmatch
  rename_i ts tf te tm cunit an hlink hstacks hfun hanalyze henv hmem
  cases hanpc : PMap.get pc an with
  | mk ne nm =>
      have htcode := transf_function_at cunit hfun hanalyze hcode
      have htcode' : PTree.get pc tf.fn_code = some (.Ireturn result) := by
        simpa [Deadcode.transf_instr] using htcode
      have henv' : eagree e te (add_opt_need_all result ne) := by
        simpa [Deadcode.transfer, hcode, hanpc] using henv
      have hmem' : magree m tm
          (nlive (ge prog) stackBlock (nmem_dead_stack f.fn_stacksize)) := by
        simpa [Deadcode.transfer, hcode, hanpc] using hmem
      obtain ⟨tm', hfreeTarget, hmemAfter⟩ := magree_free hmem' hfree (by
        intro b i hlive hout
        exact nlive_dead_stack (ge := ge prog) (sp := stackBlock)
          f.fn_stacksize hout)
      have hfreeTarget' : Mem.free tm stackBlock 0 tf.fn_stacksize = some tm' := by
        rw [stacksize_translated (prog_defmap cunit) (romem_for cunit) hfun]
        exact hfreeTarget
      have hres : Val.lessdef (regmap_optget result .Vundef e)
          (regmap_optget result .Vundef te) := by
        cases result with
        | none => exact .lessdef_refl _
        | some r => exact add_need_all_lessdef henv'
      exact Or.inl ⟨.Returnstate ts (regmap_optget result .Vundef te) tm',
        .exec_Ireturn ts tf stackBlock pc te tm result tm' htcode'
          hfreeTarget',
        .match_return_states s (regmap_optget result .Vundef e) m' ts
          (regmap_optget result .Vundef te) tm' hstacks hres
          (magree_extends
            (fun b ofs => nlive_all (ge prog) stackBlock b ofs) hmemAfter)⟩

omit TRANSF in
private theorem simulate_function_internal [ExternalCalls]
    (s : List RTL.Stackframe) (f : RTL.Function) (args : List Val)
    (m m' : Mem) (stackBlock : Block)
    (hargs : Val.has_argtype_list args f.fn_sig.sig_args)
    (halloc : Mem.alloc m 0 f.fn_stacksize = (m', stackBlock))
    (target : RTL.State)
    (hmatch : match_states prog (.Callstate s (.Internal f) args m) target) :
    simulation_result prog tprog
      (.State s f (.Vptr stackBlock POfs.zero) f.fn_entrypoint
        (RTL.init_regs args f.fn_params) m') target E0 := by
  cases hmatch
  rename_i ts tf targs tm cunit hlink hstacks hfun hargsLess hmemExt
  cases htf : Deadcode.transf_function (prog_defmap cunit)
      (romem_for cunit) f with
  | error msg =>
      simp [Deadcode.transf_fundef, LCC.transf_partial_fundef, htf] at hfun
  | ok tfn =>
      have htfun : tf = .Internal tfn := by
        simpa [Deadcode.transf_fundef, LCC.transf_partial_fundef, htf]
          using hfun.symm
      subst tf
      have hfund : Deadcode.transf_fundef (prog_defmap cunit)
          (romem_for cunit) (.Internal f) = .ok (.Internal tfn) := by
        simp [Deadcode.transf_fundef, LCC.transf_partial_fundef, htf]
      have hsigEq : tfn.fn_sig = f.fn_sig := by
        simpa [RTL.funsig] using sig_function_translated (prog_defmap cunit)
          (romem_for cunit) hfund
      have hstackEq : tfn.fn_stacksize = f.fn_stacksize :=
        stacksize_translated (prog_defmap cunit) (romem_for cunit) htf
      have hentryEq : tfn.fn_entrypoint = f.fn_entrypoint := by
        unfold Deadcode.transf_function at htf
        cases han : Deadcode.analyze f (prog_defmap cunit)
            (ValueAnalysis.analyze (romem_for cunit) f) with
        | none => simp [han] at htf
        | some an =>
            simp only [han] at htf
            cases htf
            rfl
      have hparamsEq : tfn.fn_params = f.fn_params := by
        unfold Deadcode.transf_function at htf
        cases han : Deadcode.analyze f (prog_defmap cunit)
            (ValueAnalysis.analyze (romem_for cunit) f) with
        | none => simp [han] at htf
        | some an =>
            simp only [han] at htf
            cases htf
            rfl
      obtain ⟨an, hanalyze⟩ : ∃ an, Deadcode.analyze f
          (prog_defmap cunit) (vanalyze cunit f) = some an := by
        unfold Deadcode.transf_function at htf
        cases han : Deadcode.analyze f (prog_defmap cunit)
            (ValueAnalysis.analyze (romem_for cunit) f) with
        | none => simp [han] at htf
        | some an =>
            exact ⟨an, by simpa [vanalyze] using han⟩
      obtain ⟨tm', hallocTarget, hmemAfter⟩ :=
        Mem.alloc_extends hmemExt halloc (lo₂ := 0)
          (hi₂ := f.fn_stacksize) (Int.le_refl _) (Int.le_refl _)
      have hallocTarget' : Mem.alloc tm 0 tfn.fn_stacksize =
          (tm', stackBlock) := by
        rw [hstackEq]
        exact hallocTarget
      have hargsTarget : Val.has_argtype_list targs tfn.fn_sig.sig_args := by
        rw [hsigEq]
        exact Val.has_argtype_list_lessdef args f.fn_sig.sig_args targs hargs
          hargsLess
      exact Or.inl ⟨
        .State ts tfn (.Vptr stackBlock POfs.zero) tfn.fn_entrypoint
          (RTL.init_regs targs tfn.fn_params) tm',
        .exec_function_internal ts tfn targs tm tm' stackBlock hargsTarget
          hallocTarget',
        by
          rw [hentryEq, hparamsEq]
          exact .match_regular_states s f stackBlock f.fn_entrypoint
            (RTL.init_regs args f.fn_params) m' ts tfn
            (RTL.init_regs targs f.fn_params) tm' cunit an hstacks hlink htf
            hanalyze
            (eagree_init_regs f.fn_params
              (Deadcode.transfer f (prog_defmap cunit) (vanalyze cunit f)
                f.fn_entrypoint (PMap.get f.fn_entrypoint an)).1 hargsLess)
            (mextends_agree
              (nlive (ge prog) stackBlock
                (Deadcode.transfer f (prog_defmap cunit) (vanalyze cunit f)
                  f.fn_entrypoint (PMap.get f.fn_entrypoint an)).2)
              hmemAfter)⟩

private theorem simulate_function_external [ExternalCalls]
    (s : List RTL.Stackframe) (ef : ExternalFunction) (args : List Val)
    (res : Val) (t : Trace) (m m' : Mem)
    (hcall : external_call ef (Genv.to_senv (ge prog)) args m t res m')
    (target : RTL.State)
    (hmatch : match_states prog (.Callstate s (.External ef) args m) target) :
    simulation_result prog tprog (.Returnstate s res m') target t := by
  cases hmatch
  rename_i ts tf targs tm cunit hlink hstacks hfun hargsLess hmemExt
  have htfun : tf = .External ef := by
    simpa [Deadcode.transf_fundef, LCC.transf_partial_fundef] using hfun.symm
  subst tf
  obtain ⟨tres, tm', hcallSource, hresLess, hmemAfter, _⟩ :=
    external_call_mem_extends ef (Genv.to_senv (ge prog)) args m t res m' tm
      targs hcall hmemExt hargsLess
  have hcallTarget : external_call ef (Genv.to_senv (tge tprog))
      targs tm t tres tm' :=
    external_call_symbols_preserved ef _ _ _ _ _ _ _
      (senv_preserved prog tprog TRANSF) hcallSource
  exact Or.inl ⟨.Returnstate ts tres tm',
    .exec_function_external ts ef targs tres t tm tm' hcallTarget,
    .match_return_states s res m' ts tres tm' hstacks hresLess hmemAfter⟩

omit TRANSF in
private theorem simulate_return [ExternalCalls]
    (res : reg) (f : RTL.Function) (sp : Val) (pc : node)
    (e : RTL.regset) (s : List RTL.Stackframe) (v : Val) (m : Mem)
    (target : RTL.State)
    (hmatch : match_states prog
      (.Returnstate (.Stackframe res f sp pc e :: s) v m) target) :
    simulation_result prog tprog (.State s f sp pc (e # res <- v) m)
      target E0 := by
  cases hmatch
  rename_i ts tv tm hstacks hres hmem
  cases hstacks with
  | @cons _ _ _ targetStack hframe htail =>
      cases hframe with
      | match_stackframes_intro res f stackBlock pc e tf te cunit an hlink
          hfun hanalyze hframeRes =>
          exact Or.inl ⟨
            .State targetStack tf (.Vptr stackBlock POfs.zero) pc
              (te # res <- tv) tm,
            .exec_return res tf (.Vptr stackBlock POfs.zero) pc te targetStack
              tv tm,
            .match_regular_states s f stackBlock pc (e # res <- v) m
              targetStack tf
              (te # res <- tv) tm cunit an htail hlink hfun hanalyze
              (hframeRes v tv hres)
              (mextends_agree
                (nlive (ge prog) stackBlock
                  (Deadcode.transfer f (prog_defmap cunit)
                    (vanalyze cunit f) pc (PMap.get pc an)).2)
                hmem)⟩

/-- `Deadcodeproof.step_simulation`. -/
theorem step_simulation [ExternalCalls]
    {state₁ state₂ : RTL.State} {t : Trace}
    (hstep : RTL.Step (ge prog) state₁ t state₂) :
    ∀ target, match_states prog state₁ target → sound_state prog state₁ →
      (exists target', RTL.Step (tge tprog) target t target' ∧
        match_states prog state₂ target') ∨
      (exists target' n, Smallstep.Plus RTL.Step (tge tprog)
          target t target' ∧
        eventually prog n state₂
          (fun future => match_states prog future target')) := by
  intro target hmatch hsound
  cases hstep with
  | exec_Inop s f sp pc e m pc' hcode =>
      have hm := hmatch
      cases hmatch
      exact simulate_Inop prog tprog s f _ pc e m pc' hcode _ hm
  | exec_Iop s f sp pc e m op args res pc' v hcode heval =>
      have hm := hmatch
      cases hmatch
      exact simulate_Iop prog tprog TRANSF s f _ pc e m op args res pc' v
        hcode heval _ hm
  | exec_Iload s f sp pc e m chunk addr args dst pc' a v hcode haddr hload =>
      have hm := hmatch
      cases hmatch
      exact simulate_Iload prog tprog TRANSF s f _ pc e m chunk addr args dst
        pc' a v hcode haddr hload _ hm hsound
  | exec_Istore s f sp pc e m chunk addr args src pc' a m' hcode haddr
      hstore =>
      have hm := hmatch
      cases hmatch
      exact simulate_Istore prog tprog TRANSF s f _ pc e m chunk addr args src
        pc' a m' hcode haddr hstore _ hm hsound
  | exec_Icall s f sp pc e m sig ros args res pc' fd hcode hfind hsig =>
      have hm := hmatch
      cases hmatch
      exact simulate_Icall prog tprog TRANSF s f _ pc e m sig ros args res pc'
        fd hcode hfind hsig _ hm
  | exec_Itailcall s f stackBlock pc e m sig ros args fd m' hcode hfind hsig
      hfree =>
      exact simulate_Itailcall prog tprog TRANSF s f stackBlock pc e m sig ros
        args fd m' hcode hfind hsig hfree target hmatch
  | exec_Ibuiltin s f sp pc e m ef args res pc' vargs t vres m' hcode hargs
      hcall =>
      have hm := hmatch
      cases hmatch
      exact simulate_Ibuiltin prog tprog TRANSF s f _ pc e m ef args res pc'
        vargs t vres m' hcode hargs hcall _ hm hsound
  | exec_Icond s f sp pc e m cond args ifso ifnot b pc' hcode heval hpc =>
      have hm := hmatch
      cases hmatch
      exact simulate_Icond prog tprog s f _ pc e m cond args ifso ifnot b pc'
        hcode heval hpc _ hm
  | exec_Ijumptable s f sp pc e m arg table n pc' hcode harg hnth =>
      have hm := hmatch
      cases hmatch
      exact simulate_Ijumptable prog tprog s f _ pc e m arg table n pc' hcode
        harg hnth _ hm
  | exec_Ireturn s f stackBlock pc e m result m' hcode hfree =>
      exact simulate_Ireturn prog tprog s f stackBlock pc e m result m' hcode
        hfree target hmatch
  | exec_function_internal s f args m m' stackBlock hargs halloc =>
      exact simulate_function_internal prog tprog s f args m m' stackBlock
        hargs halloc target hmatch
  | exec_function_external s ef args res t m m' hcall =>
      exact simulate_function_external prog tprog TRANSF s ef args res t m m'
        hcall target hmatch
  | exec_return res f sp pc e s v m =>
      exact simulate_return prog tprog res f sp pc e s v m target hmatch

/-- `Deadcodeproof.transf_initial_states`. -/
theorem transf_initial_states {state₁ : RTL.State}
    (hinit : RTL.InitialState prog state₁) :
    exists state₂, RTL.InitialState tprog state₂ ∧
      match_states prog state₁ state₂ := by
  cases hinit with
  | initial_state_intro b f m₀ hmem hsymbol hfun hsig =>
      obtain ⟨cunit, tf, hfun', htrans, hlink⟩ :=
        function_ptr_translated prog tprog TRANSF hfun
      refine ⟨.Callstate [] tf [] m₀, ?_, ?_⟩
      · apply RTL.InitialState.initial_state_intro b tf m₀
        · exact Genv.init_mem_match
            (fun cu f tf =>
              Deadcode.transf_fundef (prog_defmap cu) (romem_for cu) f =
                .ok tf)
            Eq prog TRANSF hmem
        · rw [match_program_main TRANSF,
              symbols_preserved prog tprog TRANSF]
          exact hsymbol
        · exact hfun'
        · exact (sig_function_translated (prog_defmap cunit)
            (romem_for cunit) htrans).trans hsig
      · exact .match_call_states [] f [] m₀ [] tf [] m₀ cunit .nil
          hlink htrans .lessdef_list_nil (Mem.extends_refl m₀)

omit TRANSF in
/-- `Deadcodeproof.transf_final_states`. -/
theorem transf_final_states {state₁ state₂ : RTL.State} {result : Int32}
    (hmatch : match_states prog state₁ state₂)
    (hfinal : RTL.FinalState state₁ result) :
    RTL.FinalState state₂ result := by
  cases hfinal
  cases hmatch with
  | match_return_states _ _ _ _ tv tm hstacks hres _ =>
      cases hstacks
      cases hres
      exact .final_state_intro result tm

omit TRANSF [CompilerOptions] in
private theorem eventually_and_invariant
    {G S : Type} {step : G → S → Trace → S → Prop}
    {finalState : S → Int32 → Prop} {genv : G}
    (invariant : S → Prop)
    (hpreserved : ∀ state trace state', step genv state trace state' →
      invariant state → invariant state')
    {n : Nat} {state : S} {P : S → Prop}
    (hevent : Smallstep.Eventually step finalState genv n state P)
    (hinvariant : invariant state) :
    Smallstep.Eventually step finalState genv n state
      (fun state' => P state' ∧ invariant state') := by
  induction hevent with
  | now state _ hp => exact .now state _ ⟨hp, hinvariant⟩
  | later n state _ hfinal hsilent hnext ih =>
      apply Smallstep.Eventually.later n state _ hfinal hsilent
      intro trace state' hstep
      exact ih trace state' hstep
        (hpreserved state trace state' hstep hinvariant)

omit TRANSF [CompilerOptions] in
private theorem forward_simulation_eventually_plus
    {L₁ L₂ : Smallstep.Semantics}
    (publicPreserved : ∀ id,
      L₂.symbolenv.public_symbol id = L₁.symbolenv.public_symbol id)
    (matchStates : L₁.State → L₂.State → Prop)
    (initialStates : ∀ state, L₁.initial_state state →
      exists target, L₂.initial_state target ∧ matchStates state target)
    (finalStates : ∀ state target result,
      matchStates state target → L₁.final_state state result →
      L₂.final_state target result)
    (simulation : ∀ state trace state', L₁.Step state trace state' →
      ∀ target, matchStates state target →
        (exists target', L₂.Plus target trace target' ∧
          matchStates state' target') ∨
        (exists target' n, L₂.Plus target trace target' ∧
          Smallstep.Eventually L₁.step L₁.final_state L₁.globalenv
            n state' (fun future => matchStates future target'))) :
    Smallstep.ForwardSimulation L₁ L₂ := by
  let Index := Nat × L₁.State
  let indexMeasure : Index → Nat := fun idx => idx.1
  let order : Index → Index → Prop := InvImage (fun x y : Nat => x < y)
    indexMeasure
  let indexedMatch : Index → L₁.State → L₂.State → Prop :=
    fun idx state target => idx.2 = state ∧
      Smallstep.Eventually L₁.step L₁.final_state L₁.globalenv idx.1 state
        (fun future => matchStates future target)
  apply Smallstep.ForwardSimulation.intro Index order indexedMatch
  constructor
  · exact InvImage.wf indexMeasure Nat.lt_wfRel.wf
  · intro state hinitial
    obtain ⟨target, htarget, hmatch⟩ := initialStates state hinitial
    exact ⟨(0, state), target, htarget, rfl, .now state _ hmatch⟩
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
        cases simulation state trace state' hstep target hmatch with
        | inl hregular =>
            obtain ⟨target', hplus, hmatch'⟩ := hregular
            exact ⟨(0, state'), target', Or.inl hplus, rfl,
              .now state' _ hmatch'⟩
        | inr heventual =>
            obtain ⟨target', n, hplus, hevent⟩ := heventual
            exact ⟨(n, state'), target', Or.inl hplus, rfl, hevent⟩
    | later n _ _ _ hsilent hnext =>
        have htrace : trace = E0 := hsilent trace state' hstep
        have hevent' := hnext trace state' hstep
        subst trace
        refine ⟨(n, state'), target, Or.inr ⟨.refl target, ?_⟩,
          rfl, hevent'⟩
        exact Nat.lt_succ_self n
  · exact publicPreserved

private theorem transf_program_correct_of_step [ExternalCalls]
    (stepCorrect : ∀ {state₁ trace state₂},
      RTL.Step (ge prog) state₁ trace state₂ →
      ∀ {target₁}, match_states prog state₁ target₁ →
        sound_state prog state₁ →
        (exists target₂, RTL.Step (tge tprog)
          target₁ trace target₂ ∧ match_states prog state₂ target₂) ∨
        (exists target₂ n, Smallstep.Plus RTL.Step (tge tprog)
          target₁ trace target₂ ∧ eventually prog n state₂
            (fun future => match_states prog future target₂))) :
    Smallstep.ForwardSimulation (RTL.semantics prog) (RTL.semantics tprog) := by
  let matched : RTL.State → RTL.State → Prop := fun state target =>
    match_states prog state target ∧ sound_state prog state
  have hinitial : ∀ state, RTL.InitialState prog state →
      exists target, RTL.InitialState tprog target ∧ matched state target := by
    intro state hinit
    obtain ⟨target, htarget, hmatch⟩ :=
      transf_initial_states prog tprog TRANSF hinit
    exact ⟨target, htarget, hmatch, sound_initial prog state hinit⟩
  have hfinal : ∀ state target result, matched state target →
      RTL.FinalState state result → RTL.FinalState target result := by
    intro state target result hmatch hstateFinal
    exact transf_final_states prog hmatch.1 hstateFinal
  apply forward_simulation_eventually_plus
    (senv_preserved prog tprog TRANSF).2.1 matched hinitial hfinal
  intro state trace state' hstep target hmatch
  have hsound' := sound_step prog state trace state' hstep hmatch.2
  cases stepCorrect hstep hmatch.1 hmatch.2 with
  | inl hregular =>
      obtain ⟨target', htargetStep, hmatch'⟩ := hregular
      exact Or.inl ⟨target', Smallstep.plus_one RTL.Step htargetStep,
        hmatch', hsound'⟩
  | inr heventual =>
      obtain ⟨target', n, htargetSteps, hevent⟩ := heventual
      refine Or.inr ⟨target', n, htargetSteps, ?_⟩
      exact eventually_and_invariant (sound_state prog)
        (fun source event source' hsource hs =>
          sound_step prog source event source' hsource hs)
        hevent hsound'

/-- `Deadcodeproof.transf_program_correct`. -/
theorem transf_program_correct [ExternalCalls] :
    Smallstep.ForwardSimulation (RTL.semantics prog) (RTL.semantics tprog) := by
  apply transf_program_correct_of_step prog tprog TRANSF
  intro state₁ trace state₂ hstep target₁ hmatch hsound
  exact step_simulation prog tprog TRANSF hstep target₁ hmatch hsound

end Preservation

end Deadcodeproof
end LCC
