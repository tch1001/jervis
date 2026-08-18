/-
  LCC — Lean C Compiler
  Port of CompCert `common/Memory.v` (part 1) — the memory model used in
  the dynamic semantics of all languages of the compiler: the type `Mem`
  of memory states, the basic operations (`load`, `store`, `alloc`,
  `free`, ...) and their properties up to (but not including) the
  injection/extension sections.

  Also contains `Permission`/`PermKind`/`perm_order` from common/Memtype.v,
  pending a proper home.

  Conventions:
  - Coq `Z` → Lean `Int`; Coq `nat` → Lean `Nat`; `block` → `LCC.Block`.
  - Coq `Mem.mem` → `LCC.Mem` (a structure); the operations live in
    `namespace Mem`, so downstream code reads `Mem.load` etc. as in Coq.
  - Coq sumbool decisions (`perm_dec`, `range_perm_dec`,
    `valid_access_dec`, ...) → `Decidable` instances of the same names;
    `if dec then … else …` → `if Prop then … else …` via those instances.
  - `Ptrofs.modulus` → `I64.modulus` (`Archi.ptr64 = true`, cf.
    LCC/Common/Values.lean `POfs`).
-/
import LCC.Common.Memdata
import LCC.Lib.Intv

namespace LCC

/-! ## Permissions (common/Memtype.v)

  Permissions attached to memory cells, and the order between them.
  Defined in Memtype.v in CompCert; hosted here since we do not port the
  `MEM` interface module type. -/

/-- Memtype.v `permission`: from strongest to weakest. -/
inductive Permission : Type where
  | Freeable : Permission
  | Writable : Permission
  | Readable : Permission
  | Nonempty : Permission
  deriving DecidableEq, Repr, Inhabited

/-- Memtype.v `perm_order`: `perm_order p1 p2` holds if permission `p1`
    implies (is at least as strong as) permission `p2`. -/
inductive perm_order : Permission → Permission → Prop where
  | perm_refl (p : Permission) : perm_order p p
  | perm_F_any (p : Permission) : perm_order .Freeable p
  | perm_W_R : perm_order .Writable .Readable
  | perm_any_N (p : Permission) : perm_order p .Nonempty

/-- Memtype.v `perm_order_trans`. -/
theorem perm_order_trans (p1 p2 p3 : Permission)
    (h1 : perm_order p1 p2) (h2 : perm_order p2 p3) : perm_order p1 p3 := by
  cases h1 <;> cases h2 <;>
    first
      | exact .perm_refl _
      | exact .perm_F_any _
      | exact .perm_W_R
      | exact .perm_any_N _

/-- Memory.v `Mem.perm_order_dec` (a `Remark` there), as a `Decidable`
    instance. -/
instance perm_order_dec (p1 p2 : Permission) : Decidable (perm_order p1 p2) :=
  match p1, p2 with
  | .Freeable, _ => isTrue (.perm_F_any _)
  | .Writable, .Freeable => isFalse (fun h => nomatch h)
  | .Writable, .Writable => isTrue (.perm_refl _)
  | .Writable, .Readable => isTrue .perm_W_R
  | .Writable, .Nonempty => isTrue (.perm_any_N _)
  | .Readable, .Freeable => isFalse (fun h => nomatch h)
  | .Readable, .Writable => isFalse (fun h => nomatch h)
  | .Readable, .Readable => isTrue (.perm_refl _)
  | .Readable, .Nonempty => isTrue (.perm_any_N _)
  | .Nonempty, .Freeable => isFalse (fun h => nomatch h)
  | .Nonempty, .Writable => isFalse (fun h => nomatch h)
  | .Nonempty, .Readable => isFalse (fun h => nomatch h)
  | .Nonempty, .Nonempty => isTrue (.perm_refl _)

/-- Memtype.v `perm_kind`: the two kinds of permissions carried by each
    memory cell — maximal permission and current permission. -/
inductive PermKind : Type where
  | Max : PermKind
  | Cur : PermKind
  deriving DecidableEq, Repr, Inhabited

/-! ## The memory state (`Module Mem`, representation) -/

namespace Mem

/-- Memory.v `Mem.perm_order'`. -/
def perm_order' (po : Option Permission) (p : Permission) : Prop :=
  match po with
  | some p' => perm_order p' p
  | none => False

/-- Memory.v `Mem.perm_order''`. -/
def perm_order'' (po1 po2 : Option Permission) : Prop :=
  match po1, po2 with
  | some p1, some p2 => perm_order p1 p2
  | _, none => True
  | none, some _ => False

/-- Memory.v `Mem.perm_order'_dec` (a `Remark` there). -/
instance perm_order'_dec (po : Option Permission) (p : Permission) :
    Decidable (perm_order' po p) :=
  match po with
  | some p' => perm_order_dec p' p
  | none => isFalse (fun h => h)

end Mem

/-- Memory.v `Mem.mem'` (with `mem := mem'`): a memory state, i.e. block
    contents (`block → offset → memval`), access rights
    (`block → offset → perm_kind → option permission`), the next fresh
    block, and the three well-formedness invariants of `mkmem`. -/
structure Mem : Type where
  mem_contents : PMap.t (ZMap.t Memval)
  mem_access : PMap.t (Int → PermKind → Option Permission)
  nextblock : Block
  access_max : ∀ (b : Block) (ofs : Int),
    Mem.perm_order'' (PMap.get b mem_access ofs .Max)
      (PMap.get b mem_access ofs .Cur)
  nextblock_noaccess : ∀ (b : Block) (ofs : Int) (k : PermKind),
    ¬ Pos.lt b nextblock → PMap.get b mem_access ofs k = none
  contents_default : ∀ b : Block, (PMap.get b mem_contents).1 = .Undef

namespace Mem

/-- Memory.v `Mem.mkmem_ext`: two memory states with the same data
    components are equal (proof fields are propositionally irrelevant). -/
theorem mkmem_ext {cont1 cont2 : PMap.t (ZMap.t Memval)}
    {acc1 acc2 : PMap.t (Int → PermKind → Option Permission)}
    {next1 next2 : Block} {a1 b1 c1 a2 b2 c2}
    (hcont : cont1 = cont2) (hacc : acc1 = acc2) (hnext : next1 = next2) :
    Mem.mk cont1 acc1 next1 a1 b1 c1 = Mem.mk cont2 acc2 next2 a2 b2 c2 := by
  subst hcont hacc hnext
  rfl

/-! ## Validity of blocks and accesses -/

/-- Memory.v `Mem.valid_block`: a block address is valid if it was
    previously allocated. It remains valid even after being freed. -/
def valid_block (m : Mem) (b : Block) : Prop := Pos.lt b m.nextblock

/-- Memory.v `Mem.valid_block` is decidable (Coq uses `plt` directly). -/
instance valid_block_dec (m : Mem) (b : Block) : Decidable (valid_block m b) :=
  inferInstanceAs (Decidable (Pos.lt b m.nextblock))

/-- Memory.v `Mem.valid_not_valid_diff`. -/
theorem valid_not_valid_diff (m : Mem) (b b' : Block)
    (h : valid_block m b) (h' : ¬ valid_block m b') : b ≠ b' := by
  intro he; subst he; exact h' h

/-- Memory.v `Mem.perm`: permission `p` at offset `ofs` of block `b`,
    for permission kind `k`. -/
def perm (m : Mem) (b : Block) (ofs : Int) (k : PermKind) (p : Permission) :
    Prop :=
  perm_order' (PMap.get b m.mem_access ofs k) p

/-- Memory.v `Mem.perm_implies`. -/
theorem perm_implies (m : Mem) (b : Block) (ofs : Int) (k : PermKind)
    (p1 p2 : Permission) (h : perm m b ofs k p1) (ho : perm_order p1 p2) :
    perm m b ofs k p2 := by
  unfold perm perm_order' at *
  cases hacc : PMap.get b m.mem_access ofs k with
  | none => rw [hacc] at h; exact h.elim
  | some p' => rw [hacc] at h; exact perm_order_trans p' p1 p2 h ho

/-- Memory.v `Mem.perm_cur_max`. -/
theorem perm_cur_max (m : Mem) (b : Block) (ofs : Int) (p : Permission)
    (h : perm m b ofs .Cur p) : perm m b ofs .Max p := by
  have hmax := m.access_max b ofs
  unfold perm perm_order' at *
  cases hc : PMap.get b m.mem_access ofs .Cur with
  | none => rw [hc] at h; exact h.elim
  | some pc =>
    rw [hc] at h hmax
    cases hm : PMap.get b m.mem_access ofs .Max with
    | none => rw [hm] at hmax; unfold perm_order'' at hmax; exact hmax.elim
    | some pm =>
      rw [hm] at hmax
      exact perm_order_trans pm pc p hmax h

/-- Memory.v `Mem.perm_cur`. -/
theorem perm_cur (m : Mem) (b : Block) (ofs : Int) (k : PermKind)
    (p : Permission) (h : perm m b ofs .Cur p) : perm m b ofs k p := by
  cases k with
  | Cur => exact h
  | Max => exact perm_cur_max m b ofs p h

/-- Memory.v `Mem.perm_max`. -/
theorem perm_max (m : Mem) (b : Block) (ofs : Int) (k : PermKind)
    (p : Permission) (h : perm m b ofs k p) : perm m b ofs .Max p := by
  cases k with
  | Max => exact h
  | Cur => exact perm_cur_max m b ofs p h

/-- Memory.v `Mem.perm_valid_block`. -/
theorem perm_valid_block (m : Mem) (b : Block) (ofs : Int) (k : PermKind)
    (p : Permission) (h : perm m b ofs k p) : valid_block m b := by
  by_cases hv : Pos.lt b m.nextblock
  · exact hv
  · have := m.nextblock_noaccess b ofs k hv
    unfold perm at h
    rw [this] at h
    exact h.elim

/-- Memory.v `Mem.perm_dec`. -/
instance perm_dec (m : Mem) (b : Block) (ofs : Int) (k : PermKind)
    (p : Permission) : Decidable (perm m b ofs k p) :=
  perm_order'_dec _ _

/-- Memory.v `Mem.range_perm`. -/
def range_perm (m : Mem) (b : Block) (lo hi : Int) (k : PermKind)
    (p : Permission) : Prop :=
  ∀ ofs : Int, lo ≤ ofs ∧ ofs < hi → perm m b ofs k p

/-- Memory.v `Mem.range_perm_implies`. -/
theorem range_perm_implies (m : Mem) (b : Block) (lo hi : Int) (k : PermKind)
    (p1 p2 : Permission) (h : range_perm m b lo hi k p1)
    (ho : perm_order p1 p2) : range_perm m b lo hi k p2 :=
  fun ofs hofs => perm_implies m b ofs k p1 p2 (h ofs hofs) ho

/-- Memory.v `Mem.range_perm_cur`. -/
theorem range_perm_cur (m : Mem) (b : Block) (lo hi : Int) (k : PermKind)
    (p : Permission) (h : range_perm m b lo hi .Cur p) :
    range_perm m b lo hi k p :=
  fun ofs hofs => perm_cur m b ofs k p (h ofs hofs)

/-- Memory.v `Mem.range_perm_max`. -/
theorem range_perm_max (m : Mem) (b : Block) (lo hi : Int) (k : PermKind)
    (p : Permission) (h : range_perm m b lo hi k p) :
    range_perm m b lo hi .Max p :=
  fun ofs hofs => perm_max m b ofs k p (h ofs hofs)

/-- Memory.v `Mem.range_perm_dec` (Coq inducts on `Zwf`; here we reduce
    the bounded `Int` quantifier to a bounded `Nat` quantifier). -/
instance range_perm_dec (m : Mem) (b : Block) (lo hi : Int) (k : PermKind)
    (p : Permission) : Decidable (range_perm m b lo hi k p) :=
  decidable_of_iff
    (∀ n : Nat, n < (hi - lo).toNat → perm m b (lo + n) k p)
    (by
      constructor
      · intro h ofs hofs
        have heq : lo + ((ofs - lo).toNat : Int) = ofs := by omega
        have := h (ofs - lo).toNat (by omega)
        rwa [heq] at this
      · intro h n hn
        exact h (lo + n) (by omega))

/-- Coqlib.v `Zdivide_dec` (needed for `valid_access_dec`).
    TODO(coqlib): move to LCC/Lib/Coqlib.lean. -/
instance Zdivide_dec (p q : Int) : Decidable (p ∣ q) :=
  decidable_of_iff (q % p = 0) Int.dvd_iff_emod_eq_zero.symm

/-- Memory.v `Mem.valid_access`: a memory access of chunk `chunk` is
    possible in `m` at `(b, ofs)` with current permission `p`: the whole
    range has permission `p` and the offset is properly aligned. -/
def valid_access (m : Mem) (chunk : MemoryChunk) (b : Block) (ofs : Int)
    (p : Permission) : Prop :=
  range_perm m b ofs (ofs + size_chunk chunk) .Cur p ∧
  align_chunk chunk ∣ ofs

/-- Memory.v `Mem.valid_access_implies`. -/
theorem valid_access_implies (m : Mem) (chunk : MemoryChunk) (b : Block)
    (ofs : Int) (p1 p2 : Permission)
    (h : valid_access m chunk b ofs p1) (ho : perm_order p1 p2) :
    valid_access m chunk b ofs p2 :=
  ⟨range_perm_implies m b ofs (ofs + size_chunk chunk) .Cur p1 p2 h.1 ho, h.2⟩

/-- Memory.v `Mem.valid_access_freeable_any`. -/
theorem valid_access_freeable_any (m : Mem) (chunk : MemoryChunk) (b : Block)
    (ofs : Int) (p : Permission)
    (h : valid_access m chunk b ofs .Freeable) :
    valid_access m chunk b ofs p :=
  valid_access_implies m chunk b ofs .Freeable p h (.perm_F_any p)

/-- Memory.v `Mem.valid_access_valid_block`. -/
theorem valid_access_valid_block (m : Mem) (chunk : MemoryChunk) (b : Block)
    (ofs : Int) (h : valid_access m chunk b ofs .Nonempty) :
    valid_block m b := by
  have hp : perm m b ofs .Cur .Nonempty := by
    apply h.1
    have := size_chunk_pos chunk
    omega
  exact perm_valid_block m b ofs .Cur .Nonempty hp

/-- Memory.v `Mem.valid_access_perm`. -/
theorem valid_access_perm (m : Mem) (chunk : MemoryChunk) (b : Block)
    (ofs : Int) (k : PermKind) (p : Permission)
    (h : valid_access m chunk b ofs p) : perm m b ofs k p := by
  apply perm_cur
  apply h.1
  have := size_chunk_pos chunk
  omega

/-- Memory.v `Mem.valid_access_compat`. -/
theorem valid_access_compat (m : Mem) (chunk1 chunk2 : MemoryChunk)
    (b : Block) (ofs : Int) (p : Permission)
    (hsz : size_chunk chunk1 = size_chunk chunk2)
    (hal : align_chunk chunk2 ≤ align_chunk chunk1)
    (h : valid_access m chunk1 b ofs p) : valid_access m chunk2 b ofs p := by
  obtain ⟨hr, hd⟩ := h
  rw [hsz] at hr
  exact ⟨hr, Int.dvd_trans (align_le_divides chunk2 chunk1 hal) hd⟩

/-- Memory.v `Mem.valid_access_dec`. -/
instance valid_access_dec (m : Mem) (chunk : MemoryChunk) (b : Block)
    (ofs : Int) (p : Permission) : Decidable (valid_access m chunk b ofs p) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Memory.v `Mem.valid_pointer`: `true` iff the address `(b, ofs)` is
    nonempty in `m`. -/
def valid_pointer (m : Mem) (b : Block) (ofs : Int) : Bool :=
  decide (perm m b ofs .Cur .Nonempty)

/-- Memory.v `Mem.valid_pointer_nonempty_perm`. -/
theorem valid_pointer_nonempty_perm (m : Mem) (b : Block) (ofs : Int) :
    valid_pointer m b ofs = true ↔ perm m b ofs .Cur .Nonempty :=
  decide_eq_true_iff

/-- Memory.v `Mem.valid_pointer_valid_access`. -/
theorem valid_pointer_valid_access (m : Mem) (b : Block) (ofs : Int) :
    valid_pointer m b ofs = true ↔
      valid_access m .Mint8unsigned b ofs .Nonempty := by
  rw [valid_pointer_nonempty_perm]
  constructor
  · intro h
    constructor
    · intro ofs' hofs'
      have : ofs' = ofs := by
        simp only [size_chunk] at hofs'
        omega
      rwa [this]
    · exact Int.one_dvd ofs
  · intro h
    apply h.1
    simp only [size_chunk]
    omega

/-- Memory.v `Mem.weak_valid_pointer`: valid pointer, or one past the
    end of a valid region (C's one-past-the-end pointers). -/
def weak_valid_pointer (m : Mem) (b : Block) (ofs : Int) : Bool :=
  valid_pointer m b ofs || valid_pointer m b (ofs - 1)

/-- Memory.v `Mem.weak_valid_pointer_spec`. -/
theorem weak_valid_pointer_spec (m : Mem) (b : Block) (ofs : Int) :
    weak_valid_pointer m b ofs = true ↔
      valid_pointer m b ofs = true ∨ valid_pointer m b (ofs - 1) = true := by
  simp [weak_valid_pointer]

/-- Memory.v `Mem.valid_pointer_implies`. -/
theorem valid_pointer_implies (m : Mem) (b : Block) (ofs : Int)
    (h : valid_pointer m b ofs = true) : weak_valid_pointer m b ofs = true :=
  (weak_valid_pointer_spec m b ofs).mpr (Or.inl h)

/-! ## Operations over memory stores -/

/-- Memory.v `Mem.empty`: the initial store. -/
def empty : Mem where
  mem_contents := PMap.init (ZMap.init .Undef)
  mem_access := PMap.init (fun _ _ => none)
  nextblock := .xH
  access_max := fun _ _ => trivial
  nextblock_noaccess := fun _ _ _ _ => rfl
  contents_default := fun _ => rfl

/-- Memory.v `Mem.alloc`: allocation of a fresh block with bounds
    `[lo, hi)`. Never fails: the memory model is infinite. -/
def alloc (m : Mem) (lo hi : Int) : Mem × Block :=
  ({ mem_contents := PMap.set m.nextblock (ZMap.init .Undef) m.mem_contents
     mem_access := PMap.set m.nextblock
       (fun ofs _ => if lo ≤ ofs ∧ ofs < hi then some .Freeable else none)
       m.mem_access
     nextblock := m.nextblock.succ
     access_max := by
       intro b ofs
       rw [PMap.gsspec]
       by_cases hb : b = m.nextblock
       · simp only [if_pos hb]
         by_cases hc : lo ≤ ofs ∧ ofs < hi
         · simp only [if_pos hc]; exact .perm_refl _
         · simp only [if_neg hc]; trivial
       · simp only [if_neg hb]; exact m.access_max b ofs
     nextblock_noaccess := by
       intro b ofs k h
       rw [PMap.gsspec]
       by_cases hb : b = m.nextblock
       · exact absurd (hb ▸ Pos.lt_succ m.nextblock) h
       · simp only [if_neg hb]
         exact m.nextblock_noaccess b ofs k fun hlt => h (Pos.lt_trans_succ hlt)
     contents_default := by
       intro b
       rw [PMap.gsspec]
       by_cases hb : b = m.nextblock
       · simp only [if_pos hb]; rfl
       · simp only [if_neg hb]; exact m.contents_default b },
   m.nextblock)

/-- Memory.v `Mem.unchecked_free`: invalidate the range `[lo, hi)` of
    block `b`, without any permission check. -/
def unchecked_free (m : Mem) (b : Block) (lo hi : Int) : Mem where
  mem_contents := m.mem_contents
  mem_access := PMap.set b
    (fun ofs k => if lo ≤ ofs ∧ ofs < hi then none
                  else PMap.get b m.mem_access ofs k)
    m.mem_access
  nextblock := m.nextblock
  access_max := by
    intro b0 ofs
    rw [PMap.gsspec]
    by_cases hb : b0 = b
    · simp only [if_pos hb]
      by_cases hc : lo ≤ ofs ∧ ofs < hi
      · simp only [if_pos hc]; trivial
      · simp only [if_neg hc]; subst hb; exact m.access_max b0 ofs
    · simp only [if_neg hb]; exact m.access_max b0 ofs
  nextblock_noaccess := by
    intro b0 ofs k h
    rw [PMap.gsspec]
    by_cases hb : b0 = b
    · simp only [if_pos hb]
      by_cases hc : lo ≤ ofs ∧ ofs < hi
      · simp only [if_pos hc]
      · simp only [if_neg hc]; subst hb; exact m.nextblock_noaccess b0 ofs k h
    · simp only [if_neg hb]; exact m.nextblock_noaccess b0 ofs k h
  contents_default := m.contents_default

/-- Memory.v `Mem.free`: free (invalidate) the range `[lo, hi)` of block
    `b`; requires `Freeable` current permission on the whole range. -/
def free (m : Mem) (b : Block) (lo hi : Int) : Option Mem :=
  if range_perm m b lo hi .Cur .Freeable
  then some (unchecked_free m b lo hi)
  else none

/-- Memory.v `Mem.free_list`. -/
def free_list (m : Mem) : List (Block × Int × Int) → Option Mem
  | [] => some m
  | (b, lo, hi) :: l' =>
      match free m b lo hi with
      | none => none
      | some m' => free_list m' l'

/-- Memory.v `Mem.getN`: read `n` adjacent bytes in a block content. -/
def getN : Nat → Int → ZMap.t Memval → List Memval
  | 0, _, _ => []
  | n' + 1, p, c => ZMap.get p c :: getN n' (p + 1) c

/-- Memory.v `Mem.load`: read chunk `chunk` in `m` at `(b, ofs)`;
    `none` if the accessed bytes are not readable. -/
def load (chunk : MemoryChunk) (m : Mem) (b : Block) (ofs : Int) :
    Option Val :=
  if valid_access m chunk b ofs .Readable then
    some (decode_val chunk
      (getN (size_chunk_nat chunk) ofs (PMap.get b m.mem_contents)))
  else none

/-- Memory.v `Mem.loadv`: like `load` but with the address given as a
    value, which must be a pointer (`Ptrofs.modulus = I64.modulus` at
    `Archi.ptr64 = true`). -/
def loadv (chunk : MemoryChunk) (m : Mem) (addr : Val) : Option Val :=
  match addr with
  | Vptr b ofs =>
      if POfs.unsigned ofs + size_chunk chunk ≤ I64.modulus
      then load chunk m b (POfs.unsigned ofs)
      else none
  | _ => none

/-- Memory.v `Mem.loadbytes`: read `n` consecutive bytes at `(b, ofs)`;
    `none` if the accessed locations are not readable. -/
def loadbytes (m : Mem) (b : Block) (ofs n : Int) : Option (List Memval) :=
  if range_perm m b ofs (ofs + n) .Cur .Readable
  then some (getN n.toNat ofs (PMap.get b m.mem_contents))
  else none

/-- Memory.v `Mem.setN`: write the list of bytes `vl` at successive
    offsets starting at `p`. -/
def setN : List Memval → Int → ZMap.t Memval → ZMap.t Memval
  | [], _, c => c
  | v :: vl', p, c => setN vl' (p + 1) (ZMap.set p v c)

/-- Memory.v `Mem.setN_other` (a `Remark` there). -/
theorem setN_other (vl : List Memval) (c : ZMap.t Memval) (p q : Int)
    (h : ∀ r : Int, p ≤ r ∧ r < p + vl.length → r ≠ q) :
    ZMap.get q (setN vl p c) = ZMap.get q c := by
  induction vl generalizing p c with
  | nil => rfl
  | cons a vl' ih =>
    show ZMap.get q (setN vl' (p + 1) (ZMap.set p a c)) = ZMap.get q c
    rw [ih (ZMap.set p a c) (p + 1)
      (fun r hr => h r (by simp at hr ⊢; omega))]
    exact ZMap.gso q p a c
      (Ne.symm (h p (by simp; omega)))

/-- Memory.v `Mem.setN_outside` (a `Remark` there). -/
theorem setN_outside (vl : List Memval) (c : ZMap.t Memval) (p q : Int)
    (h : q < p ∨ q ≥ p + vl.length) :
    ZMap.get q (setN vl p c) = ZMap.get q c := by
  apply setN_other
  intro r hr
  omega

/-- Memory.v `Mem.getN_setN_same` (a `Remark` there). -/
theorem getN_setN_same (vl : List Memval) (p : Int) (c : ZMap.t Memval) :
    getN vl.length p (setN vl p c) = vl := by
  induction vl generalizing p c with
  | nil => rfl
  | cons a vl' ih =>
    show ZMap.get p (setN vl' (p + 1) (ZMap.set p a c)) ::
      getN vl'.length (p + 1) (setN vl' (p + 1) (ZMap.set p a c)) = a :: vl'
    rw [setN_outside vl' (ZMap.set p a c) (p + 1) p (by omega),
      ZMap.gss, ih]

/-- Memory.v `Mem.getN_exten` (a `Remark` there). -/
theorem getN_exten (c1 c2 : ZMap.t Memval) (n : Nat) (p : Int)
    (h : ∀ i : Int, p ≤ i ∧ i < p + n → ZMap.get i c1 = ZMap.get i c2) :
    getN n p c1 = getN n p c2 := by
  induction n generalizing p with
  | zero => rfl
  | succ n' ih =>
    show ZMap.get p c1 :: getN n' (p + 1) c1 =
      ZMap.get p c2 :: getN n' (p + 1) c2
    rw [h p (by omega), ih (p + 1) (fun i hi => h i (by omega))]

/-- Memory.v `Mem.getN_setN_disjoint` (a `Remark` there). -/
theorem getN_setN_disjoint (vl : List Memval) (q : Int) (c : ZMap.t Memval)
    (n : Nat) (p : Int)
    (h : Intv.disjoint (p, p + n) (q, q + vl.length)) :
    getN n p (setN vl q c) = getN n p c := by
  apply getN_exten
  intro i hi
  apply setN_other
  intro r hr he
  subst he
  exact h r hi hr

/-- Memory.v `Mem.getN_setN_outside` (a `Remark` there). -/
theorem getN_setN_outside (vl : List Memval) (q : Int) (c : ZMap.t Memval)
    (n : Nat) (p : Int)
    (h : p + n ≤ q ∨ q + vl.length ≤ p) :
    getN n p (setN vl q c) = getN n p c := by
  apply getN_setN_disjoint
  exact Intv.disjoint_range _ _ h

/-- Memory.v `Mem.setN_default` (a `Remark` there). -/
theorem setN_default (vl : List Memval) (q : Int) (c : ZMap.t Memval) :
    (setN vl q c).1 = c.1 := by
  induction vl generalizing q c with
  | nil => rfl
  | cons a vl' ih =>
    show (setN vl' (q + 1) (ZMap.set q a c)).1 = c.1
    rw [ih]
    rfl

/-- Memory.v `Mem.store`: write value `v` with chunk `chunk` in `m` at
    `(b, ofs)`; `none` if the accessed bytes are not writable. -/
def store (chunk : MemoryChunk) (m : Mem) (b : Block) (ofs : Int) (v : Val) :
    Option Mem :=
  if valid_access m chunk b ofs .Writable then
    some { mem_contents := PMap.set b
             (setN (encode_val chunk v) ofs (PMap.get b m.mem_contents))
             m.mem_contents
           mem_access := m.mem_access
           nextblock := m.nextblock
           access_max := m.access_max
           nextblock_noaccess := m.nextblock_noaccess
           contents_default := by
             intro b0
             rw [PMap.gsspec]
             by_cases hb : b0 = b
             · simp only [if_pos hb]
               rw [setN_default]
               exact m.contents_default b
             · simp only [if_neg hb]
               exact m.contents_default b0 }
  else none

/-- Memory.v `Mem.storev`: like `store` but with the address given as a
    value, which must be a pointer. -/
def storev (chunk : MemoryChunk) (m : Mem) (addr v : Val) : Option Mem :=
  match addr with
  | Vptr b ofs =>
      if POfs.unsigned ofs + size_chunk chunk ≤ I64.modulus
      then store chunk m b (POfs.unsigned ofs) v
      else none
  | _ => none

/-- Memory.v `Mem.storebytes`: write the given bytes at `(b, ofs)`;
    `none` if the accessed locations are not writable. -/
def storebytes (m : Mem) (b : Block) (ofs : Int) (bytes : List Memval) :
    Option Mem :=
  if range_perm m b ofs (ofs + bytes.length) .Cur .Writable then
    some { mem_contents := PMap.set b
             (setN bytes ofs (PMap.get b m.mem_contents)) m.mem_contents
           mem_access := m.mem_access
           nextblock := m.nextblock
           access_max := m.access_max
           nextblock_noaccess := m.nextblock_noaccess
           contents_default := by
             intro b0
             rw [PMap.gsspec]
             by_cases hb : b0 = b
             · simp only [if_pos hb]
               rw [setN_default]
               exact m.contents_default b
             · simp only [if_neg hb]
               exact m.contents_default b0 }
  else none

/-- Memory.v `Mem.drop_perm`: set the max permissions of range
    `[lo, hi)` of block `b` to `p`; requires `Freeable` current
    permission on the range. -/
def drop_perm (m : Mem) (b : Block) (lo hi : Int) (p : Permission) :
    Option Mem :=
  if H : range_perm m b lo hi .Cur .Freeable then
    some { mem_contents := m.mem_contents
           mem_access := PMap.set b
             (fun ofs k => if lo ≤ ofs ∧ ofs < hi then some p
                           else PMap.get b m.mem_access ofs k)
             m.mem_access
           nextblock := m.nextblock
           access_max := by
             intro b0 ofs
             rw [PMap.gsspec]
             by_cases hb : b0 = b
             · simp only [if_pos hb]
               by_cases hc : lo ≤ ofs ∧ ofs < hi
               · simp only [if_pos hc]; exact .perm_refl _
               · simp only [if_neg hc]; subst hb; exact m.access_max b0 ofs
             · simp only [if_neg hb]; exact m.access_max b0 ofs
           nextblock_noaccess := by
             intro b0 ofs k h
             have hnoacc := m.nextblock_noaccess b0 ofs k h
             rw [PMap.gsspec]
             by_cases hb : b0 = b
             · simp only [if_pos hb]
               by_cases hc : lo ≤ ofs ∧ ofs < hi
               · exfalso
                 have hp : perm m b ofs .Cur .Freeable := H ofs hc
                 have hp' : perm m b0 ofs .Cur .Freeable := by rwa [hb]
                 unfold perm at hp'
                 rw [m.nextblock_noaccess b0 ofs .Cur h] at hp'
                 exact hp'
               · simp only [if_neg hc]; subst hb; exact hnoacc
             · simp only [if_neg hb]; exact hnoacc
           contents_default := m.contents_default }
  else none

/-! ## Properties of the memory operations -/

/-! ### Properties of the empty store -/

/-- Memory.v `Mem.nextblock_empty`. -/
theorem nextblock_empty : nextblock empty = .xH := rfl

/-- Memory.v `Mem.perm_empty`. -/
theorem perm_empty (b : Block) (ofs : Int) (k : PermKind) (p : Permission) :
    ¬ perm empty b ofs k p := fun h => h

/-- Memory.v `Mem.valid_access_empty`. -/
theorem valid_access_empty (chunk : MemoryChunk) (b : Block) (ofs : Int)
    (p : Permission) : ¬ valid_access empty chunk b ofs p := by
  intro h
  exact perm_empty b ofs .Cur p
    (h.1 ofs (by have := size_chunk_pos chunk; omega))

/-! ### Properties related to `load` -/

/-- Memory.v `Mem.valid_access_load`. -/
theorem valid_access_load (m : Mem) (chunk : MemoryChunk) (b : Block)
    (ofs : Int) (h : valid_access m chunk b ofs .Readable) :
    ∃ v, load chunk m b ofs = some v :=
  ⟨_, by unfold load; rw [if_pos h]⟩

/-- Memory.v `Mem.load_valid_access`. -/
theorem load_valid_access (m : Mem) (chunk : MemoryChunk) (b : Block)
    (ofs : Int) (v : Val) (h : load chunk m b ofs = some v) :
    valid_access m chunk b ofs .Readable := by
  by_cases hv : valid_access m chunk b ofs .Readable
  · exact hv
  · simp [load, hv] at h

/-- Memory.v `Mem.load_result`. -/
theorem load_result (chunk : MemoryChunk) (m : Mem) (b : Block) (ofs : Int)
    (v : Val) (h : load chunk m b ofs = some v) :
    v = decode_val chunk
      (getN (size_chunk_nat chunk) ofs (PMap.get b m.mem_contents)) := by
  by_cases hv : valid_access m chunk b ofs .Readable
  · unfold load at h
    rw [if_pos hv] at h
    injection h with h
    exact h.symm
  · simp [load, hv] at h

/-- Memory.v `Mem.load_type`. -/
theorem load_type (m : Mem) (chunk : MemoryChunk) (b : Block) (ofs : Int)
    (v : Val) (h : load chunk m b ofs = some v) :
    Val.has_type v (type_of_chunk chunk) := by
  rw [load_result chunk m b ofs v h]
  exact decode_val_type chunk _

/-- Memory.v `Mem.load_xtype`. -/
theorem load_xtype (m : Mem) (chunk : MemoryChunk) (b : Block) (ofs : Int)
    (v : Val) (h : load chunk m b ofs = some v) :
    Val.has_rettype v (xtype_of_chunk chunk) := by
  rw [load_result chunk m b ofs v h]
  exact decode_val_xtype chunk _

/-- Memory.v `Mem.load_cast`. -/
theorem load_cast (m : Mem) (chunk : MemoryChunk) (b : Block) (ofs : Int)
    (v : Val) (h : load chunk m b ofs = some v) :
    match chunk with
    | .Mbool => v = Val.norm_bool v
    | .Mint8signed => v = Val.sign_ext 8 v
    | .Mint8unsigned => v = Val.zero_ext 8 v
    | .Mint16signed => v = Val.sign_ext 16 v
    | .Mint16unsigned => v = Val.zero_ext 16 v
    | _ => True := by
  have hres := load_result chunk m b ofs v h
  subst hres
  have hd := decode_val_cast chunk
    (getN (size_chunk_nat chunk) ofs (PMap.get b m.mem_contents))
  cases chunk <;> exact hd

/-- Memory.v `Mem.load_bool_int8_unsigned`. -/
theorem load_bool_int8_unsigned (m : Mem) (b : Block) (ofs : Int) :
    load .Mbool m b ofs =
      (load .Mint8unsigned m b ofs).map Val.norm_bool := by
  have hacc : valid_access m .Mint8unsigned b ofs .Readable ↔
      valid_access m .Mbool b ofs .Readable := Iff.rfl
  unfold load
  by_cases hv : valid_access m .Mint8unsigned b ofs .Readable
  · rw [if_pos hv, if_pos (hacc.mp hv)]
    show some (decode_val .Mbool (getN 1 ofs (PMap.get b m.mem_contents))) =
      (some (decode_val .Mint8unsigned
        (getN 1 ofs (PMap.get b m.mem_contents)))).map Val.norm_bool
    cases hpb : proj_bytes (getN 1 ofs (PMap.get b m.mem_contents)) with
    | none => simp [decode_val, hpb]; rfl
    | some bl => simp [decode_val, hpb]
  · rw [if_neg hv, if_neg (fun h2 => hv (hacc.mpr h2))]
    rfl

/-- Memory.v `Mem.load_int8_signed_unsigned`. -/
theorem load_int8_signed_unsigned (m : Mem) (b : Block) (ofs : Int) :
    load .Mint8signed m b ofs =
      (load .Mint8unsigned m b ofs).map (Val.sign_ext 8) := by
  have hacc : valid_access m .Mint8unsigned b ofs .Readable ↔
      valid_access m .Mint8signed b ofs .Readable := Iff.rfl
  unfold load
  by_cases hv : valid_access m .Mint8unsigned b ofs .Readable
  · rw [if_pos hv, if_pos (hacc.mp hv)]
    show some (decode_val .Mint8signed
        (getN 1 ofs (PMap.get b m.mem_contents))) =
      (some (decode_val .Mint8unsigned
        (getN 1 ofs (PMap.get b m.mem_contents)))).map (Val.sign_ext 8)
    cases hpb : proj_bytes (getN 1 ofs (PMap.get b m.mem_contents)) with
    | none => simp [decode_val, hpb]; rfl
    | some bl =>
      simp [decode_val, hpb, Val.sign_ext,
        I32.sign_ext_zero_ext 8 (I32.repr (decode_int bl)) (by omega)]
  · rw [if_neg hv, if_neg (fun h2 => hv (hacc.mpr h2))]
    rfl

/-- Memory.v `Mem.load_int16_signed_unsigned`. -/
theorem load_int16_signed_unsigned (m : Mem) (b : Block) (ofs : Int) :
    load .Mint16signed m b ofs =
      (load .Mint16unsigned m b ofs).map (Val.sign_ext 16) := by
  have hacc : valid_access m .Mint16unsigned b ofs .Readable ↔
      valid_access m .Mint16signed b ofs .Readable := Iff.rfl
  unfold load
  by_cases hv : valid_access m .Mint16unsigned b ofs .Readable
  · rw [if_pos hv, if_pos (hacc.mp hv)]
    show some (decode_val .Mint16signed
        (getN 2 ofs (PMap.get b m.mem_contents))) =
      (some (decode_val .Mint16unsigned
        (getN 2 ofs (PMap.get b m.mem_contents)))).map (Val.sign_ext 16)
    cases hpb : proj_bytes (getN 2 ofs (PMap.get b m.mem_contents)) with
    | none => simp [decode_val, hpb]; rfl
    | some bl =>
      simp [decode_val, hpb, Val.sign_ext,
        I32.sign_ext_zero_ext 16 (I32.repr (decode_int bl)) (by omega)]
  · rw [if_neg hv, if_neg (fun h2 => hv (hacc.mpr h2))]
    rfl

/-- Memory.v `Mem.loadv_load`. -/
theorem loadv_load (chunk : MemoryChunk) (b : Block) (ofs : Ptrofs) (v : Val)
    (m : Mem) (h : loadv chunk m (Vptr b ofs) = some v) :
    load chunk m b (POfs.unsigned ofs) = some v := by
  simp only [loadv] at h
  by_cases hle : POfs.unsigned ofs + size_chunk chunk ≤ I64.modulus
  · rwa [if_pos hle] at h
  · rw [if_neg hle] at h
    exact nomatch h

/-! ### Properties related to `loadbytes` -/

/-- Memory.v `Mem.range_perm_loadbytes`. -/
theorem range_perm_loadbytes (m : Mem) (b : Block) (ofs len : Int)
    (h : range_perm m b ofs (ofs + len) .Cur .Readable) :
    ∃ bytes, loadbytes m b ofs len = some bytes :=
  ⟨_, by unfold loadbytes; rw [if_pos h]⟩

/-- Memory.v `Mem.loadbytes_range_perm`. -/
theorem loadbytes_range_perm (m : Mem) (b : Block) (ofs len : Int)
    (bytes : List Memval) (h : loadbytes m b ofs len = some bytes) :
    range_perm m b ofs (ofs + len) .Cur .Readable := by
  by_cases hr : range_perm m b ofs (ofs + len) .Cur .Readable
  · exact hr
  · simp [loadbytes, hr] at h

/-- Memory.v `Mem.loadbytes_load`. -/
theorem loadbytes_load (chunk : MemoryChunk) (m : Mem) (b : Block) (ofs : Int)
    (bytes : List Memval)
    (h : loadbytes m b ofs (size_chunk chunk) = some bytes)
    (ha : align_chunk chunk ∣ ofs) :
    load chunk m b ofs = some (decode_val chunk bytes) := by
  have hr := loadbytes_range_perm m b ofs (size_chunk chunk) bytes h
  unfold loadbytes at h
  rw [if_pos hr] at h
  injection h with h
  unfold load
  have hva : valid_access m chunk b ofs .Readable := ⟨hr, ha⟩
  rw [if_pos hva, ← h]
  rfl

/-- Memory.v `Mem.load_loadbytes`. -/
theorem load_loadbytes (chunk : MemoryChunk) (m : Mem) (b : Block) (ofs : Int)
    (v : Val) (h : load chunk m b ofs = some v) :
    ∃ bytes, loadbytes m b ofs (size_chunk chunk) = some bytes ∧
      v = decode_val chunk bytes := by
  have hva := load_valid_access m chunk b ofs v h
  exact ⟨_, by unfold loadbytes; rw [if_pos hva.1]; rfl,
    load_result chunk m b ofs v h⟩

/-- Memory.v `Mem.getN_length`. -/
theorem getN_length (c : ZMap.t Memval) (n : Nat) (p : Int) :
    (getN n p c).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n' ih =>
    show (ZMap.get p c :: getN n' (p + 1) c).length = n' + 1
    simp [ih]

/-- Memory.v `Mem.loadbytes_length`. -/
theorem loadbytes_length (m : Mem) (b : Block) (ofs n : Int)
    (bytes : List Memval) (h : loadbytes m b ofs n = some bytes) :
    bytes.length = n.toNat := by
  have hr := loadbytes_range_perm m b ofs n bytes h
  unfold loadbytes at h
  rw [if_pos hr] at h
  injection h with h
  rw [← h, getN_length]

/-- Memory.v `Mem.loadbytes_empty`. -/
theorem loadbytes_empty (m : Mem) (b : Block) (ofs n : Int) (h : n ≤ 0) :
    loadbytes m b ofs n = some [] := by
  unfold loadbytes
  have hr : range_perm m b ofs (ofs + n) .Cur .Readable :=
    fun o ho => absurd ho (by omega)
  rw [if_pos hr, Int.toNat_of_nonpos h]
  rfl

/-- Memory.v `Mem.getN_concat`. -/
theorem getN_concat (c : ZMap.t Memval) (n1 n2 : Nat) (p : Int) :
    getN (n1 + n2) p c = getN n1 p c ++ getN n2 (p + n1) c := by
  induction n1 generalizing p with
  | zero => simp [getN]
  | succ n1' ih =>
    rw [Nat.succ_add]
    show ZMap.get p c :: getN (n1' + n2) (p + 1) c = _
    rw [ih (p + 1)]
    show _ = ZMap.get p c :: (getN n1' (p + 1) c ++ getN n2 (p + ((n1' + 1 : Nat) : Int)) c)
    rw [show (p + 1) + (n1' : Int) = p + ((n1' + 1 : Nat) : Int) by push_cast; omega]

/-- Memory.v `Mem.loadbytes_concat`. -/
theorem loadbytes_concat (m : Mem) (b : Block) (ofs n1 n2 : Int)
    (bytes1 bytes2 : List Memval)
    (h1 : loadbytes m b ofs n1 = some bytes1)
    (h2 : loadbytes m b (ofs + n1) n2 = some bytes2)
    (hn1 : n1 ≥ 0) (hn2 : n2 ≥ 0) :
    loadbytes m b ofs (n1 + n2) = some (bytes1 ++ bytes2) := by
  have r1 := loadbytes_range_perm m b ofs n1 bytes1 h1
  have r2 := loadbytes_range_perm m b (ofs + n1) n2 bytes2 h2
  unfold loadbytes at h1 h2 ⊢
  rw [if_pos r1] at h1
  rw [if_pos r2] at h2
  have hr : range_perm m b ofs (ofs + (n1 + n2)) .Cur .Readable := by
    intro o ho
    by_cases hlt : o < ofs + n1
    · exact r1 o (by omega)
    · exact r2 o (by omega)
  rw [if_pos hr]
  injection h1 with h1
  injection h2 with h2
  rw [← h1, ← h2]
  rw [show (n1 + n2).toNat = n1.toNat + n2.toNat by omega, getN_concat,
    show ofs + (n1.toNat : Int) = ofs + n1 by omega]

/-- Memory.v `Mem.loadbytes_split`. -/
theorem loadbytes_split (m : Mem) (b : Block) (ofs n1 n2 : Int)
    (bytes : List Memval)
    (h : loadbytes m b ofs (n1 + n2) = some bytes)
    (hn1 : n1 ≥ 0) (hn2 : n2 ≥ 0) :
    ∃ bytes1 bytes2,
      loadbytes m b ofs n1 = some bytes1 ∧
      loadbytes m b (ofs + n1) n2 = some bytes2 ∧
      bytes = bytes1 ++ bytes2 := by
  have hr := loadbytes_range_perm m b ofs (n1 + n2) bytes h
  unfold loadbytes at h
  rw [if_pos hr] at h
  injection h with h
  refine ⟨getN n1.toNat ofs (PMap.get b m.mem_contents),
    getN n2.toNat (ofs + n1) (PMap.get b m.mem_contents), ?_, ?_, ?_⟩
  · unfold loadbytes
    have hr1 : range_perm m b ofs (ofs + n1) .Cur .Readable :=
      fun o ho => hr o (by omega)
    rw [if_pos hr1]
  · unfold loadbytes
    have hr2 : range_perm m b (ofs + n1) (ofs + n1 + n2) .Cur .Readable :=
      fun o ho => hr o (by omega)
    rw [if_pos hr2]
  · rw [← h,
      show (n1 + n2).toNat = n1.toNat + n2.toNat by omega, getN_concat,
      show ofs + (n1.toNat : Int) = ofs + n1 by omega]

/-- Memory.v `Mem.load_rep`. -/
theorem load_rep (ch : MemoryChunk) (m1 m2 : Mem) (b : Block) (ofs : Int)
    (v1 v2 : Val)
    (h : ∀ z : Int, 0 ≤ z ∧ z < size_chunk ch →
      ZMap.get (ofs + z) (PMap.get b m1.mem_contents) =
      ZMap.get (ofs + z) (PMap.get b m2.mem_contents))
    (h1 : load ch m1 b ofs = some v1) (h2 : load ch m2 b ofs = some v2) :
    v1 = v2 := by
  rw [load_result ch m1 b ofs v1 h1, load_result ch m2 b ofs v2 h2]
  congr 1
  apply getN_exten
  intro i hi
  have hsz := size_chunk_conv ch
  have := h (i - ofs) (by omega)
  rwa [show ofs + (i - ofs) = i by omega] at this

/-- Memory.v `Mem.load_int64_split` (32-bit targets only: vacuous on
    x86-64, where `Archi.ptr64 = true` contradicts the hypothesis). -/
theorem load_int64_split (m : Mem) (b : Block) (ofs : Int) (v : Val)
    (_h : load .Mint64 m b ofs = some v) (hp : Archi.ptr64 = false) :
    ∃ v1 v2,
      load .Mint32 m b ofs = some (if Archi.big_endian then v1 else v2) ∧
      load .Mint32 m b (ofs + 4) = some (if Archi.big_endian then v2 else v1) ∧
      Val.lessdef v (Val.longofwords v1 v2) :=
  absurd hp (by decide)

/-- Memory.v `Mem.loadv_int64_split` (32-bit targets only: vacuous on
    x86-64). -/
theorem loadv_int64_split (m : Mem) (a v : Val)
    (_h : loadv .Mint64 m a = some v) (hp : Archi.ptr64 = false) :
    ∃ v1 v2,
      loadv .Mint32 m a = some (if Archi.big_endian then v1 else v2) ∧
      loadv .Mint32 m (Val.add a (Vint (I32.repr 4))) =
        some (if Archi.big_endian then v2 else v1) ∧
      Val.lessdef v (Val.longofwords v1 v2) :=
  absurd hp (by decide)

/-! ### Properties related to `store` -/

/-- Memory.v `Mem.valid_access_store` (stated with `∃` rather than a
    `sig` type; the memory itself is computed by `store`). -/
theorem valid_access_store (m1 : Mem) (chunk : MemoryChunk) (b : Block)
    (ofs : Int) (v : Val) (h : valid_access m1 chunk b ofs .Writable) :
    ∃ m2, store chunk m1 b ofs v = some m2 :=
  ⟨_, by unfold store; rw [if_pos h]⟩

section STORE

variable (chunk : MemoryChunk) (m1 : Mem) (b : Block) (ofs : Int) (v : Val)
  (m2 : Mem) (STORE : store chunk m1 b ofs v = some m2)

include STORE

/-- Memory.v `Mem.store_valid_access_3`. -/
theorem store_valid_access_3 : valid_access m1 chunk b ofs .Writable := by
  by_cases hv : valid_access m1 chunk b ofs .Writable
  · exact hv
  · unfold store at STORE
    rw [if_neg hv] at STORE
    exact nomatch STORE

/-- Memory.v `Mem.store_access`. -/
theorem store_access : m2.mem_access = m1.mem_access := by
  unfold store at STORE
  rw [if_pos (store_valid_access_3 chunk m1 b ofs v m2 STORE)] at STORE
  injection STORE with h
  rw [← h]

/-- Memory.v `Mem.store_mem_contents`. -/
theorem store_mem_contents :
    m2.mem_contents = PMap.set b
      (setN (encode_val chunk v) ofs (PMap.get b m1.mem_contents))
      m1.mem_contents := by
  unfold store at STORE
  rw [if_pos (store_valid_access_3 chunk m1 b ofs v m2 STORE)] at STORE
  injection STORE with h
  rw [← h]

/-- Memory.v `Mem.perm_store_1`. -/
theorem perm_store_1 (b' : Block) (ofs' : Int) (k : PermKind)
    (p : Permission) (h : perm m1 b' ofs' k p) : perm m2 b' ofs' k p := by
  unfold perm
  rw [store_access chunk m1 b ofs v m2 STORE]
  exact h

/-- Memory.v `Mem.perm_store_2`. -/
theorem perm_store_2 (b' : Block) (ofs' : Int) (k : PermKind)
    (p : Permission) (h : perm m2 b' ofs' k p) : perm m1 b' ofs' k p := by
  unfold perm at h
  rw [store_access chunk m1 b ofs v m2 STORE] at h
  exact h

/-- Memory.v `Mem.nextblock_store`. -/
theorem nextblock_store : m2.nextblock = m1.nextblock := by
  unfold store at STORE
  rw [if_pos (store_valid_access_3 chunk m1 b ofs v m2 STORE)] at STORE
  injection STORE with h
  rw [← h]

/-- Memory.v `Mem.store_valid_block_1`. -/
theorem store_valid_block_1 (b' : Block) (h : valid_block m1 b') :
    valid_block m2 b' := by
  unfold valid_block
  rw [nextblock_store chunk m1 b ofs v m2 STORE]
  exact h

/-- Memory.v `Mem.store_valid_block_2`. -/
theorem store_valid_block_2 (b' : Block) (h : valid_block m2 b') :
    valid_block m1 b' := by
  unfold valid_block at h
  rw [nextblock_store chunk m1 b ofs v m2 STORE] at h
  exact h

/-- Memory.v `Mem.store_valid_access_1`. -/
theorem store_valid_access_1 (chunk' : MemoryChunk) (b' : Block) (ofs' : Int)
    (p : Permission) (h : valid_access m1 chunk' b' ofs' p) :
    valid_access m2 chunk' b' ofs' p :=
  ⟨fun o ho => perm_store_1 chunk m1 b ofs v m2 STORE b' o .Cur p (h.1 o ho),
   h.2⟩

/-- Memory.v `Mem.store_valid_access_2`. -/
theorem store_valid_access_2 (chunk' : MemoryChunk) (b' : Block) (ofs' : Int)
    (p : Permission) (h : valid_access m2 chunk' b' ofs' p) :
    valid_access m1 chunk' b' ofs' p :=
  ⟨fun o ho => perm_store_2 chunk m1 b ofs v m2 STORE b' o .Cur p (h.1 o ho),
   h.2⟩

/-- Memory.v `Mem.load_store_similar`. -/
theorem load_store_similar
    (chunk' : MemoryChunk)
    (hsz : size_chunk chunk' = size_chunk chunk)
    (hal : align_chunk chunk' ≤ align_chunk chunk) :
    ∃ v', load chunk' m2 b ofs = some v' ∧
      decode_encode_val v chunk chunk' v' := by
  have hva : valid_access m2 chunk' b ofs .Readable :=
    valid_access_compat m2 chunk chunk' b ofs .Readable hsz.symm hal
      (store_valid_access_1 chunk m1 b ofs v m2 STORE chunk b ofs .Readable
        (valid_access_implies m1 chunk b ofs .Writable .Readable
          (store_valid_access_3 chunk m1 b ofs v m2 STORE) .perm_W_R))
  obtain ⟨v', hload⟩ := valid_access_load m2 chunk' b ofs hva
  refine ⟨v', hload, ?_⟩
  have hres := load_result chunk' m2 b ofs v' hload
  rw [store_mem_contents chunk m1 b ofs v m2 STORE, PMap.gss] at hres
  have hlen : (encode_val chunk v).length = size_chunk_nat chunk' := by
    rw [encode_val_length]
    unfold size_chunk_nat
    rw [hsz]
  rw [← hlen, getN_setN_same] at hres
  rw [hres]
  exact decode_encode_val_general v chunk chunk'

/-- Memory.v `Mem.load_store_similar_2`. -/
theorem load_store_similar_2
    (chunk' : MemoryChunk)
    (hsz : size_chunk chunk' = size_chunk chunk)
    (hal : align_chunk chunk' ≤ align_chunk chunk)
    (hty : type_of_chunk chunk' = type_of_chunk chunk) :
    load chunk' m2 b ofs = some (Val.load_result chunk' v) := by
  obtain ⟨v', A, B⟩ :=
    load_store_similar chunk m1 b ofs v m2 STORE chunk' hsz hal
  rw [A]
  exact congrArg some
    (decode_encode_val_similar v chunk chunk' v' hty.symm hsz.symm B)

/-- Memory.v `Mem.load_store_same`. -/
theorem load_store_same :
    load chunk m2 b ofs = some (Val.load_result chunk v) :=
  load_store_similar_2 chunk m1 b ofs v m2 STORE chunk rfl
    (Int.le_refl _) rfl

/-- Memory.v `Mem.load_store_other`. -/
theorem load_store_other (chunk' : MemoryChunk) (b' : Block) (ofs' : Int)
    (h : b' ≠ b ∨ ofs' + size_chunk chunk' ≤ ofs ∨
      ofs + size_chunk chunk ≤ ofs') :
    load chunk' m2 b' ofs' = load chunk' m1 b' ofs' := by
  unfold load
  by_cases hv : valid_access m1 chunk' b' ofs' .Readable
  · rw [if_pos hv,
      if_pos (store_valid_access_1 chunk m1 b ofs v m2 STORE chunk' b' ofs'
        .Readable hv)]
    congr 2
    rw [store_mem_contents chunk m1 b ofs v m2 STORE, PMap.gsspec]
    by_cases hb : b' = b
    · rw [if_pos hb]
      subst hb
      apply getN_setN_outside
      rw [encode_val_length]
      have hc1 := size_chunk_conv chunk
      have hc2 := size_chunk_conv chunk'
      rcases h with h | h | h
      · exact absurd rfl h
      · left; omega
      · right; omega
    · rw [if_neg hb]
  · rw [if_neg hv,
      if_neg (fun h2 => hv (store_valid_access_2 chunk m1 b ofs v m2 STORE
        chunk' b' ofs' .Readable h2))]

/-- Memory.v `Mem.loadbytes_store_same`. -/
theorem loadbytes_store_same :
    loadbytes m2 b ofs (size_chunk chunk) = some (encode_val chunk v) := by
  have hva : valid_access m2 chunk b ofs .Readable :=
    store_valid_access_1 chunk m1 b ofs v m2 STORE chunk b ofs .Readable
      (valid_access_implies m1 chunk b ofs .Writable .Readable
        (store_valid_access_3 chunk m1 b ofs v m2 STORE) .perm_W_R)
  unfold loadbytes
  rw [if_pos hva.1]
  congr 1
  rw [store_mem_contents chunk m1 b ofs v m2 STORE, PMap.gss,
    show (size_chunk chunk).toNat = (encode_val chunk v).length by
      rw [encode_val_length]; rfl,
    getN_setN_same]

/-- Memory.v `Mem.loadbytes_store_other`. -/
theorem loadbytes_store_other (b' : Block) (ofs' n : Int)
    (h : b' ≠ b ∨ n ≤ 0 ∨ ofs' + n ≤ ofs ∨ ofs + size_chunk chunk ≤ ofs') :
    loadbytes m2 b' ofs' n = loadbytes m1 b' ofs' n := by
  unfold loadbytes
  by_cases hr : range_perm m1 b' ofs' (ofs' + n) .Cur .Readable
  · have hr2 : range_perm m2 b' ofs' (ofs' + n) .Cur .Readable :=
      fun o ho =>
        perm_store_1 chunk m1 b ofs v m2 STORE b' o .Cur .Readable (hr o ho)
    rw [if_pos hr, if_pos hr2]
    congr 1
    rw [store_mem_contents chunk m1 b ofs v m2 STORE, PMap.gsspec]
    by_cases hb : b' = b
    · rw [if_pos hb]
      subst hb
      by_cases hn : n ≤ 0
      · rw [Int.toNat_of_nonpos hn]
        rfl
      · apply getN_setN_outside
        rw [encode_val_length]
        have hc1 := size_chunk_conv chunk
        rcases h with h | h | h | h
        · exact absurd rfl h
        · omega
        · left; omega
        · right; omega
    · rw [if_neg hb]
  · have hnr : ¬ range_perm m2 b' ofs' (ofs' + n) .Cur .Readable :=
      fun hr2 => hr (fun o ho =>
        perm_store_2 chunk m1 b ofs v m2 STORE b' o .Cur .Readable
          (hr2 o ho))
    rw [if_neg hr, if_neg hnr]

end STORE

/-- Memory.v `Mem.storev_store`. -/
theorem storev_store (chunk : MemoryChunk) (b : Block) (ofs : Ptrofs)
    (v : Val) (m m' : Mem) (h : storev chunk m (Vptr b ofs) v = some m') :
    store chunk m b (POfs.unsigned ofs) v = some m' := by
  simp only [storev] at h
  by_cases hle : POfs.unsigned ofs + size_chunk chunk ≤ I64.modulus
  · rwa [if_pos hle] at h
  · rw [if_neg hle] at h
    exact nomatch h

/-- Memory.v `Mem.setN_in`. -/
theorem setN_in (vl : List Memval) (p q : Int) (c : ZMap.t Memval)
    (h : p ≤ q ∧ q < p + vl.length) :
    ZMap.get q (setN vl p c) ∈ vl := by
  induction vl generalizing p c with
  | nil => simp at h; omega
  | cons a vl' ih =>
    show ZMap.get q (setN vl' (p + 1) (ZMap.set p a c)) ∈ a :: vl'
    by_cases he : p = q
    · subst he
      rw [setN_outside vl' (ZMap.set p a c) (p + 1) p (by omega), ZMap.gss]
      exact List.mem_cons_self
    · refine List.mem_cons_of_mem a (ih (p + 1) (ZMap.set p a c) ?_)
      simp at h
      omega

/-- Memory.v `Mem.getN_in`. -/
theorem getN_in (c : ZMap.t Memval) (q : Int) (n : Nat) (p : Int)
    (h : p ≤ q ∧ q < p + n) :
    ZMap.get q c ∈ getN n p c := by
  induction n generalizing p with
  | zero => simp at h; omega
  | succ n' ih =>
    show ZMap.get q c ∈ ZMap.get p c :: getN n' (p + 1) c
    by_cases he : p = q
    · subst he
      exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (ih (p + 1) ?_)
      push_cast at h ⊢
      omega

/-- Memory.v `Mem.load_store_overlap`. -/
theorem load_store_overlap (chunk : MemoryChunk) (m1 : Mem) (b : Block)
    (ofs : Int) (v : Val) (m2 : Mem) (chunk' : MemoryChunk) (ofs' : Int)
    (v' : Val)
    (hst : store chunk m1 b ofs v = some m2)
    (hld : load chunk' m2 b ofs' = some v')
    (h1 : ofs' + size_chunk chunk' > ofs)
    (h2 : ofs + size_chunk chunk > ofs') :
    ∃ mv1 mvl mv1' mvl',
      ShapeEncoding chunk v (mv1 :: mvl) ∧
      ShapeDecoding chunk' (mv1' :: mvl') v' ∧
      ((ofs' = ofs ∧ mv1' = mv1) ∨
       (ofs' > ofs ∧ mv1' ∈ mvl) ∨
       (ofs' < ofs ∧ mv1 ∈ mvl')) := by
  have V' := load_result chunk' m2 b ofs' v' hld
  rw [store_mem_contents chunk m1 b ofs v m2 hst, PMap.gss] at V'
  obtain ⟨sz', SIZE'⟩ := size_chunk_nat_pos chunk'
  have hlen := encode_val_length chunk v
  have hconv := size_chunk_conv chunk
  have hconv' := size_chunk_conv chunk'
  rcases hENC : encode_val chunk v with _ | ⟨mv1, mvl⟩
  · rw [hENC] at hlen
    obtain ⟨sz, SIZE⟩ := size_chunk_nat_pos chunk
    rw [SIZE] at hlen
    exact absurd hlen.symm (Nat.succ_ne_zero sz)
  · rw [hENC] at V' hlen
    rw [SIZE'] at V'
    refine ⟨mv1, mvl,
      ZMap.get ofs' (setN (mv1 :: mvl) ofs (PMap.get b m1.mem_contents)),
      getN sz' (ofs' + 1) (setN (mv1 :: mvl) ofs (PMap.get b m1.mem_contents)),
      ?_, ?_, ?_⟩
    · rw [← hENC]
      exact encode_val_shape chunk v
    · rw [V']
      exact decode_val_shape chunk' _ _
    · by_cases he : ofs' = ofs
      · subst he
        refine Or.inl ⟨rfl, ?_⟩
        show ZMap.get ofs' (setN mvl (ofs' + 1) (ZMap.set ofs' mv1 _)) = mv1
        rw [setN_outside mvl _ (ofs' + 1) ofs' (by omega), ZMap.gss]
      · by_cases hlt : ofs < ofs'
        · refine Or.inr (Or.inl ⟨by omega, ?_⟩)
          exact setN_in mvl (ofs + 1) ofs'
            (ZMap.set ofs mv1 (PMap.get b m1.mem_contents))
            ⟨by omega, by simp at hlen; omega⟩
        · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
          have hget : ZMap.get ofs
              (setN (mv1 :: mvl) ofs (PMap.get b m1.mem_contents)) = mv1 := by
            show ZMap.get ofs (setN mvl (ofs + 1) (ZMap.set ofs mv1 _)) = mv1
            rw [setN_outside mvl _ (ofs + 1) ofs (by omega), ZMap.gss]
          have hin := getN_in
            (setN (mv1 :: mvl) ofs (PMap.get b m1.mem_contents))
            ofs sz' (ofs' + 1) ⟨by omega, by omega⟩
          rwa [hget] at hin

/-- Memory.v `Mem.compat_pointer_chunks`. -/
def compat_pointer_chunks (chunk1 chunk2 : MemoryChunk) : Prop :=
  match chunk1, chunk2 with
  | .Mint32, .Mint32 | .Mint32, .Many32
  | .Many32, .Mint32 | .Many32, .Many32 => True
  | .Mint64, .Mint64 | .Mint64, .Many64
  | .Many64, .Mint64 | .Many64, .Many64 => True
  | _, _ => False

/-- Memory.v `Mem.compat_pointer_chunks_true`. -/
theorem compat_pointer_chunks_true (chunk1 chunk2 : MemoryChunk)
    (h1 : chunk1 = .Mint32 ∨ chunk1 = .Many32 ∨ chunk1 = .Mint64 ∨
      chunk1 = .Many64)
    (h2 : chunk2 = .Mint32 ∨ chunk2 = .Many32 ∨ chunk2 = .Mint64 ∨
      chunk2 = .Many64)
    (hq : quantity_chunk chunk1 = quantity_chunk chunk2) :
    compat_pointer_chunks chunk1 chunk2 := by
  rcases h1 with rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl <;>
    simp_all [quantity_chunk, compat_pointer_chunks]

/-- Memory.v `Mem.load_pointer_store`. -/
theorem load_pointer_store (chunk : MemoryChunk) (m1 : Mem) (b : Block)
    (ofs : Int) (v : Val) (m2 : Mem) (chunk' : MemoryChunk) (b' : Block)
    (ofs' : Int) (v_b : Block) (v_o : Ptrofs)
    (hst : store chunk m1 b ofs v = some m2)
    (hld : load chunk' m2 b' ofs' = some (Vptr v_b v_o)) :
    (v = Vptr v_b v_o ∧ compat_pointer_chunks chunk chunk' ∧ b' = b ∧
      ofs' = ofs) ∨
    (b' ≠ b ∨ ofs' + size_chunk chunk' ≤ ofs ∨
      ofs + size_chunk chunk ≤ ofs') := by
  by_cases hb : b' = b
  case neg => exact Or.inr (Or.inl hb)
  subst hb
  by_cases hd1 : ofs' + size_chunk chunk' ≤ ofs
  case pos => exact Or.inr (Or.inr (Or.inl hd1))
  by_cases hd2 : ofs + size_chunk chunk ≤ ofs'
  case pos => exact Or.inr (Or.inr (Or.inr hd2))
  obtain ⟨mv1, mvl, mv1', mvl', ENC, DEC, CASES⟩ :=
    load_store_overlap chunk m1 b' ofs v m2 chunk' ofs' _ hst hld
      (by omega) (by omega)
  generalize hres : (Vptr v_b v_o : Val) = vres at DEC
  cases DEC with
  | u mvl0 => exact nomatch hres
  | b b1 mvl0 v0 hv hrest => subst hres; exact False.elim hv
  | f v0 q i mvl0 hchunk' hq' hsz' hrest' =>
    -- `hres : Vptr v_b v_o = Val.load_result chunk' v0`; the `generalize`
    -- also abstracted the goal, so rewrite it back to the `Vptr` form.
    rw [← hres]
    rcases CASES with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · -- same offset: the fragment heads coincide
      subst hA
      cases ENC with
      | b b1 mvl1 hv hrest => exact Memval.noConfusion hB
      | u mvl1 hrest => exact Memval.noConfusion hB
      | f qe ie mvl1 hchunk hqe hsze hreste =>
        obtain ⟨hveq, hqeq, hieq⟩ := Memval.Fragment.inj hB
        subst hveq
        have hvp : v0 = Vptr v_b v_o := by
          rcases hchunk' with rfl | rfl | rfl | rfl <;>
            cases v0 <;>
            simp_all [Val.load_result, Archi.ptr64]
        refine Or.inl ⟨hvp, ?_, rfl, rfl⟩
        exact compat_pointer_chunks_true chunk chunk' hchunk hchunk'
          (by rw [← hqe, ← hqeq]; exact hq')
    · -- load strictly above the store: mv1' is a continuation fragment
      exfalso
      cases ENC with
      | f qe ie mvl1 hchunk hqe hsze hreste =>
        obtain ⟨j, hj, hjne⟩ := hreste _ hB
        obtain ⟨hveq, hqeq, hieq⟩ := Memval.Fragment.inj hj
        subst hqeq hieq
        exact hjne hsz'
      | b b1 mvl1 hv hrest =>
        obtain ⟨b2, hb2⟩ := hrest _ hB
        exact Memval.noConfusion hb2
      | u mvl1 hrest => exact Memval.noConfusion (hrest _ hB)
    · -- load strictly below the store: mv1 is a continuation fragment
      exfalso
      obtain ⟨j, hj, hjne⟩ := hrest' mv1 hB
      subst hj
      cases ENC with
      | f qe ie mvl1 hchunk hqe hsze hreste => exact hjne hsze

/-- Memory.v `Mem.load_store_pointer_overlap`. -/
theorem load_store_pointer_overlap (chunk : MemoryChunk) (m1 : Mem)
    (b : Block) (ofs : Int) (v_b : Block) (v_o : Ptrofs) (m2 : Mem)
    (chunk' : MemoryChunk) (ofs' : Int) (v : Val)
    (hst : store chunk m1 b ofs (Vptr v_b v_o) = some m2)
    (hld : load chunk' m2 b ofs' = some v)
    (hne : ofs' ≠ ofs)
    (h1 : ofs' + size_chunk chunk' > ofs)
    (h2 : ofs + size_chunk chunk > ofs') :
    v = Vundef := by
  obtain ⟨mv1, mvl, mv1', mvl', ENC, DEC, CASES⟩ :=
    load_store_overlap chunk m1 b ofs (Vptr v_b v_o) m2 chunk' ofs' v
      hst hld h1 h2
  rcases CASES with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact absurd hA hne
  · -- load strictly above the store
    cases ENC with
    | f qe ie mvl1 hchunk hqe hsze hreste =>
      obtain ⟨j, hj, hjne⟩ := hreste _ hB
      subst hj
      cases DEC with
      | f v1 q1 i1 mvl0 hchunk' hq' hsz' hrest' => exact absurd hsz' hjne
      | u mvl0 => rfl
    | b b1 mvl1 hv hrest => exact False.elim hv
    | u mvl1 hrest =>
      have hu := hrest _ hB
      subst hu
      cases DEC with
      | u mvl0 => rfl
  · -- load strictly below the store
    cases DEC with
    | f v1 q1 i1 mvl0 hchunk' hq' hsz' hrest' =>
      obtain ⟨j, hj, hjne⟩ := hrest' _ hB
      subst hj
      cases ENC with
      | f qe ie mvl1 hchunk hqe hsze hreste => exact absurd hsze hjne
    | b b1 mvl0 v1 hv hrest =>
      obtain ⟨b2, hb2⟩ := hrest _ hB
      subst hb2
      cases ENC with
      | b b1' mvl1 hv' hrest' => exact False.elim hv'
    | u mvl0 => rfl

/-- Memory.v `Mem.load_store_pointer_mismatch`. -/
theorem load_store_pointer_mismatch (chunk : MemoryChunk) (m1 : Mem)
    (b : Block) (ofs : Int) (v_b : Block) (v_o : Ptrofs) (m2 : Mem)
    (chunk' : MemoryChunk) (v : Val)
    (hst : store chunk m1 b ofs (Vptr v_b v_o) = some m2)
    (hld : load chunk' m2 b ofs = some v)
    (hcompat : ¬ compat_pointer_chunks chunk chunk') :
    v = Vundef := by
  obtain ⟨mv1, mvl, mv1', mvl', ENC, DEC, CASES⟩ :=
    load_store_overlap chunk m1 b ofs (Vptr v_b v_o) m2 chunk' ofs v hst hld
      (by have := size_chunk_pos chunk'; omega)
      (by have := size_chunk_pos chunk; omega)
  rcases CASES with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
  · -- the fragment heads coincide
    cases DEC with
    | u mvl0 => rfl
    | b b1 mvl0 v1 hv hrest =>
      cases ENC with
      | f qe ie mvl1 hchunk hqe hsze hreste => exact Memval.noConfusion hB
      | b b1' mvl1 hv' hrest' => exact False.elim hv'
      | u mvl1 hrest' => exact Memval.noConfusion hB
    | f v1 q1 i1 mvl0 hchunk' hq' hsz' hrest' =>
      cases ENC with
      | b b1 mvl1 hv hrest => exact Memval.noConfusion hB
      | u mvl1 hrest => exact Memval.noConfusion hB
      | f qe ie mvl1 hchunk hqe hsze hreste =>
        obtain ⟨hveq, hqeq, hieq⟩ := Memval.Fragment.inj hB
        exact absurd
          (compat_pointer_chunks_true chunk chunk' hchunk hchunk'
            (by rw [← hqe, ← hqeq]; exact hq'))
          hcompat
  · omega
  · omega

/-- Memory.v `Mem.store_similar_chunks`. -/
theorem store_similar_chunks (chunk1 chunk2 : MemoryChunk) (v1 v2 : Val)
    (m : Mem) (b : Block) (ofs : Int)
    (henc : encode_val chunk1 v1 = encode_val chunk2 v2)
    (hal : align_chunk chunk1 = align_chunk chunk2) :
    store chunk1 m b ofs v1 = store chunk2 m b ofs v2 := by
  have hsz : size_chunk chunk1 = size_chunk chunk2 := by
    rw [size_chunk_conv chunk1, size_chunk_conv chunk2,
      ← encode_val_length chunk1 v1, ← encode_val_length chunk2 v2, henc]
  unfold store
  by_cases hv1 : valid_access m chunk1 b ofs .Writable
  · have hv2 : valid_access m chunk2 b ofs .Writable :=
      valid_access_compat m chunk1 chunk2 b ofs .Writable hsz
        (by omega) hv1
    rw [if_pos hv1, if_pos hv2]
    exact congrArg some (mkmem_ext (by rw [henc]) rfl rfl)
  · have hv2 : ¬ valid_access m chunk2 b ofs .Writable := fun h =>
      hv1 (valid_access_compat m chunk2 chunk1 b ofs .Writable hsz.symm
        (by omega) h)
    rw [if_neg hv1, if_neg hv2]

/-- Memory.v `Mem.store_bool_unsigned_8`. -/
theorem store_bool_unsigned_8 (m : Mem) (b : Block) (ofs : Int) (v : Val) :
    store .Mbool m b ofs v = store .Mint8unsigned m b ofs v :=
  store_similar_chunks _ _ v v m b ofs (by cases v <;> rfl) rfl

/-- Memory.v `Mem.store_signed_unsigned_8`. -/
theorem store_signed_unsigned_8 (m : Mem) (b : Block) (ofs : Int) (v : Val) :
    store .Mint8signed m b ofs v = store .Mint8unsigned m b ofs v :=
  store_similar_chunks _ _ v v m b ofs
    (encode_val_int8_signed_unsigned v) rfl

/-- Memory.v `Mem.store_signed_unsigned_16`. -/
theorem store_signed_unsigned_16 (m : Mem) (b : Block) (ofs : Int) (v : Val) :
    store .Mint16signed m b ofs v = store .Mint16unsigned m b ofs v :=
  store_similar_chunks _ _ v v m b ofs
    (encode_val_int16_signed_unsigned v) rfl

/-- Memory.v `Mem.store_int8_zero_ext`. -/
theorem store_int8_zero_ext (m : Mem) (b : Block) (ofs : Int) (n : Int32) :
    store .Mint8unsigned m b ofs (Vint (I32.zero_ext 8 n)) =
      store .Mint8unsigned m b ofs (Vint n) :=
  store_similar_chunks _ _ _ _ m b ofs (encode_val_int8_zero_ext n) rfl

/-- Memory.v `Mem.store_int8_sign_ext`. -/
theorem store_int8_sign_ext (m : Mem) (b : Block) (ofs : Int) (n : Int32) :
    store .Mint8signed m b ofs (Vint (I32.sign_ext 8 n)) =
      store .Mint8signed m b ofs (Vint n) :=
  store_similar_chunks _ _ _ _ m b ofs (encode_val_int8_sign_ext n) rfl

/-- Memory.v `Mem.store_int16_zero_ext`. -/
theorem store_int16_zero_ext (m : Mem) (b : Block) (ofs : Int) (n : Int32) :
    store .Mint16unsigned m b ofs (Vint (I32.zero_ext 16 n)) =
      store .Mint16unsigned m b ofs (Vint n) :=
  store_similar_chunks _ _ _ _ m b ofs (encode_val_int16_zero_ext n) rfl

/-- Memory.v `Mem.store_int16_sign_ext`. -/
theorem store_int16_sign_ext (m : Mem) (b : Block) (ofs : Int) (n : Int32) :
    store .Mint16signed m b ofs (Vint (I32.sign_ext 16 n)) =
      store .Mint16signed m b ofs (Vint n) :=
  store_similar_chunks _ _ _ _ m b ofs (encode_val_int16_sign_ext n) rfl

/-! ### Properties related to `storebytes` -/

/-- Memory.v `Mem.range_perm_storebytes` (stated with `∃` rather than a
    `sig` type). -/
theorem range_perm_storebytes (m1 : Mem) (b : Block) (ofs : Int)
    (bytes : List Memval)
    (h : range_perm m1 b ofs (ofs + bytes.length) .Cur .Writable) :
    ∃ m2, storebytes m1 b ofs bytes = some m2 :=
  ⟨_, by unfold storebytes; rw [if_pos h]⟩

/-- Memory.v `Mem.storebytes_store`. -/
theorem storebytes_store (m1 : Mem) (b : Block) (ofs : Int)
    (chunk : MemoryChunk) (v : Val) (m2 : Mem)
    (hsb : storebytes m1 b ofs (encode_val chunk v) = some m2)
    (ha : align_chunk chunk ∣ ofs) :
    store chunk m1 b ofs v = some m2 := by
  unfold storebytes at hsb
  by_cases hr : range_perm m1 b ofs (ofs + (encode_val chunk v).length)
      .Cur .Writable
  · rw [if_pos hr] at hsb
    have hva : valid_access m1 chunk b ofs .Writable := by
      refine ⟨?_, ha⟩
      rw [size_chunk_conv chunk, ← encode_val_length chunk v]
      exact hr
    unfold store
    rw [if_pos hva]
    exact hsb
  · rw [if_neg hr] at hsb
    exact nomatch hsb

/-- Memory.v `Mem.store_storebytes`. -/
theorem store_storebytes (m1 : Mem) (b : Block) (ofs : Int)
    (chunk : MemoryChunk) (v : Val) (m2 : Mem)
    (h : store chunk m1 b ofs v = some m2) :
    storebytes m1 b ofs (encode_val chunk v) = some m2 := by
  have hva := store_valid_access_3 chunk m1 b ofs v m2 h
  unfold store at h
  rw [if_pos hva] at h
  have hr : range_perm m1 b ofs (ofs + (encode_val chunk v).length)
      .Cur .Writable := by
    have hr' := hva.1
    rw [size_chunk_conv chunk, ← encode_val_length chunk v] at hr'
    exact hr'
  unfold storebytes
  rw [if_pos hr]
  exact h

section STOREBYTES

variable (m1 : Mem) (b : Block) (ofs : Int) (bytes : List Memval) (m2 : Mem)
  (STORE : storebytes m1 b ofs bytes = some m2)

include STORE

/-- Memory.v `Mem.storebytes_range_perm`. -/
theorem storebytes_range_perm :
    range_perm m1 b ofs (ofs + bytes.length) .Cur .Writable := by
  by_cases hr : range_perm m1 b ofs (ofs + bytes.length) .Cur .Writable
  · exact hr
  · unfold storebytes at STORE
    rw [if_neg hr] at STORE
    exact nomatch STORE

/-- Memory.v `Mem.storebytes_access`. -/
theorem storebytes_access : m2.mem_access = m1.mem_access := by
  unfold storebytes at STORE
  rw [if_pos (storebytes_range_perm m1 b ofs bytes m2 STORE)] at STORE
  injection STORE with h
  rw [← h]

/-- Memory.v `Mem.storebytes_mem_contents`. -/
theorem storebytes_mem_contents :
    m2.mem_contents = PMap.set b
      (setN bytes ofs (PMap.get b m1.mem_contents)) m1.mem_contents := by
  unfold storebytes at STORE
  rw [if_pos (storebytes_range_perm m1 b ofs bytes m2 STORE)] at STORE
  injection STORE with h
  rw [← h]

/-- Memory.v `Mem.perm_storebytes_1`. -/
theorem perm_storebytes_1 (b' : Block) (ofs' : Int) (k : PermKind)
    (p : Permission) (h : perm m1 b' ofs' k p) : perm m2 b' ofs' k p := by
  unfold perm
  rw [storebytes_access m1 b ofs bytes m2 STORE]
  exact h

/-- Memory.v `Mem.perm_storebytes_2`. -/
theorem perm_storebytes_2 (b' : Block) (ofs' : Int) (k : PermKind)
    (p : Permission) (h : perm m2 b' ofs' k p) : perm m1 b' ofs' k p := by
  unfold perm at h
  rw [storebytes_access m1 b ofs bytes m2 STORE] at h
  exact h

/-- Memory.v `Mem.storebytes_valid_access_1`. -/
theorem storebytes_valid_access_1 (chunk' : MemoryChunk) (b' : Block)
    (ofs' : Int) (p : Permission) (h : valid_access m1 chunk' b' ofs' p) :
    valid_access m2 chunk' b' ofs' p :=
  ⟨fun o ho => perm_storebytes_1 m1 b ofs bytes m2 STORE b' o .Cur p
    (h.1 o ho), h.2⟩

/-- Memory.v `Mem.storebytes_valid_access_2`. -/
theorem storebytes_valid_access_2 (chunk' : MemoryChunk) (b' : Block)
    (ofs' : Int) (p : Permission) (h : valid_access m2 chunk' b' ofs' p) :
    valid_access m1 chunk' b' ofs' p :=
  ⟨fun o ho => perm_storebytes_2 m1 b ofs bytes m2 STORE b' o .Cur p
    (h.1 o ho), h.2⟩

/-- Memory.v `Mem.nextblock_storebytes`. -/
theorem nextblock_storebytes : m2.nextblock = m1.nextblock := by
  unfold storebytes at STORE
  rw [if_pos (storebytes_range_perm m1 b ofs bytes m2 STORE)] at STORE
  injection STORE with h
  rw [← h]

/-- Memory.v `Mem.storebytes_valid_block_1`. -/
theorem storebytes_valid_block_1 (b' : Block) (h : valid_block m1 b') :
    valid_block m2 b' := by
  unfold valid_block
  rw [nextblock_storebytes m1 b ofs bytes m2 STORE]
  exact h

/-- Memory.v `Mem.storebytes_valid_block_2`. -/
theorem storebytes_valid_block_2 (b' : Block) (h : valid_block m2 b') :
    valid_block m1 b' := by
  unfold valid_block at h
  rw [nextblock_storebytes m1 b ofs bytes m2 STORE] at h
  exact h

/-- Memory.v `Mem.loadbytes_storebytes_same`. -/
theorem loadbytes_storebytes_same :
    loadbytes m2 b ofs (bytes.length : Int) = some bytes := by
  have hr := storebytes_range_perm m1 b ofs bytes m2 STORE
  have hr2 : range_perm m2 b ofs (ofs + (bytes.length : Int))
      .Cur .Readable := fun o ho =>
    perm_implies m2 b o .Cur .Writable .Readable
      (perm_storebytes_1 m1 b ofs bytes m2 STORE b o .Cur .Writable
        (hr o ho)) .perm_W_R
  unfold loadbytes
  rw [if_pos hr2]
  congr 1
  rw [storebytes_mem_contents m1 b ofs bytes m2 STORE, PMap.gss,
    show ((bytes.length : Int)).toNat = bytes.length by omega]
  exact getN_setN_same bytes ofs _

/-- Memory.v `Mem.loadbytes_storebytes_disjoint`. -/
theorem loadbytes_storebytes_disjoint (b' : Block) (ofs' len : Int)
    (hlen : len ≥ 0)
    (h : b' ≠ b ∨
      Intv.disjoint (ofs', ofs' + len) (ofs, ofs + bytes.length)) :
    loadbytes m2 b' ofs' len = loadbytes m1 b' ofs' len := by
  unfold loadbytes
  by_cases hr : range_perm m1 b' ofs' (ofs' + len) .Cur .Readable
  · have hr2 : range_perm m2 b' ofs' (ofs' + len) .Cur .Readable :=
      fun o ho => perm_storebytes_1 m1 b ofs bytes m2 STORE b' o .Cur
        .Readable (hr o ho)
    rw [if_pos hr, if_pos hr2]
    congr 1
    rw [storebytes_mem_contents m1 b ofs bytes m2 STORE, PMap.gsspec]
    by_cases hb : b' = b
    · rw [if_pos hb]
      subst hb
      apply getN_setN_disjoint
      rcases h with h | h
      · exact absurd rfl h
      · rwa [Int.toNat_of_nonneg hlen]
    · rw [if_neg hb]
  · have hnr : ¬ range_perm m2 b' ofs' (ofs' + len) .Cur .Readable :=
      fun h2 => hr (fun o ho =>
        perm_storebytes_2 m1 b ofs bytes m2 STORE b' o .Cur .Readable
          (h2 o ho))
    rw [if_neg hr, if_neg hnr]

/-- Memory.v `Mem.loadbytes_storebytes_other`. -/
theorem loadbytes_storebytes_other (b' : Block) (ofs' len : Int)
    (hlen : len ≥ 0)
    (h : b' ≠ b ∨ ofs' + len ≤ ofs ∨ ofs + bytes.length ≤ ofs') :
    loadbytes m2 b' ofs' len = loadbytes m1 b' ofs' len := by
  apply loadbytes_storebytes_disjoint m1 b ofs bytes m2 STORE b' ofs' len hlen
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Intv.disjoint_range _ _ (Or.inl h))
  · exact Or.inr (Intv.disjoint_range _ _ (Or.inr h))

/-- Memory.v `Mem.load_storebytes_other`. -/
theorem load_storebytes_other (chunk : MemoryChunk) (b' : Block)
    (ofs' : Int)
    (h : b' ≠ b ∨ ofs' + size_chunk chunk ≤ ofs ∨
      ofs + bytes.length ≤ ofs') :
    load chunk m2 b' ofs' = load chunk m1 b' ofs' := by
  unfold load
  by_cases hv : valid_access m1 chunk b' ofs' .Readable
  · rw [if_pos hv,
      if_pos (storebytes_valid_access_1 m1 b ofs bytes m2 STORE chunk b'
        ofs' .Readable hv)]
    congr 2
    rw [storebytes_mem_contents m1 b ofs bytes m2 STORE, PMap.gsspec]
    by_cases hb : b' = b
    · rw [if_pos hb]
      subst hb
      apply getN_setN_outside
      have hc := size_chunk_conv chunk
      rcases h with h | h | h
      · exact absurd rfl h
      · left; omega
      · right; omega
    · rw [if_neg hb]
  · rw [if_neg hv,
      if_neg (fun h2 => hv (storebytes_valid_access_2 m1 b ofs bytes m2
        STORE chunk b' ofs' .Readable h2))]

end STOREBYTES

/-- Memory.v `Mem.setN_concat`. -/
theorem setN_concat (bytes1 bytes2 : List Memval) (ofs : Int)
    (c : ZMap.t Memval) :
    setN (bytes1 ++ bytes2) ofs c =
      setN bytes2 (ofs + bytes1.length) (setN bytes1 ofs c) := by
  induction bytes1 generalizing ofs c with
  | nil => simp [setN]
  | cons a l ih =>
    show setN (l ++ bytes2) (ofs + 1) (ZMap.set ofs a c) = _
    rw [ih]
    congr 1
    simp only [List.length_cons]
    push_cast
    omega

/-- Memory.v `Mem.storebytes_concat`. -/
theorem storebytes_concat (m : Mem) (b : Block) (ofs : Int)
    (bytes1 : List Memval) (m1 : Mem) (bytes2 : List Memval) (m2 : Mem)
    (h1 : storebytes m b ofs bytes1 = some m1)
    (h2 : storebytes m1 b (ofs + bytes1.length) bytes2 = some m2) :
    storebytes m b ofs (bytes1 ++ bytes2) = some m2 := by
  have r1 := storebytes_range_perm m b ofs bytes1 m1 h1
  have r2 := storebytes_range_perm m1 b (ofs + bytes1.length) bytes2 m2 h2
  have hr : range_perm m b ofs (ofs + (bytes1 ++ bytes2).length)
      .Cur .Writable := by
    intro o ho
    simp only [List.length_append] at ho
    by_cases hlt : o < ofs + bytes1.length
    · exact r1 o (by push_cast at ho ⊢; omega)
    · exact perm_storebytes_2 m b ofs bytes1 m1 h1 b o .Cur .Writable
        (r2 o (by push_cast at ho ⊢; omega))
  unfold storebytes at h1 h2 ⊢
  rw [if_pos r1] at h1
  rw [if_pos r2] at h2
  rw [if_pos hr]
  injection h1 with h1
  injection h2 with h2
  subst h1 h2
  refine congrArg some (mkmem_ext ?_ rfl rfl)
  rw [PMap.gss, setN_concat]
  exact (PMap.set2 b _ _ m.mem_contents).symm

/-- Memory.v `Mem.storebytes_split`. -/
theorem storebytes_split (m : Mem) (b : Block) (ofs : Int)
    (bytes1 bytes2 : List Memval) (m2 : Mem)
    (h : storebytes m b ofs (bytes1 ++ bytes2) = some m2) :
    ∃ m1, storebytes m b ofs bytes1 = some m1 ∧
      storebytes m1 b (ofs + bytes1.length) bytes2 = some m2 := by
  have hr := storebytes_range_perm m b ofs (bytes1 ++ bytes2) m2 h
  obtain ⟨m1, ST1⟩ := range_perm_storebytes m b ofs bytes1
    (fun o ho => hr o (by simp only [List.length_append]; push_cast at ho ⊢; omega))
  obtain ⟨m2', ST2⟩ := range_perm_storebytes m1 b (ofs + bytes1.length) bytes2
    (fun o ho => perm_storebytes_1 m b ofs bytes1 m1 ST1 b o .Cur .Writable
      (hr o (by simp only [List.length_append]; push_cast at ho ⊢; omega)))
  have heq : some m2 = some m2' :=
    h.symm.trans (storebytes_concat m b ofs bytes1 m1 bytes2 m2' ST1 ST2)
  injection heq with heq
  exact ⟨m1, ST1, by rw [heq]; exact ST2⟩

/-- Memory.v `Mem.store_int64_split` (32-bit targets only: vacuous on
    x86-64, where `Archi.ptr64 = true` contradicts the hypothesis). -/
theorem store_int64_split (m : Mem) (b : Block) (ofs : Int) (v : Val)
    (m' : Mem) (_h : store .Mint64 m b ofs v = some m')
    (hp : Archi.ptr64 = false) :
    ∃ m1,
      store .Mint32 m b ofs (if Archi.big_endian then Val.hiword v
                             else Val.loword v) = some m1 ∧
      store .Mint32 m1 b (ofs + 4) (if Archi.big_endian then Val.loword v
                                    else Val.hiword v) = some m' :=
  absurd hp (by decide)

/-- Memory.v `Mem.storev_int64_split` (32-bit targets only: vacuous on
    x86-64). -/
theorem storev_int64_split (m : Mem) (a v : Val) (m' : Mem)
    (_h : storev .Mint64 m a v = some m') (hp : Archi.ptr64 = false) :
    ∃ m1,
      storev .Mint32 m a (if Archi.big_endian then Val.hiword v
                          else Val.loword v) = some m1 ∧
      storev .Mint32 m1 (Val.add a (Vint (I32.repr 4)))
        (if Archi.big_endian then Val.loword v
         else Val.hiword v) = some m' :=
  absurd hp (by decide)

/-! ### Properties related to `alloc` -/

section ALLOC

variable (m1 : Mem) (lo hi : Int) (m2 : Mem) (b : Block)
  (ALLOC : alloc m1 lo hi = (m2, b))

include ALLOC

/-- Memory.v `Mem.alloc_result`. -/
theorem alloc_result : b = m1.nextblock := by
  have h : b = (alloc m1 lo hi).2 := by rw [ALLOC]
  exact h

/-- Memory.v `Mem.nextblock_alloc`. -/
theorem nextblock_alloc : m2.nextblock = m1.nextblock.succ := by
  have h : m2 = (alloc m1 lo hi).1 := by rw [ALLOC]
  exact congrArg Mem.nextblock h

/-- Helper (Coq inlines the corresponding `injection ALLOC`): the access
    map of the allocated memory. -/
theorem alloc_access : m2.mem_access = PMap.set m1.nextblock
    (fun ofs _ => if lo ≤ ofs ∧ ofs < hi then some .Freeable else none)
    m1.mem_access := by
  have h : m2 = (alloc m1 lo hi).1 := by rw [ALLOC]
  exact congrArg Mem.mem_access h

/-- Helper (Coq inlines the corresponding `injection ALLOC`): the
    contents of the allocated memory. -/
theorem alloc_contents : m2.mem_contents =
    PMap.set m1.nextblock (ZMap.init .Undef) m1.mem_contents := by
  have h : m2 = (alloc m1 lo hi).1 := by rw [ALLOC]
  exact congrArg Mem.mem_contents h

/-- Memory.v `Mem.valid_block_alloc`. -/
theorem valid_block_alloc (b' : Block) (h : valid_block m1 b') :
    valid_block m2 b' := by
  unfold valid_block
  rw [nextblock_alloc m1 lo hi m2 b ALLOC]
  exact Pos.lt_trans_succ h

/-- Memory.v `Mem.fresh_block_alloc`. -/
theorem fresh_block_alloc : ¬ valid_block m1 b := by
  unfold valid_block
  rw [alloc_result m1 lo hi m2 b ALLOC]
  exact Pos.lt_irrefl _

/-- Memory.v `Mem.valid_new_block`. -/
theorem valid_new_block : valid_block m2 b := by
  unfold valid_block
  rw [alloc_result m1 lo hi m2 b ALLOC, nextblock_alloc m1 lo hi m2 b ALLOC]
  exact Pos.lt_succ _

/-- Memory.v `Mem.valid_block_alloc_inv`. -/
theorem valid_block_alloc_inv (b' : Block) (h : valid_block m2 b') :
    b' = b ∨ valid_block m1 b' := by
  unfold valid_block at h ⊢
  rw [nextblock_alloc m1 lo hi m2 b ALLOC] at h
  rw [alloc_result m1 lo hi m2 b ALLOC]
  rcases Pos.lt_succ_inv h with h' | h'
  · exact Or.inr h'
  · exact Or.inl h'

/-- Memory.v `Mem.perm_alloc_1`. -/
theorem perm_alloc_1 (b' : Block) (ofs : Int) (k : PermKind)
    (p : Permission) (h : perm m1 b' ofs k p) : perm m2 b' ofs k p := by
  unfold perm
  rw [alloc_access m1 lo hi m2 b ALLOC, PMap.gsspec]
  by_cases hb : b' = m1.nextblock
  · exfalso
    unfold perm at h
    rw [hb, m1.nextblock_noaccess m1.nextblock ofs k (Pos.lt_irrefl _)] at h
    exact h
  · rw [if_neg hb]
    exact h

/-- Memory.v `Mem.perm_alloc_2`. -/
theorem perm_alloc_2 (ofs : Int) (k : PermKind)
    (h : lo ≤ ofs ∧ ofs < hi) : perm m2 b ofs k .Freeable := by
  unfold perm
  rw [alloc_result m1 lo hi m2 b ALLOC,
    alloc_access m1 lo hi m2 b ALLOC, PMap.gss]
  simp only [if_pos h]
  show perm_order .Freeable .Freeable
  exact .perm_refl _

/-- Memory.v `Mem.perm_alloc_inv`. -/
theorem perm_alloc_inv (b' : Block) (ofs : Int) (k : PermKind)
    (p : Permission) (h : perm m2 b' ofs k p) :
    if b' = b then lo ≤ ofs ∧ ofs < hi else perm m1 b' ofs k p := by
  unfold perm at h
  rw [alloc_access m1 lo hi m2 b ALLOC, PMap.gsspec] at h
  by_cases hb : b' = b
  · rw [if_pos hb]
    rw [alloc_result m1 lo hi m2 b ALLOC] at hb
    rw [if_pos hb] at h
    by_cases hc : lo ≤ ofs ∧ ofs < hi
    · exact hc
    · simp only [if_neg hc] at h
      exact h.elim
  · rw [if_neg hb]
    rw [alloc_result m1 lo hi m2 b ALLOC] at hb
    rw [if_neg hb] at h
    exact h

/-- Memory.v `Mem.perm_alloc_3`. -/
theorem perm_alloc_3 (ofs : Int) (k : PermKind) (p : Permission)
    (h : perm m2 b ofs k p) : lo ≤ ofs ∧ ofs < hi := by
  have hinv := perm_alloc_inv m1 lo hi m2 b ALLOC b ofs k p h
  rwa [if_pos rfl] at hinv

/-- Memory.v `Mem.perm_alloc_4`. -/
theorem perm_alloc_4 (b' : Block) (ofs : Int) (k : PermKind)
    (p : Permission) (h : perm m2 b' ofs k p) (hne : b' ≠ b) :
    perm m1 b' ofs k p := by
  have hinv := perm_alloc_inv m1 lo hi m2 b ALLOC b' ofs k p h
  rwa [if_neg hne] at hinv

/-- Memory.v `Mem.valid_access_alloc_other`. -/
theorem valid_access_alloc_other (chunk : MemoryChunk) (b' : Block)
    (ofs : Int) (p : Permission) (h : valid_access m1 chunk b' ofs p) :
    valid_access m2 chunk b' ofs p :=
  ⟨fun o ho => perm_alloc_1 m1 lo hi m2 b ALLOC b' o .Cur p (h.1 o ho),
   h.2⟩

/-- Memory.v `Mem.valid_access_alloc_same`. -/
theorem valid_access_alloc_same (chunk : MemoryChunk) (ofs : Int)
    (h1 : lo ≤ ofs) (h2 : ofs + size_chunk chunk ≤ hi)
    (h3 : align_chunk chunk ∣ ofs) :
    valid_access m2 chunk b ofs .Freeable := by
  refine ⟨fun o ho => ?_, h3⟩
  exact perm_alloc_2 m1 lo hi m2 b ALLOC o .Cur ⟨by omega, by omega⟩

/-- Memory.v `Mem.valid_access_alloc_inv`. -/
theorem valid_access_alloc_inv (chunk : MemoryChunk) (b' : Block)
    (ofs : Int) (p : Permission) (h : valid_access m2 chunk b' ofs p) :
    if b' = b
    then lo ≤ ofs ∧ ofs + size_chunk chunk ≤ hi ∧ align_chunk chunk ∣ ofs
    else valid_access m1 chunk b' ofs p := by
  obtain ⟨hr, ha⟩ := h
  have hsz := size_chunk_pos chunk
  by_cases hb : b' = b
  · rw [if_pos hb]
    have h1 := perm_alloc_3 m1 lo hi m2 b ALLOC ofs .Cur p
      (hb ▸ hr ofs ⟨by omega, by omega⟩)
    have h2 := perm_alloc_3 m1 lo hi m2 b ALLOC (ofs + size_chunk chunk - 1)
      .Cur p (hb ▸ hr (ofs + size_chunk chunk - 1) ⟨by omega, by omega⟩)
    exact ⟨by omega, by omega, ha⟩
  · rw [if_neg hb]
    exact ⟨fun o ho => perm_alloc_4 m1 lo hi m2 b ALLOC b' o .Cur p
      (hr o ho) hb, ha⟩

/-- Memory.v `Mem.load_alloc_unchanged`. -/
theorem load_alloc_unchanged (chunk : MemoryChunk) (b' : Block)
    (ofs : Int) (h : valid_block m1 b') :
    load chunk m2 b' ofs = load chunk m1 b' ofs := by
  unfold load
  by_cases hv : valid_access m2 chunk b' ofs .Readable
  · have hinv := valid_access_alloc_inv m1 lo hi m2 b ALLOC chunk b' ofs
      .Readable hv
    by_cases hb : b' = b
    · exact absurd (hb ▸ h) (fresh_block_alloc m1 lo hi m2 b ALLOC)
    · rw [if_neg hb] at hinv
      rw [if_pos hv, if_pos hinv]
      congr 2
      rw [alloc_contents m1 lo hi m2 b ALLOC]
      have hne : b' ≠ m1.nextblock := by
        rw [← alloc_result m1 lo hi m2 b ALLOC]
        exact hb
      rw [PMap.gso _ _ _ _ hne]
  · rw [if_neg hv,
      if_neg (fun h2 => hv (valid_access_alloc_other m1 lo hi m2 b ALLOC
        chunk b' ofs .Readable h2))]

/-- Memory.v `Mem.load_alloc_other`. -/
theorem load_alloc_other (chunk : MemoryChunk) (b' : Block) (ofs : Int)
    (v : Val) (h : load chunk m1 b' ofs = some v) :
    load chunk m2 b' ofs = some v := by
  rw [← h]
  have hva := load_valid_access m1 chunk b' ofs v h
  exact load_alloc_unchanged m1 lo hi m2 b ALLOC chunk b' ofs
    (valid_access_valid_block m1 chunk b' ofs
      (valid_access_implies m1 chunk b' ofs .Readable .Nonempty hva
        (.perm_any_N _)))

/-- Memory.v `Mem.load_alloc_same`. -/
theorem load_alloc_same (chunk : MemoryChunk) (ofs : Int) (v : Val)
    (h : load chunk m2 b ofs = some v) : v = Vundef := by
  have hres := load_result chunk m2 b ofs v h
  rw [alloc_contents m1 lo hi m2 b ALLOC,
    alloc_result m1 lo hi m2 b ALLOC, PMap.gss] at hres
  obtain ⟨n, hn⟩ := size_chunk_nat_pos chunk
  rw [hn] at hres
  rw [hres,
    show getN (n + 1) ofs (ZMap.init Memval.Undef) =
      Memval.Undef :: getN n (ofs + 1) (ZMap.init Memval.Undef) from rfl]
  exact decode_val_undef _ chunk

/-- Memory.v `Mem.load_alloc_same'`. -/
theorem load_alloc_same' (chunk : MemoryChunk) (ofs : Int)
    (h1 : lo ≤ ofs) (h2 : ofs + size_chunk chunk ≤ hi)
    (h3 : align_chunk chunk ∣ ofs) :
    load chunk m2 b ofs = some Vundef := by
  have hva : valid_access m2 chunk b ofs .Readable := by
    refine ⟨fun o ho => ?_, h3⟩
    exact perm_implies m2 b o .Cur .Freeable .Readable
      (perm_alloc_2 m1 lo hi m2 b ALLOC o .Cur ⟨by omega, by omega⟩)
      (.perm_F_any _)
  obtain ⟨v, hv⟩ := valid_access_load m2 chunk b ofs hva
  rw [hv, load_alloc_same m1 lo hi m2 b ALLOC chunk ofs v hv]

/-- Memory.v `Mem.loadbytes_alloc_unchanged`. -/
theorem loadbytes_alloc_unchanged (b' : Block) (ofs n : Int)
    (h : valid_block m1 b') :
    loadbytes m2 b' ofs n = loadbytes m1 b' ofs n := by
  unfold loadbytes
  by_cases hr : range_perm m1 b' ofs (ofs + n) .Cur .Readable
  · have hr2 : range_perm m2 b' ofs (ofs + n) .Cur .Readable :=
      fun o ho => perm_alloc_1 m1 lo hi m2 b ALLOC b' o .Cur .Readable
        (hr o ho)
    rw [if_pos hr, if_pos hr2]
    congr 1
    rw [alloc_contents m1 lo hi m2 b ALLOC]
    have hne : b' ≠ m1.nextblock := fun he =>
      absurd (he ▸ h) (Pos.lt_irrefl _)
    rw [PMap.gso _ _ _ _ hne]
  · have hnr : ¬ range_perm m2 b' ofs (ofs + n) .Cur .Readable :=
      fun h2 => hr (fun o ho =>
        perm_alloc_4 m1 lo hi m2 b ALLOC b' o .Cur .Readable (h2 o ho)
          (fun he => (fresh_block_alloc m1 lo hi m2 b ALLOC) (he ▸ h)))
    rw [if_neg hr, if_neg hnr]

/-- Memory.v `Mem.loadbytes_alloc_same`. -/
theorem loadbytes_alloc_same (n ofs : Int) (bytes : List Memval)
    (byte : Memval) (h : loadbytes m2 b ofs n = some bytes)
    (hin : byte ∈ bytes) : byte = .Undef := by
  have hr := loadbytes_range_perm m2 b ofs n bytes h
  unfold loadbytes at h
  rw [if_pos hr] at h
  injection h with h
  subst h
  rw [alloc_contents m1 lo hi m2 b ALLOC,
    alloc_result m1 lo hi m2 b ALLOC, PMap.gss] at hin
  generalize n.toNat = k at hin
  clear hr
  revert hin
  induction k generalizing ofs with
  | zero => intro hin; exact absurd hin (by simp [getN])
  | succ k ih =>
    intro hin
    rw [show getN (k + 1) ofs (ZMap.init Memval.Undef) =
      Memval.Undef :: getN k (ofs + 1) (ZMap.init Memval.Undef) from
      rfl] at hin
    rcases List.mem_cons.mp hin with h' | h'
    · exact h'
    · exact ih (ofs + 1) h'

end ALLOC

/-! ### Properties related to `free` -/

/-- Memory.v `Mem.range_perm_free` (stated with `∃` rather than a `sig`
    type). -/
theorem range_perm_free (m1 : Mem) (b : Block) (lo hi : Int)
    (h : range_perm m1 b lo hi .Cur .Freeable) :
    ∃ m2, free m1 b lo hi = some m2 :=
  ⟨_, by unfold free; rw [if_pos h]⟩

section FREE

variable (m1 : Mem) (bf : Block) (lo hi : Int) (m2 : Mem)
  (FREE : free m1 bf lo hi = some m2)

include FREE

/-- Memory.v `Mem.free_range_perm`. -/
theorem free_range_perm : range_perm m1 bf lo hi .Cur .Freeable := by
  by_cases hr : range_perm m1 bf lo hi .Cur .Freeable
  · exact hr
  · unfold free at FREE
    rw [if_neg hr] at FREE
    exact nomatch FREE

/-- Memory.v `Mem.free_result`. -/
theorem free_result : m2 = unchecked_free m1 bf lo hi := by
  unfold free at FREE
  rw [if_pos (free_range_perm m1 bf lo hi m2 FREE)] at FREE
  injection FREE with h
  exact h.symm

/-- Helper (Coq works with `free_result` directly): the access map of
    the freed memory. -/
theorem free_access : m2.mem_access = PMap.set bf
    (fun ofs k => if lo ≤ ofs ∧ ofs < hi then none
                  else PMap.get bf m1.mem_access ofs k)
    m1.mem_access :=
  congrArg Mem.mem_access (free_result m1 bf lo hi m2 FREE)

/-- Helper: the contents of the freed memory. -/
theorem free_contents : m2.mem_contents = m1.mem_contents := by
  have h := congrArg Mem.mem_contents (free_result m1 bf lo hi m2 FREE)
  exact h

/-- Memory.v `Mem.nextblock_free`. -/
theorem nextblock_free : m2.nextblock = m1.nextblock := by
  have h := congrArg Mem.nextblock (free_result m1 bf lo hi m2 FREE)
  exact h

/-- Memory.v `Mem.valid_block_free_1`. -/
theorem valid_block_free_1 (b : Block) (h : valid_block m1 b) :
    valid_block m2 b := by
  unfold valid_block
  rw [nextblock_free m1 bf lo hi m2 FREE]
  exact h

/-- Memory.v `Mem.valid_block_free_2`. -/
theorem valid_block_free_2 (b : Block) (h : valid_block m2 b) :
    valid_block m1 b := by
  unfold valid_block at h
  rw [nextblock_free m1 bf lo hi m2 FREE] at h
  exact h

/-- Memory.v `Mem.perm_free_1`. -/
theorem perm_free_1 (b : Block) (ofs : Int) (k : PermKind)
    (p : Permission) (hcond : b ≠ bf ∨ ofs < lo ∨ hi ≤ ofs)
    (h : perm m1 b ofs k p) : perm m2 b ofs k p := by
  unfold perm
  rw [free_access m1 bf lo hi m2 FREE, PMap.gsspec]
  by_cases hb : b = bf
  · rw [if_pos hb]
    have hc : ¬ (lo ≤ ofs ∧ ofs < hi) := by
      rcases hcond with h' | h' | h'
      · exact absurd hb h'
      · omega
      · omega
    simp only [if_neg hc]
    rw [← hb]
    exact h
  · rw [if_neg hb]
    exact h

/-- Memory.v `Mem.perm_free_2`. -/
theorem perm_free_2 (ofs : Int) (k : PermKind) (p : Permission)
    (h : lo ≤ ofs ∧ ofs < hi) : ¬ perm m2 bf ofs k p := by
  intro hp
  unfold perm at hp
  rw [free_access m1 bf lo hi m2 FREE, PMap.gss] at hp
  simp only [if_pos h] at hp
  exact hp

/-- Memory.v `Mem.perm_free_3`. -/
theorem perm_free_3 (b : Block) (ofs : Int) (k : PermKind)
    (p : Permission) (h : perm m2 b ofs k p) : perm m1 b ofs k p := by
  unfold perm at h ⊢
  rw [free_access m1 bf lo hi m2 FREE, PMap.gsspec] at h
  by_cases hb : b = bf
  · rw [if_pos hb] at h
    by_cases hc : lo ≤ ofs ∧ ofs < hi
    · simp only [if_pos hc] at h
      exact h.elim
    · simp only [if_neg hc] at h
      rw [hb]
      exact h
  · rw [if_neg hb] at h
    exact h

/-- Memory.v `Mem.perm_free_inv`. -/
theorem perm_free_inv (b : Block) (ofs : Int) (k : PermKind)
    (p : Permission) (h : perm m1 b ofs k p) :
    (b = bf ∧ lo ≤ ofs ∧ ofs < hi) ∨ perm m2 b ofs k p := by
  unfold perm
  rw [free_access m1 bf lo hi m2 FREE, PMap.gsspec]
  by_cases hb : b = bf
  · by_cases hc : lo ≤ ofs ∧ ofs < hi
    · exact Or.inl ⟨hb, hc⟩
    · rw [if_pos hb]
      simp only [if_neg hc]
      rw [← hb]
      exact Or.inr h
  · rw [if_neg hb]
    exact Or.inr h

/-- Memory.v `Mem.valid_access_free_1`. -/
theorem valid_access_free_1 (chunk : MemoryChunk) (b : Block) (ofs : Int)
    (p : Permission) (h : valid_access m1 chunk b ofs p)
    (hcond : b ≠ bf ∨ lo ≥ hi ∨ ofs + size_chunk chunk ≤ lo ∨ hi ≤ ofs) :
    valid_access m2 chunk b ofs p := by
  obtain ⟨hr, ha⟩ := h
  refine ⟨fun o ho => perm_free_1 m1 bf lo hi m2 FREE b o .Cur p ?_
    (hr o ho), ha⟩
  rcases hcond with h' | h' | h' | h'
  · exact Or.inl h'
  · right; omega
  · right; omega
  · right; omega

/-- Memory.v `Mem.valid_access_free_2`. -/
theorem valid_access_free_2 (chunk : MemoryChunk) (ofs : Int)
    (p : Permission) (h1 : lo < hi) (h2 : ofs + size_chunk chunk > lo)
    (h3 : ofs < hi) : ¬ valid_access m2 chunk bf ofs p := by
  intro hv
  obtain ⟨hr, _⟩ := hv
  have hsz := size_chunk_pos chunk
  by_cases hlt : ofs < lo
  · exact perm_free_2 m1 bf lo hi m2 FREE lo .Cur p ⟨by omega, by omega⟩
      (hr lo ⟨by omega, by omega⟩)
  · exact perm_free_2 m1 bf lo hi m2 FREE ofs .Cur p ⟨by omega, by omega⟩
      (hr ofs ⟨by omega, by omega⟩)

/-- Memory.v `Mem.valid_access_free_inv_1`. -/
theorem valid_access_free_inv_1 (chunk : MemoryChunk) (b : Block)
    (ofs : Int) (p : Permission) (h : valid_access m2 chunk b ofs p) :
    valid_access m1 chunk b ofs p :=
  ⟨fun o ho => perm_free_3 m1 bf lo hi m2 FREE b o .Cur p (h.1 o ho),
   h.2⟩

/-- Memory.v `Mem.valid_access_free_inv_2`. -/
theorem valid_access_free_inv_2 (chunk : MemoryChunk) (ofs : Int)
    (p : Permission) (h : valid_access m2 chunk bf ofs p) :
    lo ≥ hi ∨ ofs + size_chunk chunk ≤ lo ∨ hi ≤ ofs := by
  by_cases h1 : lo < hi
  · by_cases h2 : ofs + size_chunk chunk ≤ lo
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : hi ≤ ofs
      · exact Or.inr (Or.inr h3)
      · exact absurd h (valid_access_free_2 m1 bf lo hi m2 FREE chunk ofs p
          h1 (by omega) (by omega))
  · exact Or.inl (by omega)

/-- Memory.v `Mem.load_free`. -/
theorem load_free (chunk : MemoryChunk) (b : Block) (ofs : Int)
    (hcond : b ≠ bf ∨ lo ≥ hi ∨ ofs + size_chunk chunk ≤ lo ∨ hi ≤ ofs) :
    load chunk m2 b ofs = load chunk m1 b ofs := by
  unfold load
  by_cases hv : valid_access m2 chunk b ofs .Readable
  · rw [if_pos hv,
      if_pos (valid_access_free_inv_1 m1 bf lo hi m2 FREE chunk b ofs
        .Readable hv)]
    rw [free_contents m1 bf lo hi m2 FREE]
  · rw [if_neg hv,
      if_neg (fun h2 => hv (valid_access_free_1 m1 bf lo hi m2 FREE chunk b
        ofs .Readable h2 hcond))]

/-- Memory.v `Mem.load_free_2`. -/
theorem load_free_2 (chunk : MemoryChunk) (b : Block) (ofs : Int)
    (v : Val) (h : load chunk m2 b ofs = some v) :
    load chunk m1 b ofs = some v := by
  have hva := valid_access_free_inv_1 m1 bf lo hi m2 FREE chunk b ofs
    .Readable (load_valid_access m2 chunk b ofs v h)
  unfold load
  rw [if_pos hva, load_result chunk m2 b ofs v h,
    free_contents m1 bf lo hi m2 FREE]

/-- Memory.v `Mem.loadbytes_free`. -/
theorem loadbytes_free (b : Block) (ofs n : Int)
    (hcond : b ≠ bf ∨ lo ≥ hi ∨ ofs + n ≤ lo ∨ hi ≤ ofs) :
    loadbytes m2 b ofs n = loadbytes m1 b ofs n := by
  unfold loadbytes
  by_cases hr : range_perm m2 b ofs (ofs + n) .Cur .Readable
  · have hr1 : range_perm m1 b ofs (ofs + n) .Cur .Readable :=
      fun o ho => perm_free_3 m1 bf lo hi m2 FREE b o .Cur .Readable
        (hr o ho)
    rw [if_pos hr, if_pos hr1]
    rw [free_contents m1 bf lo hi m2 FREE]
  · have hnr : ¬ range_perm m1 b ofs (ofs + n) .Cur .Readable := fun h2 =>
      hr (fun o ho => perm_free_1 m1 bf lo hi m2 FREE b o .Cur .Readable
        (by rcases hcond with h' | h' | h' | h'
            · exact Or.inl h'
            · right; omega
            · right; omega
            · right; omega)
        (h2 o ho))
    rw [if_neg hr, if_neg hnr]

/-- Memory.v `Mem.loadbytes_free_2`. -/
theorem loadbytes_free_2 (b : Block) (ofs n : Int) (bytes : List Memval)
    (h : loadbytes m2 b ofs n = some bytes) :
    loadbytes m1 b ofs n = some bytes := by
  have hr := loadbytes_range_perm m2 b ofs n bytes h
  have hr1 : range_perm m1 b ofs (ofs + n) .Cur .Readable :=
    fun o ho => perm_free_3 m1 bf lo hi m2 FREE b o .Cur .Readable
      (hr o ho)
  unfold loadbytes at h ⊢
  rw [if_pos hr] at h
  rw [if_pos hr1, ← free_contents m1 bf lo hi m2 FREE]
  exact h

end FREE

/-! ### Properties related to `drop_perm` -/

/-- Memory.v `Mem.range_perm_drop_1`. -/
theorem range_perm_drop_1 (m : Mem) (b : Block) (lo hi : Int)
    (p : Permission) (m' : Mem) (h : drop_perm m b lo hi p = some m') :
    range_perm m b lo hi .Cur .Freeable := by
  by_cases hr : range_perm m b lo hi .Cur .Freeable
  · exact hr
  · unfold drop_perm at h
    rw [dif_neg hr] at h
    exact nomatch h

/-- Memory.v `Mem.range_perm_drop_2` (stated with `∃` rather than a
    `sig` type). -/
theorem range_perm_drop_2 (m : Mem) (b : Block) (lo hi : Int)
    (p : Permission) (h : range_perm m b lo hi .Cur .Freeable) :
    ∃ m', drop_perm m b lo hi p = some m' :=
  ⟨_, by unfold drop_perm; rw [dif_pos h]⟩

section DROP

variable (m : Mem) (b : Block) (lo hi : Int) (p : Permission) (m' : Mem)
  (DROP : drop_perm m b lo hi p = some m')

include DROP

/-- Helper (Coq inlines the corresponding `inv DROP`): the access map
    after `drop_perm`. -/
theorem drop_access : m'.mem_access = PMap.set b
    (fun ofs k => if lo ≤ ofs ∧ ofs < hi then some p
                  else PMap.get b m.mem_access ofs k)
    m.mem_access := by
  have hr := range_perm_drop_1 m b lo hi p m' DROP
  unfold drop_perm at DROP
  rw [dif_pos hr] at DROP
  injection DROP with h
  rw [← h]

/-- Helper: the contents after `drop_perm`. -/
theorem drop_contents : m'.mem_contents = m.mem_contents := by
  have hr := range_perm_drop_1 m b lo hi p m' DROP
  unfold drop_perm at DROP
  rw [dif_pos hr] at DROP
  injection DROP with h
  rw [← h]

/-- Memory.v `Mem.nextblock_drop`. -/
theorem nextblock_drop : m'.nextblock = m.nextblock := by
  have hr := range_perm_drop_1 m b lo hi p m' DROP
  unfold drop_perm at DROP
  rw [dif_pos hr] at DROP
  injection DROP with h
  rw [← h]

/-- Memory.v `Mem.drop_perm_valid_block_1`. -/
theorem drop_perm_valid_block_1 (b' : Block) (h : valid_block m b') :
    valid_block m' b' := by
  unfold valid_block
  rw [nextblock_drop m b lo hi p m' DROP]
  exact h

/-- Memory.v `Mem.drop_perm_valid_block_2`. -/
theorem drop_perm_valid_block_2 (b' : Block) (h : valid_block m' b') :
    valid_block m b' := by
  unfold valid_block at h
  rw [nextblock_drop m b lo hi p m' DROP] at h
  exact h

/-- Memory.v `Mem.perm_drop_1`. -/
theorem perm_drop_1 (ofs : Int) (k : PermKind)
    (h : lo ≤ ofs ∧ ofs < hi) : perm m' b ofs k p := by
  unfold perm
  rw [drop_access m b lo hi p m' DROP, PMap.gss]
  simp only [if_pos h]
  show perm_order p p
  exact .perm_refl _

/-- Memory.v `Mem.perm_drop_2`. -/
theorem perm_drop_2 (ofs : Int) (k : PermKind) (p' : Permission)
    (h : lo ≤ ofs ∧ ofs < hi) (hp : perm m' b ofs k p') :
    perm_order p p' := by
  unfold perm at hp
  rw [drop_access m b lo hi p m' DROP, PMap.gss] at hp
  simp only [if_pos h] at hp
  exact hp

/-- Memory.v `Mem.perm_drop_3`. -/
theorem perm_drop_3 (b' : Block) (ofs : Int) (k : PermKind)
    (p' : Permission) (hcond : b' ≠ b ∨ ofs < lo ∨ hi ≤ ofs)
    (h : perm m b' ofs k p') : perm m' b' ofs k p' := by
  unfold perm
  rw [drop_access m b lo hi p m' DROP, PMap.gsspec]
  by_cases hb : b' = b
  · rw [if_pos hb]
    have hc : ¬ (lo ≤ ofs ∧ ofs < hi) := by
      rcases hcond with h' | h' | h'
      · exact absurd hb h'
      · omega
      · omega
    simp only [if_neg hc]
    rw [← hb]
    exact h
  · rw [if_neg hb]
    exact h

/-- Memory.v `Mem.perm_drop_4`. -/
theorem perm_drop_4 (b' : Block) (ofs : Int) (k : PermKind)
    (p' : Permission) (h : perm m' b' ofs k p') : perm m b' ofs k p' := by
  have hr := range_perm_drop_1 m b lo hi p m' DROP
  unfold perm at h
  rw [drop_access m b lo hi p m' DROP, PMap.gsspec] at h
  by_cases hb : b' = b
  · rw [if_pos hb] at h
    by_cases hc : lo ≤ ofs ∧ ofs < hi
    · simp only [if_pos hc] at h
      have hmax : perm m b ofs k .Freeable :=
        perm_cur m b ofs k .Freeable (hr ofs hc)
      rw [hb]
      exact perm_implies m b ofs k p p'
        (perm_implies m b ofs k .Freeable p hmax (.perm_F_any p)) h
    · simp only [if_neg hc] at h
      rw [hb]
      exact h
  · rw [if_neg hb] at h
    exact h

/-- Memory.v `Mem.valid_access_drop_1`. -/
theorem valid_access_drop_1 (chunk : MemoryChunk) (b' : Block)
    (ofs : Int) (p' : Permission)
    (hcond : b' ≠ b ∨ ofs + size_chunk chunk ≤ lo ∨ hi ≤ ofs ∨
      perm_order p p')
    (h : valid_access m chunk b' ofs p') :
    valid_access m' chunk b' ofs p' := by
  obtain ⟨hr, ha⟩ := h
  refine ⟨fun o ho => ?_, ha⟩
  by_cases hb : b' = b
  · by_cases hlt : o < lo
    · exact perm_drop_3 m b lo hi p m' DROP b' o .Cur p'
        (Or.inr (Or.inl hlt)) (hr o ho)
    · by_cases hge : hi ≤ o
      · exact perm_drop_3 m b lo hi p m' DROP b' o .Cur p'
          (Or.inr (Or.inr hge)) (hr o ho)
      · have hpp : perm_order p p' := by
          rcases hcond with h' | h' | h' | h'
          · exact absurd hb h'
          · exact False.elim (by omega)
          · exact False.elim (by omega)
          · exact h'
        exact perm_implies m' b' o .Cur p p'
          (by rw [hb]
              exact perm_drop_1 m b lo hi p m' DROP o .Cur
                ⟨by omega, by omega⟩)
          hpp
  · exact perm_drop_3 m b lo hi p m' DROP b' o .Cur p' (Or.inl hb)
      (hr o ho)

/-- Memory.v `Mem.valid_access_drop_2`. -/
theorem valid_access_drop_2 (chunk : MemoryChunk) (b' : Block)
    (ofs : Int) (p' : Permission) (h : valid_access m' chunk b' ofs p') :
    valid_access m chunk b' ofs p' :=
  ⟨fun o ho => perm_drop_4 m b lo hi p m' DROP b' o .Cur p' (h.1 o ho),
   h.2⟩

/-- Memory.v `Mem.load_drop`. -/
theorem load_drop (chunk : MemoryChunk) (b' : Block) (ofs : Int)
    (hcond : b' ≠ b ∨ ofs + size_chunk chunk ≤ lo ∨ hi ≤ ofs ∨
      perm_order p .Readable) :
    load chunk m' b' ofs = load chunk m b' ofs := by
  unfold load
  by_cases hv : valid_access m chunk b' ofs .Readable
  · rw [if_pos hv,
      if_pos (valid_access_drop_1 m b lo hi p m' DROP chunk b' ofs
        .Readable hcond hv)]
    rw [drop_contents m b lo hi p m' DROP]
  · rw [if_neg hv,
      if_neg (fun h2 => hv (valid_access_drop_2 m b lo hi p m' DROP chunk
        b' ofs .Readable h2))]

/-- Memory.v `Mem.loadbytes_drop`. -/
theorem loadbytes_drop (b' : Block) (ofs n : Int)
    (hcond : b' ≠ b ∨ ofs + n ≤ lo ∨ hi ≤ ofs ∨ perm_order p .Readable) :
    loadbytes m' b' ofs n = loadbytes m b' ofs n := by
  unfold loadbytes
  by_cases hr : range_perm m b' ofs (ofs + n) .Cur .Readable
  · have hr2 : range_perm m' b' ofs (ofs + n) .Cur .Readable := by
      intro o ho
      by_cases hb : b' = b
      · by_cases hlt : o < lo
        · exact perm_drop_3 m b lo hi p m' DROP b' o .Cur .Readable
            (Or.inr (Or.inl hlt)) (hr o ho)
        · by_cases hge : hi ≤ o
          · exact perm_drop_3 m b lo hi p m' DROP b' o .Cur .Readable
              (Or.inr (Or.inr hge)) (hr o ho)
          · have hpp : perm_order p .Readable := by
              rcases hcond with h' | h' | h' | h'
              · exact absurd hb h'
              · exact False.elim (by omega)
              · exact False.elim (by omega)
              · exact h'
            exact perm_implies m' b' o .Cur p .Readable
              (by rw [hb]
                  exact perm_drop_1 m b lo hi p m' DROP o .Cur
                    ⟨by omega, by omega⟩)
              hpp
      · exact perm_drop_3 m b lo hi p m' DROP b' o .Cur .Readable
          (Or.inl hb) (hr o ho)
    rw [if_pos hr, if_pos hr2, drop_contents m b lo hi p m' DROP]
  · have hnr : ¬ range_perm m' b' ofs (ofs + n) .Cur .Readable :=
      fun h2 => hr (fun o ho =>
        perm_drop_4 m b lo hi p m' DROP b' o .Cur .Readable (h2 o ho))
    rw [if_neg hr, if_neg hnr]

end DROP

/-! ## Invariance outside a region -/

/-- `Memory.Mem.unchanged_on`: permissions and readable contents at points
    selected by `P` are unchanged; allocation of fresh blocks is allowed. -/
structure unchanged_on (P : Block → Int → Prop) (mBefore mAfter : Mem) : Prop where
  unchanged_on_nextblock : Pos.le mBefore.nextblock mAfter.nextblock
  unchanged_on_perm : ∀ b ofs k p,
    P b ofs → valid_block mBefore b →
    (perm mBefore b ofs k p ↔ perm mAfter b ofs k p)
  unchanged_on_contents : ∀ b ofs,
    P b ofs → perm mBefore b ofs .Cur .Readable →
    ZMap.get ofs (PMap.get b mAfter.mem_contents) =
      ZMap.get ofs (PMap.get b mBefore.mem_contents)

theorem unchanged_on_refl (P : Block → Int → Prop) (m : Mem) :
    unchanged_on P m m := by
  constructor
  · exact Pos.le_refl _
  · intros; rfl
  · intros; rfl

theorem valid_block_unchanged_on {P : Block → Int → Prop}
    {m m' : Mem} {b : Block} (h : unchanged_on P m m')
    (hv : valid_block m b) : valid_block m' b := by
  unfold valid_block at hv ⊢
  exact Pos.lt_le_trans hv h.unchanged_on_nextblock

theorem perm_unchanged_on {P : Block → Int → Prop}
    {m m' : Mem} {b : Block} {ofs : Int} {k : PermKind} {p : Permission}
    (h : unchanged_on P m m') (hp : P b ofs)
    (hperm : perm m b ofs k p) : perm m' b ofs k p := by
  exact (h.unchanged_on_perm b ofs k p hp
    (perm_valid_block m b ofs k p hperm)).mp hperm

theorem perm_unchanged_on_2 {P : Block → Int → Prop}
    {m m' : Mem} {b : Block} {ofs : Int} {k : PermKind} {p : Permission}
    (h : unchanged_on P m m') (hp : P b ofs) (hv : valid_block m b)
    (hperm : perm m' b ofs k p) : perm m b ofs k p :=
  (h.unchanged_on_perm b ofs k p hp hv).mpr hperm

theorem unchanged_on_trans {P : Block → Int → Prop}
    {m₁ m₂ m₃ : Mem} (h₁₂ : unchanged_on P m₁ m₂)
    (h₂₃ : unchanged_on P m₂ m₃) : unchanged_on P m₁ m₃ := by
  constructor
  · exact Pos.le_trans h₁₂.unchanged_on_nextblock h₂₃.unchanged_on_nextblock
  · intro b ofs k p hp hv
    exact (h₁₂.unchanged_on_perm b ofs k p hp hv).trans
      (h₂₃.unchanged_on_perm b ofs k p hp
        (valid_block_unchanged_on h₁₂ hv))
  · intro b ofs hp hread
    calc
      ZMap.get ofs (PMap.get b m₃.mem_contents) =
          ZMap.get ofs (PMap.get b m₂.mem_contents) :=
        h₂₃.unchanged_on_contents b ofs hp
          (perm_unchanged_on h₁₂ hp hread)
      _ = ZMap.get ofs (PMap.get b m₁.mem_contents) :=
        h₁₂.unchanged_on_contents b ofs hp hread

/-! ## Memory extensions -/

/-- Generic injection of memory permissions and readable contents.  This is
    `Memory.Mem.mem_inj`, included here because `extends` is its identity-map
    specialization. -/
structure mem_inj (f : Val.Meminj) (m₁ m₂ : Mem) : Prop where
  mi_perm : ∀ b₁ b₂ delta ofs k p,
    f b₁ = some (b₂, delta) → perm m₁ b₁ ofs k p →
    perm m₂ b₂ (ofs + delta) k p
  mi_align : ∀ b₁ b₂ delta ofs sz p,
    f b₁ = some (b₂, delta) → sz > 0 →
    range_perm m₁ b₁ ofs (ofs + sz) .Max p →
    min_safe_alignment sz ∣ delta
  mi_memval : ∀ b₁ ofs b₂ delta,
    f b₁ = some (b₂, delta) → perm m₁ b₁ ofs .Cur .Readable →
    memval_inject f
      (ZMap.get ofs (PMap.get b₁ m₁.mem_contents))
      (ZMap.get (ofs + delta) (PMap.get b₂ m₂.mem_contents))

/-- `Memory.Mem.extends`: same blocks, permissions at least as permissive,
    readable cells more defined, and newly-valid permissions only outside the
    source block bounds. -/
structure «extends» (m₁ m₂ : Mem) : Prop where
  mext_next : m₁.nextblock = m₂.nextblock
  mext_inj : mem_inj inject_id m₁ m₂
  mext_perm_inv : ∀ b ofs k p,
    perm m₂ b ofs k p →
    perm m₁ b ofs k p ∨ ¬ perm m₁ b ofs .Max .Nonempty

theorem extends_refl (m : Mem) : «extends» m m := by
  constructor
  · rfl
  · constructor
    · intro b₁ b₂ delta ofs k p hf hp
      simp [inject_id] at hf
      obtain ⟨rfl, rfl⟩ := hf
      simpa using hp
    · intro b₁ b₂ delta ofs sz p hf _ _
      simp [inject_id] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨0, by simp⟩
    · intro b₁ ofs b₂ delta hf hp
      simp [inject_id] at hf
      obtain ⟨rfl, rfl⟩ := hf
      simpa [memval_lessdef] using
        memval_lessdef_refl (ZMap.get ofs (PMap.get b₁ m.mem_contents))
  · intro b ofs k p hp
    exact Or.inl hp

theorem valid_block_extends {m₁ m₂ : Mem} (h : «extends» m₁ m₂)
    (b : Block) : valid_block m₁ b ↔ valid_block m₂ b := by
  unfold valid_block
  rw [h.mext_next]

theorem perm_extends {m₁ m₂ : Mem} (h : «extends» m₁ m₂)
    {b : Block} {ofs : Int} {k : PermKind} {p : Permission}
    (hp : perm m₁ b ofs k p) : perm m₂ b ofs k p := by
  have := h.mext_inj.mi_perm b b 0 ofs k p (by simp [inject_id]) hp
  simpa using this

theorem perm_extends_inv {m₁ m₂ : Mem} (h : «extends» m₁ m₂)
    {b : Block} {ofs : Int} {k : PermKind} {p : Permission}
    (hp : perm m₂ b ofs k p) :
    perm m₁ b ofs k p ∨ ¬ perm m₁ b ofs .Max .Nonempty :=
  h.mext_perm_inv b ofs k p hp

theorem valid_access_extends {m₁ m₂ : Mem} (h : «extends» m₁ m₂)
    {chunk : MemoryChunk} {b : Block} {ofs : Int} {p : Permission}
    (ha : valid_access m₁ chunk b ofs p) : valid_access m₂ chunk b ofs p := by
  exact ⟨fun ofs' hr => perm_extends h (ha.1 ofs' hr), ha.2⟩

/-! ## Memory injections -/

/-- Distinct source blocks do not overlap after applying an injection. -/
def meminj_no_overlap (f : Val.Meminj) (m : Mem) : Prop :=
  ∀ b₁ b₁' delta₁ b₂ b₂' delta₂ ofs₁ ofs₂,
    b₁ ≠ b₂ →
    f b₁ = some (b₁', delta₁) →
    f b₂ = some (b₂', delta₂) →
    perm m b₁ ofs₁ .Max .Nonempty →
    perm m b₂ ofs₂ .Max .Nonempty →
    b₁' ≠ b₂' ∨ ofs₁ + delta₁ ≠ ofs₂ + delta₂

/-- `Memory.Mem.inject`: a complete memory injection, including allocation,
    non-overlap, representability, and inverse-permission invariants. -/
structure inject (f : Val.Meminj) (m₁ m₂ : Mem) : Prop where
  mi_inj : mem_inj f m₁ m₂
  mi_freeblocks : ∀ b, ¬ valid_block m₁ b → f b = none
  mi_mappedblocks : ∀ b b' delta,
    f b = some (b', delta) → valid_block m₂ b'
  mi_no_overlap : meminj_no_overlap f m₁
  mi_representable : ∀ b b' delta ofs,
    f b = some (b', delta) →
    (perm m₁ b (POfs.unsigned ofs) .Max .Nonempty ∨
      perm m₁ b (POfs.unsigned ofs - 1) .Max .Nonempty) →
    delta ≥ 0 ∧ 0 ≤ POfs.unsigned ofs + delta ∧
      POfs.unsigned ofs + delta ≤ POfs.max_unsigned
  mi_perm_inv : ∀ b₁ ofs b₂ delta k p,
    f b₁ = some (b₂, delta) →
    perm m₂ b₂ (ofs + delta) k p →
    perm m₁ b₁ ofs k p ∨ ¬ perm m₁ b₁ ofs .Max .Nonempty

theorem valid_block_inject_1 {f : Val.Meminj} {m₁ m₂ : Mem}
    {b₁ b₂ : Block} {delta : Int} (hf : f b₁ = some (b₂, delta))
    (hi : inject f m₁ m₂) : valid_block m₁ b₁ := by
  exact Classical.byContradiction fun hn => by
    rw [hi.mi_freeblocks b₁ hn] at hf
    contradiction

theorem valid_block_inject_2 {f : Val.Meminj} {m₁ m₂ : Mem}
    {b₁ b₂ : Block} {delta : Int} (hf : f b₁ = some (b₂, delta))
    (hi : inject f m₁ m₂) : valid_block m₂ b₂ :=
  hi.mi_mappedblocks b₁ b₂ delta hf

theorem perm_inject {f : Val.Meminj} {m₁ m₂ : Mem}
    {b₁ b₂ : Block} {delta ofs : Int} {k : PermKind} {p : Permission}
    (hf : f b₁ = some (b₂, delta)) (hi : inject f m₁ m₂)
    (hp : perm m₁ b₁ ofs k p) : perm m₂ b₂ (ofs + delta) k p :=
  hi.mi_inj.mi_perm b₁ b₂ delta ofs k p hf hp

theorem perm_inject_inv {f : Val.Meminj} {m₁ m₂ : Mem}
    {b₁ b₂ : Block} {delta ofs : Int} {k : PermKind} {p : Permission}
    (hi : inject f m₁ m₂) (hf : f b₁ = some (b₂, delta))
    (hp : perm m₂ b₂ (ofs + delta) k p) :
    perm m₁ b₁ ofs k p ∨ ¬ perm m₁ b₁ ofs .Max .Nonempty :=
  hi.mi_perm_inv b₁ ofs b₂ delta k p hf hp

theorem range_perm_inject {f : Val.Meminj} {m₁ m₂ : Mem}
    {b₁ b₂ : Block} {delta lo hi : Int} {k : PermKind} {p : Permission}
    (hf : f b₁ = some (b₂, delta)) (hinj : inject f m₁ m₂)
    (hr : range_perm m₁ b₁ lo hi k p) :
    range_perm m₂ b₂ (lo + delta) (hi + delta) k p := by
  intro ofs hofs
  have hs := hr (ofs - delta) (by omega)
  have hp := perm_inject hf hinj hs
  have heq : ofs - delta + delta = ofs := by omega
  rwa [heq] at hp

theorem valid_access_inject {f : Val.Meminj} {m₁ m₂ : Mem}
    {chunk : MemoryChunk} {b₁ b₂ : Block} {ofs delta : Int} {p : Permission}
    (hf : f b₁ = some (b₂, delta)) (hinj : inject f m₁ m₂)
    (ha : valid_access m₁ chunk b₁ ofs p) :
    valid_access m₂ chunk b₂ (ofs + delta) p := by
  refine ⟨?_, ?_⟩
  · intro ofs' hofs
    have hp := perm_inject hf hinj (ha.1 (ofs' - delta) (by omega))
    have heq : ofs' - delta + delta = ofs' := by omega
    rwa [heq] at hp
  · obtain ⟨q, hq⟩ :=
      min_safe_alignment_sound (size_chunk chunk) chunk (by omega)
    obtain ⟨r, hr⟩ := hinj.mi_inj.mi_align b₁ b₂ delta ofs
      (size_chunk chunk) p hf (size_chunk_pos chunk)
      (fun ofs' hofs => perm_max m₁ b₁ ofs' .Cur p (ha.1 ofs' hofs))
    obtain ⟨c, hc⟩ := ha.2
    refine ⟨c + q * r, ?_⟩
    rw [hc, hr, hq, Int.mul_add, Int.mul_assoc]

theorem valid_pointer_inject {f : Val.Meminj} {m₁ m₂ : Mem}
    {b₁ b₂ : Block} {ofs delta : Int}
    (hf : f b₁ = some (b₂, delta)) (hinj : inject f m₁ m₂)
    (hp : valid_pointer m₁ b₁ ofs = true) :
    valid_pointer m₂ b₂ (ofs + delta) = true := by
  rw [valid_pointer_valid_access] at hp ⊢
  exact valid_access_inject hf hinj hp

theorem weak_valid_pointer_inject {f : Val.Meminj} {m₁ m₂ : Mem}
    {b₁ b₂ : Block} {ofs delta : Int}
    (hf : f b₁ = some (b₂, delta)) (hinj : inject f m₁ m₂)
    (hp : weak_valid_pointer m₁ b₁ ofs = true) :
    weak_valid_pointer m₂ b₂ (ofs + delta) = true := by
  rw [weak_valid_pointer_spec] at hp ⊢
  rcases hp with hp | hp
  · exact Or.inl (valid_pointer_inject hf hinj hp)
  · right
    have hv := valid_pointer_inject hf hinj hp
    have heq : ofs - 1 + delta = ofs + delta - 1 := by omega
    rwa [heq] at hv

theorem inject_no_overlap {f : Val.Meminj} {m₁ m₂ : Mem}
    {b₁ b₂ b₁' b₂' : Block} {delta₁ delta₂ ofs₁ ofs₂ : Int}
    (hinj : inject f m₁ m₂) (hne : b₁ ≠ b₂)
    (hf₁ : f b₁ = some (b₁', delta₁))
    (hf₂ : f b₂ = some (b₂', delta₂))
    (hp₁ : perm m₁ b₁ ofs₁ .Max .Nonempty)
    (hp₂ : perm m₁ b₂ ofs₂ .Max .Nonempty) :
    b₁' ≠ b₂' ∨ ofs₁ + delta₁ ≠ ofs₂ + delta₂ :=
  hinj.mi_no_overlap b₁ b₁' delta₁ b₂ b₂' delta₂ ofs₁ ofs₂
    hne hf₁ hf₂ hp₁ hp₂

private theorem getN_inject {f : Val.Meminj} {m₁ m₂ : Mem}
    {b₁ b₂ : Block} {delta : Int} (hinj : mem_inj f m₁ m₂)
    (hf : f b₁ = some (b₂, delta)) (n : Nat) (ofs : Int)
    (hr : range_perm m₁ b₁ ofs (ofs + n) .Cur .Readable) :
    ListForall2 (memval_inject f)
      (getN n ofs (PMap.get b₁ m₁.mem_contents))
      (getN n (ofs + delta) (PMap.get b₂ m₂.mem_contents)) := by
  induction n generalizing ofs with
  | zero => exact .nil
  | succ n ih =>
    simp only [getN]
    constructor
    · exact hinj.mi_memval b₁ ofs b₂ delta hf (hr ofs (by omega))
    · have heq : ofs + delta + 1 = ofs + 1 + delta := by omega
      rw [heq]
      apply ih (ofs + 1)
      intro ofs' hofs
      apply hr ofs'
      omega

theorem load_inject {f : Val.Meminj} {m₁ m₂ : Mem}
    {chunk : MemoryChunk} {b₁ b₂ : Block} {ofs delta : Int} {v₁ : Val}
    (hinj : inject f m₁ m₂) (hload : load chunk m₁ b₁ ofs = some v₁)
    (hf : f b₁ = some (b₂, delta)) :
    ∃ v₂, load chunk m₂ b₂ (ofs + delta) = some v₂ ∧ Val.inject f v₁ v₂ := by
  have hva₁ := load_valid_access m₁ chunk b₁ ofs v₁ hload
  have hva₂ := valid_access_inject hf hinj hva₁
  let bytes₂ := getN (size_chunk_nat chunk) (ofs + delta)
    (PMap.get b₂ m₂.mem_contents)
  refine ⟨decode_val chunk bytes₂, ?_, ?_⟩
  · unfold load
    rw [if_pos hva₂]
  · have hv₁ := load_result chunk m₁ b₁ ofs v₁ hload
    rw [hv₁]
    apply decode_val_inject
    apply getN_inject hinj.mi_inj hf
    intro ofs' hofs
    apply hva₁.1 ofs'
    rw [size_chunk_conv]
    exact hofs

theorem loadbytes_inject {f : Val.Meminj} {m₁ m₂ : Mem}
    {b₁ b₂ : Block} {ofs len delta : Int} {bytes₁ : List Memval}
    (hinj : inject f m₁ m₂)
    (hload : loadbytes m₁ b₁ ofs len = some bytes₁)
    (hf : f b₁ = some (b₂, delta)) :
    ∃ bytes₂, loadbytes m₂ b₂ (ofs + delta) len = some bytes₂ ∧
      ListForall2 (memval_inject f) bytes₁ bytes₂ := by
  have hr₁ := loadbytes_range_perm m₁ b₁ ofs len bytes₁ hload
  have hr₂ := range_perm_inject hf hinj hr₁
  let bytes₂ := getN len.toNat (ofs + delta) (PMap.get b₂ m₂.mem_contents)
  refine ⟨bytes₂, ?_, ?_⟩
  · unfold loadbytes
    have heq : ofs + delta + len = ofs + len + delta := by omega
    rw [if_pos (heq ▸ hr₂)]
  · unfold loadbytes at hload
    rw [if_pos hr₁] at hload
    cases hload
    apply getN_inject hinj.mi_inj hf
    intro ofs' hofs
    by_cases hn : 0 ≤ len
    · rw [Int.toNat_of_nonneg hn] at hofs
      exact hr₁ ofs' hofs
    · omega

theorem store_unchanged_on (P : Block → Int → Prop)
    {chunk : MemoryChunk} {m m' : Mem} {b : Block} {ofs : Int} {v : Val}
    (hstore : store chunk m b ofs v = some m')
    (hout : ∀ i, ofs ≤ i → i < ofs + size_chunk chunk → ¬ P b i) :
    unchanged_on P m m' := by
  constructor
  · rw [Mem.nextblock_store chunk m b ofs v m' hstore]
    exact Pos.le_refl _
  · intro b' ofs' k p _ _
    constructor
    · exact Mem.perm_store_1 chunk m b ofs v m' hstore b' ofs' k p
    · exact Mem.perm_store_2 chunk m b ofs v m' hstore b' ofs' k p
  · intro b' ofs' hp _
    rw [Mem.store_mem_contents chunk m b ofs v m' hstore, PMap.gsspec]
    by_cases hb : b' = b
    · simp only [if_pos hb]
      subst b'
      apply setN_outside
      rw [encode_val_length, ← size_chunk_conv]
      by_cases hlt : ofs' < ofs
      · exact Or.inl hlt
      · right
        exact Classical.byContradiction fun hr =>
          hout ofs' (by omega) (by omega) hp
    · simp only [if_neg hb]

theorem storev_unchanged_on (P : Block → Int → Prop)
    {chunk : MemoryChunk} {m m' : Mem} {b : Block} {ofs : Ptrofs} {v : Val}
    (hstore : storev chunk m (.Vptr b ofs) v = some m')
    (hout : ∀ i, POfs.unsigned ofs ≤ i →
      i < POfs.unsigned ofs + size_chunk chunk → ¬ P b i) :
    unchanged_on P m m' := by
  change (if POfs.unsigned ofs + size_chunk chunk ≤ I64.modulus
    then store chunk m b (POfs.unsigned ofs) v else none) = some m' at hstore
  by_cases hc : POfs.unsigned ofs + size_chunk chunk ≤ I64.modulus
  · rw [if_pos hc] at hstore
    exact store_unchanged_on P hstore hout
  · rw [if_neg hc] at hstore
    contradiction

/-! ### Stores and memory injections -/

theorem setN_inject (access : Int → Prop) (delta : Int) (f : Val.Meminj)
    {vl₁ vl₂ : List Memval} (hvl : ListForall2 (memval_inject f) vl₁ vl₂)
    (p : Int) (c₁ c₂ : ZMap.t Memval)
    (hc : ∀ q, access q →
      memval_inject f (ZMap.get q c₁) (ZMap.get (q + delta) c₂)) :
    ∀ q, access q →
      memval_inject f (ZMap.get q (setN vl₁ p c₁))
        (ZMap.get (q + delta) (setN vl₂ (p + delta) c₂)) := by
  induction hvl generalizing p c₁ c₂ with
  | nil => exact hc
  | cons hv _ ih =>
    intro q hq
    simp only [setN]
    have heq : p + delta + 1 = p + 1 + delta := by omega
    rw [heq]
    apply ih (p + 1) (ZMap.set p _ c₁) (ZMap.set (p + delta) _ c₂)
    intro r hr
    rw [ZMap.gsspec, ZMap.gsspec]
    by_cases e : r = p
    · subst r
      simp [hv]
    · have e' : r + delta ≠ p + delta := by omega
      simp [e, e', hc r hr]
    exact hq

private theorem valid_access_mem_inj {f : Val.Meminj} {m₁ m₂ : Mem}
    {chunk : MemoryChunk} {b₁ b₂ : Block} {ofs delta : Int} {p : Permission}
    (hi : mem_inj f m₁ m₂) (hf : f b₁ = some (b₂, delta))
    (ha : valid_access m₁ chunk b₁ ofs p) :
    valid_access m₂ chunk b₂ (ofs + delta) p := by
  refine ⟨?_, ?_⟩
  · intro q hq
    have hp := hi.mi_perm b₁ b₂ delta (q - delta) .Cur p hf
      (ha.1 (q - delta) (by omega))
    have : q - delta + delta = q := by omega
    rwa [this] at hp
  · obtain ⟨q, hq⟩ := min_safe_alignment_sound (size_chunk chunk) chunk (by omega)
    obtain ⟨r, hr⟩ := hi.mi_align b₁ b₂ delta ofs (size_chunk chunk) p hf
      (size_chunk_pos chunk)
      (fun q hq => perm_max m₁ b₁ q .Cur p (ha.1 q hq))
    obtain ⟨c, hc⟩ := ha.2
    refine ⟨c + q * r, ?_⟩
    rw [hc, hr, hq, Int.mul_add, Int.mul_assoc]

private theorem store_mapped_mem_inj {f : Val.Meminj} {chunk : MemoryChunk}
    {m₁ n₁ m₂ : Mem} {b₁ b₂ : Block} {ofs delta : Int} {v₁ v₂ : Val}
    (hi : mem_inj f m₁ m₂) (hs₁ : store chunk m₁ b₁ ofs v₁ = some n₁)
    (hno : meminj_no_overlap f m₁) (hf : f b₁ = some (b₂, delta))
    (hv : Val.inject f v₁ v₂) :
    ∃ n₂, store chunk m₂ b₂ (ofs + delta) v₂ = some n₂ ∧ mem_inj f n₁ n₂ := by
  have hva₁ := store_valid_access_3 chunk m₁ b₁ ofs v₁ n₁ hs₁
  obtain ⟨n₂, hs₂⟩ := valid_access_store m₂ chunk b₂ (ofs + delta) v₂
    (valid_access_mem_inj hi hf hva₁)
  refine ⟨n₂, hs₂, ?_⟩
  constructor
  · intro a₁ a₂ d q k p hfa hp
    exact perm_store_1 chunk m₂ b₂ (ofs + delta) v₂ n₂ hs₂ a₂ (q + d) k p
      (hi.mi_perm a₁ a₂ d q k p hfa
        (perm_store_2 chunk m₁ b₁ ofs v₁ n₁ hs₁ a₁ q k p hp))
  · intro a₁ a₂ d q sz p hfa hsz hrange
    apply hi.mi_align a₁ a₂ d q sz p hfa hsz
    intro q' hq'
    exact perm_store_2 chunk m₁ b₁ ofs v₁ n₁ hs₁ a₁ q' .Max p
      (hrange q' hq')
  · intro a₁ q a₂ d hfa hp
    have hpold := perm_store_2 chunk m₁ b₁ ofs v₁ n₁ hs₁
      a₁ q .Cur .Readable hp
    rw [store_mem_contents chunk m₁ b₁ ofs v₁ n₁ hs₁,
      store_mem_contents chunk m₂ b₂ (ofs + delta) v₂ n₂ hs₂,
      PMap.gsspec, PMap.gsspec]
    by_cases e₁ : a₁ = b₁
    · subst a₁
      have hm := hfa
      rw [hf] at hm
      cases hm
      simp only [if_true]
      apply setN_inject (fun x => perm m₁ b₁ x .Cur .Readable) delta f
        (encode_val_inject f v₁ v₂ chunk hv) ofs _ _
      intro x hx
      exact hi.mi_memval b₁ x b₂ delta hf hx
      exact hpold
    · simp only [if_neg e₁]
      by_cases e₂ : a₂ = b₂
      · subst a₂
        simp only [if_true]
        rw [setN_outside]
        · exact hi.mi_memval a₁ q b₂ d hfa hpold
        · rw [encode_val_length, ← size_chunk_conv]
          by_cases hleft : q + d < ofs + delta
          · exact Or.inl hleft
          · right
            exact Classical.byContradiction fun hright => by
              have hwrite : perm m₁ b₁ (q + d - delta) .Max .Nonempty := by
                apply perm_implies m₁ b₁ (q + d - delta) .Max .Writable .Nonempty
                · apply perm_cur_max
                  apply hva₁.1
                  omega
                · exact .perm_any_N _
              have hread : perm m₁ a₁ q .Max .Nonempty :=
                perm_implies m₁ a₁ q .Max .Readable .Nonempty
                  (perm_cur_max m₁ a₁ q .Readable hpold) (.perm_any_N _)
              rcases hno a₁ b₂ d b₁ b₂ delta q (q + d - delta)
                e₁ hfa hf hread hwrite with hb | ho
              · exact hb rfl
              · exact ho (by omega)
      · simp only [if_neg e₂]
        exact hi.mi_memval a₁ q a₂ d hfa hpold

theorem store_mapped_inject {f : Val.Meminj} {chunk : MemoryChunk}
    {m₁ n₁ m₂ : Mem} {b₁ b₂ : Block} {ofs delta : Int} {v₁ v₂ : Val}
    (hinj : inject f m₁ m₂) (hs₁ : store chunk m₁ b₁ ofs v₁ = some n₁)
    (hf : f b₁ = some (b₂, delta)) (hv : Val.inject f v₁ v₂) :
    ∃ n₂, store chunk m₂ b₂ (ofs + delta) v₂ = some n₂ ∧ inject f n₁ n₂ := by
  obtain ⟨n₂, hs₂, hmi⟩ :=
    store_mapped_mem_inj hinj.mi_inj hs₁ hinj.mi_no_overlap hf hv
  refine ⟨n₂, hs₂, ?_⟩
  constructor
  · exact hmi
  · intro b hnv
    apply hinj.mi_freeblocks b
    intro hvb
    exact hnv (store_valid_block_1 chunk m₁ b₁ ofs v₁ n₁ hs₁ b hvb)
  · intro b b' d hfb
    exact store_valid_block_1 chunk m₂ b₂ (ofs + delta) v₂ n₂ hs₂ b'
      (hinj.mi_mappedblocks b b' d hfb)
  · intro a₁ a₁' d₁ a₂ a₂' d₂ q₁ q₂ hne hf₁ hf₂ hp₁ hp₂
    apply hinj.mi_no_overlap a₁ a₁' d₁ a₂ a₂' d₂ q₁ q₂ hne hf₁ hf₂
    · exact perm_store_2 chunk m₁ b₁ ofs v₁ n₁ hs₁ _ _ _ _ hp₁
    · exact perm_store_2 chunk m₁ b₁ ofs v₁ n₁ hs₁ _ _ _ _ hp₂
  · intro b b' d o hfb hp
    apply hinj.mi_representable b b' d o hfb
    rcases hp with hp | hp
    · exact Or.inl (perm_store_2 chunk m₁ b₁ ofs v₁ n₁ hs₁ _ _ _ _ hp)
    · exact Or.inr (perm_store_2 chunk m₁ b₁ ofs v₁ n₁ hs₁ _ _ _ _ hp)
  · intro a₁ q a₂ d k p hfa hp
    rcases hinj.mi_perm_inv a₁ q a₂ d k p hfa
      (perm_store_2 chunk m₂ b₂ (ofs + delta) v₂ n₂ hs₂ _ _ _ _ hp) with hpold | hn
    · exact Or.inl (perm_store_1 chunk m₁ b₁ ofs v₁ n₁ hs₁ _ _ _ _ hpold)
    · exact Or.inr fun hpnew => hn
        (perm_store_2 chunk m₁ b₁ ofs v₁ n₁ hs₁ _ _ _ _ hpnew)

/-- Memory.v `Mem.store_unmapped_inj`: storing into an unmapped source block
    preserves the underlying memory-content injection. -/
private theorem store_unmapped_mem_inj {f : Val.Meminj} {chunk : MemoryChunk}
    {m₁ n₁ m₂ : Mem} {b : Block} {ofs : Int} {v : Val}
    (hi : mem_inj f m₁ m₂) (hs : store chunk m₁ b ofs v = some n₁)
    (hunmapped : f b = none) : mem_inj f n₁ m₂ := by
  constructor
  · intro b₁ b₂ d q k p hf hp
    exact hi.mi_perm b₁ b₂ d q k p hf
      (perm_store_2 chunk m₁ b ofs v n₁ hs b₁ q k p hp)
  · intro b₁ b₂ d q sz p hf hsz hr
    apply hi.mi_align b₁ b₂ d q sz p hf hsz
    intro x hx
    exact perm_store_2 chunk m₁ b ofs v n₁ hs b₁ x .Max p (hr x hx)
  · intro b₁ q b₂ d hf hp
    have hne : b₁ ≠ b := by
      intro e
      subst b₁
      rw [hunmapped] at hf
      contradiction
    rw [store_mem_contents chunk m₁ b ofs v n₁ hs,
      PMap.gso b₁ b _ _ hne]
    exact hi.mi_memval b₁ q b₂ d hf
      (perm_store_2 chunk m₁ b ofs v n₁ hs b₁ q .Cur .Readable hp)

/-- Memory.v `Mem.store_unmapped_inject`: a source-side store into an
    unmapped block preserves the complete injection. -/
theorem store_unmapped_inject {f : Val.Meminj} {chunk : MemoryChunk}
    {m₁ n₁ m₂ : Mem} {b : Block} {ofs : Int} {v : Val}
    (hinj : inject f m₁ m₂) (hs : store chunk m₁ b ofs v = some n₁)
    (hunmapped : f b = none) : inject f n₁ m₂ := by
  constructor
  · exact store_unmapped_mem_inj hinj.mi_inj hs hunmapped
  · intro b' hnv
    apply hinj.mi_freeblocks b'
    intro hv
    exact hnv (store_valid_block_1 chunk m₁ b ofs v n₁ hs b' hv)
  · exact hinj.mi_mappedblocks
  · intro a₁ a₁' d₁ a₂ a₂' d₂ q₁ q₂ hne hf₁ hf₂ hp₁ hp₂
    exact hinj.mi_no_overlap a₁ a₁' d₁ a₂ a₂' d₂ q₁ q₂ hne hf₁ hf₂
      (perm_store_2 chunk m₁ b ofs v n₁ hs _ _ _ _ hp₁)
      (perm_store_2 chunk m₁ b ofs v n₁ hs _ _ _ _ hp₂)
  · intro a a' d o hfa hp
    apply hinj.mi_representable a a' d o hfa
    rcases hp with hp | hp
    · exact Or.inl (perm_store_2 chunk m₁ b ofs v n₁ hs _ _ _ _ hp)
    · exact Or.inr (perm_store_2 chunk m₁ b ofs v n₁ hs _ _ _ _ hp)
  · intro a q a' d k p hfa hp
    rcases hinj.mi_perm_inv a q a' d k p hfa hp with hpold | hn
    · exact Or.inl (perm_store_1 chunk m₁ b ofs v n₁ hs _ _ _ _ hpold)
    · exact Or.inr fun hpnew => hn
        (perm_store_2 chunk m₁ b ofs v n₁ hs _ _ _ _ hpnew)

/-- Memory.v `Mem.store_outside_inj`: a target-side store outside every
    readable mapped source image preserves the underlying injection. -/
private theorem store_outside_mem_inj {f : Val.Meminj} {chunk : MemoryChunk}
    {m₁ m₂ n₂ : Mem} {b : Block} {ofs : Int} {v : Val}
    (hi : mem_inj f m₁ m₂)
    (hout : ∀ b' delta q, f b' = some (b, delta) →
      perm m₁ b' q .Cur .Readable →
      ofs ≤ q + delta → q + delta < ofs + size_chunk chunk → False)
    (hs : store chunk m₂ b ofs v = some n₂) : mem_inj f m₁ n₂ := by
  constructor
  · intro b₁ b₂ d q k p hf hp
    exact perm_store_1 chunk m₂ b ofs v n₂ hs b₂ (q + d) k p
      (hi.mi_perm b₁ b₂ d q k p hf hp)
  · exact hi.mi_align
  · intro b₁ q b₂ d hf hp
    rw [store_mem_contents chunk m₂ b ofs v n₂ hs, PMap.gsspec]
    by_cases hb : b₂ = b
    · simp only [if_pos hb]
      subst b₂
      rw [setN_outside]
      · exact hi.mi_memval b₁ q b d hf hp
      · rw [encode_val_length, ← size_chunk_conv]
        by_cases hleft : q + d < ofs
        · exact Or.inl hleft
        · right
          exact Classical.byContradiction fun hright =>
            hout b₁ d q hf hp (by omega) (by omega)
    · simp only [if_neg hb]
      exact hi.mi_memval b₁ q b₂ d hf hp

/-- Memory.v `Mem.store_outside_inject`: a target-side store outside every
    mapped readable source image preserves the complete injection. -/
theorem store_outside_inject {f : Val.Meminj} {chunk : MemoryChunk}
    {m₁ m₂ n₂ : Mem} {b : Block} {ofs : Int} {v : Val}
    (hinj : inject f m₁ m₂)
    (hout : ∀ b' delta q, f b' = some (b, delta) →
      perm m₁ b' q .Cur .Readable →
      ofs ≤ q + delta → q + delta < ofs + size_chunk chunk → False)
    (hs : store chunk m₂ b ofs v = some n₂) : inject f m₁ n₂ := by
  constructor
  · exact store_outside_mem_inj hinj.mi_inj hout hs
  · exact hinj.mi_freeblocks
  · intro a a' d hfa
    exact store_valid_block_1 chunk m₂ b ofs v n₂ hs a'
      (hinj.mi_mappedblocks a a' d hfa)
  · exact hinj.mi_no_overlap
  · exact hinj.mi_representable
  · intro a q a' d k p hfa hp
    exact hinj.mi_perm_inv a q a' d k p hfa
      (perm_store_2 chunk m₂ b ofs v n₂ hs a' (q + d) k p hp)

/-- Memory.v `Mem.store_outside_extends`: a target-side store outside every
    readable source location preserves memory extension. -/
theorem store_outside_extends {chunk : MemoryChunk}
    {m₁ m₂ n₂ : Mem} {b : Block} {ofs : Int} {v : Val}
    (hext : «extends» m₁ m₂) (hs : store chunk m₂ b ofs v = some n₂)
    (hout : ∀ q, perm m₁ b q .Cur .Readable →
      ofs ≤ q → q < ofs + size_chunk chunk → False) :
    «extends» m₁ n₂ := by
  constructor
  · rw [nextblock_store chunk m₂ b ofs v n₂ hs]
    exact hext.mext_next
  · apply store_outside_mem_inj hext.mext_inj ?_ hs
    intro b' delta q hf hp hlo hhi
    simp [inject_id] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact hout q hp (by simpa using hlo) (by simpa using hhi)
  · intro b' q k p hp
    exact hext.mext_perm_inv b' q k p
      (perm_store_2 chunk m₂ b ofs v n₂ hs b' q k p hp)

/-- Memory.v `Mem.address_inject_gen`: representability holds for either a
    valid address or the one-past-the-end address immediately following it. -/
theorem address_inject_gen {f : Val.Meminj} {m₁ m₂ : Mem}
    {b₁ b₂ : Block} {ofs : Ptrofs} {delta : Int} {p : Permission}
    (hinj : inject f m₁ m₂)
    (hp : perm m₁ b₁ (POfs.unsigned ofs) .Cur p ∨
      perm m₁ b₁ (POfs.unsigned ofs - 1) .Cur p)
    (hf : f b₁ = some (b₂, delta)) :
    POfs.unsigned (POfs.add ofs (POfs.repr delta)) = POfs.unsigned ofs + delta := by
  have hmax : perm m₁ b₁ (POfs.unsigned ofs) .Max .Nonempty ∨
      perm m₁ b₁ (POfs.unsigned ofs - 1) .Max .Nonempty := by
    rcases hp with hp | hp
    · exact Or.inl (perm_implies m₁ b₁ _ .Max p .Nonempty
        (perm_cur_max m₁ b₁ _ p hp) (.perm_any_N _))
    · exact Or.inr (perm_implies m₁ b₁ _ .Max p .Nonempty
        (perm_cur_max m₁ b₁ _ p hp) (.perm_any_N _))
  obtain ⟨_, hlo, hhi⟩ := hinj.mi_representable b₁ b₂ delta ofs hf hmax
  have hadd : I64.add ofs (I64.repr delta) =
      I64.repr (I64.unsigned ofs + delta) := by
    simp [I64.add, I64.repr, I64.unsigned, BitVec.ofInt_add, BitVec.ofNat_toNat]
  unfold POfs.add POfs.repr POfs.unsigned
  rw [hadd, I64.unsigned_repr]
  · exact hlo
  · exact hhi

/-- Memory.v `Mem.address_inject`. -/
theorem address_inject {f : Val.Meminj} {m₁ m₂ : Mem}
    {b₁ b₂ : Block} {ofs : Ptrofs} {delta : Int} {p : Permission}
    (hinj : inject f m₁ m₂)
    (hp : perm m₁ b₁ (POfs.unsigned ofs) .Cur p)
    (hf : f b₁ = some (b₂, delta)) :
    POfs.unsigned (POfs.add ofs (POfs.repr delta)) = POfs.unsigned ofs + delta :=
  address_inject_gen hinj (Or.inl hp) hf

/-- Memory.v `Mem.address_inject_1`: the one-past-the-end specialization of
    `address_inject_gen`. -/
theorem address_inject_1 {f : Val.Meminj} {m₁ m₂ : Mem}
    {b₁ b₂ : Block} {ofs : Ptrofs} {delta : Int} {p : Permission}
    (hinj : inject f m₁ m₂)
    (hp : perm m₁ b₁ (POfs.unsigned ofs - 1) .Cur p)
    (hf : f b₁ = some (b₂, delta)) :
    POfs.unsigned (POfs.add ofs (POfs.repr delta)) = POfs.unsigned ofs + delta :=
  address_inject_gen hinj (Or.inr hp) hf

/-- Memory.v `Mem.weak_valid_pointer_inject_no_overflow`: injecting a weakly
    valid pointer cannot wrap its machine offset. -/
theorem weak_valid_pointer_inject_no_overflow {f : Val.Meminj} {m₁ m₂ : Mem}
    {b b' : Block} {ofs : Ptrofs} {delta : Int}
    (hinj : inject f m₁ m₂)
    (hp : weak_valid_pointer m₁ b (POfs.unsigned ofs) = true)
    (hf : f b = some (b', delta)) :
    0 ≤ POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ∧
      POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ≤
        POfs.max_unsigned := by
  have hp' : perm m₁ b (POfs.unsigned ofs) .Max .Nonempty ∨
      perm m₁ b (POfs.unsigned ofs - 1) .Max .Nonempty := by
    rw [weak_valid_pointer_spec] at hp
    rcases hp with hp | hp
    · exact Or.inl (perm_cur_max m₁ b _ .Nonempty
        ((valid_pointer_nonempty_perm m₁ b _).mp hp))
    · exact Or.inr (perm_cur_max m₁ b _ .Nonempty
        ((valid_pointer_nonempty_perm m₁ b _).mp hp))
  obtain ⟨hdelta, hlo, hhi⟩ :=
    hinj.mi_representable b b' delta ofs hf hp'
  have hdeltaMax : delta ≤ POfs.max_unsigned := by
    have hofs := (I64.unsigned_range_2 ofs).1
    unfold POfs.unsigned at hlo hhi hofs
    omega
  have hrepr : POfs.unsigned (POfs.repr delta) = delta := by
    exact I64.unsigned_repr delta hdelta hdeltaMax
  rw [hrepr]
  exact ⟨hlo, hhi⟩

/-- Memory.v `Mem.valid_pointer_inject_no_overflow`. -/
theorem valid_pointer_inject_no_overflow {f : Val.Meminj} {m₁ m₂ : Mem}
    {b b' : Block} {ofs : Ptrofs} {delta : Int}
    (hinj : inject f m₁ m₂)
    (hp : valid_pointer m₁ b (POfs.unsigned ofs) = true)
    (hf : f b = some (b', delta)) :
    0 ≤ POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ∧
      POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ≤
        POfs.max_unsigned :=
  weak_valid_pointer_inject_no_overflow hinj
    (valid_pointer_implies m₁ b (POfs.unsigned ofs) hp) hf

/-- Memory.v `Mem.valid_pointer_inject_val`: validity is transported through
    a value-level pointer injection. -/
theorem valid_pointer_inject_val {f : Val.Meminj} {m₁ m₂ : Mem}
    {b b' : Block} {ofs ofs' : Ptrofs}
    (hinj : inject f m₁ m₂)
    (hp : valid_pointer m₁ b (POfs.unsigned ofs) = true)
    (hv : Val.inject f (.Vptr b ofs) (.Vptr b' ofs')) :
    valid_pointer m₂ b' (POfs.unsigned ofs') = true := by
  cases hv with
  | inject_ptr _ _ _ _ delta hf heq =>
      subst ofs'
      rw [address_inject hinj
        ((valid_pointer_nonempty_perm m₁ b _).mp hp) hf]
      exact valid_pointer_inject hf hinj hp

/-- Memory.v `Mem.weak_valid_pointer_inject_val`: weak validity is transported
    through a value-level pointer injection. -/
theorem weak_valid_pointer_inject_val {f : Val.Meminj} {m₁ m₂ : Mem}
    {b b' : Block} {ofs ofs' : Ptrofs}
    (hinj : inject f m₁ m₂)
    (hp : weak_valid_pointer m₁ b (POfs.unsigned ofs) = true)
    (hv : Val.inject f (.Vptr b ofs) (.Vptr b' ofs')) :
    weak_valid_pointer m₂ b' (POfs.unsigned ofs') = true := by
  cases hv with
  | inject_ptr _ _ _ _ delta hf heq =>
      subst ofs'
      have hpPerm : perm m₁ b (POfs.unsigned ofs) .Cur .Nonempty ∨
          perm m₁ b (POfs.unsigned ofs - 1) .Cur .Nonempty := by
        rw [weak_valid_pointer_spec] at hp
        exact hp.imp
          ((valid_pointer_nonempty_perm m₁ b _).mp)
          ((valid_pointer_nonempty_perm m₁ b _).mp)
      rw [address_inject_gen hinj hpPerm hf]
      exact weak_valid_pointer_inject hf hinj hp

/-- Memory.v `Mem.address_inject_below`. -/
theorem address_inject_below {f : Val.Meminj} {m₁ m₂ : Mem}
    {chunk : MemoryChunk} {b₁ b₂ : Block} {ofs : Ptrofs} {delta : Int}
    (hinj : inject f m₁ m₂)
    (ha : valid_access m₁ chunk b₁ (POfs.unsigned ofs) .Nonempty)
    (hbound : POfs.unsigned ofs + size_chunk chunk ≤ I64.modulus)
    (hf : f b₁ = some (b₂, delta)) :
    POfs.unsigned (POfs.add ofs (POfs.repr delta)) + size_chunk chunk ≤ I64.modulus := by
  rw [address_inject hinj (ha.1 _ (by have := size_chunk_pos chunk; omega)) hf]
  let last := POfs.unsigned ofs + size_chunk chunk - 1
  let lastOfs := POfs.repr last
  have hlast : POfs.unsigned lastOfs = last := by
    unfold lastOfs POfs.repr POfs.unsigned
    apply I64.unsigned_repr
    · have hu : 0 ≤ I64.unsigned ofs := (I64.unsigned_range_2 ofs).1
      have := size_chunk_pos chunk
      unfold last POfs.unsigned
      omega
    · unfold last POfs.unsigned I64.max_unsigned I64.modulus at *
      omega
  have hp : perm m₁ b₁ (POfs.unsigned lastOfs) .Cur .Nonempty := by
    apply ha.1
    rw [hlast]
    dsimp [last]
    have := size_chunk_pos chunk
    omega
  have hmax := perm_cur_max m₁ b₁ _ .Nonempty hp
  obtain ⟨_, _, hu⟩ := hinj.mi_representable b₁ b₂ delta lastOfs hf (Or.inl hmax)
  rw [hlast] at hu
  unfold last POfs.max_unsigned I64.max_unsigned I64.modulus at *
  omega

theorem storev_mapped_inject {f : Val.Meminj} {chunk : MemoryChunk}
    {m₁ n₁ m₂ : Mem} {a₁ a₂ v₁ v₂ : Val}
    (hinj : inject f m₁ m₂) (hs₁ : storev chunk m₁ a₁ v₁ = some n₁)
    (ha : Val.inject f a₁ a₂) (hv : Val.inject f v₁ v₂) :
    ∃ n₂, storev chunk m₂ a₂ v₂ = some n₂ ∧ inject f n₁ n₂ := by
  cases ha with
  | inject_int i => simp [storev] at hs₁
  | inject_long i => simp [storev] at hs₁
  | inject_float x => simp [storev] at hs₁
  | inject_single x => simp [storev] at hs₁
  | val_inject_undef x => simp [storev] at hs₁
  | inject_ptr b₁ ofs₁ b₂ ofs₂ delta hf heq =>
    subst ofs₂
    change (if POfs.unsigned ofs₁ + size_chunk chunk ≤ I64.modulus
      then store chunk m₁ b₁ (POfs.unsigned ofs₁) v₁ else none) = some n₁ at hs₁
    have hsrc : POfs.unsigned ofs₁ + size_chunk chunk ≤ I64.modulus :=
      Classical.byContradiction fun hn => by
        rw [if_neg hn] at hs₁
        contradiction
    rw [if_pos hsrc] at hs₁
    have hva := store_valid_access_3 chunk m₁ b₁ (POfs.unsigned ofs₁) v₁ n₁ hs₁
    have htgt := address_inject_below hinj
      ⟨fun q hq => perm_implies m₁ b₁ q .Cur .Writable .Nonempty
        (hva.1 q hq) (.perm_any_N _), hva.2⟩ hsrc hf
    obtain ⟨n₂, hs₂, hi₂⟩ := store_mapped_inject hinj hs₁ hf hv
    refine ⟨n₂, ?_, hi₂⟩
    change (if POfs.unsigned (POfs.add ofs₁ (POfs.repr delta)) + size_chunk chunk ≤ I64.modulus
      then store chunk m₂ b₂ (POfs.unsigned (POfs.add ofs₁ (POfs.repr delta))) v₂
      else none) = some n₂
    rw [if_pos htgt, address_inject hinj
      (hva.1 _ (by have := size_chunk_pos chunk; omega)) hf]
    exact hs₂

private theorem inject_id_no_overlap (m : Mem) : meminj_no_overlap inject_id m := by
  intro b₁ b₁' d₁ b₂ b₂' d₂ q₁ q₂ hne hf₁ hf₂ _ _
  simp [inject_id] at hf₁ hf₂
  obtain ⟨rfl, rfl⟩ := hf₁
  obtain ⟨rfl, rfl⟩ := hf₂
  exact Or.inl hne

theorem store_within_extends {chunk : MemoryChunk} {m₁ m₂ n₁ : Mem}
    {b : Block} {ofs : Int} {v₁ v₂ : Val}
    (hext : «extends» m₁ m₂) (hs₁ : store chunk m₁ b ofs v₁ = some n₁)
    (hv : Val.lessdef v₁ v₂) :
    ∃ n₂, store chunk m₂ b ofs v₂ = some n₂ ∧ «extends» n₁ n₂ := by
  obtain ⟨n₂, hs₂, hmi⟩ := store_mapped_mem_inj hext.mext_inj hs₁
    (inject_id_no_overlap m₁) (show inject_id b = some (b, 0) by rfl)
    ((val_inject_id v₁ v₂).mpr hv)
  have hs₂' : store chunk m₂ b ofs v₂ = some n₂ := by simpa using hs₂
  refine ⟨n₂, hs₂', ?_⟩
  constructor
  · rw [nextblock_store chunk m₁ b ofs v₁ n₁ hs₁,
      nextblock_store chunk m₂ b ofs v₂ n₂ hs₂']
    exact hext.mext_next
  · exact hmi
  · intro b' q k p hp
    have hpold := perm_store_2 chunk m₂ b ofs v₂ n₂ hs₂' b' q k p hp
    rcases hext.mext_perm_inv b' q k p hpold with hp₁ | hn
    · exact Or.inl (perm_store_1 chunk m₁ b ofs v₁ n₁ hs₁ b' q k p hp₁)
    · exact Or.inr fun hpnew => hn
        (perm_store_2 chunk m₁ b ofs v₁ n₁ hs₁ b' q .Max .Nonempty hpnew)

theorem storev_extends {chunk : MemoryChunk} {m₁ m₂ n₁ : Mem}
    {a₁ a₂ v₁ v₂ : Val} (hext : «extends» m₁ m₂)
    (hs₁ : storev chunk m₁ a₁ v₁ = some n₁)
    (ha : Val.lessdef a₁ a₂) (hv : Val.lessdef v₁ v₂) :
    ∃ n₂, storev chunk m₂ a₂ v₂ = some n₂ ∧ «extends» n₁ n₂ := by
  cases a₁ with
  | Vptr b ofs =>
    cases ha with
    | lessdef_refl _ =>
      change (if POfs.unsigned ofs + size_chunk chunk ≤ I64.modulus
        then store chunk m₁ b (POfs.unsigned ofs) v₁ else none) = some n₁ at hs₁
      by_cases hc : POfs.unsigned ofs + size_chunk chunk ≤ I64.modulus
      · rw [if_pos hc] at hs₁
        obtain ⟨n₂, hs₂, he₂⟩ := store_within_extends hext hs₁ hv
        exact ⟨n₂, by change (if _ then _ else _) = _; rw [if_pos hc]; exact hs₂, he₂⟩
      · rw [if_neg hc] at hs₁
        contradiction
  | Vundef => simp [storev] at hs₁
  | Vint i => simp [storev] at hs₁
  | Vlong i => simp [storev] at hs₁
  | Vfloat x => simp [storev] at hs₁
  | Vsingle x => simp [storev] at hs₁

theorem load_extends {chunk : MemoryChunk} {m₁ m₂ : Mem}
    {b : Block} {ofs : Int} {v₁ : Val} (hext : «extends» m₁ m₂)
    (hload : load chunk m₁ b ofs = some v₁) :
    ∃ v₂, load chunk m₂ b ofs = some v₂ ∧ Val.lessdef v₁ v₂ := by
  have hva₁ := load_valid_access m₁ chunk b ofs v₁ hload
  have hva₂ := valid_access_extends hext hva₁
  let bytes₂ := getN (size_chunk_nat chunk) ofs (PMap.get b m₂.mem_contents)
  refine ⟨decode_val chunk bytes₂, ?_, ?_⟩
  · unfold load
    rw [if_pos hva₂]
  · rw [load_result chunk m₁ b ofs v₁ hload]
    apply (val_inject_id _ _).mp
    apply decode_val_inject
    simpa using getN_inject hext.mext_inj (show inject_id b = some (b, 0) by rfl)
      (size_chunk_nat chunk) ofs (fun q hq => hva₁.1 q (by rw [size_chunk_conv]; exact hq))

theorem loadv_extends {chunk : MemoryChunk} {m₁ m₂ : Mem}
    {a₁ a₂ v₁ : Val} (hext : «extends» m₁ m₂)
    (hload : loadv chunk m₁ a₁ = some v₁) (ha : Val.lessdef a₁ a₂) :
    ∃ v₂, loadv chunk m₂ a₂ = some v₂ ∧ Val.lessdef v₁ v₂ := by
  cases a₁ with
  | Vptr b ofs =>
    cases ha with
    | lessdef_refl _ =>
      change (if POfs.unsigned ofs + size_chunk chunk ≤ I64.modulus
        then load chunk m₁ b (POfs.unsigned ofs) else none) = some v₁ at hload
      change ∃ v₂, (if POfs.unsigned ofs + size_chunk chunk ≤ I64.modulus
        then load chunk m₂ b (POfs.unsigned ofs) else none) = some v₂ ∧ Val.lessdef v₁ v₂
      by_cases hc : POfs.unsigned ofs + size_chunk chunk ≤ I64.modulus
      · rw [if_pos hc] at hload ⊢
        exact load_extends hext hload
      · rw [if_neg hc] at hload
        contradiction
  | Vundef => simp [loadv] at hload
  | Vint i => simp [loadv] at hload
  | Vlong i => simp [loadv] at hload
  | Vfloat x => simp [loadv] at hload
  | Vsingle x => simp [loadv] at hload

theorem loadv_inject {f : Val.Meminj} {chunk : MemoryChunk} {m₁ m₂ : Mem}
    {a₁ a₂ v₁ : Val} (hinj : inject f m₁ m₂)
    (hload : loadv chunk m₁ a₁ = some v₁) (ha : Val.inject f a₁ a₂) :
    ∃ v₂, loadv chunk m₂ a₂ = some v₂ ∧ Val.inject f v₁ v₂ := by
  cases ha with
  | inject_int i => simp [loadv] at hload
  | inject_long i => simp [loadv] at hload
  | inject_float x => simp [loadv] at hload
  | inject_single x => simp [loadv] at hload
  | val_inject_undef x => simp [loadv] at hload
  | inject_ptr b₁ ofs₁ b₂ ofs₂ delta hf heq =>
    subst ofs₂
    change (if POfs.unsigned ofs₁ + size_chunk chunk ≤ I64.modulus
      then load chunk m₁ b₁ (POfs.unsigned ofs₁) else none) = some v₁ at hload
    have hsrc : POfs.unsigned ofs₁ + size_chunk chunk ≤ I64.modulus :=
      Classical.byContradiction fun hn => by
        rw [if_neg hn] at hload
        contradiction
    rw [if_pos hsrc] at hload
    have hva := load_valid_access m₁ chunk b₁ (POfs.unsigned ofs₁) v₁ hload
    have htgt := address_inject_below hinj
      ⟨fun q hq => perm_implies m₁ b₁ q .Cur .Readable .Nonempty
        (hva.1 q hq) (.perm_any_N _), hva.2⟩ hsrc hf
    obtain ⟨v₂, hload₂, hv₂⟩ := load_inject hinj hload hf
    refine ⟨v₂, ?_, hv₂⟩
    change (if POfs.unsigned (POfs.add ofs₁ (POfs.repr delta)) + size_chunk chunk ≤ I64.modulus
      then load chunk m₂ b₂ (POfs.unsigned (POfs.add ofs₁ (POfs.repr delta)))
      else none) = some v₂
    rw [if_pos htgt, address_inject hinj
      (hva.1 _ (by have := size_chunk_pos chunk; omega)) hf]
    exact hload₂

theorem loadbytes_unchanged_on_1 {P : Block → Int → Prop}
    {m m' : Mem} {b : Block} {ofs n : Int}
    (hu : unchanged_on P m m') (hvb : valid_block m b)
    (hp : ∀ i, ofs ≤ i → i < ofs + n → P b i) :
    loadbytes m' b ofs n = loadbytes m b ofs n := by
  unfold loadbytes
  by_cases hr : range_perm m b ofs (ofs + n) .Cur .Readable
  · have hr' : range_perm m' b ofs (ofs + n) .Cur .Readable := by
      intro i hi
      exact perm_unchanged_on hu (hp i hi.1 hi.2) (hr i hi)
    rw [if_pos hr, if_pos hr']
    congr 1
    apply getN_exten
    intro i hi
    by_cases hn : 0 ≤ n
    · apply hu.unchanged_on_contents b i
        (hp i hi.1 (by rw [Int.toNat_of_nonneg hn] at hi; exact hi.2))
      apply hr i
      rw [Int.toNat_of_nonneg hn] at hi
      exact hi
    · have : ¬ i < ofs + n.toNat := by
        have hz : n.toNat = 0 := Int.toNat_of_nonpos (by omega)
        rw [hz]
        omega
      exact absurd hi.2 this
  · have hr' : ¬ range_perm m' b ofs (ofs + n) .Cur .Readable := by
      intro h'
      apply hr
      intro i hi
      exact perm_unchanged_on_2 hu (hp i hi.1 hi.2) hvb (h' i hi)
    rw [if_neg hr, if_neg hr']

theorem loadbytes_unchanged_on {P : Block → Int → Prop}
    {m m' : Mem} {b : Block} {ofs n : Int} {bytes : List Memval}
    (hu : unchanged_on P m m') (hvb : valid_block m b)
    (hload : loadbytes m' b ofs n = some bytes)
    (hp : ∀ i, ofs ≤ i → i < ofs + n → P b i) :
    loadbytes m b ofs n = some bytes := by
  rw [← loadbytes_unchanged_on_1 hu hvb hp]
  exact hload

theorem load_unchanged_on_1 {P : Block → Int → Prop}
    {m m' : Mem} {chunk : MemoryChunk} {b : Block} {ofs : Int}
    (hu : unchanged_on P m m') (hvb : valid_block m b)
    (hp : ∀ i, ofs ≤ i → i < ofs + size_chunk chunk → P b i) :
    load chunk m' b ofs = load chunk m b ofs := by
  unfold load
  by_cases hva : valid_access m chunk b ofs .Readable
  · have hva' : valid_access m' chunk b ofs .Readable := by
      exact ⟨fun i hi => perm_unchanged_on hu (hp i hi.1 hi.2) (hva.1 i hi), hva.2⟩
    rw [if_pos hva, if_pos hva']
    congr 2
    apply getN_exten
    intro i hi
    apply hu.unchanged_on_contents b i
    · apply hp i hi.1
      rw [size_chunk_conv]
      exact hi.2
    · apply hva.1 i
      rw [size_chunk_conv]
      exact hi
  · have hva' : ¬ valid_access m' chunk b ofs .Readable := by
      intro h'
      apply hva
      refine ⟨?_, h'.2⟩
      intro i hi
      exact perm_unchanged_on_2 hu (hp i hi.1 hi.2) hvb (h'.1 i hi)
    rw [if_neg hva, if_neg hva']

theorem load_unchanged_on {P : Block → Int → Prop}
    {m m' : Mem} {chunk : MemoryChunk} {b : Block} {ofs : Int} {v : Val}
    (hu : unchanged_on P m m')
    (hp : ∀ i, ofs ≤ i → i < ofs + size_chunk chunk → P b i)
    (hload : load chunk m b ofs = some v) : load chunk m' b ofs = some v := by
  rw [load_unchanged_on_1 hu (perm_valid_block m b ofs .Cur .Readable
    ((load_valid_access m chunk b ofs v hload).1 ofs
      (by have := size_chunk_pos chunk; omega))) hp]
  exact hload

theorem storebytes_unchanged_on (P : Block → Int → Prop)
    {m m' : Mem} {b : Block} {ofs : Int} {bytes : List Memval}
    (hstore : storebytes m b ofs bytes = some m')
    (hout : ∀ i, ofs ≤ i → i < ofs + bytes.length → ¬ P b i) :
    unchanged_on P m m' := by
  constructor
  · rw [nextblock_storebytes m b ofs bytes m' hstore]
    exact Pos.le_refl _
  · intro b' q k p _ _
    constructor
    · exact perm_storebytes_1 m b ofs bytes m' hstore b' q k p
    · exact perm_storebytes_2 m b ofs bytes m' hstore b' q k p
  · intro b' q hp _
    rw [storebytes_mem_contents m b ofs bytes m' hstore, PMap.gsspec]
    by_cases hb : b' = b
    · simp only [if_pos hb]
      subst b'
      apply setN_outside
      by_cases hleft : q < ofs
      · exact Or.inl hleft
      · right
        exact Classical.byContradiction fun hright =>
          hout q (by omega) (by omega) hp
    · simp only [if_neg hb]

private theorem storebytes_mapped_mem_inj {f : Val.Meminj}
    {m₁ n₁ m₂ : Mem} {b₁ b₂ : Block} {ofs delta : Int}
    {bytes₁ bytes₂ : List Memval} (hi : mem_inj f m₁ m₂)
    (hs₁ : storebytes m₁ b₁ ofs bytes₁ = some n₁)
    (hno : meminj_no_overlap f m₁) (hf : f b₁ = some (b₂, delta))
    (hbytes : ListForall2 (memval_inject f) bytes₁ bytes₂) :
    ∃ n₂, storebytes m₂ b₂ (ofs + delta) bytes₂ = some n₂ ∧ mem_inj f n₁ n₂ := by
  have hr₁ := storebytes_range_perm m₁ b₁ ofs bytes₁ n₁ hs₁
  have hlen : bytes₁.length = bytes₂.length := ListForall2.length_eq hbytes
  have hr₂ : range_perm m₂ b₂ (ofs + delta) (ofs + delta + bytes₂.length) .Cur .Writable := by
    intro q hq
    have hp := hi.mi_perm b₁ b₂ delta (q - delta) .Cur .Writable hf
      (hr₁ (q - delta) (by rw [hlen]; omega))
    have : q - delta + delta = q := by omega
    rwa [this] at hp
  obtain ⟨n₂, hs₂⟩ := range_perm_storebytes m₂ b₂ (ofs + delta) bytes₂ hr₂
  refine ⟨n₂, hs₂, ?_⟩
  constructor
  · intro a₁ a₂ d q k p hfa hp
    exact perm_storebytes_1 m₂ b₂ (ofs + delta) bytes₂ n₂ hs₂ a₂ (q + d) k p
      (hi.mi_perm a₁ a₂ d q k p hfa
        (perm_storebytes_2 m₁ b₁ ofs bytes₁ n₁ hs₁ a₁ q k p hp))
  · intro a₁ a₂ d q sz p hfa hsz hr
    apply hi.mi_align a₁ a₂ d q sz p hfa hsz
    intro x hx
    exact perm_storebytes_2 m₁ b₁ ofs bytes₁ n₁ hs₁ a₁ x .Max p (hr x hx)
  · intro a₁ q a₂ d hfa hp
    have hpold := perm_storebytes_2 m₁ b₁ ofs bytes₁ n₁ hs₁
      a₁ q .Cur .Readable hp
    rw [storebytes_mem_contents m₁ b₁ ofs bytes₁ n₁ hs₁,
      storebytes_mem_contents m₂ b₂ (ofs + delta) bytes₂ n₂ hs₂,
      PMap.gsspec, PMap.gsspec]
    by_cases e₁ : a₁ = b₁
    · subst a₁
      have hm := hfa
      rw [hf] at hm
      cases hm
      simp only [if_true]
      exact setN_inject (fun x => perm m₁ b₁ x .Cur .Readable) delta f hbytes ofs _ _
        (fun x hx => hi.mi_memval b₁ x b₂ delta hf hx) q hpold
    · simp only [if_neg e₁]
      by_cases e₂ : a₂ = b₂
      · subst a₂
        simp only [if_true]
        rw [setN_outside]
        · exact hi.mi_memval a₁ q b₂ d hfa hpold
        · by_cases hleft : q + d < ofs + delta
          · exact Or.inl hleft
          · right
            exact Classical.byContradiction fun hright => by
              have hwrite : perm m₁ b₁ (q + d - delta) .Max .Nonempty := by
                apply perm_implies m₁ b₁ _ .Max .Writable .Nonempty
                · apply perm_cur_max
                  apply hr₁
                  rw [hlen]
                  omega
                · exact .perm_any_N _
              have hread : perm m₁ a₁ q .Max .Nonempty :=
                perm_implies m₁ a₁ q .Max .Readable .Nonempty
                  (perm_cur_max m₁ a₁ q .Readable hpold) (.perm_any_N _)
              rcases hno a₁ b₂ d b₁ b₂ delta q (q + d - delta)
                e₁ hfa hf hread hwrite with hb | ho
              · exact hb rfl
              · exact ho (by omega)
      · simp only [if_neg e₂]
        exact hi.mi_memval a₁ q a₂ d hfa hpold

theorem storebytes_mapped_inject {f : Val.Meminj}
    {m₁ n₁ m₂ : Mem} {b₁ b₂ : Block} {ofs delta : Int}
    {bytes₁ bytes₂ : List Memval} (hinj : inject f m₁ m₂)
    (hs₁ : storebytes m₁ b₁ ofs bytes₁ = some n₁)
    (hf : f b₁ = some (b₂, delta))
    (hbytes : ListForall2 (memval_inject f) bytes₁ bytes₂) :
    ∃ n₂, storebytes m₂ b₂ (ofs + delta) bytes₂ = some n₂ ∧ inject f n₁ n₂ := by
  obtain ⟨n₂, hs₂, hmi⟩ :=
    storebytes_mapped_mem_inj hinj.mi_inj hs₁ hinj.mi_no_overlap hf hbytes
  refine ⟨n₂, hs₂, ?_⟩
  constructor
  · exact hmi
  · intro b hnv
    apply hinj.mi_freeblocks b
    intro hv
    exact hnv (storebytes_valid_block_1 m₁ b₁ ofs bytes₁ n₁ hs₁ b hv)
  · intro b b' d hfb
    exact storebytes_valid_block_1 m₂ b₂ (ofs + delta) bytes₂ n₂ hs₂ b'
      (hinj.mi_mappedblocks b b' d hfb)
  · intro a₁ a₁' d₁ a₂ a₂' d₂ q₁ q₂ hne hf₁ hf₂ hp₁ hp₂
    exact hinj.mi_no_overlap a₁ a₁' d₁ a₂ a₂' d₂ q₁ q₂ hne hf₁ hf₂
      (perm_storebytes_2 m₁ b₁ ofs bytes₁ n₁ hs₁ _ _ _ _ hp₁)
      (perm_storebytes_2 m₁ b₁ ofs bytes₁ n₁ hs₁ _ _ _ _ hp₂)
  · intro b b' d o hfb hp
    apply hinj.mi_representable b b' d o hfb
    rcases hp with hp | hp
    · exact Or.inl (perm_storebytes_2 m₁ b₁ ofs bytes₁ n₁ hs₁ _ _ _ _ hp)
    · exact Or.inr (perm_storebytes_2 m₁ b₁ ofs bytes₁ n₁ hs₁ _ _ _ _ hp)
  · intro a₁ q a₂ d k p hfa hp
    rcases hinj.mi_perm_inv a₁ q a₂ d k p hfa
      (perm_storebytes_2 m₂ b₂ (ofs + delta) bytes₂ n₂ hs₂ _ _ _ _ hp) with hpold | hn
    · exact Or.inl (perm_storebytes_1 m₁ b₁ ofs bytes₁ n₁ hs₁ _ _ _ _ hpold)
    · exact Or.inr fun hpnew => hn
        (perm_storebytes_2 m₁ b₁ ofs bytes₁ n₁ hs₁ _ _ _ _ hpnew)

theorem storebytes_within_extends {m₁ m₂ n₁ : Mem} {b : Block} {ofs : Int}
    {bytes₁ bytes₂ : List Memval} (hext : «extends» m₁ m₂)
    (hs₁ : storebytes m₁ b ofs bytes₁ = some n₁)
    (hbytes : ListForall2 memval_lessdef bytes₁ bytes₂) :
    ∃ n₂, storebytes m₂ b ofs bytes₂ = some n₂ ∧ «extends» n₁ n₂ := by
  obtain ⟨n₂, hs₂, hmi⟩ := storebytes_mapped_mem_inj hext.mext_inj hs₁
    (inject_id_no_overlap m₁) (show inject_id b = some (b, 0) by rfl) hbytes
  have hs₂' : storebytes m₂ b ofs bytes₂ = some n₂ := by simpa using hs₂
  refine ⟨n₂, hs₂', ?_⟩
  constructor
  · rw [nextblock_storebytes m₁ b ofs bytes₁ n₁ hs₁,
      nextblock_storebytes m₂ b ofs bytes₂ n₂ hs₂']
    exact hext.mext_next
  · exact hmi
  · intro b' q k p hp
    have hpold := perm_storebytes_2 m₂ b ofs bytes₂ n₂ hs₂' b' q k p hp
    rcases hext.mext_perm_inv b' q k p hpold with hp₁ | hn
    · exact Or.inl (perm_storebytes_1 m₁ b ofs bytes₁ n₁ hs₁ b' q k p hp₁)
    · exact Or.inr fun hpnew => hn
        (perm_storebytes_2 m₁ b ofs bytes₁ n₁ hs₁ b' q .Max .Nonempty hpnew)

theorem loadbytes_extends {m₁ m₂ : Mem} {b : Block} {ofs len : Int}
    {bytes₁ : List Memval} (hext : «extends» m₁ m₂)
    (hload : loadbytes m₁ b ofs len = some bytes₁) :
    ∃ bytes₂, loadbytes m₂ b ofs len = some bytes₂ ∧
      ListForall2 memval_lessdef bytes₁ bytes₂ := by
  have hr₁ := loadbytes_range_perm m₁ b ofs len bytes₁ hload
  have hr₂ : range_perm m₂ b ofs (ofs + len) .Cur .Readable := by
    intro q hq
    simpa using hext.mext_inj.mi_perm b b 0 q .Cur .Readable (by rfl) (hr₁ q hq)
  let bytes₂ := getN len.toNat ofs (PMap.get b m₂.mem_contents)
  refine ⟨bytes₂, ?_, ?_⟩
  · unfold loadbytes
    rw [if_pos hr₂]
  · unfold loadbytes at hload
    rw [if_pos hr₁] at hload
    cases hload
    have hgi := getN_inject hext.mext_inj
      (show inject_id b = some (b, 0) by rfl) len.toNat ofs (by
        intro q hq
        by_cases hn : 0 ≤ len
        · rw [Int.toNat_of_nonneg hn] at hq
          exact hr₁ q hq
        · omega)
    simpa [bytes₂, memval_lessdef] using hgi

/-- Successful byte stores commute with memory extension.  CompCert names
    the underlying theorem `storebytes_within_extends`. -/
theorem storebytes_extends {m₁ m₂ n₁ : Mem} {b : Block} {ofs : Int}
    {bytes₁ bytes₂ : List Memval} (hext : «extends» m₁ m₂)
    (hs₁ : storebytes m₁ b ofs bytes₁ = some n₁)
    (hbytes : ListForall2 memval_lessdef bytes₁ bytes₂) :
    ∃ n₂, storebytes m₂ b ofs bytes₂ = some n₂ ∧ «extends» n₁ n₂ :=
  storebytes_within_extends hext hs₁ hbytes

private theorem storebytes_unmapped_mem_inj {f : Val.Meminj}
    {m₁ n₁ m₂ : Mem} {b : Block} {ofs : Int} {bytes : List Memval}
    (hi : mem_inj f m₁ m₂) (hs : storebytes m₁ b ofs bytes = some n₁)
    (hunmapped : f b = none) : mem_inj f n₁ m₂ := by
  constructor
  · intro b₁ b₂ d q k p hf hp
    exact hi.mi_perm b₁ b₂ d q k p hf
      (perm_storebytes_2 m₁ b ofs bytes n₁ hs b₁ q k p hp)
  · intro b₁ b₂ d q sz p hf hsz hr
    apply hi.mi_align b₁ b₂ d q sz p hf hsz
    intro x hx
    exact perm_storebytes_2 m₁ b ofs bytes n₁ hs b₁ x .Max p (hr x hx)
  · intro b₁ q b₂ d hf hp
    have hne : b₁ ≠ b := by
      intro e
      subst b₁
      rw [hunmapped] at hf
      contradiction
    rw [storebytes_mem_contents m₁ b ofs bytes n₁ hs, PMap.gso b₁ b _ _ hne]
    exact hi.mi_memval b₁ q b₂ d hf
      (perm_storebytes_2 m₁ b ofs bytes n₁ hs b₁ q .Cur .Readable hp)

theorem storebytes_unmapped_inject {f : Val.Meminj}
    {m₁ n₁ m₂ : Mem} {b : Block} {ofs : Int} {bytes : List Memval}
    (hinj : inject f m₁ m₂) (hs : storebytes m₁ b ofs bytes = some n₁)
    (hunmapped : f b = none) : inject f n₁ m₂ := by
  constructor
  · exact storebytes_unmapped_mem_inj hinj.mi_inj hs hunmapped
  · intro b' hnv
    apply hinj.mi_freeblocks b'
    intro hv
    exact hnv (storebytes_valid_block_1 m₁ b ofs bytes n₁ hs b' hv)
  · exact hinj.mi_mappedblocks
  · intro a₁ a₁' d₁ a₂ a₂' d₂ q₁ q₂ hne hf₁ hf₂ hp₁ hp₂
    exact hinj.mi_no_overlap a₁ a₁' d₁ a₂ a₂' d₂ q₁ q₂ hne hf₁ hf₂
      (perm_storebytes_2 m₁ b ofs bytes n₁ hs _ _ _ _ hp₁)
      (perm_storebytes_2 m₁ b ofs bytes n₁ hs _ _ _ _ hp₂)
  · intro a a' d o hfa hp
    apply hinj.mi_representable a a' d o hfa
    rcases hp with hp | hp
    · exact Or.inl (perm_storebytes_2 m₁ b ofs bytes n₁ hs _ _ _ _ hp)
    · exact Or.inr (perm_storebytes_2 m₁ b ofs bytes n₁ hs _ _ _ _ hp)
  · intro a q a' d k p hfa hp
    rcases hinj.mi_perm_inv a q a' d k p hfa hp with hpold | hn
    · exact Or.inl (perm_storebytes_1 m₁ b ofs bytes n₁ hs _ _ _ _ hpold)
    · exact Or.inr fun hpnew => hn
        (perm_storebytes_2 m₁ b ofs bytes n₁ hs _ _ _ _ hpnew)

private theorem storebytes_outside_mem_inj {f : Val.Meminj}
    {m₁ m₂ n₂ : Mem} {b : Block} {ofs : Int} {bytes : List Memval}
    (hi : mem_inj f m₁ m₂)
    (hout : ∀ b' delta q, f b' = some (b, delta) →
      perm m₁ b' q .Cur .Readable →
      ofs ≤ q + delta → q + delta < ofs + bytes.length → False)
    (hs : storebytes m₂ b ofs bytes = some n₂) : mem_inj f m₁ n₂ := by
  constructor
  · intro b₁ b₂ d q k p hf hp
    exact perm_storebytes_1 m₂ b ofs bytes n₂ hs b₂ (q + d) k p
      (hi.mi_perm b₁ b₂ d q k p hf hp)
  · exact hi.mi_align
  · intro b₁ q b₂ d hf hp
    rw [storebytes_mem_contents m₂ b ofs bytes n₂ hs, PMap.gsspec]
    by_cases hb : b₂ = b
    · simp only [if_pos hb]
      subst b₂
      rw [setN_outside]
      · exact hi.mi_memval b₁ q b d hf hp
      · by_cases hleft : q + d < ofs
        · exact Or.inl hleft
        · right
          exact Classical.byContradiction fun hright =>
            hout b₁ d q hf hp (by omega) (by omega)
    · simp only [if_neg hb]
      exact hi.mi_memval b₁ q b₂ d hf hp

theorem storebytes_outside_inject {f : Val.Meminj}
    {m₁ m₂ n₂ : Mem} {b : Block} {ofs : Int} {bytes : List Memval}
    (hinj : inject f m₁ m₂)
    (hs : storebytes m₂ b ofs bytes = some n₂)
    (hout : ∀ b' delta q, f b' = some (b, delta) →
      perm m₁ b' q .Cur .Readable →
      ofs ≤ q + delta → q + delta < ofs + bytes.length → False) :
    inject f m₁ n₂ := by
  constructor
  · exact storebytes_outside_mem_inj hinj.mi_inj hout hs
  · exact hinj.mi_freeblocks
  · intro a a' d hfa
    exact storebytes_valid_block_1 m₂ b ofs bytes n₂ hs a'
      (hinj.mi_mappedblocks a a' d hfa)
  · exact hinj.mi_no_overlap
  · exact hinj.mi_representable
  · intro a q a' d k p hfa hp
    exact hinj.mi_perm_inv a q a' d k p hfa
      (perm_storebytes_2 m₂ b ofs bytes n₂ hs a' (q + d) k p hp)

/-- Memory.v `Mem.storebytes_outside_extends`: a target-side byte store
    outside every readable source location preserves memory extension. -/
theorem storebytes_outside_extends {m₁ m₂ n₂ : Mem}
    {b : Block} {ofs : Int} {bytes : List Memval}
    (hext : «extends» m₁ m₂)
    (hs : storebytes m₂ b ofs bytes = some n₂)
    (hout : ∀ q, perm m₁ b q .Cur .Readable →
      ofs ≤ q → q < ofs + bytes.length → False) :
    «extends» m₁ n₂ := by
  constructor
  · rw [nextblock_storebytes m₂ b ofs bytes n₂ hs]
    exact hext.mext_next
  · apply storebytes_outside_mem_inj hext.mext_inj ?_ hs
    intro b' delta q hf hp hlo hhi
    simp [inject_id] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact hout q hp (by simpa using hlo) (by simpa using hhi)
  · intro b' q k p hp
    exact hext.mext_perm_inv b' q k p
      (perm_storebytes_2 m₂ b ofs bytes n₂ hs b' q k p hp)

theorem alloc_unchanged_on (P : Block → Int → Prop)
    {m m' : Mem} {lo hi : Int} {b : Block} (ha : alloc m lo hi = (m', b)) :
    unchanged_on P m m' := by
  constructor
  · rw [nextblock_alloc m lo hi m' b ha]
    exact Pos.le_succ _
  · intro b' q k p _ hv
    constructor
    · exact perm_alloc_1 m lo hi m' b ha b' q k p
    · intro hp
      exact perm_alloc_4 m lo hi m' b ha b' q k p hp
        (valid_not_valid_diff m b' b hv (fresh_block_alloc m lo hi m' b ha))
  · intro b' q _ hread
    rw [alloc_contents m lo hi m' b ha, PMap.gsspec]
    have hv := perm_valid_block m b' q .Cur .Readable hread
    have hne : b' ≠ m.nextblock := Pos.lt_ne hv
    simp only [if_neg hne]

theorem alloc_right_mem_inj {f : Val.Meminj} {m₁ m₂ m₂' : Mem}
    {lo hi : Int} {b₂ : Block} (hmi : mem_inj f m₁ m₂)
    (ha : alloc m₂ lo hi = (m₂', b₂)) : mem_inj f m₁ m₂' := by
  constructor
  · intro b₁ b' d q k p hf hp
    exact perm_alloc_1 m₂ lo hi m₂' b₂ ha b' (q + d) k p
      (hmi.mi_perm b₁ b' d q k p hf hp)
  · exact hmi.mi_align
  · intro b₁ q b' d hf hp
    have hp' := hmi.mi_perm b₁ b' d q .Cur .Readable hf hp
    have hv := perm_valid_block m₂ b' (q + d) .Cur .Readable hp'
    rw [alloc_contents m₂ lo hi m₂' b₂ ha, PMap.gsspec]
    have hne : b' ≠ m₂.nextblock := Pos.lt_ne hv
    simp only [if_neg hne]
    exact hmi.mi_memval b₁ q b' d hf hp

/-- Memory.v `Mem.alloc_right_inject`: allocating only in the target memory
    preserves a complete injection. -/
theorem alloc_right_inject {f : Val.Meminj} {m₁ m₂ m₂' : Mem}
    {lo hi : Int} {b₂ : Block} (hinj : inject f m₁ m₂)
    (ha : alloc m₂ lo hi = (m₂', b₂)) : inject f m₁ m₂' := by
  constructor
  · exact alloc_right_mem_inj hinj.mi_inj ha
  · exact hinj.mi_freeblocks
  · intro b b' d hf
    exact valid_block_alloc m₂ lo hi m₂' b₂ ha b'
      (hinj.mi_mappedblocks b b' d hf)
  · exact hinj.mi_no_overlap
  · exact hinj.mi_representable
  · intro b q b' d k p hf hp
    have hne : b' ≠ b₂ := by
      intro e
      subst b'
      exact fresh_block_alloc m₂ lo hi m₂' b₂ ha
        (hinj.mi_mappedblocks b b₂ d hf)
    exact hinj.mi_perm_inv b q b' d k p hf
      (perm_alloc_4 m₂ lo hi m₂' b₂ ha b' (q + d) k p hp hne)

/-- Memory.v `Mem.inj_offset_aligned`. -/
def inj_offset_aligned (delta size : Int) : Prop :=
  min_safe_alignment size ∣ delta

theorem alloc_left_unmapped_mem_inj {f : Val.Meminj} {m₁ m₁' m₂ : Mem}
    {lo hi : Int} {b₁ : Block} (hmi : mem_inj f m₁ m₂)
    (ha : alloc m₁ lo hi = (m₁', b₁)) (hunmapped : f b₁ = none) :
    mem_inj f m₁' m₂ := by
  constructor
  · intro a₁ a₂ d q k p hf hp
    by_cases e : a₁ = b₁
    · subst a₁
      rw [hunmapped] at hf
      contradiction
    · exact hmi.mi_perm a₁ a₂ d q k p hf
        (perm_alloc_4 m₁ lo hi m₁' b₁ ha a₁ q k p hp e)
  · intro a₁ a₂ d q sz p hf hsz hr
    by_cases e : a₁ = b₁
    · subst a₁
      rw [hunmapped] at hf
      contradiction
    · apply hmi.mi_align a₁ a₂ d q sz p hf hsz
      intro x hx
      exact perm_alloc_4 m₁ lo hi m₁' b₁ ha a₁ x .Max p (hr x hx) e
  · intro a₁ q a₂ d hf hp
    rw [alloc_contents m₁ lo hi m₁' b₁ ha, PMap.gsspec]
    by_cases e : a₁ = m₁.nextblock
    · simp only [if_pos e]
      exact .undef _
    · simp only [if_neg e]
      have enew : a₁ ≠ b₁ := by
        rw [alloc_result m₁ lo hi m₁' b₁ ha]
        exact e
      exact hmi.mi_memval a₁ q a₂ d hf
        (perm_alloc_4 m₁ lo hi m₁' b₁ ha a₁ q .Cur .Readable hp enew)

/-- Memory.v `Mem.alloc_left_mapped_inj`: low-level injection preservation
    when a fresh source block is immediately mapped into an existing target
    block. -/
private theorem alloc_left_mapped_mem_inj {f : Val.Meminj}
    {m₁ m₁' m₂ : Mem} {lo hi : Int} {b₁ b₂ : Block} {delta : Int}
    (hmi : mem_inj f m₁ m₂) (ha : alloc m₁ lo hi = (m₁', b₁))
    (halign : inj_offset_aligned delta (hi - lo))
    (hperm : ∀ ofs k p, lo ≤ ofs → ofs < hi →
      perm m₂ b₂ (ofs + delta) k p)
    (hfresh : f b₁ = some (b₂, delta)) : mem_inj f m₁' m₂ := by
  constructor
  · intro b b' d q k p hf hp
    by_cases e : b = b₁
    · subst b
      have hpair : (b₂, delta) = (b', d) :=
        Option.some.inj (hfresh.symm.trans hf)
      have hb : b₂ = b' := congrArg Prod.fst hpair
      have hd : delta = d := congrArg Prod.snd hpair
      subst b'
      subst d
      have hr := perm_alloc_3 m₁ lo hi m₁' b₁ ha q k p hp
      exact hperm q k p hr.1 hr.2
    · exact hmi.mi_perm b b' d q k p hf
        (perm_alloc_4 m₁ lo hi m₁' b₁ ha b q k p hp e)
  · intro b b' d q sz p hf hsz hr
    by_cases e : b = b₁
    · subst b
      have hpair : (b₂, delta) = (b', d) :=
        Option.some.inj (hfresh.symm.trans hf)
      have hd : delta = d := congrArg Prod.snd hpair
      subst d
      have hq := perm_alloc_3 m₁ lo hi m₁' b₁ ha q .Max p
        (hr q (by omega))
      have hlast := perm_alloc_3 m₁ lo hi m₁' b₁ ha
        (q + sz - 1) .Max p (hr (q + sz - 1) (by omega))
      have hszle : sz ≤ hi - lo := by omega
      exact Int.dvd_trans (min_safe_alignment_mono sz (hi - lo) hszle) halign
    · apply hmi.mi_align b b' d q sz p hf hsz
      intro x hx
      exact perm_alloc_4 m₁ lo hi m₁' b₁ ha b x .Max p (hr x hx) e
  · intro b q b' d hf hp
    rw [alloc_contents m₁ lo hi m₁' b₁ ha, PMap.gsspec]
    by_cases e : b = m₁.nextblock
    · simp only [if_pos e]
      exact .undef _
    · simp only [if_neg e]
      exact hmi.mi_memval b q b' d hf
        (perm_alloc_4 m₁ lo hi m₁' b₁ ha b q .Cur .Readable hp
          (by rw [alloc_result m₁ lo hi m₁' b₁ ha]; exact e))

private theorem alloc_left_mapped_zero_mem_inj {f : Val.Meminj}
    {m₁ m₁' m₂ : Mem} {lo hi : Int} {b₁ b₂ : Block}
    (hmi : mem_inj f m₁ m₂) (ha : alloc m₁ lo hi = (m₁', b₁))
    (hperm : ∀ ofs k p, lo ≤ ofs → ofs < hi → perm m₂ b₂ ofs k p)
    (hfresh : f b₁ = some (b₂, 0)) : mem_inj f m₁' m₂ := by
  constructor
  · intro b b' d q k p hf hp
    by_cases e : b = b₁
    · subst b
      have heq : b' = b₂ ∧ d = 0 := by
        have h : (b₂, 0) = (b', d) := by simpa [hfresh] using hf
        exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
      obtain ⟨rfl, rfl⟩ := heq
      have hr := perm_alloc_3 m₁ lo hi m₁' b₁ ha q k p hp
      simpa using hperm q k p hr.1 hr.2
    · exact hmi.mi_perm b b' d q k p hf
        (perm_alloc_4 m₁ lo hi m₁' b₁ ha b q k p hp e)
  · intro b b' d q sz p hf hsz hr
    by_cases e : b = b₁
    · subst b
      have heq : b' = b₂ ∧ d = 0 := by
        have h : (b₂, 0) = (b', d) := by simpa [hfresh] using hf
        exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
      obtain ⟨rfl, rfl⟩ := heq
      simp
    · apply hmi.mi_align b b' d q sz p hf hsz
      intro x hx
      exact perm_alloc_4 m₁ lo hi m₁' b₁ ha b x .Max p (hr x hx) e
  · intro b q b' d hf hp
    rw [alloc_contents m₁ lo hi m₁' b₁ ha, PMap.gsspec]
    by_cases e : b = m₁.nextblock
    · simp only [if_pos e]
      exact .undef _
    · simp only [if_neg e]
      exact hmi.mi_memval b q b' d hf
        (perm_alloc_4 m₁ lo hi m₁' b₁ ha b q .Cur .Readable hp
          (by rw [alloc_result m₁ lo hi m₁' b₁ ha]; exact e))

theorem alloc_extends {m₁ m₂ m₁' : Mem} {lo₁ hi₁ lo₂ hi₂ : Int} {b : Block}
    (hext : «extends» m₁ m₂) (ha₁ : alloc m₁ lo₁ hi₁ = (m₁', b))
    (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) :
    ∃ m₂', alloc m₂ lo₂ hi₂ = (m₂', b) ∧ «extends» m₁' m₂' := by
  cases ha₂ : alloc m₂ lo₂ hi₂ with
  | mk m₂' b₂ =>
    have hb : b₂ = b := by
      rw [alloc_result m₂ lo₂ hi₂ m₂' b₂ ha₂,
        alloc_result m₁ lo₁ hi₁ m₁' b ha₁]
      exact hext.mext_next.symm
    subst b₂
    refine ⟨m₂', rfl, ?_⟩
    constructor
    · rw [nextblock_alloc m₁ lo₁ hi₁ m₁' b ha₁,
        nextblock_alloc m₂ lo₂ hi₂ m₂' b ha₂, hext.mext_next]
    · constructor
      · intro a₁ a₂ d q k p hf hp
        simp [inject_id] at hf
        obtain ⟨rfl, rfl⟩ := hf
        by_cases e : a₁ = b
        · subst a₁
          have hr := perm_alloc_3 m₁ lo₁ hi₁ m₁' b ha₁ q k p hp
          simpa using perm_implies m₂' b q k .Freeable p
            (perm_alloc_2 m₂ lo₂ hi₂ m₂' b ha₂ q k ⟨by omega, by omega⟩)
            (.perm_F_any _)
        · have hpold := perm_alloc_4 m₁ lo₁ hi₁ m₁' b ha₁ a₁ q k p hp e
          have hpnew := perm_alloc_1 m₂ lo₂ hi₂ m₂' b ha₂ a₁ q k p
            (perm_extends hext hpold)
          simpa using hpnew
      · intro a₁ a₂ d q sz p hf _ _
        simp [inject_id] at hf
        obtain ⟨rfl, rfl⟩ := hf
        exact ⟨0, by simp⟩
      · intro a₁ q a₂ d hf hp
        simp [inject_id] at hf
        obtain ⟨rfl, rfl⟩ := hf
        rw [alloc_contents m₁ lo₁ hi₁ m₁' b ha₁,
          alloc_contents m₂ lo₂ hi₂ m₂' b ha₂,
          PMap.gsspec, PMap.gsspec]
        by_cases e : a₁ = m₁.nextblock
        · have e₂ : a₁ = m₂.nextblock := by rwa [← hext.mext_next]
          simp only [if_pos e, if_pos e₂]
          exact memval_lessdef_refl _
        · have e₂ : a₁ ≠ m₂.nextblock := by rwa [← hext.mext_next]
          simp only [if_neg e, if_neg e₂]
          exact hext.mext_inj.mi_memval a₁ q a₁ 0 (by rfl)
            (perm_alloc_4 m₁ lo₁ hi₁ m₁' b ha₁ a₁ q .Cur .Readable hp
              (by rw [alloc_result m₁ lo₁ hi₁ m₁' b ha₁]; exact e))
    · intro a q k p hp
      by_cases e : a = b
      · subst a
        have ht := perm_alloc_3 m₂ lo₂ hi₂ m₂' b ha₂ q k p hp
        by_cases hs : lo₁ ≤ q ∧ q < hi₁
        · exact Or.inl (perm_implies m₁' b q k .Freeable p
            (perm_alloc_2 m₁ lo₁ hi₁ m₁' b ha₁ q k hs) (.perm_F_any _))
        · right
          intro hnon
          exact hs (perm_alloc_3 m₁ lo₁ hi₁ m₁' b ha₁ q .Max .Nonempty hnon)
      · have hpold := perm_alloc_4 m₂ lo₂ hi₂ m₂' b ha₂ a q k p hp e
        rcases hext.mext_perm_inv a q k p hpold with hp₁ | hn
        · exact Or.inl (perm_alloc_1 m₁ lo₁ hi₁ m₁' b ha₁ a q k p hp₁)
        · exact Or.inr fun hpnew => hn
            (perm_alloc_4 m₁ lo₁ hi₁ m₁' b ha₁ a q .Max .Nonempty hpnew e)

/-- `Memory.Mem.alloc_left_unmapped_inject`: a fresh source allocation can be
    hidden by extending the injection with an unmapped entry. -/
theorem alloc_left_unmapped_inject {f : Val.Meminj} {m₁ m₁' m₂ : Mem}
    {lo hi : Int} {b₁ : Block} (hinj : inject f m₁ m₂)
    (ha : alloc m₁ lo hi = (m₁', b₁)) :
    ∃ f', inject f' m₁' m₂ ∧ inject_incr f f' ∧ f' b₁ = none ∧
      ∀ b, b ≠ b₁ → f' b = f b := by
  let f' : Val.Meminj := fun b => if b = b₁ then none else f b
  have hbnone : f b₁ = none :=
    hinj.mi_freeblocks b₁ (fresh_block_alloc m₁ lo hi m₁' b₁ ha)
  have hincr : inject_incr f f' := by
    intro b b' d hf
    have hne : b ≠ b₁ := by
      intro e
      subst b
      rw [hbnone] at hf
      contradiction
    simp [f', hne, hf]
  have hmi0 : mem_inj f' m₁ m₂ := by
    constructor
    · intro b b' d q k p hf hp
      by_cases e : b = b₁
      · subst b
        simp [f'] at hf
      · exact hinj.mi_inj.mi_perm b b' d q k p (by simpa [f', e] using hf) hp
    · intro b b' d q sz p hf hsz hr
      by_cases e : b = b₁
      · subst b
        simp [f'] at hf
      · exact hinj.mi_inj.mi_align b b' d q sz p (by simpa [f', e] using hf) hsz hr
    · intro b q b' d hf hp
      by_cases e : b = b₁
      · subst b
        simp [f'] at hf
      · apply memval_inject_incr f f' _ _
        · exact hinj.mi_inj.mi_memval b q b' d (by simpa [f', e] using hf) hp
        · exact hincr
  have hmi := alloc_left_unmapped_mem_inj hmi0 ha (by simp [f'])
  refine ⟨f', ?_, hincr, by simp [f'], ?_⟩
  · constructor
    · exact hmi
    · intro b hnv
      by_cases e : b = b₁
      · simp [f', e]
      · have hnold : ¬ valid_block m₁ b := by
          intro hv
          exact hnv (valid_block_alloc m₁ lo hi m₁' b₁ ha b hv)
        simpa [f', e] using hinj.mi_freeblocks b hnold
    · intro b b' d hf
      by_cases e : b = b₁
      · subst b
        simp [f'] at hf
      · exact hinj.mi_mappedblocks b b' d (by simpa [f', e] using hf)
    · intro a₁ a₁' d₁ a₂ a₂' d₂ q₁ q₂ hne hf₁ hf₂ hp₁ hp₂
      have e₁ : a₁ ≠ b₁ := by
        intro e
        subst a₁
        simp [f'] at hf₁
      have e₂ : a₂ ≠ b₁ := by
        intro e
        subst a₂
        simp [f'] at hf₂
      exact hinj.mi_no_overlap a₁ a₁' d₁ a₂ a₂' d₂ q₁ q₂ hne
        (by simpa [f', e₁] using hf₁) (by simpa [f', e₂] using hf₂)
        (perm_alloc_4 m₁ lo hi m₁' b₁ ha a₁ q₁ .Max .Nonempty hp₁ e₁)
        (perm_alloc_4 m₁ lo hi m₁' b₁ ha a₂ q₂ .Max .Nonempty hp₂ e₂)
    · intro b b' d ofs hf hp
      have e : b ≠ b₁ := by
        intro e
        subst b
        simp [f'] at hf
      apply hinj.mi_representable b b' d ofs (by simpa [f', e] using hf)
      rcases hp with hp | hp
      · exact Or.inl (perm_alloc_4 m₁ lo hi m₁' b₁ ha b _ .Max .Nonempty hp e)
      · exact Or.inr (perm_alloc_4 m₁ lo hi m₁' b₁ ha b _ .Max .Nonempty hp e)
    · intro b q b' d k p hf hp
      have e : b ≠ b₁ := by
        intro e
        subst b
        simp [f'] at hf
      rcases hinj.mi_perm_inv b q b' d k p (by simpa [f', e] using hf) hp with hpold | hn
      · exact Or.inl (perm_alloc_1 m₁ lo hi m₁' b₁ ha b q k p hpold)
      · exact Or.inr fun hpnew => hn
          (perm_alloc_4 m₁ lo hi m₁' b₁ ha b q .Max .Nonempty hpnew e)
  · intro b hne
    simp [f', hne]

/-- Memory.v `Mem.alloc_left_mapped_inject`: extend an injection by mapping a
    fresh source allocation into a suitably prepared region of an existing
    target block. -/
theorem alloc_left_mapped_inject {f : Val.Meminj} {m₁ m₁' m₂ : Mem}
    {lo hi : Int} {b₁ b₂ : Block} {delta : Int}
    (hinj : inject f m₁ m₂) (ha : alloc m₁ lo hi = (m₁', b₁))
    (hb₂ : valid_block m₂ b₂)
    (hdelta : 0 ≤ delta ∧ delta ≤ POfs.max_unsigned)
    (htarget : ∀ ofs k p, perm m₂ b₂ ofs k p →
      delta = 0 ∨ (0 ≤ ofs ∧ ofs < POfs.max_unsigned))
    (hperm : ∀ ofs k p, lo ≤ ofs → ofs < hi →
      perm m₂ b₂ (ofs + delta) k p)
    (halign : inj_offset_aligned delta (hi - lo))
    (hno : ∀ b delta' ofs k p, f b = some (b₂, delta') →
      perm m₁ b ofs k p → lo + delta ≤ ofs + delta' →
      ofs + delta' < hi + delta → False) :
    ∃ f', inject f' m₁' m₂ ∧ inject_incr f f' ∧
      f' b₁ = some (b₂, delta) ∧ ∀ b, b ≠ b₁ → f' b = f b := by
  let f' : Val.Meminj := fun b =>
    if b = b₁ then some (b₂, delta) else f b
  have hbnone : f b₁ = none :=
    hinj.mi_freeblocks b₁ (fresh_block_alloc m₁ lo hi m₁' b₁ ha)
  have hincr : inject_incr f f' := by
    intro b b' d hf
    have hne : b ≠ b₁ := by
      intro e
      subst b
      rw [hbnone] at hf
      contradiction
    simp [f', hne, hf]
  have hmi0 : mem_inj f' m₁ m₂ := by
    constructor
    · intro b b' d q k p hf hp
      have hne : b ≠ b₁ := by
        intro e
        subst b
        exact (fresh_block_alloc m₁ lo hi m₁' b₁ ha)
          (perm_valid_block m₁ b₁ q k p hp)
      exact hinj.mi_inj.mi_perm b b' d q k p
        (by simpa [f', hne] using hf) hp
    · intro b b' d q sz p hf hsz hr
      have hne : b ≠ b₁ := by
        intro e
        subst b
        exact (fresh_block_alloc m₁ lo hi m₁' b₁ ha)
          (perm_valid_block m₁ b₁ q .Max p (hr q (by omega)))
      exact hinj.mi_inj.mi_align b b' d q sz p
        (by simpa [f', hne] using hf) hsz hr
    · intro b q b' d hf hp
      have hne : b ≠ b₁ := by
        intro e
        subst b
        exact (fresh_block_alloc m₁ lo hi m₁' b₁ ha)
          (perm_valid_block m₁ b₁ q .Cur .Readable hp)
      exact memval_inject_incr f f' _ _
        (hinj.mi_inj.mi_memval b q b' d (by simpa [f', hne] using hf) hp)
        hincr
  have hmif : mem_inj f' m₁' m₂ :=
    alloc_left_mapped_mem_inj hmi0 ha halign hperm (by simp [f'])
  refine ⟨f', ?_, hincr, by simp [f'], ?_⟩
  · constructor
    · exact hmif
    · intro b hnv
      by_cases e : b = b₁
      · subst b
        exact absurd (valid_new_block m₁ lo hi m₁' b₁ ha) hnv
      · have hnold : ¬ valid_block m₁ b := by
          intro hv
          exact hnv (valid_block_alloc m₁ lo hi m₁' b₁ ha b hv)
        simpa [f', e] using hinj.mi_freeblocks b hnold
    · intro b b' d hf
      by_cases e : b = b₁
      · subst b
        have hpair : (b₂, delta) = (b', d) := by simpa [f'] using hf
        have heq : b' = b₂ := (congrArg Prod.fst hpair).symm
        subst b'
        exact hb₂
      · exact hinj.mi_mappedblocks b b' d (by simpa [f', e] using hf)
    · intro a₁ a₁' d₁ a₂ a₂' d₂ q₁ q₂ hne hf₁ hf₂ hp₁ hp₂
      by_cases e₁ : a₁ = b₁
      · by_cases e₂ : a₂ = b₁
        · exact absurd (e₁.trans e₂.symm) hne
        · subst a₁
          have hpRange := perm_alloc_3 m₁ lo hi m₁' b₁ ha q₁
            .Max .Nonempty hp₁
          have hpair : (b₂, delta) = (a₁', d₁) := by
            simpa [f'] using hf₁
          have ha' : a₁' = b₂ := (congrArg Prod.fst hpair).symm
          have hd : d₁ = delta := (congrArg Prod.snd hpair).symm
          subst a₁'
          subst d₁
          have hf₂old : f a₂ = some (a₂', d₂) := by
            simpa [f', e₂] using hf₂
          by_cases ht : b₂ = a₂'
          · subst a₂'
            right
            intro hoff
            exact hno a₂ d₂ q₂ .Max .Nonempty hf₂old
              (perm_alloc_4 m₁ lo hi m₁' b₁ ha a₂ q₂
                .Max .Nonempty hp₂ e₂) (by omega) (by omega)
          · exact Or.inl ht
      · by_cases e₂ : a₂ = b₁
        · subst a₂
          have hpRange := perm_alloc_3 m₁ lo hi m₁' b₁ ha q₂
            .Max .Nonempty hp₂
          have hpair : (b₂, delta) = (a₂', d₂) := by
            simpa [f'] using hf₂
          have ha' : a₂' = b₂ := (congrArg Prod.fst hpair).symm
          have hd : d₂ = delta := (congrArg Prod.snd hpair).symm
          subst a₂'
          subst d₂
          have hf₁old : f a₁ = some (a₁', d₁) := by
            simpa [f', e₁] using hf₁
          by_cases ht : a₁' = b₂
          · subst a₁'
            right
            intro hoff
            exact hno a₁ d₁ q₁ .Max .Nonempty hf₁old
              (perm_alloc_4 m₁ lo hi m₁' b₁ ha a₁ q₁
                .Max .Nonempty hp₁ e₁) (by omega) (by omega)
          · exact Or.inl ht
        · exact hinj.mi_no_overlap a₁ a₁' d₁ a₂ a₂' d₂ q₁ q₂ hne
            (by simpa [f', e₁] using hf₁) (by simpa [f', e₂] using hf₂)
            (perm_alloc_4 m₁ lo hi m₁' b₁ ha a₁ q₁ .Max .Nonempty hp₁ e₁)
            (perm_alloc_4 m₁ lo hi m₁' b₁ ha a₂ q₂ .Max .Nonempty hp₂ e₂)
    · intro b b' d ofs hf hp
      by_cases e : b = b₁
      · subst b
        have hpair : (b₂, delta) = (b', d) := by simpa [f'] using hf
        have hb' : b' = b₂ := (congrArg Prod.fst hpair).symm
        have hd : d = delta := (congrArg Prod.snd hpair).symm
        subst b'
        subst d
        rcases hp with hp | hp
        · have hr := perm_alloc_3 m₁ lo hi m₁' b₁ ha _ .Max .Nonempty hp
          have ht := htarget _ .Max .Nonempty (hperm _ .Max .Nonempty hr.1 hr.2)
          have hu : 0 ≤ POfs.unsigned ofs ∧
              POfs.unsigned ofs ≤ POfs.max_unsigned :=
            I64.unsigned_range_2 ofs
          rcases ht with rfl | ht <;> omega
        · have hr := perm_alloc_3 m₁ lo hi m₁' b₁ ha _ .Max .Nonempty hp
          have ht := htarget _ .Max .Nonempty (hperm _ .Max .Nonempty hr.1 hr.2)
          have hu : 0 ≤ POfs.unsigned ofs ∧
              POfs.unsigned ofs ≤ POfs.max_unsigned :=
            I64.unsigned_range_2 ofs
          rcases ht with rfl | ht <;> omega
      · apply hinj.mi_representable b b' d ofs (by simpa [f', e] using hf)
        rcases hp with hp | hp
        · exact Or.inl (perm_alloc_4 m₁ lo hi m₁' b₁ ha b _ .Max .Nonempty hp e)
        · exact Or.inr (perm_alloc_4 m₁ lo hi m₁' b₁ ha b _ .Max .Nonempty hp e)
    · intro b q b' d k p hf hp
      by_cases e : b = b₁
      · subst b
        by_cases hr : lo ≤ q ∧ q < hi
        · exact Or.inl (perm_implies m₁' b₁ q k .Freeable p
            (perm_alloc_2 m₁ lo hi m₁' b₁ ha q k hr) (.perm_F_any _))
        · exact Or.inr fun hpnew => hr
            (perm_alloc_3 m₁ lo hi m₁' b₁ ha q .Max .Nonempty hpnew)
      · rcases hinj.mi_perm_inv b q b' d k p (by simpa [f', e] using hf) hp with
          hpold | hn
        · exact Or.inl (perm_alloc_1 m₁ lo hi m₁' b₁ ha b q k p hpold)
        · exact Or.inr fun hpnew => hn
            (perm_alloc_4 m₁ lo hi m₁' b₁ ha b q .Max .Nonempty hpnew e)
  · intro b hne
    simp [f', hne]

/-- `Memory.Mem.alloc_parallel_inject`: allocate related blocks in parallel,
    mapping the fresh source block to the fresh target block at offset zero. -/
theorem alloc_parallel_inject {f : Val.Meminj} {m₁ m₂ m₁' : Mem}
    {lo₁ hi₁ lo₂ hi₂ : Int} {b₁ : Block} (hinj : inject f m₁ m₂)
    (ha₁ : alloc m₁ lo₁ hi₁ = (m₁', b₁)) (hlo : lo₂ ≤ lo₁)
    (hhi : hi₁ ≤ hi₂) :
    ∃ f' m₂' b₂, alloc m₂ lo₂ hi₂ = (m₂', b₂) ∧
      inject f' m₁' m₂' ∧ inject_incr f f' ∧
      f' b₁ = some (b₂, 0) ∧ ∀ b, b ≠ b₁ → f' b = f b := by
  cases ha₂ : alloc m₂ lo₂ hi₂ with
  | mk m₂' b₂ =>
    let f' : Val.Meminj := fun b => if b = b₁ then some (b₂, 0) else f b
    have hbnone : f b₁ = none :=
      hinj.mi_freeblocks b₁ (fresh_block_alloc m₁ lo₁ hi₁ m₁' b₁ ha₁)
    have hincr : inject_incr f f' := by
      intro b b' d hf
      have hne : b ≠ b₁ := by
        intro e
        subst b
        rw [hbnone] at hf
        contradiction
      simp [f', hne, hf]
    have hmi0 : mem_inj f' m₁ m₂ := by
      constructor
      · intro b b' d q k p hf hp
        have hne : b ≠ b₁ := by
          intro e
          subst b
          exact (fresh_block_alloc m₁ lo₁ hi₁ m₁' b₁ ha₁)
            (perm_valid_block m₁ b₁ q k p hp)
        exact hinj.mi_inj.mi_perm b b' d q k p (by simpa [f', hne] using hf) hp
      · intro b b' d q sz p hf hsz hr
        have hne : b ≠ b₁ := by
          intro e
          subst b
          exact (fresh_block_alloc m₁ lo₁ hi₁ m₁' b₁ ha₁)
            (perm_valid_block m₁ b₁ q .Max p (hr q (by omega)))
        exact hinj.mi_inj.mi_align b b' d q sz p (by simpa [f', hne] using hf) hsz hr
      · intro b q b' d hf hp
        have hne : b ≠ b₁ := by
          intro e
          subst b
          exact (fresh_block_alloc m₁ lo₁ hi₁ m₁' b₁ ha₁)
            (perm_valid_block m₁ b₁ q .Cur .Readable hp)
        exact memval_inject_incr f f' _ _
          (hinj.mi_inj.mi_memval b q b' d (by simpa [f', hne] using hf) hp) hincr
    have hmir := alloc_right_mem_inj hmi0 ha₂
    have hmif : mem_inj f' m₁' m₂' :=
      alloc_left_mapped_zero_mem_inj hmir ha₁
        (fun ofs k p hl hh => perm_implies m₂' b₂ ofs k .Freeable p
          (perm_alloc_2 m₂ lo₂ hi₂ m₂' b₂ ha₂ ofs k ⟨by omega, by omega⟩)
          (.perm_F_any _)) (by simp [f'])
    refine ⟨f', m₂', b₂, rfl, ?_, hincr, by simp [f'], ?_⟩
    · constructor
      · exact hmif
      · intro b hnv
        by_cases e : b = b₁
        · subst b
          exact absurd (valid_new_block m₁ lo₁ hi₁ m₁' b₁ ha₁) hnv
        · have hnold : ¬ valid_block m₁ b := by
            intro hv
            exact hnv (valid_block_alloc m₁ lo₁ hi₁ m₁' b₁ ha₁ b hv)
          simpa [f', e] using hinj.mi_freeblocks b hnold
      · intro b b' d hf
        by_cases e : b = b₁
        · subst b
          have hpair : (b₂, 0) = (b', d) := by simpa [f'] using hf
          have heq : b' = b₂ := (congrArg Prod.fst hpair).symm
          subst b'
          exact valid_new_block m₂ lo₂ hi₂ m₂' b₂ ha₂
        · exact valid_block_alloc m₂ lo₂ hi₂ m₂' b₂ ha₂ b'
            (hinj.mi_mappedblocks b b' d (by simpa [f', e] using hf))
      · intro a₁ a₁' d₁ a₂ a₂' d₂ q₁ q₂ hne hf₁ hf₂ hp₁ hp₂
        by_cases e₁ : a₁ = b₁
        · subst a₁
          have hpair₁ : (b₂, 0) = (a₁', d₁) := by simpa [f'] using hf₁
          have hm₁ : a₁' = b₂ := (congrArg Prod.fst hpair₁).symm
          subst a₁'
          have e₂ : a₂ ≠ b₁ := hne.symm
          have hv := hinj.mi_mappedblocks a₂ a₂' d₂ (by simpa [f', e₂] using hf₂)
          have ht : a₂' ≠ b₂ := valid_not_valid_diff m₂ a₂' b₂ hv
            (fresh_block_alloc m₂ lo₂ hi₂ m₂' b₂ ha₂)
          exact Or.inl ht.symm
        · by_cases e₂ : a₂ = b₁
          · subst a₂
            have hpair₂ : (b₂, 0) = (a₂', d₂) := by simpa [f'] using hf₂
            have hm₂ : a₂' = b₂ := (congrArg Prod.fst hpair₂).symm
            subst a₂'
            have hv := hinj.mi_mappedblocks a₁ a₁' d₁ (by simpa [f', e₁] using hf₁)
            have ht : a₁' ≠ b₂ := valid_not_valid_diff m₂ a₁' b₂ hv
              (fresh_block_alloc m₂ lo₂ hi₂ m₂' b₂ ha₂)
            exact Or.inl ht
          · exact hinj.mi_no_overlap a₁ a₁' d₁ a₂ a₂' d₂ q₁ q₂ hne
              (by simpa [f', e₁] using hf₁) (by simpa [f', e₂] using hf₂)
              (perm_alloc_4 m₁ lo₁ hi₁ m₁' b₁ ha₁ a₁ q₁ .Max .Nonempty hp₁ e₁)
              (perm_alloc_4 m₁ lo₁ hi₁ m₁' b₁ ha₁ a₂ q₂ .Max .Nonempty hp₂ e₂)
      · intro b b' d ofs hf hp
        by_cases e : b = b₁
        · subst b
          have hpair : (b₂, 0) = (b', d) := by simpa [f'] using hf
          have hd : d = 0 := (congrArg Prod.snd hpair).symm
          subst d
          have hu := I64.unsigned_range_2 ofs
          simp only [POfs.unsigned, POfs.max_unsigned]
          omega
        · apply hinj.mi_representable b b' d ofs (by simpa [f', e] using hf)
          rcases hp with hp | hp
          · exact Or.inl (perm_alloc_4 m₁ lo₁ hi₁ m₁' b₁ ha₁ b _ .Max .Nonempty hp e)
          · exact Or.inr (perm_alloc_4 m₁ lo₁ hi₁ m₁' b₁ ha₁ b _ .Max .Nonempty hp e)
      · intro b q b' d k p hf hp
        by_cases e : b = b₁
        · subst b
          have hpair : (b₂, 0) = (b', d) := by simpa [f'] using hf
          have hd : d = 0 := (congrArg Prod.snd hpair).symm
          subst d
          by_cases hr : lo₁ ≤ q ∧ q < hi₁
          · exact Or.inl (perm_implies m₁' b₁ q k .Freeable p
              (perm_alloc_2 m₁ lo₁ hi₁ m₁' b₁ ha₁ q k hr) (.perm_F_any _))
          · exact Or.inr fun hpn => hr
              (perm_alloc_3 m₁ lo₁ hi₁ m₁' b₁ ha₁ q .Max .Nonempty hpn)
        · have hfold : f b = some (b', d) := by simpa [f', e] using hf
          have htne : b' ≠ b₂ := valid_not_valid_diff m₂ b' b₂
            (hinj.mi_mappedblocks b b' d hfold)
            (fresh_block_alloc m₂ lo₂ hi₂ m₂' b₂ ha₂)
          have hpold := perm_alloc_4 m₂ lo₂ hi₂ m₂' b₂ ha₂ b' (q + d) k p hp htne
          rcases hinj.mi_perm_inv b q b' d k p hfold hpold with hs | hn
          · exact Or.inl (perm_alloc_1 m₁ lo₁ hi₁ m₁' b₁ ha₁ b q k p hs)
          · exact Or.inr fun hpnew => hn
              (perm_alloc_4 m₁ lo₁ hi₁ m₁' b₁ ha₁ b q .Max .Nonempty hpnew e)
    · intro b hne
      simp [f', hne]

private theorem free_left_mem_inj {f : Val.Meminj} {m₁ m₁' m₂ : Mem}
    {b : Block} {lo hi : Int} (hmi : mem_inj f m₁ m₂)
    (hfree : free m₁ b lo hi = some m₁') : mem_inj f m₁' m₂ := by
  constructor
  · intro b₁ b₂ d ofs k p hf hp
    exact hmi.mi_perm b₁ b₂ d ofs k p hf
      (perm_free_3 m₁ b lo hi m₁' hfree b₁ ofs k p hp)
  · intro b₁ b₂ d ofs sz p hf hsz hr
    apply hmi.mi_align b₁ b₂ d ofs sz p hf hsz
    intro q hq
    exact perm_free_3 m₁ b lo hi m₁' hfree b₁ q .Max p (hr q hq)
  · intro b₁ ofs b₂ d hf hp
    rw [free_contents m₁ b lo hi m₁' hfree]
    exact hmi.mi_memval b₁ ofs b₂ d hf
      (perm_free_3 m₁ b lo hi m₁' hfree b₁ ofs .Cur .Readable hp)

/-- `Memory.Mem.free_left_inject`: freeing source permissions preserves a
    complete injection into the unchanged target memory. -/
theorem free_left_inject {f : Val.Meminj} {m₁ m₁' m₂ : Mem}
    {b : Block} {lo hi : Int} (hinj : inject f m₁ m₂)
    (hfree : free m₁ b lo hi = some m₁') : inject f m₁' m₂ := by
  constructor
  · exact free_left_mem_inj hinj.mi_inj hfree
  · intro b' hnv
    exact hinj.mi_freeblocks b' fun hv =>
      hnv (valid_block_free_1 m₁ b lo hi m₁' hfree b' hv)
  · exact hinj.mi_mappedblocks
  · intro b₁ b₁' d₁ b₂ b₂' d₂ q₁ q₂ hne hf₁ hf₂ hp₁ hp₂
    exact hinj.mi_no_overlap b₁ b₁' d₁ b₂ b₂' d₂ q₁ q₂ hne hf₁ hf₂
      (perm_free_3 m₁ b lo hi m₁' hfree b₁ q₁ .Max .Nonempty hp₁)
      (perm_free_3 m₁ b lo hi m₁' hfree b₂ q₂ .Max .Nonempty hp₂)
  · intro b₁ b₂ d ofs hf hp
    apply hinj.mi_representable b₁ b₂ d ofs hf
    rcases hp with hp | hp
    · exact Or.inl (perm_free_3 m₁ b lo hi m₁' hfree b₁ _ .Max .Nonempty hp)
    · exact Or.inr (perm_free_3 m₁ b lo hi m₁' hfree b₁ _ .Max .Nonempty hp)
  · intro b₁ ofs b₂ d k p hf hp
    rcases hinj.mi_perm_inv b₁ ofs b₂ d k p hf hp with hs | hn
    · by_cases heq : b₁ = b ∧ lo ≤ ofs ∧ ofs < hi
      · right
        intro hnew
        exact perm_free_2 m₁ b lo hi m₁' hfree ofs .Max .Nonempty heq.2
          (heq.1 ▸ hnew)
      · left
        apply perm_free_1 m₁ b lo hi m₁' hfree b₁ ofs k p
        · by_cases hb : b₁ = b
          · right
            have : ¬ (lo ≤ ofs ∧ ofs < hi) := fun hr => heq ⟨hb, hr⟩
            omega
          · exact Or.inl hb
        · exact hs
    · exact Or.inr fun hnew => hn
        (perm_free_3 m₁ b lo hi m₁' hfree b₁ ofs .Max .Nonempty hnew)

/-- `Memory.Mem.free_list_left_inject`. -/
theorem free_list_left_inject {f : Val.Meminj} {m₁ m₁' m₂ : Mem}
    {l : List (Block × Int × Int)} (hinj : inject f m₁ m₂)
    (hfree : free_list m₁ l = some m₁') : inject f m₁' m₂ := by
  induction l generalizing m₁ with
  | nil =>
      simp [free_list] at hfree
      subst m₁'
      exact hinj
  | cons x xs ih =>
      rcases x with ⟨b, lo, hi⟩
      simp only [free_list] at hfree
      cases hf : free m₁ b lo hi with
      | none => simp [hf] at hfree
      | some m =>
          exact ih (free_left_inject hinj hf) (by simpa [hf] using hfree)

/-- `Memory.Mem.perm_free_list`. -/
theorem perm_free_list {m m' : Mem} {l : List (Block × Int × Int)}
    {b : Block} {ofs : Int} {k : PermKind} {p : Permission}
    (hfree : free_list m l = some m') (hp : perm m' b ofs k p) :
    perm m b ofs k p ∧
      ∀ lo hi, (b, lo, hi) ∈ l → lo ≤ ofs → ofs < hi → False := by
  induction l generalizing m with
  | nil =>
      simp [free_list] at hfree
      subst m'
      exact ⟨hp, by simp⟩
  | cons x xs ih =>
      rcases x with ⟨b₁, lo₁, hi₁⟩
      simp only [free_list] at hfree
      cases hf : free m b₁ lo₁ hi₁ with
      | none => simp [hf] at hfree
      | some m₁ =>
          obtain ⟨hp₁, hout⟩ := ih (by simpa [hf] using hfree)
          refine ⟨perm_free_3 m b₁ lo₁ hi₁ m₁ hf b ofs k p hp₁, ?_⟩
          intro lo hi hmem hlo hhi
          simp only [List.mem_cons] at hmem
          rcases hmem with heq | htail
          · cases heq
            exact perm_free_2 m _ _ _ m₁ hf ofs k p ⟨hlo, hhi⟩ hp₁
          · exact hout lo hi htail hlo hhi

private theorem free_right_mem_inj {f : Val.Meminj} {m₁ m₂ m₂' : Mem}
    {b : Block} {lo hi : Int} (hmi : mem_inj f m₁ m₂)
    (hfree : free m₂ b lo hi = some m₂')
    (hout : ∀ b₁ d ofs k p, f b₁ = some (b, d) → perm m₁ b₁ ofs k p →
      lo ≤ ofs + d → ofs + d < hi → False) : mem_inj f m₁ m₂' := by
  constructor
  · intro b₁ b₂ d ofs k p hf hp
    apply perm_free_1 m₂ b lo hi m₂' hfree b₂ (ofs + d) k p
    · by_cases heq : b₂ = b
      · subst b₂
        right
        by_cases hr : lo ≤ ofs + d ∧ ofs + d < hi
        · exact (hout b₁ d ofs k p hf hp hr.1 hr.2).elim
        · omega
      · exact Or.inl heq
    · exact hmi.mi_perm b₁ b₂ d ofs k p hf hp
  · exact hmi.mi_align
  · intro b₁ ofs b₂ d hf hp
    rw [free_contents m₂ b lo hi m₂' hfree]
    exact hmi.mi_memval b₁ ofs b₂ d hf hp

/-- `Memory.Mem.free_right_inject`: a target free disjoint from every mapped
    readable source location preserves injection. -/
theorem free_right_inject {f : Val.Meminj} {m₁ m₂ m₂' : Mem}
    {b : Block} {lo hi : Int} (hinj : inject f m₁ m₂)
    (hfree : free m₂ b lo hi = some m₂')
    (hout : ∀ b₁ d ofs k p, f b₁ = some (b, d) → perm m₁ b₁ ofs k p →
      lo ≤ ofs + d → ofs + d < hi → False) : inject f m₁ m₂' := by
  constructor
  · exact free_right_mem_inj hinj.mi_inj hfree hout
  · exact hinj.mi_freeblocks
  · intro b₁ b₂ d hf
    exact valid_block_free_1 m₂ b lo hi m₂' hfree b₂
      (hinj.mi_mappedblocks b₁ b₂ d hf)
  · exact hinj.mi_no_overlap
  · exact hinj.mi_representable
  · intro b₁ ofs b₂ d k p hf hp
    exact hinj.mi_perm_inv b₁ ofs b₂ d k p hf
      (perm_free_3 m₂ b lo hi m₂' hfree b₂ (ofs + d) k p hp)

/-- `Memory.Mem.free_inject`: free a list of source ranges and a target range
    that is covered by those source frees. -/
theorem free_inject {f : Val.Meminj} {m₁ m₁' m₂ m₂' : Mem}
    {l : List (Block × Int × Int)} {b : Block} {lo hi : Int}
    (hinj : inject f m₁ m₂) (hfree₁ : free_list m₁ l = some m₁')
    (hfree₂ : free m₂ b lo hi = some m₂')
    (hcover : ∀ b₁ d ofs k p, f b₁ = some (b, d) →
      perm m₁ b₁ ofs k p → lo ≤ ofs + d → ofs + d < hi →
      ∃ lo₁ hi₁, (b₁, lo₁, hi₁) ∈ l ∧ lo₁ ≤ ofs ∧ ofs < hi₁) :
    inject f m₁' m₂' := by
  apply free_right_inject (free_list_left_inject hinj hfree₁) hfree₂
  intro b₁ d ofs k p hf hp hlo hhi
  obtain ⟨hpold, hout⟩ := perm_free_list hfree₁ hp
  obtain ⟨lo₁, hi₁, hmem, hr₁⟩ := hcover b₁ d ofs k p hf hpold hlo hhi
  exact hout lo₁ hi₁ hmem hr₁.1 hr₁.2

/-- `Memory.Mem.free_parallel_inject`. -/
theorem free_parallel_inject {f : Val.Meminj} {m₁ m₁' m₂ : Mem}
    {b b' : Block} {lo hi d : Int} (hinj : inject f m₁ m₂)
    (hfree₁ : free m₁ b lo hi = some m₁') (hf : f b = some (b', d)) :
    ∃ m₂', free m₂ b' (lo + d) (hi + d) = some m₂' ∧ inject f m₁' m₂' := by
  have hr₂ : range_perm m₂ b' (lo + d) (hi + d) .Cur .Freeable := by
    intro ofs hofs
    have hs := free_range_perm m₁ b lo hi m₁' hfree₁ (ofs - d) (by omega)
    have ht := hinj.mi_inj.mi_perm b b' d (ofs - d) .Cur .Freeable hf hs
    have heq : ofs - d + d = ofs := by omega
    rwa [heq] at ht
  obtain ⟨m₂', hfree₂⟩ := range_perm_free m₂ b' (lo + d) (hi + d) hr₂
  refine ⟨m₂', hfree₂, ?_⟩
  apply free_inject hinj (l := [(b, lo, hi)]) (by simp [free_list, hfree₁]) hfree₂
  intro b₁ d₁ ofs k p hf₁ hp hlo hhi
  by_cases heq : b₁ = b
  · subst b₁
    have hpair : (b', d) = (b', d₁) := Option.some.inj (hf.symm.trans hf₁)
    have hd : d₁ = d := (congrArg Prod.snd hpair).symm
    subst d₁
    exact ⟨lo, hi, by simp, by omega⟩
  · have hpmax : perm m₁ b₁ ofs .Max .Nonempty :=
      perm_max m₁ b₁ ofs k .Nonempty
        (perm_implies m₁ b₁ ofs k p .Nonempty hp (.perm_any_N _))
    have hq : lo ≤ ofs + d₁ - d ∧ ofs + d₁ - d < hi := by omega
    have hfreep := free_range_perm m₁ b lo hi m₁' hfree₁
      (ofs + d₁ - d) hq
    have hqmax : perm m₁ b (ofs + d₁ - d) .Max .Nonempty :=
      perm_max m₁ b (ofs + d₁ - d) .Cur .Nonempty
        (perm_implies m₁ b (ofs + d₁ - d) .Cur .Freeable .Nonempty
          hfreep (.perm_F_any _))
    rcases hinj.mi_no_overlap b₁ b' d₁ b b' d ofs (ofs + d₁ - d)
      heq hf₁ hf hpmax hqmax with hb | hofs
    · exact (hb rfl).elim
    · exact (hofs (by omega)).elim

/-- `Memory.Mem.free_left_extends`. -/
theorem free_left_extends {m₁ m₁' m₂ : Mem} {b : Block} {lo hi : Int}
    (hext : «extends» m₁ m₂) (hfree : free m₁ b lo hi = some m₁') :
    «extends» m₁' m₂ := by
  constructor
  · rw [nextblock_free m₁ b lo hi m₁' hfree]
    exact hext.mext_next
  · exact free_left_mem_inj hext.mext_inj hfree
  · intro b' ofs k p hp
    rcases hext.mext_perm_inv b' ofs k p hp with hs | hn
    · by_cases hr : b' = b ∧ lo ≤ ofs ∧ ofs < hi
      · exact Or.inr fun hnew =>
          perm_free_2 m₁ b lo hi m₁' hfree ofs .Max .Nonempty hr.2 (hr.1 ▸ hnew)
      · left
        apply perm_free_1 m₁ b lo hi m₁' hfree b' ofs k p
        · by_cases hb : b' = b
          · right
            have : ¬ (lo ≤ ofs ∧ ofs < hi) := fun hq => hr ⟨hb, hq⟩
            omega
          · exact Or.inl hb
        · exact hs
    · exact Or.inr fun hnew => hn
        (perm_free_3 m₁ b lo hi m₁' hfree b' ofs .Max .Nonempty hnew)

/-- `Memory.Mem.free_right_extends`. -/
theorem free_right_extends {m₁ m₂ m₂' : Mem} {b : Block} {lo hi : Int}
    (hext : «extends» m₁ m₂) (hfree : free m₂ b lo hi = some m₂')
    (hout : ∀ ofs k p, perm m₁ b ofs k p → lo ≤ ofs → ofs < hi → False) :
    «extends» m₁ m₂' := by
  constructor
  · rw [nextblock_free m₂ b lo hi m₂' hfree]
    exact hext.mext_next
  · apply free_right_mem_inj hext.mext_inj hfree
    intro b₁ d ofs k p hf hp hl hh
    simp [inject_id] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact hout ofs k p hp (by simpa using hl) (by simpa using hh)
  · intro b' ofs k p hp
    exact hext.mext_perm_inv b' ofs k p
      (perm_free_3 m₂ b lo hi m₂' hfree b' ofs k p hp)

/-- `Memory.Mem.free_parallel_extends`. -/
theorem free_parallel_extends {m₁ m₁' m₂ : Mem} {b : Block} {lo hi : Int}
    (hext : «extends» m₁ m₂) (hfree₁ : free m₁ b lo hi = some m₁') :
    ∃ m₂', free m₂ b lo hi = some m₂' ∧ «extends» m₁' m₂' := by
  have hr₂ : range_perm m₂ b lo hi .Cur .Freeable := by
    intro ofs hofs
    exact perm_extends hext (free_range_perm m₁ b lo hi m₁' hfree₁ ofs hofs)
  obtain ⟨m₂', hfree₂⟩ := range_perm_free m₂ b lo hi hr₂
  refine ⟨m₂', hfree₂, ?_⟩
  apply free_right_extends (free_left_extends hext hfree₁) hfree₂
  intro ofs k p hp hl hh
  exact perm_free_2 m₁ b lo hi m₁' hfree₁ ofs k p ⟨hl, hh⟩ hp

/-- List lifting of `free_left_extends`. -/
theorem free_list_left_extends {m₁ m₁' m₂ : Mem}
    {l : List (Block × Int × Int)} (hext : «extends» m₁ m₂)
    (hfree : free_list m₁ l = some m₁') : «extends» m₁' m₂ := by
  induction l generalizing m₁ with
  | nil =>
      simp [free_list] at hfree
      subst m₁'
      exact hext
  | cons x xs ih =>
      rcases x with ⟨b, lo, hi⟩
      simp only [free_list] at hfree
      cases hf : free m₁ b lo hi with
      | none => simp [hf] at hfree
      | some m => exact ih (free_left_extends hext hf) (by simpa [hf] using hfree)

/-- `Memory.Mem.free_unchanged_on`: freeing a range disjoint from `P` leaves
    all observations selected by `P` unchanged. -/
theorem free_unchanged_on (P : Block → Int → Prop) {m m' : Mem}
    {b : Block} {lo hi : Int} (hfree : free m b lo hi = some m')
    (hout : ∀ i, lo ≤ i → i < hi → ¬ P b i) : unchanged_on P m m' := by
  constructor
  · rw [nextblock_free m b lo hi m' hfree]
    exact Pos.le_refl _
  · intro b' ofs k p hp _
    constructor
    · intro hperm
      apply perm_free_1 m b lo hi m' hfree b' ofs k p
      · by_cases hb : b' = b
        · subst b'
          right
          by_cases hr : lo ≤ ofs ∧ ofs < hi
          · exact (hout ofs hr.1 hr.2 hp).elim
          · omega
        · exact Or.inl hb
      · exact hperm
    · exact perm_free_3 m b lo hi m' hfree b' ofs k p
  · intro b' ofs _ _
    rw [free_contents m b lo hi m' hfree]

/-- `Memory.Mem.drop_perm_unchanged_on`. -/
theorem drop_perm_unchanged_on (P : Block → Int → Prop) {m m' : Mem}
    {b : Block} {lo hi : Int} {p : Permission}
    (hdrop : drop_perm m b lo hi p = some m')
    (hout : ∀ i, lo ≤ i → i < hi → ¬ P b i) : unchanged_on P m m' := by
  constructor
  · rw [nextblock_drop m b lo hi p m' hdrop]
    exact Pos.le_refl _
  · intro b' ofs k p' hp _
    constructor
    · intro hperm
      apply perm_drop_3 m b lo hi p m' hdrop b' ofs k p'
      · by_cases hb : b' = b
        · subst b'
          right
          by_cases hr : lo ≤ ofs ∧ ofs < hi
          · exact (hout ofs hr.1 hr.2 hp).elim
          · omega
        · exact Or.inl hb
      · exact hperm
    · exact perm_drop_4 m b lo hi p m' hdrop b' ofs k p'
  · intro b' ofs _ _
    rw [drop_contents m b lo hi p m' hdrop]

private theorem drop_outside_mem_inj {f : Val.Meminj} {m₁ m₂ m₂' : Mem}
    {b : Block} {lo hi : Int} {p : Permission} (hmi : mem_inj f m₁ m₂)
    (hdrop : drop_perm m₂ b lo hi p = some m₂')
    (hout : ∀ b₁ d ofs k p', f b₁ = some (b, d) → perm m₁ b₁ ofs k p' →
      lo ≤ ofs + d → ofs + d < hi → False) : mem_inj f m₁ m₂' := by
  constructor
  · intro b₁ b₂ d ofs k p' hf hp
    apply perm_drop_3 m₂ b lo hi p m₂' hdrop b₂ (ofs + d) k p'
    · by_cases hb : b₂ = b
      · subst b₂
        right
        by_cases hr : lo ≤ ofs + d ∧ ofs + d < hi
        · exact (hout b₁ d ofs k p' hf hp hr.1 hr.2).elim
        · omega
      · exact Or.inl hb
    · exact hmi.mi_perm b₁ b₂ d ofs k p' hf hp
  · exact hmi.mi_align
  · intro b₁ ofs b₂ d hf hp
    rw [drop_contents m₂ b lo hi p m₂' hdrop]
    exact hmi.mi_memval b₁ ofs b₂ d hf hp

/-- `Memory.Mem.drop_unmapped_inj`. -/
theorem drop_unmapped_inj {f : Val.Meminj} {m₁ m₁' m₂ : Mem}
    {b : Block} {lo hi : Int} {p : Permission} (hmi : mem_inj f m₁ m₂)
    (hdrop : drop_perm m₁ b lo hi p = some m₁') (hunmapped : f b = none) :
    mem_inj f m₁' m₂ := by
  constructor
  · intro b₁ b₂ d ofs k p' hf hp
    by_cases heq : b₁ = b
    · subst b₁
      rw [hunmapped] at hf
      contradiction
    · exact hmi.mi_perm b₁ b₂ d ofs k p' hf
        (perm_drop_4 m₁ b lo hi p m₁' hdrop b₁ ofs k p' hp)
  · intro b₁ b₂ d ofs sz p' hf hsz hr
    apply hmi.mi_align b₁ b₂ d ofs sz p' hf hsz
    intro q hq
    exact perm_drop_4 m₁ b lo hi p m₁' hdrop b₁ q .Max p' (hr q hq)
  · intro b₁ ofs b₂ d hf hp
    rw [drop_contents m₁ b lo hi p m₁' hdrop]
    exact hmi.mi_memval b₁ ofs b₂ d hf
      (perm_drop_4 m₁ b lo hi p m₁' hdrop b₁ ofs .Cur .Readable hp)

/-- Complete-injection lifting of `drop_unmapped_inj`. -/
theorem drop_unmapped_inject {f : Val.Meminj} {m₁ m₁' m₂ : Mem}
    {b : Block} {lo hi : Int} {p : Permission} (hinj : inject f m₁ m₂)
    (hdrop : drop_perm m₁ b lo hi p = some m₁') (hunmapped : f b = none) :
    inject f m₁' m₂ := by
  constructor
  · exact drop_unmapped_inj hinj.mi_inj hdrop hunmapped
  · intro b' hnv
    exact hinj.mi_freeblocks b' fun hv =>
      hnv (drop_perm_valid_block_1 m₁ b lo hi p m₁' hdrop b' hv)
  · exact hinj.mi_mappedblocks
  · intro b₁ b₁' d₁ b₂ b₂' d₂ q₁ q₂ hne hf₁ hf₂ hp₁ hp₂
    exact hinj.mi_no_overlap b₁ b₁' d₁ b₂ b₂' d₂ q₁ q₂ hne hf₁ hf₂
      (perm_drop_4 m₁ b lo hi p m₁' hdrop b₁ q₁ .Max .Nonempty hp₁)
      (perm_drop_4 m₁ b lo hi p m₁' hdrop b₂ q₂ .Max .Nonempty hp₂)
  · intro b₁ b₂ d ofs hf hp
    apply hinj.mi_representable b₁ b₂ d ofs hf
    rcases hp with hp | hp
    · exact Or.inl (perm_drop_4 m₁ b lo hi p m₁' hdrop b₁ _ .Max .Nonempty hp)
    · exact Or.inr (perm_drop_4 m₁ b lo hi p m₁' hdrop b₁ _ .Max .Nonempty hp)
  · intro b₁ ofs b₂ d k p' hf hp
    have hne : b₁ ≠ b := by
      intro e
      subst b₁
      rw [hunmapped] at hf
      contradiction
    rcases hinj.mi_perm_inv b₁ ofs b₂ d k p' hf hp with hs | hn
    · left
      apply perm_drop_3 m₁ b lo hi p m₁' hdrop b₁ ofs k p'
      · exact Or.inl hne
      · exact hs
    · exact Or.inr fun hnew => hn
        (perm_drop_4 m₁ b lo hi p m₁' hdrop b₁ ofs .Max .Nonempty hnew)

/-- `Memory.Mem.drop_mapped_inj`: synchronize a permission drop across a
    mapped source and target block. -/
theorem drop_mapped_inj {f : Val.Meminj} {m₁ m₁' m₂ : Mem}
    {b₁ b₂ : Block} {d lo hi : Int} {p : Permission} (hmi : mem_inj f m₁ m₂)
    (hdrop₁ : drop_perm m₁ b₁ lo hi p = some m₁')
    (hno : meminj_no_overlap f m₁) (hf : f b₁ = some (b₂, d)) :
    ∃ m₂', drop_perm m₂ b₂ (lo + d) (hi + d) p = some m₂' ∧
      mem_inj f m₁' m₂' := by
  have hr₂ : range_perm m₂ b₂ (lo + d) (hi + d) .Cur .Freeable := by
    intro ofs hofs
    have hs := range_perm_drop_1 m₁ b₁ lo hi p m₁' hdrop₁ (ofs - d) (by omega)
    have ht := hmi.mi_perm b₁ b₂ d (ofs - d) .Cur .Freeable hf hs
    have heq : ofs - d + d = ofs := by omega
    rwa [heq] at ht
  obtain ⟨m₂', hdrop₂⟩ := range_perm_drop_2 m₂ b₂ (lo + d) (hi + d) p hr₂
  refine ⟨m₂', hdrop₂, ?_⟩
  constructor
  · intro a₁ a₂ d' ofs k p' hfa hp
    have hpold := perm_drop_4 m₁ b₁ lo hi p m₁' hdrop₁ a₁ ofs k p' hp
    have htold := hmi.mi_perm a₁ a₂ d' ofs k p' hfa hpold
    by_cases ea : a₁ = b₁
    · subst a₁
      have hpair : (b₂, d) = (a₂, d') := Option.some.inj (hf.symm.trans hfa)
      have eb : a₂ = b₂ := (congrArg Prod.fst hpair).symm
      have ed : d' = d := (congrArg Prod.snd hpair).symm
      subst a₂
      subst d'
      by_cases hr : lo + d ≤ ofs + d ∧ ofs + d < hi + d
      · have hord := perm_drop_2 m₁ b₁ lo hi p m₁' hdrop₁ ofs k p' (by omega) hp
        exact perm_implies m₂' b₂ (ofs + d) k p p'
          (perm_drop_1 m₂ b₂ (lo + d) (hi + d) p m₂' hdrop₂ (ofs + d) k hr) hord
      · apply perm_drop_3 m₂ b₂ (lo + d) (hi + d) p m₂' hdrop₂ b₂ (ofs + d) k p'
        · right; omega
        · exact htold
    · apply perm_drop_3 m₂ b₂ (lo + d) (hi + d) p m₂' hdrop₂ a₂ (ofs + d') k p'
      · by_cases eb : a₂ = b₂
        · subst a₂
          right
          by_cases hr : lo + d ≤ ofs + d' ∧ ofs + d' < hi + d
          · have hqrange : lo ≤ ofs + d' - d ∧ ofs + d' - d < hi := by omega
            have hq := range_perm_drop_1 m₁ b₁ lo hi p m₁' hdrop₁
              (ofs + d' - d) hqrange
            have hpmax : perm m₁ a₁ ofs .Max .Nonempty :=
              perm_max m₁ a₁ ofs k .Nonempty
                (perm_implies m₁ a₁ ofs k p' .Nonempty hpold (.perm_any_N _))
            have hqmax : perm m₁ b₁ (ofs + d' - d) .Max .Nonempty :=
              perm_max m₁ b₁ (ofs + d' - d) .Cur .Nonempty
                (perm_implies m₁ b₁ (ofs + d' - d) .Cur .Freeable .Nonempty hq (.perm_F_any _))
            rcases hno a₁ b₂ d' b₁ b₂ d ofs (ofs + d' - d)
              ea hfa hf hpmax hqmax with hb | ho
            · exact (hb rfl).elim
            · exact (ho (by omega)).elim
          · omega
        · exact Or.inl eb
      · exact htold
  · intro a₁ a₂ d' ofs sz p' hfa hsz hr
    apply hmi.mi_align a₁ a₂ d' ofs sz p' hfa hsz
    intro q hq
    exact perm_drop_4 m₁ b₁ lo hi p m₁' hdrop₁ a₁ q .Max p' (hr q hq)
  · intro a₁ ofs a₂ d' hfa hp
    rw [drop_contents m₁ b₁ lo hi p m₁' hdrop₁,
      drop_contents m₂ b₂ (lo + d) (hi + d) p m₂' hdrop₂]
    exact hmi.mi_memval a₁ ofs a₂ d' hfa
      (perm_drop_4 m₁ b₁ lo hi p m₁' hdrop₁ a₁ ofs .Cur .Readable hp)

/-- Complete-injection wrapper around `drop_mapped_inj`. -/
theorem drop_mapped_inject {f : Val.Meminj} {m₁ m₁' m₂ : Mem}
    {b₁ b₂ : Block} {d lo hi : Int} {p : Permission} (hinj : inject f m₁ m₂)
    (hdrop₁ : drop_perm m₁ b₁ lo hi p = some m₁') (hf : f b₁ = some (b₂, d)) :
    ∃ m₂', drop_perm m₂ b₂ (lo + d) (hi + d) p = some m₂' ∧
      inject f m₁' m₂' := by
  obtain ⟨m₂', hdrop₂, hmi⟩ := drop_mapped_inj hinj.mi_inj hdrop₁ hinj.mi_no_overlap hf
  refine ⟨m₂', hdrop₂, ?_⟩
  constructor
  · exact hmi
  · intro b hnv
    exact hinj.mi_freeblocks b fun hv =>
      hnv (drop_perm_valid_block_1 m₁ b₁ lo hi p m₁' hdrop₁ b hv)
  · intro b b' d' hfb
    exact drop_perm_valid_block_1 m₂ b₂ (lo + d) (hi + d) p m₂' hdrop₂ b'
      (hinj.mi_mappedblocks b b' d' hfb)
  · intro a₁ a₁' d₁ a₂ a₂' d₂ q₁ q₂ hne hf₁ hf₂ hp₁ hp₂
    exact hinj.mi_no_overlap a₁ a₁' d₁ a₂ a₂' d₂ q₁ q₂ hne hf₁ hf₂
      (perm_drop_4 m₁ b₁ lo hi p m₁' hdrop₁ a₁ q₁ .Max .Nonempty hp₁)
      (perm_drop_4 m₁ b₁ lo hi p m₁' hdrop₁ a₂ q₂ .Max .Nonempty hp₂)
  · intro b b' d' ofs hfb hp
    apply hinj.mi_representable b b' d' ofs hfb
    rcases hp with hp | hp
    · exact Or.inl (perm_drop_4 m₁ b₁ lo hi p m₁' hdrop₁ b _ .Max .Nonempty hp)
    · exact Or.inr (perm_drop_4 m₁ b₁ lo hi p m₁' hdrop₁ b _ .Max .Nonempty hp)
  · intro b ofs b' d' k p' hfb hp
    have hpold := perm_drop_4 m₂ b₂ (lo + d) (hi + d) p m₂' hdrop₂
      b' (ofs + d') k p' hp
    rcases hinj.mi_perm_inv b ofs b' d' k p' hfb hpold with hs | hn
    · by_cases heq : b = b₁
      · subst b
        have hpair : (b₂, d) = (b', d') := Option.some.inj (hf.symm.trans hfb)
        have eb : b' = b₂ := (congrArg Prod.fst hpair).symm
        have ed : d' = d := (congrArg Prod.snd hpair).symm
        subst b'; subst d'
        by_cases hr : lo ≤ ofs ∧ ofs < hi
        · have hord := perm_drop_2 m₂ b₂ (lo + d) (hi + d) p m₂' hdrop₂
              (ofs + d) k p' (by omega) hp
          exact Or.inl (perm_implies m₁' b₁ ofs k p p'
            (perm_drop_1 m₁ b₁ lo hi p m₁' hdrop₁ ofs k hr) hord)
        · left
          apply perm_drop_3 m₁ b₁ lo hi p m₁' hdrop₁ b₁ ofs k p'
          · right; omega
          · exact hs
      · exact Or.inl (perm_drop_3 m₁ b₁ lo hi p m₁' hdrop₁ b ofs k p'
          (Or.inl heq) hs)
    · exact Or.inr fun hnew => hn
        (perm_drop_4 m₁ b₁ lo hi p m₁' hdrop₁ b ofs .Max .Nonempty hnew)

/-- Synchronized permission-drop API, the direct analogue of
    `free_parallel_inject`. -/
theorem drop_parallel_inject {f : Val.Meminj} {m₁ m₁' m₂ : Mem}
    {b₁ b₂ : Block} {d lo hi : Int} {p : Permission} (hinj : inject f m₁ m₂)
    (hdrop₁ : drop_perm m₁ b₁ lo hi p = some m₁') (hf : f b₁ = some (b₂, d)) :
    ∃ m₂', drop_perm m₂ b₂ (lo + d) (hi + d) p = some m₂' ∧
      inject f m₁' m₂' :=
  drop_mapped_inject hinj hdrop₁ hf

/-- Identity-injection specialization of synchronized permission dropping. -/
theorem drop_parallel_extends {m₁ m₁' m₂ : Mem} {b : Block}
    {lo hi : Int} {p : Permission} (hext : «extends» m₁ m₂)
    (hdrop₁ : drop_perm m₁ b lo hi p = some m₁') :
    ∃ m₂', drop_perm m₂ b lo hi p = some m₂' ∧ «extends» m₁' m₂' := by
  have hno : meminj_no_overlap inject_id m₁ := by
    intro b₁ b₁' d₁ b₂ b₂' d₂ _ _ hne hf₁ hf₂ _ _
    simp [inject_id] at hf₁ hf₂
    obtain ⟨rfl, rfl⟩ := hf₁
    obtain ⟨rfl, rfl⟩ := hf₂
    exact Or.inl hne
  obtain ⟨m₂', hdrop₂, hmi⟩ := drop_mapped_inj hext.mext_inj hdrop₁ hno
    (b₁ := b) (b₂ := b) (d := 0) (by simp [inject_id])
  refine ⟨m₂', by simpa using hdrop₂, ?_⟩
  constructor
  · rw [nextblock_drop m₁ b lo hi p m₁' hdrop₁,
      nextblock_drop m₂ b lo hi p m₂' (by simpa using hdrop₂)]
    exact hext.mext_next
  · exact hmi
  · intro b' ofs k p' hp
    have hpold := perm_drop_4 m₂ b lo hi p m₂' (by simpa using hdrop₂)
      b' ofs k p' hp
    rcases hext.mext_perm_inv b' ofs k p' hpold with hs | hn
    · by_cases heq : b' = b
      · subst b'
        by_cases hr : lo ≤ ofs ∧ ofs < hi
        · have hord := perm_drop_2 m₂ b lo hi p m₂' (by simpa using hdrop₂)
              ofs k p' hr hp
          exact Or.inl (perm_implies m₁' b ofs k p p'
            (perm_drop_1 m₁ b lo hi p m₁' hdrop₁ ofs k hr) hord)
        · left
          apply perm_drop_3 m₁ b lo hi p m₁' hdrop₁ b ofs k p'
          · right; omega
          · exact hs
      · exact Or.inl (perm_drop_3 m₁ b lo hi p m₁' hdrop₁ b' ofs k p'
          (Or.inl heq) hs)
    · exact Or.inr fun hnew => hn
        (perm_drop_4 m₁ b lo hi p m₁' hdrop₁ b' ofs .Max .Nonempty hnew)

/-- `Memory.Mem.drop_outside_inject`. -/
theorem drop_outside_inject {f : Val.Meminj} {m₁ m₂ m₂' : Mem}
    {b : Block} {lo hi : Int} {p : Permission} (hinj : inject f m₁ m₂)
    (hdrop : drop_perm m₂ b lo hi p = some m₂')
    (hout : ∀ b₁ d ofs k p', f b₁ = some (b, d) → perm m₁ b₁ ofs k p' →
      lo ≤ ofs + d → ofs + d < hi → False) : inject f m₁ m₂' := by
  constructor
  · exact drop_outside_mem_inj hinj.mi_inj hdrop hout
  · exact hinj.mi_freeblocks
  · intro b₁ b₂ d hf
    exact drop_perm_valid_block_1 m₂ b lo hi p m₂' hdrop b₂
      (hinj.mi_mappedblocks b₁ b₂ d hf)
  · exact hinj.mi_no_overlap
  · exact hinj.mi_representable
  · intro b₁ ofs b₂ d k p' hf hp
    exact hinj.mi_perm_inv b₁ ofs b₂ d k p' hf
      (perm_drop_4 m₂ b lo hi p m₂' hdrop b₂ (ofs + d) k p' hp)

/-- `Memory.Mem.mem_inj_compose`. -/
theorem mem_inj_compose {f f' : Val.Meminj} {m₁ m₂ m₃ : Mem}
    (h₁₂ : mem_inj f m₁ m₂) (h₂₃ : mem_inj f' m₂ m₃) :
    mem_inj (compose_meminj f f') m₁ m₃ := by
  constructor
  · intro b₁ b₃ d ofs k p hfcomp hp
    unfold compose_meminj at hfcomp
    cases hf₁ : f b₁ with
    | none => simp [hf₁] at hfcomp
    | some bd₁ =>
      rcases bd₁ with ⟨b₂, d₁⟩
      cases hf₂ : f' b₂ with
      | none => simp [hf₁, hf₂] at hfcomp
      | some bd₂ =>
        rcases bd₂ with ⟨b₃', d₂⟩
        simp [hf₁, hf₂] at hfcomp
        obtain ⟨rfl, rfl⟩ := hfcomp
        have hp₂ := h₁₂.mi_perm b₁ b₂ d₁ ofs k p hf₁ hp
        have hp₃ := h₂₃.mi_perm b₂ b₃' d₂ (ofs + d₁) k p hf₂ hp₂
        have heq : ofs + d₁ + d₂ = ofs + (d₁ + d₂) := by omega
        rwa [← heq]
  · intro b₁ b₃ d ofs sz p hfcomp hsz hr
    unfold compose_meminj at hfcomp
    cases hf₁ : f b₁ with
    | none => simp [hf₁] at hfcomp
    | some bd₁ =>
      rcases bd₁ with ⟨b₂, d₁⟩
      cases hf₂ : f' b₂ with
      | none => simp [hf₁, hf₂] at hfcomp
      | some bd₂ =>
        rcases bd₂ with ⟨b₃', d₂⟩
        simp [hf₁, hf₂] at hfcomp
        obtain ⟨rfl, rfl⟩ := hfcomp
        have hd₁ := h₁₂.mi_align b₁ b₂ d₁ ofs sz p hf₁ hsz hr
        have hd₂ := h₂₃.mi_align b₂ b₃' d₂ (ofs + d₁) sz p hf₂ hsz (by
          intro q hq
          have hs := hr (q - d₁) (by omega)
          have ht := h₁₂.mi_perm b₁ b₂ d₁ (q - d₁) .Max p hf₁ hs
          have heq : q - d₁ + d₁ = q := by omega
          rwa [heq] at ht)
        exact Int.dvd_add hd₁ hd₂
  · intro b₁ ofs b₃ d hfcomp hp
    unfold compose_meminj at hfcomp
    cases hf₁ : f b₁ with
    | none => simp [hf₁] at hfcomp
    | some bd₁ =>
      rcases bd₁ with ⟨b₂, d₁⟩
      cases hf₂ : f' b₂ with
      | none => simp [hf₁, hf₂] at hfcomp
      | some bd₂ =>
        rcases bd₂ with ⟨b₃', d₂⟩
        simp [hf₁, hf₂] at hfcomp
        obtain ⟨rfl, rfl⟩ := hfcomp
        have hv₁₂ := h₁₂.mi_memval b₁ ofs b₂ d₁ hf₁ hp
        have hp₂ := h₁₂.mi_perm b₁ b₂ d₁ ofs .Cur .Readable hf₁ hp
        have hv₂₃ := h₂₃.mi_memval b₂ (ofs + d₁) b₃' d₂ hf₂ hp₂
        have heq : ofs + d₁ + d₂ = ofs + (d₁ + d₂) := by omega
        rw [← heq]
        exact memval_inject_compose f f' _ _ _ hv₁₂ hv₂₃

/-- `Memory.Mem.inject_compose`. -/
theorem inject_compose {f f' : Val.Meminj} {m₁ m₂ m₃ : Mem}
    (h₁₂ : inject f m₁ m₂) (h₂₃ : inject f' m₂ m₃) :
    inject (compose_meminj f f') m₁ m₃ := by
  constructor
  · exact mem_inj_compose h₁₂.mi_inj h₂₃.mi_inj
  · intro b hnv
    simp [compose_meminj, h₁₂.mi_freeblocks b hnv]
  · intro b b₃ d hfcomp
    unfold compose_meminj at hfcomp
    cases hf₁ : f b with
    | none => simp [hf₁] at hfcomp
    | some bd₁ =>
      rcases bd₁ with ⟨b₂, d₁⟩
      cases hf₂ : f' b₂ with
      | none => simp [hf₁, hf₂] at hfcomp
      | some bd₂ =>
        rcases bd₂ with ⟨b₃', d₂⟩
        simp [hf₁, hf₂] at hfcomp
        obtain ⟨rfl, rfl⟩ := hfcomp
        exact h₂₃.mi_mappedblocks b₂ b₃' d₂ hf₂
  · intro b₁ b₁' d₁ b₂ b₂' d₂ q₁ q₂ hne hc₁ hc₂ hp₁ hp₂
    unfold compose_meminj at hc₁ hc₂
    cases hf₁ : f b₁ with
    | none => simp [hf₁] at hc₁
    | some bd₁ =>
      rcases bd₁ with ⟨x₁, dx₁⟩
      cases hg₁ : f' x₁ with
      | none => simp [hf₁, hg₁] at hc₁
      | some yd₁ =>
        rcases yd₁ with ⟨y₁, dy₁⟩
        simp [hf₁, hg₁] at hc₁
        obtain ⟨rfl, rfl⟩ := hc₁
        cases hf₂ : f b₂ with
        | none => simp [hf₂] at hc₂
        | some bd₂ =>
          rcases bd₂ with ⟨x₂, dx₂⟩
          cases hg₂ : f' x₂ with
          | none => simp [hf₂, hg₂] at hc₂
          | some yd₂ =>
            rcases yd₂ with ⟨y₂, dy₂⟩
            simp [hf₂, hg₂] at hc₂
            obtain ⟨rfl, rfl⟩ := hc₂
            rcases h₁₂.mi_no_overlap b₁ x₁ dx₁ b₂ x₂ dx₂ q₁ q₂
              hne hf₁ hf₂ hp₁ hp₂ with hx | hofs
            · have hpx₁ := h₁₂.mi_inj.mi_perm b₁ x₁ dx₁ q₁ .Max .Nonempty hf₁ hp₁
              have hpx₂ := h₁₂.mi_inj.mi_perm b₂ x₂ dx₂ q₂ .Max .Nonempty hf₂ hp₂
              rcases h₂₃.mi_no_overlap x₁ y₁ dy₁ x₂ y₂ dy₂
                (q₁ + dx₁) (q₂ + dx₂) hx hg₁ hg₂ hpx₁ hpx₂ with hy | ho
              · exact Or.inl hy
              · exact Or.inr (by omega)
            · by_cases hx : x₁ = x₂
              · subst x₂
                have hpair : (y₁, dy₁) = (y₂, dy₂) := Option.some.inj (hg₁.symm.trans hg₂)
                have hy : y₁ = y₂ := congrArg Prod.fst hpair
                have hd : dy₁ = dy₂ := congrArg Prod.snd hpair
                subst y₂; subst dy₂
                exact Or.inr (by omega)
              · have hpx₁ := h₁₂.mi_inj.mi_perm b₁ x₁ dx₁ q₁ .Max .Nonempty hf₁ hp₁
                have hpx₂ := h₁₂.mi_inj.mi_perm b₂ x₂ dx₂ q₂ .Max .Nonempty hf₂ hp₂
                rcases h₂₃.mi_no_overlap x₁ y₁ dy₁ x₂ y₂ dy₂
                  (q₁ + dx₁) (q₂ + dx₂) hx hg₁ hg₂ hpx₁ hpx₂ with hy | ho
                · exact Or.inl hy
                · exact Or.inr (by omega)
  · intro b b₃ d ofs hfcomp hp
    unfold compose_meminj at hfcomp
    cases hf₁ : f b with
    | none => simp [hf₁] at hfcomp
    | some bd₁ =>
      rcases bd₁ with ⟨b₂, d₁⟩
      cases hf₂ : f' b₂ with
      | none => simp [hf₁, hf₂] at hfcomp
      | some bd₂ =>
        rcases bd₂ with ⟨b₃', d₂⟩
        simp [hf₁, hf₂] at hfcomp
        obtain ⟨rfl, rfl⟩ := hfcomp
        obtain ⟨hd₁, hlo₁, hhi₁⟩ := h₁₂.mi_representable b b₂ d₁ ofs hf₁ hp
        let ofs' := POfs.repr (POfs.unsigned ofs + d₁)
        have hu : POfs.unsigned ofs' = POfs.unsigned ofs + d₁ := by
          exact I64.unsigned_repr _ hlo₁ hhi₁
        have hp₂ : perm m₂ b₂ (POfs.unsigned ofs') .Max .Nonempty ∨
            perm m₂ b₂ (POfs.unsigned ofs' - 1) .Max .Nonempty := by
          rw [hu]
          rcases hp with hp | hp
          · exact Or.inl (h₁₂.mi_inj.mi_perm b b₂ d₁ _ .Max .Nonempty hf₁ hp)
          · right
            have ht := h₁₂.mi_inj.mi_perm b b₂ d₁ (POfs.unsigned ofs - 1)
              .Max .Nonempty hf₁ hp
            have heq : POfs.unsigned ofs - 1 + d₁ = POfs.unsigned ofs + d₁ - 1 := by omega
            rwa [heq] at ht
        obtain ⟨hd₂, hlo₂, hhi₂⟩ :=
          h₂₃.mi_representable b₂ b₃' d₂ ofs' hf₂ hp₂
        rw [hu] at hlo₂ hhi₂
        exact ⟨by omega, by omega, by omega⟩
  · intro b ofs b₃ d k p hfcomp hp
    unfold compose_meminj at hfcomp
    cases hf₁ : f b with
    | none => simp [hf₁] at hfcomp
    | some bd₁ =>
      rcases bd₁ with ⟨b₂, d₁⟩
      cases hf₂ : f' b₂ with
      | none => simp [hf₁, hf₂] at hfcomp
      | some bd₂ =>
        rcases bd₂ with ⟨b₃', d₂⟩
        simp [hf₁, hf₂] at hfcomp
        obtain ⟨rfl, rfl⟩ := hfcomp
        have heq : ofs + (d₁ + d₂) = ofs + d₁ + d₂ := by omega
        rw [heq] at hp
        rcases h₂₃.mi_perm_inv b₂ (ofs + d₁) b₃' d₂ k p hf₂ hp with hm | hn
        · exact h₁₂.mi_perm_inv b ofs b₂ d₁ k p hf₁ hm
        · exact Or.inr fun hs => hn
            (h₁₂.mi_inj.mi_perm b b₂ d₁ ofs .Max .Nonempty hf₁ hs)

/-- `Memory.Mem.val_lessdef_inject_compose`. -/
theorem val_lessdef_inject_compose {f : Val.Meminj} {v₁ v₂ v₃ : Val}
    (h₁₂ : Val.lessdef v₁ v₂) (h₂₃ : Val.inject f v₂ v₃) :
    Val.inject f v₁ v₃ := by
  cases h₁₂ with
  | lessdef_refl _ => exact h₂₃
  | lessdef_undef _ => exact .val_inject_undef _

/-- `Memory.Mem.val_inject_lessdef_compose`. -/
theorem val_inject_lessdef_compose {f : Val.Meminj} {v₁ v₂ v₃ : Val}
    (h₁₂ : Val.inject f v₁ v₂) (h₂₃ : Val.lessdef v₂ v₃) :
    Val.inject f v₁ v₃ := by
  cases h₂₃ with
  | lessdef_refl _ => exact h₁₂
  | lessdef_undef _ =>
      cases h₁₂
      exact .val_inject_undef _

/-- `Memory.Mem.extends_inject_compose`. -/
theorem extends_inject_compose {f : Val.Meminj} {m₁ m₂ m₃ : Mem}
    (hext : «extends» m₁ m₂) (hinj : inject f m₂ m₃) : inject f m₁ m₃ := by
  constructor
  · have hc := mem_inj_compose hext.mext_inj hinj.mi_inj
    have heq : compose_meminj inject_id f = f := by
      funext b
      cases h : f b with
      | none => simp [compose_meminj, inject_id, h]
      | some bd => rcases bd with ⟨b', d⟩; simp [compose_meminj, inject_id, h]
    rwa [heq] at hc
  · intro b hnv
    apply hinj.mi_freeblocks b
    intro hv₂
    exact hnv ((valid_block_extends hext b).mpr hv₂)
  · exact hinj.mi_mappedblocks
  · intro b₁ b₁' d₁ b₂ b₂' d₂ q₁ q₂ hne hf₁ hf₂ hp₁ hp₂
    exact hinj.mi_no_overlap b₁ b₁' d₁ b₂ b₂' d₂ q₁ q₂ hne hf₁ hf₂
      (perm_extends hext hp₁) (perm_extends hext hp₂)
  · intro b b' d ofs hf hp
    apply hinj.mi_representable b b' d ofs hf
    rcases hp with hp | hp
    · exact Or.inl (perm_extends hext hp)
    · exact Or.inr (perm_extends hext hp)
  · intro b ofs b' d k p hf hp
    rcases hinj.mi_perm_inv b ofs b' d k p hf hp with hm | hn
    · exact hext.mext_perm_inv b ofs k p hm
    · exact Or.inr fun hs => hn (perm_extends hext hs)

/-- `Memory.Mem.inject_extends_compose`. -/
theorem inject_extends_compose {f : Val.Meminj} {m₁ m₂ m₃ : Mem}
    (hinj : inject f m₁ m₂) (hext : «extends» m₂ m₃) : inject f m₁ m₃ := by
  constructor
  · have hc := mem_inj_compose hinj.mi_inj hext.mext_inj
    have heq : compose_meminj f inject_id = f := by
      funext b
      cases h : f b with
      | none => simp [compose_meminj, h]
      | some bd => rcases bd with ⟨b', d⟩; simp [compose_meminj, inject_id, h]
    rwa [heq] at hc
  · exact hinj.mi_freeblocks
  · intro b b' d hf
    exact (valid_block_extends hext b').mp (hinj.mi_mappedblocks b b' d hf)
  · exact hinj.mi_no_overlap
  · exact hinj.mi_representable
  · intro b ofs b' d k p hf hp
    rcases hext.mext_perm_inv b' (ofs + d) k p hp with hm | hn
    · exact hinj.mi_perm_inv b ofs b' d k p hf hm
    · exact Or.inr fun hs => hn (hinj.mi_inj.mi_perm b b' d ofs .Max .Nonempty hf hs)

/-- `Memory.Mem.extends_extends_compose`. -/
theorem extends_extends_compose {m₁ m₂ m₃ : Mem}
    (h₁₂ : «extends» m₁ m₂) (h₂₃ : «extends» m₂ m₃) :
    «extends» m₁ m₃ := by
  constructor
  · exact h₁₂.mext_next.trans h₂₃.mext_next
  · have hc := mem_inj_compose h₁₂.mext_inj h₂₃.mext_inj
    have heq : compose_meminj inject_id inject_id = inject_id := by
      funext b
      simp [compose_meminj, inject_id]
    rwa [heq] at hc
  · intro b ofs k p hp
    rcases h₂₃.mext_perm_inv b ofs k p hp with hm | hn
    · exact h₁₂.mext_perm_inv b ofs k p hm
    · exact Or.inr fun hs => hn (perm_extends h₁₂ hs)

/-- `Memory.Mem.flat_inj`. -/
def flat_inj (thr : Block) : Val.Meminj := fun b =>
  if Pos.lt b thr then some (b, 0) else none

/-- `Memory.Mem.inject_neutral`. -/
def inject_neutral (thr : Block) (m : Mem) : Prop := mem_inj (flat_inj thr) m m

/-- `Memory.Mem.flat_inj_no_overlap`. -/
theorem flat_inj_no_overlap (thr : Block) (m : Mem) : meminj_no_overlap (flat_inj thr) m := by
  intro b₁ b₁' d₁ b₂ b₂' d₂ _ _ hne hf₁ hf₂ _ _
  unfold flat_inj at hf₁ hf₂
  by_cases h₁ : Pos.lt b₁ thr
  · simp [h₁] at hf₁
    obtain ⟨rfl, rfl⟩ := hf₁
    by_cases h₂ : Pos.lt b₂ thr
    · simp [h₂] at hf₂
      obtain ⟨rfl, rfl⟩ := hf₂
      exact Or.inl hne
    · simp [h₂] at hf₂
  · simp [h₁] at hf₁

/-- `Memory.Mem.neutral_inject`. -/
theorem neutral_inject (m : Mem) (hneut : inject_neutral m.nextblock m) :
    inject (flat_inj m.nextblock) m m := by
  constructor
  · exact hneut
  · intro b hnv
    unfold valid_block at hnv
    unfold flat_inj
    simp [hnv]
  · intro b b' d hf
    unfold flat_inj at hf
    by_cases hv : Pos.lt b m.nextblock
    · simp [hv] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact hv
    · simp [hv] at hf
  · exact flat_inj_no_overlap m.nextblock m
  · intro b b' d ofs hf _
    unfold flat_inj at hf
    by_cases hv : Pos.lt b m.nextblock
    · simp [hv] at hf
      obtain ⟨rfl, rfl⟩ := hf
      have hu := I64.unsigned_range_2 ofs
      simpa [POfs.unsigned, POfs.max_unsigned] using
        (show 0 ≤ (0 : Int) ∧ 0 ≤ I64.unsigned ofs + 0 ∧
          I64.unsigned ofs + 0 ≤ I64.max_unsigned by omega)
    · simp [hv] at hf
  · intro b b' d ofs k p hf hp
    unfold flat_inj at hf
    by_cases hv : Pos.lt b m.nextblock
    · simp [hv] at hf
      obtain ⟨rfl, rfl⟩ := hf
      simpa using Or.inl hp
    · simp [hv] at hf

/-- `Memory.Mem.empty_inject_neutral`. -/
theorem empty_inject_neutral (thr : Block) : inject_neutral thr empty := by
  constructor
  · intro b₁ b₂ d ofs k p hf hp
    unfold flat_inj at hf
    by_cases hb : Pos.lt b₁ thr
    · simp [hb] at hf
      obtain ⟨rfl, rfl⟩ := hf
      simpa using hp
    · simp [hb] at hf
  · intro b₁ b₂ d ofs sz p hf _ _
    unfold flat_inj at hf
    by_cases hb : Pos.lt b₁ thr
    · simp [hb] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact Int.dvd_zero _
    · simp [hb] at hf
  · intro b₁ ofs b₂ d hf _
    unfold flat_inj at hf
    by_cases hb : Pos.lt b₁ thr
    · simp [hb] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact .undef _
    · simp [hb] at hf

/-- `Memory.Mem.alloc_inject_neutral`. -/
theorem alloc_inject_neutral {thr : Block} {m m' : Mem} {lo hi : Int} {b : Block}
    (ha : alloc m lo hi = (m', b)) (hneut : inject_neutral thr m)
    (hnext : Pos.lt m.nextblock thr) : inject_neutral thr m' := by
  have hright : mem_inj (flat_inj thr) m m' := alloc_right_mem_inj hneut ha
  apply alloc_left_mapped_zero_mem_inj hright ha
  · intro ofs k p hlo hhi
    exact perm_implies m' b ofs k .Freeable p
      (perm_alloc_2 m lo hi m' b ha ofs k ⟨hlo, hhi⟩) (.perm_F_any _)
  · unfold flat_inj
    have hb : b = m.nextblock := alloc_result m lo hi m' b ha
    simp [hb, hnext]

/-- `Memory.Mem.store_inject_neutral`. -/
theorem store_inject_neutral {thr : Block} {chunk : MemoryChunk} {m m' : Mem}
    {b : Block} {ofs : Int} {v : Val} (hs : store chunk m b ofs v = some m')
    (hneut : inject_neutral thr m) (hb : Pos.lt b thr)
    (hv : Val.inject (flat_inj thr) v v) : inject_neutral thr m' := by
  have hf : flat_inj thr b = some (b, 0) := by simp [flat_inj, hb]
  obtain ⟨n, hs₂, hmi⟩ := store_mapped_mem_inj hneut hs (flat_inj_no_overlap thr m) hf hv
  have hs₂' : store chunk m b ofs v = some n := by simpa using hs₂
  rw [hs] at hs₂'
  injection hs₂' with heq
  subst n
  exact hmi

/-- `Memory.Mem.drop_inject_neutral`. -/
theorem drop_inject_neutral {m m' : Mem} {b : Block} {lo hi : Int}
    {p : Permission} {thr : Block} (hdrop : drop_perm m b lo hi p = some m')
    (hneut : inject_neutral thr m) (hb : Pos.lt b thr) : inject_neutral thr m' := by
  have hf : flat_inj thr b = some (b, 0) := by simp [flat_inj, hb]
  obtain ⟨n, hdrop₂, hmi⟩ :=
    drop_mapped_inj hneut hdrop (flat_inj_no_overlap thr m) hf
  have hdrop₂' : drop_perm m b lo hi p = some n := by simpa using hdrop₂
  rw [hdrop] at hdrop₂'
  injection hdrop₂' with heq
  subst n
  exact hmi

/-- Byte-store neutral-injection preservation, used by memcpy-style external
    calls. -/
theorem storebytes_inject_neutral {thr : Block} {m m' : Mem} {b : Block}
    {ofs : Int} {bytes : List Memval} (hs : storebytes m b ofs bytes = some m')
    (hneut : inject_neutral thr m) (hb : Pos.lt b thr)
    (hbytes : ListForall2 (memval_inject (flat_inj thr)) bytes bytes) :
    inject_neutral thr m' := by
  have hf : flat_inj thr b = some (b, 0) := by simp [flat_inj, hb]
  obtain ⟨n, hs₂, hmi⟩ :=
    storebytes_mapped_mem_inj hneut hs (flat_inj_no_overlap thr m) hf hbytes
  have hs₂' : storebytes m b ofs bytes = some n := by simpa using hs₂
  rw [hs] at hs₂'
  injection hs₂' with heq
  subst n
  exact hmi

/-- `Memory.Mem.unchanged_on_implies`. -/
theorem unchanged_on_implies (P Q : Block → Int → Prop) (m m' : Mem)
    (hunch : unchanged_on P m m')
    (himp : ∀ b ofs, Q b ofs → valid_block m b → P b ofs) :
    unchanged_on Q m m' := by
  constructor
  · exact hunch.unchanged_on_nextblock
  · intro b ofs k p hq hv
    exact hunch.unchanged_on_perm b ofs k p (himp b ofs hq hv) hv
  · intro b ofs hq hread
    exact hunch.unchanged_on_contents b ofs
      (himp b ofs hq (perm_valid_block m b ofs .Cur .Readable hread)) hread

/-! ## Remaining pointer-transport properties

These are the public Memory.v consequences used by external-call proofs.  The
underlying permission, injection, and alignment machinery is developed above;
the statements here package it at the pointer level. -/

/-- `Memory.Mem.valid_pointer_extends`. -/
theorem valid_pointer_extends {m₁ m₂ : Mem} (hext : «extends» m₁ m₂)
    {b : Block} {ofs : Int} (hp : valid_pointer m₁ b ofs = true) :
    valid_pointer m₂ b ofs = true := by
  rw [valid_pointer_valid_access] at hp ⊢
  exact valid_access_extends hext hp

/-- `Memory.Mem.weak_valid_pointer_extends`. -/
theorem weak_valid_pointer_extends {m₁ m₂ : Mem} (hext : «extends» m₁ m₂)
    {b : Block} {ofs : Int} (hp : weak_valid_pointer m₁ b ofs = true) :
    weak_valid_pointer m₂ b ofs = true := by
  rw [weak_valid_pointer_spec] at hp ⊢
  exact hp.elim (fun h => Or.inl (valid_pointer_extends hext h))
    (fun h => Or.inr (valid_pointer_extends hext h))

/-- Memory.v `Mem.address_inject'`: an injected valid access has an address
    whose machine-word addition agrees with mathematical addition. -/
theorem address_inject' {f : Val.Meminj} {m₁ m₂ : Mem}
    {chunk : MemoryChunk} {b₁ b₂ : Block} {ofs : Ptrofs} {delta : Int}
    (hinj : inject f m₁ m₂)
    (ha : valid_access m₁ chunk b₁ (POfs.unsigned ofs) .Nonempty)
    (hf : f b₁ = some (b₂, delta)) :
    POfs.unsigned (POfs.add ofs (POfs.repr delta)) =
      POfs.unsigned ofs + delta := by
  exact address_inject (f := f) (m₁ := m₁) (m₂ := m₂)
    (b₁ := b₁) (b₂ := b₂) (ofs := ofs) (delta := delta)
    (p := .Nonempty) hinj
    (ha.1 (POfs.unsigned ofs)
      (by have := size_chunk_pos chunk; constructor <;> omega)) hf

/-- `Memory.Mem.different_pointers_inject`. -/
theorem different_pointers_inject {f : Val.Meminj} {m m' : Mem}
    {b₁ b₂ b₁' b₂' : Block} {ofs₁ ofs₂ : Ptrofs}
    {delta₁ delta₂ : Int} (hinj : inject f m m') (hne : b₁ ≠ b₂)
    (hp₁ : valid_pointer m b₁ (POfs.unsigned ofs₁) = true)
    (hp₂ : valid_pointer m b₂ (POfs.unsigned ofs₂) = true)
    (hf₁ : f b₁ = some (b₁', delta₁))
    (hf₂ : f b₂ = some (b₂', delta₂)) :
    b₁' ≠ b₂' ∨
      POfs.unsigned (POfs.add ofs₁ (POfs.repr delta₁)) ≠
        POfs.unsigned (POfs.add ofs₂ (POfs.repr delta₂)) := by
  rw [valid_pointer_valid_access] at hp₁ hp₂
  rw [address_inject' hinj hp₁ hf₁, address_inject' hinj hp₂ hf₂]
  exact inject_no_overlap hinj hne hf₁ hf₂
    (perm_cur_max m b₁ _ .Nonempty
      (hp₁.1 _ (by simp only [size_chunk]; omega)))
    (perm_cur_max m b₂ _ .Nonempty
      (hp₂.1 _ (by simp only [size_chunk]; omega)))

/-- `Memory.Mem.disjoint_or_equal_inject`. -/
theorem disjoint_or_equal_inject {f : Val.Meminj} {m m' : Mem}
    {b₁ b₁' b₂ b₂' : Block} {delta₁ delta₂ ofs₁ ofs₂ sz : Int}
    (hinj : inject f m m')
    (hf₁ : f b₁ = some (b₁', delta₁))
    (hf₂ : f b₂ = some (b₂', delta₂))
    (hr₁ : range_perm m b₁ ofs₁ (ofs₁ + sz) .Max .Nonempty)
    (hr₂ : range_perm m b₂ ofs₂ (ofs₂ + sz) .Max .Nonempty)
    (_hsz : 0 < sz)
    (hsep : b₁ ≠ b₂ ∨ ofs₁ = ofs₂ ∨ ofs₁ + sz ≤ ofs₂ ∨
      ofs₂ + sz ≤ ofs₁) :
    b₁' ≠ b₂' ∨ ofs₁ + delta₁ = ofs₂ + delta₂ ∨
      ofs₁ + delta₁ + sz ≤ ofs₂ + delta₂ ∨
      ofs₂ + delta₂ + sz ≤ ofs₁ + delta₁ := by
  by_cases hb : b₁ = b₂
  · subst b₂
    have hpair : (b₁', delta₁) = (b₂', delta₂) :=
      Option.some.inj (hf₁.symm.trans hf₂)
    have hb' : b₁' = b₂' := congrArg Prod.fst hpair
    have hdelta : delta₁ = delta₂ := congrArg Prod.snd hpair
    subst b₂'
    subst delta₂
    right
    rcases hsep with hne | heq | hleft | hright
    · exact absurd rfl hne
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  · by_cases hb' : b₁' = b₂'
    · subst b₂'
      right
      by_cases hleft : ofs₁ + delta₁ + sz ≤ ofs₂ + delta₂
      · exact Or.inr (Or.inl hleft)
      · by_cases hright : ofs₂ + delta₂ + sz ≤ ofs₁ + delta₁
        · exact Or.inr (Or.inr hright)
        · exfalso
          let x := max (ofs₁ + delta₁) (ofs₂ + delta₂)
          have hp₁ : perm m b₁ (x - delta₁) .Max .Nonempty :=
            hr₁ (x - delta₁) (by dsimp [x]; omega)
          have hp₂ : perm m b₂ (x - delta₂) .Max .Nonempty :=
            hr₂ (x - delta₂) (by dsimp [x]; omega)
          rcases inject_no_overlap hinj hb hf₁ hf₂ hp₁ hp₂ with
            hblocks | hoffsets
          · exact hblocks rfl
          · apply hoffsets
            omega
    · exact Or.inl hb'

/-- `Memory.Mem.aligned_area_inject`. -/
theorem aligned_area_inject {f : Val.Meminj} {m m' : Mem}
    {b b' : Block} {ofs al sz delta : Int} (hinj : inject f m m')
    (hal : al = 1 ∨ al = 2 ∨ al = 4 ∨ al = 8) (hsz : 0 < sz)
    (halSz : al ∣ sz)
    (hr : range_perm m b ofs (ofs + sz) .Cur .Nonempty)
    (hofs : al ∣ ofs) (hf : f b = some (b', delta)) :
    al ∣ ofs + delta := by
  have hale : al ≤ sz := by
    rcases halSz with ⟨k, hk⟩
    rcases hal with rfl | rfl | rfl | rfl <;> omega
  have hmono := min_safe_alignment_mono al sz hale
  have halMin : min_safe_alignment al = al := by
    rcases hal with rfl | rfl | rfl | rfl <;> decide
  have hdelta : min_safe_alignment sz ∣ delta :=
    hinj.mi_inj.mi_align b b' delta ofs sz .Nonempty hf hsz
      (range_perm_max m b ofs (ofs + sz) .Cur .Nonempty hr)
  have halDelta : al ∣ delta := by
    rw [← halMin]
    exact Int.dvd_trans hmono hdelta
  exact Int.dvd_add hofs halDelta

/-- `Memory.Mem.storebytes_empty_inject`: empty byte stores at arbitrary
    source and target offsets preserve a complete memory injection. -/
theorem storebytes_empty_inject {f : Val.Meminj}
    {m₁ m₁' m₂ m₂' : Mem} {b₁ b₂ : Block} {ofs₁ ofs₂ : Int}
    (hinj : inject f m₁ m₂)
    (hs₁ : storebytes m₁ b₁ ofs₁ [] = some m₁')
    (hs₂ : storebytes m₂ b₂ ofs₂ [] = some m₂') :
    inject f m₁' m₂' := by
  have hmem : mem_inj f m₁' m₂' := by
    constructor
    · intro a₁ a₂ delta ofs k p hf hp
      apply perm_storebytes_1 m₂ b₂ ofs₂ [] m₂' hs₂
      apply hinj.mi_inj.mi_perm a₁ a₂ delta ofs k p hf
      exact perm_storebytes_2 m₁ b₁ ofs₁ [] m₁' hs₁ a₁ ofs k p hp
    · intro a₁ a₂ delta ofs sz p hf hsz hr
      apply hinj.mi_inj.mi_align a₁ a₂ delta ofs sz p hf hsz
      intro i hi
      exact perm_storebytes_2 m₁ b₁ ofs₁ [] m₁' hs₁
        a₁ i .Max p (hr i hi)
    · intro a₁ ofs a₂ delta hf hp
      have hp' := perm_storebytes_2 m₁ b₁ ofs₁ [] m₁' hs₁
        a₁ ofs .Cur .Readable hp
      have hbase := hinj.mi_inj.mi_memval a₁ ofs a₂ delta hf hp'
      rw [storebytes_mem_contents m₁ b₁ ofs₁ [] m₁' hs₁,
        storebytes_mem_contents m₂ b₂ ofs₂ [] m₂' hs₂]
      by_cases h₁ : a₁ = b₁ <;> by_cases h₂ : a₂ = b₂ <;>
        simpa [setN, PMap.gsspec, h₁, h₂] using hbase
  refine {
    mi_inj := hmem
    mi_freeblocks := ?_
    mi_mappedblocks := ?_
    mi_no_overlap := ?_
    mi_representable := ?_
    mi_perm_inv := ?_ }
  · intro b hnv
    apply hinj.mi_freeblocks b
    intro hv
    exact hnv (storebytes_valid_block_1 m₁ b₁ ofs₁ [] m₁' hs₁ b hv)
  · intro b b' delta hf
    exact storebytes_valid_block_1 m₂ b₂ ofs₂ [] m₂' hs₂ b'
      (hinj.mi_mappedblocks b b' delta hf)
  · intro a₁ a₁' delta₁ a₂ a₂' delta₂ ofs₁' ofs₂' hne hf₁ hf₂ hp₁ hp₂
    exact hinj.mi_no_overlap a₁ a₁' delta₁ a₂ a₂' delta₂ ofs₁' ofs₂'
      hne hf₁ hf₂
      (perm_storebytes_2 m₁ b₁ ofs₁ [] m₁' hs₁ _ _ _ _ hp₁)
      (perm_storebytes_2 m₁ b₁ ofs₁ [] m₁' hs₁ _ _ _ _ hp₂)
  · intro b b' delta ofs hf hp
    apply hinj.mi_representable b b' delta ofs hf
    rcases hp with hp | hp
    · exact Or.inl
        (perm_storebytes_2 m₁ b₁ ofs₁ [] m₁' hs₁ _ _ _ _ hp)
    · exact Or.inr
        (perm_storebytes_2 m₁ b₁ ofs₁ [] m₁' hs₁ _ _ _ _ hp)
  · intro a₁ ofs a₂ delta k p hf hp
    rcases hinj.mi_perm_inv a₁ ofs a₂ delta k p hf
        (perm_storebytes_2 m₂ b₂ ofs₂ [] m₂' hs₂ _ _ _ _ hp) with
      hpold | hn
    · exact Or.inl
        (perm_storebytes_1 m₁ b₁ ofs₁ [] m₁' hs₁ _ _ _ _ hpold)
    · exact Or.inr fun hpnew => hn
        (perm_storebytes_2 m₁ b₁ ofs₁ [] m₁' hs₁ _ _ _ _ hpnew)

end Mem

end LCC
