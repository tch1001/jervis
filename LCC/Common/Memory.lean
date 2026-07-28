/-
  LCC — Lean C Compiler
  Port of CompCert `common/Memory.v` (part 1) — the memory model used in
  the dynamic semantics of all languages of the compiler: the type `Mem`
  of memory states, the basic operations (`load`, `store`, `alloc`,
  `free`, ...) and their properties up to (but not including) the
  injection/extension sections.

  Also contains, pending a proper home:
  - `ZMap` (total maps over `Int` keys) from lib/Maps.v — TODO(maps);
  - a minimal fragment of lib/Intv.v — TODO(intv);
  - `Permission`/`PermKind`/`perm_order` from common/Memtype.v.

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

namespace LCC

/-! ## `ZIndexed` and `ZMap` (lib/Maps.v)

  CompCert's `ZMap` is a total map keyed by `Z`, obtained by injecting
  `Z` into `positive` (`ZIndexed.index`) and reusing `PMap`.
  TODO(maps): move `ZIndexed`/`ZMap` to LCC/Lib/Maps.lean. -/

namespace ZIndexed

/-- `ZIndexed.t := Z`. -/
abbrev t := Int

/-- Helper: `Pos.ofNat` denotes correctly on strictly positive naturals
    (not in Positive.lean yet; used only for `index_inj`). -/
theorem toNat_ofNat_succ (n : Nat) : (Pos.ofNat (n + 1)).toNat = n + 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    show (Pos.succ (Pos.ofNat (m + 1))).toNat = m + 2
    rw [Pos.toNat_succ, ih]

/-- Helper: injectivity of `Pos.ofNat` on strictly positive naturals. -/
theorem ofNat_succ_inj (n m : Nat) (h : Pos.ofNat (n + 1) = Pos.ofNat (m + 1)) :
    n = m := by
  have := congrArg Pos.toNat h
  rw [toNat_ofNat_succ, toNat_ofNat_succ] at this
  omega

/-- `ZIndexed.index`: the standard injection of `Z` into `positive`
    (`0 ↦ xH`, `+n ↦ xO n`, `-n ↦ xI n`). -/
def index : Int → Pos
  | .ofNat 0 => .xH
  | .ofNat (n + 1) => .xO (Pos.ofNat (n + 1))
  | .negSucc n => .xI (Pos.ofNat (n + 1))

/-- `ZIndexed.index_inj`. -/
theorem index_inj (x y : Int) : index x = index y → x = y :=
  match x, y with
  | .ofNat 0, .ofNat 0 => fun _ => rfl
  | .ofNat 0, .ofNat (_ + 1) => fun h => absurd h (by simp [index])
  | .ofNat 0, .negSucc _ => fun h => absurd h (by simp [index])
  | .ofNat (_ + 1), .ofNat 0 => fun h => absurd h (by simp [index])
  | .ofNat (n + 1), .ofNat (m + 1) => fun h => by
    simp only [index, Pos.xO.injEq] at h
    rw [ofNat_succ_inj n m h]
  | .ofNat (_ + 1), .negSucc _ => fun h => absurd h (by simp [index])
  | .negSucc _, .ofNat 0 => fun h => absurd h (by simp [index])
  | .negSucc _, .ofNat (_ + 1) => fun h => absurd h (by simp [index])
  | .negSucc n, .negSucc m => fun h => by
    simp only [index, Pos.xI.injEq] at h
    rw [ofNat_succ_inj n m h]

end ZIndexed

/-! ### `ZMap`: total maps over `Z` keys (lib/Maps.v `Module ZMap`),
    implemented as `PMap` through the injection `ZIndexed.index`.
    TODO(maps): move to LCC/Lib/Maps.lean. -/

namespace ZMap

universe u

variable {A : Type u}

/-- `ZMap.elt`. -/
abbrev elt := Int

/-- `ZMap.t`. -/
abbrev t (A : Type u) : Type u := PMap.t A

/-- `ZMap.init`. -/
def init (x : A) : t A := PMap.init x

/-- `ZMap.get`. -/
def get (i : Int) (m : t A) : A := PMap.get (ZIndexed.index i) m

/-- `ZMap.set`. -/
def set (i : Int) (x : A) (m : t A) : t A := PMap.set (ZIndexed.index i) x m

/-- `ZMap.gi`. -/
@[simp] theorem gi (i : Int) (x : A) : get i (init x) = x := rfl

/-- `ZMap.gss`. -/
theorem gss (i : Int) (x : A) (m : t A) : get i (set i x m) = x :=
  PMap.gss _ _ _

/-- `ZMap.gso`. -/
theorem gso (i j : Int) (x : A) (m : t A) (h : i ≠ j) :
    get i (set j x m) = get i m :=
  PMap.gso _ _ _ _ (fun hc => h (ZIndexed.index_inj i j hc))

/-- `ZMap.gsspec`. -/
theorem gsspec (i j : Int) (x : A) (m : t A) :
    get i (set j x m) = if i = j then x else get i m := by
  by_cases e : i = j
  · subst e; simp [gss]
  · simp [e, gso i j x m e]

/-- `ZMap.set2` (cf. `PMap.set2`). -/
theorem set2 (i : Int) (x y : A) (m : t A) :
    set i y (set i x m) = set i y m :=
  PMap.set2 _ _ _ _

end ZMap

/-! ## Intervals (lib/Intv.v, minimal fragment)

  Memory.v states a few lemmas in terms of `Intv.disjoint`.
  TODO(intv): port lib/Intv.v in full to LCC/Lib/Intv.lean. -/

namespace Intv

/-- `Intv.In`: membership in a half-open interval `[fst i, snd i)`. -/
def In (x : Int) (i : Int × Int) : Prop := i.1 ≤ x ∧ x < i.2

/-- `Intv.disjoint`. -/
def disjoint (i j : Int × Int) : Prop := ∀ x, In x i → ¬ In x j

/-- `Intv.disjoint_range`. -/
theorem disjoint_range (i j : Int × Int) (h : i.2 ≤ j.1 ∨ j.2 ≤ i.1) :
    disjoint i j := by
  intro x h1 h2
  unfold In at h1 h2
  omega

end Intv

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
  cases chunk <;> exact decode_val_cast _ _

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
    exact Option.noConfusion h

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
    exact Option.noConfusion STORE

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

/-- Memory.v `Mem.load_store_similar`.

    TODO(flocq): carries the `Float.of_to_bits`/`Float32.of_to_bits`
    hypotheses of `Memdata.decode_encode_val_general`; drop them once
    the Flocq bit-level round-trips land (cf. LCC/Common/Memdata.lean). -/
theorem load_store_similar
    (hf64 : ∀ f : Float, Float.of_bits (Float.to_bits f) = f)
    (hf32 : ∀ f : Float32', Float32'.of_bits (Float32'.to_bits f) = f)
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
  exact decode_encode_val_general hf64 hf32 v chunk chunk'

/-- Memory.v `Mem.load_store_similar_2`. TODO(flocq): hypotheses as in
    `load_store_similar`. -/
theorem load_store_similar_2
    (hf64 : ∀ f : Float, Float.of_bits (Float.to_bits f) = f)
    (hf32 : ∀ f : Float32', Float32'.of_bits (Float32'.to_bits f) = f)
    (chunk' : MemoryChunk)
    (hsz : size_chunk chunk' = size_chunk chunk)
    (hal : align_chunk chunk' ≤ align_chunk chunk)
    (hty : type_of_chunk chunk' = type_of_chunk chunk) :
    load chunk' m2 b ofs = some (Val.load_result chunk' v) := by
  obtain ⟨v', A, B⟩ :=
    load_store_similar chunk m1 b ofs v m2 STORE hf64 hf32 chunk' hsz hal
  rw [A]
  exact congrArg some
    (decode_encode_val_similar v chunk chunk' v' hty.symm hsz.symm B)

/-- Memory.v `Mem.load_store_same`. TODO(flocq): hypotheses as in
    `load_store_similar`. -/
theorem load_store_same
    (hf64 : ∀ f : Float, Float.of_bits (Float.to_bits f) = f)
    (hf32 : ∀ f : Float32', Float32'.of_bits (Float32'.to_bits f) = f) :
    load chunk m2 b ofs = some (Val.load_result chunk v) :=
  load_store_similar_2 chunk m1 b ofs v m2 STORE hf64 hf32 chunk rfl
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
    exact Option.noConfusion h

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
          rw [← hget]
          exact getN_in _ ofs sz' (ofs' + 1) ⟨by omega, by omega⟩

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
  cases DEC with
  | b b1 mvl0 v0 hv hrest => exact False.elim hv
  | f v0 q i mvl0 hchunk' hq' hsz' hrest' =>
    rename_i heq
    -- `heq : Val.load_result chunk' v0 = Vptr v_b v_o` (index equation)
    rcases CASES with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · -- same offset: the fragment heads coincide
      subst hA
      cases ENC with
      | b b1 mvl1 hv hrest => exact Memval.noConfusion hB
      | u mvl1 hrest => exact Memval.noConfusion hB
      | f qe ie mvl1 hchunk hqe hsze hreste =>
        obtain ⟨hveq, hqeq, hieq⟩ := Memval.Fragment.inj hB
        subst hveq
        have hvp : v = Vptr v_b v_o := by
          rcases hchunk' with rfl | rfl | rfl | rfl <;>
            cases v <;>
            simp_all [Val.load_result, Archi.ptr64]
        refine Or.inl ⟨hvp, ?_, rfl, rfl⟩
        exact compat_pointer_chunks_true chunk chunk' hchunk hchunk'
          (by rw [← hqe, ← hqeq]; exact hq')
    · -- load strictly above the store: mv1' is a continuation fragment
      exfalso
      cases ENC with
      | f qe ie mvl1 hchunk hqe hsze hreste =>
        obtain ⟨j, hj, hjne⟩ := hreste mv1' hB
        obtain ⟨hveq, hqeq, hieq⟩ := Memval.Fragment.inj hj
        subst hqeq hieq
        exact hjne hsz'
      | b b1 mvl1 hv hrest =>
        obtain ⟨b2, hb2⟩ := hrest mv1' hB
        exact Memval.noConfusion hb2
      | u mvl1 hrest => exact Memval.noConfusion (hrest mv1' hB)
    · -- load strictly below the store: mv1 is a continuation fragment
      exfalso
      obtain ⟨j, hj, hjne⟩ := hrest' mv1 hB
      subst hj
      cases ENC with
      | f qe ie mvl1 hchunk hqe hsze hreste => exact hjne hsze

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

end Mem

end LCC
