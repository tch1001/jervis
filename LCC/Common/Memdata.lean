/-
  LCC — Lean C Compiler
  Port of CompCert `common/Memdata.v` — in-memory representation of values:
  sizes and natural alignments of memory chunks, memory quantities, and the
  encoding and decoding of integers into lists of bytes.

  Conventions:
  - Coq `Z` → Lean `Int`; Coq `nat` → Lean `Nat`.
  - Coq `byte` (module `Byte` of Integers.v, machine integers at wordsize 8)
    → `LCC.Byte := BitVec 8`; `Byte.repr` → `BitVec.ofInt 8`,
    `Byte.unsigned b` → `(b.toNat : Int)`.
  - `two_p (Z.of_nat n * 8)` → `(2 ^ (n * 8) : Int)` with `n : Nat`.
  - `Zbits.eqmod (two_p k) x y` → `x % 2 ^ k = y % 2 ^ k` (the `eqmod`
    machinery is not ported; cf. LCC/Lib/Integers.lean).
-/
import LCC.Common.AST

namespace LCC

/-! ## Architecture parameters (continued)

  Memdata.v additionally consumes `Archi.big_endian`, `Archi.align_int64`
  and `Archi.align_float64` from the per-target `Archi` module
  (`x86/Archi.v` for our x86-64 target).
  TODO(archi): move to a dedicated `LCC/Archi.lean` once target
  configuration is ported (cf. the `Archi` section of LCC/Common/AST.lean);
  keep proofs below insensitive to the values where cheap. -/
namespace Archi

/-- `Archi.big_endian`: x86 is little-endian. -/
def big_endian : Bool := false

/-- `Archi.align_int64`: natural alignment of 64-bit integers (x86-64 ABI). -/
def align_int64 : Int := 8

/-- `Archi.align_float64`: natural alignment of 64-bit floats (x86-64 ABI). -/
def align_float64 : Int := 8

end Archi

/-! ## Properties of memory chunks

  Memory reads and writes are performed by quantities called memory chunks,
  encoding the type, size and signedness of the chunk being addressed. -/

open MemoryChunk

/-- `Memdata.size_chunk`: the size in bytes of a memory chunk. -/
def size_chunk : MemoryChunk → Int
  | Mbool => 1
  | Mint8signed => 1
  | Mint8unsigned => 1
  | Mint16signed => 2
  | Mint16unsigned => 2
  | Mint32 => 4
  | Mint64 => 8
  | Mfloat32 => 4
  | Mfloat64 => 8
  | Many32 => 4
  | Many64 => 8

/-- `Memdata.size_chunk_pos`. -/
theorem size_chunk_pos (chunk : MemoryChunk) : size_chunk chunk > 0 := by
  cases chunk <;> decide

/-- `Memdata.size_chunk_nat`: the size of a chunk, as a `Nat`. -/
def size_chunk_nat (chunk : MemoryChunk) : Nat :=
  (size_chunk chunk).toNat

/-- `Memdata.size_chunk_conv`. -/
theorem size_chunk_conv (chunk : MemoryChunk) :
    size_chunk chunk = (size_chunk_nat chunk : Int) := by
  cases chunk <;> rfl

/-- `Memdata.size_chunk_nat_pos` (Coq: `exists n, size_chunk_nat chunk = S n`). -/
theorem size_chunk_nat_pos (chunk : MemoryChunk) :
    ∃ n, size_chunk_nat chunk = n + 1 := by
  cases chunk <;> first
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨7, rfl⟩

/-- `Memdata.size_chunk_Mptr`. -/
theorem size_chunk_Mptr : size_chunk Mptr = if Archi.ptr64 then 8 else 4 := by
  unfold Mptr; cases Archi.ptr64 <;> rfl

/-- `Memdata.align_chunk`: the natural alignment of a memory chunk.
    Memory reads and writes must respect alignment constraints: the byte
    offset of the location being addressed should be an exact multiple of
    the natural alignment for the chunk being addressed. We follow the
    ABI prescriptions in this definition. -/
def align_chunk : MemoryChunk → Int
  | Mbool => 1
  | Mint8signed => 1
  | Mint8unsigned => 1
  | Mint16signed => 2
  | Mint16unsigned => 2
  | Mint32 => 4
  | Mint64 => Archi.align_int64
  | Mfloat32 => 4
  | Mfloat64 => Archi.align_float64
  | Many32 => 4
  | Many64 => max Archi.align_int64 Archi.align_float64

/-- `Memdata.align_chunk_pos`. -/
theorem align_chunk_pos (chunk : MemoryChunk) : align_chunk chunk > 0 := by
  cases chunk <;> decide

/-- `Memdata.align_chunk_Mptr`. -/
theorem align_chunk_Mptr : align_chunk Mptr = if Archi.ptr64 then 8 else 4 := by
  unfold Mptr; cases Archi.ptr64 <;> rfl

/-- `Memdata.align_size_chunk_divides`. -/
theorem align_size_chunk_divides (chunk : MemoryChunk) :
    align_chunk chunk ∣ size_chunk chunk := by
  cases chunk <;> exact ⟨1, by decide⟩

/-- `Memdata.align_le_divides`. -/
theorem align_le_divides (chunk1 chunk2 : MemoryChunk)
    (h : align_chunk chunk1 ≤ align_chunk chunk2) :
    align_chunk chunk1 ∣ align_chunk chunk2 := by
  cases chunk1 <;> cases chunk2 <;>
    first
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
      | exact ⟨4, by decide⟩
      | exact ⟨8, by decide⟩
      | exact absurd h (by decide)

/-- `Memdata.align_chunk_max`: every chunk alignment divides 8. -/
theorem align_chunk_max (chunk : MemoryChunk) : align_chunk chunk ∣ 8 := by
  cases chunk <;>
    first
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
      | exact ⟨4, by decide⟩
      | exact ⟨8, by decide⟩

/-- `Memdata.min_safe_alignment`: given the size `sz` of a block, the
    minimum alignment that guarantees that all valid memory accesses in
    the block have at least this alignment. -/
def min_safe_alignment (sz : Int) : Int :=
  if sz < 2 then 1
  else if sz < 4 then 2
  else if sz < 8 then 4 else 8

/-- `Memdata.min_safe_alignment_pos`. -/
theorem min_safe_alignment_pos (sz : Int) : min_safe_alignment sz > 0 := by
  unfold min_safe_alignment
  repeat' split
  all_goals decide

/-- `Memdata.min_safe_alignment_sound`. -/
theorem min_safe_alignment_sound (sz : Int) (chunk : MemoryChunk)
    (h : size_chunk chunk ≤ sz) :
    align_chunk chunk ∣ min_safe_alignment sz := by
  unfold min_safe_alignment
  repeat' split
  all_goals cases chunk <;>
    first
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
      | exact ⟨4, by decide⟩
      | exact ⟨8, by decide⟩
      | (simp only [size_chunk] at h; omega)

/-- `Memdata.min_safe_alignment_8`. -/
theorem min_safe_alignment_8 (sz : Int) : min_safe_alignment sz ∣ 8 := by
  unfold min_safe_alignment
  repeat' split
  all_goals first
    | exact ⟨1, by decide⟩
    | exact ⟨2, by decide⟩
    | exact ⟨4, by decide⟩
    | exact ⟨8, by decide⟩

/-- `Memdata.min_safe_alignment_mono`. -/
theorem min_safe_alignment_mono (sz1 sz2 : Int) (h : sz1 ≤ sz2) :
    min_safe_alignment sz1 ∣ min_safe_alignment sz2 := by
  unfold min_safe_alignment
  repeat' split
  all_goals first
    | exact ⟨1, by decide⟩
    | exact ⟨2, by decide⟩
    | exact ⟨4, by decide⟩
    | exact ⟨8, by decide⟩
    | omega

/-! ## Memory quantities

  Memory quantities are a coarser variant of memory chunks, used to
  represent the size of a pointer (32 or 64 bits). -/

/-- `Memdata.quantity`. `quantity_eq` is the derived `DecidableEq`. -/
inductive Quantity : Type where
  | Q32
  | Q64
  deriving DecidableEq, Repr, Inhabited

/-- `Memdata.size_quantity_nat`. -/
def size_quantity_nat : Quantity → Nat
  | .Q32 => 4
  | .Q64 => 8

/-- `Memdata.size_quantity_nat_pos` (Coq: `exists n, ... = S n`). -/
theorem size_quantity_nat_pos (q : Quantity) :
    ∃ n, size_quantity_nat q = n + 1 := by
  cases q
  · exact ⟨3, rfl⟩
  · exact ⟨7, rfl⟩

/-! ## Encoding and decoding integers

  We define functions to convert between integers and lists of bytes of a
  given length. -/

/-- `Memdata.bytes_of_int`: the `n` low-order bytes of `x`, little-endian
    (Coq: `Byte.repr x :: bytes_of_int m (x / 256)`). -/
def bytes_of_int : Nat → Int → List Byte
  | 0, _ => []
  | m + 1, x => BitVec.ofInt 8 x :: bytes_of_int m (x / 256)

/-- `Memdata.int_of_bytes`: little-endian recomposition
    (Coq: `Byte.unsigned b + int_of_bytes l' * 256`). -/
def int_of_bytes : List Byte → Int
  | [] => 0
  | b :: l' => (b.toNat : Int) + int_of_bytes l' * 256

/-- `Memdata.rev_if_be`: put a little-endian byte list in memory order. -/
def rev_if_be (l : List Byte) : List Byte :=
  if Archi.big_endian then l.reverse else l

/-- `Memdata.encode_int`. -/
def encode_int (sz : Nat) (x : Int) : List Byte :=
  rev_if_be (bytes_of_int sz x)

/-- `Memdata.decode_int`. -/
def decode_int (b : List Byte) : Int :=
  int_of_bytes (rev_if_be b)

/-! ### Length properties -/

/-- `Memdata.length_bytes_of_int`. -/
theorem length_bytes_of_int (n : Nat) (x : Int) :
    (bytes_of_int n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ m ih => simp [bytes_of_int, ih]

/-- `Memdata.rev_if_be_length`. -/
theorem rev_if_be_length (l : List Byte) :
    (rev_if_be l).length = l.length := by
  unfold rev_if_be
  cases Archi.big_endian <;> simp

/-- `Memdata.encode_int_length`. -/
theorem encode_int_length (sz : Nat) (x : Int) :
    (encode_int sz x).length = sz := by
  unfold encode_int
  rw [rev_if_be_length, length_bytes_of_int]

/-! ### Decoding after encoding -/

/-- `(2 : Int) ^ n > 0` (helper; Coq: `two_p_gt_ZERO`). -/
private theorem two_pow_pos (n : Nat) : (0 : Int) < 2 ^ n := by
  induction n with
  | zero => decide
  | succ m ih => rw [Int.pow_succ]; omega

/-- Helper (Coq: `two_p_is_exp`): `(2 : Int) ^ (m + n) = 2 ^ m * 2 ^ n`. -/
private theorem two_pow_add (m n : Nat) :
    (2 : Int) ^ (m + n) = 2 ^ m * 2 ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Int.pow_zero, Int.mul_one]
  | succ k ih =>
    rw [← Nat.add_assoc, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

/-- Helper: peel one byte off the exponent. -/
private theorem two_pow_succ8 (m : Nat) :
    (2 : Int) ^ ((m + 1) * 8) = 256 * 2 ^ (m * 8) := by
  have e : (m + 1) * 8 = 8 + m * 8 := by omega
  rw [e, two_pow_add, show (2 : Int) ^ 8 = 256 from by decide]

/-- Helper (Coq: `Byte.Z_mod_modulus_eq` at the use site):
    `Byte.unsigned (Byte.repr x) = x mod 256`. -/
private theorem toNat_ofInt_byte (x : Int) :
    ((BitVec.ofInt 8 x).toNat : Int) = x % 256 := by
  rw [BitVec.toNat_ofInt]
  rw [show (((2 : Nat) ^ 8 : Nat) : Int) = 256 from by decide]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg x (by decide : (256 : Int) ≠ 0))]

/-- Helper for `emod_recombine`, stated over abstract quotients and
    remainders so that `omega` sees a purely linear problem. -/
private theorem emod_recombine_aux (a b x q r s t : Int)
    (ha : 0 < a) (hb : 0 < b)
    (h1 : r + a * q = x) (h2 : s + b * t = q)
    (h3 : 0 ≤ r) (h4 : r < a) (h5 : 0 ≤ s) (h6 : s < b) :
    x % (a * b) = r + a * s := by
  have hx : x = r + a * s + (a * b) * t := by
    rw [← h1, ← h2, Int.mul_add, ← Int.mul_assoc, ← Int.add_assoc]
  have hub : a * s ≤ a * b - a := by
    have h7 : 0 ≤ a * (b - 1 - s) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub, Int.mul_sub, Int.mul_one] at h7
    omega
  have hnn : 0 ≤ a * s := Int.mul_nonneg (by omega) h5
  rw [hx, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Helper (Coq: `Zbits.Zmod_recombine`): decompose a modulus into two
    factors. -/
private theorem emod_recombine (x a b : Int) (ha : 0 < a) (hb : 0 < b) :
    x % (a * b) = x % a + a * (x / a % b) :=
  emod_recombine_aux a b x (x / a) (x % a) (x / a % b) (x / a / b) ha hb
    (Int.emod_add_mul_ediv x a) (Int.emod_add_mul_ediv (x / a) b)
    (Int.emod_nonneg x (by omega)) (Int.emod_lt_of_pos x ha)
    (Int.emod_nonneg (x / a) (by omega)) (Int.emod_lt_of_pos (x / a) hb)

/-- `Memdata.int_of_bytes_of_int`:
    `int_of_bytes (bytes_of_int n x) = x mod 2^(n*8)`. -/
theorem int_of_bytes_of_int (n : Nat) (x : Int) :
    int_of_bytes (bytes_of_int n x) = x % 2 ^ (n * 8) := by
  induction n generalizing x with
  | zero =>
    simp only [bytes_of_int, int_of_bytes, Nat.zero_mul, Int.pow_zero,
      Int.emod_one]
  | succ m ih =>
    simp only [bytes_of_int, int_of_bytes, ih, toNat_ofInt_byte]
    rw [two_pow_succ8]
    have h := emod_recombine x 256 (2 ^ (m * 8)) (by decide) (two_pow_pos _)
    omega

/-- `Memdata.rev_if_be_involutive`. -/
theorem rev_if_be_involutive (l : List Byte) : rev_if_be (rev_if_be l) = l := by
  unfold rev_if_be
  cases Archi.big_endian <;> simp

/-- `Memdata.decode_encode_int`:
    `decode_int (encode_int n x) = x mod 2^(n*8)`. -/
theorem decode_encode_int (n : Nat) (x : Int) :
    decode_int (encode_int n x) = x % 2 ^ (n * 8) := by
  unfold decode_int encode_int
  rw [rev_if_be_involutive]
  exact int_of_bytes_of_int n x

/-- `Memdata.decode_encode_int_1`. -/
theorem decode_encode_int_1 (x : Int32) :
    I32.repr (decode_int (encode_int 1 (I32.unsigned x))) = I32.zero_ext 8 x := by
  rw [decode_encode_int, ← I32.repr_unsigned (I32.zero_ext 8 x),
    I32.zero_ext_mod]

/-- `Memdata.decode_encode_int_2`. -/
theorem decode_encode_int_2 (x : Int32) :
    I32.repr (decode_int (encode_int 2 (I32.unsigned x))) = I32.zero_ext 16 x := by
  rw [decode_encode_int, ← I32.repr_unsigned (I32.zero_ext 16 x),
    I32.zero_ext_mod]

/-- `Memdata.decode_encode_int_4`. -/
theorem decode_encode_int_4 (x : Int32) :
    I32.repr (decode_int (encode_int 4 (I32.unsigned x))) = x := by
  rw [decode_encode_int]
  have h := I32.unsigned_range x
  rw [show (2 : Int) ^ (4 * 8) = I32.modulus from by decide,
    Int.emod_eq_of_lt h.1 h.2]
  exact I32.repr_unsigned x

/-- `Memdata.decode_encode_int_8`. -/
theorem decode_encode_int_8 (x : Int64) :
    I64.repr (decode_int (encode_int 8 (I64.unsigned x))) = x := by
  rw [decode_encode_int]
  have h := I64.unsigned_range x
  rw [show (2 : Int) ^ (8 * 8) = I64.modulus from by decide,
    Int.emod_eq_of_lt h.1 h.2]
  exact I64.repr_unsigned x

/-! ### A length-`n` encoding depends only on the low `8*n` bits -/

/-- `Memdata.bytes_of_int_mod` (the Coq hypothesis
    `eqmod (two_p (Z.of_nat n * 8)) x y` is stated as equality of
    residues). -/
theorem bytes_of_int_mod (n : Nat) (x y : Int)
    (h : x % 2 ^ (n * 8) = y % 2 ^ (n * 8)) :
    bytes_of_int n x = bytes_of_int n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ m ih =>
    rw [two_pow_succ8] at h
    have hpos := two_pow_pos (m * 8)
    have hx := emod_recombine x 256 (2 ^ (m * 8)) (by decide) hpos
    have hy := emod_recombine y 256 (2 ^ (m * 8)) (by decide) hpos
    have hnx : 0 ≤ x % 256 := Int.emod_nonneg x (by decide)
    have hny : 0 ≤ y % 256 := Int.emod_nonneg y (by decide)
    have hbx : x % 256 < 256 := Int.emod_lt_of_pos x (by decide)
    have hby : y % 256 < 256 := Int.emod_lt_of_pos y (by decide)
    have hdx : 0 ≤ x / 256 % 2 ^ (m * 8) := Int.emod_nonneg _ (by omega)
    have hdy : 0 ≤ y / 256 % 2 ^ (m * 8) := Int.emod_nonneg _ (by omega)
    have hux : x / 256 % 2 ^ (m * 8) < 2 ^ (m * 8) := Int.emod_lt_of_pos _ hpos
    have huy : y / 256 % 2 ^ (m * 8) < 2 ^ (m * 8) := Int.emod_lt_of_pos _ hpos
    have h256 : x % 256 = y % 256 := by omega
    have hdiv : x / 256 % 2 ^ (m * 8) = y / 256 % 2 ^ (m * 8) := by omega
    simp only [bytes_of_int]
    have hhead : BitVec.ofInt 8 x = BitVec.ofInt 8 y := by
      apply BitVec.eq_of_toNat_eq
      have hx8 := toNat_ofInt_byte x
      have hy8 := toNat_ofInt_byte y
      omega
    rw [hhead, ih _ _ hdiv]

/-- `Memdata.encode_int_8_mod`. -/
theorem encode_int_8_mod (x y : Int) (h : x % 2 ^ 8 = y % 2 ^ 8) :
    encode_int 1 x = encode_int 1 y := by
  unfold encode_int
  exact congrArg _ (bytes_of_int_mod 1 x y h)

/-- `Memdata.encode_int_16_mod`. -/
theorem encode_int_16_mod (x y : Int) (h : x % 2 ^ 16 = y % 2 ^ 16) :
    encode_int 2 x = encode_int 2 y := by
  unfold encode_int
  exact congrArg _ (bytes_of_int_mod 2 x y h)

/-! ## Breaking integer encodings apart

  Memdata.v proves these in its final section "Breaking 64-bit memory
  accesses into two 32-bit accesses"; the `val`-independent lemmas are
  ported here. -/

/-- `Memdata.int_of_bytes_append`. -/
theorem int_of_bytes_append (l2 l1 : List Byte) :
    int_of_bytes (l1 ++ l2) =
      int_of_bytes l1 + int_of_bytes l2 * 2 ^ (l1.length * 8) := by
  induction l1 with
  | nil =>
    simp only [List.nil_append, int_of_bytes, List.length_nil, Nat.zero_mul,
      Int.pow_zero, Int.mul_one, Int.zero_add]
  | cons b l1 ih =>
    simp only [List.cons_append, int_of_bytes, ih, List.length_cons]
    rw [two_pow_succ8, Int.add_mul, Int.mul_comm 256 (2 ^ (l1.length * 8)),
      ← Int.mul_assoc]
    omega

/-- `Memdata.int_of_bytes_range`. -/
theorem int_of_bytes_range (l : List Byte) :
    0 ≤ int_of_bytes l ∧ int_of_bytes l < 2 ^ (l.length * 8) := by
  induction l with
  | nil =>
    simp only [int_of_bytes, List.length_nil, Nat.zero_mul, Int.pow_zero]
    omega
  | cons b l ih =>
    simp only [int_of_bytes, List.length_cons]
    rw [two_pow_succ8]
    have hb : b.toNat < 256 := by
      have h := b.isLt
      rw [show (2 : Nat) ^ 8 = 256 from by decide] at h
      exact h
    omega

/-- `Memdata.bytes_of_int_append`. -/
theorem bytes_of_int_append (n2 : Nat) (x2 : Int) (n1 : Nat) (x1 : Int)
    (h : 0 ≤ x1 ∧ x1 < 2 ^ (n1 * 8)) :
    bytes_of_int (n1 + n2) (x1 + x2 * 2 ^ (n1 * 8)) =
      bytes_of_int n1 x1 ++ bytes_of_int n2 x2 := by
  induction n1 generalizing x1 with
  | zero =>
    obtain ⟨h1, h2⟩ := h
    simp only [Nat.zero_mul, Int.pow_zero] at h2 ⊢
    have hx1 : x1 = 0 := by omega
    subst hx1
    simp only [Nat.zero_add, bytes_of_int, List.nil_append, Int.mul_one,
      Int.zero_add]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := h
    rw [two_pow_succ8] at h2 ⊢
    have hpos := two_pow_pos (m * 8)
    rw [show m + 1 + n2 = (m + n2) + 1 from by omega]
    have harg : x1 + x2 * (256 * 2 ^ (m * 8)) =
        x1 + x2 * 2 ^ (m * 8) * 256 := by
      rw [Int.mul_comm 256 (2 ^ (m * 8)), ← Int.mul_assoc]
    rw [harg]
    simp only [bytes_of_int, List.cons_append]
    have hhead : BitVec.ofInt 8 (x1 + x2 * 2 ^ (m * 8) * 256) =
        BitVec.ofInt 8 x1 := by
      apply BitVec.eq_of_toNat_eq
      have hm : (x1 + x2 * 2 ^ (m * 8) * 256) % 256 = x1 % 256 := by
        rw [Int.mul_comm (x2 * 2 ^ (m * 8)) 256, Int.add_mul_emod_self_left]
      have ha := toNat_ofInt_byte (x1 + x2 * 2 ^ (m * 8) * 256)
      have hb := toNat_ofInt_byte x1
      omega
    have htail : (x1 + x2 * 2 ^ (m * 8) * 256) / 256 =
        x1 / 256 + x2 * 2 ^ (m * 8) :=
      Int.add_mul_ediv_right x1 (x2 * 2 ^ (m * 8)) (by decide)
    have hdivb : 0 ≤ x1 / 256 ∧ x1 / 256 < 2 ^ (m * 8) := by
      have hq := Int.emod_add_mul_ediv x1 256
      have hr1 : 0 ≤ x1 % 256 := Int.emod_nonneg x1 (by decide)
      have hr2 : x1 % 256 < 256 := Int.emod_lt_of_pos x1 (by decide)
      omega
    rw [hhead, htail, ih (x1 / 256) hdivb]

/-- `Memdata.bytes_of_int64`: split the 8-byte encoding of a 64-bit
    integer into the encodings of its 32-bit halves. -/
theorem bytes_of_int64 (i : Int64) :
    bytes_of_int 8 (I64.unsigned i) =
      bytes_of_int 4 (I32.unsigned (I64.loword i)) ++
      bytes_of_int 4 (I32.unsigned (I64.hiword i)) := by
  have e32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have hlo : I32.unsigned (I64.loword i) = (i.toNat : Int) % 4294967296 := by
    show ((BitVec.setWidth 32 i).toNat : Int) = (i.toNat : Int) % 4294967296
    rw [BitVec.toNat_setWidth, e32]
    omega
  have hhi : I32.unsigned (I64.hiword i) = (i.toNat : Int) / 4294967296 := by
    show ((BitVec.setWidth 32 (i >>> (32 : Nat))).toNat : Int) =
      (i.toNat : Int) / 4294967296
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, e32]
    have hb := i.isLt
    rw [e64] at hb
    omega
  have hpow : (2 : Int) ^ (4 * 8) = 4294967296 := by decide
  have hbound : 0 ≤ I32.unsigned (I64.loword i) ∧
      I32.unsigned (I64.loword i) < 2 ^ (4 * 8) := by
    rw [hlo, hpow]
    omega
  have key := bytes_of_int_append 4 (I32.unsigned (I64.hiword i)) 4
    (I32.unsigned (I64.loword i)) hbound
  have earg : I64.unsigned i =
      I32.unsigned (I64.loword i) +
      I32.unsigned (I64.hiword i) * 2 ^ (4 * 8) := by
    rw [hlo, hhi, hpow]
    show (i.toNat : Int) = _
    omega
  exact (congrArg (bytes_of_int 8) earg).trans key

-- TODO(values): the remainder of Memdata.v depends on `val`
-- (LCC/Common/Values.lean): `memval`, `inj_bytes`/`proj_bytes`,
-- `inj_value`/`proj_value`, `encode_val`/`decode_val` and their
-- properties, `memval_inject`, and the 64-bit access-splitting theorems
-- `decode_val_int64`/`encode_val_int64`.

end LCC
