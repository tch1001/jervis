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
import LCC.Common.Values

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
    (ha : 0 < a) (_hb : 0 < b)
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

/-! ## Memory values

  A "memory value" is a byte-sized quantity that describes the current
  content of a memory cell. It can be either:
  - a concrete 8-bit integer;
  - a byte-sized fragment of an opaque value;
  - the special constant `Undef` that represents uninitialized memory. -/

/-- `Memdata.memval`: values stored in memory cells.
    (The constructors are not `export`ed: `Memval.Byte` would clash with
    the machine-integer type `LCC.Byte`; use dot notation.) -/
inductive Memval : Type where
  | Undef : Memval
  | Byte : LCC.Byte → Memval
  | Fragment : Val → Quantity → Nat → Memval
  deriving DecidableEq

/-! ## Encoding and decoding values -/

/-- `Memdata.inj_bytes`. -/
def inj_bytes (bl : List LCC.Byte) : List Memval :=
  bl.map .Byte

/-- `Memdata.proj_bytes`. -/
def proj_bytes : List Memval → Option (List LCC.Byte)
  | [] => some []
  | .Byte b :: vl' =>
      match proj_bytes vl' with
      | none => none
      | some bl => some (b :: bl)
  | _ => none

/-- `Memdata.length_inj_bytes`. -/
theorem length_inj_bytes (bl : List LCC.Byte) :
    (inj_bytes bl).length = bl.length :=
  List.length_map ..

/-- `Memdata.proj_inj_bytes`. -/
theorem proj_inj_bytes (bl : List LCC.Byte) :
    proj_bytes (inj_bytes bl) = some bl := by
  induction bl with
  | nil => rfl
  | cons b bl ih =>
    show proj_bytes (.Byte b :: inj_bytes bl) = some (b :: bl)
    simp [proj_bytes, ih]

/-- `Memdata.inj_proj_bytes`. -/
theorem inj_proj_bytes (cl : List Memval) (bl : List LCC.Byte)
    (h : proj_bytes cl = some bl) : cl = inj_bytes bl := by
  induction cl generalizing bl with
  | nil => cases h; rfl
  | cons a cl ih =>
    cases a with
    | Undef => simp [proj_bytes] at h
    | Fragment v q n => simp [proj_bytes] at h
    | Byte b =>
      simp only [proj_bytes] at h
      cases hcl : proj_bytes cl with
      | none => rw [hcl] at h; cases h
      | some bl' =>
        rw [hcl] at h
        cases h
        simp [inj_bytes, ih bl' hcl]

/-- `Memdata.inj_value_rec`. -/
def inj_value_rec : Nat → Val → Quantity → List Memval
  | 0, _, _ => []
  | m + 1, v, q => .Fragment v q m :: inj_value_rec m v q

/-- `Memdata.inj_value`. -/
def inj_value (q : Quantity) (v : Val) : List Memval :=
  inj_value_rec (size_quantity_nat q) v q

/-- `Memdata.check_value` (Coq's `Val.eq`/`quantity_eq`/`Nat.eqb` become
    `decide` on the derived decidable equalities). -/
def check_value : Nat → Val → Quantity → List Memval → Bool
  | 0, _, _, [] => true
  | m + 1, v, q, .Fragment v' q' m' :: vl' =>
      decide (v = v') && decide (q = q') && decide (m = m') &&
        check_value m v q vl'
  | _, _, _, _ => false

/-- `Memdata.proj_value`. -/
def proj_value (q : Quantity) (vl : List Memval) : Val :=
  match vl with
  | .Fragment v _ _ :: _ =>
      if check_value (size_quantity_nat q) v q vl then v else Vundef
  | _ => Vundef

/-- `Memdata.encode_val`. -/
def encode_val (chunk : MemoryChunk) (v : Val) : List Memval :=
  match v, chunk with
  | Vint n, Mbool | Vint n, Mint8signed | Vint n, Mint8unsigned =>
      inj_bytes (encode_int 1 (I32.unsigned n))
  | Vint n, Mint16signed | Vint n, Mint16unsigned =>
      inj_bytes (encode_int 2 (I32.unsigned n))
  | Vint n, Mint32 => inj_bytes (encode_int 4 (I32.unsigned n))
  | Vptr b ofs, Mint32 =>
      if Archi.ptr64 then List.replicate 4 .Undef
      else inj_value .Q32 (Vptr b ofs)
  | Vlong n, Mint64 => inj_bytes (encode_int 8 (I64.unsigned n))
  | Vptr b ofs, Mint64 =>
      if Archi.ptr64 then inj_value .Q64 (Vptr b ofs)
      else List.replicate 8 .Undef
  | Vsingle n, Mfloat32 =>
      inj_bytes (encode_int 4 (I32.unsigned (Float32'.to_bits n)))
  | Vfloat n, Mfloat64 =>
      inj_bytes (encode_int 8 (I64.unsigned (Float.to_bits n)))
  | v, Many32 => inj_value .Q32 v
  | v, Many64 => inj_value .Q64 v
  | _, _ => List.replicate (size_chunk_nat chunk) .Undef

/-- `Memdata.decode_val`. -/
def decode_val (chunk : MemoryChunk) (vl : List Memval) : Val :=
  match proj_bytes vl with
  | some bl =>
      match chunk with
      | Mbool =>
          Val.norm_bool (Vint (I32.zero_ext 8 (I32.repr (decode_int bl))))
      | Mint8signed => Vint (I32.sign_ext 8 (I32.repr (decode_int bl)))
      | Mint8unsigned => Vint (I32.zero_ext 8 (I32.repr (decode_int bl)))
      | Mint16signed => Vint (I32.sign_ext 16 (I32.repr (decode_int bl)))
      | Mint16unsigned => Vint (I32.zero_ext 16 (I32.repr (decode_int bl)))
      | Mint32 => Vint (I32.repr (decode_int bl))
      | Mint64 => Vlong (I64.repr (decode_int bl))
      | Mfloat32 => Vsingle (Float32'.of_bits (I32.repr (decode_int bl)))
      | Mfloat64 => Vfloat (Float.of_bits (I64.repr (decode_int bl)))
      | Many32 => Vundef
      | Many64 => Vundef
  | none =>
      match chunk with
      | Mint32 =>
          if Archi.ptr64 then Vundef
          else Val.load_result chunk (proj_value .Q32 vl)
      | Many32 => Val.load_result chunk (proj_value .Q32 vl)
      | Mint64 =>
          if Archi.ptr64 then Val.load_result chunk (proj_value .Q64 vl)
          else Vundef
      | Many64 => Val.load_result chunk (proj_value .Q64 vl)
      | _ => Vundef

/-- Length of `inj_value_rec` (helper, implicit in Coq's
    `solve_encode_val_length`). -/
theorem length_inj_value_rec (n : Nat) (v : Val) (q : Quantity) :
    (inj_value_rec n v q).length = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [inj_value_rec, ih]

/-- Length of `inj_value` (helper). -/
theorem length_inj_value (q : Quantity) (v : Val) :
    (inj_value q v).length = size_quantity_nat q :=
  length_inj_value_rec ..

/-- `Memdata.encode_val_length`. -/
theorem encode_val_length (chunk : MemoryChunk) (v : Val) :
    (encode_val chunk v).length = size_chunk_nat chunk := by
  cases v <;> cases chunk <;>
    simp [encode_val, inj_bytes, encode_int_length, length_inj_value,
      size_quantity_nat, size_chunk_nat, size_chunk, Archi.ptr64]

/-- `Memdata.check_inj_value`. -/
theorem check_inj_value (v : Val) (q : Quantity) (n : Nat) :
    check_value n v q (inj_value_rec n v q) = true := by
  induction n with
  | zero => rfl
  | succ m ih => simp [inj_value_rec, check_value, ih]

/-- `Memdata.proj_inj_value`. -/
theorem proj_inj_value (q : Quantity) (v : Val) :
    proj_value q (inj_value q v) = v := by
  obtain ⟨n, hn⟩ := size_quantity_nat_pos q
  simp [proj_value, inj_value, hn, inj_value_rec, check_value,
    check_inj_value]

/-- `Memdata.in_inj_value`. -/
theorem in_inj_value (mv : Memval) (v : Val) (q : Quantity)
    (h : mv ∈ inj_value q v) : ∃ n, mv = .Fragment v q n := by
  unfold inj_value at h
  revert h
  generalize size_quantity_nat q = n
  induction n with
  | zero => intro h; cases h
  | succ m ih =>
    intro h
    simp only [inj_value_rec] at h
    rcases List.mem_cons.mp h with he | h'
    · exact ⟨m, he⟩
    · exact ih h'

/-- `Memdata.proj_inj_value_mismatch`. -/
theorem proj_inj_value_mismatch (q1 q2 : Quantity) (v : Val) (h : q1 ≠ q2) :
    proj_value q1 (inj_value q2 v) = Vundef := by
  obtain ⟨n2, hn2⟩ := size_quantity_nat_pos q2
  obtain ⟨n1, hn1⟩ := size_quantity_nat_pos q1
  unfold inj_value
  rw [hn2]
  simp only [inj_value_rec, proj_value, hn1, check_value]
  simp [h]

/-- `Memdata.decode_encode_val`: relates the value being stored (with
    chunk `chunk1`), and the value returned when reading it back (with
    chunk `chunk2`). -/
def decode_encode_val (v1 : Val) (chunk1 chunk2 : MemoryChunk) (v2 : Val) :
    Prop :=
  match v1, chunk1, chunk2 with
  | Vundef, _, _ => v2 = Vundef
  | Vint n, Mbool, Mint8signed
  | Vint n, Mint8signed, Mint8signed
  | Vint n, Mint8unsigned, Mint8signed => v2 = Vint (I32.sign_ext 8 n)
  | Vint n, Mbool, Mint8unsigned
  | Vint n, Mint8signed, Mint8unsigned
  | Vint n, Mint8unsigned, Mint8unsigned => v2 = Vint (I32.zero_ext 8 n)
  | Vint n, Mbool, Mbool
  | Vint n, Mint8signed, Mbool
  | Vint n, Mint8unsigned, Mbool =>
      v2 = Val.norm_bool (Vint (I32.zero_ext 8 n))
  | Vint n, Mint16signed, Mint16signed => v2 = Vint (I32.sign_ext 16 n)
  | Vint n, Mint16unsigned, Mint16signed => v2 = Vint (I32.sign_ext 16 n)
  | Vint n, Mint16signed, Mint16unsigned => v2 = Vint (I32.zero_ext 16 n)
  | Vint n, Mint16unsigned, Mint16unsigned => v2 = Vint (I32.zero_ext 16 n)
  | Vint n, Mint32, Mint32 => v2 = Vint n
  | Vint n, Many32, Many32 => v2 = Vint n
  | Vint n, Mint32, Mfloat32 => v2 = Vsingle (Float32'.of_bits n)
  | Vint n, Many64, Many64 => v2 = Vint n
  | Vint _, Mint64, _
  | Vint _, Mfloat32, _
  | Vint _, Mfloat64, _
  | Vint _, Many64, _ => v2 = Vundef
  | Vint _, _, _ => True  -- nothing meaningful to say about v2
  | Vptr b ofs, Mint32, Mint32
  | Vptr b ofs, Mint32, Many32
  | Vptr b ofs, Many32, Mint32
  | Vptr b ofs, Many32, Many32 =>
      v2 = if Archi.ptr64 then Vundef else Vptr b ofs
  | Vptr b ofs, Mint64, Mint64
  | Vptr b ofs, Mint64, Many64 =>
      v2 = if Archi.ptr64 then Vptr b ofs else Vundef
  | Vptr b ofs, Many64, Many64 => v2 = Vptr b ofs
  | Vptr b ofs, Many64, Mint64 =>
      v2 = if Archi.ptr64 then Vptr b ofs else Vundef
  | Vptr _ _, _, _ => v2 = Vundef
  | Vlong n, Mint64, Mint64 => v2 = Vlong n
  | Vlong n, Mint64, Mfloat64 => v2 = Vfloat (Float.of_bits n)
  | Vlong n, Many64, Many64 => v2 = Vlong n
  | Vlong _, Mbool, _
  | Vlong _, Mint8signed, _
  | Vlong _, Mint8unsigned, _
  | Vlong _, Mint16signed, _
  | Vlong _, Mint16unsigned, _
  | Vlong _, Mint32, _
  | Vlong _, Mfloat32, _
  | Vlong _, Mfloat64, _
  | Vlong _, Many32, _ => v2 = Vundef
  | Vlong _, _, _ => True  -- nothing meaningful to say about v2
  | Vfloat f, Mfloat64, Mfloat64 => v2 = Vfloat f
  | Vfloat f, Mfloat64, Mint64 => v2 = Vlong (Float.to_bits f)
  | Vfloat f, Many64, Many64 => v2 = Vfloat f
  | Vfloat _, Mbool, _
  | Vfloat _, Mint8signed, _
  | Vfloat _, Mint8unsigned, _
  | Vfloat _, Mint16signed, _
  | Vfloat _, Mint16unsigned, _
  | Vfloat _, Mint32, _
  | Vfloat _, Mfloat32, _
  | Vfloat _, Mint64, _
  | Vfloat _, Many32, _ => v2 = Vundef
  | Vfloat _, _, _ => True  -- nothing interesting to say about v2
  | Vsingle f, Mfloat32, Mfloat32 => v2 = Vsingle f
  | Vsingle f, Mfloat32, Mint32 => v2 = Vint (Float32'.to_bits f)
  | Vsingle f, Many32, Many32 => v2 = Vsingle f
  | Vsingle f, Many64, Many64 => v2 = Vsingle f
  | Vsingle _, Mbool, _
  | Vsingle _, Mint8signed, _
  | Vsingle _, Mint8unsigned, _
  | Vsingle _, Mint16signed, _
  | Vsingle _, Mint16unsigned, _
  | Vsingle _, Mint32, _
  | Vsingle _, Mint64, _
  | Vsingle _, Mfloat64, _
  | Vsingle _, Many64, _ => v2 = Vundef
  | Vsingle _, _, _ => True  -- nothing interesting to say about v2

/-- `Memdata.decode_val_undef`. -/
theorem decode_val_undef (bl : List Memval) (chunk : MemoryChunk) :
    decode_val chunk (.Undef :: bl) = Vundef := by
  cases chunk <;>
    simp [decode_val, proj_bytes, proj_value, Val.load_result, Archi.ptr64]

/-- `Memdata.proj_bytes_inj_value`. -/
theorem proj_bytes_inj_value (q : Quantity) (v : Val) :
    proj_bytes (inj_value q v) = none := by
  cases q <;> rfl

/-- `proj_value` of uninitialized memory (helper, definitional). -/
theorem proj_value_undef_cons (q : Quantity) (mvl : List Memval) :
    proj_value q (.Undef :: mvl) = Vundef := rfl

/-- `Memdata.decode_encode_val_general`: decoding after encoding, the
    general matrix (Coq `decode_encode_val_general`).

    TODO(flocq): the two hypotheses `hf64`/`hf32` are lib/Floats.v
    `Float.of_to_bits` / `Float32.of_to_bits`; they are only needed for
    the `Mfloat64/Mfloat64` and `Mfloat32/Mfloat32` diagonal cases and
    will be discharged (and the hypotheses removed) once the Flocq
    bit-level round-trip theorems land in LCC/Flocq/Bits.lean
    (see the TODO(flocq-strategy §2) there). -/
theorem decode_encode_val_general
    (hf64 : ∀ f : Float, Float.of_bits (Float.to_bits f) = f)
    (hf32 : ∀ f : Float32', Float32'.of_bits (Float32'.to_bits f) = f)
    (v : Val) (chunk1 chunk2 : MemoryChunk) :
    decode_encode_val v chunk1 chunk2 (decode_val chunk2 (encode_val chunk1 v)) := by
  cases v <;> cases chunk1 <;> cases chunk2 <;>
    simp [decode_encode_val, encode_val, decode_val, Val.load_result,
      Archi.ptr64, size_chunk_nat, size_chunk,
      List.replicate, proj_bytes, proj_value_undef_cons,
      proj_inj_bytes, proj_bytes_inj_value, proj_inj_value,
      proj_inj_value_mismatch, decode_encode_int_1, decode_encode_int_2,
      decode_encode_int_4, decode_encode_int_8, I32.sign_ext_zero_ext,
      I32.zero_ext_idem, hf64, hf32]

/-- `Memdata.decode_encode_val_similar`. -/
theorem decode_encode_val_similar (v1 : Val) (chunk1 chunk2 : MemoryChunk)
    (v2 : Val)
    (hty : type_of_chunk chunk1 = type_of_chunk chunk2)
    (hsz : size_chunk chunk1 = size_chunk chunk2)
    (hde : decode_encode_val v1 chunk1 chunk2 v2) :
    v2 = Val.load_result chunk2 v1 := by
  cases chunk1 <;> cases chunk2 <;> cases v1 <;>
    simp_all [decode_encode_val, Val.load_result, type_of_chunk, size_chunk,
      Archi.ptr64]

/-- Idempotence of `Val.norm_bool` (helper; Values.v `Val.norm_bool_idem`
    is stated in Values.v but not yet ported in LCC/Common/Values.lean). -/
private theorem norm_bool_idem (v : Val) :
    Val.norm_bool (Val.norm_bool v) = Val.norm_bool v := by
  rcases Val.norm_bool_cases v with A | A | A <;> rw [A] <;> decide

/-- `Memdata.decode_val_xtype` (`decode_val_rettype` in older CompCert). -/
theorem decode_val_xtype (chunk : MemoryChunk) (cl : List Memval) :
    Val.has_rettype (decode_val chunk cl) (xtype_of_chunk chunk) := by
  unfold decode_val
  cases hpb : proj_bytes cl with
  | some bl =>
    cases chunk <;>
      try simp [xtype_of_chunk, Val.has_rettype, I32.sign_ext_idem,
        I32.zero_ext_idem]
    case Mbool =>
      show Val.has_rettype
        (Val.norm_bool (Vint (I32.zero_ext 8 (I32.repr (decode_int bl)))))
        .Xbool
      rcases Val.norm_bool_cases
          (Vint (I32.zero_ext 8 (I32.repr (decode_int bl)))) with A | A | A <;>
        rw [A]
      · trivial
      · exact Or.inl rfl
      · exact Or.inr rfl
  | none =>
    cases chunk <;>
      first
        | trivial
        | exact Val.load_result_xtype _ _
        | (simp only [Archi.ptr64]; exact Val.load_result_xtype _ _)

/-- `Memdata.decode_val_type`. -/
theorem decode_val_type (chunk : MemoryChunk) (cl : List Memval) :
    Val.has_type (decode_val chunk cl) (type_of_chunk chunk) := by
  rw [← proj_xtype_of_chunk]
  exact Val.has_proj_xtype _ _ (decode_val_xtype chunk cl)

/-- `Memdata.encode_val_int8_signed_unsigned`. -/
theorem encode_val_int8_signed_unsigned (v : Val) :
    encode_val Mint8signed v = encode_val Mint8unsigned v := by
  cases v <;> rfl

/-- `Memdata.encode_val_int16_signed_unsigned`. -/
theorem encode_val_int16_signed_unsigned (v : Val) :
    encode_val Mint16signed v = encode_val Mint16unsigned v := by
  cases v <;> rfl

/-- `Memdata.encode_val_int8_zero_ext`. -/
theorem encode_val_int8_zero_ext (n : Int32) :
    encode_val Mint8unsigned (Vint (I32.zero_ext 8 n)) =
      encode_val Mint8unsigned (Vint n) := by
  simp only [encode_val]
  refine congrArg _ (encode_int_8_mod _ _ ?_)
  rw [I32.zero_ext_mod]
  rw [show ((2 : Int) ^ 8 : Int) = 256 from by decide]
  omega

/-- `Memdata.encode_val_int8_sign_ext`. -/
theorem encode_val_int8_sign_ext (n : Int32) :
    encode_val Mint8signed (Vint (I32.sign_ext 8 n)) =
      encode_val Mint8signed (Vint n) := by
  simp only [encode_val]
  refine congrArg _ (encode_int_8_mod _ _ ?_)
  have h := congrArg I32.unsigned (I32.zero_ext_sign_ext 8 n (by decide))
  rw [I32.zero_ext_mod, I32.zero_ext_mod] at h
  exact h

/-- `Memdata.encode_val_int16_zero_ext`. -/
theorem encode_val_int16_zero_ext (n : Int32) :
    encode_val Mint16unsigned (Vint (I32.zero_ext 16 n)) =
      encode_val Mint16unsigned (Vint n) := by
  simp only [encode_val]
  refine congrArg _ (encode_int_16_mod _ _ ?_)
  rw [I32.zero_ext_mod]
  rw [show ((2 : Int) ^ 16 : Int) = 65536 from by decide]
  omega

/-- `Memdata.encode_val_int16_sign_ext`. -/
theorem encode_val_int16_sign_ext (n : Int32) :
    encode_val Mint16signed (Vint (I32.sign_ext 16 n)) =
      encode_val Mint16signed (Vint n) := by
  simp only [encode_val]
  refine congrArg _ (encode_int_16_mod _ _ ?_)
  have h := congrArg I32.unsigned (I32.zero_ext_sign_ext 16 n (by decide))
  rw [I32.zero_ext_mod, I32.zero_ext_mod] at h
  exact h

/-- `Memdata.decode_val_cast` (Coq's `let v := decode_val chunk l` is
    inlined). -/
theorem decode_val_cast (chunk : MemoryChunk) (l : List Memval) :
    match chunk with
    | Mbool => decode_val chunk l = Val.norm_bool (decode_val chunk l)
    | Mint8signed => decode_val chunk l = Val.sign_ext 8 (decode_val chunk l)
    | Mint8unsigned => decode_val chunk l = Val.zero_ext 8 (decode_val chunk l)
    | Mint16signed =>
        decode_val chunk l = Val.sign_ext 16 (decode_val chunk l)
    | Mint16unsigned =>
        decode_val chunk l = Val.zero_ext 16 (decode_val chunk l)
    | _ => True := by
  cases chunk <;> try trivial
  all_goals
    (unfold decode_val
     cases hpb : proj_bytes l with
     | some bl =>
         simp [Val.sign_ext, Val.zero_ext, I32.sign_ext_idem,
           I32.zero_ext_idem, norm_bool_idem]
     | none => rfl)

/-! ## Pointers cannot be forged -/

/-- `Memdata.quantity_chunk`. -/
def quantity_chunk : MemoryChunk → Quantity
  | Mint64 | Mfloat64 | Many64 => .Q64
  | _ => .Q32

/-- `Memdata.check_value_undef`. -/
theorem check_value_undef (n : Nat) (q : Quantity) (v : Val)
    (vl : List Memval) (h : .Undef ∈ vl) : check_value n v q vl = false := by
  induction n generalizing vl with
  | zero =>
    cases vl with
    | nil => cases h
    | cons m vl' => rfl
  | succ k ih =>
    cases vl with
    | nil => cases h
    | cons m vl' =>
      cases m with
      | Undef => rfl
      | Byte b => rfl
      | Fragment v' q' m' =>
        have h' : Memval.Undef ∈ vl' := by
          rcases List.mem_cons.mp h with he | h'
          · simp at he
          · exact h'
        simp [check_value, ih vl' h']

/-- `Memdata.proj_value_undef`. -/
theorem proj_value_undef (q : Quantity) (vl : List Memval)
    (h : .Undef ∈ vl) : proj_value q vl = Vundef := by
  cases vl with
  | nil => rfl
  | cons m vl' =>
    cases m with
    | Undef => rfl
    | Byte b => rfl
    | Fragment v q' n => simp [proj_value, check_value_undef _ _ _ _ h]

/-- Helper predicate: `v` is a numeric (non-pointer, defined) value.
    Coq inlines this `match` in `shape_encoding_b`. -/
abbrev numeric_val (v : Val) : Prop :=
  match v with
  | Vint _ | Vlong _ | Vfloat _ | Vsingle _ => True
  | _ => False

/-- Helper predicate: `v` is not a pointer.
    Coq inlines this `match` in `shape_decoding_b`. -/
abbrev not_ptr_val (v : Val) : Prop :=
  match v with
  | Vptr _ _ => False
  | _ => True

/-- `Memdata.shape_encoding` (constructors `f`/`b`/`u` are Coq's
    `shape_encoding_f`/`_b`/`_u`). -/
inductive ShapeEncoding (chunk : MemoryChunk) (v : Val) :
    List Memval → Prop where
  | f (q : Quantity) (i : Nat) (mvl : List Memval)
      (hchunk : chunk = Mint32 ∨ chunk = Many32 ∨ chunk = Mint64 ∨
        chunk = Many64)
      (hq : q = quantity_chunk chunk)
      (hsz : i + 1 = size_quantity_nat q)
      (hrest : ∀ mv ∈ mvl,
        ∃ j, mv = .Fragment v q j ∧ j + 1 ≠ size_quantity_nat q) :
      ShapeEncoding chunk v (.Fragment v q i :: mvl)
  | b (b1 : LCC.Byte) (mvl : List Memval)
      (hv : numeric_val v)
      (hrest : ∀ mv ∈ mvl, ∃ b', mv = .Byte b') :
      ShapeEncoding chunk v (.Byte b1 :: mvl)
  | u (mvl : List Memval) (hrest : ∀ mv ∈ mvl, mv = .Undef) :
      ShapeEncoding chunk v (.Undef :: mvl)

/-- `Memdata.encode_val_shape`. -/
theorem encode_val_shape (chunk : MemoryChunk) (v : Val) :
    ShapeEncoding chunk v (encode_val chunk v) := by
  have A : ∀ (mv : Memval) (q : Quantity) (n : Nat),
      n < size_quantity_nat q → mv ∈ inj_value_rec n v q →
      ∃ j, mv = .Fragment v q j ∧ j + 1 ≠ size_quantity_nat q := by
    intro mv q n
    induction n with
    | zero => intro _ h; cases h
    | succ m ih =>
      intro hlt h
      simp only [inj_value_rec] at h
      rcases List.mem_cons.mp h with he | h'
      · exact ⟨m, he, by omega⟩
      · exact ih (by omega) h'
  have B : ∀ q : Quantity, q = quantity_chunk chunk →
      (chunk = Mint32 ∨ chunk = Many32 ∨ chunk = Mint64 ∨
        chunk = Many64) →
      ShapeEncoding chunk v (inj_value q v) := by
    intro q hq hc
    obtain ⟨sz, hsq⟩ := size_quantity_nat_pos q
    unfold inj_value
    rw [hsq]
    simp only [inj_value_rec]
    exact .f q sz _ hc hq hsq.symm fun mv hm => A mv q sz (by omega) hm
  have C : ∀ bl : List LCC.Byte,
      numeric_val v →
      (inj_bytes bl).length = size_chunk_nat chunk →
      ShapeEncoding chunk v (inj_bytes bl) := by
    intro bl hv hlen
    obtain ⟨n, hn⟩ := size_chunk_nat_pos chunk
    cases bl with
    | nil => rw [hn] at hlen; simp [inj_bytes] at hlen
    | cons b1 bl' =>
      show ShapeEncoding chunk v (.Byte b1 :: inj_bytes bl')
      refine .b b1 _ hv fun mv hm => ?_
      obtain ⟨b', _, rfl⟩ := List.mem_map.mp hm
      exact ⟨b', rfl⟩
  have D : ShapeEncoding chunk v
      (List.replicate (size_chunk_nat chunk) .Undef) := by
    obtain ⟨n, hn⟩ := size_chunk_nat_pos chunk
    rw [hn]
    show ShapeEncoding chunk v (.Undef :: List.replicate n .Undef)
    exact .u _ fun mv hm => List.eq_of_mem_replicate hm
  cases v <;> cases chunk <;>
    simp only [encode_val, Archi.ptr64, reduceIte] <;>
    first
      | exact D
      | exact B _ rfl (by simp)
      | exact C _ trivial (by
          simp [inj_bytes, encode_int_length, size_chunk_nat, size_chunk])

/-- `Memdata.shape_decoding` (constructors `f`/`b`/`u` are Coq's
    `shape_decoding_f`/`_b`/`_u`). -/
inductive ShapeDecoding (chunk : MemoryChunk) :
    List Memval → Val → Prop where
  | f (v : Val) (q : Quantity) (i : Nat) (mvl : List Memval)
      (hchunk : chunk = Mint32 ∨ chunk = Many32 ∨ chunk = Mint64 ∨
        chunk = Many64)
      (hq : q = quantity_chunk chunk)
      (hsz : i + 1 = size_quantity_nat q)
      (hrest : ∀ mv ∈ mvl,
        ∃ j, mv = .Fragment v q j ∧ j + 1 ≠ size_quantity_nat q) :
      ShapeDecoding chunk (.Fragment v q i :: mvl) (Val.load_result chunk v)
  | b (b1 : LCC.Byte) (mvl : List Memval) (v : Val)
      (hv : not_ptr_val v)
      (hrest : ∀ mv ∈ mvl, ∃ b', mv = .Byte b') :
      ShapeDecoding chunk (.Byte b1 :: mvl) v
  | u (mvl : List Memval) : ShapeDecoding chunk mvl Vundef

/-- `Memdata.decode_val_shape`. -/
theorem decode_val_shape (chunk : MemoryChunk) (mv1 : Memval)
    (mvl : List Memval) :
    ShapeDecoding chunk (mv1 :: mvl) (decode_val chunk (mv1 :: mvl)) := by
  have A : ∀ (mv : Memval) (mvs : List Memval) (bs : List LCC.Byte),
      proj_bytes mvs = some bs → mv ∈ mvs → ∃ b, mv = .Byte b := by
    intro mv mvs
    induction mvs with
    | nil => intro bs _ h; cases h
    | cons a l ih =>
      intro bs hpb hm
      cases a with
      | Undef => simp [proj_bytes] at hpb
      | Fragment v q n => simp [proj_bytes] at hpb
      | Byte b1 =>
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨b1, rfl⟩
        · simp only [proj_bytes] at hpb
          cases hl : proj_bytes l with
          | none => rw [hl] at hpb; cases hpb
          | some bl => exact ih bl hl hm'
  have B : ∀ (v : Val) (q : Quantity) (mv : Memval) (n : Nat)
      (mvs : List Memval),
      check_value n v q mvs = true → mv ∈ mvs →
      n < size_quantity_nat q →
      ∃ j, mv = .Fragment v q j ∧ j + 1 ≠ size_quantity_nat q := by
    intro v q mv n
    induction n with
    | zero =>
      intro mvs hc hm _
      cases mvs with
      | nil => cases hm
      | cons a l => simp [check_value] at hc
    | succ m ih =>
      intro mvs hc hm hlt
      cases mvs with
      | nil => cases hm
      | cons a l =>
        cases a with
        | Undef => simp [check_value] at hc
        | Byte b1 => simp [check_value] at hc
        | Fragment v' q' m' =>
          simp only [check_value, Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨⟨hv, hq⟩, hm'⟩, hck⟩ := hc
          subst hv; subst hq; subst hm'
          rcases List.mem_cons.mp hm with rfl | hmm
          · exact ⟨m, rfl, by omega⟩
          · exact ih l hck hmm (by omega)
  have U : ∀ mvs : List Memval,
      ShapeDecoding chunk mvs (Val.load_result chunk Vundef) := by
    intro mvs
    have hlr : Val.load_result chunk Vundef = Vundef := by
      cases chunk <;> rfl
    rw [hlr]
    exact .u mvs
  have C : ∀ q : Quantity,
      size_quantity_nat q = size_chunk_nat chunk →
      (chunk = Mint32 ∨ chunk = Many32 ∨ chunk = Mint64 ∨
        chunk = Many64) →
      ShapeDecoding chunk (mv1 :: mvl)
        (Val.load_result chunk (proj_value q (mv1 :: mvl))) := by
    intro q hqs hc
    cases mv1 with
    | Undef => rw [proj_value_undef_cons]; exact U _
    | Byte b1 => exact U _
    | Fragment v q0 n =>
      obtain ⟨sz, hsq⟩ := size_quantity_nat_pos q
      simp only [proj_value]
      cases hck : check_value (size_quantity_nat q) v q
          (.Fragment v q0 n :: mvl) with
      | false => exact U _
      | true =>
        show ShapeDecoding chunk (.Fragment v q0 n :: mvl)
          (Val.load_result chunk v)
        rw [hsq] at hck
        simp only [check_value, Bool.and_eq_true, decide_eq_true_eq] at hck
        obtain ⟨⟨⟨-, hq0⟩, hn⟩, hck'⟩ := hck
        subst hq0
        subst hn
        refine .f v q sz mvl hc ?_ hsq.symm
          (fun mv hm => B v q mv sz mvl hck' hm (by omega))
        rcases hc with rfl | rfl | rfl | rfl <;> cases q <;>
          first
            | rfl
            | exact absurd hqs (by decide)
  unfold decode_val
  cases hpb : proj_bytes (mv1 :: mvl) with
  | some bl =>
    obtain ⟨b1, rfl⟩ := A mv1 (mv1 :: mvl) bl hpb (List.mem_cons_self ..)
    cases chunk <;>
      first
        | exact .u _
        | exact .b b1 _ _ (by trivial)
            (fun mv hm => A mv _ bl hpb (List.mem_cons_of_mem _ hm))
        | exact .b b1 _ _ (by
            show not_ptr_val
              (Val.norm_bool (Vint (I32.zero_ext 8 (I32.repr (decode_int bl)))))
            rcases Val.norm_bool_cases
                (Vint (I32.zero_ext 8 (I32.repr (decode_int bl))))
              with A' | A' | A' <;> rw [A'] <;> trivial)
            (fun mv hm => A mv _ bl hpb (List.mem_cons_of_mem _ hm))
  | none =>
    cases chunk <;>
      first
        | exact .u _
        | exact C _ rfl (by simp)

/-! ## Compatibility with memory injections -/

/-- `Memdata.memval_inject`: relating two memory values according to a
    memory injection (constructors `byte`/`frag`/`undef` are Coq's
    `memval_inject_byte`/`_frag`/`_undef`). -/
inductive memval_inject (f : Val.Meminj) : Memval → Memval → Prop where
  | byte (n : LCC.Byte) : memval_inject f (.Byte n) (.Byte n)
  | frag (v1 v2 : Val) (q : Quantity) (n : Nat)
      (h : Val.inject f v1 v2) :
      memval_inject f (.Fragment v1 q n) (.Fragment v2 q n)
  | undef (mv : Memval) : memval_inject f .Undef mv

/-- `Memdata.memval_inject_incr`. -/
theorem memval_inject_incr (f f' : Val.Meminj) (v1 v2 : Memval)
    (h : memval_inject f v1 v2) (hincr : inject_incr f f') :
    memval_inject f' v1 v2 := by
  cases h with
  | byte n => exact .byte n
  | frag w1 w2 q n hv =>
    exact .frag _ _ _ _ (val_inject_incr _ _ _ _ hincr hv)
  | undef _ => exact .undef _

/-- `Memdata.proj_bytes_inject`. -/
theorem proj_bytes_inject (f : Val.Meminj) (vl vl' : List Memval)
    (h : ListForall2 (memval_inject f) vl vl') :
    ∀ bl, proj_bytes vl = some bl → proj_bytes vl' = some bl := by
  induction h with
  | nil => exact fun _ hb => hb
  | @cons a1 b1 al bl1 h1 _ ih =>
    intro bl hpb
    cases h1 with
    | byte n =>
      simp only [proj_bytes] at hpb ⊢
      cases hp : proj_bytes al with
      | none => rw [hp] at hpb; cases hpb
      | some l =>
        rw [hp] at hpb
        cases hpb
        rw [ih l hp]
    | frag v1 v2 q n hv => simp [proj_bytes] at hpb
    | undef _ => simp [proj_bytes] at hpb

/-- `Memdata.check_value_inject`. -/
theorem check_value_inject (f : Val.Meminj) (vl vl' : List Memval)
    (h : ListForall2 (memval_inject f) vl vl') :
    ∀ v v' q n, check_value n v q vl = true → Val.inject f v v' →
      v ≠ Vundef → check_value n v' q vl' = true := by
  induction h with
  | nil =>
    intro v v' q n hc _ _
    cases n with
    | zero => exact hc
    | succ m => exact hc
  | @cons a1 b1 al bl1 h1 _ ih =>
    intro v v' q n hc hv hne
    cases n with
    | zero => simp [check_value] at hc
    | succ m =>
      cases h1 with
      | byte n0 => simp [check_value] at hc
      | undef _ => simp [check_value] at hc
      | frag v1 v2 q0 n0 hv12 =>
        simp only [check_value, Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨hveq, hqeq⟩, hneq⟩, hck⟩ := hc
        subst hveq; subst hqeq; subst hneq
        have hv2 : v2 = v' := by
          cases hv12 with
          | inject_int i => cases hv; rfl
          | inject_long i => cases hv; rfl
          | inject_float f0 => cases hv; rfl
          | inject_single f0 => cases hv; rfl
          | val_inject_undef _ => exact absurd rfl hne
          | inject_ptr b1' o1 b2 o2 delta hmi heq =>
            cases hv
            rename_i b2' o2' delta' hmi' heq'
            have hpair : (b2, delta) = (b2', delta') :=
              Option.some.inj (hmi.symm.trans hmi')
            obtain ⟨rfl, rfl⟩ : b2 = b2' ∧ delta = delta' :=
              ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
            rw [heq, heq']
        subst hv2
        simp [check_value, ih v v2 q m hck hv hne]

/-- `Memdata.proj_value_inject`. -/
theorem proj_value_inject (f : Val.Meminj) (q : Quantity)
    (vl1 vl2 : List Memval) (h : ListForall2 (memval_inject f) vl1 vl2) :
    Val.inject f (proj_value q vl1) (proj_value q vl2) := by
  cases h with
  | nil => exact .val_inject_undef _
  | @cons a1 b1 al bl1 h1 h2 =>
    cases h1 with
    | byte n => exact .val_inject_undef _
    | undef _ => exact .val_inject_undef _
    | frag v1 v2 q0 n hv =>
      show Val.inject f
        (if check_value (size_quantity_nat q) v1 q
            (.Fragment v1 q0 n :: al) then v1 else Vundef)
        (if check_value (size_quantity_nat q) v2 q
            (.Fragment v2 q0 n :: bl1) then v2 else Vundef)
      cases hB : check_value (size_quantity_nat q) v1 q
          (.Fragment v1 q0 n :: al) with
      | false => exact .val_inject_undef _
      | true =>
        by_cases hu : v1 = Vundef
        · subst hu
          cases hv with
          | val_inject_undef _ => exact .val_inject_undef _
        · have hcv := check_value_inject f _ _ (.cons (.frag _ _ _ _ hv) h2)
            v1 v2 q (size_quantity_nat q) hB hv hu
          rw [hcv]
          exact hv

/-- `Memdata.proj_bytes_not_inject`. -/
theorem proj_bytes_not_inject (f : Val.Meminj) (vl vl' : List Memval)
    (h : ListForall2 (memval_inject f) vl vl')
    (hn : proj_bytes vl = none) (hn' : proj_bytes vl' ≠ none) :
    Memval.Undef ∈ vl := by
  induction h with
  | nil => simp [proj_bytes] at hn
  | @cons a1 b1 al bl1 h1 _ ih =>
    cases h1 with
    | byte n =>
      simp only [proj_bytes] at hn hn'
      cases hpa : proj_bytes al with
      | some l => rw [hpa] at hn; cases hn
      | none =>
        cases hpb : proj_bytes bl1 with
        | none => rw [hpb] at hn'; exact absurd rfl hn'
        | some l =>
          exact List.mem_cons_of_mem _ (ih hpa (by rw [hpb]; simp))
    | frag v1 v2 q n hv => simp [proj_bytes] at hn'
    | undef _ => exact List.Mem.head _

-- Note: `Memdata.check_value_undef` and `Memdata.proj_value_undef` are
-- stated earlier in this file (Coq places them in this section).

/-- `Memdata.decode_val_inject`: `decode_val`, applied to lists of memory
    values that are pairwise related by `memval_inject`, returns values
    that are related by `Val.inject`. -/
theorem decode_val_inject (f : Val.Meminj) (vl1 vl2 : List Memval)
    (chunk : MemoryChunk) (h : ListForall2 (memval_inject f) vl1 vl2) :
    Val.inject f (decode_val chunk vl1) (decode_val chunk vl2) := by
  unfold decode_val
  cases hpb1 : proj_bytes vl1 with
  | some bl1 =>
    rw [proj_bytes_inject f vl1 vl2 h bl1 hpb1]
    cases chunk <;>
      first
        | exact .inject_int _
        | exact .inject_long _
        | exact .inject_float _
        | exact .inject_single _
        | exact .val_inject_undef _
        | (show Val.inject f
            (Val.norm_bool (Vint (I32.zero_ext 8 (I32.repr (decode_int bl1)))))
            (Val.norm_bool (Vint (I32.zero_ext 8 (I32.repr (decode_int bl1)))))
           rcases Val.norm_bool_cases
               (Vint (I32.zero_ext 8 (I32.repr (decode_int bl1))))
             with A | A | A <;> rw [A] <;>
             first
               | exact .val_inject_undef _
               | exact .inject_int _)
  | none =>
    have A : ∀ (q : Quantity) (fn : List LCC.Byte → Val),
        Val.inject f (Val.load_result chunk (proj_value q vl1))
          (match proj_bytes vl2 with
           | some bl => fn bl
           | none => Val.load_result chunk (proj_value q vl2)) := by
      intro q fn
      cases hpb2 : proj_bytes vl2 with
      | some bl2 =>
        rw [proj_value_undef q vl1
          (proj_bytes_not_inject f vl1 vl2 h hpb1 (by rw [hpb2]; simp))]
        have hlr : Val.load_result chunk Vundef = Vundef := by
          cases chunk <;> rfl
        rw [hlr]
        exact .val_inject_undef _
      | none =>
        exact Val.load_result_inject f chunk _ _
          (proj_value_inject f q vl1 vl2 h)
    cases chunk <;>
      first
        | exact .val_inject_undef _
        | exact A .Q32 _
        | exact A .Q64 _

/-! Symmetrically, `encode_val`, applied to values related by `Val.inject`,
    returns lists of memory values that are pairwise related by
    `memval_inject`. -/

/-- `Memdata.inj_bytes_inject`. -/
theorem inj_bytes_inject (f : Val.Meminj) (bl : List LCC.Byte) :
    ListForall2 (memval_inject f) (inj_bytes bl) (inj_bytes bl) := by
  induction bl with
  | nil => exact .nil
  | cons b bl ih => exact .cons (.byte b) ih

/-- `Memdata.repeat_Undef_inject_any`. -/
theorem repeat_Undef_inject_any (f : Val.Meminj) (vl : List Memval) :
    ListForall2 (memval_inject f)
      (List.replicate vl.length .Undef) vl := by
  induction vl with
  | nil => exact .nil
  | cons a vl ih => exact .cons (.undef a) ih

/-- `Memdata.repeat_Undef_inject_encode_val`. -/
theorem repeat_Undef_inject_encode_val (f : Val.Meminj)
    (chunk : MemoryChunk) (v : Val) :
    ListForall2 (memval_inject f)
      (List.replicate (size_chunk_nat chunk) .Undef) (encode_val chunk v) := by
  rw [← encode_val_length chunk v]
  exact repeat_Undef_inject_any f _

/-- `Memdata.repeat_Undef_inject_self`. -/
theorem repeat_Undef_inject_self (f : Val.Meminj) (n : Nat) :
    ListForall2 (memval_inject f)
      (List.replicate n .Undef) (List.replicate n .Undef) := by
  induction n with
  | zero => exact .nil
  | succ m ih => exact .cons (.undef _) ih

/-- `Memdata.inj_value_inject`. -/
theorem inj_value_inject (f : Val.Meminj) (v1 v2 : Val) (q : Quantity)
    (h : Val.inject f v1 v2) :
    ListForall2 (memval_inject f) (inj_value q v1) (inj_value q v2) := by
  unfold inj_value
  generalize size_quantity_nat q = n
  induction n with
  | zero => exact .nil
  | succ m ih => exact .cons (.frag _ _ _ _ h) ih

/-- `Memdata.encode_val_inject`. -/
theorem encode_val_inject (f : Val.Meminj) (v1 v2 : Val)
    (chunk : MemoryChunk) (h : Val.inject f v1 v2) :
    ListForall2 (memval_inject f) (encode_val chunk v1) (encode_val chunk v2) := by
  cases h with
  | inject_int i =>
    cases chunk <;>
      first
        | exact inj_bytes_inject f _
        | exact inj_value_inject f _ _ _ (.inject_int i)
        | exact repeat_Undef_inject_self f _
  | inject_long i =>
    cases chunk <;>
      first
        | exact inj_bytes_inject f _
        | exact inj_value_inject f _ _ _ (.inject_long i)
        | exact repeat_Undef_inject_self f _
  | inject_float f0 =>
    cases chunk <;>
      first
        | exact inj_bytes_inject f _
        | exact inj_value_inject f _ _ _ (.inject_float f0)
        | exact repeat_Undef_inject_self f _
  | inject_single f0 =>
    cases chunk <;>
      first
        | exact inj_bytes_inject f _
        | exact inj_value_inject f _ _ _ (.inject_single f0)
        | exact repeat_Undef_inject_self f _
  | val_inject_undef _ =>
    cases v2 <;> cases chunk <;>
      first
        | exact repeat_Undef_inject_encode_val f _ _
        | exact inj_value_inject f _ _ _ (.val_inject_undef _)
  | inject_ptr b1 o1 b2 o2 delta hmi heq =>
    cases chunk <;>
      first
        | exact repeat_Undef_inject_self f _
        | exact inj_value_inject f _ _ _ (.inject_ptr _ _ _ _ _ hmi heq)

/-- `Memdata.memval_lessdef`. -/
def memval_lessdef : Memval → Memval → Prop := memval_inject inject_id

/-- `Memdata.memval_lessdef_refl`. -/
theorem memval_lessdef_refl (mv : Memval) : memval_lessdef mv mv := by
  cases mv with
  | Undef => exact .undef _
  | Byte b => exact .byte b
  | Fragment v q n =>
    exact .frag _ _ _ _ ((val_inject_id v v).mpr (.lessdef_refl v))

/-- `Memdata.memval_inject_compose`. -/
theorem memval_inject_compose (f f' : Val.Meminj) (v1 v2 v3 : Memval)
    (h1 : memval_inject f v1 v2) (h2 : memval_inject f' v2 v3) :
    memval_inject (compose_meminj f f') v1 v3 := by
  cases h1 with
  | byte n =>
    cases h2
    exact .byte n
  | frag va vb q n hv =>
    cases h2
    rename_i vc hv'
    exact .frag _ _ _ _ (val_inject_compose f f' _ _ _ hv hv')
  | undef _ => exact .undef _

/-! ## Breaking 64-bit memory accesses into two 32-bit accesses
    (continued: the `memval`-level lemmas; the byte-level ones are above) -/

/-- `Memdata.length_proj_bytes`. -/
theorem length_proj_bytes (l : List Memval) (b : List LCC.Byte)
    (h : proj_bytes l = some b) : b.length = l.length := by
  induction l generalizing b with
  | nil => cases h; rfl
  | cons a l ih =>
    cases a with
    | Undef => exact absurd h (by simp [proj_bytes])
    | Fragment v q n => exact absurd h (by simp [proj_bytes])
    | Byte b' =>
      simp only [proj_bytes] at h
      cases hl : proj_bytes l with
      | none => rw [hl] at h; cases h
      | some bl =>
        rw [hl] at h
        cases h
        simp [ih bl hl]

/-- `Memdata.proj_bytes_append`. -/
theorem proj_bytes_append (l2 l1 : List Memval) :
    proj_bytes (l1 ++ l2) =
      match proj_bytes l1, proj_bytes l2 with
      | some b1, some b2 => some (b1 ++ b2)
      | _, _ => none := by
  induction l1 with
  | nil =>
    simp only [List.nil_append, proj_bytes]
    cases proj_bytes l2 <;> rfl
  | cons a l1 ih =>
    cases a with
    | Undef => rfl
    | Fragment v q n => rfl
    | Byte b =>
      simp only [List.cons_append, proj_bytes, ih]
      cases proj_bytes l1 <;> cases proj_bytes l2 <;> rfl

/-- `Memdata.decode_val_int64` (32-bit targets only: vacuous on x86-64,
    where `Archi.ptr64 = true` contradicts the hypothesis; the byte-level
    content lives in `bytes_of_int64`/`bytes_of_int_append` above). -/
theorem decode_val_int64 (l1 l2 : List Memval)
    (_h1 : l1.length = 4) (_h2 : l2.length = 4) (h : Archi.ptr64 = false) :
    Val.lessdef
      (decode_val Mint64 (l1 ++ l2))
      (Val.longofwords
        (decode_val Mint32 (if Archi.big_endian then l1 else l2))
        (decode_val Mint32 (if Archi.big_endian then l2 else l1))) :=
  absurd h (by decide)

/-- `Memdata.encode_val_int64` (32-bit targets only: vacuous on x86-64,
    where `Archi.ptr64 = true` contradicts the hypothesis). -/
theorem encode_val_int64 (v : Val) (h : Archi.ptr64 = false) :
    encode_val Mint64 v =
      encode_val Mint32 (if Archi.big_endian then Val.hiword v
                         else Val.loword v) ++
      encode_val Mint32 (if Archi.big_endian then Val.loword v
                         else Val.hiword v) :=
  absurd h (by decide)

end LCC
