/-
  LCC — Lean C Compiler
  Port of CompCert `common/Values.v` — the type of values used in the dynamic
  semantics of all intermediate languages, the operations over values, and the
  `lessdef` / `inject` relations that drive every simulation proof.

  Conventions and deviations:
  - Coq `val` → `Val`; Coq `Module Val` → `namespace Val`; the constructors
    are `export`ed so that `Vint`, `Vptr`, ... read as in CompCert.
  - `Val.eq` (sumbool) → the derived `DecidableEq Val` instance.
  - CompCert functorizes `Ptrofs` over `Archi.ptr64`. Here `Archi.ptr64 = true`
    and `Ptrofs := BitVec 64 = Int64` (LCC/Common/AST.lean), so the thin
    namespace `POfs` below aliases the `I64` operations; downstream code reads
    `POfs.add` where CompCert reads `Ptrofs.add`.
    TODO(archi): revisit if a 32-bit target is ever configured.
  - Operation definitions keep Coq's `if Archi.ptr64 then … else …` structure
    (our value is definitionally `true`, so everything still reduces) to keep a
    32-bit port possible; proofs, however, freely exploit `ptr64 = true`.
  - Bit-width arguments (`zero_ext`, `sign_ext`, ...) are `Nat`, following
    `LCC.I32.zero_ext` (Coq uses `Z`).
  - Float/Float32 arithmetic and int↔float conversions come from
    LCC/Lib/Floats.lean (`Float.add`, `Float.to_int`, ...); only
    `Float.from_words` is still missing there and is gap-filled below.
-/
import LCC.Common.AST

namespace LCC

/-! ## Missing `Int`/`Int64` operations

  Operations of Integers.v used by Values.v that LCC/Lib/Integers.lean does
  not provide yet. They are defined here, in the `I32`/`I64` namespaces, with
  their CompCert names.
  TODO(integers): move to LCC/Lib/Integers.lean with the rest of the module. -/

namespace I32

/-- Integers.v `Int.mulhs`: high half of the full signed product
    (Coq `Z.div` is floor division, hence `Int.fdiv`). -/
def mulhs (x y : Int32) : Int32 := repr ((signed x * signed y).fdiv modulus)

/-- Integers.v `Int.mulhu`: high half of the full unsigned product. -/
def mulhu (x y : Int32) : Int32 := repr ((unsigned x * unsigned y).fdiv modulus)

end I32

namespace I64

/-- Integers.v `Int64.iwordsize'`: the wordsize (64) as a 32-bit integer. -/
def iwordsize' : Int32 := I32.repr 64

/-- Integers.v `Int64.shl'`: left shift by a 32-bit amount. -/
def shl' (x : Int64) (y : Int32) : Int64 := shl x (repr (I32.unsigned y))

/-- Integers.v `Int64.shr'`: arithmetic right shift by a 32-bit amount. -/
def shr' (x : Int64) (y : Int32) : Int64 := shr x (repr (I32.unsigned y))

/-- Integers.v `Int64.shru'`: logical right shift by a 32-bit amount. -/
def shru' (x : Int64) (y : Int32) : Int64 := shru x (repr (I32.unsigned y))

/-- Integers.v `Int64.rol` (cf. `I32.rol`). -/
def rol (x y : Int64) : Int64 := x.rotateLeft y.toNat

/-- Integers.v `Int64.ror` (cf. `I32.ror`). -/
def ror (x y : Int64) : Int64 := x.rotateRight y.toNat

/-- Integers.v `Int64.rolm`: rotate-left and mask. -/
def rolm (x a m : Int64) : Int64 := and (rol x a) m

/-- Integers.v `Int64.mulhs` (cf. `I32.mulhs`). -/
def mulhs (x y : Int64) : Int64 := repr ((signed x * signed y).fdiv modulus)

/-- Integers.v `Int64.mulhu` (cf. `I32.mulhu`). -/
def mulhu (x y : Int64) : Int64 := repr ((unsigned x * unsigned y).fdiv modulus)

/-- Integers.v `Int64.mul'`: full 64-bit product of two 32-bit integers. -/
def mul' (x y : Int32) : Int64 := repr (I32.unsigned x * I32.unsigned y)

/-- Integers.v `Int64.zero_ext` (cf. `I32.zero_ext`). -/
def zero_ext (n : Nat) (x : Int64) : Int64 := (x.setWidth n).setWidth 64

/-- Integers.v `Int64.sign_ext` (cf. `I32.sign_ext`). -/
def sign_ext (n : Nat) (x : Int64) : Int64 := (x.setWidth n).signExtend 64

/-- Integers.v `Int64.cmp`: signed comparison (cf. `I32.cmp`). -/
def cmp : Comparison → Int64 → Int64 → Bool
  | .Ceq, x, y => eq x y
  | .Cne, x, y => !(eq x y)
  | .Clt, x, y => lt x y
  | .Cle, x, y => !(lt y x)
  | .Cgt, x, y => lt y x
  | .Cge, x, y => !(lt x y)

/-- Integers.v `Int64.cmpu`: unsigned comparison (cf. `I32.cmpu`). -/
def cmpu : Comparison → Int64 → Int64 → Bool
  | .Ceq, x, y => eq x y
  | .Cne, x, y => !(eq x y)
  | .Clt, x, y => ltu x y
  | .Cle, x, y => !(ltu y x)
  | .Cgt, x, y => ltu y x
  | .Cge, x, y => !(ltu x y)

/-- `Int64.eq_true` (cf. `I32.eq_true`). -/
theorem eq_true (x : Int64) : eq x x = true := by simp [eq]

/-- `Int64.eq_false` (cf. `I32.eq_false`). -/
theorem eq_false (x y : Int64) (h : x ≠ y) : eq x y = false := by
  show (x == y) = false
  cases hb : (x == y) with
  | false => rfl
  | true => exact absurd (eq_of_beq hb) h

/-- `Int64.eq_sym` (cf. `I32.eq_sym`). -/
theorem eq_sym (x y : Int64) : eq x y = eq y x := by
  by_cases h : x = y
  · subst h; rfl
  · rw [eq_false x y h, eq_false y x (fun hc => h hc.symm)]

/-- `Int64.same_if_eq` (cf. `I32.same_if_eq`). -/
theorem same_if_eq (x y : Int64) (h : eq x y = true) : x = y :=
  eq_of_beq h

/-- `Int64.negate_cmp` (cf. `I32.negate_cmp`). -/
theorem negate_cmp (c : Comparison) (x y : Int64) :
    cmp (negateComparison c) x y = !(cmp c x y) := by
  cases c <;> simp [cmp, negateComparison]

/-- `Int64.negate_cmpu` (cf. `I32.negate_cmpu`). -/
theorem negate_cmpu (c : Comparison) (x y : Int64) :
    cmpu (negateComparison c) x y = !(cmpu c x y) := by
  cases c <;> simp [cmpu, negateComparison]

/-- `Int64.swap_cmp` (cf. `I32.swap_cmp`). -/
theorem swap_cmp (c : Comparison) (x y : Int64) :
    cmp (swapComparison c) x y = cmp c y x := by
  cases c <;> simp [cmp, swapComparison, eq_sym x y]

/-- `Int64.swap_cmpu` (cf. `I32.swap_cmpu`). -/
theorem swap_cmpu (c : Comparison) (x y : Int64) :
    cmpu (swapComparison c) x y = cmpu c y x := by
  cases c <;> simp [cmpu, swapComparison, eq_sym x y]

end I64

/-! ## Missing `Float` operation

  Floats.v operation used by Values.v that LCC/Lib/Floats.lean lists as TODO
  (`from_words`); its Coq definition is exactly `of_bits ∘ Int64.ofwords`,
  both of which exist, so it is gap-filled here.
  TODO(floats): move to LCC/Lib/Floats.lean with the rest of the module. -/

namespace Float

/-- Floats.v `Float.from_words`: recombine a double from its two 32-bit
    halves (`of_bits (Int64.ofwords hi lo)`). -/
def from_words (hi lo : Int32) : Float := of_bits (I64.ofwords hi lo)

end Float

/-! ## Blocks -/

/-- Values.v `block`: memory block identifiers are positives. -/
abbrev Block := Pos

/-- Values.v `eq_block := peq`: decidable equality on blocks — the derived
    `DecidableEq Pos` instance; `if b1 = b2 then … else …` replaces Coq's
    `if eq_block b1 b2 then … else …`. -/
abbrev eq_block (b1 b2 : Block) : Decidable (b1 = b2) := inferInstance

/-! ## Pointer offsets

  CompCert's `Ptrofs` module is the `Integers.Make` functor at the pointer
  wordsize. With `Archi.ptr64 = true` we have `Ptrofs = BitVec 64 = Int64`,
  so `POfs` just aliases `I64` (plus the conversions of Integers.v's
  "Injections/projections" section for `Ptrofs`). Downstream code reads
  `POfs.add` where CompCert reads `Ptrofs.add`. -/

namespace POfs

/-- `Ptrofs.repr`. -/
def repr : Int → Ptrofs := I64.repr

/-- `Ptrofs.unsigned`. -/
def unsigned : Ptrofs → Int := I64.unsigned

/-- `Ptrofs.max_unsigned`. -/
def max_unsigned : Int := I64.max_unsigned

/-- `Ptrofs.zero`. -/
def zero : Ptrofs := I64.zero

/-- `Ptrofs.one`. -/
def one : Ptrofs := I64.one

/-- `Ptrofs.eq`. -/
def eq : Ptrofs → Ptrofs → Bool := I64.eq

/-- `Ptrofs.add`. -/
def add : Ptrofs → Ptrofs → Ptrofs := I64.add

/-- `Ptrofs.sub`. -/
def sub : Ptrofs → Ptrofs → Ptrofs := I64.sub

/-- `Ptrofs.neg`. -/
def neg : Ptrofs → Ptrofs := I64.neg

/-- `Ptrofs.cmpu`. -/
def cmpu : Comparison → Ptrofs → Ptrofs → Bool := I64.cmpu

/-- `Ptrofs.of_int`: zero-extension of a 32-bit integer. -/
def of_int (n : Int32) : Ptrofs := repr (I32.unsigned n)

/-- `Ptrofs.of_int64`. -/
def of_int64 (n : Int64) : Ptrofs := repr (I64.unsigned n)

/-- `Ptrofs.to_int`: truncation to a 32-bit integer. -/
def to_int (n : Ptrofs) : Int32 := I32.repr (unsigned n)

/-- `Ptrofs.to_int64`. -/
def to_int64 (n : Ptrofs) : Int64 := I64.repr (unsigned n)

/-- `Ptrofs.of_int64` is the identity at `ptr64 = true`
    (Integers.v `Ptrofs.of_int64_to_int64`-style agreement lemma). -/
theorem of_int64_eq (n : Int64) : of_int64 n = n := I64.repr_unsigned n

/-- `Ptrofs.to_int64` is the identity at `ptr64 = true`
    (Integers.v `Ptrofs.to_int64_of_int64`-style agreement lemma). -/
theorem to_int64_eq (n : Ptrofs) : to_int64 n = n := I64.repr_unsigned n

/-- `Ptrofs.add_commut`. -/
theorem add_commut (x y : Ptrofs) : add x y = add y x := I64.add_commut x y

/-- `Ptrofs.add_assoc`. -/
theorem add_assoc (x y z : Ptrofs) : add (add x y) z = add x (add y z) :=
  I64.add_assoc x y z

/-- `Ptrofs.add_zero`. -/
theorem add_zero (x : Ptrofs) : add x zero = x := I64.add_zero x

/-- `Ptrofs.neg_involutive`. -/
theorem neg_involutive (x : Ptrofs) : neg (neg x) = x := I64.neg_involutive x

/-- `Ptrofs.sub_add_opp`. -/
theorem sub_add_opp (x y : Ptrofs) : sub x y = add x (neg y) :=
  I64.sub_add_opp x y

/-- `Ptrofs.sub_add_l` (cf. `I32.sub_add_l`; not yet in `I64`). -/
theorem sub_add_l (x y z : Ptrofs) : sub (add x y) z = add (sub x z) y := by
  show x + y - z = x - z + y
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.add_comm y (-z), ← BitVec.add_assoc]

/-- `Ptrofs.sub_add_r` (cf. `I32.sub_add_r`; not yet in `I64`). -/
theorem sub_add_r (x y z : Ptrofs) : sub x (add y z) = add (sub x z) (neg y) := by
  show x - (y + z) = x - z + -y
  rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg,
    BitVec.sub_eq_add_neg, BitVec.add_comm (-y) (-z), ← BitVec.add_assoc]

/-- `Ptrofs.sub_shifted` (cf. `I32.sub_shifted`; not yet in `I64`). -/
theorem sub_shifted (x y z : Ptrofs) : sub (add x z) (add y z) = sub x y := by
  show x + z - (y + z) = x - y
  rw [BitVec.sub_eq_iff_eq_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- `Ptrofs.repr` is additive (Integers.v proves this via `eqm_samerepr`). -/
theorem repr_add (x y : Int) : repr (x + y) = add (repr x) (repr y) :=
  BitVec.ofInt_add ..

/-- `Ptrofs.negate_cmpu` (via `I64.negate_cmpu`). -/
theorem negate_cmpu (c : Comparison) (x y : Ptrofs) :
    cmpu (negateComparison c) x y = !(cmpu c x y) := I64.negate_cmpu c x y

/-- `Ptrofs.swap_cmpu` (via `I64.swap_cmpu`). -/
theorem swap_cmpu (c : Comparison) (x y : Ptrofs) :
    cmpu (swapComparison c) x y = cmpu c y x := I64.swap_cmpu c x y

end POfs

/-! ## Values -/

/-- Values.v `val`: a value is either:
    - a machine integer (`Vint`, 32 bits, or `Vlong`, 64 bits);
    - a floating-point number (`Vfloat`, double precision, or `Vsingle`,
      single precision);
    - a pointer (`Vptr`): a pair of a memory block and an integer offset
      within this block;
    - the `Vundef` value denoting an arbitrary bit pattern, such as the value
      of an uninitialized variable. -/
inductive Val : Type where
  | Vundef : Val
  | Vint (n : Int32) : Val
  | Vlong (n : Int64) : Val
  | Vfloat (f : Float) : Val
  | Vsingle (f : Float32') : Val
  | Vptr (b : Block) (ofs : Ptrofs) : Val
  deriving DecidableEq

export Val (Vundef Vint Vlong Vfloat Vsingle Vptr)

instance : Inhabited Val := ⟨Vundef⟩

/-- Values.v `Vzero`. -/
def Vzero : Val := Vint I32.zero

/-- Values.v `Vone`. -/
def Vone : Val := Vint I32.one

/-- Values.v `Vmone`. -/
def Vmone : Val := Vint I32.mone

/-- Values.v `Vtrue`. -/
def Vtrue : Val := Vint I32.one

/-- Values.v `Vfalse`. -/
def Vfalse : Val := Vint I32.zero

/-- Values.v `Vnullptr`. -/
def Vnullptr : Val := if Archi.ptr64 then Vlong I64.zero else Vint I32.zero

/-- Values.v `Vptrofs`. -/
def Vptrofs (n : Ptrofs) : Val :=
  if Archi.ptr64 then Vlong (POfs.to_int64 n) else Vint (POfs.to_int n)

/-! ## Operations over values

  The namespace `Val` (Coq `Module Val`) defines a number of arithmetic and
  logical operations over type `Val`. Most of these operations are
  straightforward extensions of the corresponding integer or floating-point
  operations. -/

namespace Val

/- Values.v `Val.eq`: decidable equality on values — the derived
   `DecidableEq Val` instance. -/

/-- Values.v `Val.has_type`. -/
def has_type (v : Val) (t : Typ) : Prop :=
  match v, t with
  | Vundef, _ => True
  | Vint _, .Tint => True
  | Vlong _, .Tlong => True
  | Vfloat _, .Tfloat => True
  | Vsingle _, .Tsingle => True
  | Vptr _ _, .Tint => Archi.ptr64 = false
  | Vptr _ _, .Tlong => Archi.ptr64 = true
  | Vint _, .Tany32 => True
  | Vsingle _, .Tany32 => True
  | Vptr _ _, .Tany32 => Archi.ptr64 = false
  | _, .Tany64 => True
  | _, _ => False

/-- Values.v `Val.has_type_list`. -/
def has_type_list : List Val → List Typ → Prop
  | [], [] => True
  | v1 :: vs, t1 :: ts => has_type v1 t1 ∧ has_type_list vs ts
  | _, _ => False

/-- Values.v `Val.has_opttype`. -/
def has_opttype (v : Val) (ot : Option Typ) : Prop :=
  match ot with
  | none => v = Vundef
  | some t => has_type v t

/-- Values.v `Val.Vptr_has_type`. -/
theorem Vptr_has_type (b : Block) (ofs : Ptrofs) : has_type (Vptr b ofs) Tptr :=
  rfl

/-- Values.v `Val.Vnullptr_has_type`. -/
theorem Vnullptr_has_type : has_type Vnullptr Tptr := trivial

/-- Values.v `Val.has_subtype`. -/
theorem has_subtype (ty1 ty2 : Typ) (v : Val)
    (h : subtype ty1 ty2 = true) (h0 : has_type v ty1) : has_type v ty2 := by
  cases ty1 <;> cases ty2 <;> cases v <;> simp_all [subtype, has_type]

/-- Values.v `Val.has_subtype_list`. -/
theorem has_subtype_list (tyl1 tyl2 : List Typ) (vl : List Val)
    (h : subtype_list tyl1 tyl2 = true) (h0 : has_type_list vl tyl1) :
    has_type_list vl tyl2 := by
  induction tyl1 generalizing tyl2 vl with
  | nil =>
    cases tyl2 with
    | nil =>
      cases vl with
      | nil => trivial
      | cons v vs => exact h0.elim
    | cons t2 ts2 => exact Bool.noConfusion h
  | cons t1 ts1 ih =>
    cases tyl2 with
    | nil => exact Bool.noConfusion h
    | cons t2 ts2 =>
      cases vl with
      | nil => exact h0.elim
      | cons v vs =>
        simp only [subtype_list, Bool.and_eq_true] at h
        exact ⟨has_subtype t1 t2 v h.1 h0.1, ih ts2 vs h.2 h0.2⟩

/-- Values.v `Val.has_type_dec`. -/
instance has_type_dec (v : Val) (t : Typ) : Decidable (has_type v t) := by
  cases v <;> cases t <;> simp only [has_type] <;> infer_instance

/-- Values.v `Val.has_argtype`: strict matching between values and extended
    types: the value cannot be `Vundef`, unless the type is `Xvoid`. This
    matching is used to characterize arguments to function calls. -/
def has_argtype (v : Val) (x : Xtype) : Prop :=
  match x, v with
  | .Xbool, Vint n => n = I32.zero ∨ n = I32.one
  | .Xint8signed, Vint n => n = I32.sign_ext 8 n
  | .Xint8unsigned, Vint n => n = I32.zero_ext 8 n
  | .Xint16signed, Vint n => n = I32.sign_ext 16 n
  | .Xint16unsigned, Vint n => n = I32.zero_ext 16 n
  | .Xint, Vint _ => True
  | .Xint, Vptr _ _ => Archi.ptr64 = false
  | .Xlong, Vlong _ => True
  | .Xlong, Vptr _ _ => Archi.ptr64 = true
  | .Xfloat, Vfloat _ => True
  | .Xsingle, Vsingle _ => True
  | .Xptr, Vptr _ _ => True
  | .Xptr, Vint _ => Archi.ptr64 = false
  | .Xptr, Vlong _ => Archi.ptr64 = true
  | .Xany32, Vint _ => True
  | .Xany32, Vsingle _ => True
  | .Xany32, Vptr _ _ => Archi.ptr64 = false
  | .Xany64, Vint _ => True
  | .Xany64, Vlong _ => True
  | .Xany64, Vptr _ _ => True
  | .Xany64, Vsingle _ => True
  | .Xany64, Vfloat _ => True
  | .Xvoid, _ => True
  | _, _ => False

/-- Values.v `Val.has_argtype_list` (`list_forall2` → `ListForall2` from
    LCC/Lib/Coqlib.lean). -/
def has_argtype_list : List Val → List Xtype → Prop := ListForall2 has_argtype

/-- Values.v `Val.has_rettype`: lax matching between values and extended
    types: `Vundef` belongs to every type. This matching is used to
    characterize return values from external calls and built-in functions. -/
def has_rettype (v : Val) (r : Xtype) : Prop :=
  match r, v with
  | .Xbool, Vint n => n = I32.zero ∨ n = I32.one
  | .Xint8signed, Vint n => n = I32.sign_ext 8 n
  | .Xint8unsigned, Vint n => n = I32.zero_ext 8 n
  | .Xint16signed, Vint n => n = I32.sign_ext 16 n
  | .Xint16unsigned, Vint n => n = I32.zero_ext 16 n
  | .Xint, Vint _ => True
  | .Xint, Vptr _ _ => Archi.ptr64 = false
  | .Xlong, Vlong _ => True
  | .Xlong, Vptr _ _ => Archi.ptr64 = true
  | .Xfloat, Vfloat _ => True
  | .Xsingle, Vsingle _ => True
  | .Xptr, Vptr _ _ => True
  | .Xptr, Vint _ => Archi.ptr64 = false
  | .Xptr, Vlong _ => Archi.ptr64 = true
  | .Xany32, Vint _ => True
  | .Xany32, Vsingle _ => True
  | .Xany32, Vptr _ _ => Archi.ptr64 = false
  | .Xany64, _ => True
  | _, Vundef => True
  | _, _ => False

/-- Values.v `Val.has_proj_xtype`. -/
theorem has_proj_xtype (v : Val) (t : Xtype) (h : has_rettype v t) :
    has_type v (proj_xtype t) := by
  cases t <;> cases v <;>
    first
    | trivial
    | exact h
    | exact h.elim
    | exact Bool.noConfusion h

/-- Values.v `Val.has_inj_type`. -/
theorem has_inj_type (v : Val) (t : Typ) (h : has_type v t) :
    has_rettype v (inj_type t) := by
  cases v <;> cases t <;> simp_all [has_type, has_rettype, inj_type]

/-- Values.v `Val.bool_of_val`: truth values. Non-zero integers are treated
    as `true`. The integer 0 (also used to represent the null pointer) is
    `false`. Other values are neither true nor false. -/
inductive bool_of_val : Val → Bool → Prop where
  | bool_of_val_int (n : Int32) : bool_of_val (Vint n) (!(I32.eq n I32.zero))

/-! ### Arithmetic operations -/

/-- Values.v `Val.neg`. -/
def neg (v : Val) : Val :=
  match v with
  | Vint n => Vint (I32.neg n)
  | _ => Vundef

/-- Values.v `Val.negf`. -/
def negf (v : Val) : Val :=
  match v with
  | Vfloat f => Vfloat (Float.neg f)
  | _ => Vundef

/-- Values.v `Val.absf`. -/
def absf (v : Val) : Val :=
  match v with
  | Vfloat f => Vfloat (Float.abs f)
  | _ => Vundef

/-- Values.v `Val.negfs`. -/
def negfs (v : Val) : Val :=
  match v with
  | Vsingle f => Vsingle (Float32'.neg f)
  | _ => Vundef

/-- Values.v `Val.absfs`. -/
def absfs (v : Val) : Val :=
  match v with
  | Vsingle f => Vsingle (Float32'.abs f)
  | _ => Vundef

/-- Values.v `Val.maketotal`. -/
def maketotal (ov : Option Val) : Val :=
  match ov with
  | some v => v
  | none => Vundef

/-- Values.v `Val.intoffloat`. -/
def intoffloat (v : Val) : Option Val :=
  match v with
  | Vfloat f => (Float.to_int f).map Vint
  | _ => none

/-- Values.v `Val.intuoffloat`. -/
def intuoffloat (v : Val) : Option Val :=
  match v with
  | Vfloat f => (Float.to_intu f).map Vint
  | _ => none

/-- Values.v `Val.floatofint`. -/
def floatofint (v : Val) : Option Val :=
  match v with
  | Vint n => some (Vfloat (Float.of_int n))
  | _ => none

/-- Values.v `Val.floatofintu`. -/
def floatofintu (v : Val) : Option Val :=
  match v with
  | Vint n => some (Vfloat (Float.of_intu n))
  | _ => none

/-- Values.v `Val.intofsingle`. -/
def intofsingle (v : Val) : Option Val :=
  match v with
  | Vsingle f => (Float32'.to_int f).map Vint
  | _ => none

/-- Values.v `Val.intuofsingle`. -/
def intuofsingle (v : Val) : Option Val :=
  match v with
  | Vsingle f => (Float32'.to_intu f).map Vint
  | _ => none

/-- Values.v `Val.singleofint`. -/
def singleofint (v : Val) : Option Val :=
  match v with
  | Vint n => some (Vsingle (Float32'.of_int n))
  | _ => none

/-- Values.v `Val.singleofintu`. -/
def singleofintu (v : Val) : Option Val :=
  match v with
  | Vint n => some (Vsingle (Float32'.of_intu n))
  | _ => none

/-- Values.v `Val.negint`. -/
def negint (v : Val) : Val :=
  match v with
  | Vint n => Vint (I32.neg n)
  | _ => Vundef

/-- Values.v `Val.notint`. -/
def notint (v : Val) : Val :=
  match v with
  | Vint n => Vint (I32.not n)
  | _ => Vundef

/-- Values.v `Val.of_bool`. -/
def of_bool (b : Bool) : Val := if b then Vtrue else Vfalse

/-- Values.v `Val.is_bool` (`Val.eq` → `decide` on the derived equality). -/
def is_bool (v : Val) : Bool := decide (v = Vtrue) || decide (v = Vfalse)

/-- Values.v `Val.norm_bool`. -/
def norm_bool (v : Val) : Val := if is_bool v then v else Vundef

/-- Values.v `Val.boolval`. -/
def boolval (v : Val) : Val :=
  match v with
  | Vint n => of_bool (!(I32.eq n I32.zero))
  | Vptr _ _ => Vtrue
  | _ => Vundef

/-- Values.v `Val.notbool`. -/
def notbool (v : Val) : Val :=
  match v with
  | Vint n => of_bool (I32.eq n I32.zero)
  | Vptr _ _ => Vfalse
  | _ => Vundef

/-- Values.v `Val.zero_ext` (width in `Nat`, following `I32.zero_ext`). -/
def zero_ext (nbits : Nat) (v : Val) : Val :=
  match v with
  | Vint n => Vint (I32.zero_ext nbits n)
  | _ => Vundef

/-- Values.v `Val.sign_ext` (width in `Nat`, following `I32.sign_ext`). -/
def sign_ext (nbits : Nat) (v : Val) : Val :=
  match v with
  | Vint n => Vint (I32.sign_ext nbits n)
  | _ => Vundef

/-- Values.v `Val.singleoffloat`. -/
def singleoffloat (v : Val) : Val :=
  match v with
  | Vfloat f => Vsingle (Float.to_single f)
  | _ => Vundef

/-- Values.v `Val.floatofsingle`. -/
def floatofsingle (v : Val) : Val :=
  match v with
  | Vsingle f => Vfloat (Float.of_single f)
  | _ => Vundef

/-- Values.v `Val.add`. -/
def add (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (I32.add n1 n2)
  | Vptr b1 ofs1, Vint n2 =>
      if Archi.ptr64 then Vundef
      else Vptr b1 (POfs.add ofs1 (POfs.of_int n2))
  | Vint n1, Vptr b2 ofs2 =>
      if Archi.ptr64 then Vundef
      else Vptr b2 (POfs.add ofs2 (POfs.of_int n1))
  | _, _ => Vundef

/-- Values.v `Val.sub`. -/
def sub (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (I32.sub n1 n2)
  | Vptr b1 ofs1, Vint n2 =>
      if Archi.ptr64 then Vundef
      else Vptr b1 (POfs.sub ofs1 (POfs.of_int n2))
  | Vptr b1 ofs1, Vptr b2 ofs2 =>
      if Archi.ptr64 then Vundef
      else if b1 = b2 then Vint (POfs.to_int (POfs.sub ofs1 ofs2)) else Vundef
  | _, _ => Vundef

/-- Values.v `Val.mul`. -/
def mul (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (I32.mul n1 n2)
  | _, _ => Vundef

/-- Values.v `Val.mulhs`. -/
def mulhs (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (I32.mulhs n1 n2)
  | _, _ => Vundef

/-- Values.v `Val.mulhu`. -/
def mulhu (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (I32.mulhu n1 n2)
  | _, _ => Vundef

/-- Values.v `Val.divs`. -/
def divs (v1 v2 : Val) : Option Val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if I32.eq n2 I32.zero
         || (I32.eq n1 (I32.repr I32.min_signed) && I32.eq n2 I32.mone)
      then none
      else some (Vint (I32.divs n1 n2))
  | _, _ => none

/-- Values.v `Val.mods`. -/
def mods (v1 v2 : Val) : Option Val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if I32.eq n2 I32.zero
         || (I32.eq n1 (I32.repr I32.min_signed) && I32.eq n2 I32.mone)
      then none
      else some (Vint (I32.mods n1 n2))
  | _, _ => none

/-- Values.v `Val.divu`. -/
def divu (v1 v2 : Val) : Option Val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if I32.eq n2 I32.zero then none else some (Vint (I32.divu n1 n2))
  | _, _ => none

/-- Values.v `Val.modu`. -/
def modu (v1 v2 : Val) : Option Val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if I32.eq n2 I32.zero then none else some (Vint (I32.modu n1 n2))
  | _, _ => none

-- TODO(integers): `add_carry`, `sub_overflow`, `negative`, `shr_carry`,
-- `shrx` need `Int.add_carry`/`Int.sub_overflow`/`Int.negative`/
-- `Int.shr_carry`/`Int.shrx`, none of which are in LCC/Lib/Integers.lean yet.

/-- Values.v `Val.and`. -/
def and (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (I32.and n1 n2)
  | _, _ => Vundef

/-- Values.v `Val.or`. -/
def or (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (I32.or n1 n2)
  | _, _ => Vundef

/-- Values.v `Val.xor`. -/
def xor (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (I32.xor n1 n2)
  | _, _ => Vundef

/-- Values.v `Val.shl`. -/
def shl (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if I32.ltu n2 I32.iwordsize then Vint (I32.shl n1 n2) else Vundef
  | _, _ => Vundef

/-- Values.v `Val.shr`. -/
def shr (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if I32.ltu n2 I32.iwordsize then Vint (I32.shr n1 n2) else Vundef
  | _, _ => Vundef

/-- Values.v `Val.shru`. -/
def shru (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if I32.ltu n2 I32.iwordsize then Vint (I32.shru n1 n2) else Vundef
  | _, _ => Vundef

/-- Values.v `Val.rol`. -/
def rol (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (I32.rol n1 n2)
  | _, _ => Vundef

/-- Values.v `Val.rolm`. -/
def rolm (v : Val) (amount mask : Int32) : Val :=
  match v with
  | Vint n => Vint (I32.rolm n amount mask)
  | _ => Vundef

/-- Values.v `Val.ror`. -/
def ror (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (I32.ror n1 n2)
  | _, _ => Vundef

/-- Values.v `Val.addf`. -/
def addf (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vfloat f1, Vfloat f2 => Vfloat (Float.add f1 f2)
  | _, _ => Vundef

/-- Values.v `Val.subf`. -/
def subf (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vfloat f1, Vfloat f2 => Vfloat (Float.sub f1 f2)
  | _, _ => Vundef

/-- Values.v `Val.mulf`. -/
def mulf (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vfloat f1, Vfloat f2 => Vfloat (Float.mul f1 f2)
  | _, _ => Vundef

/-- Values.v `Val.divf`. -/
def divf (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vfloat f1, Vfloat f2 => Vfloat (Float.div f1 f2)
  | _, _ => Vundef

/-- Values.v `Val.floatofwords`. -/
def floatofwords (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vfloat (Float.from_words n1 n2)
  | _, _ => Vundef

/-- Values.v `Val.addfs`. -/
def addfs (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vsingle f1, Vsingle f2 => Vsingle (Float32'.add f1 f2)
  | _, _ => Vundef

/-- Values.v `Val.subfs`. -/
def subfs (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vsingle f1, Vsingle f2 => Vsingle (Float32'.sub f1 f2)
  | _, _ => Vundef

/-- Values.v `Val.mulfs`. -/
def mulfs (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vsingle f1, Vsingle f2 => Vsingle (Float32'.mul f1 f2)
  | _, _ => Vundef

/-- Values.v `Val.divfs`. -/
def divfs (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vsingle f1, Vsingle f2 => Vsingle (Float32'.div f1 f2)
  | _, _ => Vundef

/-! ### Operations on 64-bit integers -/

/-- Values.v `Val.longofwords`. -/
def longofwords (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vlong (I64.ofwords n1 n2)
  | _, _ => Vundef

/-- Values.v `Val.loword`. -/
def loword (v : Val) : Val :=
  match v with
  | Vlong n => Vint (I64.loword n)
  | _ => Vundef

/-- Values.v `Val.hiword`. -/
def hiword (v : Val) : Val :=
  match v with
  | Vlong n => Vint (I64.hiword n)
  | _ => Vundef

/-- Values.v `Val.negl`. -/
def negl (v : Val) : Val :=
  match v with
  | Vlong n => Vlong (I64.neg n)
  | _ => Vundef

/-- Values.v `Val.notl`. -/
def notl (v : Val) : Val :=
  match v with
  | Vlong n => Vlong (I64.not n)
  | _ => Vundef

/-- Values.v `Val.longofint`. -/
def longofint (v : Val) : Val :=
  match v with
  | Vint n => Vlong (I64.repr (I32.signed n))
  | _ => Vundef

/-- Values.v `Val.longofintu`. -/
def longofintu (v : Val) : Val :=
  match v with
  | Vint n => Vlong (I64.repr (I32.unsigned n))
  | _ => Vundef

/-- Values.v `Val.longoffloat`. -/
def longoffloat (v : Val) : Option Val :=
  match v with
  | Vfloat f => (Float.to_long f).map Vlong
  | _ => none

/-- Values.v `Val.longuoffloat`. -/
def longuoffloat (v : Val) : Option Val :=
  match v with
  | Vfloat f => (Float.to_longu f).map Vlong
  | _ => none

/-- Values.v `Val.longofsingle`. -/
def longofsingle (v : Val) : Option Val :=
  match v with
  | Vsingle f => (Float32'.to_long f).map Vlong
  | _ => none

/-- Values.v `Val.longuofsingle`. -/
def longuofsingle (v : Val) : Option Val :=
  match v with
  | Vsingle f => (Float32'.to_longu f).map Vlong
  | _ => none

/-- Values.v `Val.floatoflong`. -/
def floatoflong (v : Val) : Option Val :=
  match v with
  | Vlong n => some (Vfloat (Float.of_long n))
  | _ => none

/-- Values.v `Val.floatoflongu`. -/
def floatoflongu (v : Val) : Option Val :=
  match v with
  | Vlong n => some (Vfloat (Float.of_longu n))
  | _ => none

/-- Values.v `Val.singleoflong`. -/
def singleoflong (v : Val) : Option Val :=
  match v with
  | Vlong n => some (Vsingle (Float32'.of_long n))
  | _ => none

/-- Values.v `Val.singleoflongu`. -/
def singleoflongu (v : Val) : Option Val :=
  match v with
  | Vlong n => some (Vsingle (Float32'.of_longu n))
  | _ => none

/-- Values.v `Val.addl`. -/
def addl (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => Vlong (I64.add n1 n2)
  | Vptr b1 ofs1, Vlong n2 =>
      if Archi.ptr64 then Vptr b1 (POfs.add ofs1 (POfs.of_int64 n2))
      else Vundef
  | Vlong n1, Vptr b2 ofs2 =>
      if Archi.ptr64 then Vptr b2 (POfs.add ofs2 (POfs.of_int64 n1))
      else Vundef
  | _, _ => Vundef

/-- Values.v `Val.subl`. -/
def subl (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => Vlong (I64.sub n1 n2)
  | Vptr b1 ofs1, Vlong n2 =>
      if Archi.ptr64 then Vptr b1 (POfs.sub ofs1 (POfs.of_int64 n2))
      else Vundef
  | Vptr b1 ofs1, Vptr b2 ofs2 =>
      if !Archi.ptr64 then Vundef
      else if b1 = b2 then Vlong (POfs.to_int64 (POfs.sub ofs1 ofs2))
      else Vundef
  | _, _ => Vundef

/-- Values.v `Val.mull`. -/
def mull (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => Vlong (I64.mul n1 n2)
  | _, _ => Vundef

/-- Values.v `Val.mull'`. -/
def mull' (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vlong (I64.mul' n1 n2)
  | _, _ => Vundef

/-- Values.v `Val.mullhs`. -/
def mullhs (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => Vlong (I64.mulhs n1 n2)
  | _, _ => Vundef

/-- Values.v `Val.mullhu`. -/
def mullhu (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => Vlong (I64.mulhu n1 n2)
  | _, _ => Vundef

/-- Values.v `Val.divls`. -/
def divls (v1 v2 : Val) : Option Val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 =>
      if I64.eq n2 I64.zero
         || (I64.eq n1 (I64.repr I64.min_signed) && I64.eq n2 I64.mone)
      then none
      else some (Vlong (I64.divs n1 n2))
  | _, _ => none

/-- Values.v `Val.modls`. -/
def modls (v1 v2 : Val) : Option Val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 =>
      if I64.eq n2 I64.zero
         || (I64.eq n1 (I64.repr I64.min_signed) && I64.eq n2 I64.mone)
      then none
      else some (Vlong (I64.mods n1 n2))
  | _, _ => none

/-- Values.v `Val.divlu`. -/
def divlu (v1 v2 : Val) : Option Val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 =>
      if I64.eq n2 I64.zero then none else some (Vlong (I64.divu n1 n2))
  | _, _ => none

/-- Values.v `Val.modlu`. -/
def modlu (v1 v2 : Val) : Option Val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 =>
      if I64.eq n2 I64.zero then none else some (Vlong (I64.modu n1 n2))
  | _, _ => none

-- TODO(integers): `addl_carry`, `subl_overflow`, `negativel`, `shrxl`,
-- `shrl_carry` need `Int64.add_carry`/`Int64.sub_overflow`/`Int64.negative`/
-- `Int64.shrx'`/`Int64.shr_carry'`.

/-- Values.v `Val.andl`. -/
def andl (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => Vlong (I64.and n1 n2)
  | _, _ => Vundef

/-- Values.v `Val.orl`. -/
def orl (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => Vlong (I64.or n1 n2)
  | _, _ => Vundef

/-- Values.v `Val.xorl`. -/
def xorl (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => Vlong (I64.xor n1 n2)
  | _, _ => Vundef

/-- Values.v `Val.shll`. -/
def shll (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vlong n1, Vint n2 =>
      if I32.ltu n2 I64.iwordsize' then Vlong (I64.shl' n1 n2) else Vundef
  | _, _ => Vundef

/-- Values.v `Val.shrl`. -/
def shrl (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vlong n1, Vint n2 =>
      if I32.ltu n2 I64.iwordsize' then Vlong (I64.shr' n1 n2) else Vundef
  | _, _ => Vundef

/-- Values.v `Val.shrlu`. -/
def shrlu (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vlong n1, Vint n2 =>
      if I32.ltu n2 I64.iwordsize' then Vlong (I64.shru' n1 n2) else Vundef
  | _, _ => Vundef

/-- Values.v `Val.roll`. -/
def roll (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vlong n1, Vint n2 => Vlong (I64.rol n1 (I64.repr (I32.unsigned n2)))
  | _, _ => Vundef

/-- Values.v `Val.rorl`. -/
def rorl (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vlong n1, Vint n2 => Vlong (I64.ror n1 (I64.repr (I32.unsigned n2)))
  | _, _ => Vundef

/-- Values.v `Val.rolml`. -/
def rolml (v : Val) (amount : Int32) (mask : Int64) : Val :=
  match v with
  | Vlong n => Vlong (I64.rolm n (I64.repr (I32.unsigned amount)) mask)
  | _ => Vundef

/-- Values.v `Val.zero_ext_l` (width in `Nat`, following `I64.zero_ext`). -/
def zero_ext_l (nbits : Nat) (v : Val) : Val :=
  match v with
  | Vlong n => Vlong (I64.zero_ext nbits n)
  | _ => Vundef

/-- Values.v `Val.sign_ext_l` (width in `Nat`, following `I64.sign_ext`). -/
def sign_ext_l (nbits : Nat) (v : Val) : Val :=
  match v with
  | Vlong n => Vlong (I64.sign_ext nbits n)
  | _ => Vundef

/-! ### Comparisons

  Values.v Section COMPARISONS. The `valid_ptr` parameter (Coq section
  variable) is passed explicitly; `weak_valid_ptr` is its section-local
  abbreviation. -/

/-- Values.v Section COMPARISONS `weak_valid_ptr`. -/
def weak_valid_ptr (valid_ptr : Block → Int → Bool) (b : Block) (ofs : Int) :
    Bool :=
  valid_ptr b ofs || valid_ptr b (ofs - 1)

/-- Values.v `Val.cmp_bool`. -/
def cmp_bool (c : Comparison) (v1 v2 : Val) : Option Bool :=
  match v1, v2 with
  | Vint n1, Vint n2 => some (I32.cmp c n1 n2)
  | _, _ => none

/-- Values.v `Val.cmp_different_blocks`. -/
def cmp_different_blocks (c : Comparison) : Option Bool :=
  match c with
  | .Ceq => some false
  | .Cne => some true
  | _ => none

/-- Values.v `Val.cmpu_bool`. -/
def cmpu_bool (valid_ptr : Block → Int → Bool) (c : Comparison)
    (v1 v2 : Val) : Option Bool :=
  match v1, v2 with
  | Vint n1, Vint n2 => some (I32.cmpu c n1 n2)
  | Vint n1, Vptr b2 ofs2 =>
      if Archi.ptr64 then none
      else if I32.eq n1 I32.zero
              && weak_valid_ptr valid_ptr b2 (POfs.unsigned ofs2)
      then cmp_different_blocks c
      else none
  | Vptr b1 ofs1, Vptr b2 ofs2 =>
      if Archi.ptr64 then none
      else if b1 = b2 then
        if weak_valid_ptr valid_ptr b1 (POfs.unsigned ofs1)
           && weak_valid_ptr valid_ptr b2 (POfs.unsigned ofs2)
        then some (POfs.cmpu c ofs1 ofs2)
        else none
      else
        if valid_ptr b1 (POfs.unsigned ofs1)
           && valid_ptr b2 (POfs.unsigned ofs2)
        then cmp_different_blocks c
        else none
  | Vptr b1 ofs1, Vint n2 =>
      if Archi.ptr64 then none
      else if I32.eq n2 I32.zero
              && weak_valid_ptr valid_ptr b1 (POfs.unsigned ofs1)
      then cmp_different_blocks c
      else none
  | _, _ => none

/-- Values.v `Val.cmpf_bool`. -/
def cmpf_bool (c : Comparison) (v1 v2 : Val) : Option Bool :=
  match v1, v2 with
  | Vfloat f1, Vfloat f2 => some (Float.cmp c f1 f2)
  | _, _ => none

/-- Values.v `Val.cmpfs_bool`. -/
def cmpfs_bool (c : Comparison) (v1 v2 : Val) : Option Bool :=
  match v1, v2 with
  | Vsingle f1, Vsingle f2 => some (Float32'.cmp c f1 f2)
  | _, _ => none

/-- Values.v `Val.cmpl_bool`. -/
def cmpl_bool (c : Comparison) (v1 v2 : Val) : Option Bool :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => some (I64.cmp c n1 n2)
  | _, _ => none

/-- Values.v `Val.cmplu_bool`. -/
def cmplu_bool (valid_ptr : Block → Int → Bool) (c : Comparison)
    (v1 v2 : Val) : Option Bool :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => some (I64.cmpu c n1 n2)
  | Vlong n1, Vptr b2 ofs2 =>
      if !Archi.ptr64 then none
      else if I64.eq n1 I64.zero
              && weak_valid_ptr valid_ptr b2 (POfs.unsigned ofs2)
      then cmp_different_blocks c
      else none
  | Vptr b1 ofs1, Vptr b2 ofs2 =>
      if !Archi.ptr64 then none
      else if b1 = b2 then
        if weak_valid_ptr valid_ptr b1 (POfs.unsigned ofs1)
           && weak_valid_ptr valid_ptr b2 (POfs.unsigned ofs2)
        then some (POfs.cmpu c ofs1 ofs2)
        else none
      else
        if valid_ptr b1 (POfs.unsigned ofs1)
           && valid_ptr b2 (POfs.unsigned ofs2)
        then cmp_different_blocks c
        else none
  | Vptr b1 ofs1, Vlong n2 =>
      if !Archi.ptr64 then none
      else if I64.eq n2 I64.zero
              && weak_valid_ptr valid_ptr b1 (POfs.unsigned ofs1)
      then cmp_different_blocks c
      else none
  | _, _ => none

/-- Values.v `Val.of_optbool`. -/
def of_optbool (ob : Option Bool) : Val :=
  match ob with
  | some true => Vtrue
  | some false => Vfalse
  | none => Vundef

/-- Values.v `Val.cmp`. -/
def cmp (c : Comparison) (v1 v2 : Val) : Val :=
  of_optbool (cmp_bool c v1 v2)

/-- Values.v `Val.cmpu`. -/
def cmpu (valid_ptr : Block → Int → Bool) (c : Comparison) (v1 v2 : Val) :
    Val :=
  of_optbool (cmpu_bool valid_ptr c v1 v2)

/-- Values.v `Val.cmpf`. -/
def cmpf (c : Comparison) (v1 v2 : Val) : Val :=
  of_optbool (cmpf_bool c v1 v2)

/-- Values.v `Val.cmpfs`. -/
def cmpfs (c : Comparison) (v1 v2 : Val) : Val :=
  of_optbool (cmpfs_bool c v1 v2)

/-- Values.v `Val.cmpl`. -/
def cmpl (c : Comparison) (v1 v2 : Val) : Option Val :=
  (cmpl_bool c v1 v2).map of_bool

/-- Values.v `Val.cmplu`. -/
def cmplu (valid_ptr : Block → Int → Bool) (c : Comparison) (v1 v2 : Val) :
    Option Val :=
  (cmplu_bool valid_ptr c v1 v2).map of_bool

/-- Values.v `Val.maskzero_bool`. -/
def maskzero_bool (v : Val) (mask : Int32) : Option Bool :=
  match v with
  | Vint n => some (I32.eq (I32.and n mask) I32.zero)
  | _ => none

/-- Values.v `Val.offset_ptr`: add the given offset to the given pointer. -/
def offset_ptr (v : Val) (delta : Ptrofs) : Val :=
  match v with
  | Vptr b ofs => Vptr b (POfs.add ofs delta)
  | _ => Vundef

/-- Values.v `Val.normalize`: normalize a value to the given type, turning
    it into `Vundef` if it does not match the type. -/
def normalize (v : Val) (ty : Typ) : Val :=
  match v, ty with
  | Vundef, _ => Vundef
  | Vint _, .Tint => v
  | Vlong _, .Tlong => v
  | Vfloat _, .Tfloat => v
  | Vsingle _, .Tsingle => v
  | Vptr _ _, .Tint => if Archi.ptr64 then Vundef else v
  | Vptr _ _, .Tany32 => if Archi.ptr64 then Vundef else v
  | Vptr _ _, .Tlong => if Archi.ptr64 then v else Vundef
  | Vint _, .Tany32 => v
  | Vsingle _, .Tany32 => v
  | _, .Tany64 => v
  | _, _ => Vundef

/-- Values.v `Val.normalize_type`. -/
theorem normalize_type (v : Val) (ty : Typ) : has_type (normalize v ty) ty := by
  cases v <;> cases ty <;> simp [normalize, has_type, Archi.ptr64]

/-- Values.v `Val.normalize_idem`. -/
theorem normalize_idem (v : Val) (ty : Typ) (h : has_type v ty) :
    normalize v ty = v := by
  cases v <;> cases ty <;> simp_all [has_type, normalize, Archi.ptr64]

/-- Values.v `Val.select`: select between two values based on the result of
    a comparison. -/
def select (cmp : Option Bool) (v1 v2 : Val) (ty : Typ) : Val :=
  match cmp with
  | some b => normalize (if b then v1 else v2) ty
  | none => Vundef

/-- Values.v `Val.load_result`: reflects the effect of storing a value with
    a given memory chunk, then reading it back with the same chunk. Depending
    on the chunk and the type of the value, some normalization occurs. -/
def load_result (chunk : MemoryChunk) (v : Val) : Val :=
  match chunk, v with
  | .Mbool, Vint n => norm_bool (Vint (I32.zero_ext 8 n))
  | .Mint8signed, Vint n => Vint (I32.sign_ext 8 n)
  | .Mint8unsigned, Vint n => Vint (I32.zero_ext 8 n)
  | .Mint16signed, Vint n => Vint (I32.sign_ext 16 n)
  | .Mint16unsigned, Vint n => Vint (I32.zero_ext 16 n)
  | .Mint32, Vint n => Vint n
  | .Mint32, Vptr b ofs => if Archi.ptr64 then Vundef else Vptr b ofs
  | .Mint64, Vlong n => Vlong n
  | .Mint64, Vptr b ofs => if Archi.ptr64 then Vptr b ofs else Vundef
  | .Mfloat32, Vsingle f => Vsingle f
  | .Mfloat64, Vfloat f => Vfloat f
  | .Many32, Vint n => Vint n
  | .Many32, Vsingle f => Vsingle f
  | .Many32, Vptr b ofs => if Archi.ptr64 then Vundef else Vptr b ofs
  | .Many64, v => v
  | _, _ => Vundef

/-- Values.v `Val.norm_bool_cases`. -/
theorem norm_bool_cases (v : Val) :
    norm_bool v = Vundef ∨ norm_bool v = Vfalse ∨ norm_bool v = Vtrue := by
  by_cases h1 : v = Vtrue
  · subst h1; right; right; rfl
  · by_cases h2 : v = Vfalse
    · subst h2; right; left; rfl
    · left; simp [norm_bool, is_bool, h1, h2]

/-- Values.v `Val.load_result_xtype`. -/
theorem load_result_xtype (chunk : MemoryChunk) (v : Val) :
    has_rettype (load_result chunk v) (xtype_of_chunk chunk) := by
  cases chunk <;> cases v <;> try trivial
  case Mbool.Vint n =>
    show has_rettype (norm_bool (Vint (I32.zero_ext 8 n))) .Xbool
    rcases norm_bool_cases (Vint (I32.zero_ext 8 n)) with A | A | A <;> rw [A]
    · trivial
    · exact Or.inl rfl
    · exact Or.inr rfl
  case Mint8signed.Vint n => exact (I32.sign_ext_idem 8 n (by decide)).symm
  case Mint8unsigned.Vint n => exact (I32.zero_ext_idem 8 n).symm
  case Mint16signed.Vint n => exact (I32.sign_ext_idem 16 n (by decide)).symm
  case Mint16unsigned.Vint n => exact (I32.zero_ext_idem 16 n).symm

/-- Values.v `Val.load_result_type`. -/
theorem load_result_type (chunk : MemoryChunk) (v : Val) :
    has_type (load_result chunk v) (type_of_chunk chunk) := by
  rw [← proj_xtype_of_chunk]
  exact has_proj_xtype _ _ (load_result_xtype chunk v)

/-- Values.v `Val.load_result_same`. -/
theorem load_result_same (v : Val) (ty : Typ) (h : has_type v ty) :
    load_result (chunk_of_type ty) v = v := by
  cases v <;> cases ty <;>
    simp_all [has_type, chunk_of_type, load_result, Archi.ptr64]

/-! ### Theorems on arithmetic operations -/

/-- Values.v `Val.rolml_zero`. -/
theorem rolml_zero (x : Val) (m : Int64) :
    rolml x I32.zero m = andl x (Vlong m) := by
  cases x <;> try rfl
  case Vlong n =>
    show Vlong (I64.rolm n (I64.repr (I32.unsigned I32.zero)) m)
       = Vlong (I64.and n m)
    have h0 : I64.repr (I32.unsigned I32.zero) = I64.zero := by decide
    have h1 : I64.rol n I64.zero = n := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [I64.rol, I64.zero_def, hi]
    rw [h0]
    show Vlong (I64.and (I64.rol n I64.zero) m) = Vlong (I64.and n m)
    rw [h1]

/-- Values.v `Val.cast8unsigned_and`. -/
theorem cast8unsigned_and (x : Val) :
    zero_ext 8 x = and x (Vint (I32.repr 255)) := by
  cases x <;> try rfl
  case Vint n =>
    have h : I32.repr ((2 ^ 8 - 1 : Nat) : Int) = I32.repr 255 := by decide
    show Vint (I32.zero_ext 8 n) = Vint (I32.and n (I32.repr 255))
    rw [I32.zero_ext_and, h]

/-- Values.v `Val.cast16unsigned_and`. -/
theorem cast16unsigned_and (x : Val) :
    zero_ext 16 x = and x (Vint (I32.repr 65535)) := by
  cases x <;> try rfl
  case Vint n =>
    have h : I32.repr ((2 ^ 16 - 1 : Nat) : Int) = I32.repr 65535 := by decide
    show Vint (I32.zero_ext 16 n) = Vint (I32.and n (I32.repr 65535))
    rw [I32.zero_ext_and, h]

/-- Values.v `Val.bool_of_val_of_bool`. -/
theorem bool_of_val_of_bool (b1 b2 : Bool) (h : bool_of_val (of_bool b1) b2) :
    b1 = b2 := by
  cases b1 <;> cases h <;> decide

/-- Values.v `Val.bool_of_val_of_optbool`. -/
theorem bool_of_val_of_optbool (ob : Option Bool) (b : Bool)
    (h : bool_of_val (of_optbool ob) b) : ob = some b := by
  cases ob with
  | none => cases h
  | some b0 => cases b0 <;> cases h <;> decide

/-- Values.v `Val.of_bool_is_bool`. -/
theorem of_bool_is_bool (b : Bool) : is_bool (of_bool b) = true := by
  cases b <;> decide

/-- Values.v `Val.norm_bool_idem`. -/
theorem norm_bool_idem (v : Val) : norm_bool (norm_bool v) = norm_bool v := by
  by_cases h : is_bool v = true
  · have h1 : norm_bool v = v := by rw [norm_bool, if_pos h]
    rw [h1]
    exact h1
  · have h1 : norm_bool v = Vundef := by rw [norm_bool, if_neg h]
    rw [h1]
    rfl

/-- Values.v `Val.notbool_negb_1`. -/
theorem notbool_negb_1 (b : Bool) : of_bool (!b) = notbool (of_bool b) := by
  cases b <;> decide

/-- Values.v `Val.notbool_negb_2`. -/
theorem notbool_negb_2 (b : Bool) : of_bool b = notbool (of_bool (!b)) := by
  cases b <;> decide

/-- Values.v `Val.notbool_negb_3`. -/
theorem notbool_negb_3 (ob : Option Bool) :
    of_optbool (ob.map Bool.not) = notbool (of_optbool ob) := by
  cases ob with
  | none => rfl
  | some b => cases b <;> decide

/-- Values.v `Val.notbool_idem2`. -/
theorem notbool_idem2 (b : Bool) : notbool (notbool (of_bool b)) = of_bool b := by
  cases b <;> decide

/-- Values.v `Val.notbool_idem3`. -/
theorem notbool_idem3 (x : Val) : notbool (notbool (notbool x)) = notbool x := by
  cases x <;> try rfl
  case Vint n =>
    show notbool (notbool (of_bool (I32.eq n I32.zero)))
       = of_bool (I32.eq n I32.zero)
    cases I32.eq n I32.zero <;> decide

/-- Values.v `Val.notbool_idem4`. -/
theorem notbool_idem4 (ob : Option Bool) :
    notbool (notbool (of_optbool ob)) = of_optbool ob := by
  cases ob with
  | none => rfl
  | some b => cases b <;> decide

/-- Values.v `Val.add_commut`. -/
theorem add_commut (x y : Val) : add x y = add y x := by
  cases x <;> cases y <;> try rfl
  case Vint.Vint n1 n2 => exact congrArg Vint (I32.add_commut n1 n2)

/-- Values.v `Val.add_assoc`. -/
theorem add_assoc (x y z : Val) : add (add x y) z = add x (add y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  case Vint.Vint.Vint n1 n2 n3 => exact congrArg Vint (I32.add_assoc n1 n2 n3)

/-- Values.v `Val.add_permut`. -/
theorem add_permut (x y z : Val) : add x (add y z) = add y (add x z) := by
  rw [add_commut y z, ← add_assoc]
  exact add_commut _ _

/-- Values.v `Val.add_permut_4`. -/
theorem add_permut_4 (x y z t : Val) :
    add (add x y) (add z t) = add (add x z) (add y t) := by
  rw [add_assoc, add_permut y z t, ← add_assoc]

/-- Values.v `Val.neg_zero`. -/
theorem neg_zero : neg Vzero = Vzero := by decide

/-- Values.v `Val.neg_add_distr`. -/
theorem neg_add_distr (x y : Val) : neg (add x y) = add (neg x) (neg y) := by
  cases x <;> cases y <;> try rfl
  case Vint.Vint n1 n2 => exact congrArg Vint (I32.neg_add_distr n1 n2)

/-- Values.v `Val.sub_zero_r`. -/
theorem sub_zero_r (x : Val) : sub Vzero x = neg x := by
  cases x <;> rfl

/-- Values.v `Val.sub_add_opp`. -/
theorem sub_add_opp (x : Val) (y : Int32) :
    sub x (Vint y) = add x (Vint (I32.neg y)) := by
  cases x <;> try rfl
  case Vint n => exact congrArg Vint (I32.sub_add_opp n y)

/-- Values.v `Val.sub_opp_add`. -/
theorem sub_opp_add (x : Val) (y : Int32) :
    sub x (Vint (I32.neg y)) = add x (Vint y) := by
  rw [sub_add_opp, I32.neg_involutive]

/-- Values.v `Val.sub_add_l`. -/
theorem sub_add_l (v1 v2 : Val) (i : Int32) :
    sub (add v1 (Vint i)) v2 = add (sub v1 v2) (Vint i) := by
  cases v1 <;> cases v2 <;> try rfl
  case Vint.Vint n1 n2 => exact congrArg Vint (I32.sub_add_l n1 i n2)

/-- Values.v `Val.sub_add_r`. -/
theorem sub_add_r (v1 v2 : Val) (i : Int32) :
    sub v1 (add v2 (Vint i)) = add (sub v1 v2) (Vint (I32.neg i)) := by
  cases v1 <;> cases v2 <;> try rfl
  case Vint.Vint n1 n2 =>
    exact congrArg Vint (by rw [I32.add_commut n2 i]; exact I32.sub_add_r n1 i n2)

/-- Values.v `Val.mul_commut`. -/
theorem mul_commut (x y : Val) : mul x y = mul y x := by
  cases x <;> cases y <;> try rfl
  case Vint.Vint n1 n2 => exact congrArg Vint (I32.mul_commut n1 n2)

/-- Values.v `Val.mul_assoc`. -/
theorem mul_assoc (x y z : Val) : mul (mul x y) z = mul x (mul y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  case Vint.Vint.Vint n1 n2 n3 => exact congrArg Vint (I32.mul_assoc n1 n2 n3)

/-- Values.v `Val.mul_add_distr_l`. -/
theorem mul_add_distr_l (x y z : Val) :
    mul (add x y) z = add (mul x z) (mul y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  case Vint.Vint.Vint n1 n2 n3 =>
    exact congrArg Vint (I32.mul_add_distr_l n1 n2 n3)

/-- Values.v `Val.mul_add_distr_r`. -/
theorem mul_add_distr_r (x y z : Val) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  case Vint.Vint.Vint n1 n2 n3 =>
    exact congrArg Vint (I32.mul_add_distr_r n1 n2 n3)

/-- Values.v `Val.mul_pow2`. -/
theorem mul_pow2 (x : Val) (n logn : Int32) (h : I32.is_power2 n = some logn) :
    mul x (Vint n) = shl x (Vint logn) := by
  cases x <;> try rfl
  case Vint i =>
    show Vint (I32.mul i n)
       = if I32.ltu logn I32.iwordsize then Vint (I32.shl i logn) else Vundef
    rw [I32.is_power2_range n logn h, if_pos rfl, I32.mul_pow2 i n logn h]

-- TODO(integers): `mods_divs`, `modls_divls` need `Int.mods_divs` /
-- `Int64.mods_divs` (signed div/mod relation), not yet in Integers.lean.

/-- Values.v `Val.modu_divu`. -/
theorem modu_divu (x y z : Val) (h : modu x y = some z) :
    ∃ v, divu x y = some v ∧ z = sub x (mul v y) := by
  cases x <;> cases y
  case' Vint.Vint n1 n2 =>
    simp only [modu] at h
    cases hz : I32.eq n2 I32.zero
    · simp only [hz, Bool.false_eq_true, if_false] at h
      obtain rfl : Vint (I32.modu n1 n2) = z := Option.some.inj h
      have hne : n2 ≠ I32.zero := fun hc => by
        rw [hc, I32.eq_true] at hz
        exact Bool.noConfusion hz
      refine ⟨Vint (I32.divu n1 n2), ?_, ?_⟩
      · show (if I32.eq n2 I32.zero then none
              else some (Vint (I32.divu n1 n2))) = _
        rw [hz, if_neg (by simp)]
      · exact congrArg Vint (I32.modu_divu n1 n2 hne)
    · rw [hz, if_pos rfl] at h
      exact nomatch h
  all_goals exact nomatch h

-- TODO(integers): `divs_pow2`, `divu_pow2`, `modu_pow2`, `divls_pow2`,
-- `divlu_pow2`, `modlu_pow2` need `Int.divs_pow2`/`Int.divu_pow2`/
-- `Int.modu_and` (and the `Int64` counterparts), not yet in Integers.lean.
-- TODO(integers): `shrx_carry`, `shrx_shr`, `shrx_shr_2`, `shrxl_carry`,
-- `shrxl_shrl_2` need `Int.shrx`/`Int64.shrx'`.

/-- Values.v `Val.divs_one`. -/
theorem divs_one (s : Int32) : divs (Vint s) (Vint I32.one) = some (Vint s) := by
  have h1 : I32.eq I32.one I32.zero = false := by decide
  have h2 : I32.eq I32.one I32.mone = false := by decide
  show (if I32.eq I32.one I32.zero
           || (I32.eq s (I32.repr I32.min_signed) && I32.eq I32.one I32.mone)
        then none else some (Vint (I32.divs s I32.one))) = some (Vint s)
  rw [h1, h2, Bool.and_false, Bool.or_false, if_neg (by simp), I32.divs_one]

/-- Values.v `Val.divu_one`. -/
theorem divu_one (s : Int32) : divu (Vint s) (Vint I32.one) = some (Vint s) := by
  have h1 : I32.eq I32.one I32.zero = false := by decide
  show (if I32.eq I32.one I32.zero then none
        else some (Vint (I32.divu s I32.one))) = some (Vint s)
  rw [h1, if_neg (by simp), I32.divu_one]

/-- Values.v `Val.and_commut`. -/
theorem and_commut (x y : Val) : and x y = and y x := by
  cases x <;> cases y <;> try rfl
  case Vint.Vint n1 n2 => exact congrArg Vint (I32.and_commut n1 n2)

/-- Values.v `Val.and_assoc`. -/
theorem and_assoc (x y z : Val) : and (and x y) z = and x (and y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  case Vint.Vint.Vint n1 n2 n3 => exact congrArg Vint (I32.and_assoc n1 n2 n3)

/-- Values.v `Val.or_commut`. -/
theorem or_commut (x y : Val) : or x y = or y x := by
  cases x <;> cases y <;> try rfl
  case Vint.Vint n1 n2 => exact congrArg Vint (I32.or_commut n1 n2)

/-- Values.v `Val.or_assoc`. -/
theorem or_assoc (x y z : Val) : or (or x y) z = or x (or y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  case Vint.Vint.Vint n1 n2 n3 => exact congrArg Vint (I32.or_assoc n1 n2 n3)

/-- Values.v `Val.xor_commut`. -/
theorem xor_commut (x y : Val) : xor x y = xor y x := by
  cases x <;> cases y <;> try rfl
  case Vint.Vint n1 n2 => exact congrArg Vint (I32.xor_commut n1 n2)

/-- Values.v `Val.xor_assoc`. -/
theorem xor_assoc (x y z : Val) : xor (xor x y) z = xor x (xor y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  case Vint.Vint.Vint n1 n2 n3 => exact congrArg Vint (I32.xor_assoc n1 n2 n3)

/-- Values.v `Val.not_xor`. -/
theorem not_xor (x : Val) : notint x = xor x (Vint I32.mone) := by
  cases x <;> rfl

/-- Values.v `Val.shl_mul`. -/
theorem shl_mul (x y : Val) : mul x (shl Vone y) = shl x y := by
  cases x <;> cases y <;> try rfl
  case Vint.Vint n1 n2 =>
    show mul (Vint n1)
           (if I32.ltu n2 I32.iwordsize then Vint (I32.shl I32.one n2)
            else Vundef)
       = if I32.ltu n2 I32.iwordsize then Vint (I32.shl n1 n2) else Vundef
    cases hl : I32.ltu n2 I32.iwordsize
    · rfl
    · exact congrArg Vint (I32.shl_mul n1 n2).symm

-- TODO(integers): `shl_rolm`, `shru_rolm`, `shll_rolml`, `shrlu_rolml`,
-- `rolm_lt_zero`, `rolm_ge_zero` need `Int.shl_rolm`/`Int.shru_rolm`/
-- `Int.shru_lt_zero` (and `Int64.shl_rolm`/`Int64.shru_rolm`), not yet in
-- Integers.lean.

/-- Values.v `Val.or_rolm`. -/
theorem or_rolm (x : Val) (n m1 m2 : Int32) :
    or (rolm x n m1) (rolm x n m2) = rolm x n (I32.or m1 m2) := by
  cases x <;> try rfl
  case Vint i => exact congrArg Vint (I32.or_rolm i n m1 m2)

/-- Values.v `Val.rolm_rolm`. -/
theorem rolm_rolm (x : Val) (n1 m1 n2 m2 : Int32) :
    rolm (rolm x n1 m1) n2 m2 =
      rolm x (I32.modu (I32.add n1 n2) I32.iwordsize)
             (I32.and (I32.rol m1 n2) m2) := by
  cases x <;> try rfl
  case Vint i => exact congrArg Vint (I32.rolm_rolm i n1 m1 n2 m2)

/-- Values.v `Val.rolm_zero`. -/
theorem rolm_zero (x : Val) (m : Int32) :
    rolm x I32.zero m = and x (Vint m) := by
  cases x <;> try rfl
  case Vint i => exact congrArg Vint (I32.rolm_zero i m)

/-- Values.v `Val.addl_commut`. -/
theorem addl_commut (x y : Val) : addl x y = addl y x := by
  cases x <;> cases y <;> try rfl
  case Vlong.Vlong n1 n2 => exact congrArg Vlong (I64.add_commut n1 n2)

/-- Values.v `Val.addl_assoc`. -/
theorem addl_assoc (x y z : Val) : addl (addl x y) z = addl x (addl y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  case Vlong.Vlong.Vlong n1 n2 n3 =>
    exact congrArg Vlong (I64.add_assoc n1 n2 n3)
  case Vptr.Vlong.Vlong b o n1 n2 =>
    exact congrArg (Vptr b) (by
      simp only [POfs.of_int64_eq]
      exact I64.add_assoc o n1 n2)
  case Vlong.Vptr.Vlong n1 b o n2 =>
    exact congrArg (Vptr b) (by
      simp only [POfs.of_int64_eq]
      show o + n1 + n2 = o + n2 + n1
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm n1 n2])
  case Vlong.Vlong.Vptr n1 n2 b o =>
    exact congrArg (Vptr b) (by
      simp only [POfs.of_int64_eq]
      show o + (n1 + n2) = o + n2 + n1
      rw [BitVec.add_assoc, BitVec.add_comm n1 n2])

/-- Values.v `Val.addl_permut`. -/
theorem addl_permut (x y z : Val) : addl x (addl y z) = addl y (addl x z) := by
  rw [addl_commut y z, ← addl_assoc]
  exact addl_commut _ _

/-- Values.v `Val.addl_permut_4`. -/
theorem addl_permut_4 (x y z t : Val) :
    addl (addl x y) (addl z t) = addl (addl x z) (addl y t) := by
  rw [addl_assoc, addl_permut y z t, ← addl_assoc]

/-- Values.v `Val.negl_addl_distr`. -/
theorem negl_addl_distr (x y : Val) :
    negl (addl x y) = addl (negl x) (negl y) := by
  cases x <;> cases y <;> try rfl
  case Vlong.Vlong n1 n2 => exact congrArg Vlong (I64.neg_add_distr n1 n2)

/-- Values.v `Val.subl_addl_opp`. -/
theorem subl_addl_opp (x : Val) (y : Int64) :
    subl x (Vlong y) = addl x (Vlong (I64.neg y)) := by
  cases x <;> try rfl
  case Vlong n => exact congrArg Vlong (I64.sub_add_opp n y)
  case Vptr b o =>
    exact congrArg (Vptr b) (by
      simp only [POfs.of_int64_eq]
      exact POfs.sub_add_opp o y)

/-- Values.v `Val.subl_opp_addl`. -/
theorem subl_opp_addl (x : Val) (y : Int64) :
    subl x (Vlong (I64.neg y)) = addl x (Vlong y) := by
  rw [subl_addl_opp, I64.neg_involutive]

/-- Values.v `Val.subl_addl_l`. -/
theorem subl_addl_l (v1 v2 : Val) (i : Int64) :
    subl (addl v1 (Vlong i)) v2 = addl (subl v1 v2) (Vlong i) := by
  cases v1 <;> cases v2 <;> try rfl
  case Vlong.Vlong n1 n2 => exact congrArg Vlong (POfs.sub_add_l n1 i n2)
  case Vptr.Vlong b o n2 =>
    exact congrArg (Vptr b) (by
      simp only [POfs.of_int64_eq]
      exact POfs.sub_add_l o i n2)
  case Vptr.Vptr b o1 b2 o2 =>
    by_cases hb : b = b2
    · subst hb
      show (if b = b then
              Vlong (POfs.to_int64 (POfs.sub (POfs.add o1 (POfs.of_int64 i)) o2))
            else Vundef)
         = addl (if b = b then Vlong (POfs.to_int64 (POfs.sub o1 o2))
                 else Vundef) (Vlong i)
      rw [if_pos rfl, if_pos rfl]
      exact congrArg Vlong (by
        rw [POfs.to_int64_eq, POfs.to_int64_eq, POfs.of_int64_eq]
        exact POfs.sub_add_l o1 i o2)
    · show (if b = b2 then
              Vlong (POfs.to_int64 (POfs.sub (POfs.add o1 (POfs.of_int64 i)) o2))
            else Vundef)
         = addl (if b = b2 then Vlong (POfs.to_int64 (POfs.sub o1 o2))
                 else Vundef) (Vlong i)
      rw [if_neg hb, if_neg hb]
      rfl

/-- Values.v `Val.subl_addl_r`. -/
theorem subl_addl_r (v1 v2 : Val) (i : Int64) :
    subl v1 (addl v2 (Vlong i)) = addl (subl v1 v2) (Vlong (I64.neg i)) := by
  cases v1 <;> cases v2 <;> try rfl
  case Vlong.Vlong n1 n2 =>
    exact congrArg Vlong (by
      rw [I64.add_commut n2 i]
      exact POfs.sub_add_r n1 i n2)
  case Vptr.Vlong b o n2 =>
    exact congrArg (Vptr b) (by
      simp only [POfs.of_int64_eq]
      rw [I64.add_commut n2 i]
      exact POfs.sub_add_r o i n2)
  case Vptr.Vptr b o1 b2 o2 =>
    by_cases hb : b = b2
    · subst hb
      show (if b = b then
              Vlong (POfs.to_int64 (POfs.sub o1 (POfs.add o2 (POfs.of_int64 i))))
            else Vundef)
         = addl (if b = b then Vlong (POfs.to_int64 (POfs.sub o1 o2))
                 else Vundef) (Vlong (I64.neg i))
      rw [if_pos rfl, if_pos rfl]
      exact congrArg Vlong (by
        rw [POfs.to_int64_eq, POfs.to_int64_eq, POfs.of_int64_eq,
          POfs.add_commut o2 i]
        exact POfs.sub_add_r o1 i o2)
    · show (if b = b2 then
              Vlong (POfs.to_int64 (POfs.sub o1 (POfs.add o2 (POfs.of_int64 i))))
            else Vundef)
         = addl (if b = b2 then Vlong (POfs.to_int64 (POfs.sub o1 o2))
                 else Vundef) (Vlong (I64.neg i))
      rw [if_neg hb, if_neg hb]
      rfl

/-- Values.v `Val.mull_commut`. -/
theorem mull_commut (x y : Val) : mull x y = mull y x := by
  cases x <;> cases y <;> try rfl
  case Vlong.Vlong n1 n2 => exact congrArg Vlong (I64.mul_commut n1 n2)

/-- Values.v `Val.mull_assoc`. -/
theorem mull_assoc (x y z : Val) : mull (mull x y) z = mull x (mull y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  case Vlong.Vlong.Vlong n1 n2 n3 =>
    exact congrArg Vlong (I64.mul_assoc n1 n2 n3)

/-- Values.v `Val.mull_addl_distr_l`. -/
theorem mull_addl_distr_l (x y z : Val) :
    mull (addl x y) z = addl (mull x z) (mull y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  case Vlong.Vlong.Vlong n1 n2 n3 =>
    exact congrArg Vlong (I64.mul_add_distr_l n1 n2 n3)

/-- Values.v `Val.mull_addl_distr_r`. -/
theorem mull_addl_distr_r (x y z : Val) :
    mull x (addl y z) = addl (mull x y) (mull x z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  case Vlong.Vlong.Vlong n1 n2 n3 =>
    exact congrArg Vlong (I64.mul_add_distr_r n1 n2 n3)

/-- Values.v `Val.andl_commut` (`Int64.and_commut` is not in Integers.lean
    yet; `BitVec.and_comm` is definitionally the same statement). -/
theorem andl_commut (x y : Val) : andl x y = andl y x := by
  cases x <;> cases y <;> try rfl
  case Vlong.Vlong n1 n2 => exact congrArg Vlong (BitVec.and_comm n1 n2)

/-- Values.v `Val.andl_assoc`. -/
theorem andl_assoc (x y z : Val) : andl (andl x y) z = andl x (andl y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  case Vlong.Vlong.Vlong n1 n2 n3 =>
    exact congrArg Vlong (BitVec.and_assoc n1 n2 n3)

/-- Values.v `Val.orl_commut`. -/
theorem orl_commut (x y : Val) : orl x y = orl y x := by
  cases x <;> cases y <;> try rfl
  case Vlong.Vlong n1 n2 => exact congrArg Vlong (BitVec.or_comm n1 n2)

/-- Values.v `Val.orl_assoc`. -/
theorem orl_assoc (x y z : Val) : orl (orl x y) z = orl x (orl y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  case Vlong.Vlong.Vlong n1 n2 n3 =>
    exact congrArg Vlong (BitVec.or_assoc n1 n2 n3)

/-- Values.v `Val.xorl_commut`. -/
theorem xorl_commut (x y : Val) : xorl x y = xorl y x := by
  cases x <;> cases y <;> try rfl
  case Vlong.Vlong n1 n2 => exact congrArg Vlong (BitVec.xor_comm n1 n2)

/-- Values.v `Val.xorl_assoc`. -/
theorem xorl_assoc (x y z : Val) : xorl (xorl x y) z = xorl x (xorl y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  case Vlong.Vlong.Vlong n1 n2 n3 =>
    exact congrArg Vlong (BitVec.xor_assoc n1 n2 n3)

/-- Values.v `Val.notl_xorl`. -/
theorem notl_xorl (x : Val) : notl x = xorl x (Vlong I64.mone) := by
  cases x <;> rfl

/-- Values.v `Val.divls_one`. -/
theorem divls_one (n : Int64) :
    divls (Vlong n) (Vlong I64.one) = some (Vlong n) := by
  have h1 : I64.eq I64.one I64.zero = false := by decide
  have h2 : I64.eq I64.one I64.mone = false := by decide
  show (if I64.eq I64.one I64.zero
           || (I64.eq n (I64.repr I64.min_signed) && I64.eq I64.one I64.mone)
        then none else some (Vlong (I64.divs n I64.one))) = some (Vlong n)
  rw [h1, h2, Bool.and_false, Bool.or_false, if_neg (by simp), I64.divs_one]

/-- Values.v `Val.divlu_one`. -/
theorem divlu_one (n : Int64) :
    divlu (Vlong n) (Vlong I64.one) = some (Vlong n) := by
  have h1 : I64.eq I64.one I64.zero = false := by decide
  show (if I64.eq I64.one I64.zero then none
        else some (Vlong (I64.divu n I64.one))) = some (Vlong n)
  rw [h1, if_neg (by simp), I64.divu_one]

/-- Values.v `Val.modlu_divlu` (cf. `Val.modu_divu`; stated in Values.v as
    `modlu_divlu`). -/
theorem modlu_divlu (x y z : Val) (h : modlu x y = some z) :
    ∃ v, divlu x y = some v ∧ z = subl x (mull v y) := by
  cases x <;> cases y
  case' Vlong.Vlong n1 n2 =>
    simp only [modlu] at h
    cases hz : I64.eq n2 I64.zero
    · simp only [hz, Bool.false_eq_true, if_false] at h
      obtain rfl : Vlong (I64.modu n1 n2) = z := Option.some.inj h
      have hne : n2 ≠ I64.zero := fun hc => by
        rw [hc, I64.eq_true] at hz
        exact Bool.noConfusion hz
      refine ⟨Vlong (I64.divu n1 n2), ?_, ?_⟩
      · show (if I64.eq n2 I64.zero then none
              else some (Vlong (I64.divu n1 n2))) = _
        rw [hz, if_neg (by simp)]
      · refine congrArg Vlong ?_
        -- `Int64.modu_divu` is not in Integers.lean yet; same BitVec proof
        -- as `I32.modu_divu`.
        apply BitVec.eq_of_toNat_eq
        have hx := n1.isLt
        have hq : n1.toNat / n2.toNat * n2.toNat ≤ n1.toNat :=
          Nat.div_mul_le_self _ _
        have hdm := Nat.div_add_mod n1.toNat n2.toNat
        rw [Nat.mul_comm] at hdm
        simp only [I64.modu, I64.sub, I64.mul, I64.divu, BitVec.toNat_umod,
          BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv]
        have e : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
        simp only [e] at *
        have hm : n1.toNat / n2.toNat * n2.toNat % 18446744073709551616
            = n1.toNat / n2.toNat * n2.toNat := Nat.mod_eq_of_lt (by omega)
        rw [hm]
        omega
    · rw [hz, if_pos rfl] at h
      exact nomatch h
  all_goals exact nomatch h

/-! ### Theorems on comparisons -/

/-- Values.v `Val.negate_cmpu_bool`'s inline `assert` on
    `cmp_different_blocks` (also used by `negate_cmplu_bool`). -/
private theorem negate_cmp_different_blocks (c : Comparison) :
    cmp_different_blocks (negateComparison c)
      = (cmp_different_blocks c).map Bool.not := by
  cases c <;> rfl

/-- Values.v `Val.swap_cmpu_bool`'s inline `assert` on
    `cmp_different_blocks` (also used by `swap_cmplu_bool`). -/
private theorem swap_cmp_different_blocks (c : Comparison) :
    cmp_different_blocks (swapComparison c) = cmp_different_blocks c := by
  cases c <;> rfl

/-- Values.v `Val.negate_cmp_bool`. -/
theorem negate_cmp_bool (c : Comparison) (x y : Val) :
    cmp_bool (negateComparison c) x y = (cmp_bool c x y).map Bool.not := by
  cases x <;> cases y <;> try rfl
  case Vint.Vint n1 n2 => exact congrArg some (I32.negate_cmp c n1 n2)

/-- Values.v `Val.negate_cmpu_bool`. -/
theorem negate_cmpu_bool (valid_ptr : Block → Int → Bool) (c : Comparison)
    (x y : Val) :
    cmpu_bool valid_ptr (negateComparison c) x y
      = (cmpu_bool valid_ptr c x y).map Bool.not := by
  cases x <;> cases y <;> try rfl
  case Vint.Vint n1 n2 => exact congrArg some (I32.negate_cmpu c n1 n2)

/-- Values.v `Val.negate_cmpl_bool`. -/
theorem negate_cmpl_bool (c : Comparison) (x y : Val) :
    cmpl_bool (negateComparison c) x y = (cmpl_bool c x y).map Bool.not := by
  cases x <;> cases y <;> try rfl
  case Vlong.Vlong n1 n2 => exact congrArg some (I64.negate_cmp c n1 n2)

/-- Values.v `Val.negate_cmplu_bool`. -/
theorem negate_cmplu_bool (valid_ptr : Block → Int → Bool) (c : Comparison)
    (x y : Val) :
    cmplu_bool valid_ptr (negateComparison c) x y
      = (cmplu_bool valid_ptr c x y).map Bool.not := by
  cases x <;> cases y <;> try rfl
  case Vlong.Vlong n1 n2 => exact congrArg some (I64.negate_cmpu c n1 n2)
  case Vlong.Vptr n b ofs =>
    show (if I64.eq n I64.zero && weak_valid_ptr valid_ptr b (POfs.unsigned ofs)
          then cmp_different_blocks (negateComparison c) else none)
       = (if I64.eq n I64.zero && weak_valid_ptr valid_ptr b (POfs.unsigned ofs)
          then cmp_different_blocks c else none).map Bool.not
    cases hcond : I64.eq n I64.zero
        && weak_valid_ptr valid_ptr b (POfs.unsigned ofs)
    · rfl
    · exact negate_cmp_different_blocks c
  case Vptr.Vlong b ofs n =>
    show (if I64.eq n I64.zero && weak_valid_ptr valid_ptr b (POfs.unsigned ofs)
          then cmp_different_blocks (negateComparison c) else none)
       = (if I64.eq n I64.zero && weak_valid_ptr valid_ptr b (POfs.unsigned ofs)
          then cmp_different_blocks c else none).map Bool.not
    cases hcond : I64.eq n I64.zero
        && weak_valid_ptr valid_ptr b (POfs.unsigned ofs)
    · rfl
    · exact negate_cmp_different_blocks c
  case Vptr.Vptr b1 o1 b2 o2 =>
    show (if b1 = b2 then
            (if weak_valid_ptr valid_ptr b1 (POfs.unsigned o1)
                && weak_valid_ptr valid_ptr b2 (POfs.unsigned o2)
             then some (POfs.cmpu (negateComparison c) o1 o2) else none)
          else
            (if valid_ptr b1 (POfs.unsigned o1)
                && valid_ptr b2 (POfs.unsigned o2)
             then cmp_different_blocks (negateComparison c) else none))
       = (if b1 = b2 then
            (if weak_valid_ptr valid_ptr b1 (POfs.unsigned o1)
                && weak_valid_ptr valid_ptr b2 (POfs.unsigned o2)
             then some (POfs.cmpu c o1 o2) else none)
          else
            (if valid_ptr b1 (POfs.unsigned o1)
                && valid_ptr b2 (POfs.unsigned o2)
             then cmp_different_blocks c else none)).map Bool.not
    by_cases hb : b1 = b2
    · rw [if_pos hb, if_pos hb]
      cases hcond : weak_valid_ptr valid_ptr b1 (POfs.unsigned o1)
          && weak_valid_ptr valid_ptr b2 (POfs.unsigned o2)
      · rfl
      · exact congrArg some (POfs.negate_cmpu c o1 o2)
    · rw [if_neg hb, if_neg hb]
      cases hcond : valid_ptr b1 (POfs.unsigned o1)
          && valid_ptr b2 (POfs.unsigned o2)
      · rfl
      · exact negate_cmp_different_blocks c

/-- Values.v `Val.not_of_optbool`. -/
theorem not_of_optbool (ob : Option Bool) :
    of_optbool (ob.map Bool.not) = notbool (of_optbool ob) := by
  cases ob with
  | none => rfl
  | some b => cases b <;> decide

/-- Values.v `Val.negate_cmp`. -/
theorem negate_cmp (c : Comparison) (x y : Val) :
    cmp (negateComparison c) x y = notbool (cmp c x y) := by
  show of_optbool (cmp_bool (negateComparison c) x y)
     = notbool (of_optbool (cmp_bool c x y))
  rw [negate_cmp_bool]
  exact not_of_optbool _

/-- Values.v `Val.negate_cmpu`. -/
theorem negate_cmpu (valid_ptr : Block → Int → Bool) (c : Comparison)
    (x y : Val) :
    cmpu valid_ptr (negateComparison c) x y
      = notbool (cmpu valid_ptr c x y) := by
  show of_optbool (cmpu_bool valid_ptr (negateComparison c) x y)
     = notbool (of_optbool (cmpu_bool valid_ptr c x y))
  rw [negate_cmpu_bool]
  exact not_of_optbool _

/-- Values.v `Val.swap_cmp_bool`. -/
theorem swap_cmp_bool (c : Comparison) (x y : Val) :
    cmp_bool (swapComparison c) x y = cmp_bool c y x := by
  cases x <;> cases y <;> try rfl
  case Vint.Vint n1 n2 => exact congrArg some (I32.swap_cmp c n1 n2)

/-- Values.v `Val.swap_cmpu_bool`. -/
theorem swap_cmpu_bool (valid_ptr : Block → Int → Bool) (c : Comparison)
    (x y : Val) :
    cmpu_bool valid_ptr (swapComparison c) x y = cmpu_bool valid_ptr c y x := by
  cases x <;> cases y <;> try rfl
  case Vint.Vint n1 n2 => exact congrArg some (I32.swap_cmpu c n1 n2)

/-- Values.v `Val.swap_cmpl_bool`. -/
theorem swap_cmpl_bool (c : Comparison) (x y : Val) :
    cmpl_bool (swapComparison c) x y = cmpl_bool c y x := by
  cases x <;> cases y <;> try rfl
  case Vlong.Vlong n1 n2 => exact congrArg some (I64.swap_cmp c n1 n2)

/-- Values.v `Val.swap_cmplu_bool`. -/
theorem swap_cmplu_bool (valid_ptr : Block → Int → Bool) (c : Comparison)
    (x y : Val) :
    cmplu_bool valid_ptr (swapComparison c) x y
      = cmplu_bool valid_ptr c y x := by
  cases x <;> cases y <;> try rfl
  case Vlong.Vlong n1 n2 => exact congrArg some (I64.swap_cmpu c n1 n2)
  case Vlong.Vptr n b ofs =>
    show (if I64.eq n I64.zero && weak_valid_ptr valid_ptr b (POfs.unsigned ofs)
          then cmp_different_blocks (swapComparison c) else none)
       = (if I64.eq n I64.zero && weak_valid_ptr valid_ptr b (POfs.unsigned ofs)
          then cmp_different_blocks c else none)
    cases hcond : I64.eq n I64.zero
        && weak_valid_ptr valid_ptr b (POfs.unsigned ofs)
    · rfl
    · exact swap_cmp_different_blocks c
  case Vptr.Vlong b ofs n =>
    show (if I64.eq n I64.zero && weak_valid_ptr valid_ptr b (POfs.unsigned ofs)
          then cmp_different_blocks (swapComparison c) else none)
       = (if I64.eq n I64.zero && weak_valid_ptr valid_ptr b (POfs.unsigned ofs)
          then cmp_different_blocks c else none)
    cases hcond : I64.eq n I64.zero
        && weak_valid_ptr valid_ptr b (POfs.unsigned ofs)
    · rfl
    · exact swap_cmp_different_blocks c
  case Vptr.Vptr b1 o1 b2 o2 =>
    show (if b1 = b2 then
            (if weak_valid_ptr valid_ptr b1 (POfs.unsigned o1)
                && weak_valid_ptr valid_ptr b2 (POfs.unsigned o2)
             then some (POfs.cmpu (swapComparison c) o1 o2) else none)
          else
            (if valid_ptr b1 (POfs.unsigned o1)
                && valid_ptr b2 (POfs.unsigned o2)
             then cmp_different_blocks (swapComparison c) else none))
       = (if b2 = b1 then
            (if weak_valid_ptr valid_ptr b2 (POfs.unsigned o2)
                && weak_valid_ptr valid_ptr b1 (POfs.unsigned o1)
             then some (POfs.cmpu c o2 o1) else none)
          else
            (if valid_ptr b2 (POfs.unsigned o2)
                && valid_ptr b1 (POfs.unsigned o1)
             then cmp_different_blocks c else none))
    by_cases hb : b1 = b2
    · subst hb
      rw [if_pos rfl, if_pos rfl,
        Bool.and_comm (weak_valid_ptr valid_ptr b1 (POfs.unsigned o2))
          (weak_valid_ptr valid_ptr b1 (POfs.unsigned o1))]
      cases hcond : weak_valid_ptr valid_ptr b1 (POfs.unsigned o1)
          && weak_valid_ptr valid_ptr b1 (POfs.unsigned o2)
      · rfl
      · exact congrArg some (POfs.swap_cmpu c o1 o2)
    · have hb' : ¬(b2 = b1) := fun hc => hb hc.symm
      rw [if_neg hb, if_neg hb',
        Bool.and_comm (valid_ptr b2 (POfs.unsigned o2))
          (valid_ptr b1 (POfs.unsigned o1))]
      cases hcond : valid_ptr b1 (POfs.unsigned o1)
          && valid_ptr b2 (POfs.unsigned o2)
      · rfl
      · exact swap_cmp_different_blocks c

/-- Values.v `Val.negate_cmpf_eq`. -/
theorem negate_cmpf_eq (v1 v2 : Val) :
    notbool (cmpf .Cne v1 v2) = cmpf .Ceq v1 v2 := by
  cases v1 <;> cases v2 <;> try rfl
  case Vfloat.Vfloat f1 f2 =>
    show notbool (of_optbool (some (Float.cmp .Cne f1 f2)))
       = of_optbool (some (Float.cmp .Ceq f1 f2))
    rw [Float.cmp_ne_eq]
    cases Float.cmp .Ceq f1 f2 <;> rfl

/-- Values.v `Val.negate_cmpf_ne`. -/
theorem negate_cmpf_ne (v1 v2 : Val) :
    notbool (cmpf .Ceq v1 v2) = cmpf .Cne v1 v2 := by
  cases v1 <;> cases v2 <;> try rfl
  case Vfloat.Vfloat f1 f2 =>
    show notbool (of_optbool (some (Float.cmp .Ceq f1 f2)))
       = of_optbool (some (Float.cmp .Cne f1 f2))
    rw [Float.cmp_ne_eq]
    cases Float.cmp .Ceq f1 f2 <;> rfl

/-- Values.v `Val.cmpf_le`. -/
theorem cmpf_le (v1 v2 : Val) :
    cmpf .Cle v1 v2 = or (cmpf .Clt v1 v2) (cmpf .Ceq v1 v2) := by
  cases v1 <;> cases v2 <;> try rfl
  case Vfloat.Vfloat f1 f2 =>
    show of_optbool (some (Float.cmp .Cle f1 f2))
       = or (of_optbool (some (Float.cmp .Clt f1 f2)))
            (of_optbool (some (Float.cmp .Ceq f1 f2)))
    rw [Float.cmp_le_lt_eq]
    cases Float.cmp .Clt f1 f2 <;> cases Float.cmp .Ceq f1 f2 <;> decide

/-- Values.v `Val.cmpf_ge`. -/
theorem cmpf_ge (v1 v2 : Val) :
    cmpf .Cge v1 v2 = or (cmpf .Cgt v1 v2) (cmpf .Ceq v1 v2) := by
  cases v1 <;> cases v2 <;> try rfl
  case Vfloat.Vfloat f1 f2 =>
    show of_optbool (some (Float.cmp .Cge f1 f2))
       = or (of_optbool (some (Float.cmp .Cgt f1 f2)))
            (of_optbool (some (Float.cmp .Ceq f1 f2)))
    rw [Float.cmp_ge_gt_eq]
    cases Float.cmp .Cgt f1 f2 <;> cases Float.cmp .Ceq f1 f2 <;> decide

/-- Values.v `Val.cmp_ne_0_optbool`. -/
theorem cmp_ne_0_optbool (ob : Option Bool) :
    cmp .Cne (of_optbool ob) (Vint I32.zero) = of_optbool ob := by
  cases ob with
  | none => rfl
  | some b => cases b <;> decide

/-- Values.v `Val.cmp_eq_1_optbool`. -/
theorem cmp_eq_1_optbool (ob : Option Bool) :
    cmp .Ceq (of_optbool ob) (Vint I32.one) = of_optbool ob := by
  cases ob with
  | none => rfl
  | some b => cases b <;> decide

/-- Values.v `Val.cmp_eq_0_optbool`. -/
theorem cmp_eq_0_optbool (ob : Option Bool) :
    cmp .Ceq (of_optbool ob) (Vint I32.zero)
      = of_optbool (ob.map Bool.not) := by
  cases ob with
  | none => rfl
  | some b => cases b <;> decide

/-- Values.v `Val.cmp_ne_1_optbool`. -/
theorem cmp_ne_1_optbool (ob : Option Bool) :
    cmp .Cne (of_optbool ob) (Vint I32.one)
      = of_optbool (ob.map Bool.not) := by
  cases ob with
  | none => rfl
  | some b => cases b <;> decide

/-- Values.v `Val.cmpu_ne_0_optbool`. -/
theorem cmpu_ne_0_optbool (valid_ptr : Block → Int → Bool) (ob : Option Bool) :
    cmpu valid_ptr .Cne (of_optbool ob) (Vint I32.zero) = of_optbool ob := by
  cases ob with
  | none => rfl
  | some b => cases b <;> rfl

/-- Values.v `Val.cmpu_eq_1_optbool`. -/
theorem cmpu_eq_1_optbool (valid_ptr : Block → Int → Bool) (ob : Option Bool) :
    cmpu valid_ptr .Ceq (of_optbool ob) (Vint I32.one) = of_optbool ob := by
  cases ob with
  | none => rfl
  | some b => cases b <;> rfl

/-- Values.v `Val.cmpu_eq_0_optbool`. -/
theorem cmpu_eq_0_optbool (valid_ptr : Block → Int → Bool) (ob : Option Bool) :
    cmpu valid_ptr .Ceq (of_optbool ob) (Vint I32.zero)
      = of_optbool (ob.map Bool.not) := by
  cases ob with
  | none => rfl
  | some b => cases b <;> rfl

/-- Values.v `Val.cmpu_ne_1_optbool`. -/
theorem cmpu_ne_1_optbool (valid_ptr : Block → Int → Bool) (ob : Option Bool) :
    cmpu valid_ptr .Cne (of_optbool ob) (Vint I32.one)
      = of_optbool (ob.map Bool.not) := by
  cases ob with
  | none => rfl
  | some b => cases b <;> rfl

/-- Values.v `Val.zero_ext_and` (the `0 ≤ n` hypothesis is implicit in the
    `Nat` width). -/
theorem zero_ext_and (n : Nat) (v : Val) :
    zero_ext n v = and v (Vint (I32.repr ((2 ^ n - 1 : Nat) : Int))) := by
  cases v <;> try rfl
  case Vint i => exact congrArg Vint (I32.zero_ext_and n i)

-- TODO(integers): `zero_ext_andl` needs `Int64.zero_ext_and`;
-- `rolm_lt_zero`, `rolm_ge_zero` need `Int.shru_rolm`/`Int.shru_lt_zero`.

/-! ### The "is less defined" relation between values

  A value is less defined than itself, and `Vundef` is less defined than
  any value. -/

/-- Values.v `Val.lessdef`. -/
inductive lessdef : Val → Val → Prop where
  | lessdef_refl (v : Val) : lessdef v v
  | lessdef_undef (v : Val) : lessdef Vundef v

/-- Values.v `Val.lessdef_same`. -/
theorem lessdef_same (v1 v2 : Val) (h : v1 = v2) : lessdef v1 v2 :=
  h ▸ lessdef.lessdef_refl v1

/-- Values.v `Val.lessdef_trans`. -/
theorem lessdef_trans (v1 v2 v3 : Val) (h1 : lessdef v1 v2)
    (h2 : lessdef v2 v3) : lessdef v1 v3 := by
  cases h1 with
  | lessdef_refl _ => exact h2
  | lessdef_undef _ => exact .lessdef_undef _

/-- Values.v `Val.lessdef_list`. -/
inductive lessdef_list : List Val → List Val → Prop where
  | lessdef_list_nil : lessdef_list [] []
  | lessdef_list_cons {v1 v2 : Val} {vl1 vl2 : List Val}
      (h : lessdef v1 v2) (hl : lessdef_list vl1 vl2) :
      lessdef_list (v1 :: vl1) (v2 :: vl2)

/-- Values.v `Val.lessdef_list_inv`. -/
theorem lessdef_list_inv (vl1 vl2 : List Val) (h : lessdef_list vl1 vl2) :
    vl1 = vl2 ∨ Vundef ∈ vl1 := by
  induction h with
  | lessdef_list_nil => exact Or.inl rfl
  | lessdef_list_cons h1 _ ih =>
    cases h1 with
    | lessdef_refl v =>
      rcases ih with heq | hmem
      · exact Or.inl (by rw [heq])
      · exact Or.inr (List.mem_cons_of_mem _ hmem)
    | lessdef_undef v => exact Or.inr (List.Mem.head _)

/-- Values.v `Val.lessdef_list_trans`. -/
theorem lessdef_list_trans (vl1 vl2 : List Val) (h1 : lessdef_list vl1 vl2) :
    ∀ vl3, lessdef_list vl2 vl3 → lessdef_list vl1 vl3 := by
  induction h1 with
  | lessdef_list_nil => exact fun _ h => h
  | lessdef_list_cons hld _ ih =>
    intro vl3 h
    cases h with
    | lessdef_list_cons hld2 htl2 =>
      exact .lessdef_list_cons (lessdef_trans _ _ _ hld hld2) (ih _ htl2)

/-! ### Compatibility of operations with the `lessdef` relation -/

/-- Values.v `Val.load_result_lessdef`. -/
theorem load_result_lessdef (chunk : MemoryChunk) (v1 v2 : Val)
    (h : lessdef v1 v2) :
    lessdef (load_result chunk v1) (load_result chunk v2) := by
  cases h with
  | lessdef_refl _ => exact .lessdef_refl _
  | lessdef_undef _ => cases chunk <;> exact .lessdef_undef _

/-- Values.v `Val.norm_bool_is_lessdef`. -/
theorem norm_bool_is_lessdef (v : Val) : lessdef (norm_bool v) v := by
  show lessdef (if is_bool v then v else Vundef) v
  by_cases h : is_bool v = true
  · rw [if_pos h]; exact .lessdef_refl v
  · rw [if_neg h]; exact .lessdef_undef v

/-- Values.v `Val.norm_bool_lessdef`. -/
theorem norm_bool_lessdef (v1 v2 : Val) (h : lessdef v1 v2) :
    lessdef (norm_bool v1) (norm_bool v2) := by
  cases h with
  | lessdef_refl _ => exact .lessdef_refl _
  | lessdef_undef _ => exact .lessdef_undef _

/-- Values.v `Val.zero_ext_lessdef`. -/
theorem zero_ext_lessdef (n : Nat) (v1 v2 : Val) (h : lessdef v1 v2) :
    lessdef (zero_ext n v1) (zero_ext n v2) := by
  cases h with
  | lessdef_refl _ => exact .lessdef_refl _
  | lessdef_undef _ => exact .lessdef_undef _

/-- Values.v `Val.sign_ext_lessdef`. -/
theorem sign_ext_lessdef (n : Nat) (v1 v2 : Val) (h : lessdef v1 v2) :
    lessdef (sign_ext n v1) (sign_ext n v2) := by
  cases h with
  | lessdef_refl _ => exact .lessdef_refl _
  | lessdef_undef _ => exact .lessdef_undef _

/-- Values.v `Val.singleoffloat_lessdef`. -/
theorem singleoffloat_lessdef (v1 v2 : Val) (h : lessdef v1 v2) :
    lessdef (singleoffloat v1) (singleoffloat v2) := by
  cases h with
  | lessdef_refl _ => exact .lessdef_refl _
  | lessdef_undef _ => exact .lessdef_undef _

/-- Values.v `Val.add_lessdef`. -/
theorem add_lessdef (v1 v1' v2 v2' : Val) (h1 : lessdef v1 v1')
    (h2 : lessdef v2 v2') : lessdef (add v1 v2) (add v1' v2') := by
  cases h1 with
  | lessdef_undef _ => exact .lessdef_undef _
  | lessdef_refl v1 =>
    cases h2 with
    | lessdef_refl v2 => exact .lessdef_refl _
    | lessdef_undef _ => cases v1 <;> exact .lessdef_undef _

/-- Values.v `Val.addl_lessdef`. -/
theorem addl_lessdef (v1 v1' v2 v2' : Val) (h1 : lessdef v1 v1')
    (h2 : lessdef v2 v2') : lessdef (addl v1 v2) (addl v1' v2') := by
  cases h1 with
  | lessdef_undef _ => exact .lessdef_undef _
  | lessdef_refl v1 =>
    cases h2 with
    | lessdef_refl v2 => exact .lessdef_refl _
    | lessdef_undef _ => cases v1 <;> exact .lessdef_undef _

/-- Values.v `Val.cmpu_bool_lessdef`. In our `ptr64 = true` configuration
    `cmpu_bool` never consults `valid_ptr`, so the monotonicity hypothesis
    is unused (Coq needs it for the 32-bit pointer cases). -/
theorem cmpu_bool_lessdef (valid_ptr valid_ptr' : Block → Int → Bool)
    (c : Comparison) (v1 v1' v2 v2' : Val) (b : Bool)
    (_hmono : ∀ b ofs, valid_ptr b ofs = true → valid_ptr' b ofs = true)
    (h1 : lessdef v1 v1') (h2 : lessdef v2 v2')
    (h : cmpu_bool valid_ptr c v1 v2 = some b) :
    cmpu_bool valid_ptr' c v1' v2' = some b := by
  cases h1 with
  | lessdef_undef _ => cases v2 <;> exact nomatch h
  | lessdef_refl v1 =>
    cases h2 with
    | lessdef_undef _ => cases v1 <;> exact nomatch h
    | lessdef_refl v2 => cases v1 <;> cases v2 <;> exact h

/-- `weak_valid_ptr` is monotone in `valid_ptr` (the inline `assert X` of
    Values.v `Val.cmpu_bool_lessdef`/`cmplu_bool_lessdef`). -/
private theorem weak_valid_ptr_mono {valid_ptr valid_ptr' : Block → Int → Bool}
    (hmono : ∀ b ofs, valid_ptr b ofs = true → valid_ptr' b ofs = true)
    (bb : Block) (ofs : Int) (h : weak_valid_ptr valid_ptr bb ofs = true) :
    weak_valid_ptr valid_ptr' bb ofs = true := by
  unfold weak_valid_ptr at h ⊢
  cases ha : valid_ptr bb ofs
  · rw [ha, Bool.false_or] at h
    rw [hmono bb (ofs - 1) h, Bool.or_true]
  · rw [hmono bb ofs ha, Bool.true_or]

/-- Values.v `Val.cmplu_bool_lessdef`. -/
theorem cmplu_bool_lessdef (valid_ptr valid_ptr' : Block → Int → Bool)
    (c : Comparison) (v1 v1' v2 v2' : Val) (b : Bool)
    (hmono : ∀ b ofs, valid_ptr b ofs = true → valid_ptr' b ofs = true)
    (h1 : lessdef v1 v1') (h2 : lessdef v2 v2')
    (h : cmplu_bool valid_ptr c v1 v2 = some b) :
    cmplu_bool valid_ptr' c v1' v2' = some b := by
  cases h1 with
  | lessdef_undef _ => cases v2 <;> exact nomatch h
  | lessdef_refl v1 =>
    cases h2 with
    | lessdef_undef _ => cases v1 <;> exact nomatch h
    | lessdef_refl v2 =>
      cases v1 <;> cases v2 <;> try exact h
      case Vlong.Vptr n bb ofs =>
        revert h
        show (if I64.eq n I64.zero
                 && weak_valid_ptr valid_ptr bb (POfs.unsigned ofs)
              then cmp_different_blocks c else none) = some b →
             (if I64.eq n I64.zero
                 && weak_valid_ptr valid_ptr' bb (POfs.unsigned ofs)
              then cmp_different_blocks c else none) = some b
        cases hz : I64.eq n I64.zero
        · intro h; exact nomatch h
        · cases hw : weak_valid_ptr valid_ptr bb (POfs.unsigned ofs)
          · intro h; exact nomatch h
          · intro h
            rw [weak_valid_ptr_mono hmono bb (POfs.unsigned ofs) hw]
            exact h
      case Vptr.Vlong bb ofs n =>
        revert h
        show (if I64.eq n I64.zero
                 && weak_valid_ptr valid_ptr bb (POfs.unsigned ofs)
              then cmp_different_blocks c else none) = some b →
             (if I64.eq n I64.zero
                 && weak_valid_ptr valid_ptr' bb (POfs.unsigned ofs)
              then cmp_different_blocks c else none) = some b
        cases hz : I64.eq n I64.zero
        · intro h; exact nomatch h
        · cases hw : weak_valid_ptr valid_ptr bb (POfs.unsigned ofs)
          · intro h; exact nomatch h
          · intro h
            rw [weak_valid_ptr_mono hmono bb (POfs.unsigned ofs) hw]
            exact h
      case Vptr.Vptr b1 o1 b2 o2 =>
        revert h
        show (if b1 = b2 then
                (if weak_valid_ptr valid_ptr b1 (POfs.unsigned o1)
                    && weak_valid_ptr valid_ptr b2 (POfs.unsigned o2)
                 then some (POfs.cmpu c o1 o2) else none)
              else
                (if valid_ptr b1 (POfs.unsigned o1)
                    && valid_ptr b2 (POfs.unsigned o2)
                 then cmp_different_blocks c else none)) = some b →
             (if b1 = b2 then
                (if weak_valid_ptr valid_ptr' b1 (POfs.unsigned o1)
                    && weak_valid_ptr valid_ptr' b2 (POfs.unsigned o2)
                 then some (POfs.cmpu c o1 o2) else none)
              else
                (if valid_ptr' b1 (POfs.unsigned o1)
                    && valid_ptr' b2 (POfs.unsigned o2)
                 then cmp_different_blocks c else none)) = some b
        by_cases hb : b1 = b2
        · rw [if_pos hb, if_pos hb]
          cases hw1 : weak_valid_ptr valid_ptr b1 (POfs.unsigned o1)
          · intro h; exact nomatch h
          · cases hw2 : weak_valid_ptr valid_ptr b2 (POfs.unsigned o2)
            · intro h; exact nomatch h
            · intro h
              rw [weak_valid_ptr_mono hmono b1 (POfs.unsigned o1) hw1,
                weak_valid_ptr_mono hmono b2 (POfs.unsigned o2) hw2]
              exact h
        · rw [if_neg hb, if_neg hb]
          cases hv1 : valid_ptr b1 (POfs.unsigned o1)
          · intro h; exact nomatch h
          · cases hv2 : valid_ptr b2 (POfs.unsigned o2)
            · intro h; exact nomatch h
            · intro h
              rw [hmono b1 (POfs.unsigned o1) hv1,
                hmono b2 (POfs.unsigned o2) hv2]
              exact h

/-- Values.v `Val.of_optbool_lessdef`. -/
theorem of_optbool_lessdef (ob ob' : Option Bool)
    (h : ∀ b, ob = some b → ob' = some b) :
    lessdef (of_optbool ob) (of_optbool ob') := by
  cases ob with
  | none => exact .lessdef_undef _
  | some b0 => rw [h b0 rfl]; exact .lessdef_refl _

/-- Values.v `Val.longofwords_lessdef`. -/
theorem longofwords_lessdef (v1 v2 v1' v2' : Val) (h1 : lessdef v1 v1')
    (h2 : lessdef v2 v2') : lessdef (longofwords v1 v2) (longofwords v1' v2') := by
  cases h1 with
  | lessdef_undef _ => exact .lessdef_undef _
  | lessdef_refl v1 =>
    cases h2 with
    | lessdef_refl v2 => exact .lessdef_refl _
    | lessdef_undef _ => cases v1 <;> exact .lessdef_undef _

/-- Values.v `Val.loword_lessdef`. -/
theorem loword_lessdef (v v' : Val) (h : lessdef v v') :
    lessdef (loword v) (loword v') := by
  cases h with
  | lessdef_refl _ => exact .lessdef_refl _
  | lessdef_undef _ => exact .lessdef_undef _

/-- Values.v `Val.hiword_lessdef`. -/
theorem hiword_lessdef (v v' : Val) (h : lessdef v v') :
    lessdef (hiword v) (hiword v') := by
  cases h with
  | lessdef_refl _ => exact .lessdef_refl _
  | lessdef_undef _ => exact .lessdef_undef _

/-- Values.v `Val.offset_ptr_zero`. -/
theorem offset_ptr_zero (v : Val) : lessdef (offset_ptr v POfs.zero) v := by
  cases v <;> try exact .lessdef_undef _
  case Vptr b o =>
    show lessdef (Vptr b (POfs.add o POfs.zero)) (Vptr b o)
    rw [POfs.add_zero]
    exact .lessdef_refl _

/-- Values.v `Val.offset_ptr_assoc`. -/
theorem offset_ptr_assoc (v : Val) (d1 d2 : Ptrofs) :
    offset_ptr (offset_ptr v d1) d2 = offset_ptr v (POfs.add d1 d2) := by
  cases v <;> try rfl
  case Vptr b o => exact congrArg (Vptr b) (POfs.add_assoc o d1 d2)

/-- Values.v `Val.lessdef_normalize`. -/
theorem lessdef_normalize (v : Val) (ty : Typ) : lessdef (normalize v ty) v := by
  cases v <;> cases ty <;> first
    | exact .lessdef_refl _
    | exact .lessdef_undef _

/-- Values.v `Val.normalize_lessdef`. -/
theorem normalize_lessdef (v v' : Val) (ty : Typ) (h : lessdef v v') :
    lessdef (normalize v ty) (normalize v' ty) := by
  cases h with
  | lessdef_refl _ => exact .lessdef_refl _
  | lessdef_undef _ => cases ty <;> exact .lessdef_undef _

/-- Values.v `Val.select_lessdef`. -/
theorem select_lessdef (ob ob' : Option Bool) (v1 v1' v2 v2' : Val) (ty : Typ)
    (h : ob = none ∨ ob = ob') (h1 : lessdef v1 v1') (h2 : lessdef v2 v2') :
    lessdef (select ob v1 v2 ty) (select ob' v1' v2' ty) := by
  rcases h with h | h
  · subst h; exact .lessdef_undef _
  · subst h
    cases ob with
    | none => exact .lessdef_undef _
    | some bb =>
      show lessdef (normalize (if bb then v1 else v2) ty)
                   (normalize (if bb then v1' else v2') ty)
      apply normalize_lessdef
      cases bb
      · exact h2
      · exact h1

/-- Values.v `Val.has_argtype_lessdef`. -/
theorem has_argtype_lessdef (v : Val) (r : Xtype) (v' : Val)
    (h : has_argtype v r) (h0 : lessdef v v') : has_argtype v' r := by
  cases h0 with
  | lessdef_refl _ => exact h
  | lessdef_undef _ => cases r <;> first | exact h.elim | trivial

/-- Values.v `Val.has_argtype_list_lessdef`. -/
theorem has_argtype_list_lessdef (vl : List Val) (rl : List Xtype)
    (vl' : List Val) (h : has_argtype_list vl rl)
    (h0 : lessdef_list vl vl') : has_argtype_list vl' rl := by
  revert h
  induction h0 generalizing rl with
  | lessdef_list_nil => exact fun h => h
  | lessdef_list_cons hld _ ih =>
    intro h
    match h with
    | ListForall2.cons ha hl =>
      exact ListForall2.cons (has_argtype_lessdef _ _ _ ha hld) (ih _ hl)

/-! ### Values and memory injections

  A memory injection `f` is a function from addresses to either `none` or
  `some` of an address and an offset. It defines a correspondence between
  the blocks of two memory states `m1` and `m2`:
  - if `f b = none`, the block `b` of `m1` has no equivalent in `m2`;
  - if `f b = some (b', ofs)`, the block `b` of `m1` corresponds to a
    sub-block at offset `ofs` of the block `b'` in `m2`. -/

/-- Values.v `Val.meminj`. -/
def Meminj : Type := Block → Option (Block × Int)

/-- Values.v `Val.inject`: a memory injection defines a relation between
    values that is the identity relation, except for pointer values which
    are shifted as prescribed by the memory injection. Moreover, `Vundef`
    values inject into any other value. -/
inductive inject (mi : Meminj) : Val → Val → Prop where
  | inject_int (i : Int32) : inject mi (Vint i) (Vint i)
  | inject_long (i : Int64) : inject mi (Vlong i) (Vlong i)
  | inject_float (f : Float) : inject mi (Vfloat f) (Vfloat f)
  | inject_single (f : Float32') : inject mi (Vsingle f) (Vsingle f)
  | inject_ptr (b1 : Block) (ofs1 : Ptrofs) (b2 : Block) (ofs2 : Ptrofs)
      (delta : Int) (h : mi b1 = some (b2, delta))
      (heq : ofs2 = POfs.add ofs1 (POfs.repr delta)) :
      inject mi (Vptr b1 ofs1) (Vptr b2 ofs2)
  | val_inject_undef (v : Val) : inject mi Vundef v

/-- Values.v `Val.inject_list`. -/
inductive inject_list (mi : Meminj) : List Val → List Val → Prop where
  | inject_list_nil : inject_list mi [] []
  | inject_list_cons {v v' : Val} {vl vl' : List Val}
      (h : inject mi v v') (hl : inject_list mi vl vl') :
      inject_list mi (v :: vl) (v' :: vl')

/-- Values.v `Val.inject_ptrofs`. -/
theorem inject_ptrofs (mi : Meminj) (i : Ptrofs) :
    inject mi (Vptrofs i) (Vptrofs i) := .inject_long _

/-! Values.v Section VAL_INJ_OPS: compatibility of operations with `inject`
    (the section variable `f` is passed explicitly). -/

/-- Values.v `Val.load_result_inject`. -/
theorem load_result_inject (f : Meminj) (chunk : MemoryChunk) (v1 v2 : Val)
    (h : inject f v1 v2) :
    inject f (load_result chunk v1) (load_result chunk v2) := by
  cases h with
  | inject_int i =>
    cases chunk <;> first
      | exact .inject_int _
      | exact .val_inject_undef _
      | (show inject f (norm_bool (Vint (I32.zero_ext 8 i)))
                       (norm_bool (Vint (I32.zero_ext 8 i)))
         rcases norm_bool_cases (Vint (I32.zero_ext 8 i)) with A | A | A <;>
           rw [A]
         · exact .val_inject_undef _
         · exact .inject_int _
         · exact .inject_int _)
  | inject_long i =>
    cases chunk <;> first
      | exact .inject_long _
      | exact .val_inject_undef _
  | inject_float f0 =>
    cases chunk <;> first
      | exact .inject_float _
      | exact .val_inject_undef _
  | inject_single f0 =>
    cases chunk <;> first
      | exact .inject_single _
      | exact .val_inject_undef _
  | inject_ptr b1 o1 b2 o2 delta hmi heq =>
    cases chunk <;> first
      | exact .val_inject_undef _
      | exact .inject_ptr _ _ _ _ _ hmi heq
  | val_inject_undef v => cases chunk <;> exact .val_inject_undef _

/-- Values.v `Val.add_inject` (all pointer cases degenerate to `Vundef` at
    `ptr64 = true`). -/
theorem add_inject (f : Meminj) (v1 v1' v2 v2' : Val)
    (h1 : inject f v1 v1') (h2 : inject f v2 v2') :
    inject f (add v1 v2) (add v1' v2') := by
  cases h1 <;> cases h2 <;> constructor

/-- Values.v `Val.sub_inject` (all pointer cases degenerate to `Vundef` at
    `ptr64 = true`). -/
theorem sub_inject (f : Meminj) (v1 v1' v2 v2' : Val)
    (h1 : inject f v1 v1') (h2 : inject f v2 v2') :
    inject f (sub v1 v2) (sub v1' v2') := by
  cases h1 <;> cases h2 <;> constructor

/-- Values.v `Val.addl_inject`. -/
theorem addl_inject (f : Meminj) (v1 v1' v2 v2' : Val)
    (h1 : inject f v1 v1') (h2 : inject f v2 v2') :
    inject f (addl v1 v2) (addl v1' v2') := by
  cases h1 with
  | inject_int _ => cases h2 <;> exact .val_inject_undef _
  | inject_float _ => cases h2 <;> exact .val_inject_undef _
  | inject_single _ => cases h2 <;> exact .val_inject_undef _
  | val_inject_undef _ => cases h2 <;> exact .val_inject_undef _
  | inject_long n1 =>
    cases h2 with
    | inject_long n2 => exact .inject_long _
    | inject_ptr b1 o1 b2 o2 delta hmi heq =>
      subst heq
      exact .inject_ptr _ _ _ _ _ hmi (by
        simp only [POfs.of_int64_eq]
        show o1 + POfs.repr delta + n1 = o1 + n1 + POfs.repr delta
        rw [BitVec.add_assoc, BitVec.add_assoc,
          BitVec.add_comm (POfs.repr delta) n1])
    | inject_int _ => exact .val_inject_undef _
    | inject_float _ => exact .val_inject_undef _
    | inject_single _ => exact .val_inject_undef _
    | val_inject_undef _ => exact .val_inject_undef _
  | inject_ptr b1 o1 b2 o2 delta hmi heq =>
    cases h2 with
    | inject_long n =>
      subst heq
      exact .inject_ptr _ _ _ _ _ hmi (by
        simp only [POfs.of_int64_eq]
        show o1 + POfs.repr delta + n = o1 + n + POfs.repr delta
        rw [BitVec.add_assoc, BitVec.add_assoc,
          BitVec.add_comm (POfs.repr delta) n])
    | inject_int _ => exact .val_inject_undef _
    | inject_float _ => exact .val_inject_undef _
    | inject_single _ => exact .val_inject_undef _
    | inject_ptr _ _ _ _ _ _ _ => exact .val_inject_undef _
    | val_inject_undef _ => exact .val_inject_undef _

/-- Values.v `Val.subl_inject`. -/
theorem subl_inject (f : Meminj) (v1 v1' v2 v2' : Val)
    (h1 : inject f v1 v1') (h2 : inject f v2 v2') :
    inject f (subl v1 v2) (subl v1' v2') := by
  cases h1 with
  | inject_int _ => cases h2 <;> exact .val_inject_undef _
  | inject_float _ => cases h2 <;> exact .val_inject_undef _
  | inject_single _ => cases h2 <;> exact .val_inject_undef _
  | val_inject_undef _ => cases h2 <;> exact .val_inject_undef _
  | inject_long n1 =>
    cases h2 with
    | inject_long n2 => exact .inject_long _
    | inject_int _ => exact .val_inject_undef _
    | inject_float _ => exact .val_inject_undef _
    | inject_single _ => exact .val_inject_undef _
    | inject_ptr _ _ _ _ _ _ _ => exact .val_inject_undef _
    | val_inject_undef _ => exact .val_inject_undef _
  | inject_ptr b1 o1 b2 o2 delta hmi heq =>
    cases h2 with
    | inject_long n =>
      subst heq
      exact .inject_ptr _ _ _ _ _ hmi (by
        simp only [POfs.of_int64_eq]
        exact POfs.sub_add_l o1 (POfs.repr delta) n)
    | inject_int _ => exact .val_inject_undef _
    | inject_float _ => exact .val_inject_undef _
    | inject_single _ => exact .val_inject_undef _
    | val_inject_undef _ => exact .val_inject_undef _
    | inject_ptr b1' o1' b2' o2' delta' hmi' heq' =>
      subst heq heq'
      by_cases hb : b1 = b1'
      · subst hb
        have hpair : (b2, delta) = (b2', delta') :=
          Option.some.inj (hmi.symm.trans hmi')
        obtain ⟨rfl, rfl⟩ : b2 = b2' ∧ delta = delta' :=
          ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
        show inject f
          (if b1 = b1 then Vlong (POfs.to_int64 (POfs.sub o1 o1'))
           else Vundef)
          (if b2 = b2 then
            Vlong (POfs.to_int64
              (POfs.sub (POfs.add o1 (POfs.repr delta))
                (POfs.add o1' (POfs.repr delta))))
           else Vundef)
        rw [if_pos rfl, if_pos rfl, POfs.sub_shifted o1 o1' (POfs.repr delta)]
        exact .inject_long _
      · show inject f
          (if b1 = b1' then Vlong (POfs.to_int64 (POfs.sub o1 o1'))
           else Vundef)
          (subl (Vptr b2 (POfs.add o1 (POfs.repr delta)))
            (Vptr b2' (POfs.add o1' (POfs.repr delta'))))
        rw [if_neg hb]
        exact .val_inject_undef _

/-- Values.v `Val.offset_ptr_inject`. -/
theorem offset_ptr_inject (f : Meminj) (v v' : Val) (ofs : Ptrofs)
    (h : inject f v v') : inject f (offset_ptr v ofs) (offset_ptr v' ofs) := by
  cases h with
  | inject_int _ => exact .val_inject_undef _
  | inject_long _ => exact .val_inject_undef _
  | inject_float _ => exact .val_inject_undef _
  | inject_single _ => exact .val_inject_undef _
  | val_inject_undef _ => exact .val_inject_undef _
  | inject_ptr b1 o1 b2 o2 delta hmi heq =>
    subst heq
    exact .inject_ptr _ _ _ _ _ hmi (by
      show o1 + POfs.repr delta + ofs = o1 + ofs + POfs.repr delta
      rw [BitVec.add_assoc, BitVec.add_assoc,
        BitVec.add_comm (POfs.repr delta) ofs])

/-- Values.v `Val.cmp_bool_inject`. -/
theorem cmp_bool_inject (f : Meminj) (c : Comparison) (v1 v2 v1' v2' : Val)
    (b : Bool) (h1 : inject f v1 v1') (h2 : inject f v2 v2')
    (h : cmp_bool c v1 v2 = some b) : cmp_bool c v1' v2' = some b := by
  cases h1 <;> cases h2 <;> first | exact h | exact nomatch h

/-- Values.v `Val.cmpu_bool_inject`. At `ptr64 = true` all pointer cases of
    `cmpu_bool` return `none`, so the four pointer-validity hypotheses of
    Values.v's Section VAL_INJ_OPS are unused; they are kept (underscored)
    for statement fidelity. -/
theorem cmpu_bool_inject (f : Meminj) (valid_ptr1 valid_ptr2 : Block → Int → Bool)
    (c : Comparison) (v1 v2 v1' v2' : Val) (b : Bool)
    (_valid_ptr_inj : ∀ b1 ofs b2 delta, f b1 = some (b2, delta) →
      valid_ptr1 b1 (POfs.unsigned ofs) = true →
      valid_ptr2 b2 (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (_weak_valid_ptr_inj : ∀ b1 ofs b2 delta, f b1 = some (b2, delta) →
      weak_valid_ptr valid_ptr1 b1 (POfs.unsigned ofs) = true →
      weak_valid_ptr valid_ptr2 b2
        (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (_weak_valid_ptr_no_overflow : ∀ b1 ofs b2 delta,
      f b1 = some (b2, delta) →
      weak_valid_ptr valid_ptr1 b1 (POfs.unsigned ofs) = true →
      0 ≤ POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ∧
        POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ≤ POfs.max_unsigned)
    (_valid_different_ptrs_inj : ∀ b1 ofs1 b2 ofs2 b1' delta1 b2' delta2,
      b1 ≠ b2 →
      valid_ptr1 b1 (POfs.unsigned ofs1) = true →
      valid_ptr1 b2 (POfs.unsigned ofs2) = true →
      f b1 = some (b1', delta1) → f b2 = some (b2', delta2) →
      b1' ≠ b2' ∨
        POfs.unsigned (POfs.add ofs1 (POfs.repr delta1))
          ≠ POfs.unsigned (POfs.add ofs2 (POfs.repr delta2)))
    (h1 : inject f v1 v1') (h2 : inject f v2 v2')
    (h : cmpu_bool valid_ptr1 c v1 v2 = some b) :
    cmpu_bool valid_ptr2 c v1' v2' = some b := by
  cases h1 <;> cases h2 <;> first | exact h | exact nomatch h

-- TODO(integers): `cmplu_bool_inject` needs `Ptrofs.translate_cmpu` (and
-- the arithmetic on `unsigned`/`repr` behind it), not yet available for
-- `I64`/`POfs`.

/-- Values.v `Val.longofwords_inject`. -/
theorem longofwords_inject (f : Meminj) (v1 v2 v1' v2' : Val)
    (h1 : inject f v1 v1') (h2 : inject f v2 v2') :
    inject f (longofwords v1 v2) (longofwords v1' v2') := by
  cases h1 <;> cases h2 <;> constructor

/-- Values.v `Val.loword_inject`. -/
theorem loword_inject (f : Meminj) (v v' : Val) (h : inject f v v') :
    inject f (loword v) (loword v') := by
  cases h <;> constructor

/-- Values.v `Val.hiword_inject`. -/
theorem hiword_inject (f : Meminj) (v v' : Val) (h : inject f v v') :
    inject f (hiword v) (hiword v') := by
  cases h <;> constructor

/-- Values.v `Val.normalize_inject`. -/
theorem normalize_inject (f : Meminj) (v v' : Val) (ty : Typ)
    (h : inject f v v') : inject f (normalize v ty) (normalize v' ty) := by
  cases h with
  | inject_int _ =>
    cases ty <;> first | exact .inject_int _ | exact .val_inject_undef _
  | inject_long _ =>
    cases ty <;> first | exact .inject_long _ | exact .val_inject_undef _
  | inject_float _ =>
    cases ty <;> first | exact .inject_float _ | exact .val_inject_undef _
  | inject_single _ =>
    cases ty <;> first | exact .inject_single _ | exact .val_inject_undef _
  | inject_ptr b1 o1 b2 o2 delta hmi heq =>
    cases ty <;> first
      | exact .val_inject_undef _
      | exact .inject_ptr _ _ _ _ _ hmi heq
  | val_inject_undef _ => cases ty <;> exact .val_inject_undef _

/-- Values.v `Val.select_inject`. -/
theorem select_inject (f : Meminj) (ob ob' : Option Bool) (v1 v1' v2 v2' : Val)
    (ty : Typ) (h : ob = none ∨ ob = ob')
    (h1 : inject f v1 v1') (h2 : inject f v2 v2') :
    inject f (select ob v1 v2 ty) (select ob' v1' v2' ty) := by
  rcases h with h | h
  · subst h; exact .val_inject_undef _
  · subst h
    cases ob with
    | none => exact .val_inject_undef _
    | some bb =>
      show inject f (normalize (if bb then v1 else v2) ty)
                    (normalize (if bb then v1' else v2') ty)
      apply normalize_inject
      cases bb
      · exact h2
      · exact h1

/-- Values.v `Val.has_argtype_inject`. -/
theorem has_argtype_inject (f : Meminj) (v : Val) (r : Xtype) (v' : Val)
    (h : has_argtype v r) (h0 : inject f v v') : has_argtype v' r := by
  cases h0 with
  | inject_int _ => exact h
  | inject_long _ => exact h
  | inject_float _ => exact h
  | inject_single _ => exact h
  | inject_ptr b1 o1 b2 o2 delta hmi heq => cases r <;> exact h
  | val_inject_undef _ => cases r <;> first | exact h.elim | trivial

/-- Values.v `Val.has_argtype_list_inject`. -/
theorem has_argtype_list_inject (f : Meminj) (vl : List Val)
    (rl : List Xtype) (vl' : List Val) (h : has_argtype_list vl rl)
    (h0 : inject_list f vl vl') : has_argtype_list vl' rl := by
  revert h
  induction h0 generalizing rl with
  | inject_list_nil => exact fun h => h
  | inject_list_cons hv _ ih =>
    intro h
    match h with
    | ListForall2.cons ha hl =>
      exact ListForall2.cons (has_argtype_inject _ _ _ _ ha hv) (ih _ hl)

end Val

/-- Values.v `Notation meminj := Val.meminj`. -/
abbrev Meminj := Val.Meminj

/-- Values.v `inject_incr`: monotone evolution of a memory injection. -/
def inject_incr (f1 f2 : Meminj) : Prop :=
  ∀ b b' delta, f1 b = some (b', delta) → f2 b = some (b', delta)

/-- Values.v `inject_incr_refl`. -/
theorem inject_incr_refl (f : Meminj) : inject_incr f f :=
  fun _ _ _ h => h

/-- Values.v `inject_incr_trans`. -/
theorem inject_incr_trans (f1 f2 f3 : Meminj) (h1 : inject_incr f1 f2)
    (h2 : inject_incr f2 f3) : inject_incr f1 f3 :=
  fun b b' delta h => h2 b b' delta (h1 b b' delta h)

/-- Values.v `val_inject_incr`. -/
theorem val_inject_incr (f1 f2 : Meminj) (v v' : Val)
    (h : inject_incr f1 f2) (hv : Val.inject f1 v v') : Val.inject f2 v v' := by
  cases hv with
  | inject_int i => exact .inject_int i
  | inject_long i => exact .inject_long i
  | inject_float f0 => exact .inject_float f0
  | inject_single f0 => exact .inject_single f0
  | inject_ptr b1 o1 b2 o2 delta hmi heq =>
    exact .inject_ptr _ _ _ _ _ (h _ _ _ hmi) heq
  | val_inject_undef _ => exact .val_inject_undef _

/-- Values.v `val_inject_list_incr`. -/
theorem val_inject_list_incr (f1 f2 : Meminj) (vl vl' : List Val)
    (h : inject_incr f1 f2) (hv : Val.inject_list f1 vl vl') :
    Val.inject_list f2 vl vl' := by
  induction hv with
  | inject_list_nil => exact .inject_list_nil
  | inject_list_cons hi _ ih =>
    exact .inject_list_cons (val_inject_incr _ _ _ _ h hi) ih

/-- Values.v `val_inject_lessdef`. -/
theorem val_inject_lessdef (v1 v2 : Val) :
    Val.lessdef v1 v2 ↔ Val.inject (fun b => some (b, 0)) v1 v2 := by
  constructor
  · intro h
    cases h with
    | lessdef_refl _ =>
      cases v1 with
      | Vundef => exact .val_inject_undef _
      | Vint i => exact .inject_int i
      | Vlong n => exact .inject_long n
      | Vfloat f => exact .inject_float f
      | Vsingle f => exact .inject_single f
      | Vptr b o => exact .inject_ptr _ _ _ _ _ rfl (POfs.add_zero o).symm
    | lessdef_undef _ => exact .val_inject_undef _
  · intro h
    cases h with
    | inject_int i => exact .lessdef_refl _
    | inject_long i => exact .lessdef_refl _
    | inject_float f => exact .lessdef_refl _
    | inject_single f => exact .lessdef_refl _
    | val_inject_undef v => exact .lessdef_undef _
    | inject_ptr b1 o1 b2 o2 delta hmi heq =>
      have hpair : (b1, (0 : Int)) = (b2, delta) := Option.some.inj hmi
      obtain ⟨rfl, rfl⟩ : b1 = b2 ∧ (0 : Int) = delta :=
        ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
      subst heq
      show Val.lessdef (Vptr b1 o1) (Vptr b1 (POfs.add o1 POfs.zero))
      rw [POfs.add_zero]
      exact .lessdef_refl _

/-- Values.v `val_inject_list_lessdef`. -/
theorem val_inject_list_lessdef (vl1 vl2 : List Val) :
    Val.lessdef_list vl1 vl2
      ↔ Val.inject_list (fun b => some (b, 0)) vl1 vl2 := by
  constructor
  · intro h
    induction h with
    | lessdef_list_nil => exact .inject_list_nil
    | lessdef_list_cons h1 _ ih =>
      exact .inject_list_cons ((val_inject_lessdef _ _).mp h1) ih
  · intro h
    induction h with
    | inject_list_nil => exact .lessdef_list_nil
    | inject_list_cons h1 _ ih =>
      exact .lessdef_list_cons ((val_inject_lessdef _ _).mpr h1) ih

/-- Values.v `inject_id`: the identity injection gives rise to the "less
    defined than" relation. -/
def inject_id : Meminj := fun b => some (b, 0)

/-- Values.v `val_inject_id`. -/
theorem val_inject_id (v1 v2 : Val) :
    Val.inject inject_id v1 v2 ↔ Val.lessdef v1 v2 :=
  (val_inject_lessdef v1 v2).symm

/-- Values.v `compose_meminj`: composing two memory injections. -/
def compose_meminj (f f' : Meminj) : Meminj := fun b =>
  match f b with
  | none => none
  | some (b', delta) =>
      match f' b' with
      | none => none
      | some (b'', delta') => some (b'', delta + delta')

/-- Values.v `val_inject_compose`. -/
theorem val_inject_compose (f f' : Meminj) (v1 v2 v3 : Val)
    (h1 : Val.inject f v1 v2) (h2 : Val.inject f' v2 v3) :
    Val.inject (compose_meminj f f') v1 v3 := by
  cases h1 with
  | inject_int i => cases h2; exact .inject_int i
  | inject_long i => cases h2; exact .inject_long i
  | inject_float f0 => cases h2; exact .inject_float f0
  | inject_single f0 => cases h2; exact .inject_single f0
  | val_inject_undef v => exact .val_inject_undef _
  | inject_ptr b1 o1 b2 o2 delta hmi heq =>
    cases h2 with
    | inject_ptr b2' o2' b3 o3 delta' hmi' heq' =>
      subst heq heq'
      refine .inject_ptr _ _ _ _ (delta + delta') ?_ ?_
      · show compose_meminj f f' b1 = some (b3, delta + delta')
        simp [compose_meminj, hmi, hmi']
      · rw [POfs.repr_add, ← POfs.add_assoc]

end LCC
