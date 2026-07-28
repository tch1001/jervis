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
  - Float/Float32 arithmetic and int↔float conversions do not exist yet in
    LCC/Lib/Floats.lean (see docs/flocq-strategy.md); the corresponding value
    operations (`addf`, `intoffloat`, `singleoffloat`, ...) are TODOs below.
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

-- TODO(floats): `intoffloat`, `intuoffloat`, `floatofint`, `floatofintu`,
-- `intofsingle`, `intuofsingle`, `singleofint`, `singleofintu` need the
-- int↔float conversions (`Float.to_int`, `Float.of_int`, ...) that
-- LCC/Lib/Floats.lean does not provide yet.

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

-- TODO(floats): `singleoffloat`, `floatofsingle` need `Float.to_single` /
-- `Float.of_single`.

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

-- TODO(floats): `addf`, `subf`, `mulf`, `divf`, `floatofwords`, `addfs`,
-- `subfs`, `mulfs`, `divfs` need the Flocq arithmetic (`Float.add`, ...,
-- `Float.from_words`) that LCC/Lib/Floats.lean does not provide yet.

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

-- TODO(floats): `longoffloat`, `longuoffloat`, `longofsingle`,
-- `longuofsingle`, `floatoflong`, `floatoflongu`, `singleoflong`,
-- `singleoflongu` need the int↔float conversions.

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

end Val

end LCC
