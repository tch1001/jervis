/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/Initializers.v`.

  Compile-time evaluation of constant expressions and translation of C
  aggregate initializers to `InitData` lists.
-/
import LCC.Cfrontend.Csyntax
import LCC.Common.Globalenvs

namespace LCC
namespace Initializers

open Ctypes Cop Csyntax

/-! ## Evaluation of compile-time constant expressions -/

def do_cast (v : Val) (t₁ t₂ : Ctypes.type) : Res Val :=
  match sem_cast v t₁ t₂ Mem.empty with
  | some v' => .ok v'
  | none => .error (msg "undefined cast")

def lookup_composite (ce : composite_env) (id : Ident) : Res composite :=
  match PTree.get id ce with
  | some co => .ok co
  | none => .error [.MSG "Undefined struct or union ", .CTX id]

def constval (ce : composite_env) : expr → Res Val
  | .Eval v _ =>
      match v with
      | .Vint _ | .Vfloat _ | .Vsingle _ | .Vlong _ => .ok v
      | .Vptr _ _ | .Vundef => .error (msg "illegal constant")
  | .Evalof l ty =>
      match access_mode ty with
      | .By_reference | .By_copy => constval ce l
      | _ => .error (msg "dereferencing of an l-value")
  | .Eaddrof l _ => constval ce l
  | .Eunop op r₁ _ => do
      let v₁ ← constval ce r₁
      match sem_unary_operation op v₁ (typeof r₁) Mem.empty with
      | some v => .ok v
      | none => .error (msg "undefined unary operation")
  | .Ebinop op r₁ r₂ _ => do
      let v₁ ← constval ce r₁
      let v₂ ← constval ce r₂
      match sem_binary_operation ce op v₁ (typeof r₁) v₂ (typeof r₂)
          Mem.empty with
      | some v => .ok v
      | none => .error (msg "undefined binary operation")
  | .Ecast r ty => do
      let v ← constval ce r
      do_cast v (typeof r) ty
  | .Esizeof ty _ => .ok (Vptrofs (POfs.repr (sizeof ce ty)))
  | .Ealignof ty _ => .ok (Vptrofs (POfs.repr (alignof ce ty)))
  | .Eseqand r₁ r₂ _ => do
      let v₁ ← constval ce r₁
      let v₂ ← constval ce r₂
      match bool_val v₁ (typeof r₁) Mem.empty with
      | some true => do_cast v₂ (typeof r₂) type_bool
      | some false => .ok (.Vint I32.zero)
      | none => .error (msg "undefined && operation")
  | .Eseqor r₁ r₂ _ => do
      let v₁ ← constval ce r₁
      let v₂ ← constval ce r₂
      match bool_val v₁ (typeof r₁) Mem.empty with
      | some false => do_cast v₂ (typeof r₂) type_bool
      | some true => .ok (.Vint I32.one)
      | none => .error (msg "undefined || operation")
  | .Econdition r₁ r₂ r₃ ty => do
      let v₁ ← constval ce r₁
      let v₂ ← constval ce r₂
      let v₃ ← constval ce r₃
      match bool_val v₁ (typeof r₁) Mem.empty with
      | some true => do_cast v₂ (typeof r₂) ty
      | some false => do_cast v₃ (typeof r₃) ty
      | none => .error (msg "condition is undefined")
  | .Ecomma r₁ r₂ _ => do
      let _ ← constval ce r₁
      constval ce r₂
  | .Evar x _ => .ok (.Vptr x POfs.zero)
  | .Ederef r _ => constval ce r
  | .Efield l f _ => do
      let (delta, bf) ←
        match typeof l with
        | .Tstruct id _ => do
            let co ← lookup_composite ce id
            field_offset ce f co.co_members
        | .Tunion id _ => do
            let co ← lookup_composite ce id
            union_field_offset ce f co.co_members
        | _ => .error (msg "ill-typed field access")
      let v ← constval ce l
      match bf with
      | .Full =>
          .ok (if Archi.ptr64 then
            Val.addl v (.Vlong (I64.repr delta))
          else
            Val.add v (.Vint (I32.repr delta)))
      | .Bits .. => .error (msg "taking the address of a bitfield")
  | .Eparen r tycast _ => do
      let v ← constval ce r
      do_cast v (typeof r) tycast
  | _ => .error (msg "not a compile-time constant")

def constval_cast (ce : composite_env) (a : expr) (ty : Ctypes.type) :
    Res Val := do
  let v ← constval ce a
  do_cast v (typeof a) ty

/-! ## Building initialization data -/

structure state : Type where
  init : List InitData
  curr : Int
  total_size : Int
  deriving Repr

def initial_state (sz : Int) : state :=
  { init := [], curr := 0, total_size := sz }

def int_of_byte (b : Byte) : Int32 := I32.repr b.toNat

def Init_byte (b : Byte) : InitData := .Init_int8 (int_of_byte b)

def add_rev_bytes : List Byte → List InitData → List InitData
  | [], il => il
  | b :: l, il => add_rev_bytes l (Init_byte b :: il)

def add_zeros (n : Int) (il : List InitData) : List InitData :=
  List.replicate n.toNat (.Init_int8 I32.zero) ++ il

def normalize : List InitData → Int → Res (List InitData)
  | il, depth =>
      if depth ≤ 0 then .ok il
      else
        match il with
        | [] => .error (msg "normalize: empty list")
        | .Init_int8 n :: il => do
            let il' ← normalize il (depth - 1)
            .ok (.Init_int8 n :: il')
        | .Init_int16 n :: il => do
            let il' ← normalize il (depth - 2)
            .ok (add_rev_bytes (encode_int 2 (I32.unsigned n)) il')
        | .Init_int32 n :: il => do
            let il' ← normalize il (depth - 4)
            .ok (add_rev_bytes (encode_int 4 (I32.unsigned n)) il')
        | .Init_int64 n :: il => do
            let il' ← normalize il (depth - 8)
            .ok (add_rev_bytes (encode_int 8 (I64.unsigned n)) il')
        | .Init_float32 f :: il => do
            let il' ← normalize il (depth - 4)
            .ok (add_rev_bytes
              (encode_int 4 (I32.unsigned (Float32'.to_bits f))) il')
        | .Init_float64 f :: il => do
            let il' ← normalize il (depth - 8)
            .ok (add_rev_bytes
              (encode_int 8 (I64.unsigned (Float.to_bits f))) il')
        | .Init_addrof _ _ :: _ =>
            .error (msg "normalize: Init_addrof")
        | .Init_space n :: il =>
            let n := max 0 n
            if n ≤ depth then do
              let il' ← normalize il (depth - n)
              .ok (add_zeros n il')
            else
              .ok (add_zeros depth (.Init_space (n - depth) :: il))
termination_by il depth => (il.length, depth.toNat)

def decompose_rec (accu : List Byte) :
    List InitData → Int → Res (List Byte × List InitData)
  | il, depth =>
      if depth ≤ 0 then .ok (accu, il)
      else
        match il with
        | .Init_int8 n :: il =>
            decompose_rec (BitVec.ofInt 8 (I32.unsigned n) :: accu)
              il (depth - 1)
        | _ => .error (msg "decompose: wrong shape")
termination_by il depth => (il.length, depth.toNat)

def decompose (il : List InitData) (depth : Int) :
    Res (List Byte × List InitData) :=
  decompose_rec [] il depth

def trisection (il : List InitData) (depth sz : Int) :
    Res (List Byte × List Byte × List InitData) := do
  let il₀ ← normalize il (depth + sz)
  let (bytes₁, il₁) ← decompose il₀ depth
  let (bytes₂, il₂) ← decompose il₁ sz
  .ok (bytes₁, bytes₂, il₂)

def pad_to (s : state) (pos : Int) : state :=
  if pos ≤ s.curr then s
  else
    { init := .Init_space (pos - s.curr) :: s.init
      curr := pos
      total_size := s.total_size }

def store_data (s : state) (pos : Int) (i : InitData) : Res state := do
  let sz := init_data_size i
  if !(decide (0 ≤ pos) && decide (pos + sz ≤ s.total_size)) then
    Res.assertionFailed
  else if s.curr ≤ pos then
    .ok
      { init := i :: (if s.curr < pos then
          .Init_space (pos - s.curr) :: s.init else s.init)
        curr := pos + sz
        total_size := s.total_size }
  else
    let s' := pad_to s (pos + sz)
    let (bytes₁, _, il₂) ←
      trisection s'.init (s'.curr - (pos + sz)) sz
    .ok
      { init := add_rev_bytes bytes₁ (i :: il₂)
        curr := s'.curr
        total_size := s'.total_size }

def init_data_for_carrier (isz : intsize) (n : Int32) : InitData :=
  match isz with
  | .I8 | .IBool => .Init_int8 n
  | .I16 => .Init_int16 n
  | .I32 => .Init_int32 n

def store_int (s : state) (pos : Int) (isz : intsize) (n : Int32) :
    Res state :=
  store_data s pos (init_data_for_carrier isz n)

def load_int (s : state) (pos : Int) (isz : intsize) : Res Int32 := do
  let chunk := chunk_for_carrier isz
  let sz := size_chunk chunk
  if !(decide (0 ≤ pos) && decide (pos + sz ≤ s.total_size)) then
    Res.assertionFailed
  else
    let s' := pad_to s (pos + sz)
    let (_, bytes₂, _) ← trisection s'.init (s'.curr - (pos + sz)) sz
    .ok (I32.repr (decode_int bytes₂))

def init_data_list_of_state (s : state) : Res (List InitData) :=
  if s.curr ≤ s.total_size then
    .ok (pad_to s s.total_size).init.reverse
  else Res.assertionFailed

/-! ## Translation of initializers -/

mutual
  inductive initializer : Type where
    | Init_single (a : expr)
    | Init_array (il : initializer_list)
    | Init_struct (il : initializer_list)
    | Init_union (f : Ident) (i : initializer)

  inductive initializer_list : Type where
    | Init_nil
    | Init_cons (i : initializer) (il : initializer_list)
end

def length_initializer_list : initializer_list → Int
  | .Init_nil => 0
  | .Init_cons _ il => length_initializer_list il + 1

def transl_init_single_data (v : Val) (ty : Ctypes.type) : Res InitData :=
  match v, ty with
  | .Vint n, .Tint .I8 _ _
  | .Vint n, .Tint .IBool _ _ => .ok (.Init_int8 n)
  | .Vint n, .Tint .I16 _ _ => .ok (.Init_int16 n)
  | .Vint n, .Tint .I32 _ _ => .ok (.Init_int32 n)
  | .Vint n, .Tpointer _ _ =>
      if !Archi.ptr64 then .ok (.Init_int32 n) else Res.assertionFailed
  | .Vlong n, .Tlong _ _ => .ok (.Init_int64 n)
  | .Vlong n, .Tpointer _ _ =>
      if Archi.ptr64 then .ok (.Init_int64 n) else Res.assertionFailed
  | .Vsingle f, .Tfloat .F32 _ => .ok (.Init_float32 f)
  | .Vfloat f, .Tfloat .F64 _ => .ok (.Init_float64 f)
  | .Vptr id ofs, .Tint .I32 _ _ =>
      if !Archi.ptr64 then .ok (.Init_addrof id ofs) else Res.assertionFailed
  | .Vptr id ofs, .Tlong _ _ =>
      if Archi.ptr64 then .ok (.Init_addrof id ofs) else Res.assertionFailed
  | .Vptr id ofs, .Tpointer _ _ => .ok (.Init_addrof id ofs)
  | .Vundef, _ => .error (msg "undefined operation in initializer")
  | _, _ => .error (msg "type mismatch in initializer")

def transl_init_single (ce : composite_env) (ty : Ctypes.type) (a : expr) :
    Res InitData := do
  let v ← constval_cast ce a ty
  transl_init_single_data v ty

def bitfield_insert (pos width : Int) (n p : Int32) : Int32 :=
  let mask := I32.shl (I32.repr ((2 : Int) ^ width.toNat - 1)) (I32.repr pos)
  I32.or (I32.shl (I32.zero_ext width.toNat p) (I32.repr pos))
    (I32.and n (I32.not mask))

def transl_init_bitfield (ce : composite_env) (s : state)
    (ty : Ctypes.type) (sz : intsize) (p w : Int)
    (i : initializer) (pos : Int) : Res state :=
  match i with
  | .Init_single a => do
      let v ← constval_cast ce a ty
      match v with
      | .Vint n => do
          let c ← load_int s pos sz
          let c' := bitfield_insert (first_bit sz p w) w c n
          store_int s pos sz c'
      | .Vundef =>
          .error (msg "undefined operation in bitfield initializer")
      | _ => .error (msg "type mismatch in bitfield initializer")
  | _ => .error (msg "bitfield initialized by composite initializer")

def member_not_initialized : member → Bool
  | .Member_plain _ _ => false
  | .Member_bitfield _ _ _ _ width padding =>
      padding || decide (width ≤ 0)

mutual
  private def initializer_size : initializer → Nat
    | .Init_single _ => 1
    | .Init_array il | .Init_struct il => initializer_list_size il + 1
    | .Init_union _ i => initializer_size i + 1

  private def initializer_list_size : initializer_list → Nat
    | .Init_nil => 0
    | .Init_cons i il => initializer_size i + initializer_list_size il + 1
end

mutual
  def transl_init_rec (ce : composite_env) (s : state)
      (ty : Ctypes.type) (i : initializer) (pos : Int) : Res state :=
    match i, ty with
    | .Init_single a, _ => do
        let d ← transl_init_single ce ty a
        store_data s pos d
    | .Init_array il, .Tarray tyelt nelt _ =>
        if length_initializer_list il ≤ max 0 nelt then
          transl_init_array ce s tyelt il pos
        else Res.assertionFailed
    | .Init_struct il, .Tstruct id _ => do
        let co ← lookup_composite ce id
        match co.co_su with
        | .Struct => transl_init_struct ce s co.co_members il pos 0
        | .Union =>
            .error [.MSG "struct/union mismatch on ", .CTX id]
    | .Init_union f i₁, .Tunion id _ => do
        let co ← lookup_composite ce id
        match co.co_su with
        | .Struct =>
            .error [.MSG "union/struct mismatch on ", .CTX id]
        | .Union => do
            let ty₁ ← field_type f co.co_members
            let (delta, layout) ← union_field_offset ce f co.co_members
            match layout with
            | .Full => transl_init_rec ce s ty₁ i₁ (pos + delta)
            | .Bits sz _ p w =>
                transl_init_bitfield ce s ty₁ sz p w i₁ (pos + delta)
    | _, _ => .error (msg "wrong type for compound initializer")
  termination_by (initializer_size i, 2, 0)
  decreasing_by
    all_goals
      exact Prod.Lex.left _ _ (by simp [initializer_size])

  def transl_init_array (ce : composite_env) (s : state)
      (tyelt : Ctypes.type) (il : initializer_list) (pos : Int) : Res state :=
    match il with
    | .Init_nil => .ok s
    | .Init_cons i₁ il' => do
        let s₁ ← transl_init_rec ce s tyelt i₁ pos
        transl_init_array ce s₁ tyelt il' (pos + sizeof ce tyelt)
  termination_by (initializer_list_size il, 1, 0)
  decreasing_by
    all_goals
      exact Prod.Lex.left _ _ (by
        simp [initializer_list_size]
        omega)

  def transl_init_struct (ce : composite_env) (s : state)
      (ms : members) (il : initializer_list) (base pos : Int) : Res state :=
    match il with
    | .Init_nil => .ok s
    | .Init_cons i₁ il' =>
        transl_init_struct_members ce s ms i₁ il' base pos
  termination_by (initializer_list_size il, 1, 0)
  decreasing_by
    exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))

  def transl_init_struct_members (ce : composite_env) (s : state)
      (ms : members) (i₁ : initializer) (il' : initializer_list)
      (base fieldPos : Int) : Res state :=
    match ms with
    | [] => .error (msg "too many elements in struct initializer")
    | m :: ms' =>
        if member_not_initialized m then
          transl_init_struct_members ce s ms' i₁ il' base
            (next_field ce fieldPos m)
        else do
          let (delta, layout) ← layout_field ce fieldPos m
          let s₁ ←
            match layout with
            | .Full =>
                transl_init_rec ce s (type_member m) i₁ (base + delta)
            | .Bits sz _ p w =>
                transl_init_bitfield ce s (type_member m) sz p w i₁
                  (base + delta)
          transl_init_struct ce s₁ ms' il' base (next_field ce fieldPos m)
  termination_by
    (initializer_size i₁ + initializer_list_size il' + 1, 0, ms.length)
  decreasing_by
    all_goals
      first
      | exact Prod.Lex.left _ _ (by omega)
      | exact Prod.Lex.right _ (Prod.Lex.right _ (by simp))
end

def transl_init (ce : composite_env) (ty : Ctypes.type) (i : initializer) :
    Res (List InitData) := do
  let s₀ := initial_state (sizeof ce ty)
  let s₁ ← transl_init_rec ce s₀ ty i 0
  init_data_list_of_state s₁

end Initializers
end LCC
