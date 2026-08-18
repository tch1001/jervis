/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/Ctypes.v`.

  C source-language types, composite layout, composite environments, and
  the C-language compilation-unit linker.
-/
import LCC.Common.Memdata
import LCC.Common.Linking

namespace LCC
namespace Ctypes

/-! ## Syntax of types -/

inductive signedness : Type where
  | Signed
  | Unsigned
  deriving DecidableEq, Repr

inductive intsize : Type where
  | I8
  | I16
  | I32
  | IBool
  deriving DecidableEq, Repr

inductive floatsize : Type where
  | F32
  | F64
  deriving DecidableEq, Repr

open signedness intsize floatsize

structure attr : Type where
  attr_volatile : Bool
  attr_alignas : Option Nat
  deriving DecidableEq, Repr

def noattr : attr :=
  { attr_volatile := false, attr_alignas := none }

inductive type : Type where
  | Tvoid
  | Tint (sz : intsize) (sg : signedness) (a : attr)
  | Tlong (sg : signedness) (a : attr)
  | Tfloat (sz : floatsize) (a : attr)
  | Tpointer (elt : type) (a : attr)
  | Tarray (elt : type) (size : Int) (a : attr)
  | Tfunction (args : List type) (res : type) (cc : CallingConvention)
  | Tstruct (id : Ident) (a : attr)
  | Tunion (id : Ident) (a : attr)

open type

mutual
  private def typeDecEq : (x y : type) → Decidable (x = y)
    | Tvoid, Tvoid => isTrue rfl
    | Tint sz₁ sg₁ a₁, Tint sz₂ sg₂ a₂ =>
        if hsz : sz₁ = sz₂ then
          if hsg : sg₁ = sg₂ then
            if ha : a₁ = a₂ then
              isTrue (by subst sz₂; subst sg₂; subst a₂; rfl)
            else isFalse (by intro h; injection h with _ _ h'; exact ha h')
          else isFalse (by intro h; injection h with _ h' _; exact hsg h')
        else isFalse (by intro h; injection h with h' _ _; exact hsz h')
    | Tlong sg₁ a₁, Tlong sg₂ a₂ =>
        if hsg : sg₁ = sg₂ then
          if ha : a₁ = a₂ then
            isTrue (by subst sg₂; subst a₂; rfl)
          else isFalse (by intro h; injection h with _ h'; exact ha h')
        else isFalse (by intro h; injection h with h' _; exact hsg h')
    | Tfloat sz₁ a₁, Tfloat sz₂ a₂ =>
        if hsz : sz₁ = sz₂ then
          if ha : a₁ = a₂ then
            isTrue (by subst sz₂; subst a₂; rfl)
          else isFalse (by intro h; injection h with _ h'; exact ha h')
        else isFalse (by intro h; injection h with h' _; exact hsz h')
    | Tpointer t₁ a₁, Tpointer t₂ a₂ =>
        match typeDecEq t₁ t₂ with
        | isTrue ht =>
            if ha : a₁ = a₂ then
              isTrue (by subst t₂; subst a₂; rfl)
            else isFalse (by intro h; injection h with _ h'; exact ha h')
        | isFalse ht => isFalse (by intro h; injection h with h' _; exact ht h')
    | Tarray t₁ n₁ a₁, Tarray t₂ n₂ a₂ =>
        match typeDecEq t₁ t₂ with
        | isTrue ht =>
            if hn : n₁ = n₂ then
              if ha : a₁ = a₂ then
                isTrue (by subst t₂; subst n₂; subst a₂; rfl)
              else isFalse (by intro h; injection h with _ _ h'; exact ha h')
            else isFalse (by intro h; injection h with _ h' _; exact hn h')
        | isFalse ht => isFalse (by intro h; injection h with h' _ _; exact ht h')
    | Tfunction args₁ res₁ cc₁, Tfunction args₂ res₂ cc₂ =>
        match typeListDecEq args₁ args₂ with
        | isTrue hargs =>
            match typeDecEq res₁ res₂ with
            | isTrue hres =>
                if hcc : cc₁ = cc₂ then
                  isTrue (by subst args₂; subst res₂; subst cc₂; rfl)
                else isFalse (by intro h; injection h with _ _ h'; exact hcc h')
            | isFalse hres =>
                isFalse (by intro h; injection h with _ h' _; exact hres h')
        | isFalse hargs =>
            isFalse (by intro h; injection h with h' _ _; exact hargs h')
    | Tstruct id₁ a₁, Tstruct id₂ a₂
    | Tunion id₁ a₁, Tunion id₂ a₂ =>
        if hid : id₁ = id₂ then
          if ha : a₁ = a₂ then
            isTrue (by subst id₂; subst a₂; rfl)
          else isFalse (by intro h; injection h with _ h'; exact ha h')
        else isFalse (by intro h; injection h with h' _; exact hid h')
    | Tvoid, Tint .. | Tvoid, Tlong .. | Tvoid, Tfloat ..
    | Tvoid, Tpointer .. | Tvoid, Tarray .. | Tvoid, Tfunction ..
    | Tvoid, Tstruct .. | Tvoid, Tunion ..
    | Tint .., Tvoid | Tint .., Tlong .. | Tint .., Tfloat ..
    | Tint .., Tpointer .. | Tint .., Tarray .. | Tint .., Tfunction ..
    | Tint .., Tstruct .. | Tint .., Tunion ..
    | Tlong .., Tvoid | Tlong .., Tint .. | Tlong .., Tfloat ..
    | Tlong .., Tpointer .. | Tlong .., Tarray .. | Tlong .., Tfunction ..
    | Tlong .., Tstruct .. | Tlong .., Tunion ..
    | Tfloat .., Tvoid | Tfloat .., Tint .. | Tfloat .., Tlong ..
    | Tfloat .., Tpointer .. | Tfloat .., Tarray .. | Tfloat .., Tfunction ..
    | Tfloat .., Tstruct .. | Tfloat .., Tunion ..
    | Tpointer .., Tvoid | Tpointer .., Tint .. | Tpointer .., Tlong ..
    | Tpointer .., Tfloat .. | Tpointer .., Tarray .. | Tpointer .., Tfunction ..
    | Tpointer .., Tstruct .. | Tpointer .., Tunion ..
    | Tarray .., Tvoid | Tarray .., Tint .. | Tarray .., Tlong ..
    | Tarray .., Tfloat .. | Tarray .., Tpointer .. | Tarray .., Tfunction ..
    | Tarray .., Tstruct .. | Tarray .., Tunion ..
    | Tfunction .., Tvoid | Tfunction .., Tint .. | Tfunction .., Tlong ..
    | Tfunction .., Tfloat .. | Tfunction .., Tpointer .. | Tfunction .., Tarray ..
    | Tfunction .., Tstruct .. | Tfunction .., Tunion ..
    | Tstruct .., Tvoid | Tstruct .., Tint .. | Tstruct .., Tlong ..
    | Tstruct .., Tfloat .. | Tstruct .., Tpointer .. | Tstruct .., Tarray ..
    | Tstruct .., Tfunction .. | Tstruct .., Tunion ..
    | Tunion .., Tvoid | Tunion .., Tint .. | Tunion .., Tlong ..
    | Tunion .., Tfloat .. | Tunion .., Tpointer .. | Tunion .., Tarray ..
    | Tunion .., Tfunction .. | Tunion .., Tstruct .. =>
        isFalse (by intro h; contradiction)
  termination_by x y => sizeOf x + sizeOf y
  decreasing_by all_goals simp_wf <;> omega

  private def typeListDecEq : (xs ys : List type) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | x :: xs, y :: ys =>
        match typeDecEq x y with
        | isTrue hxy =>
            match typeListDecEq xs ys with
            | isTrue htl => isTrue (by subst y; subst ys; rfl)
            | isFalse htl =>
                isFalse (by intro h; injection h with _ h'; exact htl h')
        | isFalse hxy =>
            isFalse (by intro h; injection h with h' _; exact hxy h')
    | [], _ :: _ | _ :: _, [] => isFalse (by intro h; contradiction)
  termination_by xs ys => sizeOf xs + sizeOf ys
  decreasing_by all_goals simp_wf <;> omega
end

instance : DecidableEq type := typeDecEq

abbrev intsize_eq : DecidableEq intsize := inferInstance
abbrev signedness_eq : DecidableEq signedness := inferInstance
abbrev floatsize_eq : DecidableEq floatsize := inferInstance
abbrev attr_eq : DecidableEq attr := inferInstance
abbrev type_eq : DecidableEq type := inferInstance
abbrev typelist_eq : DecidableEq (List type) := inferInstance

def attr_of_type : type → attr
  | Tvoid => noattr
  | Tint _ _ a | Tlong _ a | Tfloat _ a | Tpointer _ a | Tarray _ _ a
  | Tstruct _ a | Tunion _ a => a
  | Tfunction _ _ _ => noattr

def change_attributes (f : attr → attr) : type → type
  | Tvoid => Tvoid
  | Tint sz sg a => Tint sz sg (f a)
  | Tlong sg a => Tlong sg (f a)
  | Tfloat sz a => Tfloat sz (f a)
  | Tpointer elt a => Tpointer elt (f a)
  | Tarray elt sz a => Tarray elt sz (f a)
  | Tfunction args res cc => Tfunction args res cc
  | Tstruct id a => Tstruct id (f a)
  | Tunion id a => Tunion id (f a)

def remove_attributes (ty : type) : type :=
  change_attributes (fun _ => noattr) ty

def attr_union (a₁ a₂ : attr) : attr :=
  { attr_volatile := a₁.attr_volatile || a₂.attr_volatile
    attr_alignas :=
      match a₁.attr_alignas, a₂.attr_alignas with
      | none, al | al, none => al
      | some n₁, some n₂ => some (max n₁ n₂) }

def merge_attributes (ty : type) (a : attr) : type :=
  change_attributes (attr_union a) ty

def bitsize_intsize : intsize → Int
  | I8 => 8
  | I16 => 16
  | I32 => 32
  | IBool => 1

inductive struct_or_union : Type where
  | Struct
  | Union
  deriving DecidableEq, Repr

open struct_or_union

inductive member : Type where
  | Member_plain (id : Ident) (t : type)
  | Member_bitfield (id : Ident) (sz : intsize) (sg : signedness)
      (a : attr) (width : Int) (padding : Bool)
  deriving DecidableEq

open member

abbrev members := List member

inductive composite_definition : Type where
  | Composite (id : Ident) (su : struct_or_union) (m : members) (a : attr)
  deriving DecidableEq

open composite_definition

def name_member : member → Ident
  | Member_plain id _ | Member_bitfield id _ _ _ _ _ => id

def type_member : member → type
  | Member_plain _ t => t
  | Member_bitfield _ sz sg a width _ =>
      Tint sz (if width < bitsize_intsize sz then Signed else sg) a

def member_is_padding : member → Bool
  | Member_plain _ _ => false
  | Member_bitfield _ _ _ _ _ padding => padding

def name_composite_def : composite_definition → Ident
  | Composite id _ _ _ => id

abbrev composite_def_eq : DecidableEq composite_definition := inferInstance

structure composite : Type where
  co_su : struct_or_union
  co_members : members
  co_attr : attr
  co_sizeof : Int
  co_alignof : Int
  co_rank : Nat
  co_sizeof_pos : co_sizeof ≥ 0
  co_alignof_two_p : ∃ n : Nat, co_alignof = (2 : Int) ^ n
  co_sizeof_alignof : co_alignof ∣ co_sizeof

abbrev composite_env := PTree.t composite

inductive bitfield : Type where
  | Full
  | Bits (sz : intsize) (sg : signedness) (pos width : Int)
  deriving DecidableEq, Repr

open bitfield

/-! ## Operations over types -/

def type_int32s : type := Tint I32 Signed noattr
def type_bool : type := Tint IBool Signed noattr

def typeconv : type → type
  | Tint I8 _ _ | Tint I16 _ _ | Tint IBool _ _ => type_int32s
  | Tarray t _ _ => Tpointer t noattr
  | Tfunction args res cc => Tpointer (Tfunction args res cc) noattr
  | ty => remove_attributes ty

def default_argument_conversion : type → type
  | Tint I8 _ _ | Tint I16 _ _ | Tint IBool _ _ => type_int32s
  | Tfloat _ _ => Tfloat F64 noattr
  | Tarray t _ _ => Tpointer t noattr
  | Tfunction args res cc => Tpointer (Tfunction args res cc) noattr
  | ty => remove_attributes ty

def complete_type (env : composite_env) : type → Bool
  | Tvoid => false
  | Tint _ _ _ | Tlong _ _ | Tfloat _ _ | Tpointer _ _ => true
  | Tarray t _ _ => complete_type env t
  | Tfunction _ _ _ => false
  | Tstruct id _ | Tunion id _ => (PTree.get id env).isSome

def complete_or_function_type (env : composite_env) : type → Bool
  | Tfunction _ _ _ => true
  | t => complete_type env t

def align_attr (a : attr) (al : Int) : Int :=
  match a.attr_alignas with
  | some n => (2 : Int) ^ n
  | none => al

def alignof (env : composite_env) (t : type) : Int :=
  align_attr (attr_of_type t) <|
    match t with
    | Tvoid => 1
    | Tint I8 _ _ => 1
    | Tint I16 _ _ => 2
    | Tint I32 _ _ => 4
    | Tint IBool _ _ => 1
    | Tlong _ _ => Archi.align_int64
    | Tfloat F32 _ => 4
    | Tfloat F64 _ => Archi.align_float64
    | Tpointer _ _ => if Archi.ptr64 then 8 else 4
    | Tarray t' _ _ => alignof env t'
    | Tfunction _ _ _ => 1
    | Tstruct id _ | Tunion id _ =>
        match PTree.get id env with
        | some co => co.co_alignof
        | none => 1
termination_by t

private theorem two_pow_pos (n : Nat) : (0 : Int) < 2 ^ n := by
  exact Int.pow_pos (by decide)

theorem align_attr_two_p (al : Int) (a : attr)
    (h : ∃ n : Nat, al = (2 : Int) ^ n) :
    ∃ n : Nat, align_attr a al = (2 : Int) ^ n := by
  cases h with
  | intro n hn =>
      cases ha : a.attr_alignas with
      | none => exact ⟨n, by simp [align_attr, ha, hn]⟩
      | some k => exact ⟨k, by simp [align_attr, ha]⟩

theorem alignof_two_p (env : composite_env) (t : type) :
    ∃ n : Nat, alignof env t = (2 : Int) ^ n := by
  cases t with
  | Tvoid =>
      unfold alignof
      simp only [attr_of_type]
      exact align_attr_two_p 1 noattr ⟨0, rfl⟩
  | Tint sz sg a =>
      unfold alignof
      simp only [attr_of_type]
      apply align_attr_two_p
      cases sz <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
  | Tlong sg a =>
      unfold alignof
      simp only [attr_of_type]
      exact align_attr_two_p _ _ ⟨3, rfl⟩
  | Tfloat sz a =>
      unfold alignof
      simp only [attr_of_type]
      apply align_attr_two_p
      cases sz <;> first | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
  | Tpointer t a =>
      unfold alignof
      simp only [attr_of_type]
      exact align_attr_two_p _ _ ⟨3, rfl⟩
  | Tarray t n a =>
      unfold alignof
      simp only [attr_of_type]
      exact align_attr_two_p _ _ (alignof_two_p env t)
  | Tfunction args res cc =>
      unfold alignof
      simp only [attr_of_type]
      exact align_attr_two_p 1 noattr ⟨0, rfl⟩
  | Tstruct id a =>
      unfold alignof
      simp only [attr_of_type]
      apply align_attr_two_p
      cases hget : PTree.get id env with
      | none => exact ⟨0, rfl⟩
      | some co => exact co.co_alignof_two_p
  | Tunion id a =>
      unfold alignof
      simp only [attr_of_type]
      apply align_attr_two_p
      cases hget : PTree.get id env with
      | none => exact ⟨0, rfl⟩
      | some co => exact co.co_alignof_two_p

theorem alignof_pos (env : composite_env) (t : type) : alignof env t > 0 := by
  obtain ⟨n, hn⟩ := alignof_two_p env t
  rw [hn]
  exact two_pow_pos n

def sizeof (env : composite_env) : type → Int
  | Tvoid => 1
  | Tint I8 _ _ => 1
  | Tint I16 _ _ => 2
  | Tint I32 _ _ => 4
  | Tint IBool _ _ => 1
  | Tlong _ _ => 8
  | Tfloat F32 _ => 4
  | Tfloat F64 _ => 8
  | Tpointer _ _ => if Archi.ptr64 then 8 else 4
  | Tarray t n _ => sizeof env t * max 0 n
  | Tfunction _ _ _ => 1
  | Tstruct id _ | Tunion id _ =>
      match PTree.get id env with
      | some co => co.co_sizeof
      | none => 0

theorem sizeof_pos (env : composite_env) (t : type) : sizeof env t ≥ 0 := by
  cases t with
  | Tvoid => simp [sizeof]
  | Tint sz sg a => cases sz <;> simp [sizeof]
  | Tlong => simp [sizeof]
  | Tfloat sz a => cases sz <;> simp [sizeof]
  | Tpointer => simp [sizeof, Archi.ptr64]
  | Tarray t n a =>
      simp only [sizeof]
      exact Int.mul_nonneg (sizeof_pos env t) (Int.le_max_left 0 n)
  | Tfunction => simp [sizeof]
  | Tstruct id a | Tunion id a =>
      simp only [sizeof]
      cases PTree.get id env with
      | none => simp
      | some co => exact co.co_sizeof_pos
termination_by t

def naturally_aligned : type → Prop
  | Tarray t _ a => a.attr_alignas = none ∧ naturally_aligned t
  | t => (attr_of_type t).attr_alignas = none ∧ True

theorem sizeof_alignof_compat (env : composite_env) (t : type)
    (h : naturally_aligned t) : alignof env t ∣ sizeof env t := by
  cases t with
  | Tvoid =>
      simp only [alignof, attr_of_type, noattr, align_attr, sizeof]
      exact Int.one_dvd 1
  | Tint sz sg a =>
      rcases h with ⟨ha, _⟩
      cases sz <;> simp [alignof, align_attr, sizeof, ha]
  | Tlong sg a =>
      rcases h with ⟨ha, _⟩
      simp [alignof, align_attr, sizeof, ha, Archi.align_int64]
  | Tfloat sz a =>
      rcases h with ⟨ha, _⟩
      cases sz <;> simp [alignof, align_attr, sizeof, ha, Archi.align_float64]
  | Tpointer t a =>
      rcases h with ⟨ha, _⟩
      simp [alignof, align_attr, sizeof, ha, Archi.ptr64]
  | Tarray t n a =>
      rcases h with ⟨ha, ht⟩
      simp only [alignof, attr_of_type, align_attr, ha, sizeof]
      obtain ⟨k, hk⟩ := sizeof_alignof_compat env t ht
      refine ⟨k * max 0 n, ?_⟩
      rw [hk]
      rw [Int.mul_assoc]
  | Tfunction args res cc =>
      simp only [alignof, attr_of_type, noattr, align_attr, sizeof]
      exact Int.one_dvd 1
  | Tstruct id a =>
      rcases h with ⟨ha, _⟩
      change a.attr_alignas = none at ha
      unfold alignof
      simp only [attr_of_type, sizeof]
      simp only [align_attr, ha]
      cases PTree.get id env with
      | none => simp
      | some co => exact co.co_sizeof_alignof
  | Tunion id a =>
      rcases h with ⟨ha, _⟩
      change a.attr_alignas = none at ha
      unfold alignof
      simp only [attr_of_type, sizeof]
      simp only [align_attr, ha]
      cases PTree.get id env with
      | none => simp
      | some co => exact co.co_sizeof_alignof

/-! ## Layout of struct fields -/

def bitalignof (env : composite_env) (t : type) : Int := alignof env t * 8
def bitsizeof (env : composite_env) (t : type) : Int := sizeof env t * 8

def bitalignof_intsize : intsize → Int
  | I8 | IBool => 8
  | I16 => 16
  | I32 => 32

def next_field (env : composite_env) (pos : Int) : member → Int
  | Member_plain _ t => align pos (bitalignof env t) + bitsizeof env t
  | Member_bitfield _ sz _ _ width _ =>
      let s := bitalignof_intsize sz
      if width ≤ 0 then align pos s
      else
        let curr := floor pos s
        let next := curr + s
        if pos + width ≤ next then pos + width else next + width

def layout_field (env : composite_env) (pos : Int) : member → Res (Int × bitfield)
  | Member_plain _ t => .ok (align pos (bitalignof env t) / 8, Full)
  | Member_bitfield _ sz sg _ width _ =>
      if width ≤ 0 then .error (msg "accessing zero-width bitfield")
      else if bitsize_intsize sz < width then .error (msg "bitfield too wide")
      else
        let s := bitalignof_intsize sz
        let start := floor pos s
        let next := start + s
        if pos + width ≤ next then
          .ok (start / 8, Bits sz sg (pos - start) width)
        else
          .ok (next / 8, Bits sz sg 0 width)

theorem bitalignof_intsize_pos (sz : intsize) : bitalignof_intsize sz > 0 := by
  cases sz <;> decide

theorem next_field_incr (env : composite_env) (pos : Int) (m : member) :
    pos ≤ next_field env pos m := by
  cases m with
  | Member_plain id t =>
      have hal : 0 < bitalignof env t := by
        unfold bitalignof
        have := alignof_pos env t
        omega
      have ha := align_le pos (bitalignof env t) hal
      have hs : 0 ≤ bitsizeof env t := by
        unfold bitsizeof
        have := sizeof_pos env t
        omega
      simp only [next_field]
      omega
  | Member_bitfield id sz sg a width padding =>
      simp only [next_field]
      split
      · exact align_le pos _ (bitalignof_intsize_pos sz)
      · rename_i hw
        have hi := floor_interval pos (bitalignof_intsize sz)
          (bitalignof_intsize_pos sz)
        split <;> omega

def layout_start (p : Int) : bitfield → Int
  | Full => p * 8
  | Bits _ _ pos _ => p * 8 + pos

def layout_width (env : composite_env) (t : type) : bitfield → Int
  | Full => bitsizeof env t
  | Bits _ _ _ width => width

def layout_alignment (env : composite_env) (t : type) : bitfield → Int
  | Full => alignof env t
  | Bits sz _ _ _ => bitalignof_intsize sz / 8

/-! ## Size and alignment of composites -/

def alignof_composite (env : composite_env) : members → Int
  | [] => 1
  | m :: ms =>
      if member_is_padding m then alignof_composite env ms
      else max (alignof env (type_member m)) (alignof_composite env ms)

def bitsizeof_struct (env : composite_env) (cur : Int) : members → Int
  | [] => cur
  | m :: ms => bitsizeof_struct env (next_field env cur m) ms

def bytes_of_bits (n : Int) : Int := (n + 7) / 8

def sizeof_struct (env : composite_env) (m : members) : Int :=
  bytes_of_bits (bitsizeof_struct env 0 m)

def sizeof_union (env : composite_env) : members → Int
  | [] => 0
  | m :: ms => max (sizeof env (type_member m)) (sizeof_union env ms)

theorem alignof_composite_two_p (env : composite_env) (m : members) :
    ∃ n : Nat, alignof_composite env m = (2 : Int) ^ n := by
  induction m with
  | nil => exact ⟨0, rfl⟩
  | cons hd tl ih =>
      simp only [alignof_composite]
      split
      · exact ih
      · obtain ⟨n₁, hn₁⟩ := alignof_two_p env (type_member hd)
        obtain ⟨n₂, hn₂⟩ := ih
        by_cases hle : (2 : Int) ^ n₁ ≤ 2 ^ n₂
        · refine ⟨n₂, ?_⟩
          rw [hn₁, hn₂, Int.max_eq_right hle]
        · refine ⟨n₁, ?_⟩
          have hge : (2 : Int) ^ n₂ ≤ 2 ^ n₁ := by omega
          rw [hn₁, hn₂, Int.max_eq_left hge]

theorem alignof_composite_pos (env : composite_env) (m : members) (a : attr) :
    align_attr a (alignof_composite env m) > 0 := by
  apply two_pow_pos_of_eq
  exact align_attr_two_p _ _ (alignof_composite_two_p env m)
where
  two_pow_pos_of_eq {x : Int} (h : ∃ n : Nat, x = (2 : Int) ^ n) : x > 0 := by
    obtain ⟨n, rfl⟩ := h
    exact two_pow_pos n

theorem bitsizeof_struct_incr (env : composite_env) (m : members) (cur : Int) :
    cur ≤ bitsizeof_struct env cur m := by
  induction m generalizing cur with
  | nil => exact Int.le_refl cur
  | cons hd tl ih =>
      simp only [bitsizeof_struct]
      exact Int.le_trans (next_field_incr env cur hd) (ih _)

theorem sizeof_union_pos (env : composite_env) (m : members) :
    0 ≤ sizeof_union env m := by
  induction m with
  | nil => simp [sizeof_union]
  | cons hd tl ih =>
      simp only [sizeof_union]
      exact Int.le_trans (sizeof_pos env (type_member hd)) (Int.le_max_left _ _)

private theorem div_mul_eight_of_dvd {x : Int} (h : (8 : Int) ∣ x) :
    x / 8 * 8 = x := by
  obtain ⟨k, rfl⟩ := h
  rw [Int.mul_ediv_cancel_left _ (by decide : (8 : Int) ≠ 0)]
  omega

theorem layout_field_range (env : composite_env) (pos : Int) (m : member)
    (ofs : Int) (bf : bitfield)
    (h : layout_field env pos m = .ok (ofs, bf)) :
    pos ≤ layout_start ofs bf ∧
      layout_start ofs bf + layout_width env (type_member m) bf ≤
        next_field env pos m := by
  cases m with
  | Member_plain id t =>
      simp only [layout_field] at h
      cases h
      have hal : 0 < bitalignof env t := by
        unfold bitalignof
        have := alignof_pos env t
        omega
      have hpos := align_le pos (bitalignof env t) hal
      have hdivAl : (8 : Int) ∣ bitalignof env t := by
        refine ⟨alignof env t, ?_⟩
        simp [bitalignof, Int.mul_comm]
      have hdiv := Int.dvd_trans hdivAl
        (align_divides pos (bitalignof env t) hal)
      have heq := div_mul_eight_of_dvd hdiv
      simp only [layout_start, layout_width, next_field, type_member]
      omega
  | Member_bitfield id sz sg a width padding =>
      simp only [layout_field] at h
      split at h
      · contradiction
      · rename_i hwidth
        split at h
        · contradiction
        · rename_i hsize
          have hs : 0 < bitalignof_intsize sz := bitalignof_intsize_pos sz
          have hi := floor_interval pos (bitalignof_intsize sz) hs
          have hdivS : (8 : Int) ∣ bitalignof_intsize sz := by
            cases sz <;> first
              | exact ⟨1, by decide⟩
              | exact ⟨2, by decide⟩
              | exact ⟨4, by decide⟩
          have hdivP := Int.dvd_trans hdivS
            (floor_divides pos (bitalignof_intsize sz) hs)
          have hp := div_mul_eight_of_dvd hdivP
          have hdivNext : (8 : Int) ∣
              floor pos (bitalignof_intsize sz) + bitalignof_intsize sz :=
            Int.dvd_add hdivP hdivS
          have hn := div_mul_eight_of_dvd hdivNext
          split at h
          · cases h
            simp only [layout_start, layout_width, next_field]
            rw [if_neg (by omega : ¬ width ≤ 0)]
            rw [if_pos (by assumption)]
            omega
          · cases h
            simp only [layout_start, layout_width, next_field]
            rw [if_neg (by omega : ¬ width ≤ 0)]
            rw [if_neg (by assumption)]
            omega

theorem layout_field_alignment (env : composite_env) (pos : Int) (m : member)
    (ofs : Int) (bf : bitfield)
    (h : layout_field env pos m = .ok (ofs, bf)) :
    layout_alignment env (type_member m) bf ∣ ofs := by
  cases m with
  | Member_plain id t =>
      simp only [layout_field] at h
      cases h
      have hal : 0 < bitalignof env t := by
        unfold bitalignof
        have := alignof_pos env t
        omega
      obtain ⟨k, hk⟩ := align_divides pos (bitalignof env t) hal
      refine ⟨k, ?_⟩
      simp only [layout_alignment, type_member]
      unfold bitalignof
      unfold bitalignof at hk
      rw [hk]
      rw [show alignof env t * 8 * k = (alignof env t * k) * 8 by ac_rfl]
      rw [Int.mul_ediv_cancel _ (by decide : (8 : Int) ≠ 0)]
  | Member_bitfield id sz sg a width padding =>
      simp only [layout_field] at h
      split at h
      · contradiction
      · split at h
        · contradiction
        ·
          have hs : 0 < bitalignof_intsize sz := bitalignof_intsize_pos sz
          have hdivS : (8 : Int) ∣ bitalignof_intsize sz := by
            cases sz <;> first
              | exact ⟨1, by decide⟩
              | exact ⟨2, by decide⟩
              | exact ⟨4, by decide⟩
          have scale_dvd (n : Int) (hn : bitalignof_intsize sz ∣ n) :
              bitalignof_intsize sz / 8 ∣ n / 8 := by
            obtain ⟨k, rfl⟩ := hn
            obtain ⟨q, hq⟩ := hdivS
            rw [hq]
            refine ⟨k, ?_⟩
            rw [Int.mul_ediv_cancel_left _ (by decide : (8 : Int) ≠ 0)]
            rw [show 8 * q * k = 8 * (q * k) by ac_rfl]
            rw [Int.mul_ediv_cancel_left _ (by decide : (8 : Int) ≠ 0)]
          have hdivP := floor_divides pos (bitalignof_intsize sz) hs
          split at h
          · cases h
            simp only [layout_alignment]
            exact scale_dvd _ hdivP
          · cases h
            simp only [layout_alignment]
            exact scale_dvd _ (Int.dvd_add hdivP (Int.dvd_refl _))

/-! ## Field lookup and aggregate layout -/

def field_type (id : Ident) : members → Res type
  | [] => .error [.MSG "Unknown field ", .CTX id]
  | m :: ms =>
      if id = name_member m then .ok (type_member m) else field_type id ms

def field_offset_rec (env : composite_env) (id : Ident) :
    members → Int → Res (Int × bitfield)
  | [], _ => .error [.MSG "Unknown field ", .CTX id]
  | m :: ms, pos =>
      if id = name_member m then layout_field env pos m
      else field_offset_rec env id ms (next_field env pos m)

def field_offset (env : composite_env) (id : Ident) (ms : members) :
    Res (Int × bitfield) :=
  field_offset_rec env id ms 0

def field_zero_or_padding : member → Bool
  | Member_plain _ _ => false
  | Member_bitfield _ _ _ _ width padding => decide (width ≤ 0) || padding

def layout_struct_rec (env : composite_env) :
    members → List (Ident × Int × bitfield) → Int →
      Res (List (Ident × Int × bitfield))
  | [], accu, _ => .ok accu
  | m :: ms, accu, pos =>
      if field_zero_or_padding m then
        layout_struct_rec env ms accu (next_field env pos m)
      else do
        let (p, b) ← layout_field env pos m
        layout_struct_rec env ms ((name_member m, p, b) :: accu)
          (next_field env pos m)

def layout_struct (env : composite_env) (ms : members) :
    Res (List (Ident × Int × bitfield)) :=
  layout_struct_rec env ms [] 0

theorem field_offset_rec_in_range (env : composite_env) (id : Ident)
    (ofs : Int) (bf : bitfield) (ty : type) (ms : members) (pos : Int)
    (hoff : field_offset_rec env id ms pos = .ok (ofs, bf))
    (hty : field_type id ms = .ok ty) :
    pos ≤ layout_start ofs bf ∧
      layout_start ofs bf + layout_width env ty bf ≤
        bitsizeof_struct env pos ms := by
  induction ms generalizing pos with
  | nil => simp [field_offset_rec] at hoff
  | cons m ms ih =>
      simp only [field_offset_rec, field_type] at hoff hty
      by_cases heq : id = name_member m
      · simp only [if_pos heq] at hoff hty
        cases hty
        have hr := layout_field_range env pos m ofs bf hoff
        have hi := bitsizeof_struct_incr env ms (next_field env pos m)
        simp only [bitsizeof_struct]
        omega
      · simp only [if_neg heq] at hoff hty
        have hr := ih (next_field env pos m) hoff hty
        have hi := next_field_incr env pos m
        simp only [bitsizeof_struct]
        omega

theorem field_offset_in_range_gen (env : composite_env) (ms : members)
    (id : Ident) (ofs : Int) (bf : bitfield) (ty : type)
    (hoff : field_offset env id ms = .ok (ofs, bf))
    (hty : field_type id ms = .ok ty) :
    0 ≤ layout_start ofs bf ∧
      layout_start ofs bf + layout_width env ty bf ≤
        bitsizeof_struct env 0 ms := by
  exact field_offset_rec_in_range env id ofs bf ty ms 0 hoff hty

private theorem le_bytes_of_bits {x y : Int} (h : x * 8 ≤ y) :
    x ≤ bytes_of_bits y := by
  unfold bytes_of_bits
  have hdecomp := Int.emod_add_mul_ediv (y + 7) 8
  have hnonneg := Int.emod_nonneg (y + 7) (by decide : (8 : Int) ≠ 0)
  have hlt := Int.emod_lt_of_pos (y + 7) (by decide : (0 : Int) < 8)
  omega

theorem field_offset_in_range (env : composite_env) (ms : members)
    (id : Ident) (ofs : Int) (ty : type)
    (hoff : field_offset env id ms = .ok (ofs, Full))
    (hty : field_type id ms = .ok ty) :
    0 ≤ ofs ∧ ofs + sizeof env ty ≤ sizeof_struct env ms := by
  have hr := field_offset_in_range_gen env ms id ofs Full ty hoff hty
  simp only [layout_start, layout_width, bitsizeof] at hr
  constructor
  · omega
  · unfold sizeof_struct
    apply le_bytes_of_bits
    omega

theorem field_offset_no_overlap (env : composite_env)
    (id₁ : Ident) (ofs₁ : Int) (bf₁ : bitfield) (ty₁ : type)
    (id₂ : Ident) (ofs₂ : Int) (bf₂ : bitfield) (ty₂ : type)
    (fld : members)
    (hoff₁ : field_offset env id₁ fld = .ok (ofs₁, bf₁))
    (hty₁ : field_type id₁ fld = .ok ty₁)
    (hoff₂ : field_offset env id₂ fld = .ok (ofs₂, bf₂))
    (hty₂ : field_type id₂ fld = .ok ty₂)
    (hne : id₁ ≠ id₂) :
    layout_start ofs₁ bf₁ + layout_width env ty₁ bf₁ ≤
        layout_start ofs₂ bf₂ ∨
      layout_start ofs₂ bf₂ + layout_width env ty₂ bf₂ ≤
        layout_start ofs₁ bf₁ := by
  unfold field_offset at hoff₁ hoff₂
  generalize hpos : (0 : Int) = pos at hoff₁ hoff₂
  clear hpos
  induction fld generalizing pos with
  | nil => simp [field_offset_rec] at hoff₁
  | cons m fld ih =>
      simp only [field_offset_rec, field_type] at hoff₁ hoff₂ hty₁ hty₂
      by_cases heq₁ : id₁ = name_member m
      · by_cases heq₂ : id₂ = name_member m
        · exact False.elim (hne (heq₁.trans heq₂.symm))
        · simp only [if_pos heq₁, if_neg heq₂] at hoff₁ hoff₂ hty₁ hty₂
          cases hty₁
          have hfirst := layout_field_range env pos m ofs₁ bf₁ hoff₁
          have hsecond := field_offset_rec_in_range env id₂ ofs₂ bf₂ ty₂
            fld (next_field env pos m) hoff₂ hty₂
          exact Or.inl (by omega)
      · by_cases heq₂ : id₂ = name_member m
        · simp only [if_neg heq₁, if_pos heq₂] at hoff₁ hoff₂ hty₁ hty₂
          cases hty₂
          have hfirst := field_offset_rec_in_range env id₁ ofs₁ bf₁ ty₁
            fld (next_field env pos m) hoff₁ hty₁
          have hsecond := layout_field_range env pos m ofs₂ bf₂ hoff₂
          exact Or.inr (by omega)
        · simp only [if_neg heq₁, if_neg heq₂] at hoff₁ hoff₂ hty₁ hty₂
          exact ih hty₁ hty₂ (next_field env pos m) hoff₁ hoff₂

theorem field_offset_prefix (env : composite_env) (id : Ident) (ofs : Int)
    (bf : bitfield) (fld₂ fld₁ : members)
    (h : field_offset env id fld₁ = .ok (ofs, bf)) :
    field_offset env id (fld₁ ++ fld₂) = .ok (ofs, bf) := by
  unfold field_offset at h ⊢
  generalize hpos : (0 : Int) = pos at h ⊢
  clear hpos
  induction fld₁ generalizing pos with
  | nil => simp [field_offset_rec] at h
  | cons m fld₁ ih =>
      simp only [List.cons_append, field_offset_rec] at h ⊢
      by_cases heq : id = name_member m
      · simpa [heq] using h
      · simp only [if_neg heq] at h ⊢
        exact ih (next_field env pos m) h

theorem field_offset_aligned_gen (env : composite_env) (id : Ident)
    (fld : members) (ofs : Int) (bf : bitfield) (ty : type)
    (hoff : field_offset env id fld = .ok (ofs, bf))
    (hty : field_type id fld = .ok ty) :
    layout_alignment env ty bf ∣ ofs := by
  unfold field_offset at hoff
  generalize hpos : (0 : Int) = pos at hoff
  clear hpos
  induction fld generalizing pos with
  | nil => simp [field_offset_rec] at hoff
  | cons m fld ih =>
      simp only [field_offset_rec, field_type] at hoff hty
      by_cases heq : id = name_member m
      · simp only [if_pos heq] at hoff hty
        cases hty
        exact layout_field_alignment env pos m ofs bf hoff
      · simp only [if_neg heq] at hoff hty
        exact ih hty (next_field env pos m) hoff

theorem field_offset_aligned (env : composite_env) (id : Ident)
    (fld : members) (ofs : Int) (ty : type)
    (hoff : field_offset env id fld = .ok (ofs, Full))
    (hty : field_type id fld = .ok ty) : alignof env ty ∣ ofs := by
  exact field_offset_aligned_gen env id fld ofs Full ty hoff hty

def union_field_offset (env : composite_env) (id : Ident) :
    members → Res (Int × bitfield)
  | [] => .error [.MSG "Unknown field ", .CTX id]
  | m :: ms =>
      if id = name_member m then layout_field env 0 m
      else union_field_offset env id ms

theorem union_field_offset_in_range_gen (env : composite_env) (id : Ident)
    (ofs : Int) (bf : bitfield) (ty : type) (ms : members)
    (hoff : union_field_offset env id ms = .ok (ofs, bf))
    (hty : field_type id ms = .ok ty) :
    ofs = 0 ∧ 0 ≤ layout_start ofs bf ∧
      layout_start ofs bf + layout_width env ty bf ≤ sizeof_union env ms * 8 := by
  induction ms with
  | nil => simp [union_field_offset] at hoff
  | cons m ms ih =>
      simp only [union_field_offset, field_type] at hoff hty
      by_cases heq : id = name_member m
      · simp only [if_pos heq] at hoff hty
        cases hty
        cases m with
        | Member_plain mid t =>
            have hal : 0 < bitalignof env t := by
              unfold bitalignof
              have := alignof_pos env t
              omega
            have hz : align 0 (bitalignof env t) = 0 :=
              align_same 0 _ hal (Int.dvd_zero _)
            simp only [layout_field, hz] at hoff
            cases hoff
            simp only [Int.zero_ediv, layout_start, layout_width, type_member,
              bitsizeof, sizeof_union]
            have hsz := sizeof_pos env t
            have hmax := Int.le_max_left (sizeof env t) (sizeof_union env ms)
            refine ⟨trivial, by omega, ?_⟩
            simpa using
              Int.mul_le_mul_of_nonneg_right hmax (by decide : (0 : Int) ≤ 8)
        | Member_bitfield mid sz sg a width padding =>
            simp only [layout_field] at hoff
            split at hoff
            · contradiction
            · rename_i hwidth
              split at hoff
              · contradiction
              · rename_i hsize
                have hs : 0 < bitalignof_intsize sz := bitalignof_intsize_pos sz
                have hfloor : floor 0 (bitalignof_intsize sz) = 0 := by
                  unfold floor
                  simp
                have hfit : width ≤ bitalignof_intsize sz := by
                  cases sz <;> simp [bitsize_intsize, bitalignof_intsize] at hsize ⊢ <;>
                    omega
                simp only [hfloor, Int.zero_add] at hoff
                rw [if_pos hfit] at hoff
                cases hoff
                simp only [Int.zero_ediv, layout_start, Int.zero_mul, Int.zero_add,
                  layout_width, type_member, sizeof_union]
                have hmember : width ≤ sizeof env
                    (type_member (Member_bitfield mid sz sg a width padding)) * 8 := by
                  cases sz <;> simp [type_member, sizeof, bitsize_intsize] at hsize ⊢ <;>
                    omega
                have hmax := Int.le_max_left
                  (sizeof env (type_member (Member_bitfield mid sz sg a width padding)))
                  (sizeof_union env ms)
                refine ⟨trivial, by omega, ?_⟩
                exact Int.le_trans (by simpa using hmember)
                  (Int.mul_le_mul_of_nonneg_right hmax
                    (by decide : (0 : Int) ≤ 8))
      · simp only [if_neg heq] at hoff hty
        obtain ⟨rfl, hstart, hend⟩ := ih hoff hty
        have hmax := Int.le_max_right (sizeof env (type_member m)) (sizeof_union env ms)
        refine ⟨rfl, hstart, ?_⟩
        exact Int.le_trans hend
          (Int.mul_le_mul_of_nonneg_right hmax (by decide : (0 : Int) ≤ 8))

theorem union_field_offset_in_range (env : composite_env) (ms : members)
    (id : Ident) (ofs : Int) (ty : type)
    (hoff : union_field_offset env id ms = .ok (ofs, Full))
    (hty : field_type id ms = .ok ty) :
    ofs = 0 ∧ sizeof env ty ≤ sizeof_union env ms := by
  have h := union_field_offset_in_range_gen env id ofs Full ty ms hoff hty
  simp only [layout_start, layout_width, bitsizeof] at h
  constructor
  · exact h.1
  · omega

/-! ## Access modes -/

inductive mode : Type where
  | By_value (chunk : MemoryChunk)
  | By_reference
  | By_copy
  | By_nothing
  deriving DecidableEq, Repr

open mode MemoryChunk

def access_mode : type → mode
  | Tint I8 Signed _ => By_value .Mint8signed
  | Tint I8 Unsigned _ => By_value .Mint8unsigned
  | Tint I16 Signed _ => By_value .Mint16signed
  | Tint I16 Unsigned _ => By_value .Mint16unsigned
  | Tint I32 _ _ => By_value .Mint32
  | Tint IBool _ _ => By_value .Mbool
  | Tlong _ _ => By_value .Mint64
  | Tfloat F32 _ => By_value .Mfloat32
  | Tfloat F64 _ => By_value .Mfloat64
  | Tvoid => By_nothing
  | Tpointer _ _ => By_value Mptr
  | Tarray _ _ _ | Tfunction _ _ _ => By_reference
  | Tstruct _ _ | Tunion _ _ => By_copy

def type_is_volatile (ty : type) : Bool :=
  match access_mode ty with
  | By_value _ => (attr_of_type ty).attr_volatile
  | _ => false

/-! ## Alignment for block copies -/

def alignof_blockcopy (env : composite_env) : type → Int
  | Tvoid => 1
  | Tint I8 _ _ => 1
  | Tint I16 _ _ => 2
  | Tint I32 _ _ => 4
  | Tint IBool _ _ => 1
  | Tlong _ _ => Archi.align_int64
  | Tfloat F32 _ => 4
  | Tfloat F64 _ => Archi.align_float64
  | Tpointer _ _ => if Archi.ptr64 then 8 else 4
  | Tarray t _ _ => alignof_blockcopy env t
  | Tfunction _ _ _ => 1
  | Tstruct id _ | Tunion id _ =>
      match PTree.get id env with
      | some co => min 8 co.co_alignof
      | none => 1

private theorem min_eight_pow_cases (n : Nat) :
    min 8 ((2 : Int) ^ n) = 1 ∨ min 8 ((2 : Int) ^ n) = 2 ∨
      min 8 ((2 : Int) ^ n) = 4 ∨ min 8 ((2 : Int) ^ n) = 8 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
      cases n with
      | zero => exact Or.inr (Or.inl rfl)
      | succ n =>
          cases n with
          | zero => exact Or.inr (Or.inr (Or.inl rfl))
          | succ n =>
              apply Or.inr
              apply Or.inr
              apply Or.inr
              rw [Int.min_eq_left]
              simp only [Int.pow_succ]
              have hp := two_pow_pos n
              omega

theorem alignof_blockcopy_1248 (env : composite_env) (ty : type) :
    let a := alignof_blockcopy env ty
    a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8 := by
  cases ty with
  | Tvoid => exact Or.inl rfl
  | Tint sz sg a => cases sz <;> simp [alignof_blockcopy]
  | Tlong => simp [alignof_blockcopy, Archi.align_int64]
  | Tfloat sz a => cases sz <;> simp [alignof_blockcopy, Archi.align_float64]
  | Tpointer => simp [alignof_blockcopy, Archi.ptr64]
  | Tarray t n a => exact alignof_blockcopy_1248 env t
  | Tfunction => exact Or.inl rfl
  | Tstruct id a | Tunion id a =>
      simp only [alignof_blockcopy]
      cases hget : PTree.get id env with
      | none => exact Or.inl rfl
      | some co =>
          obtain ⟨n, hn⟩ := co.co_alignof_two_p
          change min 8 co.co_alignof = 1 ∨ min 8 co.co_alignof = 2 ∨
            min 8 co.co_alignof = 4 ∨ min 8 co.co_alignof = 8
          rw [hn]
          exact min_eight_pow_cases n
termination_by ty

theorem alignof_blockcopy_pos (env : composite_env) (ty : type) :
    alignof_blockcopy env ty > 0 := by
  rcases alignof_blockcopy_1248 env ty with h | h | h | h <;> omega

private theorem min_eight_pow_dvd (n : Nat) :
    min 8 ((2 : Int) ^ n) ∣ (2 : Int) ^ n := by
  cases n with
  | zero => exact Int.dvd_refl 1
  | succ n =>
      cases n with
      | zero => exact Int.dvd_refl 2
      | succ n =>
          cases n with
          | zero => exact Int.dvd_refl 4
          | succ n =>
              rw [Int.min_eq_left]
              · refine ⟨(2 : Int) ^ n, ?_⟩
                simp only [Int.pow_succ]
                have hp := two_pow_pos n
                omega
              · simp only [Int.pow_succ]
                have hp := two_pow_pos n
                omega

theorem sizeof_alignof_blockcopy_compat (env : composite_env) (ty : type) :
    alignof_blockcopy env ty ∣ sizeof env ty := by
  cases ty with
  | Tvoid => simp [alignof_blockcopy, sizeof]
  | Tint sz sg a => cases sz <;> simp [alignof_blockcopy, sizeof]
  | Tlong => simp [alignof_blockcopy, sizeof, Archi.align_int64]
  | Tfloat sz a => cases sz <;> simp [alignof_blockcopy, sizeof, Archi.align_float64]
  | Tpointer => simp [alignof_blockcopy, sizeof, Archi.ptr64]
  | Tarray t n a =>
      simp only [alignof_blockcopy, sizeof]
      obtain ⟨k, hk⟩ := sizeof_alignof_blockcopy_compat env t
      refine ⟨k * max 0 n, ?_⟩
      rw [hk, Int.mul_assoc]
  | Tfunction => simp [alignof_blockcopy, sizeof]
  | Tstruct id a | Tunion id a =>
      simp only [alignof_blockcopy, sizeof]
      cases hget : PTree.get id env with
      | none => simp
      | some co =>
          obtain ⟨n, hn⟩ := co.co_alignof_two_p
          exact Int.dvd_trans (by simpa [hn] using min_eight_pow_dvd n)
            co.co_sizeof_alignof
termination_by ty

theorem alignof_alignof_blockcopy_compat (env : composite_env) (ty : type)
    (h : naturally_aligned ty) :
    alignof_blockcopy env ty = min 8 (alignof env ty) := by
  cases ty with
  | Tvoid =>
      simp only [alignof_blockcopy, alignof, attr_of_type, noattr, align_attr]
      decide
  | Tint sz sg a =>
      rcases h with ⟨ha, _⟩
      change a.attr_alignas = none at ha
      unfold alignof
      simp only [attr_of_type, align_attr, ha]
      cases sz <;> rfl
  | Tlong sg a =>
      rcases h with ⟨ha, _⟩
      change a.attr_alignas = none at ha
      unfold alignof
      simp only [attr_of_type, align_attr, ha, Archi.align_int64]
      rfl
  | Tfloat sz a =>
      rcases h with ⟨ha, _⟩
      change a.attr_alignas = none at ha
      unfold alignof
      simp only [attr_of_type, align_attr, ha, Archi.align_float64]
      cases sz <;> rfl
  | Tpointer t a =>
      rcases h with ⟨ha, _⟩
      change a.attr_alignas = none at ha
      unfold alignof
      simp only [attr_of_type, align_attr, ha, Archi.ptr64]
      rfl
  | Tarray t n a =>
      rcases h with ⟨ha, ht⟩
      unfold alignof
      simp only [attr_of_type]
      change a.attr_alignas = none at ha
      simp only [align_attr, ha]
      exact alignof_alignof_blockcopy_compat env t ht
  | Tfunction args res cc =>
      simp only [alignof_blockcopy, alignof, attr_of_type, noattr, align_attr]
      decide
  | Tstruct id a | Tunion id a =>
      rcases h with ⟨ha, _⟩
      change a.attr_alignas = none at ha
      unfold alignof
      simp only [attr_of_type, align_attr, ha]
      simp only [alignof_blockcopy]
      cases PTree.get id env <;> rfl
termination_by ty

/-! ## Type ranks and backend signatures -/

def rank_type (ce : composite_env) : type → Nat
  | Tarray t _ _ => rank_type ce t + 1
  | Tstruct id _ | Tunion id _ =>
      match PTree.get id ce with
      | none => 0
      | some co => co.co_rank + 1
  | _ => 0

def rank_members (ce : composite_env) : members → Nat
  | [] => 0
  | Member_plain _ t :: ms => max (rank_type ce t) (rank_members ce ms)
  | Member_bitfield .. :: ms => rank_members ce ms

def type_of_params (params : List (Ident × type)) : List type :=
  params.map Prod.snd

def typ_of_type : type → Typ
  | Tvoid | Tint .. => .Tint
  | Tlong .. => .Tlong
  | Tfloat F32 _ => .Tsingle
  | Tfloat F64 _ => .Tfloat
  | Tpointer .. | Tarray .. | Tfunction .. | Tstruct .. | Tunion .. => Tptr

def argtype_of_type : type → Xtype
  | Tvoid => .Xvoid
  | Tint I32 _ _ => .Xint
  | Tint I8 Signed _ => .Xint8signed
  | Tint I8 Unsigned _ => .Xint8unsigned
  | Tint I16 Signed _ => .Xint16signed
  | Tint I16 Unsigned _ => .Xint16unsigned
  | Tint IBool _ _ => .Xbool
  | Tlong _ _ => .Xlong
  | Tfloat F32 _ => .Xsingle
  | Tfloat F64 _ => .Xfloat
  | Tpointer .. | Tarray .. | Tfunction .. | Tstruct .. | Tunion .. => .Xptr

def rettype_of_type : type → Xtype
  | Tvoid => .Xvoid
  | Tint I32 _ _ => .Xint
  | Tint I8 Signed _ => .Xint8signed
  | Tint I8 Unsigned _ => .Xint8unsigned
  | Tint I16 Signed _ => .Xint16signed
  | Tint I16 Unsigned _ => .Xint16unsigned
  | Tint IBool _ _ => .Xbool
  | Tlong _ _ => .Xlong
  | Tfloat F32 _ => .Xsingle
  | Tfloat F64 _ => .Xfloat
  | Tpointer _ _ => .Xptr
  | Tarray .. | Tfunction .. | Tstruct .. | Tunion .. => .Xvoid

def signature_of_type (args : List type) (res : type) (cc : CallingConvention) :
    Signature :=
  { sig_args := args.map argtype_of_type
    sig_res := rettype_of_type res
    sig_cc := cc }

def sizeof_composite (env : composite_env) : struct_or_union → members → Int
  | Struct, m => sizeof_struct env m
  | struct_or_union.Union, m => sizeof_union env m

theorem sizeof_composite_pos (env : composite_env) (su : struct_or_union)
    (m : members) : 0 ≤ sizeof_composite env su m := by
  cases su with
  | Struct =>
      change 0 ≤ sizeof_struct env m
      unfold sizeof_struct bytes_of_bits
      have hbits := bitsizeof_struct_incr env m 0
      have hdecomp := Int.emod_add_mul_ediv (bitsizeof_struct env 0 m + 7) 8
      have hnonneg := Int.emod_nonneg (bitsizeof_struct env 0 m + 7)
        (by decide : (8 : Int) ≠ 0)
      have hlt := Int.emod_lt_of_pos (bitsizeof_struct env 0 m + 7)
        (by decide : (0 : Int) < 8)
      omega
  | Union =>
      change 0 ≤ sizeof_union env m
      exact sizeof_union_pos env m

def complete_members (env : composite_env) : members → Bool
  | [] => true
  | m :: ms => complete_type env (type_member m) && complete_members env ms

theorem complete_member (env : composite_env) (m : member) (ms : members)
    (hmem : m ∈ ms) (hcomplete : complete_members env ms = true) :
    complete_type env (type_member m) = true := by
  induction ms with
  | nil => simp at hmem
  | cons hd tl ih =>
      simp only [complete_members, Bool.and_eq_true] at hcomplete
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact hcomplete.1
      · exact ih hmem hcomplete.2

/-! ## Construction of composite environments -/

def composite_of_def (env : composite_env) (id : Ident)
    (su : struct_or_union) (m : members) (a : attr) : Res composite :=
  match PTree.get id env with
  | some _ => .error [.MSG "Multiple definitions of struct or union ", .CTX id]
  | none =>
      if complete_members env m then
        let al := align_attr a (alignof_composite env m)
        .ok
          { co_su := su
            co_members := m
            co_attr := a
            co_sizeof := align (sizeof_composite env su m) al
            co_alignof := al
            co_rank := rank_members env m
            co_sizeof_pos := by
              exact Int.le_trans (sizeof_composite_pos env su m)
                (align_le _ al (alignof_composite_pos env m a))
            co_alignof_two_p :=
              align_attr_two_p _ _ (alignof_composite_two_p env m)
            co_sizeof_alignof :=
              align_divides _ al (alignof_composite_pos env m a) }
      else .error [.MSG "Incomplete struct or union ", .CTX id]

def add_composite_definitions (env : composite_env) :
    List composite_definition → Res composite_env
  | [] => .ok env
  | Composite id su m a :: defs => do
      let co ← composite_of_def env id su m a
      add_composite_definitions (PTree.set id co env) defs

def build_composite_env (defs : List composite_definition) : Res composite_env :=
  add_composite_definitions (PTree.empty composite) defs

private theorem composite_of_def_get_none {env : composite_env} {id : Ident}
    {su : struct_or_union} {m : members} {a : attr} {co : composite}
    (h : composite_of_def env id su m a = .ok co) :
    PTree.get id env = none := by
  unfold composite_of_def at h
  cases hget : PTree.get id env with
  | none => rfl
  | some old => simp [hget] at h

private theorem composite_of_def_complete {env : composite_env} {id : Ident}
    {su : struct_or_union} {m : members} {a : attr} {co : composite}
    (h : composite_of_def env id su m a = .ok co) :
    complete_members env m = true := by
  unfold composite_of_def at h
  cases hget : PTree.get id env with
  | some old => simp [hget] at h
  | none =>
      simp only [hget] at h
      split at h
      · assumption
      · contradiction

/-! ### Stability under extension -/

theorem alignof_stable (env env' : composite_env)
    (hext : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co) (t : type)
    (hcomplete : complete_type env t = true) :
    alignof env' t = alignof env t := by
  cases t with
  | Tvoid => simp [alignof]
  | Tint sz sg a => unfold alignof; cases sz <;> rfl
  | Tlong sg a => simp [alignof]
  | Tfloat sz a => unfold alignof; cases sz <;> rfl
  | Tpointer t a => simp [alignof]
  | Tfunction args res cc => simp [alignof]
  | Tarray t n a =>
      simp only [complete_type] at hcomplete
      unfold alignof
      simp only [attr_of_type]
      rw [alignof_stable env env' hext t hcomplete]
  | Tstruct id a =>
      simp only [complete_type] at hcomplete
      cases hget : PTree.get id env with
      | none => simp [hget] at hcomplete
      | some co =>
          have hget' := hext id co hget
          simp [alignof, attr_of_type, hget, hget']
  | Tunion id a =>
      simp only [complete_type] at hcomplete
      cases hget : PTree.get id env with
      | none => simp [hget] at hcomplete
      | some co =>
          have hget' := hext id co hget
          simp [alignof, attr_of_type, hget, hget']
termination_by t

theorem sizeof_stable (env env' : composite_env)
    (hext : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co) (t : type)
    (hcomplete : complete_type env t = true) :
    sizeof env' t = sizeof env t := by
  cases t with
  | Tvoid => simp [sizeof]
  | Tint sz sg a => cases sz <;> rfl
  | Tlong sg a => simp [sizeof]
  | Tfloat sz a => cases sz <;> rfl
  | Tpointer t a => simp [sizeof]
  | Tfunction args res cc => simp [sizeof]
  | Tarray t n a =>
      simp only [complete_type] at hcomplete
      simp only [sizeof]
      rw [sizeof_stable env env' hext t hcomplete]
  | Tstruct id a =>
      simp only [complete_type] at hcomplete
      cases hget : PTree.get id env with
      | none => simp [hget] at hcomplete
      | some co =>
          have hget' := hext id co hget
          simp [sizeof, hget, hget']
  | Tunion id a =>
      simp only [complete_type] at hcomplete
      cases hget : PTree.get id env with
      | none => simp [hget] at hcomplete
      | some co =>
          have hget' := hext id co hget
          simp [sizeof, hget, hget']
termination_by t

theorem complete_type_stable (env env' : composite_env)
    (hext : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co) (t : type)
    (hcomplete : complete_type env t = true) :
    complete_type env' t = true := by
  cases t with
  | Tvoid => simp [complete_type] at hcomplete
  | Tfunction args res cc => simp [complete_type] at hcomplete
  | Tint sz sg a => rfl
  | Tlong sg a => rfl
  | Tfloat sz a => rfl
  | Tpointer t a => rfl
  | Tarray t n a =>
      exact complete_type_stable env env' hext t hcomplete
  | Tstruct id a =>
      simp only [complete_type] at hcomplete ⊢
      cases hget : PTree.get id env with
      | none => simp [hget] at hcomplete
      | some co => simp [hext id co hget]
  | Tunion id a =>
      simp only [complete_type] at hcomplete ⊢
      cases hget : PTree.get id env with
      | none => simp [hget] at hcomplete
      | some co => simp [hext id co hget]
termination_by t

theorem rank_type_stable (env env' : composite_env)
    (hext : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co) (t : type)
    (hcomplete : complete_type env t = true) :
    rank_type env' t = rank_type env t := by
  cases t with
  | Tvoid => rfl
  | Tint sz sg a => rfl
  | Tlong sg a => rfl
  | Tfloat sz a => rfl
  | Tpointer t a => rfl
  | Tfunction args res cc => rfl
  | Tarray t n a =>
      simp only [complete_type] at hcomplete
      simp only [rank_type]
      rw [rank_type_stable env env' hext t hcomplete]
  | Tstruct id a =>
      simp only [complete_type] at hcomplete
      cases hget : PTree.get id env with
      | none => simp [hget] at hcomplete
      | some co => simp [rank_type, hget, hext id co hget]
  | Tunion id a =>
      simp only [complete_type] at hcomplete
      cases hget : PTree.get id env with
      | none => simp [hget] at hcomplete
      | some co => simp [rank_type, hget, hext id co hget]
termination_by t

theorem alignof_composite_stable (env env' : composite_env)
    (hext : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co) (ms : members)
    (hcomplete : complete_members env ms = true) :
    alignof_composite env' ms = alignof_composite env ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
      simp only [complete_members, Bool.and_eq_true] at hcomplete
      simp only [alignof_composite]
      split
      · exact ih hcomplete.2
      · rw [alignof_stable env env' hext _ hcomplete.1, ih hcomplete.2]

theorem next_field_stable (env env' : composite_env)
    (hext : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co) (pos : Int) (m : member)
    (hcomplete : complete_type env (type_member m) = true) :
    next_field env' pos m = next_field env pos m := by
  cases m with
  | Member_plain id t =>
      simp only [type_member] at hcomplete
      simp only [next_field, bitalignof, bitsizeof]
      rw [alignof_stable env env' hext t hcomplete,
        sizeof_stable env env' hext t hcomplete]
  | Member_bitfield => rfl

theorem bitsizeof_struct_stable (env env' : composite_env)
    (hext : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co) (ms : members) (pos : Int)
    (hcomplete : complete_members env ms = true) :
    bitsizeof_struct env' pos ms = bitsizeof_struct env pos ms := by
  induction ms generalizing pos with
  | nil => rfl
  | cons m ms ih =>
      simp only [complete_members, Bool.and_eq_true] at hcomplete
      simp only [bitsizeof_struct]
      rw [next_field_stable env env' hext pos m hcomplete.1]
      exact ih _ hcomplete.2

theorem sizeof_union_stable (env env' : composite_env)
    (hext : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co) (ms : members)
    (hcomplete : complete_members env ms = true) :
    sizeof_union env' ms = sizeof_union env ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
      simp only [complete_members, Bool.and_eq_true] at hcomplete
      simp only [sizeof_union]
      rw [sizeof_stable env env' hext _ hcomplete.1, ih hcomplete.2]

theorem sizeof_composite_stable (env env' : composite_env)
    (hext : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co) (su : struct_or_union) (ms : members)
    (hcomplete : complete_members env ms = true) :
    sizeof_composite env' su ms = sizeof_composite env su ms := by
  cases su with
  | Struct =>
      simp only [sizeof_composite, sizeof_struct]
      rw [bitsizeof_struct_stable env env' hext ms 0 hcomplete]
  | Union => exact sizeof_union_stable env env' hext ms hcomplete

theorem complete_members_stable (env env' : composite_env)
    (hext : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co) (ms : members)
    (hcomplete : complete_members env ms = true) :
    complete_members env' ms = true := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
      simp only [complete_members, Bool.and_eq_true] at hcomplete ⊢
      exact ⟨complete_type_stable env env' hext _ hcomplete.1,
        ih hcomplete.2⟩

theorem rank_members_stable (env env' : composite_env)
    (hext : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co) (ms : members)
    (hcomplete : complete_members env ms = true) :
    rank_members env' ms = rank_members env ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
      simp only [complete_members, Bool.and_eq_true] at hcomplete
      cases m with
      | Member_plain id t =>
          simp only [rank_members]
          rw [rank_type_stable env env' hext t hcomplete.1, ih hcomplete.2]
      | Member_bitfield =>
          simp only [rank_members]
          exact ih hcomplete.2

theorem layout_field_stable (env env' : composite_env)
    (hext : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co) (pos : Int) (m : member)
    (hcomplete : complete_type env (type_member m) = true) :
    layout_field env' pos m = layout_field env pos m := by
  cases m with
  | Member_plain id t =>
      simp only [type_member] at hcomplete
      simp only [layout_field, bitalignof]
      rw [alignof_stable env env' hext t hcomplete]
  | Member_bitfield => rfl

theorem field_offset_stable (env env' : composite_env)
    (hext : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co) (f : Ident) (ms : members)
    (hcomplete : complete_members env ms = true) :
    field_offset env' f ms = field_offset env f ms := by
  unfold field_offset
  generalize hpos : (0 : Int) = pos
  clear hpos
  induction ms generalizing pos with
  | nil => rfl
  | cons m ms ih =>
      simp only [complete_members, Bool.and_eq_true] at hcomplete
      simp only [field_offset_rec]
      by_cases heq : f = name_member m
      · simp only [if_pos heq]
        exact layout_field_stable env env' hext pos m hcomplete.1
      · simp only [if_neg heq]
        rw [next_field_stable env env' hext pos m hcomplete.1]
        exact ih hcomplete.2 _

theorem union_field_offset_stable (env env' : composite_env)
    (hext : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co) (f : Ident) (ms : members)
    (hcomplete : complete_members env ms = true) :
    union_field_offset env' f ms = union_field_offset env f ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
      simp only [complete_members, Bool.and_eq_true] at hcomplete
      simp only [union_field_offset]
      by_cases heq : f = name_member m
      · simp only [if_pos heq]
        exact layout_field_stable env env' hext 0 m hcomplete.1
      · simp only [if_neg heq]
        exact ih hcomplete.2

theorem add_composite_definitions_incr (id : Ident) (co : composite)
    (defs : List composite_definition) (env₁ env₂ : composite_env)
    (hadd : add_composite_definitions env₁ defs = .ok env₂)
    (hget : PTree.get id env₁ = some co) :
    PTree.get id env₂ = some co := by
  induction defs generalizing env₁ with
  | nil =>
      simp only [add_composite_definitions] at hadd
      cases hadd
      exact hget
  | cons d defs ih =>
      cases d with
      | Composite id' su m a =>
          simp only [add_composite_definitions] at hadd
          obtain ⟨co', hco', hrest⟩ := Res.bind_inversion hadd
          apply ih (PTree.set id' co' env₁) hrest
          rw [PTree.gso]
          · exact hget
          · intro heq
            subst id'
            have hnone := composite_of_def_get_none hco'
            rw [hget] at hnone
            contradiction

structure composite_consistent (env : composite_env) (co : composite) : Prop where
  co_consistent_complete : complete_members env co.co_members = true
  co_consistent_alignof :
    co.co_alignof = align_attr co.co_attr (alignof_composite env co.co_members)
  co_consistent_sizeof :
    co.co_sizeof = align (sizeof_composite env co.co_su co.co_members) co.co_alignof
  co_consistent_rank : co.co_rank = rank_members env co.co_members

def composite_env_consistent (env : composite_env) : Prop :=
  ∀ id co, PTree.get id env = some co → composite_consistent env co

theorem composite_consistent_stable (env env' : composite_env)
    (hext : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co) (co : composite)
    (h : composite_consistent env co) : composite_consistent env' co := by
  refine
    { co_consistent_complete :=
        complete_members_stable env env' hext co.co_members h.co_consistent_complete
      co_consistent_alignof := ?_
      co_consistent_sizeof := ?_
      co_consistent_rank := ?_ }
  · calc
      co.co_alignof = align_attr co.co_attr
          (alignof_composite env co.co_members) := h.co_consistent_alignof
      _ = align_attr co.co_attr (alignof_composite env' co.co_members) := by
        rw [alignof_composite_stable env env' hext co.co_members
          h.co_consistent_complete]
  · calc
      co.co_sizeof = align
          (sizeof_composite env co.co_su co.co_members) co.co_alignof :=
        h.co_consistent_sizeof
      _ = align (sizeof_composite env' co.co_su co.co_members) co.co_alignof := by
        rw [sizeof_composite_stable env env' hext co.co_su co.co_members
          h.co_consistent_complete]
  · calc
      co.co_rank = rank_members env co.co_members := h.co_consistent_rank
      _ = rank_members env' co.co_members := by
        rw [rank_members_stable env env' hext co.co_members
          h.co_consistent_complete]

theorem composite_of_def_consistent (env : composite_env) (id : Ident)
    (su : struct_or_union) (m : members) (a : attr) (co : composite)
    (h : composite_of_def env id su m a = .ok co) :
    composite_consistent env co := by
  unfold composite_of_def at h
  cases hget : PTree.get id env with
  | some old => simp [hget] at h
  | none =>
      simp only [hget] at h
      split at h
      · rename_i hcomplete
        cases h
        exact
          { co_consistent_complete := hcomplete
            co_consistent_alignof := rfl
            co_consistent_sizeof := rfl
            co_consistent_rank := rfl }
      · contradiction

private theorem composite_of_def_fields {env : composite_env} {id : Ident}
    {su : struct_or_union} {m : members} {a : attr} {co : composite}
    (h : composite_of_def env id su m a = .ok co) :
    co.co_su = su ∧ co.co_members = m ∧ co.co_attr = a := by
  unfold composite_of_def at h
  cases hget : PTree.get id env with
  | some old => simp [hget] at h
  | none =>
      simp only [hget] at h
      split at h
      · cases h
        exact ⟨rfl, rfl, rfl⟩
      · contradiction

private theorem add_composite_definitions_consistent
    (defs : List composite_definition) (env₀ env : composite_env)
    (hadd : add_composite_definitions env₀ defs = .ok env)
    (hcons : composite_env_consistent env₀) :
    composite_env_consistent env := by
  induction defs generalizing env₀ with
  | nil =>
      simp only [add_composite_definitions] at hadd
      cases hadd
      exact hcons
  | cons d defs ih =>
      cases d with
      | Composite id su m a =>
          simp only [add_composite_definitions] at hadd
          obtain ⟨co, hco, hrest⟩ := Res.bind_inversion hadd
          let env₁ := PTree.set id co env₀
          have hnone : PTree.get id env₀ = none := composite_of_def_get_none hco
          have hext : ∀ id' co', PTree.get id' env₀ = some co' →
              PTree.get id' env₁ = some co' := by
            intro id' co' hget
            unfold env₁
            rw [PTree.gso]
            · exact hget
            · intro heq
              subst id'
              rw [hnone] at hget
              contradiction
          apply ih (PTree.set id co env₀) hrest
          intro id' co' hget'
          by_cases heq : id' = id
          · subst id'
            rw [PTree.gss] at hget'
            cases hget'
            exact composite_consistent_stable env₀ env₁ hext co
              (composite_of_def_consistent env₀ id su m a co hco)
          · rw [PTree.gso id' id co env₀ heq] at hget'
            exact composite_consistent_stable env₀ env₁ hext co'
              (hcons id' co' hget')

theorem build_composite_env_consistent (defs : List composite_definition)
    (env : composite_env) (hbuild : build_composite_env defs = .ok env) :
    composite_env_consistent env := by
  apply add_composite_definitions_consistent defs (PTree.empty composite) env hbuild
  intro id co hget
  simp at hget

private theorem add_composite_definitions_charact (id : Ident)
    (su : struct_or_union) (m : members) (a : attr)
    (defs : List composite_definition) (env₀ env : composite_env)
    (hadd : add_composite_definitions env₀ defs = .ok env)
    (hmem : Composite id su m a ∈ defs) :
    ∃ co, PTree.get id env = some co ∧ co.co_members = m ∧
      co.co_attr = a ∧ co.co_su = su := by
  cases defs with
  | nil => simp at hmem
  | cons d defs =>
      cases d with
      | Composite id' su' m' a' =>
          simp only [add_composite_definitions] at hadd
          obtain ⟨co, hco, hrest⟩ := Res.bind_inversion hadd
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead
            have hfields := composite_of_def_fields hco
            refine ⟨co, ?_, hfields.2.1, hfields.2.2, hfields.1⟩
            apply add_composite_definitions_incr id co defs
              (PTree.set id co env₀) env hrest
            exact PTree.gss id co env₀
          · exact add_composite_definitions_charact id su m a defs
              (PTree.set id' co env₀) env hrest htail
termination_by defs

theorem build_composite_env_charact (id : Ident) (su : struct_or_union)
    (m : members) (a : attr) (defs : List composite_definition)
    (env : composite_env) (hbuild : build_composite_env defs = .ok env)
    (hmem : Composite id su m a ∈ defs) :
    ∃ co, PTree.get id env = some co ∧ co.co_members = m ∧
      co.co_attr = a ∧ co.co_su = su := by
  exact add_composite_definitions_charact id su m a defs
    (PTree.empty composite) env hbuild hmem

private theorem add_composite_definitions_domain (query : Ident)
    (co : composite) (defs : List composite_definition)
    (env₀ env : composite_env)
    (hadd : add_composite_definitions env₀ defs = .ok env)
    (hget : PTree.get query env = some co) :
    PTree.get query env₀ = some co ∨
      Composite query co.co_su co.co_members co.co_attr ∈ defs := by
  induction defs generalizing env₀ with
  | nil =>
      simp only [add_composite_definitions] at hadd
      cases hadd
      exact Or.inl hget
  | cons d defs ih =>
      cases d with
      | Composite id su m a =>
          simp only [add_composite_definitions] at hadd
          obtain ⟨newco, hnew, hrest⟩ := Res.bind_inversion hadd
          rcases ih (PTree.set id newco env₀) hrest with hbefore | htail
          · by_cases heq : query = id
            · subst query
              rw [PTree.gss] at hbefore
              cases hbefore
              obtain ⟨hsu, hm, ha⟩ := composite_of_def_fields hnew
              subst su
              subst m
              subst a
              exact Or.inr (List.mem_cons_self)
            · rw [PTree.gso query id newco env₀ heq] at hbefore
              exact Or.inl hbefore
          · exact Or.inr (List.mem_cons_of_mem _ htail)

theorem build_composite_env_domain (env : composite_env)
    (defs : List composite_definition) (id : Ident) (co : composite)
    (hbuild : build_composite_env defs = .ok env)
    (hget : PTree.get id env = some co) :
    Composite id co.co_su co.co_members co.co_attr ∈ defs := by
  rcases add_composite_definitions_domain id co defs (PTree.empty composite) env
    hbuild hget with hempty | hmem
  · simp at hempty
  · exact hmem

theorem rank_type_members (ce : composite_env) (m : member) (ms : members)
    (hmem : m ∈ ms) : rank_type ce (type_member m) ≤ rank_members ce ms := by
  induction ms with
  | nil => simp at hmem
  | cons hd tl ih =>
      rcases List.mem_cons.mp hmem with rfl | htail
      · cases m with
        | Member_plain id t => exact Nat.le_max_left _ _
        | Member_bitfield => simp [rank_members, rank_type, type_member]
      · cases hd with
        | Member_plain id t =>
            exact Nat.le_trans (ih htail) (Nat.le_max_right _ _)
        | Member_bitfield => exact ih htail

theorem rank_struct_member (ce : composite_env) (id : Ident) (a : attr)
    (co : composite) (m : member) (hcons : composite_env_consistent ce)
    (hget : PTree.get id ce = some co) (hmem : m ∈ co.co_members) :
    rank_type ce (type_member m) < rank_type ce (Tstruct id a) := by
  have hc := hcons id co hget
  have hr := rank_type_members ce m co.co_members hmem
  simp only [rank_type, hget]
  rw [hc.co_consistent_rank]
  omega

theorem rank_union_member (ce : composite_env) (id : Ident) (a : attr)
    (co : composite) (m : member) (hcons : composite_env_consistent ce)
    (hget : PTree.get id ce = some co) (hmem : m ∈ co.co_members) :
    rank_type ce (type_member m) < rank_type ce (Tunion id a) := by
  have hc := hcons id co hget
  have hr := rank_type_members ce m co.co_members hmem
  simp only [rank_type, hget]
  rw [hc.co_consistent_rank]
  omega

/-! ## Programs and compilation units -/

inductive fundef (F : Type) : Type where
  | Internal (f : F)
  | External (ef : ExternalFunction) (args : List type) (res : type)
      (cc : CallingConvention)

open fundef

structure program (F : Type) : Type where
  prog_defs : List (Ident × Globdef (fundef F) type)
  prog_public : List Ident
  prog_main : Ident
  prog_types : List composite_definition
  prog_comp_env : composite_env
  prog_comp_env_eq : build_composite_env prog_types = .ok prog_comp_env

def program_of_program {F : Type} (p : program F) :
    Program (fundef F) type :=
  { prog_defs := p.prog_defs
    prog_public := p.prog_public
    prog_main := p.prog_main }

instance {F : Type} : Coe (program F) (Program (fundef F) type) :=
  ⟨program_of_program⟩

def make_program {F : Type} (types : List composite_definition)
    (defs : List (Ident × Globdef (fundef F) type)) (publics : List Ident)
    (main : Ident) : Res (program F) :=
  match hbuild : build_composite_env types with
  | .error e => .error e
  | .ok ce => .ok
      { prog_defs := defs
        prog_public := publics
        prog_main := main
        prog_types := types
        prog_comp_env := ce
        prog_comp_env_eq := hbuild }

/-! ## Separate compilation and linking -/

instance Linker_types : Linker type where
  link := fun t₁ t₂ => if t₁ = t₂ then some t₁ else none
  linkorder := Eq
  linkorder_refl := fun _ => rfl
  linkorder_trans := Eq.trans
  link_linkorder := by
    intro x y z h
    split at h
    · rename_i heq
      cases h
      exact ⟨rfl, heq.symm⟩
    · contradiction

def check_compat_composite (l : List composite_definition)
    (cd : composite_definition) : Bool :=
  l.all fun cd' =>
    if name_composite_def cd' = name_composite_def cd then decide (cd = cd')
    else true

def filter_redefs (l₁ l₂ : List composite_definition) :
    List composite_definition :=
  let names₁ := l₁.map name_composite_def
  l₂.filter fun cd => decide (name_composite_def cd ∉ names₁)

def link_composite_defs (l₁ l₂ : List composite_definition) :
    Option (List composite_definition) :=
  if l₁.all (check_compat_composite l₂) then
    some (l₁ ++ filter_redefs l₁ l₂)
  else none

private theorem list_all_true_of_mem {A : Type} {f : A → Bool}
    {l : List A} (hall : l.all f = true) {x : A} (hx : x ∈ l) :
    f x = true := by
  induction l with
  | nil => simp at hx
  | cons hd tl ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hall.1
      · exact ih hall.2 hx

theorem link_composite_def_inv (l₁ l₂ l : List composite_definition)
    (hlink : link_composite_defs l₁ l₂ = some l) :
    (∀ cd₁ cd₂, cd₁ ∈ l₁ → cd₂ ∈ l₂ →
      name_composite_def cd₂ = name_composite_def cd₁ → cd₂ = cd₁) ∧
    l = l₁ ++ filter_redefs l₁ l₂ ∧
    (∀ x, x ∈ l ↔ x ∈ l₁ ∨ x ∈ l₂) := by
  unfold link_composite_defs at hlink
  split at hlink
  · rename_i hall
    cases hlink
    have hcompat : ∀ cd₁ cd₂, cd₁ ∈ l₁ → cd₂ ∈ l₂ →
        name_composite_def cd₂ = name_composite_def cd₁ → cd₂ = cd₁ := by
      intro cd₁ cd₂ hmem₁ hmem₂ hname
      have hcheck := list_all_true_of_mem hall hmem₁
      unfold check_compat_composite at hcheck
      have hitem := list_all_true_of_mem hcheck hmem₂
      simp [hname] at hitem
      exact hitem.symm
    refine ⟨hcompat, rfl, ?_⟩
    intro x
    constructor
    · intro hx
      rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (List.mem_filter.mp hx).1
    · rintro (hx | hx)
      · exact List.mem_append_left _ hx
      · by_cases hname : name_composite_def x ∈ l₁.map name_composite_def
        · obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp hname
          have heq := hcompat y x hy hx hyeq.symm
          subst y
          exact List.mem_append_left _ hy
        · apply List.mem_append_right l₁
          unfold filter_redefs
          apply List.mem_filter.mpr
          exact ⟨hx, by simp [hname]⟩
  · contradiction

instance Linker_composite_defs : Linker (List composite_definition) where
  link := link_composite_defs
  linkorder := fun l₁ l₂ => ∀ x, x ∈ l₁ → x ∈ l₂
  linkorder_refl := fun _ _ h => h
  linkorder_trans := fun h₁₂ h₂₃ x hx => h₂₃ x (h₁₂ x hx)
  link_linkorder := by
    intro l₁ l₂ l h
    obtain ⟨_, _, hmem⟩ := link_composite_def_inv l₁ l₂ l h
    exact ⟨fun x hx => (hmem x).2 (Or.inl hx),
      fun x hx => (hmem x).2 (Or.inr hx)⟩

theorem add_composite_definitions_append (l₁ l₂ : List composite_definition)
    (env env'' : composite_env) :
    add_composite_definitions env (l₁ ++ l₂) = .ok env'' ↔
      ∃ env', add_composite_definitions env l₁ = .ok env' ∧
        add_composite_definitions env' l₂ = .ok env'' := by
  induction l₁ generalizing env with
  | nil =>
      simp only [List.nil_append, add_composite_definitions]
      constructor
      · intro h; exact ⟨env, rfl, h⟩
      · rintro ⟨env', henv', h⟩
        cases henv'
        exact h
  | cons d l₁ ih =>
      cases d with
      | Composite id su m a =>
          simp only [List.cons_append, add_composite_definitions]
          cases hco : composite_of_def env id su m a with
          | error e => simp
          | ok co => exact ih (PTree.set id co env)

theorem composite_eq
    (su₁ : struct_or_union) (m₁ : members) (a₁ : attr)
    (sz₁ al₁ : Int) (r₁ : Nat) (pos₁ : sz₁ ≥ 0)
    (al2p₁ : ∃ n : Nat, al₁ = (2 : Int) ^ n) (szal₁ : al₁ ∣ sz₁)
    (su₂ : struct_or_union) (m₂ : members) (a₂ : attr)
    (sz₂ al₂ : Int) (r₂ : Nat) (pos₂ : sz₂ ≥ 0)
    (al2p₂ : ∃ n : Nat, al₂ = (2 : Int) ^ n) (szal₂ : al₂ ∣ sz₂)
    (hsu : su₁ = su₂) (hm : m₁ = m₂) (ha : a₁ = a₂)
    (hsz : sz₁ = sz₂) (hal : al₁ = al₂) (hr : r₁ = r₂) :
    composite.mk su₁ m₁ a₁ sz₁ al₁ r₁ pos₁ al2p₁ szal₁ =
      composite.mk su₂ m₂ a₂ sz₂ al₂ r₂ pos₂ al2p₂ szal₂ := by
  subst su₂
  subst m₂
  subst a₂
  subst sz₂
  subst al₂
  subst r₂
  congr

theorem composite_of_def_eq (env : composite_env) (id : Ident) (co : composite)
    (hcons : composite_consistent env co) (hget : PTree.get id env = none) :
    composite_of_def env id co.co_su co.co_members co.co_attr = .ok co := by
  unfold composite_of_def
  simp only [hget]
  rw [if_pos hcons.co_consistent_complete]
  apply congrArg Res.ok
  cases co with
  | mk su m a sz al r pos al2p szal =>
      rcases hcons with ⟨hcomplete, hal, hsz, hr⟩
      simp only at hcomplete hal hsz hr ⊢
      apply composite_eq
      · rfl
      · rfl
      · rfl
      · rw [← hal]
        exact hsz.symm
      · exact hal.symm
      · exact hr.symm

theorem composite_consistent_unique (env : composite_env) (co₁ co₂ : composite)
    (h₁ : composite_consistent env co₁)
    (h₂ : composite_consistent env co₂)
    (hsu : co₁.co_su = co₂.co_su)
    (hm : co₁.co_members = co₂.co_members)
    (ha : co₁.co_attr = co₂.co_attr) : co₁ = co₂ := by
  cases co₁ with
  | mk su₁ m₁ a₁ sz₁ al₁ r₁ pos₁ al2p₁ szal₁ =>
      cases co₂ with
      | mk su₂ m₂ a₂ sz₂ al₂ r₂ pos₂ al2p₂ szal₂ =>
          simp only at hsu hm ha h₁ h₂ ⊢
          subst su₂
          subst m₂
          subst a₂
          rcases h₁ with ⟨hc₁, hal₁, hsz₁, hr₁⟩
          rcases h₂ with ⟨hc₂, hal₂, hsz₂, hr₂⟩
          simp only at hc₁ hal₁ hsz₁ hr₁ hc₂ hal₂ hsz₂ hr₂
          have hal : al₁ = al₂ := hal₁.trans hal₂.symm
          have hsz : sz₁ = sz₂ := by
            calc
              sz₁ = align (sizeof_composite env su₁ m₁) al₁ := hsz₁
              _ = align (sizeof_composite env su₁ m₁) al₂ :=
                congrArg (align (sizeof_composite env su₁ m₁)) hal
              _ = sz₂ := hsz₂.symm
          have hr : r₁ = r₂ := hr₁.trans hr₂.symm
          subst sz₂
          subst al₂
          subst r₂
          congr

theorem composite_of_def_stable (env env' : composite_env)
    (hext : ∀ id co, PTree.get id env = some co →
      PTree.get id env' = some co) (id : Ident) (su : struct_or_union)
    (m : members) (a : attr) (co : composite)
    (hnone : PTree.get id env' = none)
    (hdef : composite_of_def env id su m a = .ok co) :
    composite_of_def env' id su m a = .ok co := by
  obtain ⟨hsu, hm, ha⟩ := composite_of_def_fields hdef
  have hcons := composite_consistent_stable env env' hext co
    (composite_of_def_consistent env id su m a co hdef)
  rw [← hsu, ← hm, ← ha]
  exact composite_of_def_eq env' id co hcons hnone

private def add_cons_success (env : composite_env) (id : Ident)
    (su : struct_or_union) (m : members) (a : attr)
    (l : List composite_definition) (env' : composite_env)
    (hadd : add_composite_definitions env (Composite id su m a :: l) = .ok env') :
    { co : composite // composite_of_def env id su m a = .ok co ∧
      add_composite_definitions (PTree.set id co env) l = .ok env' } :=
  match hco : composite_of_def env id su m a with
  | .error e => False.elim (by simp [add_composite_definitions, hco] at hadd)
  | .ok co => ⟨co, rfl, by simpa [add_composite_definitions, hco] using hadd⟩

def link_add_composite_definitions (l₀ : List composite_definition)
    (env₀ : composite_env) (hbuild₀ : build_composite_env l₀ = .ok env₀)
    (l : List composite_definition) (env₁ env₁' env₂ : composite_env)
    (hadd : add_composite_definitions env₁ l = .ok env₁')
    (hext₁ : ∀ id co, PTree.get id env₁ = some co →
      PTree.get id env₂ = some co)
    (hext₀ : ∀ id co, PTree.get id env₀ = some co →
      PTree.get id env₂ = some co)
    (hagree : ∀ id, PTree.get id env₂ =
      if id ∈ l₀.map name_composite_def then PTree.get id env₀
      else PTree.get id env₁)
    (hunique : ∀ cd₁ cd₂, cd₁ ∈ l₀ → cd₂ ∈ l →
      name_composite_def cd₂ = name_composite_def cd₁ → cd₂ = cd₁) :
    { env₂' : composite_env //
      add_composite_definitions env₂ (filter_redefs l₀ l) = .ok env₂' ∧
      (∀ id co, PTree.get id env₁' = some co →
        PTree.get id env₂' = some co) ∧
      (∀ id co, PTree.get id env₀ = some co →
        PTree.get id env₂' = some co) } := by
  cases l with
  | nil =>
      simp only [add_composite_definitions] at hadd
      cases hadd
      refine ⟨env₂, ?_, hext₁, hext₀⟩
      rfl
  | cons cd l =>
      cases cd with
      | Composite id su m a =>
          obtain ⟨co, hco, hrest⟩ :=
            add_cons_success env₁ id su m a l env₁' hadd
          by_cases hname : id ∈ l₀.map name_composite_def
          · have hextSet : ∀ id' co',
                PTree.get id' (PTree.set id co env₁) = some co' →
                PTree.get id' env₂ = some co' := by
              intro id' co' hget
              by_cases heq : id' = id
              · subst id'
                rw [PTree.gss] at hget
                cases hget
                obtain ⟨cd₀, hmem₀, hcd₀⟩ := List.mem_map.mp hname
                have hdefeq := hunique cd₀ (Composite id su m a) hmem₀
                  List.mem_cons_self (by simpa [name_composite_def] using hcd₀.symm)
                cases hdefeq
                obtain ⟨co₀, hget₀, hm₀, ha₀, hsu₀⟩ :=
                  build_composite_env_charact id su m a l₀ env₀ hbuild₀ hmem₀
                obtain ⟨hsu, hm, ha⟩ := composite_of_def_fields hco
                have hcons₀ := composite_consistent_stable env₀ env₂ hext₀ co₀
                  ((build_composite_env_consistent l₀ env₀ hbuild₀) id co₀ hget₀)
                have hcons := composite_consistent_stable env₁ env₂ hext₁ co
                  (composite_of_def_consistent env₁ id su m a co hco)
                have hcoe : co₀ = co := composite_consistent_unique env₂ co₀ co
                  hcons₀ hcons (hsu₀.trans hsu.symm)
                  (hm₀.trans hm.symm) (ha₀.trans ha.symm)
                rw [← hcoe]
                exact hext₀ id co₀ hget₀
              · rw [PTree.gso id' id co env₁ heq] at hget
                exact hext₁ id' co' hget
            have hagreeSet : ∀ id', PTree.get id' env₂ =
                if id' ∈ l₀.map name_composite_def then PTree.get id' env₀
                else PTree.get id' (PTree.set id co env₁) := by
              intro id'
              rw [hagree id']
              split
              · rfl
              · rename_i hnot
                rw [PTree.gso]
                intro heq
                subst id'
                exact hnot hname
            have huniqueTail : ∀ cd₁ cd₂, cd₁ ∈ l₀ → cd₂ ∈ l →
                name_composite_def cd₂ = name_composite_def cd₁ → cd₂ = cd₁ := by
              intro cd₁ cd₂ h₁ h₂ hn
              exact hunique cd₁ cd₂ h₁ (List.mem_cons_of_mem _ h₂) hn
            obtain ⟨env₂', hadd₂, hextFinal₁, hextFinal₀⟩ :=
              link_add_composite_definitions l₀ env₀ hbuild₀ l
                (PTree.set id co env₁) env₁' env₂ hrest hextSet hext₀
                hagreeSet huniqueTail
            refine ⟨env₂', ?_, hextFinal₁, hextFinal₀⟩
            unfold filter_redefs
            simp only [List.filter_cons, name_composite_def]
            split
            · rename_i hp
              simp [hname] at hp
            · exact hadd₂
          · have hnone₂ : PTree.get id env₂ = none := by
              rw [hagree id, if_neg hname]
              exact composite_of_def_get_none hco
            have hco₂ : composite_of_def env₂ id su m a = .ok co :=
              composite_of_def_stable env₁ env₂ hext₁ id su m a co hnone₂ hco
            have hextSet : ∀ id' co',
                PTree.get id' (PTree.set id co env₁) = some co' →
                PTree.get id' (PTree.set id co env₂) = some co' := by
              intro id' co' hget
              by_cases heq : id' = id
              · subst id'
                simpa [PTree.gss] using hget
              · rw [PTree.gso id' id co env₁ heq] at hget
                rw [PTree.gso id' id co env₂ heq]
                exact hext₁ id' co' hget
            have hext₀Set : ∀ id' co', PTree.get id' env₀ = some co' →
                PTree.get id' (PTree.set id co env₂) = some co' := by
              intro id' co' hget
              have hne : id' ≠ id := by
                intro heq
                subst id'
                have hdomain := build_composite_env_domain env₀ l₀ id co' hbuild₀ hget
                apply hname
                exact List.mem_map.mpr ⟨_, hdomain, rfl⟩
              rw [PTree.gso id' id co env₂ hne]
              exact hext₀ id' co' hget
            have hagreeSet : ∀ id', PTree.get id' (PTree.set id co env₂) =
                if id' ∈ l₀.map name_composite_def then PTree.get id' env₀
                else PTree.get id' (PTree.set id co env₁) := by
              intro id'
              by_cases heq : id' = id
              · subst id'
                simp [PTree.gss, hname]
              · rw [PTree.gso id' id co env₂ heq,
                  PTree.gso id' id co env₁ heq, hagree id']
            have huniqueTail : ∀ cd₁ cd₂, cd₁ ∈ l₀ → cd₂ ∈ l →
                name_composite_def cd₂ = name_composite_def cd₁ → cd₂ = cd₁ := by
              intro cd₁ cd₂ h₁ h₂ hn
              exact hunique cd₁ cd₂ h₁ (List.mem_cons_of_mem _ h₂) hn
            obtain ⟨env₂', hadd₂, hextFinal₁, hextFinal₀⟩ :=
              link_add_composite_definitions l₀ env₀ hbuild₀ l
                (PTree.set id co env₁) env₁' (PTree.set id co env₂)
                hrest hextSet hext₀Set hagreeSet huniqueTail
            refine ⟨env₂', ?_, hextFinal₁, hextFinal₀⟩
            unfold filter_redefs
            simp only [List.filter_cons, name_composite_def]
            split
            · simp only [add_composite_definitions, hco₂]
              exact hadd₂
            · rename_i hp
              simp [hname] at hp
termination_by l

def link_build_composite_env (l₁ l₂ l : List composite_definition)
    (env₁ env₂ : composite_env)
    (hbuild₁ : build_composite_env l₁ = .ok env₁)
    (hbuild₂ : build_composite_env l₂ = .ok env₂)
    (hlink : link l₁ l₂ = some l) :
    { env : composite_env // build_composite_env l = .ok env ∧
      (∀ id co, PTree.get id env₁ = some co → PTree.get id env = some co) ∧
      (∀ id co, PTree.get id env₂ = some co → PTree.get id env = some co) } := by
  have hraw : link_composite_defs l₁ l₂ = some l := hlink
  obtain ⟨hunique, hl, hmem⟩ := link_composite_def_inv l₁ l₂ l hraw
  have hemptyExt : ∀ id co, PTree.get id (PTree.empty composite) = some co →
      PTree.get id env₁ = some co := by
    intro id co h
    simp at h
  have hagree : ∀ id, PTree.get id env₁ =
      if id ∈ l₁.map name_composite_def then PTree.get id env₁
      else PTree.get id (PTree.empty composite) := by
    intro id
    split
    · rfl
    · rename_i hnot
      have hnone : PTree.get id env₁ = none := by
        cases hget : PTree.get id env₁ with
        | none => rfl
        | some co =>
            have hdomain := build_composite_env_domain env₁ l₁ id co hbuild₁ hget
            exact False.elim (hnot (List.mem_map.mpr ⟨_, hdomain, rfl⟩))
      simp [hnone]
  obtain ⟨env, hadd, hext₂, hext₁⟩ :=
    link_add_composite_definitions l₁ env₁ hbuild₁ l₂
      (PTree.empty composite) env₂ env₁ hbuild₂ hemptyExt
      (fun _ _ h => h) hagree hunique
  refine ⟨env, ?_, hext₁, hext₂⟩
  rw [hl]
  unfold build_composite_env
  rw [add_composite_definitions_append]
  exact ⟨env₁, hbuild₁, hadd⟩

/-! ## Linking function definitions -/

def link_fundef {F : Type} : fundef F → fundef F → Option (fundef F)
  | Internal _, Internal _ => none
  | External ef₁ args₁ res₁ cc₁, External ef₂ args₂ res₂ cc₂ =>
      if ef₁ = ef₂ ∧ args₁ = args₂ ∧ res₁ = res₂ ∧ cc₁ = cc₂ then
        some (External ef₁ args₁ res₁ cc₁)
      else none
  | Internal f, External (.EF_external _ _) _ _ _ => some (Internal f)
  | External (.EF_external _ _) _ _ _, Internal f => some (Internal f)
  | Internal _, External _ _ _ _ => none
  | External _ _ _ _, Internal _ => none

inductive linkorder_fundef {F : Type} : fundef F → fundef F → Prop where
  | linkorder_fundef_refl (fd : fundef F) : linkorder_fundef fd fd
  | linkorder_fundef_ext_int (f : F) (id : String) (sg : Signature)
      (args : List type) (res : type) (cc : CallingConvention) :
      linkorder_fundef
        (External (.EF_external id sg) args res cc) (Internal f)

instance Linker_fundef (F : Type) : Linker (fundef F) where
  link := link_fundef
  linkorder := linkorder_fundef
  linkorder_refl := linkorder_fundef.linkorder_fundef_refl
  linkorder_trans := by
    intro x y z hxy hyz
    cases hxy with
    | linkorder_fundef_refl _ => exact hyz
    | linkorder_fundef_ext_int f id sg args res cc =>
        cases hyz with
        | linkorder_fundef_refl _ =>
            exact .linkorder_fundef_ext_int f id sg args res cc
  link_linkorder := by
    intro x y z h
    cases x with
    | Internal f₁ =>
        cases y with
        | Internal f₂ => simp [link_fundef] at h
        | External ef₂ args₂ res₂ cc₂ =>
            cases ef₂ <;> simp [link_fundef] at h
            next id sg =>
              cases h
              exact ⟨.linkorder_fundef_refl _,
                .linkorder_fundef_ext_int f₁ id sg args₂ res₂ cc₂⟩
    | External ef₁ args₁ res₁ cc₁ =>
        cases y with
        | Internal f₂ =>
            cases ef₁ <;> simp [link_fundef] at h
            next id sg =>
              cases h
              exact ⟨.linkorder_fundef_ext_int f₂ id sg args₁ res₁ cc₁,
                .linkorder_fundef_refl _⟩
        | External ef₂ args₂ res₂ cc₂ =>
            simp only [link_fundef] at h
            split at h
            · rename_i heq
              rcases heq with ⟨rfl, rfl, rfl, rfl⟩
              cases h
              exact ⟨.linkorder_fundef_refl _, .linkorder_fundef_refl _⟩
            · contradiction

theorem link_fundef_either {F : Type} (f₁ f₂ f : fundef F)
    (hlink : link f₁ f₂ = some f) : f = f₁ ∨ f = f₂ := by
  change link_fundef f₁ f₂ = some f at hlink
  cases f₁ with
  | Internal fn₁ =>
      cases f₂ with
      | Internal fn₂ => simp [link_fundef] at hlink
      | External ef₂ args₂ res₂ cc₂ =>
          cases ef₂ <;> simp [link_fundef] at hlink
          next id sg =>
            cases hlink
            exact Or.inl rfl
  | External ef₁ args₁ res₁ cc₁ =>
      cases f₂ with
      | Internal fn₂ =>
          cases ef₁ <;> simp [link_fundef] at hlink
          next id sg =>
            cases hlink
            exact Or.inr rfl
      | External ef₂ args₂ res₂ cc₂ =>
          simp only [link_fundef] at hlink
          split at hlink
          · rename_i heq
            rcases heq with ⟨rfl, rfl, rfl, rfl⟩
            cases hlink
            exact Or.inl rfl
          · contradiction

/-! ## Linking programs -/

def lift_option {A : Type} (opt : Option A) :
    ({ x : A // opt = some x }) ⊕ PLift (opt = none) :=
  match opt with
  | none => .inr ⟨rfl⟩
  | some x => .inl ⟨x, rfl⟩

def link_program {F : Type} (p₁ p₂ : program F) : Option (program F) :=
  match link (program_of_program p₁) (program_of_program p₂) with
  | none => none
  | some p =>
      match lift_option (link p₁.prog_types p₂.prog_types) with
      | .inr _ => none
      | .inl linked =>
          let ce := link_build_composite_env p₁.prog_types p₂.prog_types
            linked.val p₁.prog_comp_env p₂.prog_comp_env
            p₁.prog_comp_env_eq p₂.prog_comp_env_eq linked.property
          some
            { prog_defs := p.prog_defs
              prog_public := p.prog_public
              prog_main := p.prog_main
              prog_types := linked.val
              prog_comp_env := ce.val
              prog_comp_env_eq := ce.property.1 }

def linkorder_program {F : Type} (p₁ p₂ : program F) : Prop :=
  linkorder (program_of_program p₁) (program_of_program p₂) ∧
    ∀ id co, PTree.get id p₁.prog_comp_env = some co →
      PTree.get id p₂.prog_comp_env = some co

instance Linker_program (F : Type) : Linker (program F) where
  link := link_program
  linkorder := linkorder_program
  linkorder_refl := by
    intro p
    exact ⟨linkorder_refl _, fun _ _ h => h⟩
  linkorder_trans := by
    intro p₁ p₂ p₃ h₁₂ h₂₃
    exact ⟨linkorder_trans h₁₂.1 h₂₃.1,
      fun id co h => h₂₃.2 id co (h₁₂.2 id co h)⟩
  link_linkorder := by
    intro p₁ p₂ p h
    change link_program p₁ p₂ = some p at h
    unfold link_program at h
    cases hp : link (program_of_program p₁) (program_of_program p₂) with
    | none => simp [hp] at h
    | some pp =>
        simp only [hp] at h
        cases ht : lift_option (link p₁.prog_types p₂.prog_types) with
        | inr hnone => simp [ht] at h
        | inl linked =>
            simp only [ht] at h
            let ce := link_build_composite_env p₁.prog_types p₂.prog_types
              linked.val p₁.prog_comp_env p₂.prog_comp_env
              p₁.prog_comp_env_eq p₂.prog_comp_env_eq linked.property
            have hlo := LCC.link_linkorder hp
            cases h
            exact ⟨⟨hlo.1, ce.property.2.1⟩,
              ⟨hlo.2, ce.property.2.2⟩⟩

/-! ## Commutation between linking and program transformations -/

theorem link_match_program_gen {F G : Type}
    (match_fundef : program F → fundef F → fundef G → Prop)
    (link_match_fundef :
      ∀ ctx₁ ctx₂ f₁ tf₁ f₂ tf₂ f,
        link f₁ f₂ = some f →
        match_fundef ctx₁ f₁ tf₁ → match_fundef ctx₂ f₂ tf₂ →
        ∃ tf, link tf₁ tf₂ = some tf ∧
          (match_fundef ctx₁ f tf ∨ match_fundef ctx₂ f tf))
    {p₁ p₂ : program F} {tp₁ tp₂ : program G} {p : program F}
    (hlink : link p₁ p₂ = some p)
    (hmatch₁ :
      LCC.match_program_gen match_fundef Eq p₁
        (program_of_program p₁) (program_of_program tp₁) ∧
      tp₁.prog_types = p₁.prog_types)
    (hmatch₂ :
      LCC.match_program_gen match_fundef Eq p₂
        (program_of_program p₂) (program_of_program tp₂) ∧
      tp₂.prog_types = p₂.prog_types) :
    ∃ tp, link tp₁ tp₂ = some tp ∧
      (LCC.match_program_gen match_fundef Eq p
          (program_of_program p) (program_of_program tp) ∧
        tp.prog_types = p.prog_types) := by
  obtain ⟨hlo₁, hlo₂⟩ := link_linkorder hlink
  change link_program p₁ p₂ = some p at hlink
  unfold link_program at hlink
  cases hp : link (program_of_program p₁) (program_of_program p₂) with
  | none => simp [hp] at hlink
  | some pp =>
      simp only [hp] at hlink
      have hlinkVar : ∀ v₁ tv₁ v₂ tv₂ v : type,
          link v₁ v₂ = some v → v₁ = tv₁ → v₂ = tv₂ →
          ∃ tv, link tv₁ tv₂ = some tv ∧ v = tv := by
        intro v₁ tv₁ v₂ tv₂ v hv h₁ h₂
        subst tv₁
        subst tv₂
        exact ⟨v, hv, rfl⟩
      obtain ⟨tpp, htp, hmp⟩ :=
        LCC.link_match_program match_fundef Eq link_match_fundef hlinkVar hp
          hmatch₁.1 hmatch₂.1 hlo₁ hlo₂
      cases hs : lift_option (link p₁.prog_types p₂.prog_types) with
      | inr hnone => simp [hs] at hlink
      | inl linked =>
          simp only [hs] at hlink
          let ce := link_build_composite_env p₁.prog_types p₂.prog_types
            linked.val p₁.prog_comp_env p₂.prog_comp_env
            p₁.prog_comp_env_eq p₂.prog_comp_env_eq linked.property
          cases hlink
          have htargetTypes : link tp₁.prog_types tp₂.prog_types =
              some linked.val := by
            simpa [hmatch₁.2, hmatch₂.2] using linked.property
          cases htargetLift : lift_option
              (link tp₁.prog_types tp₂.prog_types) with
          | inr hnone =>
              have hfalse := hnone.down
              rw [htargetTypes] at hfalse
              contradiction
          | inl tlinked =>
              rcases tlinked with ⟨ttyps, httyps⟩
              have htypesEq : ttyps = linked.val :=
                Option.some.inj (httyps.symm.trans htargetTypes)
              subst ttyps
              let tce := link_build_composite_env tp₁.prog_types
                tp₂.prog_types linked.val tp₁.prog_comp_env tp₂.prog_comp_env
                tp₁.prog_comp_env_eq tp₂.prog_comp_env_eq httyps
              let tp : program G :=
                { prog_defs := tpp.prog_defs
                  prog_public := tpp.prog_public
                  prog_main := tpp.prog_main
                  prog_types := linked.val
                  prog_comp_env := tce.val
                  prog_comp_env_eq := tce.property.1 }
              refine ⟨tp, ?_, ?_, rfl⟩
              · change link_program tp₁ tp₂ = some tp
                unfold link_program
                rw [htp, htargetLift]
              · simpa [tp, program_of_program] using hmp

theorem link_match_program {F G : Type}
    (match_fundef : fundef F → fundef G → Prop)
    (link_match_fundef :
      ∀ f₁ tf₁ f₂ tf₂ f,
        link f₁ f₂ = some f →
        match_fundef f₁ tf₁ → match_fundef f₂ tf₂ →
        ∃ tf, link tf₁ tf₂ = some tf ∧ match_fundef f tf)
    {p₁ p₂ : program F} {tp₁ tp₂ : program G} {p : program F}
    (hlink : link p₁ p₂ = some p)
    (hmatch₁ :
      LCC.match_program
          (fun _ f tf => match_fundef f tf) Eq
          (program_of_program p₁) (program_of_program tp₁) ∧
        tp₁.prog_types = p₁.prog_types)
    (hmatch₂ :
      LCC.match_program
          (fun _ f tf => match_fundef f tf) Eq
          (program_of_program p₂) (program_of_program tp₂) ∧
        tp₂.prog_types = p₂.prog_types) :
    ∃ tp, link tp₁ tp₂ = some tp ∧
      (LCC.match_program
          (fun _ f tf => match_fundef f tf) Eq
          (program_of_program p) (program_of_program tp) ∧
        tp.prog_types = p.prog_types) := by
  change link_program p₁ p₂ = some p at hlink
  unfold link_program at hlink
  cases hp : link (program_of_program p₁) (program_of_program p₂) with
  | none => simp [hp] at hlink
  | some pp =>
      simp only [hp] at hlink
      have hlinkFun :
          ∀ (_ _ : Program (fundef F) type) f₁ tf₁ f₂ tf₂ f,
            link f₁ f₂ = some f →
            match_fundef f₁ tf₁ → match_fundef f₂ tf₂ →
            ∃ tf, link tf₁ tf₂ = some tf ∧
              (match_fundef f tf ∨ match_fundef f tf) := by
        intro _ _ f₁ tf₁ f₂ tf₂ f hf hm₁ hm₂
        obtain ⟨tf, htf, hmf⟩ :=
          link_match_fundef f₁ tf₁ f₂ tf₂ f hf hm₁ hm₂
        exact ⟨tf, htf, Or.inl hmf⟩
      have hlinkVar : ∀ v₁ tv₁ v₂ tv₂ v : type,
          link v₁ v₂ = some v → v₁ = tv₁ → v₂ = tv₂ →
          ∃ tv, link tv₁ tv₂ = some tv ∧ v = tv := by
        intro v₁ tv₁ v₂ tv₂ v hv h₁ h₂
        subst tv₁
        subst tv₂
        exact ⟨v, hv, rfl⟩
      obtain ⟨hlo₁, hlo₂⟩ := LCC.link_linkorder hp
      obtain ⟨tpp, htp, hmp⟩ :=
        LCC.link_match_program (fun _ f tf => match_fundef f tf) Eq
          hlinkFun hlinkVar hp hmatch₁.1 hmatch₂.1 hlo₁ hlo₂
      cases hs : lift_option (link p₁.prog_types p₂.prog_types) with
      | inr hnone => simp [hs] at hlink
      | inl linked =>
          simp only [hs] at hlink
          let ce := link_build_composite_env p₁.prog_types p₂.prog_types
            linked.val p₁.prog_comp_env p₂.prog_comp_env
            p₁.prog_comp_env_eq p₂.prog_comp_env_eq linked.property
          cases hlink
          have htargetTypes : link tp₁.prog_types tp₂.prog_types =
              some linked.val := by
            simpa [hmatch₁.2, hmatch₂.2] using linked.property
          cases htargetLift : lift_option
              (link tp₁.prog_types tp₂.prog_types) with
          | inr hnone =>
              have hfalse := hnone.down
              rw [htargetTypes] at hfalse
              contradiction
          | inl tlinked =>
              rcases tlinked with ⟨ttyps, httyps⟩
              have htypesEq : ttyps = linked.val :=
                Option.some.inj (httyps.symm.trans htargetTypes)
              subst ttyps
              let tce := link_build_composite_env tp₁.prog_types
                tp₂.prog_types linked.val tp₁.prog_comp_env tp₂.prog_comp_env
                tp₁.prog_comp_env_eq tp₂.prog_comp_env_eq httyps
              let tp : program G :=
                { prog_defs := tpp.prog_defs
                  prog_public := tpp.prog_public
                  prog_main := tpp.prog_main
                  prog_types := linked.val
                  prog_comp_env := tce.val
                  prog_comp_env_eq := tce.property.1 }
              refine ⟨tp, ?_, ?_, rfl⟩
              · change link_program tp₁ tp₂ = some tp
                unfold link_program
                rw [htp, htargetLift]
              · simpa [LCC.match_program, tp, program_of_program] using hmp

end Ctypes
end LCC
