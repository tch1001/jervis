/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Registers.v` — pseudo-registers (temporaries)
  and register states: mappings from registers to values, the `#`/`##`/`<-`
  notations, and the pointwise `regs_lessdef` relation used by every RTL
  simulation proof.

  Conventions and deviations:
  - Coq `reg := positive` → `reg := Pos`.
  - Coq `Module Regmap := PMap` → namespace `Regmap` re-exporting `PMap`'s
    operations and good-variable theorems under the same names.
  - Coq scope `rtl` → `scoped` notations inside `namespace LCC` (active
    wherever `namespace LCC` is open, which downstream LCC modules are).
  - `Module Regset := FSetAVL.Make(OrderedPositive)` is rendered by the
    fixed-element wrapper over `LCC.FSetAVLplus` at the end of this file.
-/
import LCC.Lib.Maps
import LCC.Lib.FSetAVLplus
import LCC.Common.AST
import LCC.Common.Values

namespace LCC

/-- `Registers.v` `Definition reg := positive` — pseudo-registers
    ("temporaries") are positive numbers. -/
abbrev reg := Pos

-- `Registers.v` `Module Reg`.
namespace Reg

/-- `Registers.v` `Reg.eq := peq`: decidable equality on registers. -/
abbrev eq : DecidableEq reg := inferInstance

/-- `Registers.v` `Reg.typenv := PMap.t typ`. -/
abbrev typenv := PMap.t Typ

end Reg

/-! ## Mappings from registers to some type

  `Registers.v` `Module Regmap := PMap`: total maps from registers with a
  default value. We re-export `PMap`'s interface under the `Regmap` name. -/

-- `Registers.v` `Module Regmap := PMap`.
namespace Regmap

/-- `Registers.v` `Regmap.t` (= `PMap.t`). -/
abbrev t (A : Type u) : Type u := PMap.t A

/-- `Registers.v` `Regmap.elt` (= `PMap.elt`). -/
abbrev elt := PMap.elt

/-- `Registers.v` `Regmap.init` (= `PMap.init`). -/
abbrev init (x : A) : t A := PMap.init x

/-- `Registers.v` `Regmap.get` (= `PMap.get`). -/
abbrev get (i : reg) (m : t A) : A := PMap.get i m

/-- `Registers.v` `Regmap.set` (= `PMap.set`). -/
abbrev set (i : reg) (x : A) (m : t A) : t A := PMap.set i x m

/-- `Registers.v` `Regmap.map` (= `PMap.map`). -/
abbrev map (f : A → B) (m : t A) : t B := PMap.map f m

/-- `Registers.v` `Regmap.gi` (= `PMap.gi`). -/
theorem gi (i : reg) (x : A) : get i (init x) = x := PMap.gi i x

/-- `Registers.v` `Regmap.gss` (= `PMap.gss`). -/
theorem gss (i : reg) (x : A) (m : t A) : get i (set i x m) = x :=
  PMap.gss i x m

/-- `Registers.v` `Regmap.gso` (= `PMap.gso`). -/
theorem gso (i j : reg) (x : A) (m : t A) (h : i ≠ j) :
    get i (set j x m) = get i m :=
  PMap.gso i j x m h

/-- `Registers.v` `Regmap.gsspec` (= `PMap.gsspec`). -/
theorem gsspec (i j : reg) (x : A) (m : t A) :
    get i (set j x m) = if i = j then x else get i m :=
  PMap.gsspec i j x m

/-- `Registers.v` `Regmap.gsident` (= `PMap.gsident`). -/
theorem gsident (i j : reg) (m : t A) : get j (set i (get i m) m) = get j m :=
  PMap.gsident i j m

/-- `Registers.v` `Regmap.gmap` (= `PMap.gmap`). -/
theorem gmap (f : A → B) (i : reg) (m : t A) : get i (map f m) = f (get i m) :=
  PMap.gmap f i m

/-- `Registers.v` `Regmap.set2` (= `PMap.set2`). -/
theorem set2 (i : reg) (x y : A) (m : t A) : set i y (set i x m) = set i y m :=
  PMap.set2 i x y m

end Regmap

/-! ## Notations for register maps (`Registers.v` scope `rtl`)

  `rs # r` reads register `r`; `rs ## rl` reads a list of registers;
  `rs # r <- v` updates register `r`. Coq puts them `at level 1` (tightest);
  we use high Lean precedences to the same effect. -/

/-- `Registers.v` `Notation "a # b" := (Regmap.get b a)`. -/
scoped notation:70 a " # " b:70 => Regmap.get b a

/-- `Registers.v` `Notation "a ## b" := (List.map (fun r => Regmap.get r a) b)`. -/
scoped notation:70 a " ## " b:70 => List.map (fun r => Regmap.get r a) b

/-- `Registers.v` `Notation "a # b <- c" := (Regmap.set b c a)`. -/
scoped notation:70 a " # " b:71 " <- " c:70 => Regmap.set b c a

/-- `Registers.v` `regmap_optget`: read an optional register, defaulting
    to `dfl` on `none`. -/
def regmap_optget (or : Option reg) (dfl : A) (rs : Regmap.t A) : A :=
  match or with
  | none => dfl
  | some r => rs # r

/-- `Registers.v` `regmap_optset`: update an optional register; a no-op
    on `none`. -/
def regmap_optset (or : Option reg) (v : A) (rs : Regmap.t A) : Regmap.t A :=
  match or with
  | none => rs
  | some r => rs # r <- v

/-- `Registers.v` `regmap_setres`: assign value `v` to a builtin result;
    only `BR r` actually updates the register map. -/
def regmap_setres (res : BuiltinRes reg) (v : A) (rs : Regmap.t A) :
    Regmap.t A :=
  match res with
  | .BR r => rs # r <- v
  | _ => rs

/-- `Registers.v` `regs_lessdef`: pointwise "less defined than" between
    register maps. -/
def regs_lessdef (rs1 rs2 : Regmap.t Val) : Prop :=
  ∀ r, Val.lessdef (rs1 # r) (rs2 # r)

/-- `Registers.v` `regs_lessdef_regs`: `regs_lessdef` lifts pointwise to
    lists of registers. -/
theorem regs_lessdef_regs (rs1 rs2 : Regmap.t Val) (h : regs_lessdef rs1 rs2) :
    ∀ rl, Val.lessdef_list (rs1 ## rl) (rs2 ## rl) := by
  intro rl
  induction rl with
  | nil => exact .lessdef_list_nil
  | cons r _ ih => exact .lessdef_list_cons (h r) ih

/-- `Registers.v` `set_reg_lessdef`: updating both sides with
    `lessdef`-related values preserves `regs_lessdef`. -/
theorem set_reg_lessdef (r : reg) (v1 v2 : Val) (rs1 rs2 : Regmap.t Val)
    (hv : Val.lessdef v1 v2) (hrs : regs_lessdef rs1 rs2) :
    regs_lessdef (rs1 # r <- v1) (rs2 # r <- v2) := by
  intro r0
  rw [Regmap.gsspec, Regmap.gsspec]
  by_cases e : r0 = r
  · subst e; simpa using hv
  · simp [e, hrs r0]

/-- `Registers.v` `set_res_lessdef`: assigning `lessdef`-related values to
    a builtin result preserves `regs_lessdef`. -/
theorem set_res_lessdef (res : BuiltinRes reg) (v1 v2 : Val)
    (rs1 rs2 : Regmap.t Val)
    (hv : Val.lessdef v1 v2) (hrs : regs_lessdef rs1 rs2) :
    regs_lessdef (regmap_setres res v1 rs1) (regmap_setres res v2 rs2) := by
  cases res with
  | BR r => exact set_reg_lessdef r v1 v2 rs1 rs2 hv hrs
  | BR_none => exact hrs
  | BR_splitlong _ _ => exact hrs

/-! ## Sets of pseudo-registers

`Registers.v` defines `Module Regset := FSetAVL.Make(OrderedPositive)`.
The namespace below fixes `FSetAVLplus` to `reg = Pos` and republishes the
standard finite-set interface under the expected `Regset` names. -/

namespace Regset

/-- `Regset.elt`. -/
abbrev elt := reg

/-- `Regset.t`. -/
abbrev t := FSetAVLplus.t reg

/-- `Regset.In`. -/
abbrev In (x : elt) (s : t) : Prop := FSetAVLplus.In x s

/-- `Regset.Equal`. -/
abbrev Equal (s₁ s₂ : t) : Prop := FSetAVLplus.Equal s₁ s₂

/-- `Regset.Subset`. -/
abbrev Subset (s₁ s₂ : t) : Prop := FSetAVLplus.Subset s₁ s₂

/-- `Regset.Empty`. -/
abbrev Empty (s : t) : Prop := FSetAVLplus.Empty s

/-- `Regset.For_all`. -/
abbrev For_all (P : elt → Prop) (s : t) : Prop := FSetAVLplus.For_all P s

/-- `Regset.Exists`. -/
abbrev Exists (P : elt → Prop) (s : t) : Prop := FSetAVLplus.Exists P s

/-- `Regset.empty`. -/
abbrev empty : t := FSetAVLplus.empty

/-- `Regset.is_empty`. -/
abbrev is_empty (s : t) : Bool := FSetAVLplus.is_empty s

/-- `Regset.mem`. -/
abbrev mem (x : elt) (s : t) : Bool := FSetAVLplus.mem x s

/-- `Regset.add`. -/
abbrev add (x : elt) (s : t) : t := FSetAVLplus.add x s

/-- `Regset.remove`. -/
abbrev remove (x : elt) (s : t) : t := FSetAVLplus.remove x s

/-- `Regset.singleton`. -/
abbrev singleton (x : elt) : t := FSetAVLplus.singleton x

/-- `Regset.union`. -/
abbrev union (s₁ s₂ : t) : t := FSetAVLplus.union s₁ s₂

/-- `Regset.inter`. -/
abbrev inter (s₁ s₂ : t) : t := FSetAVLplus.inter s₁ s₂

/-- `Regset.diff`. -/
abbrev diff (s₁ s₂ : t) : t := FSetAVLplus.diff s₁ s₂

/-- `Regset.equal`. -/
abbrev equal (s₁ s₂ : t) : Bool := FSetAVLplus.equal s₁ s₂

/-- `Regset.subset`. -/
abbrev subset (s₁ s₂ : t) : Bool := FSetAVLplus.subset s₁ s₂

/-- `Regset.fold`. -/
abbrev fold (f : elt → A → A) (s : t) (init : A) : A :=
  FSetAVLplus.fold f s init

/-- `Regset.for_all`. -/
abbrev for_all (p : elt → Bool) (s : t) : Bool := FSetAVLplus.for_all p s

/-- `Regset.exists_`. -/
abbrev exists_ (p : elt → Bool) (s : t) : Bool := FSetAVLplus.exists_ p s

/-- `Regset.filter`. -/
abbrev filter (p : elt → Bool) (s : t) : t := FSetAVLplus.filter p s

/-- `Regset.partition`. -/
abbrev partition (p : elt → Bool) (s : t) : t × t := FSetAVLplus.partition p s

/-- `Regset.cardinal`. -/
abbrev cardinal (s : t) : Nat := FSetAVLplus.cardinal s

/-- `Regset.elements`. -/
abbrev elements (s : t) : List elt := FSetAVLplus.elements s

/-- `Regset.choose`. -/
abbrev choose (s : t) : Option elt := FSetAVLplus.choose s

/-- `Regset.min_elt`. -/
abbrev min_elt (s : t) : Option elt := FSetAVLplus.min_elt s

/-- `Regset.max_elt`. -/
abbrev max_elt (s : t) : Option elt := FSetAVLplus.max_elt s

/-- `Regset.compat_bool`. -/
abbrev compat_bool (p : elt → Bool) : Prop := FSetAVLplus.compat_bool p

theorem In_1 {x y : elt} {s : t} : x = y → In x s → In y s :=
  FSetAVLplus.In_1

theorem eq_refl (s : t) : Equal s s := FSetAVLplus.eq_refl s

theorem eq_sym {s₁ s₂ : t} : Equal s₁ s₂ → Equal s₂ s₁ :=
  FSetAVLplus.eq_sym

theorem eq_trans {s₁ s₂ s₃ : t} :
    Equal s₁ s₂ → Equal s₂ s₃ → Equal s₁ s₃ :=
  FSetAVLplus.eq_trans

abbrev eq_dec (s₁ s₂ : t) : Decidable (Equal s₁ s₂) :=
  FSetAVLplus.eq_dec s₁ s₂

theorem mem_1 {x : elt} {s : t} : In x s → mem x s = true := FSetAVLplus.mem_1
theorem mem_2 {x : elt} {s : t} : mem x s = true → In x s := FSetAVLplus.mem_2

theorem equal_1 {s₁ s₂ : t} : Equal s₁ s₂ → equal s₁ s₂ = true :=
  FSetAVLplus.equal_1

theorem equal_2 {s₁ s₂ : t} : equal s₁ s₂ = true → Equal s₁ s₂ :=
  FSetAVLplus.equal_2

theorem subset_1 {s₁ s₂ : t} : Subset s₁ s₂ → subset s₁ s₂ = true :=
  FSetAVLplus.subset_1

theorem subset_2 {s₁ s₂ : t} : subset s₁ s₂ = true → Subset s₁ s₂ :=
  FSetAVLplus.subset_2

theorem empty_1 : Empty empty := FSetAVLplus.empty_1

theorem is_empty_1 {s : t} : Empty s → is_empty s = true := FSetAVLplus.is_empty_1
theorem is_empty_2 {s : t} : is_empty s = true → Empty s := FSetAVLplus.is_empty_2

theorem add_1 {x y : elt} {s : t} : x = y → In y (add x s) := FSetAVLplus.add_1
theorem add_2 {x y : elt} {s : t} : In y s → In y (add x s) := FSetAVLplus.add_2
theorem add_3 {x y : elt} {s : t} : x ≠ y → In y (add x s) → In y s :=
  FSetAVLplus.add_3

theorem remove_1 {x y : elt} {s : t} : x = y → ¬ In y (remove x s) :=
  FSetAVLplus.remove_1

theorem remove_2 {x y : elt} {s : t} : x ≠ y → In y s → In y (remove x s) :=
  FSetAVLplus.remove_2

theorem remove_3 {x y : elt} {s : t} : In y (remove x s) → In y s :=
  FSetAVLplus.remove_3

theorem singleton_1 {x y : elt} : In y (singleton x) → x = y :=
  FSetAVLplus.singleton_1

theorem singleton_2 {x y : elt} : x = y → In y (singleton x) :=
  FSetAVLplus.singleton_2

theorem union_1 {x : elt} {s₁ s₂ : t} : In x (union s₁ s₂) → In x s₁ ∨ In x s₂ :=
  FSetAVLplus.union_1

theorem union_2 {x : elt} {s₁ s₂ : t} : In x s₁ → In x (union s₁ s₂) :=
  FSetAVLplus.union_2

theorem union_3 {x : elt} {s₁ s₂ : t} : In x s₂ → In x (union s₁ s₂) :=
  FSetAVLplus.union_3

theorem inter_1 {x : elt} {s₁ s₂ : t} : In x (inter s₁ s₂) → In x s₁ :=
  FSetAVLplus.inter_1

theorem inter_2 {x : elt} {s₁ s₂ : t} : In x (inter s₁ s₂) → In x s₂ :=
  FSetAVLplus.inter_2

theorem inter_3 {x : elt} {s₁ s₂ : t} : In x s₁ → In x s₂ → In x (inter s₁ s₂) :=
  FSetAVLplus.inter_3

theorem diff_1 {x : elt} {s₁ s₂ : t} : In x (diff s₁ s₂) → In x s₁ :=
  FSetAVLplus.diff_1

theorem diff_2 {x : elt} {s₁ s₂ : t} : In x (diff s₁ s₂) → ¬ In x s₂ :=
  FSetAVLplus.diff_2

theorem diff_3 {x : elt} {s₁ s₂ : t} : In x s₁ → ¬ In x s₂ → In x (diff s₁ s₂) :=
  FSetAVLplus.diff_3

theorem fold_1 (f : elt → A → A) (s : t) (init : A) :
    fold f s init = (elements s).foldl (fun acc x => f x acc) init :=
  FSetAVLplus.fold_1 f s init

theorem cardinal_1 (s : t) : cardinal s = (elements s).length :=
  FSetAVLplus.cardinal_1 s

theorem filter_1 {p : elt → Bool} {x : elt} {s : t} : compat_bool p →
    In x (filter p s) → In x s := by
  exact FSetAVLplus.filter_1 (A := reg) (p := p) (x := x) (s := s)

theorem filter_2 {p : elt → Bool} {x : elt} {s : t} : compat_bool p →
    In x (filter p s) → p x = true := by
  exact FSetAVLplus.filter_2 (A := reg) (p := p) (x := x) (s := s)

theorem filter_3 {p : elt → Bool} {x : elt} {s : t} : compat_bool p →
    In x s → p x = true → In x (filter p s) := by
  exact FSetAVLplus.filter_3 (A := reg) (p := p) (x := x) (s := s)

theorem for_all_1 {p : elt → Bool} {s : t} : compat_bool p →
    For_all (fun x => p x = true) s → for_all p s = true := by
  exact FSetAVLplus.for_all_1 (A := reg) (p := p) (s := s)

theorem for_all_2 {p : elt → Bool} {s : t} : compat_bool p →
    for_all p s = true → For_all (fun x => p x = true) s := by
  exact FSetAVLplus.for_all_2 (A := reg) (p := p) (s := s)

theorem exists_1 {p : elt → Bool} {s : t} : compat_bool p →
    Exists (fun x => p x = true) s → exists_ p s = true := by
  exact FSetAVLplus.exists_1 (A := reg) (p := p) (s := s)

theorem exists_2 {p : elt → Bool} {s : t} : compat_bool p →
    exists_ p s = true → Exists (fun x => p x = true) s := by
  exact FSetAVLplus.exists_2 (A := reg) (p := p) (s := s)

theorem partition_1 {p : elt → Bool} {s : t} : compat_bool p →
    Equal (partition p s).1 (filter p s) := by
  intro h
  exact FSetAVLplus.partition_1 (A := reg) h s

theorem partition_2 {p : elt → Bool} {s : t} : compat_bool p →
    Equal (partition p s).2 (filter (fun x => !p x) s) := by
  intro h
  exact FSetAVLplus.partition_2 (A := reg) h s

theorem elements_1 {x : elt} {s : t} : In x s → x ∈ elements s :=
  FSetAVLplus.elements_1

theorem elements_2 {x : elt} {s : t} : x ∈ elements s → In x s :=
  FSetAVLplus.elements_2

theorem elements_3w (s : t) : (elements s).Nodup := FSetAVLplus.elements_3w s

theorem elements_3 (s : t) : (elements s).Pairwise Pos.lt :=
  FSetAVLplus.elements_3 s

theorem choose_1 {s : t} {x : elt} : choose s = some x → In x s :=
  FSetAVLplus.choose_1

theorem choose_2 {s : t} : choose s = none → Empty s := FSetAVLplus.choose_2

theorem choose_3 {s₁ s₂ : t} {x y : elt} :
    choose s₁ = some x → choose s₂ = some y → Equal s₁ s₂ → x = y :=
  FSetAVLplus.choose_3

theorem min_elt_1 {s : t} {x : elt} : min_elt s = some x → In x s :=
  FSetAVLplus.min_elt_1

theorem min_elt_2 {s : t} {x y : elt} :
    min_elt s = some x → In y s → ¬ Pos.lt y x := FSetAVLplus.min_elt_2

theorem min_elt_3 {s : t} : min_elt s = none → Empty s := FSetAVLplus.min_elt_3

theorem max_elt_1 {s : t} {x : elt} : max_elt s = some x → In x s :=
  FSetAVLplus.max_elt_1

theorem max_elt_2 {s : t} {x y : elt} :
    max_elt s = some x → In y s → ¬ Pos.lt x y := FSetAVLplus.max_elt_2

theorem max_elt_3 {s : t} : max_elt s = none → Empty s := FSetAVLplus.max_elt_3

end Regset

end LCC
