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
  - `Module Regset := FSetAVL.Make(OrderedPositive)` is NOT ported: LCC has
    no `FSetAVL` equivalent yet.
    TODO(fset): port finite sets of positives when a client (e.g. Liveness)
    needs them.
-/
import LCC.Lib.Maps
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

end LCC
