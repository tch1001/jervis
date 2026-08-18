/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Allocation.v`.

  The untrusted allocator is exposed through `RegallocOracle`; every result
  is checked by the executable validator below before it can be returned.
-/
import LCC.Backend.Liveness
import LCC.Backend.RTLtyping
import LCC.Backend.LTL
import LCC.Lib.FSetAVLplus

namespace LCC
namespace Allocation

open Typ Xtype Loc Slot Rpair BuiltinArg BuiltinRes

/-! ## Structural checks -/

inductive move : Type where
  | MV (src dst : loc)
  | MVmakelong (src1 src2 dst : mreg)
  | MVlowlong (src dst : mreg)
  | MVhighlong (src dst : mreg)
  deriving DecidableEq

abbrev moves := List move

inductive block_shape : Type where
  | BSnop (mv : moves) (s : RTL.node)
  | BSmove (src dst : reg) (mv : moves) (s : RTL.node)
  | BSmakelong (src1 src2 dst : reg) (mv : moves) (s : RTL.node)
  | BSlowlong (src dst : reg) (mv : moves) (s : RTL.node)
  | BShighlong (src dst : reg) (mv : moves) (s : RTL.node)
  | BSop (op : Operation) (args : List reg) (res : reg)
      (mv1 : moves) (args' : List mreg) (res' : mreg)
      (mv2 : moves) (s : RTL.node)
  | BSopdead (op : Operation) (args : List reg) (res : reg)
      (mv : moves) (s : RTL.node)
  | BSload (chunk : MemoryChunk) (addr : Addressing)
      (args : List reg) (dst : reg)
      (mv1 : moves) (args' : List mreg) (dst' : mreg)
      (mv2 : moves) (s : RTL.node)
  | BSloaddead (chunk : MemoryChunk) (addr : Addressing)
      (args : List reg) (dst : reg) (mv : moves) (s : RTL.node)
  | BSload2 (addr1 addr2 : Addressing) (args : List reg) (dst : reg)
      (mv1 : moves) (args1' : List mreg) (dst1' : mreg)
      (mv2 : moves) (args2' : List mreg) (dst2' : mreg)
      (mv3 : moves) (s : RTL.node)
  | BSload2_1 (addr : Addressing) (args : List reg) (dst : reg)
      (mv1 : moves) (args' : List mreg) (dst' : mreg)
      (mv2 : moves) (s : RTL.node)
  | BSload2_2 (addr addr' : Addressing) (args : List reg) (dst : reg)
      (mv1 : moves) (args' : List mreg) (dst' : mreg)
      (mv2 : moves) (s : RTL.node)
  | BSstore (chunk : MemoryChunk) (addr : Addressing)
      (args : List reg) (src : reg)
      (mv1 : moves) (args' : List mreg) (src' : mreg) (s : RTL.node)
  | BSstore2 (addr1 addr2 : Addressing) (args : List reg) (src : reg)
      (mv1 : moves) (args1' : List mreg) (src1' : mreg)
      (mv2 : moves) (args2' : List mreg) (src2' : mreg) (s : RTL.node)
  | BScall (sg : Signature) (ros : Sum reg Ident)
      (args : List reg) (res : reg) (mv1 : moves)
      (ros' : Sum mreg Ident) (mv2 : moves) (s : RTL.node)
  | BStailcall (sg : Signature) (ros : Sum reg Ident)
      (args : List reg) (mv1 : moves) (ros' : Sum mreg Ident)
  | BSbuiltin (ef : ExternalFunction) (args : List (BuiltinArg reg))
      (res : BuiltinRes reg) (mv1 : moves)
      (args' : List (BuiltinArg loc)) (res' : BuiltinRes mreg)
      (mv2 : moves) (s : RTL.node)
  | BScond (cond : Condition) (args : List reg)
      (mv : moves) (args' : List mreg) (s1 s2 : RTL.node)
  | BSjumptable (arg : reg) (mv : moves) (arg' : mreg)
      (tbl : List RTL.node)
  | BSreturn (arg : Option reg) (mv : moves)

inductive operation_kind {A : Type} : Operation → List A → Type where
  | operation_Omove (arg : A) : operation_kind .Omove [arg]
  | operation_Omakelong (arg1 arg2 : A) :
      operation_kind .Omakelong [arg1, arg2]
  | operation_Olowlong (arg : A) : operation_kind .Olowlong [arg]
  | operation_Ohighlong (arg : A) : operation_kind .Ohighlong [arg]
  | operation_other (op : Operation) (args : List A) : operation_kind op args

def classify_operation {A : Type} (op : Operation) (args : List A) :
    operation_kind op args :=
  match op, args with
  | .Omove, [arg] => .operation_Omove arg
  | .Omakelong, [arg1, arg2] => .operation_Omakelong arg1 arg2
  | .Olowlong, [arg] => .operation_Olowlong arg
  | .Ohighlong, [arg] => .operation_Ohighlong arg
  | op, args => .operation_other op args

def extract_moves (accu : moves) : LTL.bblock → moves × LTL.bblock
  | .Lgetstack sl ofs ty dst :: b' =>
      extract_moves (.MV (.S sl ofs ty) (.R dst) :: accu) b'
  | .Lsetstack src sl ofs ty :: b' =>
      extract_moves (.MV (.R src) (.S sl ofs ty) :: accu) b'
  | b@(.Lop op args res :: b') =>
      match is_move_operation op args with
      | some arg => extract_moves (.MV (.R arg) (.R res) :: accu) b'
      | none => (accu.reverse, b)
  | b => (accu.reverse, b)

def extract_moves_ext (accu : moves) : LTL.bblock → moves × LTL.bblock
  | .Lgetstack sl ofs ty dst :: b' =>
      extract_moves_ext (.MV (.S sl ofs ty) (.R dst) :: accu) b'
  | .Lsetstack src sl ofs ty :: b' =>
      extract_moves_ext (.MV (.R src) (.S sl ofs ty) :: accu) b'
  | b@(.Lop op args res :: b') =>
      match classify_operation op args with
      | .operation_Omove arg =>
          extract_moves_ext (.MV (.R arg) (.R res) :: accu) b'
      | .operation_Omakelong arg1 arg2 =>
          extract_moves_ext (.MVmakelong arg1 arg2 res :: accu) b'
      | .operation_Olowlong arg =>
          extract_moves_ext (.MVlowlong arg res :: accu) b'
      | .operation_Ohighlong arg =>
          extract_moves_ext (.MVhighlong arg res :: accu) b'
      | .operation_other _ _ => (accu.reverse, b)
  | b => (accu.reverse, b)

def check_succ (s : RTL.node) : LTL.bblock → Bool
  | .Lbranch s' :: _ => decide (s = s')
  | _ => false

def pair_Iop_block (op : Operation) (args : List reg) (res : reg)
    (s : RTL.node) (b : LTL.bblock) : Option block_shape :=
  let (mv1, b1) := extract_moves [] b
  match b1 with
  | .Lop op' args' res' :: b2 =>
      let (mv2, b3) := extract_moves [] b2
      if op = op' then
        if check_succ s b3 then some (.BSop op args res mv1 args' res' mv2 s)
        else none
      else none
  | _ =>
      if check_succ s b1 then some (.BSopdead op args res mv1 s) else none

def pair_instr_block (i : RTL.Instruction) (b : LTL.bblock) :
    Option block_shape :=
  match i with
  | .Inop s =>
      let (mv, b1) := extract_moves [] b
      if check_succ s b1 then some (.BSnop mv s) else none
  | .Iop op args res s =>
      match classify_operation op args with
      | .operation_Omove arg =>
          let (mv, b1) := extract_moves [] b
          if check_succ s b1 then some (.BSmove arg res mv s) else none
      | .operation_Omakelong arg1 arg2 =>
          if Archi.splitlong then
            let (mv, b1) := extract_moves [] b
            if check_succ s b1 then some (.BSmakelong arg1 arg2 res mv s) else none
          else pair_Iop_block .Omakelong [arg1, arg2] res s b
      | .operation_Olowlong arg =>
          if Archi.splitlong then
            let (mv, b1) := extract_moves [] b
            if check_succ s b1 then some (.BSlowlong arg res mv s) else none
          else pair_Iop_block .Olowlong [arg] res s b
      | .operation_Ohighlong arg =>
          if Archi.splitlong then
            let (mv, b1) := extract_moves [] b
            if check_succ s b1 then some (.BShighlong arg res mv s) else none
          else pair_Iop_block .Ohighlong [arg] res s b
      | .operation_other op' args' => pair_Iop_block op' args' res s b
  | .Iload chunk addr args dst s =>
      let (mv1, b1) := extract_moves [] b
      match b1 with
      | .Lload chunk' addr' args' dst' :: b2 =>
          if decide (chunk = .Mint64) && Archi.splitlong then
            if chunk' = .Mint32 then
              let (mv2, b3) := extract_moves [] b2
              match b3 with
              | .Lload chunk'' addr'' args'' dst'' :: b4 =>
                  let (mv3, b5) := extract_moves [] b4
                  if chunk'' = .Mint32 then
                    if addr = addr' then
                      if offset_addressing addr 4 = some addr'' then
                        if check_succ s b5 then
                          some (.BSload2 addr addr'' args dst mv1 args' dst'
                            mv2 args'' dst'' mv3 s)
                        else none
                      else none
                    else none
                  else none
              | _ =>
                  if check_succ s b3 then
                    if addr = addr' then
                      some (.BSload2_1 addr args dst mv1 args' dst' mv2 s)
                    else if offset_addressing addr 4 = some addr' then
                      some (.BSload2_2 addr addr' args dst mv1 args' dst' mv2 s)
                    else none
                  else none
            else none
          else
            let (mv2, b3) := extract_moves [] b2
            if chunk = chunk' then
              if addr = addr' then
                if check_succ s b3 then
                  some (.BSload chunk addr args dst mv1 args' dst' mv2 s)
                else none
              else none
            else none
      | _ =>
          if check_succ s b1 then some (.BSloaddead chunk addr args dst mv1 s)
          else none
  | .Istore chunk addr args src s =>
      let (mv1, b1) := extract_moves [] b
      match b1 with
      | .Lstore chunk' addr' args' src' :: b2 =>
          if decide (chunk = .Mint64) && Archi.splitlong then
            let (mv2, b3) := extract_moves [] b2
            match b3 with
            | .Lstore chunk'' addr'' args'' src'' :: b4 =>
                if chunk' = .Mint32 then
                  if chunk'' = .Mint32 then
                    if addr = addr' then
                      if offset_addressing addr 4 = some addr'' then
                        if check_succ s b4 then
                          some (.BSstore2 addr addr'' args src mv1 args' src'
                            mv2 args'' src'' s)
                        else none
                      else none
                    else none
                  else none
                else none
            | _ => none
          else
            if chunk = chunk' then
              if addr = addr' then
                if check_succ s b2 then
                  some (.BSstore chunk addr args src mv1 args' src' s)
                else none
              else none
            else none
      | _ => none
  | .Icall sg ros args res s =>
      let (mv1, b1) := extract_moves_ext [] b
      match b1 with
      | .Lcall sg' ros' :: b2 =>
          let (mv2, b3) := extract_moves_ext [] b2
          if sg = sg' then
            if check_succ s b3 then some (.BScall sg ros args res mv1 ros' mv2 s)
            else none
          else none
      | _ => none
  | .Itailcall sg ros args =>
      let (mv1, b1) := extract_moves_ext [] b
      match b1 with
      | .Ltailcall sg' ros' :: _ =>
          if sg = sg' then some (.BStailcall sg ros args mv1 ros') else none
      | _ => none
  | .Ibuiltin ef args res s =>
      let (mv1, b1) := extract_moves [] b
      match b1 with
      | .Lbuiltin ef' args' res' :: b2 =>
          let (mv2, b3) := extract_moves [] b2
          if ef = ef' then
            if check_succ s b3 then
              some (.BSbuiltin ef args res mv1 args' res' mv2 s)
            else none
          else none
      | _ => none
  | .Icond cond args s1 s2 =>
      let (mv, b1) := extract_moves [] b
      match b1 with
      | .Lcond cond' args' s1' s2' :: _ =>
          if cond = cond' then
            if s1 = s1' then
              if s2 = s2' then some (.BScond cond args mv args' s1 s2) else none
            else none
          else none
      | _ => none
  | .Ijumptable arg tbl =>
      let (mv, b1) := extract_moves [] b
      match b1 with
      | .Ljumptable arg' tbl' :: _ =>
          if tbl = tbl' then some (.BSjumptable arg mv arg' tbl) else none
      | _ => none
  | .Ireturn arg =>
      let (mv, b1) := extract_moves_ext [] b
      match b1 with
      | .Lreturn :: _ => some (.BSreturn arg mv)
      | _ => none

def pair_codes (f1 : RTL.Function) (f2 : LTL.Function) :
    PTree.t block_shape :=
  PTree.combine
    (fun opti optb => do
      let i ← opti
      let b ← optb
      pair_instr_block i b)
    f1.fn_code f2.fn_code

def pair_entrypoints (f1 : RTL.Function) (f2 : LTL.Function) : Option moves := do
  let b ← PTree.get f2.fn_entrypoint f2.fn_code
  let (mv, b1) := extract_moves_ext [] b
  if check_succ f1.fn_entrypoint b1 then some mv else none

/-! ## Sets of register/location equations -/

inductive equation_kind : Type where
  | Full
  | Low
  | High
  deriving DecidableEq

open equation_kind

structure equation : Type where
  ekind : equation_kind
  ereg : reg
  eloc : loc
  deriving DecidableEq

/-- Constructor spelling retained from the Coq record declaration. -/
def Eq (k : equation_kind) (r : reg) (l : loc) : equation := ⟨k, r, l⟩

namespace IndexedEqKind

def index : equation_kind → Pos
  | .Full => Pos.ofNat 1
  | .Low => Pos.ofNat 2
  | .High => Pos.ofNat 3

theorem index_injective : Function.Injective index := by
  intro x y
  cases x <;> cases y <;> decide

def eq (x y : equation_kind) : Decidable (x = y) := inferInstance

end IndexedEqKind

instance equationKindOrderedIndexed : OrderedIndexedType equation_kind where
  index := IndexedEqKind.index
  index_inj := IndexedEqKind.index_injective

instance orderedEqKind : OrderedType equation_kind := OrderedIndexed equation_kind

private def equationKey (q : equation) : reg × (loc × equation_kind) :=
  (q.ereg, q.eloc, q.ekind)

private theorem equationKey_injective : Function.Injective equationKey := by
  intro x y h
  cases x with
  | mk kx rx lx =>
      cases y with
      | mk ky ry ly =>
          simp only [equationKey, Prod.mk.injEq] at h
          rcases h with ⟨hr, hl, hk⟩
          cases hr
          cases hl
          cases hk
          rfl

instance orderedEquation : OrderedType equation where
  lt x y := OrderedType.lt (equationKey x) (equationKey y)
  lt_trans hxy hyz := OrderedType.lt_trans hxy hyz
  lt_not_eq h e := by
    subst e
    exact OrderedType.lt_irrefl _ h
  compare x y := OrderedType.compare (equationKey x) (equationKey y)
  compare_lt h := OrderedType.compare_lt h
  compare_eq h := equationKey_injective (OrderedType.compare_eq h)
  compare_gt h := OrderedType.compare_gt h

/- The second set uses the source file's alternate location-first order. -/
structure equation_by_loc : Type where
  val : equation
  deriving DecidableEq

private def equationLocKey (q : equation_by_loc) :
    loc × (reg × equation_kind) :=
  (q.val.eloc, q.val.ereg, q.val.ekind)

private theorem equationLocKey_injective : Function.Injective equationLocKey := by
  intro x y h
  cases x with
  | mk x =>
      cases y with
      | mk y =>
          cases x with
          | mk kx rx lx =>
              cases y with
              | mk ky ry ly =>
                  simp only [equationLocKey, Prod.mk.injEq] at h
                  rcases h with ⟨hl, hr, hk⟩
                  cases hl
                  cases hr
                  cases hk
                  rfl

instance orderedEquationByLoc : OrderedType equation_by_loc where
  lt x y := OrderedType.lt (equationLocKey x) (equationLocKey y)
  lt_trans hxy hyz := OrderedType.lt_trans hxy hyz
  lt_not_eq h e := by
    subst e
    exact OrderedType.lt_irrefl _ h
  compare x y := OrderedType.compare (equationLocKey x) (equationLocKey y)
  compare_lt h := OrderedType.compare_lt h
  compare_eq h := equationLocKey_injective (OrderedType.compare_eq h)
  compare_gt h := OrderedType.compare_gt h

namespace OrderedEquation

def eq (x y : equation) : Prop := x = y
def lt (x y : equation) : Prop := OrderedType.lt x y
def compare (x y : equation) : Ordering := OrderedType.compare x y
def eq_dec (x y : equation) : Decidable (x = y) := inferInstance
theorem eq_refl (x : equation) : eq x x := rfl
theorem eq_sym {x y : equation} : eq x y → eq y x := Eq.symm
theorem eq_trans {x y z : equation} : eq x y → eq y z → eq x z := Eq.trans
theorem lt_trans {x y z : equation} : lt x y → lt y z → lt x z :=
  OrderedType.lt_trans
theorem lt_not_eq {x y : equation} : lt x y → ¬ eq x y :=
  OrderedType.lt_not_eq

end OrderedEquation

namespace OrderedEquation'

def eq (x y : equation) : Prop := x = y
def lt (x y : equation) : Prop :=
  OrderedType.lt (equation_by_loc.mk x) (equation_by_loc.mk y)
def compare (x y : equation) : Ordering :=
  OrderedType.compare (equation_by_loc.mk x) (equation_by_loc.mk y)
def eq_dec (x y : equation) : Decidable (x = y) := inferInstance
theorem eq_refl (x : equation) : eq x x := rfl
theorem eq_sym {x y : equation} : eq x y → eq y x := Eq.symm
theorem eq_trans {x y z : equation} : eq x y → eq y z → eq x z := Eq.trans

end OrderedEquation'

namespace EqSet

abbrev t := FSetAVLplus.t equation
def In (q : equation) (s : t) : Prop := FSetAVLplus.In q s
def Equal (s1 s2 : t) : Prop := FSetAVLplus.Equal s1 s2
def Subset (s1 s2 : t) : Prop := FSetAVLplus.Subset s1 s2
def empty : t := FSetAVLplus.empty
def add (q : equation) (s : t) : t := FSetAVLplus.add q s
def remove (q : equation) (s : t) : t := FSetAVLplus.remove q s
def mem_between (low high : equation → Bool) (s : t) : Bool :=
  FSetAVLplus.mem_between low high s
def elements_between (low high : equation → Bool) (s : t) : t :=
  FSetAVLplus.elements_between low high s
def fold (f : equation → α → α) (s : t) (init : α) : α :=
  FSetAVLplus.fold f s init
def for_all (p : equation → Bool) (s : t) : Bool := FSetAVLplus.for_all p s
def for_all_between (p low high : equation → Bool) (s : t) : Bool :=
  FSetAVLplus.for_all_between p low high s
def equal (s1 s2 : t) : Bool := FSetAVLplus.equal s1 s2
def union (s1 s2 : t) : t := FSetAVLplus.union s1 s2

theorem empty_1 : ∀ q, ¬ In q empty := FSetAVLplus.in_empty
theorem add_1 {q q' : equation} {s : t} (h : q = q') : In q' (add q s) :=
  FSetAVLplus.add_1 h
theorem add_2 {q q' : equation} {s : t} (h : In q' s) : In q' (add q s) :=
  FSetAVLplus.add_2 h
theorem add_3 {q q' : equation} {s : t} (h : q ≠ q')
    (hin : In q' (add q s)) : In q' s := FSetAVLplus.add_3 h hin
theorem remove_1 {q q' : equation} {s : t} (h : q = q') :
    ¬ In q' (remove q s) := FSetAVLplus.remove_1 h
theorem remove_2 {q q' : equation} {s : t} (h : q ≠ q') (hin : In q' s) :
    In q' (remove q s) := FSetAVLplus.remove_2 h hin
theorem remove_3 {q q' : equation} {s : t} (hin : In q' (remove q s)) :
    In q' s := FSetAVLplus.remove_3 hin
theorem equal_2 {s1 s2 : t} (h : equal s1 s2 = true) : Equal s1 s2 :=
  FSetAVLplus.equal_2 h
theorem union_1 {q : equation} {s1 s2 : t} (h : In q (union s1 s2)) :
    In q s1 ∨ In q s2 := FSetAVLplus.union_1 h
theorem union_2 {q : equation} {s1 s2 : t} (h : In q s1) :
    In q (union s1 s2) := FSetAVLplus.union_2 h
theorem union_3 {q : equation} {s1 s2 : t} (h : In q s2) :
    In q (union s1 s2) := FSetAVLplus.union_3 h

end EqSet

namespace EqSet2

abbrev t := FSetAVLplus.t equation_by_loc

def wrap (q : equation) : equation_by_loc := ⟨q⟩
def In (q : equation) (s : t) : Prop := FSetAVLplus.In (wrap q) s
abbrev empty : t := FSetAVLplus.empty
def add (q : equation) (s : t) : t := FSetAVLplus.add (wrap q) s
def remove (q : equation) (s : t) : t := FSetAVLplus.remove (wrap q) s
def union (s1 s2 : t) : t := FSetAVLplus.union s1 s2
def fold (f : equation → α → α) (s : t) (init : α) : α :=
  FSetAVLplus.fold (fun q a => f q.val a) s init
def elements_between (low high : equation → Bool) (s : t) : t :=
  FSetAVLplus.elements_between (fun q => low q.val) (fun q => high q.val) s
def for_all_between (p low high : equation → Bool) (s : t) : Bool :=
  FSetAVLplus.for_all_between (fun q => p q.val)
    (fun q => low q.val) (fun q => high q.val) s

theorem empty_1 : ∀ q, ¬ In q empty := by
  intro q
  exact FSetAVLplus.in_empty (wrap q)

end EqSet2

structure eqs : Type where
  eqs1 : EqSet.t
  eqs2 : EqSet2.t
  eqs_same : ∀ q, EqSet2.In q eqs2 ↔ EqSet.In q eqs1

def empty_eqs : eqs where
  eqs1 := EqSet.empty
  eqs2 := EqSet2.empty
  eqs_same := by
    intro q
    constructor
    · exact fun h => (EqSet2.empty_1 q h).elim
    · exact fun h => (EqSet.empty_1 q h).elim

def add_equation (q : equation) (e : eqs) : eqs where
  eqs1 := EqSet.add q e.eqs1
  eqs2 := EqSet2.add q e.eqs2
  eqs_same := by
    intro q'
    constructor
    · intro h
      change FSetAVLplus.In (EqSet2.wrap q')
        (FSetAVLplus.add (EqSet2.wrap q) e.eqs2) at h
      rcases FSetAVLplus.in_add.mp h with hw | hi
      · exact EqSet.add_1 (congrArg equation_by_loc.val hw)
      · exact EqSet.add_2 ((e.eqs_same q').mp hi)
    · intro h
      change FSetAVLplus.In q' (FSetAVLplus.add q e.eqs1) at h
      change FSetAVLplus.In (EqSet2.wrap q')
        (FSetAVLplus.add (EqSet2.wrap q) e.eqs2)
      rcases FSetAVLplus.in_add.mp h with hq | hi
      · exact FSetAVLplus.in_add.mpr (Or.inl (congrArg EqSet2.wrap hq))
      · exact FSetAVLplus.in_add.mpr (Or.inr ((e.eqs_same q').mpr hi))

def remove_equation (q : equation) (e : eqs) : eqs where
  eqs1 := EqSet.remove q e.eqs1
  eqs2 := EqSet2.remove q e.eqs2
  eqs_same := by
    intro q'
    constructor
    · intro h
      change FSetAVLplus.In (EqSet2.wrap q')
        (FSetAVLplus.remove (EqSet2.wrap q) e.eqs2) at h
      rcases FSetAVLplus.in_remove.mp h with ⟨hne, hi⟩
      apply FSetAVLplus.in_remove.mpr
      exact ⟨fun hq => hne (congrArg EqSet2.wrap hq), (e.eqs_same q').mp hi⟩
    · intro h
      change FSetAVLplus.In q' (FSetAVLplus.remove q e.eqs1) at h
      rcases FSetAVLplus.in_remove.mp h with ⟨hne, hi⟩
      change FSetAVLplus.In (EqSet2.wrap q')
        (FSetAVLplus.remove (EqSet2.wrap q) e.eqs2)
      apply FSetAVLplus.in_remove.mpr
      refine ⟨?_, (e.eqs_same q').mpr hi⟩
      intro hw
      exact hne (congrArg equation_by_loc.val hw)

def select_reg_l (r : reg) (q : equation) : Bool := decide (Pos.le r q.ereg)
def select_reg_h (r : reg) (q : equation) : Bool := decide (Pos.le q.ereg r)

def reg_unconstrained (r : reg) (e : eqs) : Bool :=
  !(EqSet.mem_between (select_reg_l r) (select_reg_h r) e.eqs1)

def select_loc_l (l : loc) (q : equation) : Bool :=
  match OrderedLoc.compare q.eloc (OrderedLoc.diff_low_bound l) with
  | .lt => false
  | _ => true

def select_loc_h (l : loc) (q : equation) : Bool :=
  match OrderedLoc.compare q.eloc (OrderedLoc.diff_high_bound l) with
  | .gt => false
  | _ => true

def loc_unconstrained (l : loc) (e : eqs) : Bool :=
  !(FSetAVLplus.mem_between
      (fun q : equation_by_loc => select_loc_l l q.val)
      (fun q : equation_by_loc => select_loc_h l q.val) e.eqs2)

def reg_loc_unconstrained (r : reg) (l : loc) (e : eqs) : Bool :=
  reg_unconstrained r e && loc_unconstrained l e

def subst_reg (r1 r2 : reg) (e : eqs) : eqs :=
  EqSet.fold
    (fun q e => add_equation ⟨q.ekind, r2, q.eloc⟩ (remove_equation q e))
    (EqSet.elements_between (select_reg_l r1) (select_reg_h r1) e.eqs1) e

def subst_reg_kind (r1 : reg) (k1 : equation_kind)
    (r2 : reg) (k2 : equation_kind) (e : eqs) : eqs :=
  EqSet.fold
    (fun q e =>
      if q.ekind = k1 then
        add_equation ⟨k2, r2, q.eloc⟩ (remove_equation q e)
      else e)
    (EqSet.elements_between (select_reg_l r1) (select_reg_h r1) e.eqs1) e

def subst_loc (l1 l2 : loc) (e : eqs) : Option eqs :=
  EqSet2.fold
    (fun q oe => do
      let e' ← oe
      if l1 = q.eloc then
        some (add_equation ⟨q.ekind, q.ereg, l2⟩ (remove_equation q e'))
      else none)
    (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) e.eqs2)
    (some e)

def subst_loc_part (l1 l2 : loc) (k : equation_kind) (e : eqs) : Option eqs :=
  EqSet2.fold
    (fun q oe => do
      let e' ← oe
      if l1 = q.eloc then
        if q.ekind = k then
          some (add_equation ⟨.Full, q.ereg, l2⟩ (remove_equation q e'))
        else none
      else none)
    (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) e.eqs2)
    (some e)

def subst_loc_pair (l1 l2 l2' : loc) (e : eqs) : Option eqs :=
  EqSet2.fold
    (fun q oe => do
      let e' ← oe
      if l1 = q.eloc then
        if q.ekind = .Full then
          some (add_equation ⟨.High, q.ereg, l2⟩
            (add_equation ⟨.Low, q.ereg, l2'⟩ (remove_equation q e')))
        else none
      else none)
    (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) e.eqs2)
    (some e)

def sel_type (k : equation_kind) (ty : Typ) : Typ :=
  match k with
  | .Full => ty
  | .Low | .High => .Tint

def loc_type_compat (env : RTLtyping.regenv) (l : loc) (e : eqs) : Bool :=
  EqSet2.for_all_between
    (fun q => subtype (sel_type q.ekind (env q.ereg)) (Loc.type l))
    (select_loc_l l) (select_loc_h l) e.eqs2

def long_type_compat (env : RTLtyping.regenv) (l : loc) (e : eqs) : Bool :=
  EqSet2.for_all_between (fun q => subtype (env q.ereg) .Tlong)
    (select_loc_l l) (select_loc_h l) e.eqs2

def add_equations : List reg → List mreg → eqs → Option eqs
  | [], [], e => some e
  | r :: rl, m :: ml, e =>
      add_equations rl ml (add_equation ⟨.Full, r, .R m⟩ e)
  | _, _, _ => none

def add_equations_args : List reg → List Typ → List (Rpair loc) → eqs → Option eqs
  | [], [], [], e => some e
  | r :: rl, _ty :: tyl, .One l :: ll, e =>
      add_equations_args rl tyl ll (add_equation ⟨.Full, r, l⟩ e)
  | r :: rl, .Tlong :: tyl, .Twolong l1 l2 :: ll, e =>
      if Archi.ptr64 then none
      else add_equations_args rl tyl ll
        (add_equation ⟨.Low, r, l2⟩ (add_equation ⟨.High, r, l1⟩ e))
  | _, _, _, _ => none

def add_equations_res (r : reg) (ty : Typ) (p : Rpair mreg)
    (e : eqs) : Option eqs :=
  match p, ty with
  | .One mr, _ => some (add_equation ⟨.Full, r, .R mr⟩ e)
  | .Twolong mr1 mr2, .Tlong =>
      if Archi.ptr64 then none
      else some (add_equation ⟨.Low, r, .R mr2⟩
        (add_equation ⟨.High, r, .R mr1⟩ e))
  | _, _ => none

def remove_equations_res (r : reg) (p : Rpair mreg)
    (e : eqs) : Option eqs :=
  match p with
  | .One mr => some (remove_equation ⟨.Full, r, .R mr⟩ e)
  | .Twolong mr1 mr2 =>
      if mr2 = mr1 then none
      else some (remove_equation ⟨.Low, r, .R mr2⟩
        (remove_equation ⟨.High, r, .R mr1⟩ e))

def add_equation_ros (ros : Sum reg Ident) (ros' : Sum mreg Ident)
    (e : eqs) : Option eqs :=
  match ros, ros' with
  | .inl r, .inl mr => some (add_equation ⟨.Full, r, .R mr⟩ e)
  | .inr id, .inr id' => if id = id' then some e else none
  | _, _ => none

def add_equations_builtin_arg (env : RTLtyping.regenv) :
    BuiltinArg reg → BuiltinArg loc → eqs → Option eqs
  | .BA r, .BA l, e => some (add_equation ⟨.Full, r, l⟩ e)
  | .BA r, .BA_splitlong (.BA lhi) (.BA llo), e =>
      if env r = .Tlong then
        if Archi.splitlong then
          some (add_equation ⟨.Low, r, llo⟩
            (add_equation ⟨.High, r, lhi⟩ e))
        else none
      else none
  | .BA_int n, .BA_int n', e => if n = n' then some e else none
  | .BA_long n, .BA_long n', e => if n = n' then some e else none
  | .BA_float f, .BA_float f', e => if f = f' then some e else none
  | .BA_single f, .BA_single f', e => if f = f' then some e else none
  | .BA_loadstack chunk ofs, .BA_loadstack chunk' ofs', e =>
      if chunk = chunk' then if ofs = ofs' then some e else none else none
  | .BA_addrstack ofs, .BA_addrstack ofs', e =>
      if ofs = ofs' then some e else none
  | .BA_loadglobal chunk id ofs, .BA_loadglobal chunk' id' ofs', e =>
      if chunk = chunk' then
        if id = id' then if ofs = ofs' then some e else none else none
      else none
  | .BA_addrglobal id ofs, .BA_addrglobal id' ofs', e =>
      if id = id' then if ofs = ofs' then some e else none else none
  | .BA_splitlong hi lo, .BA_splitlong hi' lo', e => do
      let e1 ← add_equations_builtin_arg env hi hi' e
      add_equations_builtin_arg env lo lo' e1
  | .BA_addptr a1 a2, .BA_addptr a1' a2', e => do
      let e1 ← add_equations_builtin_arg env a1 a1' e
      add_equations_builtin_arg env a2 a2' e1
  | _, _, _ => none

def add_equations_builtin_args (env : RTLtyping.regenv) :
    List (BuiltinArg reg) → List (BuiltinArg loc) → eqs → Option eqs
  | [], [], e => some e
  | a :: al, a' :: al', e => do
      let e1 ← add_equations_builtin_arg env a a' e
      add_equations_builtin_args env al al' e1
  | _, _, _ => none

def add_equations_debug_args (env : RTLtyping.regenv) :
    List (BuiltinArg reg) → List (BuiltinArg loc) → eqs → Option eqs
  | _, [], e => some e
  | a :: al, args'@(a' :: al'), e =>
      match add_equations_builtin_arg env a a' e with
      | none => add_equations_debug_args env al args' e
      | some e1 => add_equations_debug_args env al al' e1
  | _, _, _ => none

def remove_equations_builtin_res (env : RTLtyping.regenv)
    (res : BuiltinRes reg) (res' : BuiltinRes mreg) (e : eqs) : Option eqs :=
  match res, res' with
  | .BR r, .BR r' => some (remove_equation ⟨.Full, r, .R r'⟩ e)
  | .BR r, .BR_splitlong (.BR rhi) (.BR rlo) =>
      if env r = .Tlong then
        if rhi = rlo then none
        else some (remove_equation ⟨.Low, r, .R rlo⟩
          (remove_equation ⟨.High, r, .R rhi⟩ e))
      else none
  | .BR_none, .BR_none => some e
  | _, _ => none

def can_undef : List mreg → eqs → Bool
  | [], _ => true
  | m :: ml, e => loc_unconstrained (.R m) e && can_undef ml e

def can_undef_except (l : loc) : List mreg → eqs → Bool
  | [], _ => true
  | m :: ml, e =>
      (decide (l = .R m) || loc_unconstrained (.R m) e) &&
        can_undef_except l ml e

def no_caller_saves (e : eqs) : Bool :=
  EqSet.for_all
    (fun q =>
      match q.eloc with
      | .R r => is_callee_save r
      | .S .Outgoing _ _ => false
      | .S _ _ _ => true)
    e.eqs1

def compat_left (r : reg) (l : loc) (e : eqs) : Bool :=
  EqSet.for_all_between
    (fun q =>
      match q.ekind with
      | .Full => decide (l = q.eloc)
      | _ => false)
    (select_reg_l r) (select_reg_h r) e.eqs1

def compat_left2 (r : reg) (l1 l2 : loc) (e : eqs) : Bool :=
  EqSet.for_all_between
    (fun q =>
      match q.ekind with
      | .High => decide (l1 = q.eloc)
      | .Low => decide (l2 = q.eloc)
      | _ => false)
    (select_reg_l r) (select_reg_h r) e.eqs1

def ros_compatible_tailcall : Sum mreg Ident → Bool
  | .inl r => !(is_callee_save r)
  | .inr _ => true

/-! ## Validation transfer functions -/

def destroyed_by_move (src dst : loc) : List mreg :=
  match src, dst with
  | .S sl _ _, _ => LTL.destroyed_by_getstack sl
  | _, .S _ _ ty => destroyed_by_setstack ty
  | _, _ => destroyed_by_op .Omove

def well_typed_move (env : RTLtyping.regenv) (dst : loc) (e : eqs) : Bool :=
  match dst with
  | .R _ => true
  | .S _ _ _ => loc_type_compat env dst e

def track_moves (env : RTLtyping.regenv) : moves → eqs → Option eqs
  | [], e => some e
  | .MV src dst :: mv, e => do
      let e1 ← track_moves env mv e
      if can_undef_except dst (destroyed_by_move src dst) e1 then
        if well_typed_move env dst e1 then subst_loc dst src e1 else none
      else none
  | .MVmakelong src1 src2 dst :: mv, e =>
      if !Archi.ptr64 then do
        let e1 ← track_moves env mv e
        if long_type_compat env (.R dst) e1 then
          subst_loc_pair (.R dst) (.R src1) (.R src2) e1
        else none
      else none
  | .MVlowlong src dst :: mv, e =>
      if !Archi.ptr64 then do
        let e1 ← track_moves env mv e
        subst_loc_part (.R dst) (.R src) .Low e1
      else none
  | .MVhighlong src dst :: mv, e =>
      if !Archi.ptr64 then do
        let e1 ← track_moves env mv e
        subst_loc_part (.R dst) (.R src) .High e1
      else none

def transfer_use_def (args : List reg) (res : reg) (args' : List mreg)
    (res' : mreg) (undefs : List mreg) (e : eqs) : Option eqs :=
  let e1 := remove_equation ⟨.Full, res, .R res'⟩ e
  if reg_loc_unconstrained res (.R res') e1 then
    if can_undef undefs e1 then add_equations args args' e1 else none
  else none

def kind_first_word : equation_kind := if Archi.big_endian then .High else .Low
def kind_second_word : equation_kind := if Archi.big_endian then .Low else .High

def transfer_aux (f : RTL.Function) (env : RTLtyping.regenv)
    (shape : block_shape) (e : eqs) : Option eqs :=
  match shape with
  | .BSnop mv _ => track_moves env mv e
  | .BSmove src dst mv _ => track_moves env mv (subst_reg dst src e)
  | .BSmakelong src1 src2 dst mv _ =>
      let e1 := subst_reg_kind dst .High src1 .Full e
      let e2 := subst_reg_kind dst .Low src2 .Full e1
      if reg_unconstrained dst e2 then track_moves env mv e2 else none
  | .BSlowlong src dst mv _ =>
      let e1 := subst_reg_kind dst .Full src .Low e
      if reg_unconstrained dst e1 then track_moves env mv e1 else none
  | .BShighlong src dst mv _ =>
      let e1 := subst_reg_kind dst .Full src .High e
      if reg_unconstrained dst e1 then track_moves env mv e1 else none
  | .BSop op args res mv1 args' res' mv2 _ => do
      let e1 ← track_moves env mv2 e
      let e2 ← transfer_use_def args res args' res' (destroyed_by_op op) e1
      track_moves env mv1 e2
  | .BSopdead _ _ res mv _ =>
      if reg_unconstrained res e then track_moves env mv e else none
  | .BSload chunk addr args dst mv1 args' dst' mv2 _ => do
      let e1 ← track_moves env mv2 e
      let e2 ← transfer_use_def args dst args' dst'
        (destroyed_by_load chunk addr) e1
      track_moves env mv1 e2
  | .BSload2 addr addr' args dst mv1 args1' dst1' mv2 args2' dst2' mv3 _ => do
      let e1 ← track_moves env mv3 e
      let e2 := remove_equation ⟨kind_second_word, dst, .R dst2'⟩ e1
      if loc_unconstrained (.R dst2') e2 then
        if can_undef (destroyed_by_load .Mint32 addr') e2 then
          let e3 ← add_equations args args2' e2
          let e4 ← track_moves env mv2 e3
          let e5 := remove_equation ⟨kind_first_word, dst, .R dst1'⟩ e4
          if loc_unconstrained (.R dst1') e5 then
            if can_undef (destroyed_by_load .Mint32 addr) e5 then
              if reg_unconstrained dst e5 then
                let e6 ← add_equations args args1' e5
                track_moves env mv1 e6
              else none
            else none
          else none
        else none
      else none
  | .BSload2_1 addr args dst mv1 args' dst' mv2 _ => do
      let e1 ← track_moves env mv2 e
      let e2 := remove_equation ⟨kind_first_word, dst, .R dst'⟩ e1
      if reg_loc_unconstrained dst (.R dst') e2 then
        if can_undef (destroyed_by_load .Mint32 addr) e2 then
          let e3 ← add_equations args args' e2
          track_moves env mv1 e3
        else none
      else none
  | .BSload2_2 _addr addr' args dst mv1 args' dst' mv2 _ => do
      let e1 ← track_moves env mv2 e
      let e2 := remove_equation ⟨kind_second_word, dst, .R dst'⟩ e1
      if reg_loc_unconstrained dst (.R dst') e2 then
        if can_undef (destroyed_by_load .Mint32 addr') e2 then
          let e3 ← add_equations args args' e2
          track_moves env mv1 e3
        else none
      else none
  | .BSloaddead _ _ _ dst mv _ =>
      if reg_unconstrained dst e then track_moves env mv e else none
  | .BSstore chunk addr args src mv args' src' _ =>
      if can_undef (destroyed_by_store chunk addr) e then do
        let e1 ← add_equations (src :: args) (src' :: args') e
        track_moves env mv e1
      else none
  | .BSstore2 addr addr' args src mv1 args1' src1' mv2 args2' src2' _ =>
      if can_undef (destroyed_by_store .Mint32 addr') e then do
        let e1 ← add_equations args args2'
          (add_equation ⟨kind_second_word, src, .R src2'⟩ e)
        let e2 ← track_moves env mv2 e1
        if can_undef (destroyed_by_store .Mint32 addr) e2 then do
          let e3 ← add_equations args args1'
            (add_equation ⟨kind_first_word, src, .R src1'⟩ e2)
          track_moves env mv1 e3
        else none
      else none
  | .BScall sg ros args res mv1 ros' mv2 _ =>
      let args' := loc_arguments sg
      let res' := loc_result sg
      do
        let e1 ← track_moves env mv2 e
        let e2 ← remove_equations_res res res' e1
        if (regs_of_rpair res').map Loc.R |>.all
            (fun l => reg_loc_unconstrained res l e2) then
          if no_caller_saves e2 then
            let e3 ← add_equation_ros ros ros' e2
            let e4 ← add_equations_args args (proj_sig_args sg) args' e3
            track_moves env mv1 e4
          else none
        else none
  | .BStailcall sg ros args mv1 ros' =>
      let args' := loc_arguments sg
      if tailcall_is_possible sg then
        if sg.sig_res = f.fn_sig.sig_res then
          if ros_compatible_tailcall ros' then do
            let e1 ← add_equation_ros ros ros' empty_eqs
            let e2 ← add_equations_args args (proj_sig_args sg) args' e1
            track_moves env mv1 e2
          else none
        else none
      else none
  | .BSbuiltin ef args res mv1 args' res' mv2 _ => do
      let e1 ← track_moves env mv2 e
      let e2 ← remove_equations_builtin_res env res res' e1
      if (params_of_builtin_res res).all (fun r => reg_unconstrained r e2) then
        if (params_of_builtin_res res').all
            (fun mr => loc_unconstrained (.R mr) e2) then
          if can_undef (destroyed_by_builtin ef) e2 then
            let e3 ←
              match ef with
              | .EF_debug _ _ _ => add_equations_debug_args env args args' e2
              | _ => add_equations_builtin_args env args args' e2
            track_moves env mv1 e3
          else none
        else none
      else none
  | .BScond cond args mv args' _ _ =>
      if can_undef (destroyed_by_cond cond) e then do
        let e1 ← add_equations args args' e
        track_moves env mv e1
      else none
  | .BSjumptable arg mv arg' _ =>
      if can_undef destroyed_by_jumptable e then
        track_moves env mv (add_equation ⟨.Full, arg, .R arg'⟩ e)
      else none
  | .BSreturn none mv => track_moves env mv empty_eqs
  | .BSreturn (some arg) mv => do
      let arg' := loc_result f.fn_sig
      let e1 ← add_equations_res arg (proj_sig_res f.fn_sig) arg' empty_eqs
      track_moves env mv e1

def transfer (f : RTL.Function) (env : RTLtyping.regenv)
    (shapes : PTree.t block_shape) (pc : RTL.node) (after : Res eqs) : Res eqs :=
  match after with
  | .error _ => after
  | .ok e =>
      match PTree.get pc shapes with
      | none => .error [.MSG "At PC ", .POS pc, .MSG ": unmatched block"]
      | some shape =>
          match transfer_aux f env shape e with
          | none => .error
              [.MSG "At PC ", .POS pc, .MSG ": invalid register allocation"]
          | some e' => .ok e'

/-! ## Dataflow semilattice -/

namespace LEq

abbrev t := Res eqs

def eq : t → t → Prop
  | .ok a, .ok b => EqSet.Equal a.eqs1 b.eqs1
  | .error _, .error _ => True
  | _, _ => False

theorem eq_refl (x : t) : eq x x := by
  cases x with
  | ok a => exact FSetAVLplus.eq_refl a.eqs1
  | error _ => trivial

theorem eq_sym (x y : t) (h : eq x y) : eq y x := by
  cases x with
  | ok a =>
      cases y with
      | ok b => exact FSetAVLplus.eq_sym h
      | error _ => exact h.elim
  | error _ =>
      cases y with
      | ok _ => exact h.elim
      | error _ => trivial

theorem eq_trans (x y z : t) (hxy : eq x y) (hyz : eq y z) : eq x z := by
  cases x with
  | ok a =>
      cases y with
      | ok b =>
          cases z with
          | ok c => exact FSetAVLplus.eq_trans hxy hyz
          | error _ => exact hyz.elim
      | error _ => exact hxy.elim
  | error _ =>
      cases y with
      | ok _ => exact hxy.elim
      | error _ =>
          cases z with
          | ok _ => exact hyz.elim
          | error _ => trivial

def beq : t → t → Bool
  | .ok a, .ok b => EqSet.equal a.eqs1 b.eqs1
  | .error _, .error _ => true
  | _, _ => false

theorem beq_correct (x y : t) (h : beq x y = true) : eq x y := by
  cases x with
  | ok a =>
      cases y with
      | ok b => exact EqSet.equal_2 h
      | error _ => simp [beq] at h
  | error _ =>
      cases y with
      | ok _ => simp [beq] at h
      | error _ => trivial

def ge : t → t → Prop
  | .ok a, .ok b => EqSet.Subset b.eqs1 a.eqs1
  | .error _, _ => True
  | _, .error _ => False

theorem ge_refl (x y : t) (h : eq x y) : ge x y := by
  cases x with
  | ok a =>
      cases y with
      | ok b =>
          intro q hq
          exact (h q).mpr hq
      | error _ => exact h.elim
  | error _ => trivial

theorem ge_trans (x y z : t) (hxy : ge x y) (hyz : ge y z) : ge x z := by
  cases x with
  | error _ => trivial
  | ok a =>
      cases y with
      | error _ => exact hxy.elim
      | ok b =>
          cases z with
          | error _ => exact hyz.elim
          | ok c =>
              intro q hq
              exact hxy (hyz hq)

def bot : t := .ok empty_eqs

theorem ge_bot (x : t) : ge x bot := by
  cases x with
  | error _ => trivial
  | ok a =>
      intro q hq
      exact (EqSet.empty_1 q hq).elim

private def union_eqs (a b : eqs) : eqs where
  eqs1 := EqSet.union a.eqs1 b.eqs1
  eqs2 := EqSet2.union a.eqs2 b.eqs2
  eqs_same := by
    intro q
    constructor
    · intro h
      change FSetAVLplus.In (EqSet2.wrap q)
        (FSetAVLplus.union a.eqs2 b.eqs2) at h
      rcases FSetAVLplus.in_union.mp h with ha | hb
      · exact EqSet.union_2 ((a.eqs_same q).mp ha)
      · exact EqSet.union_3 ((b.eqs_same q).mp hb)
    · intro h
      rcases EqSet.union_1 h with ha | hb
      · change FSetAVLplus.In (EqSet2.wrap q)
          (FSetAVLplus.union a.eqs2 b.eqs2)
        exact FSetAVLplus.in_union.mpr (Or.inl ((a.eqs_same q).mpr ha))
      · change FSetAVLplus.In (EqSet2.wrap q)
          (FSetAVLplus.union a.eqs2 b.eqs2)
        exact FSetAVLplus.in_union.mpr (Or.inr ((b.eqs_same q).mpr hb))

def lub : t → t → t
  | .ok a, .ok b => .ok (union_eqs a b)
  | .ok _, y@(.error _) => y
  | x@(.error _), _ => x

theorem ge_lub_left (x y : t) : ge (lub x y) x := by
  cases x with
  | error _ =>
      cases y <;> trivial
  | ok a =>
      cases y with
      | error _ => trivial
      | ok b =>
          intro q hq
          exact EqSet.union_2 hq

theorem ge_lub_right (x y : t) : ge (lub x y) y := by
  cases x with
  | error _ => trivial
  | ok a =>
      cases y with
      | error _ => trivial
      | ok b =>
          intro q hq
          exact EqSet.union_3 hq

instance semiLattice : SemiLattice t where
  eq := eq
  eq_refl := eq_refl
  eq_sym := eq_sym
  eq_trans := eq_trans
  beq := beq
  beq_correct := beq_correct
  ge := ge
  ge_refl := ge_refl
  ge_trans := ge_trans
  bot := bot
  ge_bot := ge_bot
  lub := lub
  ge_lub_left := ge_lub_left
  ge_lub_right := ge_lub_right

end LEq

def successors_block_shape : block_shape → List RTL.node
  | .BSnop _ s => [s]
  | .BSmove _ _ _ s => [s]
  | .BSmakelong _ _ _ _ s => [s]
  | .BSlowlong _ _ _ s => [s]
  | .BShighlong _ _ _ s => [s]
  | .BSop _ _ _ _ _ _ _ s => [s]
  | .BSopdead _ _ _ _ s => [s]
  | .BSload _ _ _ _ _ _ _ _ s => [s]
  | .BSloaddead _ _ _ _ _ s => [s]
  | .BSload2 _ _ _ _ _ _ _ _ _ _ _ s => [s]
  | .BSload2_1 _ _ _ _ _ _ _ s => [s]
  | .BSload2_2 _ _ _ _ _ _ _ _ s => [s]
  | .BSstore _ _ _ _ _ _ _ s => [s]
  | .BSstore2 _ _ _ _ _ _ _ _ _ _ s => [s]
  | .BScall _ _ _ _ _ _ _ s => [s]
  | .BStailcall _ _ _ _ _ => []
  | .BSbuiltin _ _ _ _ _ _ _ s => [s]
  | .BScond _ _ _ _ s1 s2 => [s1, s2]
  | .BSjumptable _ _ _ tbl => tbl
  | .BSreturn _ _ => []

def analyze (f : RTL.Function) (env : RTLtyping.regenv)
    (bsh : PTree.t block_shape) : Option (PMap.t LEq.t) :=
  BackwardDataflowSolver.fixpoint_allnodes (sigma := NodeSetBackward)
    bsh successors_block_shape (transfer f env bsh)

def compat_entry : List reg → List (Rpair loc) → eqs → Bool
  | [], [], _ => true
  | r :: rl, .One l :: ll, e =>
      compat_left r l e && compat_entry rl ll e
  | r :: rl, .Twolong l1 l2 :: ll, e =>
      compat_left2 r l1 l2 e && compat_entry rl ll e
  | _, _, _ => false

def check_entrypoints_aux (rtl : RTL.Function) (ltl : LTL.Function)
    (env : RTLtyping.regenv) (e1 : eqs) : Option Unit := do
  let mv ← pair_entrypoints rtl ltl
  let e2 ← track_moves env mv e1
  if compat_entry rtl.fn_params (loc_parameters rtl.fn_sig) e2 then
    if can_undef destroyed_at_function_entry e2 then
      if rtl.fn_stacksize = ltl.fn_stacksize then
        if rtl.fn_sig = ltl.fn_sig then some () else none
      else none
    else none
  else none

def check_entrypoints (rtl : RTL.Function) (ltl : LTL.Function)
    (env : RTLtyping.regenv) (bsh : PTree.t block_shape)
    (a : PMap.t LEq.t) : Res Unit := do
  let e1 ← transfer rtl env bsh rtl.fn_entrypoint
    (PMap.get rtl.fn_entrypoint a)
  match check_entrypoints_aux rtl ltl env e1 with
  | none => .error (msg "invalid register allocation at entry point")
  | some _ => .ok ()

def check_function (rtl : RTL.Function) (ltl : LTL.Function)
    (env : RTLtyping.regenv) : Res Unit :=
  let bsh := pair_codes rtl ltl
  match analyze rtl env bsh with
  | none => .error (msg "allocation analysis diverges")
  | some a => check_entrypoints rtl ltl env bsh a

/- `regalloc` is implemented outside the verified core.  Its output is
   untrusted and accepted only after `check_function` succeeds. -/
class RegallocOracle : Type where
  regalloc : RTL.Function → Res LTL.Function

def regalloc [RegallocOracle] (f : RTL.Function) : Res LTL.Function :=
  RegallocOracle.regalloc f

def transf_function [RegallocOracle] (f : RTL.Function) : Res LTL.Function :=
  match RTLtyping.type_function f with
  | .error m => .error m
  | .ok env =>
      match regalloc f with
      | .error m => .error m
      | .ok tf => do
          let _ ← check_function f tf env
          .ok tf

def transf_fundef [RegallocOracle] (fd : RTL.fundef) : Res LTL.fundef :=
  transf_partial_fundef transf_function fd

def transf_program [RegallocOracle] (p : RTL.program) : Res LTL.program :=
  transform_partial_program transf_fundef p

end Allocation
end LCC
