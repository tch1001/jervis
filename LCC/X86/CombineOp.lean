/-
  LCC — Lean C Compiler
  Port of CompCert `x86/CombineOp.v`.
-/

import LCC.Backend.CSEdomain

namespace LCC
namespace CombineOp

open CSEdomain

/-! ## Recognition of combined conditions -/

/-- `CombineOp.combine_compimm_ne_0`. -/
def combine_compimm_ne_0 (get : valnum → Option rhs) (x : valnum) :
    Option (Condition × List valnum) :=
  match get x with
  | some (.Op (.Ocmp c) ys) => some (c, ys)
  | some (.Op (.Oandimm n) ys) => some (.Cmasknotzero n, ys)
  | some (.Op (.Oxorimm n) ys) => some (.Ccompimm .Cne n, ys)
  | _ => none

/-- `CombineOp.combine_compimm_eq_0`. -/
def combine_compimm_eq_0 (get : valnum → Option rhs) (x : valnum) :
    Option (Condition × List valnum) :=
  match get x with
  | some (.Op (.Ocmp c) ys) => some (negate_condition c, ys)
  | some (.Op (.Oandimm n) ys) => some (.Cmaskzero n, ys)
  | some (.Op (.Oxorimm n) ys) => some (.Ccompimm .Ceq n, ys)
  | _ => none

/-- `CombineOp.combine_compimm_eq_1`. -/
def combine_compimm_eq_1 (get : valnum → Option rhs) (x : valnum) :
    Option (Condition × List valnum) :=
  match get x with
  | some (.Op (.Ocmp c) ys) => some (c, ys)
  | _ => none

/-- `CombineOp.combine_compimm_ne_1`. -/
def combine_compimm_ne_1 (get : valnum → Option rhs) (x : valnum) :
    Option (Condition × List valnum) :=
  match get x with
  | some (.Op (.Ocmp c) ys) => some (negate_condition c, ys)
  | _ => none

/-- `CombineOp.combine_cond`. -/
def combine_cond (get : valnum → Option rhs) (cond : Condition)
    (args : List valnum) : Option (Condition × List valnum) :=
  match cond, args with
  | .Ccompimm .Cne n, [x] =>
      if n = I32.zero then combine_compimm_ne_0 get x
      else if n = I32.one then combine_compimm_ne_1 get x
      else none
  | .Ccompimm .Ceq n, [x] =>
      if n = I32.zero then combine_compimm_eq_0 get x
      else if n = I32.one then combine_compimm_eq_1 get x
      else none
  | .Ccompuimm .Cne n, [x] =>
      if n = I32.zero then combine_compimm_ne_0 get x
      else if n = I32.one then combine_compimm_ne_1 get x
      else none
  | .Ccompuimm .Ceq n, [x] =>
      if n = I32.zero then combine_compimm_eq_0 get x
      else if n = I32.one then combine_compimm_eq_1 get x
      else none
  | _, _ => none

/-- `CombineOp.combine_cond'`. -/
def combine_cond' (cond : Condition) (args : List valnum) : Option Bool :=
  match cond, args with
  | .Ccomp c, [x, y] => combine_comparison c x y
  | .Ccompu c, [x, y] => combine_comparison c x y
  | .Ccompl c, [x, y] => combine_comparison c x y
  | .Ccomplu c, [x, y] => combine_comparison c x y
  | _, _ => none

/-! ## Recognition of combined addressing modes -/

/-- `CombineOp.combine_addr_32`. -/
def combine_addr_32 (get : valnum → Option rhs) (addr : Addressing)
    (args : List valnum) : Option (Addressing × List valnum) :=
  match addr, args with
  | .Aindexed n, [x] =>
      match get x with
      | some (.Op (.Olea a) ys) =>
          match offset_addressing a n with
          | some a' => some (a', ys)
          | none => none
      | _ => none
  | _, _ => none

/-- `CombineOp.combine_addr_64`. -/
def combine_addr_64 (get : valnum → Option rhs) (addr : Addressing)
    (args : List valnum) : Option (Addressing × List valnum) :=
  match addr, args with
  | .Aindexed n, [x] =>
      match get x with
      | some (.Op (.Oleal a) ys) =>
          match offset_addressing a n with
          | some a' => some (a', ys)
          | none => none
      | _ => none
  | _, _ => none

/-- `CombineOp.combine_addr`. -/
def combine_addr (get : valnum → Option rhs) (addr : Addressing)
    (args : List valnum) : Option (Addressing × List valnum) :=
  if Archi.ptr64 then combine_addr_64 get addr args
  else combine_addr_32 get addr args

/-! ## Recognition of combined operations -/

/-- `CombineOp.combine_op`. -/
def combine_op (get : valnum → Option rhs) (op : Operation)
    (args : List valnum) : Option (Operation × List valnum) :=
  match op, args with
  | .Olea addr, _ =>
      match combine_addr_32 get addr args with
      | some (addr', args') => some (.Olea addr', args')
      | none => none
  | .Oleal addr, _ =>
      match combine_addr_64 get addr args with
      | some (addr', args') => some (.Oleal addr', args')
      | none => none
  | .Oandimm n, [x] =>
      match get x with
      | some (.Op (.Oandimm m) ys) => some (.Oandimm (I32.and m n), ys)
      | _ => none
  | .Oorimm n, [x] =>
      match get x with
      | some (.Op (.Oorimm m) ys) => some (.Oorimm (I32.or m n), ys)
      | _ => none
  | .Oxorimm n, [x] =>
      match get x with
      | some (.Op (.Oxorimm m) ys) => some (.Oxorimm (I32.xor m n), ys)
      | _ => none
  | .Oandlimm n, [x] =>
      match get x with
      | some (.Op (.Oandlimm m) ys) => some (.Oandlimm (I64.and m n), ys)
      | _ => none
  | .Oorlimm n, [x] =>
      match get x with
      | some (.Op (.Oorlimm m) ys) => some (.Oorlimm (I64.or m n), ys)
      | _ => none
  | .Oxorlimm n, [x] =>
      match get x with
      | some (.Op (.Oxorlimm m) ys) => some (.Oxorlimm (I64.xor m n), ys)
      | _ => none
  | .Ocmp cond, _ =>
      match combine_cond' cond args with
      | some b =>
          some ((if b then .Ointconst I32.one else .Ointconst I32.zero), [])
      | none =>
          match combine_cond get cond args with
          | some (cond', args') => some (.Ocmp cond', args')
          | none => none
  | .Osel cond ty, x :: y :: condArgs =>
      match combine_cond' cond condArgs with
      | some b => some (.Omove, [if b then x else y])
      | none =>
          if x = y then some (.Omove, [x])
          else
            match combine_cond get cond condArgs with
            | some (cond', args') => some (.Osel cond' ty, x :: y :: args')
            | none => none
  | _, _ => none

end CombineOp
end LCC
