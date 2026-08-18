/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Linearize.v`.

  The pass chooses a validated enumeration of reachable LTL basic blocks,
  then flattens them into Linear code while eliminating branches that can
  use fall-through.
-/
import LCC.Backend.Kildall
import LCC.Backend.Linear
import LCC.Lib.FSetAVLplus

namespace LCC
namespace Linearize

/-! ## Reachability and block enumeration -/

/-- `Linearize.reachable_aux`. -/
def reachable_aux (f : LTL.Function) : Option (PMap.t Bool) :=
  DataflowSolver.fixpoint (σ := NodeSetForward)
    f.fn_code LTL.successors_block (fun _ reachable => reachable)
    f.fn_entrypoint true

/-- `Linearize.reachable`.  Solver failure conservatively marks every node
    reachable. -/
def reachable (f : LTL.Function) : PMap.t Bool :=
  match reachable_aux f with
  | none => PMap.init true
  | some rs => rs

/-- Constructive interface replacing CompCert's extracted, untrusted
    `enumerate_aux` parameter.  Its output remains fully validated below. -/
class EnumerationOracle : Type where
  enumerateAux : LTL.Function → PMap.t Bool → List LTL.node

/-- `Linearize.enumerate_aux`. -/
def enumerate_aux [EnumerationOracle] (f : LTL.Function)
    (reach : PMap.t Bool) : List LTL.node :=
  EnumerationOracle.enumerateAux f reach

/-- `Linearize.Nodeset.t`. -/
abbrev Nodeset := FSetAVLplus.t Pos

/-- `Linearize.nodeset_of_list`: build a set while rejecting duplicates. -/
def nodeset_of_list : List LTL.node → Nodeset → Res Nodeset
  | [], s => .ok s
  | hd :: tl, s =>
      if FSetAVLplus.mem hd s then
        .error (msg "Linearize: duplicates in enumeration")
      else
        nodeset_of_list tl (FSetAVLplus.add hd s)

/-- `Linearize.check_reachable_aux`. -/
def check_reachable_aux (reach : PMap.t Bool) (s : Nodeset)
    (ok : Bool) (pc : LTL.node) (_bb : LTL.bblock) : Bool :=
  if PMap.get pc reach then ok && FSetAVLplus.mem pc s else ok

/-- `Linearize.check_reachable`. -/
def check_reachable (f : LTL.Function) (reach : PMap.t Bool)
    (s : Nodeset) : Bool :=
  PTree.fold (check_reachable_aux reach s) f.fn_code true

/-- `Linearize.enumerate`: validate the untrusted layout heuristic. -/
def enumerate [EnumerationOracle] (f : LTL.Function) : Res (List LTL.node) := do
  let reach := reachable f
  let enum := enumerate_aux f reach
  let s ← nodeset_of_list enum FSetAVLplus.empty
  if check_reachable f reach s then
    .ok enum
  else
    .error (msg "Linearize: wrong enumeration")

/-! ## Translation from LTL to Linear -/

/-- `Linearize.starts_with`: whether code begins with the given label,
    ignoring a prefix consisting only of other labels. -/
def starts_with (lbl : Linear.label) : Linear.code → Bool
  | .Llabel lbl' :: rest =>
      if lbl = lbl' then true else starts_with lbl rest
  | _ => false

/-- `Linearize.add_branch`: insert a jump unless the target is already the
    fall-through label. -/
def add_branch (succ : Linear.label) (k : Linear.code) : Linear.code :=
  if starts_with succ k then k else .Lgoto succ :: k

/-- `Linearize.linearize_block`. -/
def linearize_block : LTL.bblock → Linear.code → Linear.code
  | [], k => k
  | .Lop op args res :: rest, k =>
      .Lop op args res :: linearize_block rest k
  | .Lload chunk addr args dst :: rest, k =>
      .Lload chunk addr args dst :: linearize_block rest k
  | .Lgetstack sl ofs ty dst :: rest, k =>
      .Lgetstack sl ofs ty dst :: linearize_block rest k
  | .Lsetstack src sl ofs ty :: rest, k =>
      .Lsetstack src sl ofs ty :: linearize_block rest k
  | .Lstore chunk addr args src :: rest, k =>
      .Lstore chunk addr args src :: linearize_block rest k
  | .Lcall sig ros :: rest, k =>
      .Lcall sig ros :: linearize_block rest k
  | .Ltailcall sig ros :: _, k => .Ltailcall sig ros :: k
  | .Lbuiltin ef args res :: rest, k =>
      .Lbuiltin ef args res :: linearize_block rest k
  | .Lbranch succ :: _, k => add_branch succ k
  | .Lcond cond args ifso ifnot :: _, k =>
      if starts_with ifso k then
        .Lcond (negate_condition cond) args ifnot :: add_branch ifso k
      else
        .Lcond cond args ifso :: add_branch ifnot k
  | .Ljumptable arg table :: _, k => .Ljumptable arg table :: k
  | .Lreturn :: _, k => .Lreturn :: k

/-- `Linearize.linearize_node`. -/
def linearize_node (f : LTL.Function) (pc : LTL.node)
    (k : Linear.code) : Linear.code :=
  match PTree.get pc f.fn_code with
  | none => k
  | some block => .Llabel pc :: linearize_block block k

/-- `Linearize.linearize_body`. -/
def linearize_body (f : LTL.Function) (enum : List LTL.node) : Linear.code :=
  enum.foldr (linearize_node f) []

/-! ## Pass entry points -/

/-- `Linearize.transf_function`. -/
def transf_function [EnumerationOracle] (f : LTL.Function) :
    Res Linear.Function := do
  let enum ← enumerate f
  return Linear.Function.mk f.fn_sig f.fn_stacksize
    (add_branch f.fn_entrypoint (linearize_body f enum))

/-- `Linearize.transf_fundef`. -/
def transf_fundef [EnumerationOracle] (fd : LTL.fundef) :
    Res Linear.fundef :=
  transf_partial_fundef transf_function fd

/-- `Linearize.transf_program`. -/
def transf_program [EnumerationOracle] (p : LTL.program) :
    Res Linear.program :=
  transform_partial_program transf_fundef p

end Linearize
end LCC
