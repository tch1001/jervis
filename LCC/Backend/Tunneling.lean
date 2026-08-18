/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Tunneling.v`.

  Branch tunneling collapses chains (and cycles) of branch-only blocks with
  a persistent union-find, then rewrites every CFG successor to its class
  representative.
-/
import LCC.Backend.LTL
import LCC.Lib.UnionFind

namespace LCC
namespace Tunneling

/-! ## Constructing branch equivalence classes -/

/-- `Tunneling.record_branch`. -/
def record_branch (uf : UF.t) (pc : LTL.node) (block : LTL.bblock) : UF.t :=
  match block with
  | .Lbranch succ :: _ => UF.union uf pc succ
  | _ => uf

/-- `Tunneling.record_branches`. -/
def record_branches (f : LTL.Function) : UF.t :=
  PTree.fold record_branch f.fn_code UF.empty

/-- State of one conditional-branch simplification pass. -/
private abbrev CondState := (LTL.code × UF.t) × Bool

/-- `Tunneling.record_cond`. -/
def record_cond (st : CondState) (pc : LTL.node)
    (block : LTL.bblock) : CondState :=
  match block with
  | .Lcond _ _ ifso ifnot :: _ =>
      let ((code, uf), _) := st
      if UF.repr uf ifso = UF.repr uf ifnot then
        ((PTree.remove pc code, UF.union uf pc ifso), true)
      else st
  | _ => st

/-- `Tunneling.record_conds_1`. -/
def record_conds_1 (cu : LTL.code × UF.t) : CondState :=
  PTree.fold record_cond cu.1 (cu, false)

/-- `Tunneling.measure_state`.  The source uses this cardinality as the
    termination measure for `record_conds`. -/
def measure_state (cu : LTL.code × UF.t) : Nat :=
  (PTree.elements cu.1).length

/-- Fuelled presentation of CompCert's well-founded `record_conds` loop.
    Every `changed = true` pass removes at least one block, so the initial
    code cardinality is a sufficient bound. -/
private def record_conds_loop : Nat → LTL.code × UF.t → UF.t
  | 0, cu => cu.2
  | fuel + 1, cu =>
      let next := record_conds_1 cu
      if next.2 then record_conds_loop fuel next.1 else next.1.2

/-- `Tunneling.record_conds`. -/
def record_conds (cu : LTL.code × UF.t) : UF.t :=
  record_conds_loop (measure_state cu + 1) cu

/-- `Tunneling.record_gotos`. -/
def record_gotos (f : LTL.Function) : UF.t :=
  record_conds (f.fn_code, record_branches f)

/-! ## Code transformation -/

/-- `Tunneling.tunnel_instr`. -/
def tunnel_instr (uf : UF.t) : LTL.Instruction → LTL.Instruction
  | .Lbranch succ => .Lbranch (UF.repr uf succ)
  | .Lcond cond args ifso ifnot =>
      let ifso' := UF.repr uf ifso
      let ifnot' := UF.repr uf ifnot
      if ifso' = ifnot' then .Lbranch ifso'
      else .Lcond cond args ifso' ifnot'
  | .Ljumptable arg table => .Ljumptable arg (table.map (UF.repr uf))
  | instr => instr

/-- `Tunneling.tunnel_block`. -/
def tunnel_block (uf : UF.t) (block : LTL.bblock) : LTL.bblock :=
  block.map (tunnel_instr uf)

/-- `Tunneling.tunnel_function`. -/
def tunnel_function (f : LTL.Function) : LTL.Function :=
  let uf := record_gotos f
  LTL.Function.mk f.fn_sig f.fn_stacksize
    (PTree.map1 (tunnel_block uf) f.fn_code)
    (UF.repr uf f.fn_entrypoint)

/-- `Tunneling.tunnel_fundef`. -/
def tunnel_fundef (fd : LTL.fundef) : LTL.fundef :=
  LCC.transf_fundef tunnel_function fd

/-- `Tunneling.tunnel_program`. -/
def tunnel_program (p : LTL.program) : LTL.program :=
  transform_program tunnel_fundef p

end Tunneling
end LCC
