/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Renumber.v`.

  This pass restores the postorder numbering preferred by Kildall's
  data-flow solver and drops CFG nodes unreachable from the entry point.
-/
import LCC.Lib.Postorder
import LCC.Backend.RTL

namespace LCC
namespace Renumber

open RTL

/-- `Renumber.renum_pc`: look up the postorder number of a CFG node.
    The `.xH` fallback is CompCert's unreachable impossible case. -/
def renum_pc (pnum : PTree.t Pos) (pc : node) : node :=
  match PTree.get pc pnum with
  | some pc' => pc'
  | none => .xH

/-- `Renumber.renum_instr`: rename all CFG successors of an instruction. -/
def renum_instr (pnum : PTree.t Pos) : Instruction → Instruction
  | .Inop succ => .Inop (renum_pc pnum succ)
  | .Iop op args res succ => .Iop op args res (renum_pc pnum succ)
  | .Iload chunk addr args res succ =>
      .Iload chunk addr args res (renum_pc pnum succ)
  | .Istore chunk addr args src succ =>
      .Istore chunk addr args src (renum_pc pnum succ)
  | .Icall sg ros args res succ =>
      .Icall sg ros args res (renum_pc pnum succ)
  | .Itailcall sg ros args => .Itailcall sg ros args
  | .Ibuiltin ef args res succ =>
      .Ibuiltin ef args res (renum_pc pnum succ)
  | .Icond cond args ifso ifnot =>
      .Icond cond args (renum_pc pnum ifso) (renum_pc pnum ifnot)
  | .Ijumptable arg table => .Ijumptable arg (table.map (renum_pc pnum))
  | .Ireturn result => .Ireturn result

/-- `Renumber.renum_node`: retain and rename a node exactly when postorder
    traversal assigned it a number. -/
def renum_node (pnum : PTree.t Pos) (code' : code) (pc : node)
    (instr : Instruction) : code :=
  match PTree.get pc pnum with
  | none => code'
  | some pc' => PTree.set pc' (renum_instr pnum instr) code'

/-- `Renumber.renum_cfg`. -/
def renum_cfg (pnum : PTree.t Pos) (cfg : code) : code :=
  PTree.fold (renum_node pnum) cfg (PTree.empty Instruction)

/-- `Renumber.transf_function`. -/
def transf_function (f : Function) : Function :=
  let pnum := Postorder.postorder (successors_map f) f.fn_entrypoint
  { fn_sig := f.fn_sig
    fn_params := f.fn_params
    fn_stacksize := f.fn_stacksize
    fn_code := renum_cfg pnum f.fn_code
    fn_entrypoint := renum_pc pnum f.fn_entrypoint }

/-- `Renumber.transf_fundef`. -/
def transf_fundef (fd : fundef) : fundef :=
  LCC.transf_fundef transf_function fd

/-- `Renumber.transf_program`. -/
def transf_program (p : program) : program :=
  transform_program transf_fundef p

end Renumber
end LCC
