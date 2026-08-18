/-
  LCC — Lean C Compiler
  Port of CompCert `backend/CleanupLabels.v`.
-/
import LCC.Backend.Linear
import LCC.Lib.FSetAVLplus

namespace LCC
namespace CleanupLabels

/-- `CleanupLabels.Labelset.t`. -/
abbrev Labelset := FSetAVLplus.t Linear.label

/-- `CleanupLabels.add_label_branched_to`. -/
def add_label_branched_to (labels : Labelset) :
    Linear.Instruction → Labelset
  | .Lgoto lbl => FSetAVLplus.add lbl labels
  | .Lcond _ _ lbl => FSetAVLplus.add lbl labels
  | .Ljumptable _ table => table.foldr FSetAVLplus.add labels
  | _ => labels

/-- `CleanupLabels.labels_branched_to`. -/
def labels_branched_to (c : Linear.code) : Labelset :=
  c.foldl add_label_branched_to FSetAVLplus.empty

/-- `CleanupLabels.remove_unused`. -/
def remove_unused (branchedTo : Labelset) (instr : Linear.Instruction)
    (k : Linear.code) : Linear.code :=
  match instr with
  | .Llabel lbl =>
      if FSetAVLplus.mem lbl branchedTo then instr :: k else k
  | _ => instr :: k

/-- `CleanupLabels.remove_unused_labels`. -/
def remove_unused_labels (branchedTo : Labelset) (c : Linear.code) :
    Linear.code :=
  c.foldr (remove_unused branchedTo) []

/-- `CleanupLabels.cleanup_labels`. -/
def cleanup_labels (c : Linear.code) : Linear.code :=
  remove_unused_labels (labels_branched_to c) c

/-- `CleanupLabels.transf_function`. -/
def transf_function (f : Linear.Function) : Linear.Function :=
  Linear.Function.mk f.fn_sig f.fn_stacksize (cleanup_labels f.fn_code)

/-- `CleanupLabels.transf_fundef`. -/
def transf_fundef (fd : Linear.fundef) : Linear.fundef :=
  LCC.transf_fundef transf_function fd

/-- `CleanupLabels.transf_program`. -/
def transf_program (p : Linear.program) : Linear.program :=
  transform_program transf_fundef p

end CleanupLabels
end LCC
