/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Tailcall.v`.

  The pass recognizes calls whose continuation is a short chain of no-ops
  and register moves ending in a compatible return, then turns those calls
  into RTL tail calls when the calling convention permits it.
-/
import LCC.Backend.RTL
import LCC.Backend.Conventions

namespace LCC
namespace Tailcall

open RTL

/-- `Tailcall.is_return`: bounded recognition of a no-op/move chain ending
    in a return of `rret` (or a void return). -/
def is_return : Nat → Function → node → reg → Bool
  | 0, _, _, _ => false
  | n + 1, f, pc, rret =>
      match PTree.get pc f.fn_code with
      | some (.Ireturn none) => true
      | some (.Ireturn (some r)) => decide (r = rret)
      | some (.Inop succ) => is_return n f succ rret
      | some (.Iop op args dst succ) =>
          match is_move_operation op args with
          | none => false
          | some src =>
              if rret = src then is_return n f succ dst else false
      | _ => false

/-- `Tailcall.niter`: maximum recognized continuation length. -/
def niter : Nat := 5

/-- `Tailcall.transf_instr`: rewrite eligible call instructions. -/
def transf_instr (f : Function) (_pc : node) (instr : Instruction) :
    Instruction :=
  match instr with
  | .Icall sig ros args res succ =>
      if is_return niter f succ res &&
          tailcall_is_possible sig &&
          decide (sig.sig_res = f.fn_sig.sig_res) then
        .Itailcall sig ros args
      else
        instr
  | _ => instr

/-- `Tailcall.transf_function`: functions with an empty stack block and a
    fixed-arity signature are eligible for instruction rewriting. -/
def transf_function (f : Function) : Function :=
  if decide (f.fn_stacksize = 0) && decide (f.fn_sig.sig_cc.cc_vararg = none)
  then RTL.transf_function (transf_instr f) f
  else f

/-- `Tailcall.transf_fundef`. -/
def transf_fundef (fd : fundef) : fundef :=
  LCC.transf_fundef transf_function fd

/-- `Tailcall.transf_program`. -/
def transf_program (p : program) : program :=
  transform_program transf_fundef p

end Tailcall
end LCC
