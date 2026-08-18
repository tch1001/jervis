/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Liveness.v`.

  Backward liveness analysis over RTL, instantiated from Kildall's generic
  backward dataflow solver over finite sets of pseudo-registers.
-/
import LCC.Backend.RTL
import LCC.Backend.Kildall

namespace LCC
namespace Liveness

open RTL

/-! ## Register-set operations used by the transfer function -/

/-- Make an optional pseudo-register live. -/
def reg_option_live (or : Option reg) (lv : Regset.t) : Regset.t :=
  match or with
  | none => lv
  | some r => Regset.add r lv

/-- Make the register operand of a register-or-symbol live. -/
def reg_sum_live (ros : Sum reg Ident) (lv : Regset.t) : Regset.t :=
  match ros with
  | .inl r => Regset.add r lv
  | .inr _ => lv

/-- Make every register in a list live. -/
def reg_list_live : List reg → Regset.t → Regset.t
  | [], lv => lv
  | r :: rs, lv => reg_list_live rs (Regset.add r lv)

/-- Make every register in a list dead. -/
def reg_list_dead : List reg → Regset.t → Regset.t
  | [], lv => lv
  | r :: rs, lv => reg_list_dead rs (Regset.remove r lv)

/-! ## Backward transfer function -/

/-- Liveness immediately before the instruction at `pc`, given liveness
    immediately after it.  Results of removable, side-effect-free
    operations only make their operands live when the result itself is live. -/
def transfer (f : RTL.Function) (pc : node) (after : Regset.t) : Regset.t :=
  match PTree.get pc f.fn_code with
  | none => Regset.empty
  | some i =>
      match i with
      | .Inop _ => after
      | .Iop _ args res _ =>
          if Regset.mem res after then
            reg_list_live args (Regset.remove res after)
          else after
      | .Iload _ _ args dst _ =>
          if Regset.mem dst after then
            reg_list_live args (Regset.remove dst after)
          else after
      | .Istore _ _ args src _ =>
          reg_list_live args (Regset.add src after)
      | .Icall _ ros args res _ =>
          reg_list_live args
            (reg_sum_live ros (Regset.remove res after))
      | .Itailcall _ ros args =>
          reg_list_live args (reg_sum_live ros Regset.empty)
      | .Ibuiltin _ args res _ =>
          reg_list_live (params_of_builtin_args args)
            (reg_list_dead (params_of_builtin_res res) after)
      | .Icond _ args _ _ => reg_list_live args after
      | .Ijumptable arg _ => Regset.add arg after
      | .Ireturn optarg => reg_option_live optarg Regset.empty

/-! ## Kildall analysis -/

/-- Compute a map of live-before register sets for an RTL function. -/
def analyze (f : RTL.Function) : Option (PMap.t Regset.t) :=
  BackwardDataflowSolver.fixpoint
    (sigma := NodeSetBackward) f.fn_code successors_instr (transfer f)

/-- The result of `analyze` satisfies the backward liveness inequations on
    every control-flow edge. -/
theorem analyze_solution (f : RTL.Function) (live : PMap.t Regset.t)
    (n : node) (i : Instruction) (s : node)
    (hanalyze : analyze f = some live)
    (hcode : PTree.get n f.fn_code = some i)
    (hsucc : s ∈ successors_instr i) :
    Regset.Subset (transfer f s (PMap.get s live)) (PMap.get n live) := by
  change LFSet.ge (PMap.get n live) (transfer f s (PMap.get s live))
  apply BackwardDataflowSolver.fixpoint_solution
    (sigma := NodeSetBackward) f.fn_code successors_instr (transfer f)
    live n i s hanalyze hcode hsucc
  intro pc a hnone
  simp only [transfer, hnone]
  exact LFSet.eq_refl Regset.empty

/-! ## Registers used for the last time -/

/-- Registers used or defined by `i` that are dead immediately afterward. -/
def last_uses_at (live : PMap.t Regset.t) (pc : node)
    (i : Instruction) : List reg :=
  let l := PMap.get pc live
  let lu := (instr_uses i).filter fun r => !Regset.mem r l
  match instr_defs i with
  | none => lu
  | some r => if Regset.mem r l then lu else r :: lu

/-- For each instruction in a function, compute registers used there for
    the last time.  Analysis failure returns the empty map. -/
def last_uses (f : RTL.Function) : PTree.t (List reg) :=
  match analyze f with
  | none => PTree.empty (List reg)
  | some live => PTree.map (last_uses_at live) f.fn_code

end Liveness
end LCC
