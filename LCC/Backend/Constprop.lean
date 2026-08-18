/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Constprop.v`.

  Constant propagation and strength reduction over RTL.
-/
import LCC.Backend.ValueAnalysis
import LCC.X86.ConstpropOp
import LCC.X86.Machregs

namespace LCC
namespace Constprop

open RTL ValueDomain ValueAnalysis ValueAOp ConstpropOp

/-! ## Rewriting calls and successors -/

/-- `Constprop.transf_ros`. -/
def transf_ros [CompilerOptions] (ae : aenv) (ros : Sum reg Ident) :
    Sum reg Ident :=
  match ros with
  | .inl r =>
      match areg ae r with
      | .Ptr (.Gl symb ofs) => if POfs.eq ofs POfs.zero then .inr symb else ros
      | _ => ros
  | .inr _ => ros

/-- `Constprop.successor_rec`. -/
def successor_rec [CompilerOptions] :
    Nat → RTL.Function → aenv → node → node
  | 0, _f, _ae, pc => pc
  | n + 1, f, ae, pc =>
      match PTree.get pc f.fn_code with
      | some (.Inop succ) => successor_rec n f ae succ
      | some (.Icond cond args ifso ifnot) =>
          match resolve_branch (eval_static_condition cond (aregs ae args)) with
          | some b => successor_rec n f ae (if b then ifso else ifnot)
          | none => pc
      | _ => pc

/-- `Constprop.num_iter`. -/
def num_iter : Nat := 10

/-- `Constprop.successor`. -/
def successor [CompilerOptions] (f : RTL.Function) (ae : aenv) (pc : node) :
    node :=
  successor_rec num_iter f ae pc

/-! ## Builtin argument strength reduction -/

/-- `Constprop.builtin_arg_reduction`. -/
def builtin_arg_reduction [CompilerOptions] (ae : aenv) :
    BuiltinArg reg → BuiltinArg reg
  | a@(.BA r) =>
      match areg ae r with
      | .I n => .BA_int n
      | .L n => .BA_long n
      | .F n => if generate_float_constants () then .BA_float n else a
      | .FS n => if generate_float_constants () then .BA_single n else a
      | _ => a
  | .BA_splitlong hi lo =>
      match builtin_arg_reduction ae hi, builtin_arg_reduction ae lo with
      | .BA_int nhi, .BA_int nlo => .BA_long (I64.ofwords nhi nlo)
      | hi', lo' => .BA_splitlong hi' lo'
  | .BA_addptr a₁ a₂ =>
      .BA_addptr (builtin_arg_reduction ae a₁) (builtin_arg_reduction ae a₂)
  | a => a

/-- `Constprop.builtin_arg_strength_reduction`. -/
def builtin_arg_strength_reduction [CompilerOptions]
    (ae : aenv) (a : BuiltinArg reg) (c : BuiltinArgConstraint) :
    BuiltinArg reg :=
  let a' := builtin_arg_reduction ae a
  if builtin_arg_ok a' c then a' else a

/-- `Constprop.builtin_args_strength_reduction`. -/
def builtin_args_strength_reduction [CompilerOptions]
    (ae : aenv) : List (BuiltinArg reg) → List BuiltinArgConstraint →
      List (BuiltinArg reg)
  | [], _ => []
  | a :: args, constraints =>
      builtin_arg_strength_reduction ae a (constraints.headD .OK_default) ::
        builtin_args_strength_reduction ae args constraints.tail

/-- `Constprop.debug_strength_reduction`. -/
def debug_strength_reduction [CompilerOptions] (ae : aenv) :
    List (BuiltinArg reg) → List (BuiltinArg reg)
  | [] => []
  | a :: args =>
      let a' := builtin_arg_reduction ae a
      let args' := a :: debug_strength_reduction ae args
      match a, a' with
      | .BA _, .BA_int _ => a' :: args'
      | .BA _, .BA_long _ => a' :: args'
      | .BA _, .BA_float _ => a' :: args'
      | .BA _, .BA_single _ => a' :: args'
      | _, _ => args'

/-- `Constprop.builtin_strength_reduction`. -/
def builtin_strength_reduction [CompilerOptions]
    (ae : aenv) (ef : ExternalFunction) (args : List (BuiltinArg reg)) :
    List (BuiltinArg reg) :=
  match ef with
  | .EF_debug _ _ _ => debug_strength_reduction ae args
  | _ => builtin_args_strength_reduction ae args (builtin_constraints ef)

/-! ## Instruction and program transformation -/

/-- `Constprop.transf_instr`. -/
def transf_instr [CompilerOptions] [SelectOp.SymbolRelocationOracle]
    (f : RTL.Function) (an : PMap.t VA.t) (rm : romem)
    (pc : node) (instr : Instruction) : Instruction :=
  match PMap.get pc an with
  | .Bot => instr
  | .State ae am =>
      match instr with
      | .Iop op args res succ =>
          let aargs := aregs ae args
          let a := eval_static_operation op aargs
          let succ' := successor f (AE.set res a ae) succ
          match const_for_result a with
          | some cop => .Iop cop [] res succ'
          | none =>
              let (op', args') := op_strength_reduction op args aargs
              .Iop op' args' res succ'
      | .Iload chunk addr args dst succ =>
          let aargs := aregs ae args
          let a := ValueDomain.loadv chunk rm am
            (eval_static_addressing addr aargs)
          match const_for_result a with
          | some cop => .Iop cop [] dst succ
          | none =>
              let (addr', args') := addr_strength_reduction addr args aargs
              .Iload chunk addr' args' dst succ
      | .Istore chunk addr args src succ =>
          let aargs := aregs ae args
          let (addr', args') := addr_strength_reduction addr args aargs
          .Istore chunk addr' args' src succ
      | .Icall sig ros args res succ =>
          .Icall sig (transf_ros ae ros) args res succ
      | .Itailcall sig ros args =>
          .Itailcall sig (transf_ros ae ros) args
      | .Ibuiltin ef args res succ =>
          let dfl := .Ibuiltin ef (builtin_strength_reduction ae ef args) res succ
          match ef, res with
          | .EF_builtin name sig, .BR dst =>
              match lookup_builtin_function name sig with
              | some bf =>
                  match eval_static_builtin_function ae am rm bf args with
                  | some a =>
                      match const_for_result a with
                      | some cop => .Iop cop [] dst succ
                      | none => dfl
                  | none => dfl
              | none => dfl
          | _, _ => dfl
      | .Icond cond args ifso ifnot =>
          let aargs := aregs ae args
          match resolve_branch (eval_static_condition cond aargs) with
          | some b => if b then .Inop ifso else .Inop ifnot
          | none =>
              let (cond', args') := cond_strength_reduction cond args aargs
              .Icond cond' args' ifso ifnot
      | .Ijumptable arg table =>
          match areg ae arg with
          | .I n =>
              match list_nth_z table (I32.unsigned n) with
              | some succ => .Inop succ
              | none => instr
          | _ => instr
      | _ => instr

/-- `Constprop.transf_function`. -/
def transf_function [CompilerOptions] [SelectOp.SymbolRelocationOracle]
    (rm : romem) (f : RTL.Function) : RTL.Function :=
  let an := ValueAnalysis.analyze rm f
  { fn_sig := f.fn_sig
    fn_params := f.fn_params
    fn_stacksize := f.fn_stacksize
    fn_code := PTree.map (transf_instr f an rm) f.fn_code
    fn_entrypoint := f.fn_entrypoint }

/-- `Constprop.transf_fundef`. -/
def transf_fundef [CompilerOptions] [SelectOp.SymbolRelocationOracle]
    (rm : romem) (fd : fundef) : fundef :=
  LCC.transf_fundef (transf_function rm) fd

/-- `Constprop.transf_program`. -/
def transf_program [CompilerOptions] [SelectOp.SymbolRelocationOracle]
    (p : program) : program :=
  let rm := romem_for p
  transform_program (transf_fundef rm) p

end Constprop
end LCC
