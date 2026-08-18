/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Deadcode.v`.

  Neededness analysis and elimination of unneeded RTL computations.
-/
import LCC.Backend.ValueAnalysis
import LCC.Backend.NeedDomain
import LCC.X86.NeedOp

namespace LCC
namespace Deadcode

open RTL ValueDomain ValueAnalysis NeedDomain NeedOp

/-! ## Backward neededness analysis -/

/-- `Deadcode.add_need_all`. -/
def add_need_all (r : reg) (ne : nenv) : nenv := NE.set r .All ne

/-- `Deadcode.add_need`. -/
def add_need (r : reg) (nv : nval) (ne : nenv) : nenv :=
  NE.set r (nlub nv (NE.get r ne)) ne

/-- `Deadcode.add_needs_all`. -/
def add_needs_all : List reg → nenv → nenv
  | [], ne => ne
  | r :: rs, ne => add_need_all r (add_needs_all rs ne)

/-- `Deadcode.add_needs`. -/
def add_needs : List reg → List nval → nenv → nenv
  | [], _, ne => ne
  | r :: rs, [], ne => add_needs_all (r :: rs) ne
  | r :: rs, nv :: nvs, ne => add_need r nv (add_needs rs nvs ne)

/-- `Deadcode.add_ros_need_all`. -/
def add_ros_need_all (ros : Sum reg Ident) (ne : nenv) : nenv :=
  match ros with
  | .inl r => add_need_all r ne
  | .inr _ => ne

/-- `Deadcode.add_opt_need_all`. -/
def add_opt_need_all (r : Option reg) (ne : nenv) : nenv :=
  match r with
  | some r => add_need_all r ne
  | none => ne

/-- `Deadcode.kill`. -/
def kill (r : reg) (ne : nenv) : nenv := NE.set r .Nothing ne

/-- `Deadcode.is_dead`. -/
def is_dead : nval → Bool
  | .Nothing => true
  | _ => false

/-- `Deadcode.is_int_zero`. -/
def is_int_zero : nval → Bool
  | .I n => I32.eq n I32.zero
  | _ => false

/-- `Deadcode.transfer_builtin_arg`. -/
def transfer_builtin_arg (nv : nval) : NA.t → BuiltinArg reg → NA.t
  | (ne, nm), .BA r => (add_need r nv ne, nm)
  | na, .BA_int _ => na
  | na, .BA_long _ => na
  | na, .BA_float _ => na
  | na, .BA_single _ => na
  | na, .BA_addrstack _ => na
  | na, .BA_addrglobal _ _ => na
  | (ne, nm), .BA_loadstack chunk ofs =>
      (ne, nmem_add nm (.Stk ofs) (size_chunk chunk))
  | (ne, nm), .BA_loadglobal chunk id ofs =>
      (ne, nmem_add nm (.Gl id ofs) (size_chunk chunk))
  | na, .BA_splitlong hi lo =>
      transfer_builtin_arg .All (transfer_builtin_arg .All na hi) lo
  | na, .BA_addptr hi lo =>
      transfer_builtin_arg .All (transfer_builtin_arg .All na hi) lo

/-- `Deadcode.transfer_builtin_args`. -/
def transfer_builtin_args (na : NA.t) (args : List (BuiltinArg reg)) : NA.t :=
  args.foldl (transfer_builtin_arg .All) na

/-- `Deadcode.kill_builtin_res`. -/
def kill_builtin_res (res : BuiltinRes reg) (ne : NE.t) : NE.t :=
  match res with
  | .BR r => kill r ne
  | _ => ne

/-- `Deadcode.builtin_res_dead`. -/
def builtin_res_dead (res : BuiltinRes reg) (ne : NE.t) : Bool :=
  match res with
  | .BR r => is_dead (nreg ne r)
  | _ => false

/-- `Deadcode.transfer_builtin`. -/
def transfer_builtin [CompilerOptions] (app : VA.t) (ef : ExternalFunction)
    (args : List (BuiltinArg reg)) (res : BuiltinRes reg)
    (ne : NE.t) (nm : nmem) : NA.t :=
  match ef, args with
  | .EF_vload chunk, [addr] =>
      transfer_builtin_arg .All
        (kill_builtin_res res ne,
          nmem_add nm (aaddr_arg app addr) (size_chunk chunk)) addr
  | .EF_vstore chunk, [addr, value] =>
      transfer_builtin_arg .All
        (transfer_builtin_arg (store_argument chunk)
          (kill_builtin_res res ne, nm) value) addr
  | .EF_memcpy sz _, [dst, src] =>
      if nmem_contains nm (aaddr_arg app dst) sz then
        transfer_builtin_args
          (kill_builtin_res res ne,
            nmem_add (nmem_remove nm (aaddr_arg app dst) sz)
              (aaddr_arg app src) sz) args
      else (ne, nm)
  | .EF_annot _ _ _, _ =>
      transfer_builtin_args (kill_builtin_res res ne, nm) args
  | .EF_annot_val _ _ _, _ =>
      transfer_builtin_args (kill_builtin_res res ne, nm) args
  | .EF_debug _ _ _, _ => (kill_builtin_res res ne, nm)
  | .EF_builtin name sig, args =>
      match lookup_builtin_function name sig with
      | some _ =>
          if builtin_res_dead res ne then (ne, nm)
          else transfer_builtin_args (kill_builtin_res res ne, nm) args
      | none =>
          transfer_builtin_args (kill_builtin_res res ne, nmem_all) args
  | _, _ => transfer_builtin_args (kill_builtin_res res ne, nmem_all) args

/-- `Deadcode.transfer`. -/
def transfer [CompilerOptions] (f : RTL.Function) (dm : defmap)
    (approx : PMap.t VA.t) (pc : node) (after : NA.t) : NA.t :=
  let (ne, nm) := after
  match PTree.get pc f.fn_code with
  | none => NA.bot
  | some (.Inop _) => after
  | some (.Iop op args res _) =>
      let nres := nreg ne res
      if is_dead nres then after
      else if is_int_zero nres then (kill res ne, nm)
      else (add_needs args (needs_of_operation op nres) (kill res ne), nm)
  | some (.Iload chunk addr args dst _) =>
      let ndst := nreg ne dst
      if is_dead ndst then after
      else if is_int_zero ndst then (kill dst ne, nm)
      else
        (add_needs_all args (kill dst ne),
          nmem_add nm (aaddressing (PMap.get pc approx) addr args)
            (size_chunk chunk))
  | some (.Istore chunk addr args src _) =>
      let p := aaddressing (PMap.get pc approx) addr args
      if nmem_contains nm p (size_chunk chunk) then
        (add_needs_all args (add_need src (store_argument chunk) ne),
          nmem_remove nm p (size_chunk chunk))
      else after
  | some (.Icall _ ros args res _) =>
      match is_known_runtime_function dm ros with
      | none =>
          (add_needs_all args (add_ros_need_all ros (kill res ne)), nmem_all)
      | some _ =>
          let nres := nreg ne res
          if is_dead nres then after
          else (add_needs_all args (add_ros_need_all ros (kill res ne)), nm)
  | some (.Itailcall _ ros args) =>
      (add_needs_all args (add_ros_need_all ros NE.bot),
        nmem_dead_stack f.fn_stacksize)
  | some (.Ibuiltin ef args res _) =>
      transfer_builtin (PMap.get pc approx) ef args res ne nm
  | some (.Icond cond args ifso ifnot) =>
      if ifso = ifnot then after else (add_needs args (needs_of_condition cond) ne, nm)
  | some (.Ijumptable arg _) => (add_need_all arg ne, nm)
  | some (.Ireturn result) =>
      (add_opt_need_all result ne, nmem_dead_stack f.fn_stacksize)

/-- `Deadcode.analyze`. -/
def analyze [CompilerOptions] (f : RTL.Function) (dm : defmap)
    (approx : PMap.t VA.t) : Option (PMap.t NA.t) :=
  BackwardDataflowSolver.fixpoint (sigma := NodeSetBackward)
    f.fn_code successors_instr (transfer f dm approx)

/-! ## Code transformation -/

/-- `Deadcode.transf_instr`. -/
def transf_instr [CompilerOptions] (dm : defmap) (approx : PMap.t VA.t)
    (an : PMap.t NA.t) (pc : node) (instr : Instruction) : Instruction :=
  match instr with
  | .Iop op args res succ =>
      let nres := nreg (PMap.get pc an).1 res
      if is_dead nres then .Inop succ
      else if is_int_zero nres then .Iop (.Ointconst I32.zero) [] res succ
      else if operation_is_redundant op nres then
        match args with
        | arg :: _ => .Iop .Omove [arg] res succ
        | [] => instr
      else instr
  | .Iload _chunk _addr _args dst succ =>
      let ndst := nreg (PMap.get pc an).1 dst
      if is_dead ndst then .Inop succ
      else if is_int_zero ndst then .Iop (.Ointconst I32.zero) [] dst succ
      else instr
  | .Istore chunk addr args _src succ =>
      let p := aaddressing (PMap.get pc approx) addr args
      if nmem_contains (PMap.get pc an).2 p (size_chunk chunk) then instr
      else .Inop succ
  | .Icall _sig ros _args res succ =>
      match is_known_runtime_function dm ros with
      | none => instr
      | some _ =>
          let nres := nreg (PMap.get pc an).1 res
          if is_dead nres then .Inop succ else instr
  | .Ibuiltin (.EF_memcpy sz _) [dst, _] _ succ =>
      if nmem_contains (PMap.get pc an).2
          (aaddr_arg (PMap.get pc approx) dst) sz then
        instr
      else .Inop succ
  | .Ibuiltin (.EF_builtin name sig) _args res succ =>
      match lookup_builtin_function name sig,
          builtin_res_dead res (PMap.get pc an).1 with
      | some _, true => .Inop succ
      | _, _ => instr
  | .Icond _cond _args ifso ifnot =>
      if ifso = ifnot then .Inop ifso else instr
  | _ => instr

/-- `Deadcode.transf_function`. -/
def transf_function [CompilerOptions] (dm : defmap) (rm : romem)
    (f : RTL.Function) : Res RTL.Function :=
  let approx := ValueAnalysis.analyze rm f
  match analyze f dm approx with
  | some an =>
      .ok
        { fn_sig := f.fn_sig
          fn_params := f.fn_params
          fn_stacksize := f.fn_stacksize
          fn_code := PTree.map (transf_instr dm approx an) f.fn_code
          fn_entrypoint := f.fn_entrypoint }
  | none => .error (msg "Neededness analysis failed")

/-- `Deadcode.transf_fundef`. -/
def transf_fundef [CompilerOptions] (dm : defmap) (rm : romem)
    (fd : fundef) : Res fundef :=
  LCC.transf_partial_fundef (transf_function dm rm) fd

/-- `Deadcode.transf_program`. -/
def transf_program [CompilerOptions] (p : program) : Res program :=
  transform_partial_program (transf_fundef (prog_defmap p) (romem_for p)) p

end Deadcode
end LCC
