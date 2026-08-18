/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Stacking.v`.

  Layout of activation records and translation from Linear to Mach.
-/
import LCC.Backend.Mach
import LCC.Backend.Lineartyping

namespace LCC
namespace Stacking

open Bounds

/-! ## Layout of activation records -/

/-- `Stacking.offset_local`: concrete byte offset of a local stack slot. -/
def offset_local (fe : frame_env) (x : Int) : Int :=
  fe.fe_ofs_local + 4 * x

/-- `Stacking.offset_arg`: concrete byte offset of an argument stack slot. -/
def offset_arg (x : Int) : Int :=
  Stacklayout.fe_ofs_arg + 4 * x

/-- `Stacking.save_callee_save_rec`. -/
def save_callee_save_rec : List mreg → Int → Mach.code → Mach.code
  | [], _, k => k
  | r :: rl, ofs, k =>
      let ty := mreg_type r
      let sz := typesize ty
      let ofs₁ := align ofs sz
      .Msetstack r (POfs.repr ofs₁) ty ::
        save_callee_save_rec rl (ofs₁ + sz) k

/-- `Stacking.save_callee_save`. -/
def save_callee_save (fe : frame_env) (k : Mach.code) : Mach.code :=
  save_callee_save_rec fe.fe_used_callee_save fe.fe_ofs_callee_save k

/-- `Stacking.restore_callee_save_rec`. -/
def restore_callee_save_rec : List mreg → Int → Mach.code → Mach.code
  | [], _, k => k
  | r :: rl, ofs, k =>
      let ty := mreg_type r
      let sz := typesize ty
      let ofs₁ := align ofs sz
      .Mgetstack (POfs.repr ofs₁) ty r ::
        restore_callee_save_rec rl (ofs₁ + sz) k

/-- `Stacking.restore_callee_save`. -/
def restore_callee_save (fe : frame_env) (k : Mach.code) : Mach.code :=
  restore_callee_save_rec fe.fe_used_callee_save fe.fe_ofs_callee_save k

/-! ## Simplification of loads and stores -/

/-- `Stacking.simplify_store`. -/
def simplify_store : MemoryChunk → MemoryChunk
  | .Mbool | .Mint8signed => .Mint8unsigned
  | .Mint16signed => .Mint16unsigned
  | chunk => chunk

/-- `Stacking.simplify_load`. -/
def simplify_load : MemoryChunk → MemoryChunk
  | .Mbool => .Mint8unsigned
  | chunk => chunk

/-! ## Code transformation -/

/-- `Stacking.transl_op`. -/
def transl_op (fe : frame_env) (op : Operation) : Operation :=
  shift_stack_operation fe.fe_stack_data op

/-- `Stacking.transl_addr`. -/
def transl_addr (fe : frame_env) (addr : Addressing) : Addressing :=
  shift_stack_addressing fe.fe_stack_data addr

/-- `Stacking.transl_builtin_arg`. -/
def transl_builtin_arg (fe : frame_env) :
    BuiltinArg Loc → BuiltinArg mreg
  | .BA (.R r) => .BA r
  | .BA (.S .Local ofs ty) =>
      .BA_loadstack (chunk_of_type ty) (POfs.repr (offset_local fe ofs))
  | .BA (.S _ _ _) => .BA_int I32.zero
  | .BA_int n => .BA_int n
  | .BA_long n => .BA_long n
  | .BA_float n => .BA_float n
  | .BA_single n => .BA_single n
  | .BA_loadstack chunk ofs =>
      .BA_loadstack chunk (POfs.add ofs (POfs.repr fe.fe_stack_data))
  | .BA_addrstack ofs =>
      .BA_addrstack (POfs.add ofs (POfs.repr fe.fe_stack_data))
  | .BA_loadglobal chunk id ofs => .BA_loadglobal chunk id ofs
  | .BA_addrglobal id ofs => .BA_addrglobal id ofs
  | .BA_splitlong hi lo =>
      .BA_splitlong (transl_builtin_arg fe hi) (transl_builtin_arg fe lo)
  | .BA_addptr a₁ a₂ =>
      .BA_addptr (transl_builtin_arg fe a₁) (transl_builtin_arg fe a₂)

/-- `Stacking.transl_instr`: prepend the Mach translation of one Linear
    instruction to continuation `k`. -/
def transl_instr (fe : frame_env) (instr : Linear.Instruction)
    (k : Mach.code) : Mach.code :=
  match instr with
  | .Lgetstack sl ofs ty r =>
      match sl with
      | .Local =>
          .Mgetstack (POfs.repr (offset_local fe ofs)) ty r :: k
      | .Incoming =>
          .Mgetparam (POfs.repr (offset_arg ofs)) ty r :: k
      | .Outgoing =>
          .Mgetstack (POfs.repr (offset_arg ofs)) ty r :: k
  | .Lsetstack r sl ofs ty =>
      match sl with
      | .Local =>
          .Msetstack r (POfs.repr (offset_local fe ofs)) ty :: k
      | .Incoming => k
      | .Outgoing =>
          .Msetstack r (POfs.repr (offset_arg ofs)) ty :: k
  | .Lop op args res => .Mop (transl_op fe op) args res :: k
  | .Lload chunk addr args dst =>
      .Mload (simplify_load chunk) (transl_addr fe addr) args dst :: k
  | .Lstore chunk addr args src =>
      .Mstore (simplify_store chunk) (transl_addr fe addr) args src :: k
  | .Lcall sig ros => .Mcall sig ros :: k
  | .Ltailcall sig ros =>
      restore_callee_save fe (.Mtailcall sig ros :: k)
  | .Lbuiltin ef args dst =>
      .Mbuiltin ef (args.map (transl_builtin_arg fe)) dst :: k
  | .Llabel lbl => .Mlabel lbl :: k
  | .Lgoto lbl => .Mgoto lbl :: k
  | .Lcond cond args lbl => .Mcond cond args lbl :: k
  | .Ljumptable arg table => .Mjumptable arg table :: k
  | .Lreturn => restore_callee_save fe (.Mreturn :: k)

/-- `Stacking.transl_code`. -/
def transl_code (fe : frame_env) (il : List Linear.Instruction) : Mach.code :=
  il.foldr (transl_instr fe) []

/-- `Stacking.transl_body`. -/
def transl_body (f : Linear.Function) (fe : frame_env) : Mach.code :=
  save_callee_save fe (transl_code fe f.fn_code)

/-- `Stacking.transf_function`. -/
def transf_function (f : Linear.Function) : Res Mach.Function :=
  let fe := Stacklayout.make_env (Bounds.function_bounds f)
  if !Lineartyping.wt_function f then
    .error (msg "Ill-formed Linear code")
  else if POfs.max_unsigned < fe.fe_size then
    .error (msg "Too many spilled variables, stack size exceeded")
  else
    .ok
      { fn_sig := f.fn_sig
        fn_code := transl_body f fe
        fn_stacksize := fe.fe_size
        fn_link_ofs := POfs.repr fe.fe_ofs_link
        fn_retaddr_ofs := POfs.repr fe.fe_ofs_retaddr }

/-- `Stacking.transf_fundef`. -/
def transf_fundef (f : Linear.fundef) : Res Mach.fundef :=
  transf_partial_fundef transf_function f

/-- `Stacking.transf_program`. -/
def transf_program (p : Linear.program) : Res Mach.program :=
  transform_partial_program transf_fundef p

end Stacking
end LCC
