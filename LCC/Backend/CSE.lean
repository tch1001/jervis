/-
  LCC — Lean C Compiler
  Port of CompCert `backend/CSE.v`.

  Value-numbering common-subexpression elimination over RTL.
-/
import LCC.Backend.ValueAnalysis
import LCC.Backend.CSEdomain
import LCC.X86.CombineOp

namespace LCC
namespace CSE

open RTL ValueDomain ValueAnalysis CSEdomain CombineOp

/-! ## Operations on value numberings -/

/-- `CSE.valnum_reg`. -/
def valnum_reg (n : numbering) (r : reg) : numbering × valnum :=
  match PTree.get r n.num_reg with
  | some v => (n, v)
  | none =>
      let v := n.num_next
      ({ num_next := Pos.succ v
         num_eqs := n.num_eqs
         num_reg := PTree.set r v n.num_reg
         num_val := PMap.set v [r] n.num_val }, v)

/-- `CSE.valnum_regs`. -/
def valnum_regs : numbering → List reg → numbering × List valnum
  | n, [] => (n, [])
  | n, r :: rs =>
      let (n₁, v) := valnum_reg n r
      let (n₂, vs) := valnum_regs n₁ rs
      (n₂, v :: vs)

/-- `CSE.valnum_builtin_arg`. -/
def valnum_builtin_arg :
    numbering → BuiltinArg reg → numbering × BuiltinArg valnum
  | n, .BA r =>
      let (n', v) := valnum_reg n r
      (n', .BA v)
  | n, .BA_int i => (n, .BA_int i)
  | n, .BA_long i => (n, .BA_long i)
  | n, .BA_float f => (n, .BA_float f)
  | n, .BA_single f => (n, .BA_single f)
  | n, .BA_loadstack chunk ofs => (n, .BA_loadstack chunk ofs)
  | n, .BA_addrstack ofs => (n, .BA_addrstack ofs)
  | n, .BA_loadglobal chunk id ofs => (n, .BA_loadglobal chunk id ofs)
  | n, .BA_addrglobal id ofs => (n, .BA_addrglobal id ofs)
  | n, .BA_splitlong a₁ a₂ =>
      let (n₁, v₁) := valnum_builtin_arg n a₁
      let (n₂, v₂) := valnum_builtin_arg n₁ a₂
      (n₂, .BA_splitlong v₁ v₂)
  | n, .BA_addptr a₁ a₂ =>
      let (n₁, v₁) := valnum_builtin_arg n a₁
      let (n₂, v₂) := valnum_builtin_arg n₁ a₂
      (n₂, .BA_addptr v₁ v₂)

/-- `CSE.valnum_builtin_args`. -/
def valnum_builtin_args : numbering → List (BuiltinArg reg) →
    numbering × List (BuiltinArg valnum)
  | n, [] => (n, [])
  | n, arg :: args =>
      let (n₁, v) := valnum_builtin_arg n arg
      let (n₂, vs) := valnum_builtin_args n₁ args
      (n₂, v :: vs)

/-- `CSE.find_valnum_rhs`. -/
def find_valnum_rhs (r : rhs) : List equation → Option valnum
  | [] => none
  | .Eq v strict r' :: eqs =>
      if strict && compat_rhs r r' then some v else find_valnum_rhs r eqs

/-- `CSE.find_valnum_rhs'`. -/
def find_valnum_rhs' (r : rhs) : List equation → Option valnum
  | [] => none
  | .Eq v _ r' :: eqs =>
      if compat_rhs r r' then some v else find_valnum_rhs' r eqs

/-- `CSE.find_valnum_num`. -/
def find_valnum_num (v : valnum) : List equation → Option rhs
  | [] => none
  | .Eq v' strict r' :: eqs =>
      if strict && decide (v = v') then some r' else find_valnum_num v eqs

/-- `CSE.reg_valnum`. -/
def reg_valnum (n : numbering) (v : valnum) : Option reg :=
  match PMap.get v n.num_val with
  | [] => none
  | r :: _ => some r

/-- `CSE.regs_valnums`. -/
def regs_valnums (n : numbering) : List valnum → Option (List reg)
  | [] => some []
  | v :: vs =>
      match reg_valnum n v, regs_valnums n vs with
      | some r, some rs => some (r :: rs)
      | _, _ => none

/-- `CSE.find_rhs`. -/
def find_rhs (n : numbering) (r : rhs) : Option reg :=
  match find_valnum_rhs' r n.num_eqs with
  | none => none
  | some v => reg_valnum n v

/-- `CSE.forget_reg`. -/
def forget_reg (n : numbering) (r : reg) : PMap.t (List reg) :=
  match PTree.get r n.num_reg with
  | none => n.num_val
  | some v => PMap.set v
      ((PMap.get v n.num_val).filter (fun r' => decide (r' ≠ r))) n.num_val

/-- `CSE.update_reg`. -/
def update_reg (n : numbering) (r : reg) (v : valnum) : PMap.t (List reg) :=
  let numVal := forget_reg n r
  PMap.set v (r :: PMap.get v numVal) numVal

/-- `CSE.add_rhs`. -/
def add_rhs (n : numbering) (r : reg) (rh : rhs) : numbering :=
  match find_valnum_rhs rh n.num_eqs with
  | some v =>
      { num_next := n.num_next
        num_eqs := n.num_eqs
        num_reg := PTree.set r v n.num_reg
        num_val := update_reg n r v }
  | none =>
      { num_next := Pos.succ n.num_next
        num_eqs := .Eq n.num_next true rh :: n.num_eqs
        num_reg := PTree.set r n.num_next n.num_reg
        num_val := update_reg n r n.num_next }

/-- `CSE.add_op`. -/
def add_op (n : numbering) (dst : reg) (op : Operation)
    (args : List reg) : numbering :=
  match is_move_operation op args with
  | some src =>
      let (n₁, v) := valnum_reg n src
      { num_next := n₁.num_next
        num_eqs := n₁.num_eqs
        num_reg := PTree.set dst v n₁.num_reg
        num_val := update_reg n₁ dst v }
  | none =>
      let (n₁, vs) := valnum_regs n args
      add_rhs n₁ dst (.Op op vs)

/-- `CSE.add_load`. -/
def add_load (n : numbering) (dst : reg) (chunk : MemoryChunk)
    (addr : Addressing) (args : List reg) (p : aptr) : numbering :=
  let (n₁, vs) := valnum_regs n args
  add_rhs n₁ dst (.Load chunk addr vs p)

/-- `CSE.add_builtin`. -/
def add_builtin (n : numbering) (dst : BuiltinRes reg)
    (bf : builtin_function) (args : List (BuiltinArg reg)) : numbering :=
  match dst with
  | .BR r =>
      let (n₁, args₁) := valnum_builtin_args n args
      add_rhs n₁ r (.Builtin bf args₁)
  | _ => n

/-- `CSE.set_unknown`. -/
def set_unknown (n : numbering) (r : reg) : numbering :=
  { num_next := n.num_next
    num_eqs := n.num_eqs
    num_reg := PTree.remove r n.num_reg
    num_val := forget_reg n r }

/-- `CSE.set_res_unknown`. -/
def set_res_unknown (n : numbering) (res : BuiltinRes reg) : numbering :=
  match res with
  | .BR r => set_unknown n r
  | _ => n

/-- `CSE.kill_eqs`. -/
def kill_eqs (pred : rhs → Bool) : List equation → List equation
  | [] => []
  | eq@(.Eq _ _ r) :: eqs =>
      if pred r then kill_eqs pred eqs else eq :: kill_eqs pred eqs

/-- `CSE.kill_equations`. -/
def kill_equations (pred : rhs → Bool) (n : numbering) : numbering :=
  { num_next := n.num_next
    num_eqs := kill_eqs pred n.num_eqs
    num_reg := n.num_reg
    num_val := n.num_val }

/-- `CSE.filter_loads`. -/
def filter_loads : rhs → Bool
  | .Op op _ => op_depends_on_memory op
  | .Load _ _ _ _ => true
  | .Builtin _ args => builtin_args_depends_on_memory args

/-- `CSE.kill_all_loads`. -/
def kill_all_loads (n : numbering) : numbering := kill_equations filter_loads n

/-- `CSE.filter_after_store`. -/
def filter_after_store (_n : numbering) (p : aptr) (sz : Int) : rhs → Bool
  | .Op op _ => op_depends_on_memory op
  | .Load chunk _ _ q => !(pdisjoint q (size_chunk chunk) p sz)
  | .Builtin _ args => builtin_args_depends_on_memory args

/-- `CSE.kill_loads_after_store`. -/
def kill_loads_after_store [CompilerOptions] (app : VA.t) (n : numbering)
    (chunk : MemoryChunk) (addr : Addressing) (args : List reg) : numbering :=
  let p := aaddressing app addr args
  kill_equations (filter_after_store n p (size_chunk chunk)) n

/-- `CSE.filter_cheap`. -/
def filter_cheap : rhs → Bool
  | .Op _ _ => true
  | .Load _ _ _ _ => true
  | .Builtin _ _ => false

/-- `CSE.kill_cheap_computations`. -/
def kill_cheap_computations (n : numbering) : numbering :=
  kill_equations filter_cheap n

/-- `CSE.store_normalized_range`. -/
def store_normalized_range : MemoryChunk → aval
  | .Mbool => .Uns .Ptop 1
  | .Mint8signed => .Sgn .Ptop 8
  | .Mint8unsigned => .Uns .Ptop 8
  | .Mint16signed => .Sgn .Ptop 16
  | .Mint16unsigned => .Uns .Ptop 16
  | _ => Vtop

/-- `CSE.add_store_result`. -/
def add_store_result [CompilerOptions] (app : VA.t) (n : numbering)
    (chunk : MemoryChunk) (addr : Addressing) (args : List reg)
    (src : reg) : numbering :=
  if vincl (avalue app src) (store_normalized_range chunk) then
    let (n₁, vsrc) := valnum_reg n src
    let (n₂, vargs) := valnum_regs n₁ args
    { num_next := n₂.num_next
      num_eqs := .Eq vsrc false
        (.Load chunk addr vargs (aaddressing app addr args)) :: n₂.num_eqs
      num_reg := n₂.num_reg
      num_val := n₂.num_val }
  else n

/-- `CSE.kill_loads_after_storebytes`. -/
def kill_loads_after_storebytes (n : numbering) (dst : aptr) (sz : Int) :
    numbering :=
  kill_equations (filter_after_store n dst sz) n

/-- `CSE.shift_memcpy_eq`. -/
def shift_memcpy_eq (src sz delta : Int) : equation → Option equation
  | .Eq lhs strict (.Load chunk (.Ainstack ofs) _ _) =>
      let i := POfs.unsigned ofs
      let j := i + delta
      if decide (src ≤ i) &&
          decide (i + size_chunk chunk ≤ src + sz) &&
          decide (delta % align_chunk chunk = 0) &&
          decide (0 ≤ j) &&
          decide (j + size_chunk chunk ≤ I64.modulus) then
        some (.Eq lhs strict (.Load chunk (.Ainstack (POfs.repr j)) []
          (.Stk (POfs.repr j))))
      else none
  | _ => none

/-- `CSE.add_memcpy_eqs`. -/
def add_memcpy_eqs (src sz delta : Int) :
    List equation → List equation → List equation
  | [], eqs₂ => eqs₂
  | eq :: eqs₁, eqs₂ =>
      match shift_memcpy_eq src sz delta eq with
      | none => add_memcpy_eqs src sz delta eqs₁ eqs₂
      | some eq' => eq' :: add_memcpy_eqs src sz delta eqs₁ eqs₂

/-- `CSE.add_memcpy`. -/
def add_memcpy (n₁ n₂ : numbering) (src dst : aptr) (sz : Int) :
    numbering :=
  match src, dst with
  | .Stk srcOfs, .Stk dstOfs =>
      { num_next := n₂.num_next
        num_eqs := add_memcpy_eqs (POfs.unsigned srcOfs) sz
          (POfs.unsigned dstOfs - POfs.unsigned srcOfs) n₁.num_eqs n₂.num_eqs
        num_reg := n₂.num_reg
        num_val := n₂.num_val }
  | _, _ => n₂

/-! ## Iterated operation combination -/

/-- `CSE.reduce_rec`. -/
def reduce_rec {A : Type}
    (combine : (valnum → Option rhs) → A → List valnum →
      Option (A × List valnum)) (n : numbering) :
    Nat → A → List valnum → Option (A × List reg)
  | 0, _op, _args => none
  | iterations + 1, op, args =>
      match combine (fun v => find_valnum_num v n.num_eqs) op args with
      | none => none
      | some (op', args') =>
          match reduce_rec combine n iterations op' args' with
          | some result => some result
          | none =>
              match regs_valnums n args' with
              | some regs => some (op', regs)
              | none => none

/-- `CSE.reduce`. -/
def reduce {A : Type}
    (combine : (valnum → Option rhs) → A → List valnum →
      Option (A × List valnum)) (n : numbering)
    (op : A) (regs : List reg) (values : List valnum) : A × List reg :=
  match reduce_rec combine n 4 op values with
  | none => (op, regs)
  | some result => result

/-! ## Extended-basic-block analysis -/

namespace Numbering

abbrev t := numbering

/-- `CSE.Numbering.ge`. -/
def ge (n₁ n₂ : numbering) : Prop :=
  ∀ valu ge sp rs m,
    numbering_holds valu ge sp rs m n₂ →
      numbering_holds valu ge sp rs m n₁

/-- `CSE.Numbering.top`. -/
def top : numbering := empty_numbering

/-- `CSE.Numbering.top_ge`. -/
theorem top_ge (n : numbering) : ge top n := by
  intro valu genv sp rs m _
  exact empty_numbering_holds valu genv sp rs m

/-- `CSE.Numbering.refl_ge`. -/
theorem refl_ge (n : numbering) : ge n n := by
  intro _ _ _ _ _ h
  exact h

instance instOrderedTypeWithTop : OrderedTypeWithTop numbering where
  ge := ge
  top := top
  ge_top := top_ge
  ge_refl := refl_ge

end Numbering

/-- `CSE.transfer`. -/
def transfer [CompilerOptions] (f : RTL.Function) (dm : defmap)
    (approx : PMap.t VA.t) (pc : node) (before : numbering) : numbering :=
  match PTree.get pc f.fn_code with
  | none => before
  | some instr =>
      match instr with
      | .Inop _ => before
      | .Iop op args res _ => add_op before res op args
      | .Iload chunk addr args dst _ =>
          add_load before dst chunk addr args
            (aaddressing (PMap.get pc approx) addr args)
      | .Istore chunk addr args src _ =>
          let app := PMap.get pc approx
          let n := kill_loads_after_store app before chunk addr args
          add_store_result app n chunk addr args src
      | .Icall _ ros args res _ =>
          match is_known_runtime_function dm ros with
          | none => empty_numbering
          | some bf =>
              let n := kill_cheap_computations before
              add_builtin n (.BR res) bf (args.map .BA)
      | .Itailcall _ _ _ => empty_numbering
      | .Ibuiltin ef args res _ =>
          match ef with
          | .EF_external _ _ => empty_numbering
          | .EF_runtime _ _ => empty_numbering
          | .EF_malloc => empty_numbering
          | .EF_free => empty_numbering
          | .EF_inline_asm _ _ _ => empty_numbering
          | .EF_vstore _ => set_res_unknown (kill_all_loads before) res
          | .EF_builtin name sig =>
              match lookup_builtin_function name sig with
              | some bf => add_builtin before res bf args
              | none => set_res_unknown (kill_all_loads before) res
          | .EF_memcpy sz _ =>
              match args with
              | [dst, src] =>
                  let app := PMap.get pc approx
                  let adst := aaddr_arg app dst
                  let asrc := aaddr_arg app src
                  let n := kill_loads_after_storebytes before adst sz
                  set_res_unknown (add_memcpy before n asrc adst sz) res
              | _ => empty_numbering
          | .EF_vload _ => set_res_unknown before res
          | .EF_annot _ _ _ => set_res_unknown before res
          | .EF_annot_val _ _ _ => set_res_unknown before res
          | .EF_debug _ _ _ => set_res_unknown before res
      | .Icond _ _ _ _ => before
      | .Ijumptable _ _ => before
      | .Ireturn _ => before

/-- `CSE.analyze`. -/
def analyze [CompilerOptions] (f : RTL.Function) (dm : defmap)
    (approx : PMap.t VA.t) : Option (PMap.t numbering) :=
  BBlockSolver.fixpoint f.fn_code successors_instr (transfer f dm approx)
    f.fn_entrypoint

/-! ## Code transformation -/

/-- `CSE.transf_instr`. -/
def transf_instr (dm : defmap) (n : numbering) (instr : Instruction) :
    Instruction :=
  match instr with
  | .Iop op args res succ =>
      if is_trivial_op op then instr
      else
        let (n₁, values) := valnum_regs n args
        match find_rhs n₁ (.Op op values) with
        | some r => .Iop .Omove [r] res succ
        | none =>
            let (op', args') := reduce combine_op n₁ op args values
            .Iop op' args' res succ
  | .Iload chunk addr args dst succ =>
      let (n₁, values) := valnum_regs n args
      match find_rhs n₁ (.Load chunk addr values .Ptop) with
      | some r => .Iop .Omove [r] dst succ
      | none =>
          let (addr', args') := reduce combine_addr n₁ addr args values
          .Iload chunk addr' args' dst succ
  | .Istore chunk addr args src succ =>
      let (n₁, values) := valnum_regs n args
      let (addr', args') := reduce combine_addr n₁ addr args values
      .Istore chunk addr' args' src succ
  | .Icall _ ros args res succ =>
      match is_known_runtime_function dm ros with
      | none => instr
      | some bf =>
          let (n₁, args') := valnum_builtin_args n (args.map .BA)
          match find_rhs n₁ (.Builtin bf args') with
          | some r => .Iop .Omove [r] res succ
          | none => instr
  | .Ibuiltin (.EF_builtin name sig) args (.BR res) succ =>
      match lookup_builtin_function name sig with
      | some bf =>
          let (n₁, args') := valnum_builtin_args n args
          match find_rhs n₁ (.Builtin bf args') with
          | some r => .Iop .Omove [r] res succ
          | none => instr
      | none => instr
  | .Icond cond args ifso ifnot =>
      let (n₁, values) := valnum_regs n args
      match combine_cond' cond values with
      | some b => .Inop (if b then ifso else ifnot)
      | none =>
          let (cond', args') := reduce combine_cond n₁ cond args values
          .Icond cond' args' ifso ifnot
  | _ => instr

/-- `CSE.transf_code`. -/
def transf_code (dm : defmap) (approxs : PMap.t numbering) (instrs : code) :
    code :=
  PTree.map (fun pc instr => transf_instr dm (PMap.get pc approxs) instr) instrs

/-- `CSE.vanalyze`. -/
def vanalyze [CompilerOptions] := ValueAnalysis.analyze

/-- `CSE.globdefs`. -/
abbrev globdefs := PTree.t (Globdef fundef Unit)

/-- `CSE.transf_function`. -/
def transf_function [CompilerOptions] (dm : defmap) (rm : romem)
    (f : RTL.Function) : Res RTL.Function :=
  let approx := vanalyze rm f
  match analyze f dm approx with
  | none => .error (msg "CSE failure")
  | some approxs =>
      .ok
        { fn_sig := f.fn_sig
          fn_params := f.fn_params
          fn_stacksize := f.fn_stacksize
          fn_code := transf_code dm approxs f.fn_code
          fn_entrypoint := f.fn_entrypoint }

/-- `CSE.transf_fundef`. -/
def transf_fundef [CompilerOptions] (dm : defmap) (rm : romem)
    (fd : fundef) : Res fundef :=
  LCC.transf_partial_fundef (transf_function dm rm) fd

/-- `CSE.transf_program`. -/
def transf_program [CompilerOptions] (p : program) : Res program :=
  transform_partial_program (transf_fundef (prog_defmap p) (romem_for p)) p

end CSE
end LCC
