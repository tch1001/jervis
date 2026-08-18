/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Unusedglob.v`.

  This executable pass computes the transitive closure of referenced global
  identifiers, then removes unreachable static definitions.  As in CompCert,
  iteration is bounded by `PrimIter` and the pass fails cleanly if that bound
  is exhausted or a referenced global is undefined.
-/
import LCC.Lib.Iteration
import LCC.Lib.FSetAVLplus
import LCC.Common.Linking
import LCC.Backend.RTL

namespace LCC
namespace Unusedglob

open RTL

/-! ## Referenced global identifiers -/

/- Fixed-positive finite set corresponding to `FSetAVL.Make(OrderedPositive)`. -/
namespace IS

abbrev t := FSetAVLplus.t Pos
abbrev empty : t := FSetAVLplus.empty
abbrev mem (id : Ident) (s : t) : Bool := FSetAVLplus.mem id s
abbrev add (id : Ident) (s : t) : t := FSetAVLplus.add id s
abbrev remove (id : Ident) (s : t) : t := FSetAVLplus.remove id s
abbrev for_all (p : Ident → Bool) (s : t) : Bool :=
  FSetAVLplus.for_all p s

end IS

/-- `Unusedglob.workset`. -/
structure workset : Type where
  w_seen : IS.t
  w_todo : List Ident

/-- `Unusedglob.add_workset`. -/
def add_workset (id : Ident) (w : workset) : workset :=
  if IS.mem id w.w_seen then w
  else ⟨IS.add id w.w_seen, id :: w.w_todo⟩

/-- `Unusedglob.addlist_workset`. -/
def addlist_workset : List Ident → workset → workset
  | [], w => w
  | id :: ids, w => addlist_workset ids (add_workset id w)

/-- `Unusedglob.ref_instruction`. -/
def ref_instruction : Instruction → List Ident
  | .Inop _ => []
  | .Iop op _ _ _ => globals_operation op
  | .Iload _ addr _ _ _ => globals_addressing addr
  | .Istore _ addr _ _ _ => globals_addressing addr
  | .Icall _ (.inl _) _ _ _ => []
  | .Icall _ (.inr id) _ _ _ => [id]
  | .Itailcall _ (.inl _) _ => []
  | .Itailcall _ (.inr id) _ => [id]
  | .Ibuiltin _ args _ _ => globals_of_builtin_args args
  | .Icond _ _ _ _ => []
  | .Ijumptable _ _ => []
  | .Ireturn _ => []

/-- `Unusedglob.add_ref_instruction`. -/
def add_ref_instruction (w : workset) (_pc : node) (i : Instruction) : workset :=
  addlist_workset (ref_instruction i) w

/-- `Unusedglob.add_ref_function`. -/
def add_ref_function (f : Function) (w : workset) : workset :=
  PTree.fold add_ref_instruction f.fn_code w

/-- `Unusedglob.add_ref_init_data`. -/
def add_ref_init_data (w : workset) : InitData → workset
  | .Init_addrof id _ => add_workset id w
  | _ => w

/-- `Unusedglob.add_ref_globvar`. -/
def add_ref_globvar (gv : Globvar Unit) (w : workset) : workset :=
  gv.gvar_init.foldl add_ref_init_data w

/-- `Unusedglob.prog_map`. -/
abbrev prog_map := PTree.t (Globdef fundef Unit)

/-- `Unusedglob.add_ref_definition`. -/
def add_ref_definition (pm : prog_map) (id : Ident) (w : workset) : workset :=
  match PTree.get id pm with
  | none => w
  | some (.Gfun (.Internal f)) => add_ref_function f w
  | some (.Gfun (.External _)) => w
  | some (.Gvar gv) => add_ref_globvar gv w

/-- `Unusedglob.initial_workset`. -/
def initial_workset (p : program) : workset :=
  add_workset p.prog_main
    (p.prog_public.foldl (fun w id => add_workset id w) ⟨IS.empty, []⟩)

/-- `Unusedglob.iter_step`. -/
def iter_step (pm : prog_map) (w : workset) : IS.t ⊕ workset :=
  match w.w_todo with
  | [] => .inl w.w_seen
  | id :: rest =>
      .inr (add_ref_definition pm id ⟨w.w_seen, rest⟩)

/-- `Unusedglob.used_globals`. -/
def used_globals (p : program) (pm : prog_map) : Option IS.t :=
  PrimIter.iterate (iter_step pm) (initial_workset p)

/-! ## Elimination of unused definitions -/

/-- `Unusedglob.filter_globdefs`. -/
def filter_globdefs : IS.t → List (Ident × Globdef fundef Unit) →
    List (Ident × Globdef fundef Unit) →
    List (Ident × Globdef fundef Unit)
  | _, accu, [] => accu
  | used, accu, (id, gd) :: defs =>
      if IS.mem id used then
        filter_globdefs (IS.remove id used) ((id, gd) :: accu) defs
      else
        filter_globdefs used accu defs

/-- `Unusedglob.global_defined`. -/
def global_defined (p : program) (pm : prog_map) (id : Ident) : Bool :=
  match PTree.get id pm with
  | some _ => true
  | none => decide (id = p.prog_main)

/-- `Unusedglob.transform_program`. -/
def transform_program (p : program) : Res program :=
  let pm := prog_defmap p
  match used_globals p pm with
  | none => .error [.MSG "Unusedglob: analysis failed"]
  | some used =>
      if IS.for_all (global_defined p pm) used then
        .ok
          { prog_defs := filter_globdefs used [] p.prog_defs.reverse
            prog_public := p.prog_public
            prog_main := p.prog_main }
      else
        .error [.MSG "Unusedglob: reference to undefined global"]

end Unusedglob
end LCC
