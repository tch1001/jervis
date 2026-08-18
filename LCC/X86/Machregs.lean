/-
  LCC — Lean C Compiler
  Port of CompCert `x86/Machregs.v`.

  This module describes the x86 machine registers visible to register
  allocation, their types and names, and the target-specific clobber and
  register-constraint tables consumed by the backend.
-/
import LCC.X86.Op
import LCC.Lib.Decidableplus
import LCC.Lib.Maps

namespace LCC

/-! ## Remaining x86-64 architecture parameters -/

namespace Archi

/-- `x86_64/Archi.v` `splitlong`: 64-bit integers are native on this target. -/
def splitlong : Bool := !ptr64

theorem splitlong_ptr32 (h : splitlong = true) : ptr64 = false := by
  simp [splitlong, ptr64] at h

/-- ABI selector.  LCC currently targets the ELF/System-V x86-64 ABI. -/
def win64 : Bool := false

end Archi

/-! ## Machine registers -/

/-- `Machregs.mreg`: allocatable x86 registers and the x87 stack top. -/
inductive Mreg : Type where
  | AX | BX | CX | DX | SI | DI | BP
  | R8 | R9 | R10 | R11 | R12 | R13 | R14 | R15
  | X0 | X1 | X2 | X3 | X4 | X5 | X6 | X7
  | X8 | X9 | X10 | X11 | X12 | X13 | X14 | X15
  | FP0
  deriving DecidableEq, Repr, Inhabited

/-- Coq-compatible lower-case type name. -/
abbrev mreg := Mreg

/-- `Machregs.mreg_eq`. -/
def mreg_eq (r₁ r₂ : mreg) : Decidable (r₁ = r₂) := inferInstance

/-- `Machregs.all_mregs`: exhaustive enumeration of machine registers. -/
def all_mregs : List mreg :=
  [.AX, .BX, .CX, .DX, .SI, .DI, .BP,
   .R8, .R9, .R10, .R11, .R12, .R13, .R14, .R15,
   .X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7,
   .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15,
   .FP0]

/-- `Machregs.all_mregs_complete`. -/
theorem all_mregs_complete (r : mreg) : r ∈ all_mregs := by
  cases r <;> simp [all_mregs]

/-- `Machregs.Finite_mreg`. -/
instance finiteMreg : Finite mreg where
  elements := all_mregs
  elements_spec := all_mregs_complete

/-- `Machregs.mreg_type`. -/
def mreg_type : mreg → Typ
  | .AX | .BX | .CX | .DX | .SI | .DI | .BP =>
      if Archi.ptr64 then .Tany64 else .Tany32
  | .R8 | .R9 | .R10 | .R11 | .R12 | .R13 | .R14 | .R15 => .Tany64
  | .X0 | .X1 | .X2 | .X3 | .X4 | .X5 | .X6 | .X7 => .Tany64
  | .X8 | .X9 | .X10 | .X11 | .X12 | .X13 | .X14 | .X15 => .Tany64
  | .FP0 => .Tany64

/-! ## Positive indexing -/

namespace IndexedMreg

/-- `Machregs.IndexedMreg.index`. -/
def index : mreg → Pos
  | .AX => Pos.ofNat 1 | .BX => Pos.ofNat 2
  | .CX => Pos.ofNat 3 | .DX => Pos.ofNat 4
  | .SI => Pos.ofNat 5 | .DI => Pos.ofNat 6 | .BP => Pos.ofNat 7
  | .R8 => Pos.ofNat 8 | .R9 => Pos.ofNat 9
  | .R10 => Pos.ofNat 10 | .R11 => Pos.ofNat 11
  | .R12 => Pos.ofNat 12 | .R13 => Pos.ofNat 13
  | .R14 => Pos.ofNat 14 | .R15 => Pos.ofNat 15
  | .X0 => Pos.ofNat 16 | .X1 => Pos.ofNat 17
  | .X2 => Pos.ofNat 18 | .X3 => Pos.ofNat 19
  | .X4 => Pos.ofNat 20 | .X5 => Pos.ofNat 21
  | .X6 => Pos.ofNat 22 | .X7 => Pos.ofNat 23
  | .X8 => Pos.ofNat 24 | .X9 => Pos.ofNat 25
  | .X10 => Pos.ofNat 26 | .X11 => Pos.ofNat 27
  | .X12 => Pos.ofNat 28 | .X13 => Pos.ofNat 29
  | .X14 => Pos.ofNat 30 | .X15 => Pos.ofNat 31
  | .FP0 => Pos.ofNat 32

/-- `Machregs.IndexedMreg.index_inj`. -/
theorem index_injective : Function.Injective index := by
  intro r₁ r₂
  cases r₁ <;> cases r₂ <;> decide

/-- `Machregs.IndexedMreg`, as an `INDEXED_TYPE`. -/
def type : IndexedType where
  Key := mreg
  index := index
  index_injective := index_injective
  keyDecidableEq := inferInstance

end IndexedMreg

/-- `Machregs.is_stack_reg`. -/
def is_stack_reg : mreg → Bool
  | .FP0 => true
  | _ => false

/-! ## Register names -/

/-- `Machregs.register_names`. -/
def register_names : List (String × mreg) :=
  [("RAX", .AX), ("RBX", .BX), ("RCX", .CX), ("RDX", .DX),
   ("RSI", .SI), ("RDI", .DI), ("RBP", .BP),
   ("EAX", .AX), ("EBX", .BX), ("ECX", .CX), ("EDX", .DX),
   ("ESI", .SI), ("EDI", .DI), ("EBP", .BP),
   ("R8", .R8), ("R9", .R9), ("R10", .R10), ("R11", .R11),
   ("R12", .R12), ("R13", .R13), ("R14", .R14), ("R15", .R15),
   ("XMM0", .X0), ("XMM1", .X1), ("XMM2", .X2), ("XMM3", .X3),
   ("XMM4", .X4), ("XMM5", .X5), ("XMM6", .X6), ("XMM7", .X7),
   ("XMM8", .X8), ("XMM9", .X9), ("XMM10", .X10), ("XMM11", .X11),
   ("XMM12", .X12), ("XMM13", .X13), ("XMM14", .X14), ("XMM15", .X15),
   ("ST0", .FP0)]

/-- `Machregs.register_by_name`. -/
def register_by_name (s : String) : Option mreg :=
  (register_names.find? fun entry => entry.1 = s).map Prod.snd

/-! ## Destroyed and constrained registers -/

/-- `Machregs.destroyed_by_op`. -/
def destroyed_by_op : Operation → List mreg
  | .Ocast8signed | .Ocast8unsigned => [.AX]
  | .Omulhs | .Omulhu | .Odiv | .Odivu | .Omod | .Omodu => [.AX, .DX]
  | .Oshrximm _ => [.CX]
  | .Omullhs | .Omullhu | .Odivl | .Odivlu | .Omodl | .Omodlu => [.AX, .DX]
  | .Oshrxlimm _ => [.DX]
  | .Ocmp _ => [.AX, .CX]
  | _ => []

/-- `Machregs.destroyed_by_load`. -/
def destroyed_by_load (_chunk : MemoryChunk) (_addr : Addressing) : List mreg := []

/-- `Machregs.destroyed_by_store`. -/
def destroyed_by_store (chunk : MemoryChunk) (_addr : Addressing) : List mreg :=
  match chunk with
  | .Mbool | .Mint8signed | .Mint8unsigned =>
      if Archi.ptr64 then [] else [.AX, .CX]
  | _ => []

/-- `Machregs.destroyed_by_cond`. -/
def destroyed_by_cond (_cond : Condition) : List mreg := []

/-- `Machregs.destroyed_by_jumptable`. -/
def destroyed_by_jumptable : List mreg := [.AX, .DX]

/-- `Machregs.destroyed_by_clobber`. -/
def destroyed_by_clobber : List String → List mreg
  | [] => []
  | c :: cl =>
      match register_by_name c with
      | some r => r :: destroyed_by_clobber cl
      | none => destroyed_by_clobber cl

/-- `Machregs.destroyed_by_builtin`. -/
def destroyed_by_builtin : ExternalFunction → List mreg
  | .EF_memcpy sz _ => if sz ≤ 32 then [.CX, .X7] else [.CX, .SI, .DI]
  | .EF_vstore .Mint8unsigned =>
      if Archi.ptr64 then [] else [.AX, .CX]
  | .EF_vstore .Mint8signed =>
      if Archi.ptr64 then [] else [.AX, .CX]
  | .EF_builtin name _ =>
      if name = "__builtin_va_start" then [.AX]
      else if name = "__builtin_write16_reversed" ∨
          name = "__builtin_write32_reversed" then [.CX, .DX]
      else []
  | .EF_inline_asm _ _ clob => destroyed_by_clobber clob
  | _ => []

/-- `Machregs.destroyed_at_function_entry`. -/
def destroyed_at_function_entry : List mreg := [.AX, .FP0]

/-- `Machregs.destroyed_by_setstack`. -/
def destroyed_by_setstack : Typ → List mreg
  | .Tfloat | .Tsingle => [.FP0]
  | _ => []

/-- `Machregs.destroyed_at_indirect_call`. -/
def destroyed_at_indirect_call : List mreg := [.AX]

/-- `Machregs.temp_for_parent_frame`. -/
def temp_for_parent_frame : mreg := .AX

/-- `Machregs.mregs_for_operation`: fixed argument/result registers. -/
def mregs_for_operation : Operation → List (Option mreg) × Option mreg
  | .Omulhs | .Omulhu => ([some .AX, none], some .DX)
  | .Odiv | .Odivu => ([some .AX, some .CX], some .AX)
  | .Omod | .Omodu => ([some .AX, some .CX], some .DX)
  | .Oshl | .Oshr | .Oshru => ([none, some .CX], none)
  | .Oshrximm _ => ([some .AX], some .AX)
  | .Omullhs | .Omullhu => ([some .AX, none], some .DX)
  | .Odivl | .Odivlu => ([some .AX, some .CX], some .AX)
  | .Omodl | .Omodlu => ([some .AX, some .CX], some .DX)
  | .Oshll | .Oshrl | .Oshrlu => ([none, some .CX], none)
  | .Oshrxlimm _ => ([some .AX], some .AX)
  | _ => ([], none)

/-- `Machregs.mregs_for_builtin`. -/
def mregs_for_builtin : ExternalFunction →
    List (Option mreg) × List (Option mreg)
  | .EF_memcpy sz _ =>
      if sz ≤ 32 then ([some .AX, some .DX], [])
      else ([some .DI, some .SI], [])
  | .EF_builtin name _ =>
      if name = "__builtin_negl" then
        ([some .DX, some .AX], [some .DX, some .AX])
      else if name = "__builtin_addl" ∨ name = "__builtin_subl" then
        ([some .DX, some .AX, some .CX, some .BX], [some .DX, some .AX])
      else if name = "__builtin_mull" then
        ([some .AX, some .DX], [some .DX, some .AX])
      else if name = "__builtin_va_start" then
        ([some .DX], [])
      else if (!Archi.ptr64) && decide (name = "__builtin_bswap64") then
        ([some .AX, some .DX], [some .DX, some .AX])
      else
        ([], [])
  | _ => ([], [])

/-! ## Two-address operations -/

/-- `Machregs.two_address_op`: whether argument zero and the result must
    occupy the same unconstrained location. -/
def two_address_op : Operation → Bool
  | .Omove | .Ointconst _ | .Olongconst _ | .Ofloatconst _
  | .Osingleconst _ | .Oindirectsymbol _
  | .Ocast8signed | .Ocast8unsigned | .Ocast16signed | .Ocast16unsigned => false
  | .Oneg | .Osub | .Omul | .Omulimm _ => true
  | .Omulhs | .Omulhu | .Odiv | .Odivu | .Omod | .Omodu => false
  | .Oand | .Oandimm _ | .Oor | .Oorimm _ | .Oxor | .Oxorimm _ | .Onot => true
  | .Oshl | .Oshlimm _ | .Oshr | .Oshrimm _ => true
  | .Oshrximm _ => false
  | .Oshru | .Oshruimm _ | .Ororimm _ | .Oshldimm _ => true
  | .Olea _ => false
  | .Omakelong | .Olowlong | .Ohighlong => true
  | .Ocast32signed | .Ocast32unsigned => false
  | .Onegl | .Oaddlimm _ | .Osubl | .Omull | .Omullimm _ => true
  | .Omullhs | .Omullhu | .Odivl | .Odivlu | .Omodl | .Omodlu => false
  | .Oandl | .Oandlimm _ | .Oorl | .Oorlimm _
  | .Oxorl | .Oxorlimm _ | .Onotl => true
  | .Oshll | .Oshllimm _ | .Oshrl | .Oshrlimm _ => true
  | .Oshrxlimm _ => false
  | .Oshrlu | .Oshrluimm _ | .Ororlimm _ => true
  | .Oleal _ => false
  | .Onegf | .Oabsf | .Oaddf | .Osubf | .Omulf | .Odivf | .Omaxf | .Ominf => true
  | .Onegfs | .Oabsfs | .Oaddfs | .Osubfs | .Omulfs | .Odivfs => true
  | .Osingleoffloat | .Ofloatofsingle
  | .Ointoffloat | .Ofloatofint | .Ointofsingle | .Osingleofint
  | .Olongoffloat | .Ofloatoflong | .Olongofsingle | .Osingleoflong => false
  | .Ocmp _ => false
  | .Osel _ _ => true

/-! ## Constant-propagation constraints for builtins -/

/-- `Machregs.builtin_constraints`. -/
def builtin_constraints : ExternalFunction → List BuiltinArgConstraint
  | .EF_vload _ => [.OK_addressing]
  | .EF_vstore _ => [.OK_addressing, .OK_default]
  | .EF_memcpy _ _ => [.OK_addrstack, .OK_addrstack]
  | .EF_annot _ _ targs => targs.map fun _ => .OK_all
  | .EF_debug _ _ targs => targs.map fun _ => .OK_all
  | _ => []

end LCC
