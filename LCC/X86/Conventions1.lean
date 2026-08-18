/-
  LCC — Lean C Compiler
  Port of CompCert `x86/Conventions1.v`.

  Function calling conventions and the classification of x86 machine
  registers.  The executable definitions retain the x86-32, ELF x86-64,
  and Win64 tables from CompCert; the selected LCC target is ELF x86-64.
-/
import LCC.Backend.Locations
import LCC.Common.Switch
import LCC.Lib.Decidableplus

namespace LCC

open Typ Xtype Mreg Loc Slot Rpair

/-! ## Classification of machine registers -/

/-- `Conventions1.is_callee_save`. -/
def is_callee_save : mreg → Bool
  | .AX | .CX | .DX => false
  | .BX | .BP => true
  | .SI | .DI => !Archi.ptr64 || Archi.win64
  | .R8 | .R9 | .R10 | .R11 => false
  | .R12 | .R13 | .R14 | .R15 => true
  | .X0 | .X1 | .X2 | .X3 | .X4 | .X5 => false
  | .X6 | .X7 | .X8 | .X9 | .X10 | .X11 | .X12 | .X13 | .X14 | .X15 =>
      Archi.win64
  | .FP0 => false

/-- Integer caller-save registers, in allocation preference order. -/
def int_caller_save_regs : List mreg :=
  if Archi.ptr64 then
    if Archi.win64 then
      [.AX, .CX, .DX, .R8, .R9, .R10, .R11]
    else
      [.AX, .CX, .DX, .SI, .DI, .R8, .R9, .R10, .R11]
  else
    [.AX, .CX, .DX]

/-- Floating-point caller-save registers, in allocation preference order. -/
def float_caller_save_regs : List mreg :=
  if Archi.ptr64 then
    if Archi.win64 then
      [.X0, .X1, .X2, .X3, .X4, .X5]
    else
      [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7,
       .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15]
  else
    [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7]

/-- Integer callee-save registers. -/
def int_callee_save_regs : List mreg :=
  if Archi.ptr64 then
    if Archi.win64 then
      [.BX, .SI, .DI, .BP, .R12, .R13, .R14, .R15]
    else
      [.BX, .BP, .R12, .R13, .R14, .R15]
  else
    [.BX, .SI, .DI, .BP]

/-- Floating-point callee-save registers. -/
def float_callee_save_regs : List mreg :=
  if Archi.ptr64 && Archi.win64 then
    [.X6, .X7, .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15]
  else
    []

/-- Registers destroyed by a function call. -/
def destroyed_at_call : List mreg :=
  all_mregs.filter fun r => !is_callee_save r

/-- Whether a machine register belongs to a floating-point register class. -/
def is_float_reg : mreg → Bool
  | .AX | .BX | .CX | .DX | .SI | .DI | .BP
  | .R8 | .R9 | .R10 | .R11 | .R12 | .R13 | .R14 | .R15 => false
  | .X0 | .X1 | .X2 | .X3 | .X4 | .X5 | .X6 | .X7
  | .X8 | .X9 | .X10 | .X11 | .X12 | .X13 | .X14 | .X15 | .FP0 => true

/-- Dummy integer register used by register allocation. -/
def dummy_int_reg : mreg := .AX

/-- Dummy floating-point register used by register allocation. -/
def dummy_float_reg : mreg := .X0

/-- Types recorded for callee-save registers. -/
def callee_save_type : mreg → Typ := mreg_type

/-- Register classes presented to the register allocator. -/
structure alloc_regs : Type where
  preferred_int_regs : List mreg
  remaining_int_regs : List mreg
  preferred_float_regs : List mreg
  remaining_float_regs : List mreg
  deriving Repr

/-- The x86 register-allocation preference table. -/
def allocatable_registers (_ : Unit) : alloc_regs :=
  { preferred_int_regs := int_caller_save_regs
    remaining_int_regs := int_callee_save_regs
    preferred_float_regs := float_caller_save_regs
    remaining_float_regs := float_callee_save_regs }

/-! ## Location of function results -/

/-- Function result location under the x86-32 ABI. -/
def loc_result_32 (s : Signature) : Rpair mreg :=
  match proj_sig_res s with
  | .Tint | .Tany32 => .One .AX
  | .Tfloat | .Tsingle => .One .FP0
  | .Tany64 => .One .X0
  | .Tlong => .Twolong .DX .AX

/-- Function result location under a 64-bit ABI. -/
def loc_result_64 (s : Signature) : Rpair mreg :=
  match proj_sig_res s with
  | .Tint | .Tlong | .Tany32 | .Tany64 => .One .AX
  | .Tfloat | .Tsingle => .One .X0

/-- Function result location for the selected architecture. -/
def loc_result (s : Signature) : Rpair mreg :=
  if Archi.ptr64 then loc_result_64 s else loc_result_32 s

/-- Result registers have types compatible with the signature result. -/
theorem loc_result_type (sig : Signature) :
    subtype (proj_sig_res sig) (typ_rpair mreg_type (loc_result sig)) = true := by
  cases sig with
  | mksignature args res cc =>
      cases res <;>
        simp [loc_result, loc_result_64, proj_sig_res, proj_xtype, Tptr,
          typ_rpair, mreg_type, subtype, Archi.ptr64]

/-- Result locations are caller-save registers. -/
theorem loc_result_caller_save (s : Signature) :
    forall_rpair (fun r => is_callee_save r = false) (loc_result s) := by
  cases s with
  | mksignature args res cc =>
      cases res <;>
        simp [loc_result, loc_result_64, proj_sig_res, proj_xtype, Tptr,
          forall_rpair, is_callee_save, Archi.ptr64]

/-- A split result uses distinct integer registers and occurs only in
    32-bit mode for a `Tlong` result. -/
theorem loc_result_pair (sg : Signature) :
    match loc_result sg with
    | .One _ => True
    | .Twolong r₁ r₂ =>
        r₁ ≠ r₂ ∧ proj_sig_res sg = .Tlong ∧
        subtype .Tint (mreg_type r₁) = true ∧
        subtype .Tint (mreg_type r₂) = true ∧
        Archi.ptr64 = false := by
  cases sg with
  | mksignature args res cc =>
      cases res <;>
        simp [loc_result, loc_result_64, proj_sig_res, proj_xtype, Tptr,
          Archi.ptr64]

/-- The result location depends only on the result component. -/
theorem loc_result_exten (s₁ s₂ : Signature)
    (h : s₁.sig_res = s₂.sig_res) : loc_result s₁ = loc_result s₂ := by
  simp [loc_result, loc_result_64, loc_result_32, proj_sig_res, h]

/-! ## Location of function arguments -/

/-- x86-32 argument locations: all arguments are stack passed. -/
def loc_arguments_32 : List Typ → Int → List (Rpair loc)
  | [], _ => []
  | ty :: tys, ofs =>
      (match ty with
       | .Tlong => .Twolong (.S .Outgoing (ofs + 1) .Tint) (.S .Outgoing ofs .Tint)
       | _ => .One (.S .Outgoing ofs ty)) ::
      loc_arguments_32 tys (ofs + slot_typesize ty)

/-- Integer parameter registers for the System V AMD64 ABI. -/
def int_param_regs_elf64 : List mreg := [.DI, .SI, .DX, .CX, .R8, .R9]

/-- Floating-point parameter registers for the System V AMD64 ABI. -/
def float_param_regs_elf64 : List mreg := [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7]

/-- System V AMD64 argument locations. -/
def loc_arguments_elf64 : List Typ → Int → Int → Int → List (Rpair loc)
  | [], _, _, _ => []
  | ty :: tys, ir, fr, ofs =>
      match ty with
      | .Tint | .Tlong | .Tany32 | .Tany64 =>
          match list_nth_z int_param_regs_elf64 ir with
          | none => .One (.S .Outgoing ofs ty) ::
              loc_arguments_elf64 tys ir fr (ofs + 2)
          | some ireg => .One (.R ireg) ::
              loc_arguments_elf64 tys (ir + 1) fr ofs
      | .Tfloat | .Tsingle =>
          match list_nth_z float_param_regs_elf64 fr with
          | none => .One (.S .Outgoing ofs ty) ::
              loc_arguments_elf64 tys ir fr (ofs + 2)
          | some freg => .One (.R freg) ::
              loc_arguments_elf64 tys ir (fr + 1) ofs

/-- Integer parameter registers for the Win64 ABI. -/
def int_param_regs_win64 : List mreg := [.CX, .DX, .R8, .R9]

/-- Floating-point parameter registers for the Win64 ABI. -/
def float_param_regs_win64 : List mreg := [.X0, .X1, .X2, .X3]

/-- Win64 argument locations. -/
def loc_arguments_win64 : List Typ → Int → Int → List (Rpair loc)
  | [], _, _ => []
  | ty :: tys, r, ofs =>
      match ty with
      | .Tint | .Tlong | .Tany32 | .Tany64 =>
          match list_nth_z int_param_regs_win64 r with
          | none => .One (.S .Outgoing ofs ty) ::
              loc_arguments_win64 tys r (ofs + 2)
          | some ireg => .One (.R ireg) ::
              loc_arguments_win64 tys (r + 1) ofs
      | .Tfloat | .Tsingle =>
          match list_nth_z float_param_regs_win64 r with
          | none => .One (.S .Outgoing ofs ty) ::
              loc_arguments_win64 tys r (ofs + 2)
          | some freg => .One (.R freg) ::
              loc_arguments_win64 tys (r + 1) ofs

/-- Argument locations for a signature under the selected ABI. -/
def loc_arguments (s : Signature) : List (Rpair loc) :=
  if Archi.ptr64 then
    if Archi.win64 then
      loc_arguments_win64 (proj_sig_args s) 0 0
    else
      loc_arguments_elf64 (proj_sig_args s) 0 0 0
  else
    loc_arguments_32 (proj_sig_args s) 0

/-! ## Characterization and acceptability of argument locations -/

/-- A valid argument location is a caller-save register or an aligned,
    nonnegative outgoing stack slot. -/
def loc_argument_acceptable : loc → Prop
  | .R r => is_callee_save r = false
  | .S .Outgoing ofs ty => 0 ≤ ofs ∧ typealign ty ∣ ofs
  | .S _ _ _ => False

/-- Characterization of locations generated by `loc_arguments_32`. -/
def loc_argument_32_charact (ofs : Int) : loc → Prop
  | .S .Outgoing ofs' _ => ofs ≤ ofs'
  | _ => False

/-- Characterization of locations generated by `loc_arguments_elf64`. -/
def loc_argument_elf64_charact (ofs : Int) : loc → Prop
  | .R r => r ∈ int_param_regs_elf64 ∨ r ∈ float_param_regs_elf64
  | .S .Outgoing ofs' _ => ofs ≤ ofs' ∧ 2 ∣ ofs'
  | .S _ _ _ => False

/-- Characterization of locations generated by `loc_arguments_win64`. -/
def loc_argument_win64_charact (ofs : Int) : loc → Prop
  | .R r => r ∈ int_param_regs_win64 ∨ r ∈ float_param_regs_win64
  | .S .Outgoing ofs' _ => ofs ≤ ofs' ∧ 2 ∣ ofs'
  | .S _ _ _ => False

private theorem list_nth_z_mem {A : Type} {l : List A} {n : Int} {x : A}
    (h : list_nth_z l n = some x) : x ∈ l := by
  induction l generalizing n with
  | nil => simp [list_nth_z] at h
  | cons a l ih =>
      simp only [list_nth_z] at h
      split at h
      · simp_all
      · exact List.mem_cons_of_mem _ (ih h)

private theorem charact32_mono {ofs₁ ofs₂ : Int} {l : loc}
    (h : loc_argument_32_charact ofs₂ l) (hle : ofs₁ ≤ ofs₂) :
    loc_argument_32_charact ofs₁ l := by
  cases l with
  | R r => simp [loc_argument_32_charact] at h
  | S sl pos ty =>
      cases sl <;> simp [loc_argument_32_charact] at h ⊢
      omega

private theorem charactElfMono {ofs₁ ofs₂ : Int} {l : loc}
    (h : loc_argument_elf64_charact ofs₂ l) (hle : ofs₁ ≤ ofs₂) :
    loc_argument_elf64_charact ofs₁ l := by
  cases l with
  | R r => simpa [loc_argument_elf64_charact] using h
  | S sl pos ty =>
      cases sl <;> simp [loc_argument_elf64_charact] at h ⊢
      exact ⟨by omega, h.2⟩

private theorem charactWinMono {ofs₁ ofs₂ : Int} {l : loc}
    (h : loc_argument_win64_charact ofs₂ l) (hle : ofs₁ ≤ ofs₂) :
    loc_argument_win64_charact ofs₁ l := by
  cases l with
  | R r => simpa [loc_argument_win64_charact] using h
  | S sl pos ty =>
      cases sl <;> simp [loc_argument_win64_charact] at h ⊢
      exact ⟨by omega, h.2⟩

private theorem forall_rpair_mono {A : Type} {P Q : A → Prop} {p : Rpair A}
    (h : forall_rpair P p) (hpq : ∀ x, P x → Q x) : forall_rpair Q p := by
  cases p with
  | One x => exact hpq x h
  | Twolong x y => exact ⟨hpq x h.1, hpq y h.2⟩

/-- Every location produced by the x86-32 algorithm lies at or above its
    input stack offset. -/
theorem loc_arguments_32_charact (tyl : List Typ) (ofs : Int) (p : Rpair loc)
    (h : p ∈ loc_arguments_32 tyl ofs) :
    forall_rpair (loc_argument_32_charact ofs) p := by
  induction tyl generalizing ofs p with
  | nil => simp [loc_arguments_32] at h
  | cons ty tyl ih =>
      simp only [loc_arguments_32, List.mem_cons] at h
      rcases h with rfl | htail
      · cases ty <;> simp [forall_rpair, loc_argument_32_charact] <;> omega
      · have ht := ih (ofs := ofs + slot_typesize ty) (p := p) htail
        apply forall_rpair_mono ht
        intro l hl
        exact charact32_mono hl (by have := slot_typesize_pos ty; omega)

/-- Every location produced by the ELF x86-64 algorithm is a parameter
    register or an even outgoing slot at or above its input offset. -/
theorem loc_arguments_elf64_charact (tyl : List Typ) (ir fr ofs : Int)
    (p : Rpair loc) (h : p ∈ loc_arguments_elf64 tyl ir fr ofs)
    (heven : 2 ∣ ofs) :
    forall_rpair (loc_argument_elf64_charact ofs) p := by
  induction tyl generalizing ir fr ofs p with
  | nil => simp [loc_arguments_elf64] at h
  | cons ty tyl ih =>
      cases ty <;>
        simp only [loc_arguments_elf64] at h
      all_goals
        first
        | split at h <;> rename_i hn
        all_goals
          simp only [List.mem_cons] at h
          rcases h with rfl | htail
          · simp only [forall_rpair]
            first
            | exact Or.inl (list_nth_z_mem hn)
            | exact Or.inr (list_nth_z_mem hn)
            | exact ⟨by omega, heven⟩
          · first
            | exact ih _ _ _ _ htail heven
            | have heven' : 2 ∣ ofs + 2 := by
                obtain ⟨k, hk⟩ := heven
                exact ⟨k + 1, by omega⟩
              have ht := ih _ _ _ _ htail heven'
              apply forall_rpair_mono ht
              intro l hl
              exact charactElfMono hl (by omega)

/-- Every location produced by the Win64 algorithm is a parameter register
    or an even outgoing slot at or above its input offset. -/
theorem loc_arguments_win64_charact (tyl : List Typ) (r ofs : Int)
    (p : Rpair loc) (h : p ∈ loc_arguments_win64 tyl r ofs)
    (heven : 2 ∣ ofs) :
    forall_rpair (loc_argument_win64_charact ofs) p := by
  induction tyl generalizing r ofs p with
  | nil => simp [loc_arguments_win64] at h
  | cons ty tyl ih =>
      cases ty <;>
        simp only [loc_arguments_win64] at h
      all_goals
        first
        | split at h <;> rename_i hn
        all_goals
          simp only [List.mem_cons] at h
          rcases h with rfl | htail
          · simp only [forall_rpair]
            first
            | exact Or.inl (list_nth_z_mem hn)
            | exact Or.inr (list_nth_z_mem hn)
            | exact ⟨by omega, heven⟩
          · first
            | exact ih _ _ _ htail heven
            | have heven' : 2 ∣ ofs + 2 := by
                obtain ⟨k, hk⟩ := heven
                exact ⟨k + 1, by omega⟩
              have ht := ih _ _ _ htail heven'
              apply forall_rpair_mono ht
              intro l hl
              exact charactWinMono hl (by omega)

/-- Argument locations are caller-save registers or aligned nonnegative
    outgoing stack slots. -/
theorem loc_arguments_acceptable (s : Signature) (p : Rpair loc)
    (h : p ∈ loc_arguments s) :
    forall_rpair loc_argument_acceptable p := by
  have hc := loc_arguments_elf64_charact (proj_sig_args s) 0 0 0 p
    (by simpa [loc_arguments, Archi.ptr64, Archi.win64] using h)
    (by exact ⟨0, by omega⟩)
  apply forall_rpair_mono hc
  intro l hl
  cases l with
  | R r =>
      rcases hl with hi | hf
      · simp [int_param_regs_elf64] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rfl
      · simp [float_param_regs_elf64] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rfl
  | S sl ofs ty =>
      cases sl with
      | Local => simp [loc_argument_elf64_charact] at hl
      | Incoming => simp [loc_argument_elf64_charact] at hl
      | Outgoing =>
          rcases hl with ⟨hnonneg, heven⟩
          refine ⟨hnonneg, ?_⟩
          cases ty <;> simp [typealign] at heven ⊢
          all_goals exact heven

/-- The `main` signature has no arguments. -/
theorem loc_arguments_main : loc_arguments signature_main = [] := by
  simp [loc_arguments, signature_main, proj_sig_args, Archi.ptr64,
    Archi.win64, loc_arguments_elf64]

/-! ## Normalization of results and parameters -/

/-- Small integer results need normalization after a call. -/
def return_value_needs_normalization : Xtype → Bool
  | .Xint8signed | .Xint8unsigned | .Xint16signed | .Xint16unsigned => true
  | _ => false

/-- Function parameters are already normalized on entry. -/
def parameter_needs_normalization (_ : Xtype) : Bool := false

end LCC
