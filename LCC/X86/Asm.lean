/-
  LCC — Lean C Compiler
  Port of CompCert `x86/Asm.v`.

  Abstract syntax and executable semantics for x86 assembly.
-/
import LCC.X86.Stacklayout
import LCC.Backend.Conventions
import LCC.Common.Smallstep

namespace LCC
namespace Asm

/-! ## Registers -/

inductive Ireg : Type where
  | RAX | RBX | RCX | RDX | RSI | RDI | RBP | RSP
  | R8 | R9 | R10 | R11 | R12 | R13 | R14 | R15
  deriving DecidableEq, Repr

abbrev ireg := Ireg

def ireg_eq (x y : ireg) : Decidable (x = y) := inferInstance

inductive Freg : Type where
  | XMM0 | XMM1 | XMM2 | XMM3 | XMM4 | XMM5 | XMM6 | XMM7
  | XMM8 | XMM9 | XMM10 | XMM11 | XMM12 | XMM13 | XMM14 | XMM15
  deriving DecidableEq, Repr

abbrev freg := Freg

def freg_eq (x y : freg) : Decidable (x = y) := inferInstance

inductive Crbit : Type where
  | ZF | CF | PF | SF | OF
  deriving DecidableEq, Repr

abbrev crbit := Crbit

inductive Preg : Type where
  | PC
  | IR (r : ireg)
  | FR (r : freg)
  | ST0
  | CR (b : crbit)
  | RA
  deriving DecidableEq, Repr

abbrev preg := Preg

instance : Coe ireg preg := ⟨Preg.IR⟩
instance : Coe freg preg := ⟨Preg.FR⟩
instance : Coe crbit preg := ⟨Preg.CR⟩

def preg_eq (x y : preg) : Decidable (x = y) := inferInstance

/-! ## Instruction set -/

abbrev label := Pos

inductive Addrmode : Type where
  | Addrmode (base : Option ireg) (ofs : Option (ireg × Int))
      (const : Sum Int (Ident × Ptrofs))
  deriving DecidableEq, Repr

abbrev addrmode := Addrmode

inductive Testcond : Type where
  | Cond_e | Cond_ne
  | Cond_b | Cond_be | Cond_ae | Cond_a
  | Cond_l | Cond_le | Cond_ge | Cond_g
  | Cond_p | Cond_np
  deriving DecidableEq, Repr

abbrev testcond := Testcond

inductive Instruction : Type where
  -- Moves
  | Pmov_rr (rd r₁ : ireg)
  | Pmovl_ri (rd : ireg) (n : Int32)
  | Pmovq_ri (rd : ireg) (n : Int64)
  | Pmov_rs (rd : ireg) (id : Ident)
  | Pmovl_rm (rd : ireg) (a : addrmode)
  | Pmovq_rm (rd : ireg) (a : addrmode)
  | Pmovl_mr (a : addrmode) (rs : ireg)
  | Pmovq_mr (a : addrmode) (rs : ireg)
  | Pmovsd_ff (rd r₁ : freg)
  | Pmovsd_fi (rd : freg) (n : Float)
  | Pmovsd_fm (rd : freg) (a : addrmode)
  | Pmovsd_mf (a : addrmode) (r₁ : freg)
  | Pmovss_fi (rd : freg) (n : Float32')
  | Pmovss_fm (rd : freg) (a : addrmode)
  | Pmovss_mf (a : addrmode) (r₁ : freg)
  | Pfldl_m (a : addrmode)
  | Pfstpl_m (a : addrmode)
  | Pflds_m (a : addrmode)
  | Pfstps_m (a : addrmode)
  -- Moves with conversion
  | Pmovb_mr (a : addrmode) (rs : ireg)
  | Pmovw_mr (a : addrmode) (rs : ireg)
  | Pmovzb_rr (rd rs : ireg)
  | Pmovzb_rm (rd : ireg) (a : addrmode)
  | Pmovsb_rr (rd rs : ireg)
  | Pmovsb_rm (rd : ireg) (a : addrmode)
  | Pmovzw_rr (rd rs : ireg)
  | Pmovzw_rm (rd : ireg) (a : addrmode)
  | Pmovsw_rr (rd rs : ireg)
  | Pmovsw_rm (rd : ireg) (a : addrmode)
  | Pmovzl_rr (rd rs : ireg)
  | Pmovsl_rr (rd rs : ireg)
  | Pmovls_rr (rd : ireg)
  | Pcvtsd2ss_ff (rd r₁ : freg)
  | Pcvtss2sd_ff (rd r₁ : freg)
  | Pcvttsd2si_rf (rd : ireg) (r₁ : freg)
  | Pcvtsi2sd_fr (rd : freg) (r₁ : ireg)
  | Pcvttss2si_rf (rd : ireg) (r₁ : freg)
  | Pcvtsi2ss_fr (rd : freg) (r₁ : ireg)
  | Pcvttsd2sl_rf (rd : ireg) (r₁ : freg)
  | Pcvtsl2sd_fr (rd : freg) (r₁ : ireg)
  | Pcvttss2sl_rf (rd : ireg) (r₁ : freg)
  | Pcvtsl2ss_fr (rd : freg) (r₁ : ireg)
  -- Integer arithmetic
  | Pleal (rd : ireg) (a : addrmode)
  | Pleaq (rd : ireg) (a : addrmode)
  | Pnegl (rd : ireg)
  | Pnegq (rd : ireg)
  | Paddl_ri (rd : ireg) (n : Int32)
  | Paddq_ri (rd : ireg) (n : Int64)
  | Psubl_rr (rd r₁ : ireg)
  | Psubq_rr (rd r₁ : ireg)
  | Pimull_rr (rd r₁ : ireg)
  | Pimulq_rr (rd r₁ : ireg)
  | Pimull_ri (rd : ireg) (n : Int32)
  | Pimulq_ri (rd : ireg) (n : Int64)
  | Pimull_r (r₁ : ireg)
  | Pimulq_r (r₁ : ireg)
  | Pmull_r (r₁ : ireg)
  | Pmulq_r (r₁ : ireg)
  | Pcltd
  | Pcqto
  | Pdivl (r₁ : ireg)
  | Pdivq (r₁ : ireg)
  | Pidivl (r₁ : ireg)
  | Pidivq (r₁ : ireg)
  | Pandl_rr (rd r₁ : ireg)
  | Pandq_rr (rd r₁ : ireg)
  | Pandl_ri (rd : ireg) (n : Int32)
  | Pandq_ri (rd : ireg) (n : Int64)
  | Porl_rr (rd r₁ : ireg)
  | Porq_rr (rd r₁ : ireg)
  | Porl_ri (rd : ireg) (n : Int32)
  | Porq_ri (rd : ireg) (n : Int64)
  | Pxorl_r (rd : ireg)
  | Pxorq_r (rd : ireg)
  | Pxorl_rr (rd r₁ : ireg)
  | Pxorq_rr (rd r₁ : ireg)
  | Pxorl_ri (rd : ireg) (n : Int32)
  | Pxorq_ri (rd : ireg) (n : Int64)
  | Pnotl (rd : ireg)
  | Pnotq (rd : ireg)
  | Psall_rcl (rd : ireg)
  | Psalq_rcl (rd : ireg)
  | Psall_ri (rd : ireg) (n : Int32)
  | Psalq_ri (rd : ireg) (n : Int32)
  | Pshrl_rcl (rd : ireg)
  | Pshrq_rcl (rd : ireg)
  | Pshrl_ri (rd : ireg) (n : Int32)
  | Pshrq_ri (rd : ireg) (n : Int32)
  | Psarl_rcl (rd : ireg)
  | Psarq_rcl (rd : ireg)
  | Psarl_ri (rd : ireg) (n : Int32)
  | Psarq_ri (rd : ireg) (n : Int32)
  | Pshld_ri (rd r₁ : ireg) (n : Int32)
  | Prorl_ri (rd : ireg) (n : Int32)
  | Prorq_ri (rd : ireg) (n : Int32)
  | Pcmpl_rr (r₁ r₂ : ireg)
  | Pcmpq_rr (r₁ r₂ : ireg)
  | Pcmpl_ri (r₁ : ireg) (n : Int32)
  | Pcmpq_ri (r₁ : ireg) (n : Int64)
  | Ptestl_rr (r₁ r₂ : ireg)
  | Ptestq_rr (r₁ r₂ : ireg)
  | Ptestl_ri (r₁ : ireg) (n : Int32)
  | Ptestq_ri (r₁ : ireg) (n : Int64)
  | Pcmov (c : testcond) (rd r₁ : ireg)
  | Psetcc (c : testcond) (rd : ireg)
  -- Floating-point arithmetic
  | Paddd_ff (rd r₁ : freg)
  | Psubd_ff (rd r₁ : freg)
  | Pmuld_ff (rd r₁ : freg)
  | Pdivd_ff (rd r₁ : freg)
  | Pnegd (rd : freg)
  | Pabsd (rd : freg)
  | Pcomisd_ff (r₁ r₂ : freg)
  | Pxorpd_f (rd : freg)
  | Padds_ff (rd r₁ : freg)
  | Psubs_ff (rd r₁ : freg)
  | Pmuls_ff (rd r₁ : freg)
  | Pdivs_ff (rd r₁ : freg)
  | Pnegs (rd : freg)
  | Pabss (rd : freg)
  | Pcomiss_ff (r₁ r₂ : freg)
  | Pxorps_f (rd : freg)
  -- Branches and calls
  | Pjmp_l (lbl : label)
  | Pjmp_s (symb : Ident) (sg : Signature)
  | Pjmp_r (r : ireg) (sg : Signature)
  | Pjcc (c : testcond) (lbl : label)
  | Pjcc2 (c₁ c₂ : testcond) (lbl : label)
  | Pjmptbl (r : ireg) (table : List label)
  | Pcall_s (symb : Ident) (sg : Signature)
  | Pcall_r (r : ireg) (sg : Signature)
  | Pret
  -- Saving and restoring registers
  | Pmov_rm_a (rd : ireg) (a : addrmode)
  | Pmov_mr_a (a : addrmode) (rs : ireg)
  | Pmovsd_fm_a (rd : freg) (a : addrmode)
  | Pmovsd_mf_a (a : addrmode) (r₁ : freg)
  -- Pseudo-instructions
  | Plabel (lbl : label)
  | Pallocframe (sz : Int) (ofs_ra ofs_link : Ptrofs)
  | Pfreeframe (sz : Int) (ofs_ra ofs_link : Ptrofs)
  | Pbuiltin (ef : ExternalFunction) (args : List (BuiltinArg preg))
      (res : BuiltinRes preg)
  -- Instructions not generated by Asmgen
  | Padcl_ri (rd : ireg) (n : Int32)
  | Padcl_rr (rd r₂ : ireg)
  | Paddl_mi (a : addrmode) (n : Int32)
  | Paddl_rr (rd r₂ : ireg)
  | Pbsfl (rd r₁ : ireg)
  | Pbsfq (rd r₁ : ireg)
  | Pbsrl (rd r₁ : ireg)
  | Pbsrq (rd r₁ : ireg)
  | Pbswap64 (rd : ireg)
  | Pbswap32 (rd : ireg)
  | Pbswap16 (rd : ireg)
  | Pcfi_adjust (n : Int32)
  | Pfmadd132 (rd r₂ r₃ : freg)
  | Pfmadd213 (rd r₂ r₃ : freg)
  | Pfmadd231 (rd r₂ r₃ : freg)
  | Pfmsub132 (rd r₂ r₃ : freg)
  | Pfmsub213 (rd r₂ r₃ : freg)
  | Pfmsub231 (rd r₂ r₃ : freg)
  | Pfnmadd132 (rd r₂ r₃ : freg)
  | Pfnmadd213 (rd r₂ r₃ : freg)
  | Pfnmadd231 (rd r₂ r₃ : freg)
  | Pfnmsub132 (rd r₂ r₃ : freg)
  | Pfnmsub213 (rd r₂ r₃ : freg)
  | Pfnmsub231 (rd r₂ r₃ : freg)
  | Pmaxsd (rd r₂ : freg)
  | Pminsd (rd r₂ : freg)
  | Pmovb_rm (rd : ireg) (a : addrmode)
  | Pmovq_rf (rd : ireg) (r₁ : freg)
  | Pmovsq_mr (a : addrmode) (rs : freg)
  | Pmovsq_rm (rd : freg) (a : addrmode)
  | Pmovsb
  | Pmovsw
  | Pmovw_rm (rd : ireg) (a : addrmode)
  | Pnop
  | Prep_movsl
  | Psbbl_rr (rd r₂ : ireg)
  | Psqrtsd (rd r₁ : freg)
  | Psubl_ri (rd : ireg) (n : Int32)
  | Psubq_ri (rd : ireg) (n : Int64)
  deriving DecidableEq, Repr

abbrev instruction := Instruction
abbrev code := List Instruction

structure Function : Type where
  fn_sig : Signature
  fn_code : code
  deriving Repr

abbrev function := Function
abbrev fundef := Fundef Function
abbrev program := Program fundef Unit
abbrev genv := Genv.T fundef Unit

/-! ## Register maps -/

namespace PregEq
abbrev t := preg
def eq (x y : t) : Decidable (x = y) := preg_eq x y
end PregEq

namespace Pregmap

abbrev t (A : Type u) := preg → A
def init (x : A) : t A := fun _ => x
abbrev get (r : preg) (m : t A) : A := m r
def set (r : preg) (x : A) (m : t A) : t A :=
  fun r' => if r' = r then x else m r'

@[simp] theorem gi (x : A) (r : preg) : get r (init x) = x := rfl
@[simp] theorem gss (r : preg) (x : A) (m : t A) :
    get r (set r x m) = x := by simp [set]
theorem gso (r r' : preg) (x : A) (m : t A) (h : r ≠ r') :
    get r (set r' x m) = get r m := by simp [set, h]

end Pregmap

abbrev regset := Pregmap.t Val

def undef_regs : List preg → regset → regset
  | [], rs => rs
  | r :: l, rs => undef_regs l (Pregmap.set r .Vundef rs)

def set_pair (p : Rpair preg) (v : Val) (rs : regset) : regset :=
  match p with
  | .One r => Pregmap.set r v rs
  | .Twolong rhi rlo =>
      Pregmap.set rlo (Val.loword v) (Pregmap.set rhi (Val.hiword v) rs)

def set_res : BuiltinRes preg → Val → regset → regset
  | .BR r, v, rs => Pregmap.set r v rs
  | .BR_none, _, rs => rs
  | .BR_splitlong hi lo, v, rs =>
      set_res lo (Val.loword v) (set_res hi (Val.hiword v) rs)

/-! ## Instruction and label lookup -/

def find_instr : Int → code → Option Instruction
  | _, [] => none
  | pos, i :: il => if pos = 0 then some i else find_instr (pos - 1) il

def is_label (lbl : label) : Instruction → Bool
  | .Plabel lbl' => decide (lbl = lbl')
  | _ => false

theorem is_label_correct (lbl : label) (instr : Instruction) :
    if is_label lbl instr then instr = .Plabel lbl
    else instr ≠ .Plabel lbl := by
  cases instr <;> simp [is_label, eq_comm]

def label_pos (lbl : label) : Int → code → Option Int
  | _, [] => none
  | pos, instr :: c =>
      if is_label lbl instr then some (pos + 1)
      else label_pos lbl (pos + 1) c

/-! ## Addressing modes and flags -/

private abbrev rget (rs : regset) (r : preg) : Val := rs r
private abbrev rset (rs : regset) (r : preg) (v : Val) : regset :=
  Pregmap.set r v rs

def eval_addrmode32 (ge : genv) (a : addrmode) (rs : regset) : Val :=
  match a with
  | .Addrmode base ofs const =>
      Val.add
        (match base with
         | none => .Vint I32.zero
         | some r => rs (.IR r))
        (Val.add
          (match ofs with
           | none => .Vint I32.zero
           | some (r, scale) =>
               if scale = 1 then rs (.IR r)
               else Val.mul (rs (.IR r)) (.Vint (I32.repr scale)))
          (match const with
           | .inl ofs => .Vint (I32.repr ofs)
           | .inr (id, ofs) => Genv.symbol_address ge id ofs))

def eval_addrmode64 (ge : genv) (a : addrmode) (rs : regset) : Val :=
  match a with
  | .Addrmode base ofs const =>
      Val.addl
        (match base with
         | none => .Vlong I64.zero
         | some r => rs (.IR r))
        (Val.addl
          (match ofs with
           | none => .Vlong I64.zero
           | some (r, scale) =>
               if scale = 1 then rs (.IR r)
               else Val.mull (rs (.IR r)) (.Vlong (I64.repr scale)))
          (match const with
           | .inl ofs => .Vlong (I64.repr ofs)
           | .inr (id, ofs) => Genv.symbol_address ge id ofs))

def eval_addrmode (ge : genv) (a : addrmode) (rs : regset) : Val :=
  if Archi.ptr64 then eval_addrmode64 ge a rs else eval_addrmode32 ge a rs

def compare_ints (x y : Val) (rs : regset) (m : Mem) : regset :=
  rset
    (rset
      (rset
        (rset
          (rset rs (.CR .ZF) (Val.cmpu (Mem.valid_pointer m) .Ceq x y))
          (.CR .CF) (Val.cmpu (Mem.valid_pointer m) .Clt x y))
        (.CR .SF) (Val.negative (Val.sub x y)))
      (.CR .OF) (Val.sub_overflow x y))
    (.CR .PF) .Vundef

def compare_longs (x y : Val) (rs : regset) (m : Mem) : regset :=
  rset
    (rset
      (rset
        (rset
          (rset rs (.CR .ZF)
            (Val.maketotal (Val.cmplu (Mem.valid_pointer m) .Ceq x y)))
          (.CR .CF)
            (Val.maketotal (Val.cmplu (Mem.valid_pointer m) .Clt x y)))
        (.CR .SF) (Val.negativel (Val.subl x y)))
      (.CR .OF) (Val.subl_overflow x y))
    (.CR .PF) .Vundef

def compare_floats (vx vy : Val) (rs : regset) : regset :=
  match vx, vy with
  | .Vfloat x, .Vfloat y =>
      rset
        (rset
          (rset
            (rset
              (rset rs (.CR .ZF)
                (Val.of_bool (Float.cmp .Ceq x y || !Float.ordered x y)))
              (.CR .CF) (Val.of_bool (!Float.cmp .Cge x y)))
            (.CR .PF) (Val.of_bool (!Float.ordered x y)))
          (.CR .SF) .Vundef)
        (.CR .OF) .Vundef
  | _, _ => undef_regs
      [.CR .ZF, .CR .CF, .CR .PF, .CR .SF, .CR .OF] rs

def compare_floats32 (vx vy : Val) (rs : regset) : regset :=
  match vx, vy with
  | .Vsingle x, .Vsingle y =>
      rset
        (rset
          (rset
            (rset
              (rset rs (.CR .ZF)
                (Val.of_bool (Float32'.cmp .Ceq x y || !Float32'.ordered x y)))
              (.CR .CF) (Val.of_bool (!Float32'.cmp .Cge x y)))
            (.CR .PF) (Val.of_bool (!Float32'.ordered x y)))
          (.CR .SF) .Vundef)
        (.CR .OF) .Vundef
  | _, _ => undef_regs
      [.CR .ZF, .CR .CF, .CR .PF, .CR .SF, .CR .OF] rs

def eval_testcond (c : testcond) (rs : regset) : Option Bool :=
  match c with
  | .Cond_e =>
      match rs (.CR .ZF) with
      | .Vint n => some (I32.eq n I32.one)
      | _ => none
  | .Cond_ne =>
      match rs (.CR .ZF) with
      | .Vint n => some (I32.eq n I32.zero)
      | _ => none
  | .Cond_b =>
      match rs (.CR .CF) with
      | .Vint n => some (I32.eq n I32.one)
      | _ => none
  | .Cond_be =>
      match rs (.CR .CF), rs (.CR .ZF) with
      | .Vint cf, .Vint zf => some (I32.eq cf I32.one || I32.eq zf I32.one)
      | _, _ => none
  | .Cond_ae =>
      match rs (.CR .CF) with
      | .Vint n => some (I32.eq n I32.zero)
      | _ => none
  | .Cond_a =>
      match rs (.CR .CF), rs (.CR .ZF) with
      | .Vint cf, .Vint zf => some (I32.eq cf I32.zero && I32.eq zf I32.zero)
      | _, _ => none
  | .Cond_l =>
      match rs (.CR .OF), rs (.CR .SF) with
      | .Vint ofl, .Vint sf => some (I32.eq (I32.xor ofl sf) I32.one)
      | _, _ => none
  | .Cond_le =>
      match rs (.CR .OF), rs (.CR .SF), rs (.CR .ZF) with
      | .Vint ofl, .Vint sf, .Vint zf =>
          some (I32.eq (I32.xor ofl sf) I32.one || I32.eq zf I32.one)
      | _, _, _ => none
  | .Cond_ge =>
      match rs (.CR .OF), rs (.CR .SF) with
      | .Vint ofl, .Vint sf => some (I32.eq (I32.xor ofl sf) I32.zero)
      | _, _ => none
  | .Cond_g =>
      match rs (.CR .OF), rs (.CR .SF), rs (.CR .ZF) with
      | .Vint ofl, .Vint sf, .Vint zf =>
          some (I32.eq (I32.xor ofl sf) I32.zero && I32.eq zf I32.zero)
      | _, _, _ => none
  | .Cond_p =>
      match rs (.CR .PF) with
      | .Vint n => some (I32.eq n I32.one)
      | _ => none
  | .Cond_np =>
      match rs (.CR .PF) with
      | .Vint n => some (I32.eq n I32.zero)
      | _ => none

/-! ## Single-instruction execution -/

inductive Outcome : Type where
  | Next (rs : regset) (m : Mem)
  | Stuck

abbrev outcome := Outcome

def nextinstr (rs : regset) : regset :=
  rset rs .PC (Val.offset_ptr (rs .PC) POfs.one)

def nextinstr_nf (rs : regset) : regset :=
  nextinstr (undef_regs [.CR .ZF, .CR .CF, .CR .PF, .CR .SF, .CR .OF] rs)

def goto_label (f : Function) (lbl : label) (rs : regset) (m : Mem) : Outcome :=
  match label_pos lbl 0 f.fn_code with
  | none => .Stuck
  | some pos =>
      match rs .PC with
      | .Vptr b _ => .Next (rset rs .PC (.Vptr b (POfs.repr pos))) m
      | _ => .Stuck

def exec_load (ge : genv) (chunk : MemoryChunk) (m : Mem)
    (a : addrmode) (rs : regset) (rd : preg) : Outcome :=
  match Mem.loadv chunk m (eval_addrmode ge a rs) with
  | some v => .Next (nextinstr_nf (rset rs rd v)) m
  | none => .Stuck

def exec_store (ge : genv) (chunk : MemoryChunk) (m : Mem)
    (a : addrmode) (rs : regset) (r₁ : preg)
    (destroyed : List preg) : Outcome :=
  match Mem.storev chunk m (eval_addrmode ge a rs) (rs r₁) with
  | some m' => .Next (nextinstr_nf (undef_regs destroyed rs)) m'
  | none => .Stuck

-- The corresponding executable helpers are still absent from the current
-- shared `Integers` layer.  These are the exact definitions from
-- `Integers.Make`, specialized to 32 and 64 bits.
private def divmodu2_32 (nhi nlo d : Int32) : Option (Int32 × Int32) :=
  if d = I32.zero then none
  else
    let n := I32.unsigned nhi * I32.modulus + I32.unsigned nlo
    let q := n / I32.unsigned d
    let r := n % I32.unsigned d
    if q ≤ I32.max_unsigned then some (I32.repr q, I32.repr r) else none

private def divmods2_32 (nhi nlo d : Int32) : Option (Int32 × Int32) :=
  if d = I32.zero then none
  else
    let n := I32.signed nhi * I32.modulus + I32.unsigned nlo
    let q := n.tdiv (I32.signed d)
    let r := n.tmod (I32.signed d)
    if I32.min_signed ≤ q ∧ q ≤ I32.max_signed then
      some (I32.repr q, I32.repr r)
    else none

private def divmodu2_64 (nhi nlo d : Int64) : Option (Int64 × Int64) :=
  if d = I64.zero then none
  else
    let n := I64.unsigned nhi * I64.modulus + I64.unsigned nlo
    let q := n / I64.unsigned d
    let r := n % I64.unsigned d
    if q ≤ I64.max_unsigned then some (I64.repr q, I64.repr r) else none

private def divmods2_64 (nhi nlo d : Int64) : Option (Int64 × Int64) :=
  if d = I64.zero then none
  else
    let n := I64.signed nhi * I64.modulus + I64.unsigned nlo
    let q := n.tdiv (I64.signed d)
    let r := n.tmod (I64.signed d)
    if I64.min_signed ≤ q ∧ q ≤ I64.max_signed then
      some (I64.repr q, I64.repr r)
    else none

private def exec_allocframe_result (stackBlock : Block) (rs : regset) :
    Option Mem → Outcome
  | none => .Stuck
  | some m₃ =>
      let sp := Val.Vptr stackBlock POfs.zero
      .Next (nextinstr
        (rset (rset rs (.IR .RAX) (rs (.IR .RSP))) (.IR .RSP) sp)) m₃

private def exec_allocframe_store (ofs_ra : Ptrofs) (stackBlock : Block)
    (rs : regset) : Option Mem → Outcome
  | none => .Stuck
  | some m₂ =>
      let sp := Val.Vptr stackBlock POfs.zero
      exec_allocframe_result stackBlock rs
        (Mem.storev Mptr m₂ (Val.offset_ptr sp ofs_ra) (rs .RA))

private def exec_allocframe_alloc (ofs_ra ofs_link : Ptrofs) (rs : regset) :
    Mem × Block → Outcome
  | (m₁, stackBlock) =>
      let sp := Val.Vptr stackBlock POfs.zero
      exec_allocframe_store ofs_ra stackBlock rs
        (Mem.storev Mptr m₁ (Val.offset_ptr sp ofs_link) (rs (.IR .RSP)))

/-- Semantics of the `Pallocframe` pseudo-instruction. -/
def exec_allocframe (sz : Int) (ofs_ra ofs_link : Ptrofs)
    (rs : regset) (m : Mem) : Outcome :=
  exec_allocframe_alloc ofs_ra ofs_link rs (Mem.alloc m 0 sz)

/-- Successful execution equation for `exec_allocframe`. -/
theorem exec_allocframe_success (sz : Int) (ofs_ra ofs_link : Ptrofs)
    (rs : regset) (m m₁ m₂ m₃ : Mem) (stackBlock : Block)
    (halloc : Mem.alloc m 0 sz = (m₁, stackBlock))
    (hlink : Mem.storev Mptr m₁
      (Val.offset_ptr (.Vptr stackBlock POfs.zero) ofs_link)
      (rs (.IR .RSP)) = some m₂)
    (hret : Mem.storev Mptr m₂
      (Val.offset_ptr (.Vptr stackBlock POfs.zero) ofs_ra)
      (rs .RA) = some m₃) :
    exec_allocframe sz ofs_ra ofs_link rs m =
      .Next (nextinstr
        (Pregmap.set (.IR .RSP) (.Vptr stackBlock POfs.zero)
          (Pregmap.set (.IR .RAX) (rs (.IR .RSP)) rs))) m₃ := by
  unfold exec_allocframe
  rw [halloc]
  unfold exec_allocframe_alloc
  simp only
  rw [hlink]
  unfold exec_allocframe_store
  simp only
  rw [hret]
  unfold exec_allocframe_result
  rfl

/-- `Asm.exec_instr`. -/
def exec_instr (ge : genv) (f : Function) (i : Instruction)
    (rs : regset) (m : Mem) : Outcome :=
  match i with
  -- Moves
  | .Pmov_rr rd r₁ =>
      .Next (nextinstr (rset rs (.IR rd) (rs (.IR r₁)))) m
  | .Pmovl_ri rd n =>
      .Next (nextinstr_nf (rset rs (.IR rd) (.Vint n))) m
  | .Pmovq_ri rd n =>
      .Next (nextinstr_nf (rset rs (.IR rd) (.Vlong n))) m
  | .Pmov_rs rd id =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Genv.symbol_address ge id POfs.zero))) m
  | .Pmovl_rm rd a => exec_load ge .Mint32 m a rs (.IR rd)
  | .Pmovq_rm rd a => exec_load ge .Mint64 m a rs (.IR rd)
  | .Pmovl_mr a r₁ => exec_store ge .Mint32 m a rs (.IR r₁) []
  | .Pmovq_mr a r₁ => exec_store ge .Mint64 m a rs (.IR r₁) []
  | .Pmovsd_ff rd r₁ =>
      .Next (nextinstr (rset rs (.FR rd) (rs (.FR r₁)))) m
  | .Pmovsd_fi rd n =>
      .Next (nextinstr (rset rs (.FR rd) (.Vfloat n))) m
  | .Pmovsd_fm rd a => exec_load ge .Mfloat64 m a rs (.FR rd)
  | .Pmovsd_mf a r₁ => exec_store ge .Mfloat64 m a rs (.FR r₁) []
  | .Pmovss_fi rd n =>
      .Next (nextinstr (rset rs (.FR rd) (.Vsingle n))) m
  | .Pmovss_fm rd a => exec_load ge .Mfloat32 m a rs (.FR rd)
  | .Pmovss_mf a r₁ => exec_store ge .Mfloat32 m a rs (.FR r₁) []
  | .Pfldl_m a => exec_load ge .Mfloat64 m a rs .ST0
  | .Pfstpl_m a => exec_store ge .Mfloat64 m a rs .ST0 [.ST0]
  | .Pflds_m a => exec_load ge .Mfloat32 m a rs .ST0
  | .Pfstps_m a => exec_store ge .Mfloat32 m a rs .ST0 [.ST0]
  -- Moves with conversion
  | .Pmovb_mr a r₁ => exec_store ge .Mint8unsigned m a rs (.IR r₁) []
  | .Pmovw_mr a r₁ => exec_store ge .Mint16unsigned m a rs (.IR r₁) []
  | .Pmovzb_rr rd r₁ =>
      .Next (nextinstr (rset rs (.IR rd) (Val.zero_ext 8 (rs (.IR r₁))))) m
  | .Pmovzb_rm rd a => exec_load ge .Mint8unsigned m a rs (.IR rd)
  | .Pmovsb_rr rd r₁ =>
      .Next (nextinstr (rset rs (.IR rd) (Val.sign_ext 8 (rs (.IR r₁))))) m
  | .Pmovsb_rm rd a => exec_load ge .Mint8signed m a rs (.IR rd)
  | .Pmovzw_rr rd r₁ =>
      .Next (nextinstr (rset rs (.IR rd) (Val.zero_ext 16 (rs (.IR r₁))))) m
  | .Pmovzw_rm rd a => exec_load ge .Mint16unsigned m a rs (.IR rd)
  | .Pmovsw_rr rd r₁ =>
      .Next (nextinstr (rset rs (.IR rd) (Val.sign_ext 16 (rs (.IR r₁))))) m
  | .Pmovsw_rm rd a => exec_load ge .Mint16signed m a rs (.IR rd)
  | .Pmovzl_rr rd r₁ =>
      .Next (nextinstr (rset rs (.IR rd) (Val.longofintu (rs (.IR r₁))))) m
  | .Pmovsl_rr rd r₁ =>
      .Next (nextinstr (rset rs (.IR rd) (Val.longofint (rs (.IR r₁))))) m
  | .Pmovls_rr rd =>
      .Next (nextinstr (rset rs (.IR rd) (Val.loword (rs (.IR rd))))) m
  | .Pcvtsd2ss_ff rd r₁ =>
      .Next (nextinstr (rset rs (.FR rd) (Val.singleoffloat (rs (.FR r₁))))) m
  | .Pcvtss2sd_ff rd r₁ =>
      .Next (nextinstr (rset rs (.FR rd) (Val.floatofsingle (rs (.FR r₁))))) m
  | .Pcvttsd2si_rf rd r₁ =>
      .Next (nextinstr
        (rset rs (.IR rd) (Val.maketotal (Val.intoffloat (rs (.FR r₁)))))) m
  | .Pcvtsi2sd_fr rd r₁ =>
      .Next (nextinstr
        (rset rs (.FR rd) (Val.maketotal (Val.floatofint (rs (.IR r₁)))))) m
  | .Pcvttss2si_rf rd r₁ =>
      .Next (nextinstr
        (rset rs (.IR rd) (Val.maketotal (Val.intofsingle (rs (.FR r₁)))))) m
  | .Pcvtsi2ss_fr rd r₁ =>
      .Next (nextinstr
        (rset rs (.FR rd) (Val.maketotal (Val.singleofint (rs (.IR r₁)))))) m
  | .Pcvttsd2sl_rf rd r₁ =>
      .Next (nextinstr
        (rset rs (.IR rd) (Val.maketotal (Val.longoffloat (rs (.FR r₁)))))) m
  | .Pcvtsl2sd_fr rd r₁ =>
      .Next (nextinstr
        (rset rs (.FR rd) (Val.maketotal (Val.floatoflong (rs (.IR r₁)))))) m
  | .Pcvttss2sl_rf rd r₁ =>
      .Next (nextinstr
        (rset rs (.IR rd) (Val.maketotal (Val.longofsingle (rs (.FR r₁)))))) m
  | .Pcvtsl2ss_fr rd r₁ =>
      .Next (nextinstr
        (rset rs (.FR rd) (Val.maketotal (Val.singleoflong (rs (.IR r₁)))))) m
  -- Integer arithmetic
  | .Pleal rd a =>
      .Next (nextinstr (rset rs (.IR rd) (eval_addrmode32 ge a rs))) m
  | .Pleaq rd a =>
      .Next (nextinstr (rset rs (.IR rd) (eval_addrmode64 ge a rs))) m
  | .Pnegl rd =>
      .Next (nextinstr_nf (rset rs (.IR rd) (Val.neg (rs (.IR rd))))) m
  | .Pnegq rd =>
      .Next (nextinstr_nf (rset rs (.IR rd) (Val.negl (rs (.IR rd))))) m
  | .Paddl_ri rd n =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.add (rs (.IR rd)) (.Vint n)))) m
  | .Paddq_ri rd n =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.addl (rs (.IR rd)) (.Vlong n)))) m
  | .Psubl_rr rd r₁ =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.sub (rs (.IR rd)) (rs (.IR r₁))))) m
  | .Psubq_rr rd r₁ =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.subl (rs (.IR rd)) (rs (.IR r₁))))) m
  | .Pimull_rr rd r₁ =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.mul (rs (.IR rd)) (rs (.IR r₁))))) m
  | .Pimulq_rr rd r₁ =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.mull (rs (.IR rd)) (rs (.IR r₁))))) m
  | .Pimull_ri rd n =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.mul (rs (.IR rd)) (.Vint n)))) m
  | .Pimulq_ri rd n =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.mull (rs (.IR rd)) (.Vlong n)))) m
  | .Pimull_r r₁ =>
      .Next (nextinstr_nf
        (rset (rset rs (.IR .RAX)
          (Val.mul (rs (.IR .RAX)) (rs (.IR r₁)))) (.IR .RDX)
          (Val.mulhs (rs (.IR .RAX)) (rs (.IR r₁))))) m
  | .Pimulq_r r₁ =>
      .Next (nextinstr_nf
        (rset (rset rs (.IR .RAX)
          (Val.mull (rs (.IR .RAX)) (rs (.IR r₁)))) (.IR .RDX)
          (Val.mullhs (rs (.IR .RAX)) (rs (.IR r₁))))) m
  | .Pmull_r r₁ =>
      .Next (nextinstr_nf
        (rset (rset rs (.IR .RAX)
          (Val.mul (rs (.IR .RAX)) (rs (.IR r₁)))) (.IR .RDX)
          (Val.mulhu (rs (.IR .RAX)) (rs (.IR r₁))))) m
  | .Pmulq_r r₁ =>
      .Next (nextinstr_nf
        (rset (rset rs (.IR .RAX)
          (Val.mull (rs (.IR .RAX)) (rs (.IR r₁)))) (.IR .RDX)
          (Val.mullhu (rs (.IR .RAX)) (rs (.IR r₁))))) m
  | .Pcltd =>
      .Next (nextinstr_nf (rset rs (.IR .RDX)
        (Val.shr (rs (.IR .RAX)) (.Vint (I32.repr 31))))) m
  | .Pcqto =>
      .Next (nextinstr_nf (rset rs (.IR .RDX)
        (Val.shrl (rs (.IR .RAX)) (.Vint (I32.repr 63))))) m
  | .Pdivl r₁ =>
      match rs (.IR .RDX), rs (.IR .RAX), rs (.IR r₁) with
      | .Vint nh, .Vint nl, .Vint d =>
          match divmodu2_32 nh nl d with
          | some (q, r) => .Next (nextinstr_nf
              (rset (rset rs (.IR .RAX) (.Vint q)) (.IR .RDX) (.Vint r))) m
          | none => .Stuck
      | _, _, _ => .Stuck
  | .Pdivq r₁ =>
      match rs (.IR .RDX), rs (.IR .RAX), rs (.IR r₁) with
      | .Vlong nh, .Vlong nl, .Vlong d =>
          match divmodu2_64 nh nl d with
          | some (q, r) => .Next (nextinstr_nf
              (rset (rset rs (.IR .RAX) (.Vlong q)) (.IR .RDX) (.Vlong r))) m
          | none => .Stuck
      | _, _, _ => .Stuck
  | .Pidivl r₁ =>
      match rs (.IR .RDX), rs (.IR .RAX), rs (.IR r₁) with
      | .Vint nh, .Vint nl, .Vint d =>
          match divmods2_32 nh nl d with
          | some (q, r) => .Next (nextinstr_nf
              (rset (rset rs (.IR .RAX) (.Vint q)) (.IR .RDX) (.Vint r))) m
          | none => .Stuck
      | _, _, _ => .Stuck
  | .Pidivq r₁ =>
      match rs (.IR .RDX), rs (.IR .RAX), rs (.IR r₁) with
      | .Vlong nh, .Vlong nl, .Vlong d =>
          match divmods2_64 nh nl d with
          | some (q, r) => .Next (nextinstr_nf
              (rset (rset rs (.IR .RAX) (.Vlong q)) (.IR .RDX) (.Vlong r))) m
          | none => .Stuck
      | _, _, _ => .Stuck
  | .Pandl_rr rd r₁ =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.and (rs (.IR rd)) (rs (.IR r₁))))) m
  | .Pandq_rr rd r₁ =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.andl (rs (.IR rd)) (rs (.IR r₁))))) m
  | .Pandl_ri rd n =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.and (rs (.IR rd)) (.Vint n)))) m
  | .Pandq_ri rd n =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.andl (rs (.IR rd)) (.Vlong n)))) m
  | .Porl_rr rd r₁ =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.or (rs (.IR rd)) (rs (.IR r₁))))) m
  | .Porq_rr rd r₁ =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.orl (rs (.IR rd)) (rs (.IR r₁))))) m
  | .Porl_ri rd n =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.or (rs (.IR rd)) (.Vint n)))) m
  | .Porq_ri rd n =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.orl (rs (.IR rd)) (.Vlong n)))) m
  | .Pxorl_r rd =>
      .Next (nextinstr_nf (rset rs (.IR rd) Vzero)) m
  | .Pxorq_r rd =>
      .Next (nextinstr_nf (rset rs (.IR rd) (.Vlong I64.zero))) m
  | .Pxorl_rr rd r₁ =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.xor (rs (.IR rd)) (rs (.IR r₁))))) m
  | .Pxorq_rr rd r₁ =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.xorl (rs (.IR rd)) (rs (.IR r₁))))) m
  | .Pxorl_ri rd n =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.xor (rs (.IR rd)) (.Vint n)))) m
  | .Pxorq_ri rd n =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.xorl (rs (.IR rd)) (.Vlong n)))) m
  | .Pnotl rd =>
      .Next (nextinstr_nf (rset rs (.IR rd) (Val.notint (rs (.IR rd))))) m
  | .Pnotq rd =>
      .Next (nextinstr_nf (rset rs (.IR rd) (Val.notl (rs (.IR rd))))) m
  | .Psall_rcl rd =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.shl (rs (.IR rd)) (rs (.IR .RCX))))) m
  | .Psalq_rcl rd =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.shll (rs (.IR rd)) (rs (.IR .RCX))))) m
  | .Psall_ri rd n =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.shl (rs (.IR rd)) (.Vint n)))) m
  | .Psalq_ri rd n =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.shll (rs (.IR rd)) (.Vint n)))) m
  | .Pshrl_rcl rd =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.shru (rs (.IR rd)) (rs (.IR .RCX))))) m
  | .Pshrq_rcl rd =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.shrlu (rs (.IR rd)) (rs (.IR .RCX))))) m
  | .Pshrl_ri rd n =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.shru (rs (.IR rd)) (.Vint n)))) m
  | .Pshrq_ri rd n =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.shrlu (rs (.IR rd)) (.Vint n)))) m
  | .Psarl_rcl rd =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.shr (rs (.IR rd)) (rs (.IR .RCX))))) m
  | .Psarq_rcl rd =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.shrl (rs (.IR rd)) (rs (.IR .RCX))))) m
  | .Psarl_ri rd n =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.shr (rs (.IR rd)) (.Vint n)))) m
  | .Psarq_ri rd n =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.shrl (rs (.IR rd)) (.Vint n)))) m
  | .Pshld_ri rd r₁ n =>
      .Next (nextinstr_nf (rset rs (.IR rd)
        (Val.or (Val.shl (rs (.IR rd)) (.Vint n))
          (Val.shru (rs (.IR r₁)) (.Vint (I32.sub I32.iwordsize n)))))) m
  | .Prorl_ri rd n =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.ror (rs (.IR rd)) (.Vint n)))) m
  | .Prorq_ri rd n =>
      .Next (nextinstr_nf
        (rset rs (.IR rd) (Val.rorl (rs (.IR rd)) (.Vint n)))) m
  | .Pcmpl_rr r₁ r₂ =>
      .Next (nextinstr (compare_ints (rs (.IR r₁)) (rs (.IR r₂)) rs m)) m
  | .Pcmpq_rr r₁ r₂ =>
      .Next (nextinstr (compare_longs (rs (.IR r₁)) (rs (.IR r₂)) rs m)) m
  | .Pcmpl_ri r₁ n =>
      .Next (nextinstr (compare_ints (rs (.IR r₁)) (.Vint n) rs m)) m
  | .Pcmpq_ri r₁ n =>
      .Next (nextinstr (compare_longs (rs (.IR r₁)) (.Vlong n) rs m)) m
  | .Ptestl_rr r₁ r₂ =>
      .Next (nextinstr
        (compare_ints (Val.and (rs (.IR r₁)) (rs (.IR r₂))) Vzero rs m)) m
  | .Ptestq_rr r₁ r₂ =>
      .Next (nextinstr (compare_longs
        (Val.andl (rs (.IR r₁)) (rs (.IR r₂))) (.Vlong I64.zero) rs m)) m
  | .Ptestl_ri r₁ n =>
      .Next (nextinstr
        (compare_ints (Val.and (rs (.IR r₁)) (.Vint n)) Vzero rs m)) m
  | .Ptestq_ri r₁ n =>
      .Next (nextinstr (compare_longs
        (Val.andl (rs (.IR r₁)) (.Vlong n)) (.Vlong I64.zero) rs m)) m
  | .Pcmov c rd r₁ =>
      let v := match eval_testcond c rs with
        | some b => if b then rs (.IR r₁) else rs (.IR rd)
        | none => .Vundef
      .Next (nextinstr (rset rs (.IR rd) v)) m
  | .Psetcc c rd =>
      .Next (nextinstr
        (rset rs (.IR rd) (Val.of_optbool (eval_testcond c rs)))) m
  -- Double-precision floating-point arithmetic
  | .Paddd_ff rd r₁ =>
      .Next (nextinstr
        (rset rs (.FR rd) (Val.addf (rs (.FR rd)) (rs (.FR r₁))))) m
  | .Psubd_ff rd r₁ =>
      .Next (nextinstr
        (rset rs (.FR rd) (Val.subf (rs (.FR rd)) (rs (.FR r₁))))) m
  | .Pmuld_ff rd r₁ =>
      .Next (nextinstr
        (rset rs (.FR rd) (Val.mulf (rs (.FR rd)) (rs (.FR r₁))))) m
  | .Pdivd_ff rd r₁ =>
      .Next (nextinstr
        (rset rs (.FR rd) (Val.divf (rs (.FR rd)) (rs (.FR r₁))))) m
  | .Pnegd rd =>
      .Next (nextinstr (rset rs (.FR rd) (Val.negf (rs (.FR rd))))) m
  | .Pabsd rd =>
      .Next (nextinstr (rset rs (.FR rd) (Val.absf (rs (.FR rd))))) m
  | .Pcomisd_ff r₁ r₂ =>
      .Next (nextinstr (compare_floats (rs (.FR r₁)) (rs (.FR r₂)) rs)) m
  | .Pxorpd_f rd =>
      .Next (nextinstr_nf (rset rs (.FR rd) (.Vfloat Float.zero))) m
  | .Pmaxsd rd r₁ =>
      .Next (nextinstr (rset rs (.FR rd) (maxf (rs (.FR rd)) (rs (.FR r₁))))) m
  | .Pminsd rd r₁ =>
      .Next (nextinstr (rset rs (.FR rd) (minf (rs (.FR rd)) (rs (.FR r₁))))) m
  -- Single-precision floating-point arithmetic
  | .Padds_ff rd r₁ =>
      .Next (nextinstr
        (rset rs (.FR rd) (Val.addfs (rs (.FR rd)) (rs (.FR r₁))))) m
  | .Psubs_ff rd r₁ =>
      .Next (nextinstr
        (rset rs (.FR rd) (Val.subfs (rs (.FR rd)) (rs (.FR r₁))))) m
  | .Pmuls_ff rd r₁ =>
      .Next (nextinstr
        (rset rs (.FR rd) (Val.mulfs (rs (.FR rd)) (rs (.FR r₁))))) m
  | .Pdivs_ff rd r₁ =>
      .Next (nextinstr
        (rset rs (.FR rd) (Val.divfs (rs (.FR rd)) (rs (.FR r₁))))) m
  | .Pnegs rd =>
      .Next (nextinstr (rset rs (.FR rd) (Val.negfs (rs (.FR rd))))) m
  | .Pabss rd =>
      .Next (nextinstr (rset rs (.FR rd) (Val.absfs (rs (.FR rd))))) m
  | .Pcomiss_ff r₁ r₂ =>
      .Next (nextinstr
        (compare_floats32 (rs (.FR r₁)) (rs (.FR r₂)) rs)) m
  | .Pxorps_f rd =>
      .Next (nextinstr_nf (rset rs (.FR rd) (.Vsingle Float32'.zero))) m
  -- Branches and calls
  | .Pjmp_l lbl => goto_label f lbl rs m
  | .Pjmp_s id _ =>
      .Next (rset rs .PC (Genv.symbol_address ge id POfs.zero)) m
  | .Pjmp_r r _ => .Next (rset rs .PC (rs (.IR r))) m
  | .Pjcc cond lbl =>
      match eval_testcond cond rs with
      | some true => goto_label f lbl rs m
      | some false => .Next (nextinstr rs) m
      | none => .Stuck
  | .Pjcc2 cond₁ cond₂ lbl =>
      match eval_testcond cond₁ rs, eval_testcond cond₂ rs with
      | some true, some true => goto_label f lbl rs m
      | some _, some _ => .Next (nextinstr rs) m
      | _, _ => .Stuck
  | .Pjmptbl r table =>
      match rs (.IR r) with
      | .Vint n =>
          match list_nth_z table (I32.unsigned n) with
          | none => .Stuck
          | some lbl => goto_label f lbl
              (rset (rset rs (.IR .RAX) .Vundef) (.IR .RDX) .Vundef) m
      | _ => .Stuck
  | .Pcall_s id _ =>
      .Next (rset
        (rset rs .RA (Val.offset_ptr (rs .PC) POfs.one)) .PC
        (Genv.symbol_address ge id POfs.zero)) m
  | .Pcall_r r _ =>
      .Next (rset
        (rset rs .RA (Val.offset_ptr (rs .PC) POfs.one)) .PC
        (rs (.IR r))) m
  | .Pret => .Next (rset rs .PC (rs .RA)) m
  -- Saving and restoring registers
  | .Pmov_rm_a rd a =>
      exec_load ge (if Archi.ptr64 then .Many64 else .Many32) m a rs (.IR rd)
  | .Pmov_mr_a a r₁ =>
      exec_store ge (if Archi.ptr64 then .Many64 else .Many32) m a rs (.IR r₁) []
  | .Pmovsd_fm_a rd a => exec_load ge .Many64 m a rs (.FR rd)
  | .Pmovsd_mf_a a r₁ => exec_store ge .Many64 m a rs (.FR r₁) []
  -- Pseudo-instructions
  | .Plabel _ => .Next (nextinstr rs) m
  | .Pallocframe sz ofs_ra ofs_link =>
      exec_allocframe sz ofs_ra ofs_link rs m
  | .Pfreeframe sz ofs_ra ofs_link =>
      match Mem.loadv Mptr m (Val.offset_ptr (rs (.IR .RSP)) ofs_ra) with
      | none => .Stuck
      | some ra =>
          match Mem.loadv Mptr m (Val.offset_ptr (rs (.IR .RSP)) ofs_link) with
          | none => .Stuck
          | some sp =>
              match rs (.IR .RSP) with
              | .Vptr stackBlock _ =>
                  match Mem.free m stackBlock 0 sz with
                  | none => .Stuck
                  | some m' => .Next (nextinstr
                      (rset (rset rs (.IR .RSP) sp) .RA ra)) m'
              | _ => .Stuck
  | .Pbuiltin _ _ _ => .Stuck
  -- Instructions not generated by Asmgen are deliberately stuck.
  | .Padcl_ri _ _ | .Padcl_rr _ _ | .Paddl_mi _ _ | .Paddl_rr _ _
  | .Pbsfl _ _ | .Pbsfq _ _ | .Pbsrl _ _ | .Pbsrq _ _
  | .Pbswap64 _ | .Pbswap32 _ | .Pbswap16 _ | .Pcfi_adjust _
  | .Pfmadd132 _ _ _ | .Pfmadd213 _ _ _ | .Pfmadd231 _ _ _
  | .Pfmsub132 _ _ _ | .Pfmsub213 _ _ _ | .Pfmsub231 _ _ _
  | .Pfnmadd132 _ _ _ | .Pfnmadd213 _ _ _ | .Pfnmadd231 _ _ _
  | .Pfnmsub132 _ _ _ | .Pfnmsub213 _ _ _ | .Pfnmsub231 _ _ _
  | .Pmovb_rm _ _ | .Pmovq_rf _ _ | .Pmovsq_rm _ _ | .Pmovsq_mr _ _
  | .Pmovsb | .Pmovsw | .Pmovw_rm _ _ | .Pnop | .Prep_movsl
  | .Psbbl_rr _ _ | .Psqrtsd _ _ | .Psubl_ri _ _ | .Psubq_ri _ _ =>
      .Stuck

/-- Specialized equation for executing `Pallocframe`. -/
theorem exec_instr_Pallocframe (ge : genv) (f : Function)
    (sz : Int) (ofs_ra ofs_link : Ptrofs) (rs : regset) (m : Mem) :
    exec_instr ge f (.Pallocframe sz ofs_ra ofs_link) rs m =
      exec_allocframe sz ofs_ra ofs_link rs m := by
  rfl

/-! ## External calls and machine states -/

def preg_of : mreg → preg
  | .AX => .IR .RAX
  | .BX => .IR .RBX
  | .CX => .IR .RCX
  | .DX => .IR .RDX
  | .SI => .IR .RSI
  | .DI => .IR .RDI
  | .BP => .IR .RBP
  | .R8 => .IR .R8
  | .R9 => .IR .R9
  | .R10 => .IR .R10
  | .R11 => .IR .R11
  | .R12 => .IR .R12
  | .R13 => .IR .R13
  | .R14 => .IR .R14
  | .R15 => .IR .R15
  | .X0 => .FR .XMM0
  | .X1 => .FR .XMM1
  | .X2 => .FR .XMM2
  | .X3 => .FR .XMM3
  | .X4 => .FR .XMM4
  | .X5 => .FR .XMM5
  | .X6 => .FR .XMM6
  | .X7 => .FR .XMM7
  | .X8 => .FR .XMM8
  | .X9 => .FR .XMM9
  | .X10 => .FR .XMM10
  | .X11 => .FR .XMM11
  | .X12 => .FR .XMM12
  | .X13 => .FR .XMM13
  | .X14 => .FR .XMM14
  | .X15 => .FR .XMM15
  | .FP0 => .ST0

def undef_caller_save_regs (rs : regset) : regset :=
  fun r =>
    if decide (r = Preg.IR .RSP) ||
        decide (r ∈ (all_mregs.filter is_callee_save).map preg_of)
    then rs r
    else .Vundef

inductive ExtcallArg (rs : regset) (m : Mem) : Loc → Val → Prop where
  | extcall_arg_reg (r : mreg) :
      ExtcallArg rs m (.R r) (rs (preg_of r))
  | extcall_arg_stack (ofs : Int) (ty : Typ) (bofs : Int) (v : Val)
      (hbofs : bofs = Stacklayout.fe_ofs_arg + 4 * ofs)
      (hload : Mem.loadv (chunk_of_type ty) m
        (Val.offset_ptr (rs (.IR .RSP)) (POfs.repr bofs)) = some v) :
      ExtcallArg rs m (.S .Outgoing ofs ty) v

inductive ExtcallArgPair (rs : regset) (m : Mem) : Rpair Loc → Val → Prop where
  | extcall_arg_one (l : Loc) (v : Val)
      (harg : ExtcallArg rs m l v) :
      ExtcallArgPair rs m (.One l) v
  | extcall_arg_twolong (hi lo : Loc) (vhi vlo : Val)
      (hhi : ExtcallArg rs m hi vhi)
      (hlo : ExtcallArg rs m lo vlo) :
      ExtcallArgPair rs m (.Twolong hi lo) (Val.longofwords vhi vlo)

def extcall_arguments (rs : regset) (m : Mem) (sg : Signature)
    (args : List Val) : Prop :=
  ListForall2 (ExtcallArgPair rs m) (loc_arguments sg) args

def loc_external_result (sg : Signature) : Rpair preg :=
  map_rpair preg_of (loc_result sg)

inductive State : Type where
  | State (rs : regset) (m : Mem)

/-! ## Small-step and whole-program semantics -/

inductive Step [ExternalCalls] (ge : genv) : State → Trace → State → Prop where
  | exec_step_internal (b : Block) (ofs : Ptrofs) (f : Function)
      (i : Instruction) (rs : regset) (m : Mem) (rs' : regset) (m' : Mem)
      (hpc : rs .PC = .Vptr b ofs)
      (hfun : Genv.find_funct_ptr ge b = some (.Internal f))
      (hinstr : find_instr (POfs.unsigned ofs) f.fn_code = some i)
      (hexec : exec_instr ge f i rs m = .Next rs' m') :
      Step ge (.State rs m) E0 (.State rs' m')
  | exec_step_builtin (b : Block) (ofs : Ptrofs) (f : Function)
      (ef : ExternalFunction) (args : List (BuiltinArg preg))
      (res : BuiltinRes preg) (rs : regset) (m : Mem) (vargs : List Val)
      (t : Trace) (vres : Val) (rs' : regset) (m' : Mem)
      (hpc : rs .PC = .Vptr b ofs)
      (hfun : Genv.find_funct_ptr ge b = some (.Internal f))
      (hinstr : find_instr (POfs.unsigned ofs) f.fn_code =
        some (.Pbuiltin ef args res))
      (hargs : EvalBuiltinArgs (Genv.to_senv ge) rs (rs (.IR .RSP))
        m args vargs)
      (hext : external_call ef (Genv.to_senv ge) vargs m t vres m')
      (hrs : rs' = nextinstr_nf
        (set_res res vres
          (undef_regs ((destroyed_by_builtin ef).map preg_of) rs))) :
      Step ge (.State rs m) t (.State rs' m')
  | exec_step_external (b : Block) (ef : ExternalFunction)
      (args : List Val) (result : Val) (rs : regset) (m : Mem)
      (t : Trace) (rs' : regset) (m' : Mem)
      (hpc : rs .PC = .Vptr b POfs.zero)
      (hfun : Genv.find_funct_ptr ge b = some (.External ef))
      (hargs : extcall_arguments rs m (ef_sig ef) args)
      (hext : external_call ef (Genv.to_senv ge) args m t result m')
      (hrs : rs' = rset
        (set_pair (loc_external_result (ef_sig ef)) result
          (undef_caller_save_regs rs)) .PC (rs .RA)) :
      Step ge (.State rs m) t (.State rs' m')

inductive InitialState (p : program) : State → Prop where
  | initial_state_intro (m₀ : Mem)
      (hmem : Genv.init_mem p = some m₀) :
      InitialState p (.State (rset
        (rset
          (rset (Pregmap.init .Vundef) .PC
            (Genv.symbol_address (Genv.globalenv p) p.prog_main POfs.zero))
          .RA Vnullptr)
        (.IR .RSP) Vnullptr) m₀)

inductive FinalState : State → Int32 → Prop where
  | final_state_intro (rs : regset) (m : Mem) (r : Int32)
      (hpc : rs .PC = Vnullptr)
      (hresult : rs (.IR .RAX) = .Vint r) :
      FinalState (.State rs m) r

def semantics [ExternalCalls] (p : program) : Smallstep.Semantics :=
  Smallstep.Semantics.ofGenv Step (InitialState p) FinalState
    (Genv.globalenv p)

/-! ## Determinacy -/

private theorem extcall_arg_determ {rs : regset} {m : Mem}
    {l : Loc} {v₁ v₂ : Val}
    (h₁ : ExtcallArg rs m l v₁) (h₂ : ExtcallArg rs m l v₂) : v₁ = v₂ := by
  cases h₁ <;> cases h₂ <;> simp_all

private theorem extcall_arg_pair_determ {rs : regset} {m : Mem}
    {p : Rpair Loc} {v₁ v₂ : Val}
    (h₁ : ExtcallArgPair rs m p v₁)
    (h₂ : ExtcallArgPair rs m p v₂) : v₁ = v₂ := by
  cases h₁ <;> cases h₂
  · exact extcall_arg_determ ‹ExtcallArg rs m _ _› ‹ExtcallArg rs m _ _›
  · congr 1
    · exact extcall_arg_determ ‹ExtcallArg rs m _ _› ‹ExtcallArg rs m _ _›
    · exact extcall_arg_determ ‹ExtcallArg rs m _ _› ‹ExtcallArg rs m _ _›

private theorem extcall_arg_pairs_determ {rs : regset} {m : Mem} :
    ∀ {ps args₁}, ListForall2 (ExtcallArgPair rs m) ps args₁ →
      ∀ {args₂}, ListForall2 (ExtcallArgPair rs m) ps args₂ → args₁ = args₂ := by
  intro ps args₁ h₁
  induction h₁ with
  | nil =>
      intro args₂ h₂
      cases h₂
      rfl
  | cons hp ht ih =>
      intro args₂ h₂
      cases h₂ with
      | cons hp₂ ht₂ =>
          have hv := extcall_arg_pair_determ hp hp₂
          subst hv
          rw [ih ht₂]

/-- `Asm.extcall_arguments_determ`. -/
theorem extcall_arguments_determ (rs : regset) (m : Mem) (sg : Signature)
    (args₁ args₂ : List Val)
    (h₁ : extcall_arguments rs m sg args₁)
    (h₂ : extcall_arguments rs m sg args₂) : args₁ = args₂ := by
  exact extcall_arg_pairs_determ h₁ h₂

private theorem step_determ [ExternalCalls] (ge : genv)
    {s s₁ s₂ : State} {t₁ t₂ : Trace}
    (h₁ : Step ge s t₁ s₁) (h₂ : Step ge s t₂ s₂) :
    MatchTraces (Genv.to_senv ge) t₁ t₂ ∧ (t₁ = t₂ → s₁ = s₂) := by
  cases h₁ <;> cases h₂
  case exec_step_internal.exec_step_internal =>
    rename_i b₁ ofs₁ f₁ i₁ rs m rs₁ m₁ hpc₁ hfun₁ hinstr₁ hexec₁
      b₂ ofs₂ f₂ i₂ rs₂ m₂ hfun₂ hinstr₂ hpc₂ hexec₂
    have hp : b₁ = b₂ ∧ ofs₁ = ofs₂ := by
      simpa using hpc₁.symm.trans hpc₂
    rcases hp with ⟨rfl, rfl⟩
    have hf : f₁ = f₂ := by
      simpa using Option.some.inj (hfun₁.symm.trans hfun₂)
    subst f₂
    have hi : i₁ = i₂ := Option.some.inj (hinstr₁.symm.trans hinstr₂)
    subst i₂
    have ho : rs₁ = rs₂ ∧ m₁ = m₂ := by
      simpa using hexec₁.symm.trans hexec₂
    rcases ho with ⟨rfl, rfl⟩
    exact ⟨.match_traces_E0, fun _ => rfl⟩
  case exec_step_internal.exec_step_builtin =>
    rename_i b₁ ofs₁ f₁ i rs m rs₁ m₁ hpc₁ hfun₁ hinstr₁ hexec₁
      b₂ ofs₂ f₂ ef args res vargs vres rs₂ m₂ hfun₂ hinstr₂
      hpc₂ hrs₂ hargs₂ hext₂
    have hp : b₁ = b₂ ∧ ofs₁ = ofs₂ := by
      simpa using hpc₁.symm.trans hpc₂
    rcases hp with ⟨rfl, rfl⟩
    have hf : f₁ = f₂ := by
      simpa using Option.some.inj (hfun₁.symm.trans hfun₂)
    subst f₂
    have hi : i = .Pbuiltin ef args res :=
      Option.some.inj (hinstr₁.symm.trans hinstr₂)
    subst i
    change Outcome.Stuck = .Next rs₁ m₁ at hexec₁
    cases hexec₁
  case exec_step_internal.exec_step_external =>
    rename_i b₁ ofs f i rs m rs₁ m₁ hpc₁ hfun₁ hinstr hexec
      b₂ ef args result rs₂ m₂ hfun₂ hpc₂ hrs hargs hext
    have hp : b₁ = b₂ := by
      have : b₁ = b₂ ∧ ofs = POfs.zero := by
        simpa using hpc₁.symm.trans hpc₂
      exact this.1
    subst b₂
    have hbad := Option.some.inj (hfun₁.symm.trans hfun₂)
    cases hbad
  case exec_step_builtin.exec_step_internal =>
    rename_i b₁ ofs₁ f₁ ef args res rs m vargs vres rs₁ m₁ hpc₁ hfun₁
      hinstr₁ hargs₁ hrs₁ hext₁ b₂ ofs₂ f₂ i rs₂ m₂ hfun₂
      hinstr₂ hpc₂ hexec₂
    have hp : b₁ = b₂ ∧ ofs₁ = ofs₂ := by
      simpa using hpc₁.symm.trans hpc₂
    rcases hp with ⟨rfl, rfl⟩
    have hf : f₁ = f₂ := by
      simpa using Option.some.inj (hfun₁.symm.trans hfun₂)
    subst f₂
    have hi : i = .Pbuiltin ef args res :=
      Option.some.inj (hinstr₂.symm.trans hinstr₁)
    subst i
    change Outcome.Stuck = .Next rs₂ m₂ at hexec₂
    cases hexec₂
  case exec_step_builtin.exec_step_builtin =>
    rename_i b₁ ofs₁ f₁ ef₁ args₁ res₁ rs m vargs₁ vres₁ rs₁ m₁
      hpc₁ hfun₁ hinstr₁ hargs₁ hrs₁ hext₁ b₂ ofs₂ f₂ ef₂ args₂ res₂
      vargs₂ vres₂ rs₂ m₂ hfun₂ hinstr₂ hpc₂ hrs₂ hargs₂ hext₂
    have hp : b₁ = b₂ ∧ ofs₁ = ofs₂ := by
      simpa using hpc₁.symm.trans hpc₂
    rcases hp with ⟨rfl, rfl⟩
    have hf : f₁ = f₂ := by
      simpa using Option.some.inj (hfun₁.symm.trans hfun₂)
    subst f₂
    have hi : ef₁ = ef₂ ∧ args₁ = args₂ ∧ res₁ = res₂ := by
      simpa using Option.some.inj (hinstr₁.symm.trans hinstr₂)
    rcases hi with ⟨rfl, rfl, rfl⟩
    have hvargs : vargs₂ = vargs₁ := eval_builtin_args_determ hargs₁ hargs₂
    subst vargs₂
    obtain ⟨hmatch, hdet⟩ :=
      external_call_determ ef₁ (Genv.to_senv ge) vargs₁ m
        t₁ vres₁ m₁ t₂ vres₂ m₂ hext₁ hext₂
    refine ⟨hmatch, fun ht => ?_⟩
    obtain ⟨hv, hm⟩ := hdet ht
    subst vres₂
    subst m₂
    rw [hrs₁, hrs₂]
  case exec_step_builtin.exec_step_external =>
    rename_i b₁ ofs f ef₁ args₁ res rs m vargs vres rs₁ m₁ hpc₁ hfun₁
      hinstr hargs₁ hrs₁ hext₁ b₂ ef₂ args₂ result rs₂ m₂ hfun₂ hpc₂ hrs₂ hargs₂ hext₂
    have hp : b₁ = b₂ := by
      have : b₁ = b₂ ∧ ofs = POfs.zero := by
        simpa using hpc₁.symm.trans hpc₂
      exact this.1
    subst b₂
    have hbad := Option.some.inj (hfun₁.symm.trans hfun₂)
    cases hbad
  case exec_step_external.exec_step_internal =>
    rename_i b₁ ef args result rs m rs₁ m₁ hpc₁ hfun₁ hargs hrs hext
      b₂ ofs f i rs₂ m₂ hfun₂ hinstr hpc₂ hexec
    have hp : b₁ = b₂ := by
      have : b₁ = b₂ ∧ POfs.zero = ofs := by
        simpa using hpc₁.symm.trans hpc₂
      exact this.1
    subst b₂
    have hbad := Option.some.inj (hfun₁.symm.trans hfun₂)
    cases hbad
  case exec_step_external.exec_step_builtin =>
    rename_i b₁ ef₁ args₁ result rs m rs₁ m₁ hpc₁ hfun₁ hargs₁ hrs₁ hext₁
      b₂ ofs f ef₂ args₂ res vargs vres rs₂ m₂ hfun₂ hinstr hpc₂ hrs₂ hargs₂ hext₂
    have hp : b₁ = b₂ := by
      have : b₁ = b₂ ∧ POfs.zero = ofs := by
        simpa using hpc₁.symm.trans hpc₂
      exact this.1
    subst b₂
    have hbad := Option.some.inj (hfun₁.symm.trans hfun₂)
    cases hbad
  case exec_step_external.exec_step_external =>
    rename_i b₁ ef₁ args₁ result₁ rs m rs₁ m₁ hpc₁ hfun₁ hargs₁ hrs₁ hext₁
      b₂ ef₂ args₂ result₂ rs₂ m₂ hfun₂ hpc₂ hrs₂ hargs₂ hext₂
    have hb : b₁ = b₂ := by
      have : b₁ = b₂ ∧ POfs.zero = POfs.zero := by
        simpa using hpc₁.symm.trans hpc₂
      exact this.1
    subst b₂
    have hef : ef₁ = ef₂ := by
      simpa using Option.some.inj (hfun₁.symm.trans hfun₂)
    subst ef₂
    have hargsEq : args₁ = args₂ :=
      extcall_arguments_determ rs m (ef_sig ef₁) args₁ args₂ hargs₁ hargs₂
    subst args₂
    obtain ⟨hmatch, hdet⟩ :=
      external_call_determ ef₁ (Genv.to_senv ge) args₁ m
        t₁ result₁ m₁ t₂ result₂ m₂ hext₁ hext₂
    refine ⟨hmatch, fun ht => ?_⟩
    obtain ⟨hv, hm⟩ := hdet ht
    subst result₂
    subst m₂
    rw [hrs₁, hrs₂]

/-- `Asm.semantics_determinate`. -/
theorem semantics_determinate [ExternalCalls] (p : program) :
    Smallstep.Determinate (semantics p) := by
  constructor
  · intro s t₁ s₁ t₂ s₂ h₁ h₂
    exact step_determ (Genv.globalenv p) h₁ h₂
  · intro s t s' hstep
    cases hstep with
    | exec_step_internal => simp [E0]
    | exec_step_builtin _ _ _ ef _ _ _ m vargs t vres _ m' _ _ _ _ hext _ =>
        exact external_call_trace_length ef _ vargs m t vres m' hext
    | exec_step_external _ ef args result _ m t _ m' _ _ _ hext _ =>
        exact external_call_trace_length ef _ args m t result m' hext
  · intro s₁ s₂ h₁ h₂
    cases h₁ with
    | initial_state_intro m₁ hm₁ =>
        cases h₂ with
        | initial_state_intro m₂ hm₂ =>
            have hm : m₁ = m₂ := Genv.init_mem_determ p hm₁ hm₂
            subst m₂
            rfl
  · intro s r hfinal
    intro t s' hstep
    cases hfinal
    cases hstep <;> simp_all [Vnullptr, Archi.ptr64]
  · intro s r₁ r₂ h₁ h₂
    cases h₁
    cases h₂
    simp_all

/-! ## Register classification -/

def data_preg : preg → Bool
  | .PC => false
  | .IR _ => true
  | .FR _ => true
  | .ST0 => true
  | .CR _ => false
  | .RA => false

end Asm
end LCC
