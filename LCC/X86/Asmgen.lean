/-
  LCC — Lean C Compiler
  Port of CompCert `x86/Asmgen.v`.

  Executable code generation from Mach to x86 assembly.
-/
import LCC.Backend.Mach
import LCC.X86.Asm

namespace LCC
namespace Asmgen

open Asm

/-! ## Register extraction and smart constructors -/

def ireg_of (r : mreg) : Res ireg :=
  match preg_of r with
  | .IR mr => .ok mr
  | _ => .error (msg "Asmgen.ireg_of")

def freg_of (r : mreg) : Res freg :=
  match preg_of r with
  | .FR mr => .ok mr
  | _ => .error (msg "Asmgen.freg_of")

def mk_mov (rd rs : preg) (k : code) : Res code :=
  match rd, rs with
  | .IR rd, .IR rs => .ok (.Pmov_rr rd rs :: k)
  | .FR rd, .FR rs => .ok (.Pmovsd_ff rd rs :: k)
  | _, _ => .error (msg "Asmgen.mk_mov")

def mk_shrximm (n : Int32) (k : code) : Res code :=
  let p := I32.sub (I32.shl I32.one n) I32.one
  Res.ok
    ([.Ptestl_rr .RAX .RAX,
     .Pleal .RCX (.Addrmode (some .RAX) none (.inl (I32.unsigned p))),
     .Pcmov .Cond_l .RAX .RCX,
     .Psarl_ri .RAX n] ++ k)

def mk_shrxlimm (n : Int32) (k : code) : Res code :=
  Res.ok (if I32.eq n I32.zero then .Pmov_rr .RAX .RAX :: k else
    [.Pcqto,
     .Pshrq_ri .RDX (I32.sub (I32.repr 64) n),
     .Pleaq .RAX (.Addrmode (some .RAX) (some (.RDX, 1)) (.inl 0)),
     .Psarq_ri .RAX n] ++ k)

def low_ireg : ireg → Bool
  | .RAX | .RBX | .RCX | .RDX => true
  | _ => false

def mk_intconv (mk : ireg → ireg → Instruction) (rd rs : ireg)
    (k : code) : Res code :=
  if Archi.ptr64 || low_ireg rs then
    .ok (mk rd rs :: k)
  else
    .ok (.Pmov_rr .RAX rs :: mk rd .RAX :: k)

def addressing_mentions (addr : addrmode) (r : ireg) : Bool :=
  match addr with
  | .Addrmode base displ _ =>
      (match base with
       | some r' => decide (r = r')
       | none => false) ||
      (match displ with
       | some (r', _) => decide (r = r')
       | none => false)

def mk_storebyte (addr : addrmode) (rs : ireg) (k : code) : Res code :=
  if Archi.ptr64 || low_ireg rs then
    .ok (.Pmovb_mr addr rs :: k)
  else if addressing_mentions addr .RAX then
    .ok (.Pleal .RCX addr :: .Pmov_rr .RAX rs ::
      .Pmovb_mr (.Addrmode (some .RCX) none (.inl 0)) .RAX :: k)
  else
    .ok (.Pmov_rr .RAX rs :: .Pmovb_mr addr .RAX :: k)

/-! ## Stack-frame accesses -/

def loadind (base : ireg) (ofs : Ptrofs) (ty : Typ) (dst : mreg)
    (k : code) : Res code :=
  let a := Addrmode.Addrmode (some base) none (.inl (POfs.unsigned ofs))
  match ty, preg_of dst with
  | .Tint, .IR r => .ok (.Pmovl_rm r a :: k)
  | .Tlong, .IR r => .ok (.Pmovq_rm r a :: k)
  | .Tsingle, .FR r => .ok (.Pmovss_fm r a :: k)
  | .Tsingle, .ST0 => .ok (.Pflds_m a :: k)
  | .Tfloat, .FR r => .ok (.Pmovsd_fm r a :: k)
  | .Tfloat, .ST0 => .ok (.Pfldl_m a :: k)
  | .Tany32, .IR r =>
      if Archi.ptr64 then .error (msg "Asmgen.loadind1")
      else .ok (.Pmov_rm_a r a :: k)
  | .Tany64, .IR r =>
      if Archi.ptr64 then .ok (.Pmov_rm_a r a :: k)
      else .error (msg "Asmgen.loadind2")
  | .Tany64, .FR r => .ok (.Pmovsd_fm_a r a :: k)
  | _, _ => .error (msg "Asmgen.loadind")

def storeind (src : mreg) (base : ireg) (ofs : Ptrofs) (ty : Typ)
    (k : code) : Res code :=
  let a := Addrmode.Addrmode (some base) none (.inl (POfs.unsigned ofs))
  match ty, preg_of src with
  | .Tint, .IR r => .ok (.Pmovl_mr a r :: k)
  | .Tlong, .IR r => .ok (.Pmovq_mr a r :: k)
  | .Tsingle, .FR r => .ok (.Pmovss_mf a r :: k)
  | .Tsingle, .ST0 => .ok (.Pfstps_m a :: k)
  | .Tfloat, .FR r => .ok (.Pmovsd_mf a r :: k)
  | .Tfloat, .ST0 => .ok (.Pfstpl_m a :: k)
  | .Tany32, .IR r =>
      if Archi.ptr64 then .error (msg "Asmgen.storeind1")
      else .ok (.Pmov_mr_a a r :: k)
  | .Tany64, .IR r =>
      if Archi.ptr64 then .ok (.Pmov_mr_a a r :: k)
      else .error (msg "Asmgen.storeind2")
  | .Tany64, .FR r => .ok (.Pmovsd_mf_a a r :: k)
  | _, _ => .error (msg "Asmgen.storeind")

/-! ## Addressing and conditions -/

def transl_addressing (a : Addressing) (args : List mreg) : Res addrmode :=
  match a, args with
  | .Aindexed n, [a₁] => do
      let r₁ ← ireg_of a₁
      return .Addrmode (some r₁) none (.inl n)
  | .Aindexed2 n, [a₁, a₂] => do
      let r₁ ← ireg_of a₁
      let r₂ ← ireg_of a₂
      return .Addrmode (some r₁) (some (r₂, 1)) (.inl n)
  | .Ascaled scale n, [a₁] => do
      let r₁ ← ireg_of a₁
      return .Addrmode none (some (r₁, scale)) (.inl n)
  | .Aindexed2scaled scale n, [a₁, a₂] => do
      let r₁ ← ireg_of a₁
      let r₂ ← ireg_of a₂
      return .Addrmode (some r₁) (some (r₂, scale)) (.inl n)
  | .Aglobal id ofs, [] => .ok (.Addrmode none none (.inr (id, ofs)))
  | .Abased id ofs, [a₁] => do
      let r₁ ← ireg_of a₁
      return .Addrmode (some r₁) none (.inr (id, ofs))
  | .Abasedscaled scale id ofs, [a₁] => do
      let r₁ ← ireg_of a₁
      return .Addrmode none (some (r₁, scale)) (.inr (id, ofs))
  | .Ainstack n, [] =>
      .ok (.Addrmode (some .RSP) none (.inl (I64.signed n)))
  | _, _ => .error (msg "Asmgen.transl_addressing")

def normalize_addrmode_32 : addrmode → addrmode
  | .Addrmode base ofs (.inl n) =>
      .Addrmode base ofs (.inl (I32.signed (I32.repr n)))
  | a@(.Addrmode _ _ (.inr _)) => a

def normalize_addrmode_64 : addrmode → addrmode × Option Int64
  | a@(.Addrmode base ofs (.inl n)) =>
      if offset_in_range n then (a, none)
      else (.Addrmode base ofs (.inl 0), some (I64.repr n))
  | a@(.Addrmode base ofs (.inr (id, delta))) =>
      if ptroffset_in_range delta || !Archi.ptr64 then (a, none)
      else (.Addrmode base ofs (.inr (id, POfs.zero)),
        some (POfs.to_int64 delta))

def floatcomp (cmp : Comparison) (r₁ r₂ : freg) : Instruction :=
  match cmp with
  | .Clt | .Cle => .Pcomisd_ff r₂ r₁
  | .Ceq | .Cne | .Cgt | .Cge => .Pcomisd_ff r₁ r₂

def floatcomp32 (cmp : Comparison) (r₁ r₂ : freg) : Instruction :=
  match cmp with
  | .Clt | .Cle => .Pcomiss_ff r₂ r₁
  | .Ceq | .Cne | .Cgt | .Cge => .Pcomiss_ff r₁ r₂

def transl_cond (cond : Condition) (args : List mreg) (k : code) : Res code :=
  match cond, args with
  | .Ccomp _, [a₁, a₂] | .Ccompu _, [a₁, a₂] => do
      let r₁ ← ireg_of a₁
      let r₂ ← ireg_of a₂
      return .Pcmpl_rr r₁ r₂ :: k
  | .Ccompimm _ n, [a₁] => do
      let r₁ ← ireg_of a₁
      return (if n = I32.zero then .Ptestl_rr r₁ r₁
        else .Pcmpl_ri r₁ n) :: k
  | .Ccompuimm _ n, [a₁] => do
      let r₁ ← ireg_of a₁
      return .Pcmpl_ri r₁ n :: k
  | .Ccompl _, [a₁, a₂] | .Ccomplu _, [a₁, a₂] => do
      let r₁ ← ireg_of a₁
      let r₂ ← ireg_of a₂
      return .Pcmpq_rr r₁ r₂ :: k
  | .Ccomplimm _ n, [a₁] => do
      let r₁ ← ireg_of a₁
      return (if n = I64.zero then .Ptestq_rr r₁ r₁
        else .Pcmpq_ri r₁ n) :: k
  | .Ccompluimm _ n, [a₁] => do
      let r₁ ← ireg_of a₁
      return .Pcmpq_ri r₁ n :: k
  | .Ccompf cmp, [a₁, a₂] | .Cnotcompf cmp, [a₁, a₂] => do
      let r₁ ← freg_of a₁
      let r₂ ← freg_of a₂
      return floatcomp cmp r₁ r₂ :: k
  | .Ccompfs cmp, [a₁, a₂] | .Cnotcompfs cmp, [a₁, a₂] => do
      let r₁ ← freg_of a₁
      let r₂ ← freg_of a₂
      return floatcomp32 cmp r₁ r₂ :: k
  | .Cmaskzero n, [a₁] | .Cmasknotzero n, [a₁] => do
      let r₁ ← ireg_of a₁
      return .Ptestl_ri r₁ n :: k
  | _, _ => .error (msg "Asmgen.transl_cond")

def testcond_for_signed_comparison : Comparison → testcond
  | .Ceq => .Cond_e | .Cne => .Cond_ne
  | .Clt => .Cond_l | .Cle => .Cond_le
  | .Cgt => .Cond_g | .Cge => .Cond_ge

def testcond_for_unsigned_comparison : Comparison → testcond
  | .Ceq => .Cond_e | .Cne => .Cond_ne
  | .Clt => .Cond_b | .Cle => .Cond_be
  | .Cgt => .Cond_a | .Cge => .Cond_ae

inductive Extcond : Type where
  | Cond_base (c : testcond)
  | Cond_or (c₁ c₂ : testcond)
  | Cond_and (c₁ c₂ : testcond)
  deriving DecidableEq

abbrev extcond := Extcond

def testcond_for_condition : Condition → extcond
  | .Ccomp c | .Ccompimm c _ | .Ccompl c | .Ccomplimm c _ =>
      .Cond_base (testcond_for_signed_comparison c)
  | .Ccompu c | .Ccompuimm c _ | .Ccomplu c | .Ccompluimm c _ =>
      .Cond_base (testcond_for_unsigned_comparison c)
  | .Ccompf c | .Ccompfs c =>
      match c with
      | .Ceq => .Cond_and .Cond_np .Cond_e
      | .Cne => .Cond_or .Cond_p .Cond_ne
      | .Clt | .Cgt => .Cond_base .Cond_a
      | .Cle | .Cge => .Cond_base .Cond_ae
  | .Cnotcompf c | .Cnotcompfs c =>
      match c with
      | .Ceq => .Cond_or .Cond_p .Cond_ne
      | .Cne => .Cond_and .Cond_np .Cond_e
      | .Clt | .Cgt => .Cond_base .Cond_be
      | .Cle | .Cge => .Cond_base .Cond_b
  | .Cmaskzero _ => .Cond_base .Cond_e
  | .Cmasknotzero _ => .Cond_base .Cond_ne

def mk_setcc_base (cond : extcond) (rd : ireg) (k : code) : code :=
  match cond with
  | .Cond_base c => .Psetcc c rd :: k
  | .Cond_and c₁ c₂ =>
      if rd = .RAX then
        .Psetcc c₁ .RAX :: .Psetcc c₂ .RCX :: .Pandl_rr .RAX .RCX :: k
      else
        .Psetcc c₁ .RAX :: .Psetcc c₂ rd :: .Pandl_rr rd .RAX :: k
  | .Cond_or c₁ c₂ =>
      if rd = .RAX then
        .Psetcc c₁ .RAX :: .Psetcc c₂ .RCX :: .Porl_rr .RAX .RCX :: k
      else
        .Psetcc c₁ .RAX :: .Psetcc c₂ rd :: .Porl_rr rd .RAX :: k

def mk_setcc (cond : extcond) (rd : ireg) (k : code) : code :=
  if Archi.ptr64 || low_ireg rd then mk_setcc_base cond rd k
  else mk_setcc_base cond .RAX (.Pmov_rr rd .RAX :: k)

def mk_jcc (cond : extcond) (lbl : label) (k : code) : code :=
  match cond with
  | .Cond_base c => .Pjcc c lbl :: k
  | .Cond_and c₁ c₂ => .Pjcc2 c₁ c₂ lbl :: k
  | .Cond_or c₁ c₂ => .Pjcc c₁ lbl :: .Pjcc c₂ lbl :: k

def negate_testcond : testcond → testcond
  | .Cond_e => .Cond_ne | .Cond_ne => .Cond_e
  | .Cond_b => .Cond_ae | .Cond_be => .Cond_a
  | .Cond_ae => .Cond_b | .Cond_a => .Cond_be
  | .Cond_l => .Cond_ge | .Cond_le => .Cond_g
  | .Cond_ge => .Cond_l | .Cond_g => .Cond_le
  | .Cond_p => .Cond_np | .Cond_np => .Cond_p

def mk_sel (cond : extcond) (rd r₂ : ireg) (k : code) : Res code :=
  match cond with
  | .Cond_base c => .ok (.Pcmov (negate_testcond c) rd r₂ :: k)
  | .Cond_and c₁ c₂ => .ok
      (.Pcmov (negate_testcond c₁) rd r₂ ::
       .Pcmov (negate_testcond c₂) rd r₂ :: k)
  | .Cond_or _ _ => .error (msg "Asmgen.mk_sel")

def transl_sel (cond : Condition) (args : List mreg) (rd r₂ : ireg)
    (k : code) : Res code :=
  if rd = r₂ then .ok (.Pmov_rr rd r₂ :: k)
  else do
    let k₁ ← mk_sel (testcond_for_condition cond) rd r₂ k
    transl_cond cond args k₁

/-! ## Arithmetic operations -/

/-- The dynamic register-consistency check used by upstream `assertion`. -/
private def assertMreg {A : Type u} (r₁ r₂ : mreg) (k : Res A) : Res A :=
  if r₁ = r₂ then k else Res.assertionFailed

def transl_op (op : Operation) (args : List mreg) (res : mreg)
    (k : code) : Res code :=
  match op, args with
  | .Omove, [a₁] => mk_mov (preg_of res) (preg_of a₁) k
  | .Ointconst n, [] => do
      let r ← ireg_of res
      return (if n = I32.zero then .Pxorl_r r else .Pmovl_ri r n) :: k
  | .Olongconst n, [] => do
      let r ← ireg_of res
      return (if n = I64.zero then .Pxorq_r r else .Pmovq_ri r n) :: k
  | .Ofloatconst f, [] => do
      let r ← freg_of res
      return (if f = Float.zero then .Pxorpd_f r else .Pmovsd_fi r f) :: k
  | .Osingleconst f, [] => do
      let r ← freg_of res
      return (if f = Float32'.zero then .Pxorps_f r else .Pmovss_fi r f) :: k
  | .Oindirectsymbol id, [] => do
      let r ← ireg_of res
      return .Pmov_rs r id :: k
  | .Ocast8signed, [a₁] => do
      let r₁ ← ireg_of a₁
      let r ← ireg_of res
      mk_intconv .Pmovsb_rr r r₁ k
  | .Ocast8unsigned, [a₁] => do
      let r₁ ← ireg_of a₁
      let r ← ireg_of res
      mk_intconv .Pmovzb_rr r r₁ k
  | .Ocast16signed, [a₁] => do
      let r₁ ← ireg_of a₁
      let r ← ireg_of res
      return .Pmovsw_rr r r₁ :: k
  | .Ocast16unsigned, [a₁] => do
      let r₁ ← ireg_of a₁
      let r ← ireg_of res
      return .Pmovzw_rr r r₁ :: k
  | .Oneg, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Pnegl r :: k)
  | .Osub, [a₁, a₂] => assertMreg a₁ res (do
      let r ← ireg_of res
      let r₂ ← ireg_of a₂
      return .Psubl_rr r r₂ :: k)
  | .Omul, [a₁, a₂] => assertMreg a₁ res (do
      let r ← ireg_of res
      let r₂ ← ireg_of a₂
      return .Pimull_rr r r₂ :: k)
  | .Omulimm n, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Pimull_ri r n :: k)
  | .Omulhs, [a₁, a₂] => assertMreg a₁ .AX
      (assertMreg res .DX (do
        let r₂ ← ireg_of a₂
        return .Pimull_r r₂ :: k))
  | .Omulhu, [a₁, a₂] => assertMreg a₁ .AX
      (assertMreg res .DX (do
        let r₂ ← ireg_of a₂
        return .Pmull_r r₂ :: k))
  | .Odiv, [a₁, a₂] => assertMreg a₁ .AX
      (assertMreg a₂ .CX (assertMreg res .AX
        (.ok (.Pcltd :: .Pidivl .RCX :: k))))
  | .Odivu, [a₁, a₂] => assertMreg a₁ .AX
      (assertMreg a₂ .CX (assertMreg res .AX
        (.ok (.Pxorl_r .RDX :: .Pdivl .RCX :: k))))
  | .Omod, [a₁, a₂] => assertMreg a₁ .AX
      (assertMreg a₂ .CX (assertMreg res .DX
        (.ok (.Pcltd :: .Pidivl .RCX :: k))))
  | .Omodu, [a₁, a₂] => assertMreg a₁ .AX
      (assertMreg a₂ .CX (assertMreg res .DX
        (.ok (.Pxorl_r .RDX :: .Pdivl .RCX :: k))))
  | .Oand, [a₁, a₂] => assertMreg a₁ res (do
      let r ← ireg_of res
      let r₂ ← ireg_of a₂
      return .Pandl_rr r r₂ :: k)
  | .Oandimm n, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Pandl_ri r n :: k)
  | .Oor, [a₁, a₂] => assertMreg a₁ res (do
      let r ← ireg_of res
      let r₂ ← ireg_of a₂
      return .Porl_rr r r₂ :: k)
  | .Oorimm n, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Porl_ri r n :: k)
  | .Oxor, [a₁, a₂] => assertMreg a₁ res (do
      let r ← ireg_of res
      let r₂ ← ireg_of a₂
      return .Pxorl_rr r r₂ :: k)
  | .Oxorimm n, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Pxorl_ri r n :: k)
  | .Onot, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Pnotl r :: k)
  | .Oshl, [a₁, a₂] => assertMreg a₁ res
      (assertMreg a₂ .CX (do
        let r ← ireg_of res
        return .Psall_rcl r :: k))
  | .Oshlimm n, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Psall_ri r n :: k)
  | .Oshr, [a₁, a₂] => assertMreg a₁ res
      (assertMreg a₂ .CX (do
        let r ← ireg_of res
        return .Psarl_rcl r :: k))
  | .Oshrimm n, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Psarl_ri r n :: k)
  | .Oshru, [a₁, a₂] => assertMreg a₁ res
      (assertMreg a₂ .CX (do
        let r ← ireg_of res
        return .Pshrl_rcl r :: k))
  | .Oshruimm n, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Pshrl_ri r n :: k)
  | .Oshrximm n, [a₁] =>
      assertMreg a₁ .AX (assertMreg res .AX (mk_shrximm n k))
  | .Ororimm n, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Prorl_ri r n :: k)
  | .Oshldimm n, [a₁, a₂] => assertMreg a₁ res (do
      let r ← ireg_of res
      let r₂ ← ireg_of a₂
      return .Pshld_ri r r₂ n :: k)
  | .Olea addr, _ => do
      let am ← transl_addressing addr args
      let r ← ireg_of res
      return .Pleal r (normalize_addrmode_32 am) :: k
  | .Olowlong, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Pmovls_rr r :: k)
  | .Ocast32signed, [a₁] => do
      let r₁ ← ireg_of a₁
      let r ← ireg_of res
      return .Pmovsl_rr r r₁ :: k
  | .Ocast32unsigned, [a₁] => do
      let r₁ ← ireg_of a₁
      let r ← ireg_of res
      return .Pmovzl_rr r r₁ :: k
  | .Onegl, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Pnegq r :: k)
  | .Oaddlimm n, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Paddq_ri r n :: k)
  | .Osubl, [a₁, a₂] => assertMreg a₁ res (do
      let r ← ireg_of res
      let r₂ ← ireg_of a₂
      return .Psubq_rr r r₂ :: k)
  | .Omull, [a₁, a₂] => assertMreg a₁ res (do
      let r ← ireg_of res
      let r₂ ← ireg_of a₂
      return .Pimulq_rr r r₂ :: k)
  | .Omullimm n, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Pimulq_ri r n :: k)
  | .Omullhs, [a₁, a₂] => assertMreg a₁ .AX
      (assertMreg res .DX (do
        let r₂ ← ireg_of a₂
        return .Pimulq_r r₂ :: k))
  | .Omullhu, [a₁, a₂] => assertMreg a₁ .AX
      (assertMreg res .DX (do
        let r₂ ← ireg_of a₂
        return .Pmulq_r r₂ :: k))
  | .Odivl, [a₁, a₂] => assertMreg a₁ .AX
      (assertMreg a₂ .CX (assertMreg res .AX
        (.ok (.Pcqto :: .Pidivq .RCX :: k))))
  | .Odivlu, [a₁, a₂] => assertMreg a₁ .AX
      (assertMreg a₂ .CX (assertMreg res .AX
        (.ok (.Pxorq_r .RDX :: .Pdivq .RCX :: k))))
  | .Omodl, [a₁, a₂] => assertMreg a₁ .AX
      (assertMreg a₂ .CX (assertMreg res .DX
        (.ok (.Pcqto :: .Pidivq .RCX :: k))))
  | .Omodlu, [a₁, a₂] => assertMreg a₁ .AX
      (assertMreg a₂ .CX (assertMreg res .DX
        (.ok (.Pxorq_r .RDX :: .Pdivq .RCX :: k))))
  | .Oandl, [a₁, a₂] => assertMreg a₁ res (do
      let r ← ireg_of res
      let r₂ ← ireg_of a₂
      return .Pandq_rr r r₂ :: k)
  | .Oandlimm n, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Pandq_ri r n :: k)
  | .Oorl, [a₁, a₂] => assertMreg a₁ res (do
      let r ← ireg_of res
      let r₂ ← ireg_of a₂
      return .Porq_rr r r₂ :: k)
  | .Oorlimm n, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Porq_ri r n :: k)
  | .Oxorl, [a₁, a₂] => assertMreg a₁ res (do
      let r ← ireg_of res
      let r₂ ← ireg_of a₂
      return .Pxorq_rr r r₂ :: k)
  | .Oxorlimm n, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Pxorq_ri r n :: k)
  | .Onotl, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Pnotq r :: k)
  | .Oshll, [a₁, a₂] => assertMreg a₁ res
      (assertMreg a₂ .CX (do
        let r ← ireg_of res
        return .Psalq_rcl r :: k))
  | .Oshllimm n, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Psalq_ri r n :: k)
  | .Oshrl, [a₁, a₂] => assertMreg a₁ res
      (assertMreg a₂ .CX (do
        let r ← ireg_of res
        return .Psarq_rcl r :: k))
  | .Oshrlimm n, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Psarq_ri r n :: k)
  | .Oshrxlimm n, [a₁] =>
      assertMreg a₁ .AX (assertMreg res .AX (mk_shrxlimm n k))
  | .Oshrlu, [a₁, a₂] => assertMreg a₁ res
      (assertMreg a₂ .CX (do
        let r ← ireg_of res
        return .Pshrq_rcl r :: k))
  | .Oshrluimm n, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Pshrq_ri r n :: k)
  | .Ororlimm n, [a₁] => assertMreg a₁ res (do
      let r ← ireg_of res
      return .Prorq_ri r n :: k)
  | .Oleal addr, _ => do
      let am ← transl_addressing addr args
      let r ← ireg_of res
      match normalize_addrmode_64 am with
      | (am', none) => return .Pleaq r am' :: k
      | (am', some delta) => return .Pleaq r am' :: .Paddq_ri r delta :: k
  | .Onegf, [a₁] => assertMreg a₁ res (do
      let r ← freg_of res
      return .Pnegd r :: k)
  | .Oabsf, [a₁] => assertMreg a₁ res (do
      let r ← freg_of res
      return .Pabsd r :: k)
  | .Oaddf, [a₁, a₂] => assertMreg a₁ res (do
      let r ← freg_of res
      let r₂ ← freg_of a₂
      return .Paddd_ff r r₂ :: k)
  | .Osubf, [a₁, a₂] => assertMreg a₁ res (do
      let r ← freg_of res
      let r₂ ← freg_of a₂
      return .Psubd_ff r r₂ :: k)
  | .Omulf, [a₁, a₂] => assertMreg a₁ res (do
      let r ← freg_of res
      let r₂ ← freg_of a₂
      return .Pmuld_ff r r₂ :: k)
  | .Odivf, [a₁, a₂] => assertMreg a₁ res (do
      let r ← freg_of res
      let r₂ ← freg_of a₂
      return .Pdivd_ff r r₂ :: k)
  | .Omaxf, [a₁, a₂] => assertMreg a₁ res (do
      let r ← freg_of res
      let r₂ ← freg_of a₂
      return .Pmaxsd r r₂ :: k)
  | .Ominf, [a₁, a₂] => assertMreg a₁ res (do
      let r ← freg_of res
      let r₂ ← freg_of a₂
      return .Pminsd r r₂ :: k)
  | .Onegfs, [a₁] => assertMreg a₁ res (do
      let r ← freg_of res
      return .Pnegs r :: k)
  | .Oabsfs, [a₁] => assertMreg a₁ res (do
      let r ← freg_of res
      return .Pabss r :: k)
  | .Oaddfs, [a₁, a₂] => assertMreg a₁ res (do
      let r ← freg_of res
      let r₂ ← freg_of a₂
      return .Padds_ff r r₂ :: k)
  | .Osubfs, [a₁, a₂] => assertMreg a₁ res (do
      let r ← freg_of res
      let r₂ ← freg_of a₂
      return .Psubs_ff r r₂ :: k)
  | .Omulfs, [a₁, a₂] => assertMreg a₁ res (do
      let r ← freg_of res
      let r₂ ← freg_of a₂
      return .Pmuls_ff r r₂ :: k)
  | .Odivfs, [a₁, a₂] => assertMreg a₁ res (do
      let r ← freg_of res
      let r₂ ← freg_of a₂
      return .Pdivs_ff r r₂ :: k)
  | .Osingleoffloat, [a₁] => do
      let r ← freg_of res
      let r₁ ← freg_of a₁
      return .Pcvtsd2ss_ff r r₁ :: k
  | .Ofloatofsingle, [a₁] => do
      let r ← freg_of res
      let r₁ ← freg_of a₁
      return .Pcvtss2sd_ff r r₁ :: k
  | .Ointoffloat, [a₁] => do
      let r ← ireg_of res
      let r₁ ← freg_of a₁
      return .Pcvttsd2si_rf r r₁ :: k
  | .Ofloatofint, [a₁] => do
      let r ← freg_of res
      let r₁ ← ireg_of a₁
      return .Pcvtsi2sd_fr r r₁ :: k
  | .Ointofsingle, [a₁] => do
      let r ← ireg_of res
      let r₁ ← freg_of a₁
      return .Pcvttss2si_rf r r₁ :: k
  | .Osingleofint, [a₁] => do
      let r ← freg_of res
      let r₁ ← ireg_of a₁
      return .Pcvtsi2ss_fr r r₁ :: k
  | .Olongoffloat, [a₁] => do
      let r ← ireg_of res
      let r₁ ← freg_of a₁
      return .Pcvttsd2sl_rf r r₁ :: k
  | .Ofloatoflong, [a₁] => do
      let r ← freg_of res
      let r₁ ← ireg_of a₁
      return .Pcvtsl2sd_fr r r₁ :: k
  | .Olongofsingle, [a₁] => do
      let r ← ireg_of res
      let r₁ ← freg_of a₁
      return .Pcvttss2sl_rf r r₁ :: k
  | .Osingleoflong, [a₁] => do
      let r ← freg_of res
      let r₁ ← ireg_of a₁
      return .Pcvtsl2ss_fr r r₁ :: k
  | .Ocmp c, rest => do
      let r ← ireg_of res
      transl_cond c rest (mk_setcc (testcond_for_condition c) r k)
  | .Osel c _ty, a₁ :: a₂ :: rest => assertMreg a₁ res (do
      let r ← ireg_of res
      let r₂ ← ireg_of a₂
      transl_sel c rest r r₂ k)
  | _, _ => .error (msg "Asmgen.transl_op")

/-! ## Loads and stores -/

def transl_load (chunk : MemoryChunk) (addr : Addressing)
    (args : List mreg) (dest : mreg) (k : code) : Res code := do
  let am ← transl_addressing addr args
  match chunk with
  | .Mint8unsigned => do
      let r ← ireg_of dest
      return .Pmovzb_rm r am :: k
  | .Mint8signed => do
      let r ← ireg_of dest
      return .Pmovsb_rm r am :: k
  | .Mint16unsigned => do
      let r ← ireg_of dest
      return .Pmovzw_rm r am :: k
  | .Mint16signed => do
      let r ← ireg_of dest
      return .Pmovsw_rm r am :: k
  | .Mint32 => do
      let r ← ireg_of dest
      return .Pmovl_rm r am :: k
  | .Mint64 => do
      let r ← ireg_of dest
      return .Pmovq_rm r am :: k
  | .Mfloat32 => do
      let r ← freg_of dest
      return .Pmovss_fm r am :: k
  | .Mfloat64 => do
      let r ← freg_of dest
      return .Pmovsd_fm r am :: k
  | _ => .error (msg "Asmgen.transl_load")

def transl_store (chunk : MemoryChunk) (addr : Addressing)
    (args : List mreg) (src : mreg) (k : code) : Res code := do
  let am ← transl_addressing addr args
  match chunk with
  | .Mint8unsigned => do
      let r ← ireg_of src
      mk_storebyte am r k
  | .Mint16unsigned => do
      let r ← ireg_of src
      return .Pmovw_mr am r :: k
  | .Mint32 => do
      let r ← ireg_of src
      return .Pmovl_mr am r :: k
  | .Mint64 => do
      let r ← ireg_of src
      return .Pmovq_mr am r :: k
  | .Mfloat32 => do
      let r ← freg_of src
      return .Pmovss_mf am r :: k
  | .Mfloat64 => do
      let r ← freg_of src
      return .Pmovsd_mf am r :: k
  | _ => .error (msg "Asmgen.transl_store")

/-! ## Instructions and code sequences -/

def transl_instr (f : Mach.Function) (i : Mach.Instruction)
    (ax_is_parent : Bool) (k : code) : Res code :=
  match i with
  | .Mgetstack ofs ty dst => loadind .RSP ofs ty dst k
  | .Msetstack src ofs ty => storeind src .RSP ofs ty k
  | .Mgetparam ofs ty dst =>
      if ax_is_parent then loadind .RAX ofs ty dst k
      else do
        let k₁ ← loadind .RAX ofs ty dst k
        loadind .RSP f.fn_link_ofs Tptr .AX k₁
  | .Mop op args res => transl_op op args res k
  | .Mload chunk addr args dst => transl_load chunk addr args dst k
  | .Mstore chunk addr args src => transl_store chunk addr args src k
  | .Mcall sig (.inl reg) => do
      let r ← ireg_of reg
      return .Pcall_r r sig :: k
  | .Mcall sig (.inr symb) => .ok (.Pcall_s symb sig :: k)
  | .Mtailcall sig (.inl reg) => do
      let r ← ireg_of reg
      return .Pfreeframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs ::
        .Pjmp_r r sig :: k
  | .Mtailcall sig (.inr symb) =>
      .ok (.Pfreeframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs ::
        .Pjmp_s symb sig :: k)
  | .Mlabel lbl => .ok (.Plabel lbl :: k)
  | .Mgoto lbl => .ok (.Pjmp_l lbl :: k)
  | .Mcond cond args lbl =>
      transl_cond cond args (mk_jcc (testcond_for_condition cond) lbl k)
  | .Mjumptable arg table => do
      let r ← ireg_of arg
      return .Pjmptbl r table :: k
  | .Mreturn =>
      .ok (.Pfreeframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs ::
        .Pret :: k)
  | .Mbuiltin ef args res =>
      .ok (.Pbuiltin ef (args.map (map_builtin_arg preg_of))
        (map_builtin_res preg_of res) :: k)

def it1_is_parent (before : Bool) (i : Mach.Instruction) : Bool :=
  match i with
  | .Msetstack _ _ _ => before
  | .Mgetparam _ _ dst => decide (dst ≠ .AX)
  | _ => false

/-- The direct, non-tail-recursive specification. -/
def transl_code (f : Mach.Function) (il : List Mach.Instruction)
    (axp : Bool) : Res code :=
  match il with
  | [] => .ok []
  | i₁ :: il' => do
      let k ← transl_code f il' (it1_is_parent axp i₁)
      transl_instr f i₁ axp k
termination_by il.length

/-- Continuation-passing translation, executable in constant stack space. -/
def transl_code_rec (f : Mach.Function) (il : List Mach.Instruction)
    (axp : Bool) (k : code → Res code) : Res code :=
  match il with
  | [] => k []
  | i₁ :: il' =>
      transl_code_rec f il' (it1_is_parent axp i₁) (fun c₁ => do
        let c₂ ← transl_instr f i₁ axp c₁
        k c₂)
termination_by il.length

def transl_code' (f : Mach.Function) (il : List Mach.Instruction)
    (axp : Bool) : Res code :=
  transl_code_rec f il axp (fun c => .ok c)

/-! ## Functions and programs -/

def transl_function (f : Mach.Function) : Res Asm.Function := do
  let c ← transl_code' f f.fn_code true
  return {
    fn_sig := f.fn_sig
    fn_code := .Pallocframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs :: c
  }

def transf_function (f : Mach.Function) : Res Asm.Function := do
  let tf ← transl_function f
  if POfs.max_unsigned < list_length_z tf.fn_code then
    .error (msg "code size exceeded")
  else
    .ok tf

def transf_fundef (f : Mach.fundef) : Res Asm.fundef :=
  transf_partial_fundef transf_function f

def transf_program (p : Mach.program) : Res Asm.program :=
  transform_partial_program transf_fundef p

end Asmgen
end LCC
