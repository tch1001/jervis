/-
  LCC — Lean C Compiler
  Port of the semantic constructor-correctness layer from
  CompCert `x86/Asmgenproof1.v`.
-/
import LCC.X86.Asmgenproof

namespace LCC
namespace Asmgenproof

open Asm Asmgen

/-! ## Stack-frame stores -/

private theorem eval_addrmode_indexed' (genv : Asm.genv) (base : Asm.ireg)
    (ofs : Ptrofs) (rs : Asm.regset)
    (hptr : match rs (.IR base) with
      | .Vptr _ _ => True
      | _ => False) :
    Asm.eval_addrmode genv
        (.Addrmode (some base) none (.inl (POfs.unsigned ofs))) rs =
      Val.offset_ptr (rs (.IR base)) ofs := by
  cases hbase : rs (.IR base) <;>
    simp_all [Asm.eval_addrmode, Asm.eval_addrmode64, Val.offset_ptr,
      Val.addl, Archi.ptr64, POfs.unsigned, I64.repr_unsigned]
  case Vptr => rw [I64.add_zero_l, POfs.of_int64_eq]

private theorem exec_store_success {genv : Asm.genv} {chunk : MemoryChunk}
    {m m' : Mem} {addr : Asm.addrmode} {rs : Asm.regset}
    {src : Asm.preg} {destroyed : List Asm.preg} {a : Val}
    (heval : Asm.eval_addrmode genv addr rs = a)
    (hstore : Mem.storev chunk m a (rs src) = some m') :
    Asm.exec_store genv chunk m addr rs src destroyed =
      .Next (Asm.nextinstr_nf (Asm.undef_regs destroyed rs)) m' := by
  unfold Asm.exec_store
  rw [heval, hstore]

private theorem exec_store_result {genv : Asm.genv} {fn : Asm.Function}
    {i : Asm.Instruction} {k : Asm.code} {rs : Asm.regset} {m m' : Mem}
    {clobbered : List mreg}
    (hexec : Asm.exec_instr genv fn i rs m =
      .Next (Asm.nextinstr_nf
        (Asm.undef_regs (clobbered.map Asm.preg_of) rs)) m') :
    ∃ rs',
      exec_straight genv fn (i :: k) rs m k rs' m' ∧
      ∀ r, Asm.data_preg r = true → preg_notin r clobbered →
        rs' r = rs r := by
  let rs' := Asm.nextinstr_nf
    (Asm.undef_regs (clobbered.map Asm.preg_of) rs)
  refine ⟨rs', .exec_straight_one hexec ?_, ?_⟩
  · dsimp [rs']
    unfold Asm.nextinstr_nf
    rw [nextinstr_pc]
    congr 1
    apply undef_regs_other_2
    rw [preg_notin_charact]
    intro mr hmr heq
    exact preg_of_not_PC mr heq.symm
  · intro r hdata hnotin
    dsimp [rs']
    rw [nextinstr_nf_inv1 hdata]
    exact undef_regs_other_2 hnotin

/-- `Asmgenproof1.storeind_correct`. -/
theorem storeind_correct {genv : Asm.genv} {fn : Asm.Function}
    {src : mreg} {base : Asm.ireg} {ofs : Ptrofs} {ty : Typ}
    {k c : Asm.code} {rs : Asm.regset} {m m' : Mem}
    (htrans : Asmgen.storeind src base ofs ty k = .ok c)
    (hstore : Mem.storev (chunk_of_type ty) m
      (Val.offset_ptr (rs (.IR base)) ofs) (rs (Asm.preg_of src)) = some m') :
    ∃ rs',
      exec_straight genv fn c rs m k rs' m' ∧
      ∀ r, Asm.data_preg r = true →
        preg_notin r (destroyed_by_setstack ty) → rs' r = rs r := by
  have hptr : match rs (.IR base) with
      | .Vptr _ _ => True
      | _ => False := by
    cases hbase : rs (.IR base) <;>
      simp_all [Val.offset_ptr, Mem.storev]
  have heval := eval_addrmode_indexed' genv base ofs rs hptr
  cases ty with
  | Tint =>
      cases hp : Asm.preg_of src with
      | IR r =>
          simp only [Asmgen.storeind, hp, Res.ok.injEq] at htrans
          subst c
          rw [hp] at hstore
          apply exec_store_result (clobbered := [])
          change Asm.exec_store genv .Mint32 m _ rs (.IR r) [] = _
          exact exec_store_success heval (by simpa [chunk_of_type] using hstore)
      | PC | FR _ | ST0 | CR _ | RA => simp [Asmgen.storeind, hp] at htrans
  | Tlong =>
      cases hp : Asm.preg_of src with
      | IR r =>
          simp only [Asmgen.storeind, hp, Res.ok.injEq] at htrans
          subst c
          rw [hp] at hstore
          apply exec_store_result (clobbered := [])
          change Asm.exec_store genv .Mint64 m _ rs (.IR r) [] = _
          exact exec_store_success heval (by simpa [chunk_of_type] using hstore)
      | PC | FR _ | ST0 | CR _ | RA => simp [Asmgen.storeind, hp] at htrans
  | Tsingle =>
      cases hp : Asm.preg_of src with
      | FR r =>
          simp only [Asmgen.storeind, hp, Res.ok.injEq] at htrans
          subst c
          rw [hp] at hstore
          have hexec : Asm.exec_instr genv fn
              (.Pmovss_mf
                (.Addrmode (some base) none (.inl (POfs.unsigned ofs))) r)
              rs m = .Next (Asm.nextinstr_nf rs) m' := by
            change Asm.exec_store genv .Mfloat32 m _ rs (.FR r) [] = _
            exact exec_store_success heval
              (by simpa [chunk_of_type] using hstore)
          obtain ⟨rs', hrun, hpres⟩ :=
            exec_store_result (clobbered := []) hexec
          refine ⟨rs', hrun, ?_⟩
          intro q hdata _
          exact hpres q hdata trivial
      | ST0 =>
          simp only [Asmgen.storeind, hp, Res.ok.injEq] at htrans
          subst c
          rw [hp] at hstore
          apply exec_store_result (clobbered := [.FP0])
          change Asm.exec_store genv .Mfloat32 m _ rs .ST0 [.ST0] = _
          exact exec_store_success heval (by simpa [chunk_of_type] using hstore)
      | PC | IR _ | CR _ | RA => simp [Asmgen.storeind, hp] at htrans
  | Tfloat =>
      cases hp : Asm.preg_of src with
      | FR r =>
          simp only [Asmgen.storeind, hp, Res.ok.injEq] at htrans
          subst c
          rw [hp] at hstore
          have hexec : Asm.exec_instr genv fn
              (.Pmovsd_mf
                (.Addrmode (some base) none (.inl (POfs.unsigned ofs))) r)
              rs m = .Next (Asm.nextinstr_nf rs) m' := by
            change Asm.exec_store genv .Mfloat64 m _ rs (.FR r) [] = _
            exact exec_store_success heval
              (by simpa [chunk_of_type] using hstore)
          obtain ⟨rs', hrun, hpres⟩ :=
            exec_store_result (clobbered := []) hexec
          refine ⟨rs', hrun, ?_⟩
          intro q hdata _
          exact hpres q hdata trivial
      | ST0 =>
          simp only [Asmgen.storeind, hp, Res.ok.injEq] at htrans
          subst c
          rw [hp] at hstore
          apply exec_store_result (clobbered := [.FP0])
          change Asm.exec_store genv .Mfloat64 m _ rs .ST0 [.ST0] = _
          exact exec_store_success heval (by simpa [chunk_of_type] using hstore)
      | PC | IR _ | CR _ | RA => simp [Asmgen.storeind, hp] at htrans
  | Tany32 =>
      cases hp : Asm.preg_of src <;>
        simp [Asmgen.storeind, hp, Archi.ptr64] at htrans
  | Tany64 =>
      cases hp : Asm.preg_of src with
      | IR r =>
          simp only [Asmgen.storeind, hp, Archi.ptr64, if_true,
            Res.ok.injEq] at htrans
          subst c
          rw [hp] at hstore
          apply exec_store_result (clobbered := [])
          change Asm.exec_store genv .Many64 m _ rs (.IR r) [] = _
          exact exec_store_success heval (by simpa [chunk_of_type] using hstore)
      | FR r =>
          simp only [Asmgen.storeind, hp, Res.ok.injEq] at htrans
          subst c
          rw [hp] at hstore
          apply exec_store_result (clobbered := [])
          change Asm.exec_store genv .Many64 m _ rs (.FR r) [] = _
          exact exec_store_success heval (by simpa [chunk_of_type] using hstore)
      | PC | ST0 | CR _ | RA => simp [Asmgen.storeind, hp] at htrans

/-! ## Translation of addressing modes -/

@[simp] private theorem lessdef_self (v : Val) : Val.lessdef v v :=
  .lessdef_refl v

@[simp] private theorem undef_lessdef (v : Val) :
    Val.lessdef .Vundef v := .lessdef_undef v

private theorem mull_scale_lessdef (v : Val) (scale : Int) :
    Val.lessdef (Val.mull v (.Vlong (I64.repr scale)))
      (if scale = 1 then v
       else Val.mull v (.Vlong (I64.repr scale))) := by
  by_cases hscale : scale = 1
  · subst scale
    simp only [ite_true]
    cases v with
    | Vundef => exact .lessdef_refl _
    | Vint n => exact .lessdef_undef _
    | Vlong n =>
        apply Val.lessdef_same
        simp only [Val.mull]
        congr 1
        change I64.mul n I64.one = n
        exact I64.mul_one n
    | Vfloat f => exact .lessdef_undef _
    | Vsingle f => exact .lessdef_undef _
    | Vptr b ofs => exact .lessdef_undef _
  · simp [hscale]

private theorem addl_zero_left_addl (x y : Val) :
    Val.addl (.Vlong I64.zero) (Val.addl x y) = Val.addl x y := by
  cases x <;> cases y <;>
    simp [Val.addl, Archi.ptr64, I64.add_zero_l, I64.add_zero,
      POfs.of_int64_eq, POfs.add]

private theorem mul_scale_lessdef (v : Val) (scale : Int) :
    Val.lessdef (Val.mul v (.Vint (I32.repr scale)))
      (if scale = 1 then v
       else Val.mul v (.Vint (I32.repr scale))) := by
  by_cases hscale : scale = 1
  · subst scale
    simp only [ite_true]
    cases v with
    | Vundef => exact .lessdef_refl _
    | Vint n =>
        apply Val.lessdef_same
        simp only [Val.mul]
        congr 1
        change I32.mul n I32.one = n
        exact I32.mul_one n
    | Vlong n => exact .lessdef_undef _
    | Vfloat f => exact .lessdef_undef _
    | Vsingle f => exact .lessdef_undef _
    | Vptr b ofs => exact .lessdef_undef _
  · simp [hscale]

private theorem add_zero_left_add (x y : Val) :
    Val.add (.Vint I32.zero) (Val.add x y) = Val.add x y := by
  cases x <;> cases y <;>
    simp [Val.add, Archi.ptr64, I32.add_zero_l]

/-- `Asmgenproof1.transl_addressing_mode_32_correct`. -/
theorem transl_addressing_mode_32_correct {genv : Asm.genv}
    {addr : Addressing} {args : List mreg} {am : Asm.addrmode}
    {rs : Asm.regset} {v : Val}
    (htrans : Asmgen.transl_addressing addr args = .ok am)
    (heval : eval_addressing32 genv (rs (.IR .RSP)) addr
      (args.map Asm.preg_of |>.map rs) = some v) :
    Val.lessdef v (Asm.eval_addrmode32 genv am rs) := by
  simp only [Asmgen.transl_addressing] at htrans
  split at htrans
  case h_1 =>
    obtain ⟨r₁, hr₁, hout⟩ := Res.bind_inversion htrans
    have hp₁ := ireg_of_eq hr₁
    simp only [Res.pure_def, Res.ok.injEq] at hout
    subst am
    simp [eval_addressing32] at heval
    subst v
    rw [hp₁]
    simp [Asm.eval_addrmode32, Val.add, I32.add_zero_l]
  case h_2 =>
    obtain ⟨r₁, hr₁, hrest⟩ := Res.bind_inversion htrans
    obtain ⟨r₂, hr₂, hout⟩ := Res.bind_inversion hrest
    have hp₁ := ireg_of_eq hr₁
    have hp₂ := ireg_of_eq hr₂
    simp only [Res.pure_def, Res.ok.injEq] at hout
    subst am
    simp [eval_addressing32] at heval
    subst v
    rw [hp₁, hp₂]
    simp [Asm.eval_addrmode32, Val.add_assoc]
  case h_3 scale n a₁ =>
    obtain ⟨r₁, hr₁, hout⟩ := Res.bind_inversion htrans
    have hp₁ := ireg_of_eq hr₁
    simp only [Res.pure_def, Res.ok.injEq] at hout
    subst am
    simp [eval_addressing32] at heval
    subst v
    rw [hp₁]
    simp only [Asm.eval_addrmode32, add_zero_left_add]
    exact Val.add_lessdef _ _ _ _
      (mul_scale_lessdef (rs (.IR r₁)) scale) (.lessdef_refl _)
  case h_4 scale n a₁ a₂ =>
    obtain ⟨r₁, hr₁, hrest⟩ := Res.bind_inversion htrans
    obtain ⟨r₂, hr₂, hout⟩ := Res.bind_inversion hrest
    have hp₁ := ireg_of_eq hr₁
    have hp₂ := ireg_of_eq hr₂
    simp only [Res.pure_def, Res.ok.injEq] at hout
    subst am
    simp [eval_addressing32] at heval
    subst v
    rw [hp₁, hp₂]
    simp only [Asm.eval_addrmode32]
    exact Val.add_lessdef _ _ _ _ (.lessdef_refl _)
      (Val.add_lessdef _ _ _ _
        (mul_scale_lessdef (rs (.IR r₂)) scale) (.lessdef_refl _))
  case h_5 => simp [eval_addressing32, Archi.ptr64] at heval
  case h_6 => simp [eval_addressing32, Archi.ptr64] at heval
  case h_7 => simp [eval_addressing32, Archi.ptr64] at heval
  case h_8 => simp [eval_addressing32, Archi.ptr64] at heval
  case h_9 => simp at htrans

/-- `Asmgenproof1.transl_addressing_mode_64_correct`. -/
theorem transl_addressing_mode_64_correct {genv : Asm.genv}
    {addr : Addressing} {args : List mreg} {am : Asm.addrmode}
    {rs : Asm.regset} {v : Val}
    (htrans : Asmgen.transl_addressing addr args = .ok am)
    (heval : eval_addressing64 genv (rs (.IR .RSP)) addr
      (args.map Asm.preg_of |>.map rs) = some v) :
    Val.lessdef v (Asm.eval_addrmode64 genv am rs) := by
  simp only [Asmgen.transl_addressing] at htrans
  split at htrans
  case h_1 =>
    obtain ⟨r₁, hr₁, hout⟩ := Res.bind_inversion htrans
    have hp₁ := ireg_of_eq hr₁
    simp only [Res.pure_def, Res.ok.injEq] at hout
    subst am
    simp [eval_addressing64] at heval
    subst v
    rw [hp₁]
    simp [Asm.eval_addrmode64, Val.addl, I64.add_zero_l]
  case h_2 =>
    obtain ⟨r₁, hr₁, hrest⟩ := Res.bind_inversion htrans
    obtain ⟨r₂, hr₂, hout⟩ := Res.bind_inversion hrest
    have hp₁ := ireg_of_eq hr₁
    have hp₂ := ireg_of_eq hr₂
    simp only [Res.pure_def, Res.ok.injEq] at hout
    subst am
    simp [eval_addressing64] at heval
    subst v
    rw [hp₁, hp₂]
    simp [Asm.eval_addrmode64, Val.addl_assoc]
  case h_3 scale n a₁ =>
    obtain ⟨r₁, hr₁, hout⟩ := Res.bind_inversion htrans
    have hp₁ := ireg_of_eq hr₁
    simp only [Res.pure_def, Res.ok.injEq] at hout
    subst am
    simp [eval_addressing64] at heval
    subst v
    rw [hp₁]
    simp only [Asm.eval_addrmode64, addl_zero_left_addl]
    exact Val.addl_lessdef _ _ _ _
      (mull_scale_lessdef (rs (.IR r₁)) scale) (.lessdef_refl _)
  case h_4 scale n a₁ a₂ =>
    obtain ⟨r₁, hr₁, hrest⟩ := Res.bind_inversion htrans
    obtain ⟨r₂, hr₂, hout⟩ := Res.bind_inversion hrest
    have hp₁ := ireg_of_eq hr₁
    have hp₂ := ireg_of_eq hr₂
    simp only [Res.pure_def, Res.ok.injEq] at hout
    subst am
    simp [eval_addressing64] at heval
    subst v
    rw [hp₁, hp₂]
    simp only [Asm.eval_addrmode64]
    exact Val.addl_lessdef _ _ _ _ (.lessdef_refl _)
      (Val.addl_lessdef _ _ _ _
        (mull_scale_lessdef (rs (.IR r₂)) scale) (.lessdef_refl _))
  case h_5 id ofs =>
    simp only [Res.ok.injEq] at htrans
    subst am
    simp [eval_addressing64, Archi.ptr64] at heval
    subst v
    cases hsym : Genv.find_symbol genv id <;>
      simp [Asm.eval_addrmode64, Genv.symbol_address, hsym, Val.addl,
        Archi.ptr64, I64.add_zero,
        POfs.of_int64_eq, POfs.add]
  case h_6 => simp [eval_addressing64] at heval
  case h_7 => simp [eval_addressing64] at heval
  case h_8 ofs =>
    simp only [Res.ok.injEq] at htrans
    subst am
    simp [eval_addressing64, Archi.ptr64] at heval
    subst v
    cases hsp : rs (.IR .RSP) <;>
      simp [Asm.eval_addrmode64, Val.offset_ptr, Val.addl, Archi.ptr64,
        hsp, I64.repr_signed, I64.add_zero_l,
        POfs.of_int64_eq,
        POfs.add]
  case h_9 => simp at htrans

/-- `Asmgenproof1.transl_addressing_mode_correct`. -/
theorem transl_addressing_mode_correct {genv : Asm.genv}
    {addr : Addressing} {args : List mreg} {am : Asm.addrmode}
    {rs : Asm.regset} {v : Val}
    (htrans : Asmgen.transl_addressing addr args = .ok am)
    (heval : eval_addressing genv (rs (.IR .RSP)) addr
      (args.map Asm.preg_of |>.map rs) = some v) :
    Val.lessdef v (Asm.eval_addrmode genv am rs) := by
  simp only [eval_addressing, Asm.eval_addrmode, Archi.ptr64, if_true]
    at heval ⊢
  exact transl_addressing_mode_64_correct htrans heval

/-! ## Translation of memory loads -/

private theorem lessdef_right_eq_of_loadv {chunk : MemoryChunk}
    {m : Mem} {a a' v : Val} (hload : Mem.loadv chunk m a = some v)
    (hless : Val.lessdef a a') : a' = a := by
  cases hless with
  | lessdef_refl => rfl
  | lessdef_undef => simp [Mem.loadv] at hload

private theorem exec_load_success' {genv : Asm.genv} {chunk : MemoryChunk}
    {m : Mem} {addr : Asm.addrmode} {rs : Asm.regset} {rd : Asm.preg}
    {a v : Val} (heval : Asm.eval_addrmode genv addr rs = a)
    (hload : Mem.loadv chunk m a = some v) :
    Asm.exec_load genv chunk m addr rs rd =
      .Next (Asm.nextinstr_nf (Asm.Pregmap.set rd v rs)) m := by
  unfold Asm.exec_load
  rw [heval, hload]

private theorem exec_translated_load {genv : Asm.genv} {fn : Asm.Function}
    {i : Asm.Instruction} {k : Asm.code} {rs : Asm.regset} {m : Mem}
    {dst : mreg} {v : Val}
    (hexec : Asm.exec_instr genv fn i rs m =
      .Next (Asm.nextinstr_nf
        (Asm.Pregmap.set (Asm.preg_of dst) v rs)) m) :
    ∃ rs',
      exec_straight genv fn (i :: k) rs m k rs' m ∧
      rs' (Asm.preg_of dst) = v ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of dst →
        rs' r = rs r := by
  let rs' := Asm.nextinstr_nf
    (Asm.Pregmap.set (Asm.preg_of dst) v rs)
  refine ⟨rs', .exec_straight_one hexec ?_, ?_, ?_⟩
  · exact nextinstr_nf_set_preg rs dst v
  · dsimp [rs']
    rw [nextinstr_nf_inv1 (preg_of_data dst)]
    exact Asm.Pregmap.gss _ _ _
  · intro r hdata hne
    dsimp [rs']
    rw [nextinstr_nf_inv1 hdata]
    exact Asm.Pregmap.gso r (Asm.preg_of dst) v rs hne

/-- `Asmgenproof1.transl_load_correct`. -/
theorem transl_load_correct {genv : Asm.genv} {fn : Asm.Function}
    {chunk : MemoryChunk} {addr : Addressing} {args : List mreg}
    {dest : mreg} {k c : Asm.code} {rs : Asm.regset} {m : Mem}
    {a v : Val}
    (htrans : Asmgen.transl_load chunk addr args dest k = .ok c)
    (haddr : eval_addressing genv (rs (.IR .RSP)) addr
      (args.map Asm.preg_of |>.map rs) = some a)
    (hload : Mem.loadv chunk m a = some v) :
    ∃ rs',
      exec_straight genv fn c rs m k rs' m ∧
      rs' (Asm.preg_of dest) = v ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of dest →
        rs' r = rs r := by
  unfold Asmgen.transl_load at htrans
  obtain ⟨am, ham, hchunk⟩ := Res.bind_inversion htrans
  have hless := transl_addressing_mode_correct ham haddr
  have heval : Asm.eval_addrmode genv am rs = a :=
    lessdef_right_eq_of_loadv hload hless
  cases chunk with
  | Mbool => simp at hchunk
  | Mint8signed =>
      obtain ⟨r, hr, hout⟩ := Res.bind_inversion hchunk
      simp only [Res.pure_def, Res.ok.injEq] at hout
      subst c
      have hp := ireg_of_eq hr
      apply exec_translated_load (dst := dest)
      rw [hp]
      change Asm.exec_load genv .Mint8signed m am rs (.IR r) = _
      exact exec_load_success' heval hload
  | Mint8unsigned =>
      obtain ⟨r, hr, hout⟩ := Res.bind_inversion hchunk
      simp only [Res.pure_def, Res.ok.injEq] at hout
      subst c
      have hp := ireg_of_eq hr
      apply exec_translated_load (dst := dest)
      rw [hp]
      change Asm.exec_load genv .Mint8unsigned m am rs (.IR r) = _
      exact exec_load_success' heval hload
  | Mint16signed =>
      obtain ⟨r, hr, hout⟩ := Res.bind_inversion hchunk
      simp only [Res.pure_def, Res.ok.injEq] at hout
      subst c
      have hp := ireg_of_eq hr
      apply exec_translated_load (dst := dest)
      rw [hp]
      change Asm.exec_load genv .Mint16signed m am rs (.IR r) = _
      exact exec_load_success' heval hload
  | Mint16unsigned =>
      obtain ⟨r, hr, hout⟩ := Res.bind_inversion hchunk
      simp only [Res.pure_def, Res.ok.injEq] at hout
      subst c
      have hp := ireg_of_eq hr
      apply exec_translated_load (dst := dest)
      rw [hp]
      change Asm.exec_load genv .Mint16unsigned m am rs (.IR r) = _
      exact exec_load_success' heval hload
  | Mint32 =>
      obtain ⟨r, hr, hout⟩ := Res.bind_inversion hchunk
      simp only [Res.pure_def, Res.ok.injEq] at hout
      subst c
      have hp := ireg_of_eq hr
      apply exec_translated_load (dst := dest)
      rw [hp]
      change Asm.exec_load genv .Mint32 m am rs (.IR r) = _
      exact exec_load_success' heval hload
  | Mint64 =>
      obtain ⟨r, hr, hout⟩ := Res.bind_inversion hchunk
      simp only [Res.pure_def, Res.ok.injEq] at hout
      subst c
      have hp := ireg_of_eq hr
      apply exec_translated_load (dst := dest)
      rw [hp]
      change Asm.exec_load genv .Mint64 m am rs (.IR r) = _
      exact exec_load_success' heval hload
  | Mfloat32 =>
      obtain ⟨r, hr, hout⟩ := Res.bind_inversion hchunk
      simp only [Res.pure_def, Res.ok.injEq] at hout
      subst c
      have hp := freg_of_eq hr
      apply exec_translated_load (dst := dest)
      rw [hp]
      change Asm.exec_load genv .Mfloat32 m am rs (.FR r) = _
      exact exec_load_success' heval hload
  | Mfloat64 =>
      obtain ⟨r, hr, hout⟩ := Res.bind_inversion hchunk
      simp only [Res.pure_def, Res.ok.injEq] at hout
      subst c
      have hp := freg_of_eq hr
      apply exec_translated_load (dst := dest)
      rw [hp]
      change Asm.exec_load genv .Mfloat64 m am rs (.FR r) = _
      exact exec_load_success' heval hload
  | Many32 => simp at hchunk
  | Many64 => simp at hchunk

/-! ## Translation of memory stores -/

private theorem lessdef_right_eq_of_storev {chunk : MemoryChunk}
    {m m' : Mem} {a a' value : Val}
    (hstore : Mem.storev chunk m a value = some m')
    (hless : Val.lessdef a a') : a' = a := by
  cases hless with
  | lessdef_refl => rfl
  | lessdef_undef => simp [Mem.storev] at hstore

/-- `Asmgenproof1.transl_store_correct`. -/
theorem transl_store_correct {genv : Asm.genv} {fn : Asm.Function}
    {chunk : MemoryChunk} {addr : Addressing} {args : List mreg}
    {src : mreg} {k c : Asm.code} {rs : Asm.regset} {m m' : Mem}
    {a : Val}
    (htrans : Asmgen.transl_store chunk addr args src k = .ok c)
    (haddr : eval_addressing genv (rs (.IR .RSP)) addr
      (args.map Asm.preg_of |>.map rs) = some a)
    (hstore : Mem.storev chunk m a (rs (Asm.preg_of src)) = some m') :
    ∃ rs',
      exec_straight genv fn c rs m k rs' m' ∧
      ∀ r, Asm.data_preg r = true →
        preg_notin r (destroyed_by_store chunk addr) → rs' r = rs r := by
  unfold Asmgen.transl_store at htrans
  obtain ⟨am, ham, hchunk⟩ := Res.bind_inversion htrans
  have hless := transl_addressing_mode_correct ham haddr
  have heval : Asm.eval_addrmode genv am rs = a :=
    lessdef_right_eq_of_storev hstore hless
  cases chunk with
  | Mbool => simp at hchunk
  | Mint8signed => simp at hchunk
  | Mint8unsigned =>
      obtain ⟨r, hr, hbyte⟩ := Res.bind_inversion hchunk
      simp [Asmgen.mk_storebyte, Archi.ptr64] at hbyte
      subst c
      have hp := ireg_of_eq hr
      rw [hp] at hstore
      apply exec_store_result (clobbered := [])
      change Asm.exec_store genv .Mint8unsigned m am rs (.IR r) [] = _
      exact exec_store_success heval hstore
  | Mint16signed => simp at hchunk
  | Mint16unsigned =>
      obtain ⟨r, hr, hout⟩ := Res.bind_inversion hchunk
      simp only [Res.pure_def, Res.ok.injEq] at hout
      subst c
      have hp := ireg_of_eq hr
      rw [hp] at hstore
      apply exec_store_result (clobbered := [])
      change Asm.exec_store genv .Mint16unsigned m am rs (.IR r) [] = _
      exact exec_store_success heval hstore
  | Mint32 =>
      obtain ⟨r, hr, hout⟩ := Res.bind_inversion hchunk
      simp only [Res.pure_def, Res.ok.injEq] at hout
      subst c
      have hp := ireg_of_eq hr
      rw [hp] at hstore
      apply exec_store_result (clobbered := [])
      change Asm.exec_store genv .Mint32 m am rs (.IR r) [] = _
      exact exec_store_success heval hstore
  | Mint64 =>
      obtain ⟨r, hr, hout⟩ := Res.bind_inversion hchunk
      simp only [Res.pure_def, Res.ok.injEq] at hout
      subst c
      have hp := ireg_of_eq hr
      rw [hp] at hstore
      apply exec_store_result (clobbered := [])
      change Asm.exec_store genv .Mint64 m am rs (.IR r) [] = _
      exact exec_store_success heval hstore
  | Mfloat32 =>
      obtain ⟨r, hr, hout⟩ := Res.bind_inversion hchunk
      simp only [Res.pure_def, Res.ok.injEq] at hout
      subst c
      have hp := freg_of_eq hr
      rw [hp] at hstore
      apply exec_store_result (clobbered := [])
      change Asm.exec_store genv .Mfloat32 m am rs (.FR r) [] = _
      exact exec_store_success heval hstore
  | Mfloat64 =>
      obtain ⟨r, hr, hout⟩ := Res.bind_inversion hchunk
      simp only [Res.pure_def, Res.ok.injEq] at hout
      subst c
      have hp := freg_of_eq hr
      rw [hp] at hstore
      apply exec_store_result (clobbered := [])
      change Asm.exec_store genv .Mfloat64 m am rs (.FR r) [] = _
      exact exec_store_success heval hstore
  | Many32 => simp at hchunk
  | Many64 => simp at hchunk

/-! ## Processor conditions -/

/-- `Asmgenproof1.eval_extcond`. -/
def eval_extcond (xc : Asmgen.extcond) (rs : Asm.regset) : Option Bool :=
  match xc with
  | .Cond_base c => Asm.eval_testcond c rs
  | .Cond_and c₁ c₂ => do
      let b₁ ← Asm.eval_testcond c₁ rs
      let b₂ ← Asm.eval_testcond c₂ rs
      some (b₁ && b₂)
  | .Cond_or c₁ c₂ => do
      let b₁ ← Asm.eval_testcond c₁ rs
      let b₂ ← Asm.eval_testcond c₂ rs
      some (b₁ || b₂)

/-- `Asmgenproof1.negate_extcond`. -/
def negate_extcond : Asmgen.extcond → Asmgen.extcond
  | .Cond_base c => .Cond_base (Asmgen.negate_testcond c)
  | .Cond_and c₁ c₂ =>
      .Cond_or (Asmgen.negate_testcond c₁) (Asmgen.negate_testcond c₂)
  | .Cond_or c₁ c₂ =>
      .Cond_and (Asmgen.negate_testcond c₁) (Asmgen.negate_testcond c₂)

/-- `Asmgenproof1.negate_testcond_for_condition`. -/
theorem negate_testcond_for_condition (cond : Condition) :
    negate_extcond (Asmgen.testcond_for_condition cond) =
      Asmgen.testcond_for_condition (negate_condition cond) := by
  cases cond with
  | Ccomp c | Ccompu c | Ccompimm c _ | Ccompuimm c _
  | Ccompl c | Ccomplu c | Ccomplimm c _ | Ccompluimm c _
  | Ccompf c | Cnotcompf c | Ccompfs c | Cnotcompfs c =>
      cases c <;> rfl
  | Cmaskzero _ | Cmasknotzero _ => rfl

@[simp] private theorem i32_eq_bool_one (b : Bool) :
    I32.eq (if b = true then I32.one else I32.zero) I32.one = b := by
  cases b <;> decide

@[simp] private theorem i32_eq_bool_zero (b : Bool) :
    I32.eq (if b = true then I32.one else I32.zero) I32.zero = !b := by
  cases b <;> decide

@[simp] private theorem i32_eq_not_bool_one (b : Bool) :
    I32.eq (if b = false then I32.one else I32.zero) I32.one = !b := by
  cases b <;> decide

@[simp] private theorem i32_eq_not_bool_zero (b : Bool) :
    I32.eq (if b = false then I32.one else I32.zero) I32.zero = b := by
  cases b <;> decide

@[simp] private theorem i32_eq_zero_one :
    I32.eq I32.zero I32.one = false :=
  I32.eq_false _ _ I32.one_not_zero.symm

@[simp] private theorem i32_eq_one_zero :
    I32.eq I32.one I32.zero = false :=
  I32.eq_false _ _ I32.one_not_zero

@[simp] private theorem i32_eq_zero_zero :
    I32.eq I32.zero I32.zero = true := I32.eq_true _

@[simp] private theorem i32_eq_one_one :
    I32.eq I32.one I32.one = true := I32.eq_true _

private theorem i32_signed_le_flags (x y : Int32) :
    (I32.lt x y || I32.eq x y) = !I32.lt y x := by
  unfold I32.lt I32.eq
  rw [← BitVec.sle_eq_slt_or_eq, BitVec.sle_eq_not_slt]

private theorem i32_signed_gt_flags (x y : Int32) :
    ((!I32.lt x y) && (!I32.eq x y)) = I32.lt y x := by
  unfold I32.lt I32.eq
  rw [← BitVec.sle_eq_not_slt]
  simpa only [bne_eq, Bool.beq_comm] using
    (BitVec.slt_eq_sle_and_ne (x := y) (y := x)).symm

@[simp] private theorem of_optbool_some (b : Bool) :
    Val.of_optbool (some b) = Val.of_bool b := by
  cases b <;> rfl

@[simp] private theorem eval_zf_one_of_bool_value (b : Bool) :
    (match Val.of_bool b with
     | .Vint n => some (I32.eq n I32.one)
     | _ => none) = some b := by
  cases b <;> decide

@[simp] private theorem eval_zf_zero_of_bool_value (b : Bool) :
    (match Val.of_bool b with
     | .Vint n => some (I32.eq n I32.zero)
     | _ => none) = some (!b) := by
  cases b <;> decide

@[simp] private theorem eval_zf_one_of_bool (b : Bool) :
    (match Val.of_optbool (some b) with
     | .Vint n => some (I32.eq n I32.one)
     | _ => none) = some b := by
  cases b <;> decide

@[simp] private theorem eval_zf_zero_of_bool (b : Bool) :
    (match Val.of_optbool (some b) with
     | .Vint n => some (I32.eq n I32.zero)
     | _ => none) = some (!b) := by
  cases b <;> decide

private theorem eval_extcond_signed32 (c : Comparison) (x y : Val)
    (rs : Asm.regset) (m : Mem) :
    eval_extcond (Asmgen.testcond_for_condition (.Ccomp c))
        (Asm.nextinstr (Asm.compare_ints x y rs m)) =
      Val.cmp_bool c x y := by
  cases x <;> cases y <;> try { cases c <;> rfl }
  case Vint.Vint n₁ n₂ =>
    cases heq : I32.eq n₁ n₂ with
    | false =>
        have hle := i32_signed_le_flags n₁ n₂
        have hgt := i32_signed_gt_flags n₁ n₂
        simp only [heq, Bool.or_false] at hle
        simp only [heq, Bool.not_false, Bool.and_true] at hgt
        cases c <;>
          simp [eval_extcond, Asmgen.testcond_for_condition,
            Asmgen.testcond_for_signed_comparison, Asm.eval_testcond,
            Asm.nextinstr, Asm.compare_ints, Asm.Pregmap.set,
            Val.cmp_bool, Val.cmpu, Val.cmpu_bool, Val.of_bool,
            Vtrue, Vfalse, Val.sub_overflow, Val.sub, Val.negative,
            I32.cmp, I32.cmpu, I32.lt_sub_overflow, heq, hle]
    | true =>
        have heq' := I32.same_if_eq n₁ n₂ heq
        subst n₂
        cases c <;>
          simp [eval_extcond, Asmgen.testcond_for_condition,
            Asmgen.testcond_for_signed_comparison, Asm.eval_testcond,
            Asm.nextinstr, Asm.compare_ints, Asm.Pregmap.set,
            Val.cmp_bool, Val.cmpu, Val.cmpu_bool, Val.of_bool,
            Vtrue, Vfalse, Val.sub_overflow, Val.sub, Val.negative,
            I32.cmp, I32.cmpu, I32.lt_sub_overflow, I32.lt,
            I32.eq_true, BitVec.slt_eq_decide]

private theorem i32_unsigned_le_flags (x y : Int32) :
    (I32.ltu x y || I32.eq x y) = !I32.ltu y x := by
  by_cases hxy : x = y
  · subst y
    simp [I32.ltu, I32.eq, BitVec.ult_eq_decide]
  · have hne : x.toNat ≠ y.toNat :=
      fun h => hxy (BitVec.eq_of_toNat_eq h)
    by_cases hlt : x.toNat < y.toNat
    · have hnrev : ¬y.toNat < x.toNat := by omega
      simp [I32.ltu, I32.eq, BitVec.ult_eq_decide, hlt, hnrev]
    · have hrev : y.toNat < x.toNat := by omega
      simp [I32.ltu, I32.eq, BitVec.ult_eq_decide, hxy, hlt, hrev]

private theorem i32_unsigned_gt_flags (x y : Int32) :
    ((!I32.ltu x y) && (!I32.eq x y)) = I32.ltu y x := by
  cases heq : I32.eq x y with
  | false =>
      have hle := i32_unsigned_le_flags x y
      simp only [heq, Bool.or_false] at hle
      simp only [Bool.not_false, Bool.and_true, hle]
      cases I32.ltu y x <;> rfl
  | true =>
      have hxy := I32.same_if_eq x y heq
      subst y
      simp [I32.ltu, BitVec.ult_eq_decide]

private theorem eval_extcond_unsigned32 (c : Comparison) (x y : Val)
    (rs : Asm.regset) (m : Mem) :
    eval_extcond (Asmgen.testcond_for_condition (.Ccompu c))
        (Asm.nextinstr (Asm.compare_ints x y rs m)) =
      Val.cmpu_bool (Mem.valid_pointer m) c x y := by
  cases x <;> cases y <;>
    try { cases c <;>
      simp [eval_extcond, Asmgen.testcond_for_condition,
        Asmgen.testcond_for_unsigned_comparison, Asm.eval_testcond,
        Asm.nextinstr, Asm.compare_ints, Asm.Pregmap.set,
        Val.cmpu, Val.cmpu_bool, Val.of_optbool, Val.sub_overflow,
        Val.sub, Val.negative, Archi.ptr64] }
  case Vint.Vint n₁ n₂ =>
    cases heq : I32.eq n₁ n₂ with
    | false =>
        have hle := i32_unsigned_le_flags n₁ n₂
        simp only [heq, Bool.or_false] at hle
        cases hrev : I32.ltu n₂ n₁ <;>
          cases c <;>
          simp [eval_extcond, Asmgen.testcond_for_condition,
            Asmgen.testcond_for_unsigned_comparison, Asm.eval_testcond,
            Asm.nextinstr, Asm.compare_ints, Asm.Pregmap.set,
            Val.cmpu, Val.cmpu_bool, Val.of_bool, Vtrue, Vfalse,
            I32.cmpu, heq, hle, hrev]
    | true =>
        have heq' := I32.same_if_eq n₁ n₂ heq
        subst n₂
        cases c <;>
          simp [eval_extcond, Asmgen.testcond_for_condition,
            Asmgen.testcond_for_unsigned_comparison, Asm.eval_testcond,
            Asm.nextinstr, Asm.compare_ints, Asm.Pregmap.set,
            Val.cmpu, Val.cmpu_bool, Val.of_bool, Vtrue, Vfalse,
            I32.cmpu, I32.ltu, I32.eq_true, BitVec.ult_eq_decide]

/-! ### Sixty-four-bit comparisons

`Integers.lean` currently exposes the 32-bit `lt_sub_overflow` theorem, but the
same functor-instantiated theorem for `Int64` is not part of its public API.
The assembler correctness proof needs precisely that instance because x86
stores the low bit of each 64-bit flag in a 32-bit pseudo-register. -/

private theorem i64_signed_sub_cases (x y : Int64) :
    ((I64.sub x y).toInt = x.toInt - y.toInt ∧
       -9223372036854775808 ≤ x.toInt - y.toInt ∧
       x.toInt - y.toInt ≤ 9223372036854775807) ∨
    ((I64.sub x y).toInt = x.toInt - y.toInt - 18446744073709551616 ∧
       9223372036854775807 < x.toInt - y.toInt) ∨
    ((I64.sub x y).toInt = x.toInt - y.toInt + 18446744073709551616 ∧
       x.toInt - y.toInt < -9223372036854775808) := by
  have hx : -9223372036854775808 ≤ x.toInt ∧
      x.toInt ≤ 9223372036854775807 := I64.signed_range x
  have hy : -9223372036854775808 ≤ y.toInt ∧
      y.toInt ≤ 9223372036854775807 := I64.signed_range y
  have hs : (I64.sub x y).toInt =
      (x.toInt - y.toInt).bmod (2 ^ 64) := BitVec.toInt_sub
  rw [Int.bmod_eq_emod] at hs
  split at hs <;> omega

private theorem i64_lt_sub_overflow (x y : Int64) :
    I64.xor (I64.sub_overflow x y I64.zero)
        (I64.negative (I64.sub x y)) =
      if I64.lt x y then I64.one else I64.zero := by
  unfold I64.sub_overflow I64.negative
  simp only [I64.signed, I64.min_signed, I64.max_signed]
  simp only [show (I64.zero : Int64).toInt = 0 from by decide, Int.sub_zero]
  have hlt : I64.lt x y = decide (x.toInt < y.toInt) :=
    BitVec.slt_eq_decide
  have hlts : I64.lt (I64.sub x y) I64.zero =
      decide ((I64.sub x y).toInt < 0) := by
    rw [show I64.lt (I64.sub x y) I64.zero =
        decide ((I64.sub x y).toInt < (I64.zero : Int64).toInt)
          from BitVec.slt_eq_decide,
      show (I64.zero : Int64).toInt = 0 from by decide]
  rw [hlt, hlts]
  have hrx : -9223372036854775808 ≤ x.toInt ∧
      x.toInt ≤ 9223372036854775807 := I64.signed_range x
  have hry : -9223372036854775808 ≤ y.toInt ∧
      y.toInt ≤ 9223372036854775807 := I64.signed_range y
  rcases i64_signed_sub_cases x y with
      ⟨hv, h₁, h₂⟩ | ⟨hv, h₁⟩ | ⟨hv, h₁⟩
  · rw [if_pos ⟨h₁, h₂⟩]
    by_cases hc : x.toInt < y.toInt
    · rw [if_pos (decide_eq_true (show (I64.sub x y).toInt < 0 by omega)),
        if_pos (decide_eq_true hc)]
      decide
    · rw [if_neg (by simp only [decide_eq_true_eq]; omega),
        if_neg (by simp only [decide_eq_true_eq]; omega)]
      decide
  · rw [if_neg (by rintro ⟨-, h₃⟩; omega),
      if_pos (decide_eq_true (show (I64.sub x y).toInt < 0 by omega)),
      if_neg (by simp only [decide_eq_true_eq]; omega)]
    decide
  · rw [if_neg (by rintro ⟨h₃, -⟩; omega),
      if_neg (by simp only [decide_eq_true_eq]; omega),
      if_pos (decide_eq_true (show x.toInt < y.toInt by omega))]
    decide

private theorem int64_sub_overflow (x y : Int64) :
    I32.xor
        (I32.repr (I64.unsigned (I64.sub_overflow x y I64.zero)))
        (I32.repr (I64.unsigned (I64.negative (I64.sub x y)))) =
      if I64.lt x y then I32.one else I32.zero := by
  have hmap :
      I32.xor
          (I32.repr (I64.unsigned (I64.sub_overflow x y I64.zero)))
          (I32.repr (I64.unsigned (I64.negative (I64.sub x y)))) =
        I32.repr (I64.unsigned
          (I64.xor (I64.sub_overflow x y I64.zero)
            (I64.negative (I64.sub x y)))) := by
    simp [I64.xor, I32.xor, I64.unsigned, I32.repr]
  rw [hmap, i64_lt_sub_overflow]
  cases I64.lt x y <;> decide

private theorem i64_signed_le_flags (x y : Int64) :
    (I64.lt x y || I64.eq x y) = !I64.lt y x := by
  unfold I64.lt I64.eq
  rw [← BitVec.sle_eq_slt_or_eq, BitVec.sle_eq_not_slt]

private theorem i64_signed_gt_flags (x y : Int64) :
    ((!I64.lt x y) && (!I64.eq x y)) = I64.lt y x := by
  unfold I64.lt I64.eq
  rw [← BitVec.sle_eq_not_slt]
  simpa only [bne_eq, Bool.beq_comm] using
    (BitVec.slt_eq_sle_and_ne (x := y) (y := x)).symm

private theorem eval_extcond_signed64 (c : Comparison) (x y : Val)
    (rs : Asm.regset) (m : Mem) {b : Bool}
    (hcmp : Val.cmpl_bool c x y = some b) :
    eval_extcond (Asmgen.testcond_for_condition (.Ccompl c))
        (Asm.nextinstr (Asm.compare_longs x y rs m)) =
      some b := by
  cases x <;> cases y <;> try { simp [Val.cmpl_bool] at hcmp }
  case Vlong.Vlong n₁ n₂ =>
    simp only [Val.cmpl_bool, Option.some.injEq] at hcmp
    subst b
    cases heq : I64.eq n₁ n₂ with
    | false =>
        have hle := i64_signed_le_flags n₁ n₂
        have hgt := i64_signed_gt_flags n₁ n₂
        simp only [heq, Bool.or_false] at hle
        simp only [heq, Bool.not_false, Bool.and_true] at hgt
        cases c <;>
          simp [eval_extcond, Asmgen.testcond_for_condition,
            Asmgen.testcond_for_signed_comparison, Asm.eval_testcond,
            Asm.nextinstr, Asm.compare_longs, Asm.Pregmap.set,
            Val.cmplu, Val.cmplu_bool, Val.maketotal,
            Val.of_bool, Vtrue, Vfalse, Val.subl_overflow, Val.subl,
            Val.negativel, I64.cmp, I64.cmpu, int64_sub_overflow,
            heq, hle]
    | true =>
        have heq' := I64.same_if_eq n₁ n₂ heq
        subst n₂
        cases c <;>
          simp [eval_extcond, Asmgen.testcond_for_condition,
            Asmgen.testcond_for_signed_comparison, Asm.eval_testcond,
            Asm.nextinstr, Asm.compare_longs, Asm.Pregmap.set,
            Val.cmplu, Val.cmplu_bool, Val.maketotal,
            Val.of_bool, Vtrue, Vfalse, Val.subl_overflow, Val.subl,
            Val.negativel, I64.cmp, I64.cmpu, int64_sub_overflow,
            I64.lt, I64.eq_true, BitVec.slt_eq_decide]

private theorem i64_unsigned_le_flags (x y : Int64) :
    (I64.ltu x y || I64.eq x y) = !I64.ltu y x := by
  by_cases hxy : x = y
  · subst y
    simp [I64.ltu, I64.eq, BitVec.ult_eq_decide]
  · have hne : x.toNat ≠ y.toNat :=
      fun h => hxy (BitVec.eq_of_toNat_eq h)
    by_cases hlt : x.toNat < y.toNat
    · have hnrev : ¬y.toNat < x.toNat := by omega
      simp [I64.ltu, I64.eq, BitVec.ult_eq_decide, hlt, hnrev]
    · have hrev : y.toNat < x.toNat := by omega
      simp [I64.ltu, I64.eq, BitVec.ult_eq_decide, hxy, hlt, hrev]

private theorem eval_extcond_unsigned64 (c : Comparison) (x y : Val)
    (rs : Asm.regset) (m : Mem) {b : Bool}
    (hcmp : Val.cmplu_bool (Mem.valid_pointer m) c x y = some b) :
    eval_extcond (Asmgen.testcond_for_condition (.Ccomplu c))
        (Asm.nextinstr (Asm.compare_longs x y rs m)) = some b := by
  cases x <;> cases y <;>
    simp [Val.cmplu_bool, Archi.ptr64] at hcmp
  case Vlong.Vlong n₁ n₂ =>
    subst b
    cases heq : I64.eq n₁ n₂ with
    | false =>
        have hle := i64_unsigned_le_flags n₁ n₂
        simp only [heq, Bool.or_false] at hle
        cases hrev : I64.ltu n₂ n₁ <;>
          cases c <;>
          simp [eval_extcond, Asmgen.testcond_for_condition,
            Asmgen.testcond_for_unsigned_comparison, Asm.eval_testcond,
            Asm.nextinstr, Asm.compare_longs, Asm.Pregmap.set,
            Val.cmplu, Val.cmplu_bool, Val.maketotal, Val.of_bool,
            Vtrue, Vfalse, I64.cmpu, heq, hle, hrev]
    | true =>
        have heq' := I64.same_if_eq n₁ n₂ heq
        subst n₂
        cases c <;>
          simp [eval_extcond, Asmgen.testcond_for_condition,
            Asmgen.testcond_for_unsigned_comparison, Asm.eval_testcond,
            Asm.nextinstr, Asm.compare_longs, Asm.Pregmap.set,
            Val.cmplu, Val.cmplu_bool, Val.maketotal, Val.of_bool,
            Vtrue, Vfalse, I64.cmpu, I64.ltu, I64.eq_true,
            BitVec.ult_eq_decide]
  case Vlong.Vptr n b₂ ofs₂ =>
    cases c <;>
      simp_all [eval_extcond, Asmgen.testcond_for_condition,
        Asmgen.testcond_for_unsigned_comparison, Asm.eval_testcond,
        Asm.nextinstr, Asm.compare_longs, Asm.Pregmap.set,
        Val.cmplu, Val.cmplu_bool, Val.maketotal, Val.of_bool,
        Val.cmp_different_blocks, Archi.ptr64, Vfalse]
  case Vptr.Vlong b₁ ofs₁ n =>
    cases c <;>
      simp_all [eval_extcond, Asmgen.testcond_for_condition,
        Asmgen.testcond_for_unsigned_comparison, Asm.eval_testcond,
        Asm.nextinstr, Asm.compare_longs, Asm.Pregmap.set,
        Val.cmplu, Val.cmplu_bool, Val.maketotal, Val.of_bool,
        Val.cmp_different_blocks, Archi.ptr64, Vfalse]
  case Vptr.Vptr b₁ ofs₁ b₂ ofs₂ =>
    by_cases hblocks : b₁ = b₂
    · subst b₂
      simp at hcmp
      cases heq : I64.eq ofs₁ ofs₂ with
      | false =>
        have hle := i64_unsigned_le_flags ofs₁ ofs₂
        simp only [heq, Bool.or_false] at hle
        cases hrev : I64.ltu ofs₂ ofs₁ <;>
          cases c <;>
          simp_all [eval_extcond, Asmgen.testcond_for_condition,
            Asmgen.testcond_for_unsigned_comparison, Asm.eval_testcond,
            Asm.nextinstr, Asm.compare_longs, Asm.Pregmap.set,
            Val.cmplu, Val.cmplu_bool, Val.maketotal, Val.of_bool,
            POfs.cmpu, I64.cmpu, Archi.ptr64, Vtrue, Vfalse]
      | true =>
        have heq' := I64.same_if_eq ofs₁ ofs₂ heq
        subst ofs₂
        cases c <;>
          simp_all [eval_extcond, Asmgen.testcond_for_condition,
            Asmgen.testcond_for_unsigned_comparison, Asm.eval_testcond,
            Asm.nextinstr, Asm.compare_longs, Asm.Pregmap.set,
            Val.cmplu, Val.cmplu_bool, Val.maketotal, Val.of_bool,
            POfs.cmpu, I64.cmpu, I64.ltu, I64.eq_true,
            BitVec.ult_eq_decide, Archi.ptr64, Vtrue, Vfalse]
    · simp [hblocks] at hcmp
      cases c <;>
        simp_all [eval_extcond, Asmgen.testcond_for_condition,
          Asmgen.testcond_for_unsigned_comparison, Asm.eval_testcond,
          Asm.nextinstr, Asm.compare_longs, Asm.Pregmap.set,
          Val.cmplu, Val.cmplu_bool, Val.maketotal, Val.of_bool,
          Val.cmp_different_blocks, Archi.ptr64, Vfalse]

/-! ### Floating-point comparisons -/

/-- `Asmgenproof1.swap_floats`: the x86 compare instruction reverses the two
floating operands for `<` and `≤`. -/
def swap_floats {A : Type} (c : Comparison) (x y : A) : A :=
  match c with
  | .Clt | .Cle => y
  | .Ceq | .Cne | .Cgt | .Cge => x

theorem swap_floats_commut {A B : Type} (c : Comparison) (f : A → B)
    (x y : A) : swap_floats c (f x) (f y) = f (swap_floats c x y) := by
  cases c <;> rfl

attribute [local simp] cmpOfComparison orderedOfComparison Vtrue Vfalse
  swapComparison

private theorem eval_extcond_float (c : Comparison) (x y : Float)
    (rs : Asm.regset) :
    eval_extcond (Asmgen.testcond_for_condition (.Ccompf c))
        (Asm.nextinstr (Asm.compare_floats
          (.Vfloat (swap_floats c x y))
          (.Vfloat (swap_floats c y x)) rs)) =
      some (Float.cmp c x y) := by
  cases c with
  | Ceq =>
      cases h : Float.compare x y with
      | none =>
          simp [eval_extcond, Asmgen.testcond_for_condition,
            Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats,
            Asm.Pregmap.set, swap_floats, Val.of_bool,
            Float.cmp, Float.ordered, h]
      | some o =>
          cases o <;>
            simp [eval_extcond, Asmgen.testcond_for_condition,
              Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats,
              Asm.Pregmap.set, swap_floats, Val.of_bool,
              Float.cmp, Float.ordered, h]

  | Cne =>
      cases h : Float.compare x y with
      | none =>
          simp [eval_extcond, Asmgen.testcond_for_condition,
            Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats,
            Asm.Pregmap.set, swap_floats, Val.of_bool,
            Float.cmp, Float.ordered, h]
      | some o =>
          cases o <;>
            simp [eval_extcond, Asmgen.testcond_for_condition,
              Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats,
              Asm.Pregmap.set, swap_floats, Val.of_bool,
              Float.cmp, Float.ordered, h]
  | Clt =>
      rw [← Float.cmp_swap .Clt y x]
      cases h : Float.compare y x with
      | none =>
          simp [eval_extcond, Asmgen.testcond_for_condition,
            Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats,
            Asm.Pregmap.set, swap_floats, Val.of_bool,
            Float.cmp, Float.ordered, h]
      | some o =>
          cases o <;>
            simp [eval_extcond, Asmgen.testcond_for_condition,
              Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats,
              Asm.Pregmap.set, swap_floats, Val.of_bool,
              Float.cmp, Float.ordered, h]
  | Cle =>
      rw [← Float.cmp_swap .Cle y x]
      cases h : Float.compare y x with
      | none =>
          simp [eval_extcond, Asmgen.testcond_for_condition,
            Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats,
            Asm.Pregmap.set, swap_floats, Val.of_bool,
            Float.cmp, Float.ordered, h]
      | some o =>
          cases o <;>
            simp [eval_extcond, Asmgen.testcond_for_condition,
              Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats,
              Asm.Pregmap.set, swap_floats, Val.of_bool,
              Float.cmp, Float.ordered, h]
  | Cgt =>
      cases h : Float.compare x y with
      | none =>
          simp [eval_extcond, Asmgen.testcond_for_condition,
            Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats,
            Asm.Pregmap.set, swap_floats, Val.of_bool,
            Float.cmp, Float.ordered, h]
      | some o =>
          cases o <;>
            simp [eval_extcond, Asmgen.testcond_for_condition,
              Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats,
              Asm.Pregmap.set, swap_floats, Val.of_bool,
              Float.cmp, Float.ordered, h]
  | Cge =>
      cases h : Float.compare x y with
      | none =>
          simp [eval_extcond, Asmgen.testcond_for_condition,
            Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats,
            Asm.Pregmap.set, swap_floats, Val.of_bool,
            Float.cmp, Float.ordered, h]
      | some o =>
          cases o <;>
            simp [eval_extcond, Asmgen.testcond_for_condition,
              Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats,
              Asm.Pregmap.set, swap_floats, Val.of_bool,
              Float.cmp, Float.ordered, h]

private theorem eval_extcond_float32 (c : Comparison) (x y : Float32')
    (rs : Asm.regset) :
    eval_extcond (Asmgen.testcond_for_condition (.Ccompfs c))
        (Asm.nextinstr (Asm.compare_floats32
          (.Vsingle (swap_floats c x y))
          (.Vsingle (swap_floats c y x)) rs)) =
      some (Float32'.cmp c x y) := by
  cases c with
  | Ceq =>
      cases h : Float32'.compare x y with
      | none =>
          simp [eval_extcond, Asmgen.testcond_for_condition,
            Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats32,
            Asm.Pregmap.set, swap_floats, Val.of_bool,
            Float32'.cmp, Float32'.ordered, h]
      | some o =>
          cases o <;>
            simp [eval_extcond, Asmgen.testcond_for_condition,
              Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats32,
              Asm.Pregmap.set, swap_floats, Val.of_bool,
              Float32'.cmp, Float32'.ordered, h]

  | Cne =>
      cases h : Float32'.compare x y with
      | none =>
          simp [eval_extcond, Asmgen.testcond_for_condition,
            Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats32,
            Asm.Pregmap.set, swap_floats, Val.of_bool,
            Float32'.cmp, Float32'.ordered, h]
      | some o =>
          cases o <;>
            simp [eval_extcond, Asmgen.testcond_for_condition,
              Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats32,
              Asm.Pregmap.set, swap_floats, Val.of_bool,
              Float32'.cmp, Float32'.ordered, h]
  | Clt =>
      rw [← Float32'.cmp_swap .Clt y x]
      cases h : Float32'.compare y x with
      | none =>
          simp [eval_extcond, Asmgen.testcond_for_condition,
            Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats32,
            Asm.Pregmap.set, swap_floats, Val.of_bool,
            Float32'.cmp, Float32'.ordered, h]
      | some o =>
          cases o <;>
            simp [eval_extcond, Asmgen.testcond_for_condition,
              Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats32,
              Asm.Pregmap.set, swap_floats, Val.of_bool,
              Float32'.cmp, Float32'.ordered, h]
  | Cle =>
      rw [← Float32'.cmp_swap .Cle y x]
      cases h : Float32'.compare y x with
      | none =>
          simp [eval_extcond, Asmgen.testcond_for_condition,
            Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats32,
            Asm.Pregmap.set, swap_floats, Val.of_bool,
            Float32'.cmp, Float32'.ordered, h]
      | some o =>
          cases o <;>
            simp [eval_extcond, Asmgen.testcond_for_condition,
              Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats32,
              Asm.Pregmap.set, swap_floats, Val.of_bool,
              Float32'.cmp, Float32'.ordered, h]
  | Cgt =>
      cases h : Float32'.compare x y with
      | none =>
          simp [eval_extcond, Asmgen.testcond_for_condition,
            Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats32,
            Asm.Pregmap.set, swap_floats, Val.of_bool,
            Float32'.cmp, Float32'.ordered, h]
      | some o =>
          cases o <;>
            simp [eval_extcond, Asmgen.testcond_for_condition,
              Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats32,
              Asm.Pregmap.set, swap_floats, Val.of_bool,
              Float32'.cmp, Float32'.ordered, h]
  | Cge =>
      cases h : Float32'.compare x y with
      | none =>
          simp [eval_extcond, Asmgen.testcond_for_condition,
            Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats32,
            Asm.Pregmap.set, swap_floats, Val.of_bool,
            Float32'.cmp, Float32'.ordered, h]
      | some o =>
          cases o <;>
            simp [eval_extcond, Asmgen.testcond_for_condition,
              Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats32,
              Asm.Pregmap.set, swap_floats, Val.of_bool,
              Float32'.cmp, Float32'.ordered, h]


private theorem eval_extcond_neg_float (c : Comparison) (x y : Float)
    (rs : Asm.regset) :
    eval_extcond (Asmgen.testcond_for_condition (.Cnotcompf c))
        (Asm.nextinstr (Asm.compare_floats
          (.Vfloat (swap_floats c x y))
          (.Vfloat (swap_floats c y x)) rs)) =
      some (!Float.cmp c x y) := by
  have hpos := eval_extcond_float c x y rs
  cases c with
  | Ceq =>
      cases ho : Float.ordered x y <;>
        cases he : Float.cmp .Ceq x y <;>
        simp_all [eval_extcond, Asmgen.testcond_for_condition,
          Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats,
          Asm.Pregmap.set, swap_floats, Val.of_bool]
  | Cne =>
      cases ho : Float.ordered x y <;>
        cases he : Float.cmp .Ceq x y <;>
        simp_all [eval_extcond, Asmgen.testcond_for_condition,
          Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats,
          Asm.Pregmap.set, swap_floats, Val.of_bool]
  | Clt =>
      cases hg : Float.cmp .Cge y x <;>
        cases he : Float.cmp .Ceq y x <;>
        cases ho : Float.ordered y x <;>
        simp_all [eval_extcond, Asmgen.testcond_for_condition,
          Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats,
          Asm.Pregmap.set, swap_floats, Val.of_bool]
  | Cle =>
      cases hg : Float.cmp .Cge y x <;>
        simp_all [eval_extcond, Asmgen.testcond_for_condition,
          Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats,
          Asm.Pregmap.set, swap_floats, Val.of_bool]
  | Cgt =>
      cases hg : Float.cmp .Cge x y <;>
        cases he : Float.cmp .Ceq x y <;>
        cases ho : Float.ordered x y <;>
        simp_all [eval_extcond, Asmgen.testcond_for_condition,
          Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats,
          Asm.Pregmap.set, swap_floats, Val.of_bool]
  | Cge =>
      cases hg : Float.cmp .Cge x y <;>
        simp_all [eval_extcond, Asmgen.testcond_for_condition,
          Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats,
          Asm.Pregmap.set, swap_floats, Val.of_bool]

private theorem eval_extcond_neg_float32 (c : Comparison) (x y : Float32')
    (rs : Asm.regset) :
    eval_extcond (Asmgen.testcond_for_condition (.Cnotcompfs c))
        (Asm.nextinstr (Asm.compare_floats32
          (.Vsingle (swap_floats c x y))
          (.Vsingle (swap_floats c y x)) rs)) =
      some (!Float32'.cmp c x y) := by
  have hpos := eval_extcond_float32 c x y rs
  cases c with
  | Ceq =>
      cases ho : Float32'.ordered x y <;>
        cases he : Float32'.cmp .Ceq x y <;>
        simp_all [eval_extcond, Asmgen.testcond_for_condition,
          Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats32,
          Asm.Pregmap.set, swap_floats, Val.of_bool]
  | Cne =>
      cases ho : Float32'.ordered x y <;>
        cases he : Float32'.cmp .Ceq x y <;>
        simp_all [eval_extcond, Asmgen.testcond_for_condition,
          Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats32,
          Asm.Pregmap.set, swap_floats, Val.of_bool]
  | Clt =>
      cases hg : Float32'.cmp .Cge y x <;>
        cases he : Float32'.cmp .Ceq y x <;>
        cases ho : Float32'.ordered y x <;>
        simp_all [eval_extcond, Asmgen.testcond_for_condition,
          Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats32,
          Asm.Pregmap.set, swap_floats, Val.of_bool]
  | Cle =>
      cases hg : Float32'.cmp .Cge y x <;>
        simp_all [eval_extcond, Asmgen.testcond_for_condition,
          Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats32,
          Asm.Pregmap.set, swap_floats, Val.of_bool]
  | Cgt =>
      cases hg : Float32'.cmp .Cge x y <;>
        cases he : Float32'.cmp .Ceq x y <;>
        cases ho : Float32'.ordered x y <;>
        simp_all [eval_extcond, Asmgen.testcond_for_condition,
          Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats32,
          Asm.Pregmap.set, swap_floats, Val.of_bool]
  | Cge =>
      cases hg : Float32'.cmp .Cge x y <;>
        simp_all [eval_extcond, Asmgen.testcond_for_condition,
          Asm.eval_testcond, Asm.nextinstr, Asm.compare_floats32,
          Asm.Pregmap.set, swap_floats, Val.of_bool]

/-! ### Preservation by comparisons -/

private theorem compare_ints_data (x y : Val) (rs : Asm.regset) (m : Mem)
    (r : Asm.preg) (hdata : Asm.data_preg r = true) :
    Asm.nextinstr (Asm.compare_ints x y rs m) r = rs r := by
  rw [nextinstr_inv1 hdata]
  cases r <;> simp_all [Asm.compare_ints, Asm.Pregmap.set, Asm.data_preg]

private theorem compare_longs_data (x y : Val) (rs : Asm.regset) (m : Mem)
    (r : Asm.preg) (hdata : Asm.data_preg r = true) :
    Asm.nextinstr (Asm.compare_longs x y rs m) r = rs r := by
  rw [nextinstr_inv1 hdata]
  cases r <;> simp_all [Asm.compare_longs, Asm.Pregmap.set, Asm.data_preg]

private theorem compare_floats_data (x y : Val) (rs : Asm.regset)
    (r : Asm.preg) (hdata : Asm.data_preg r = true) :
    Asm.nextinstr (Asm.compare_floats x y rs) r = rs r := by
  rw [nextinstr_inv1 hdata]
  cases x <;> cases y <;> cases r <;>
    simp_all [Asm.compare_floats, Asm.undef_regs, Asm.Pregmap.set,
      Asm.data_preg]

private theorem compare_floats_pc (x y : Val) (rs : Asm.regset) :
    Asm.nextinstr (Asm.compare_floats x y rs) .PC =
      Val.offset_ptr (rs .PC) POfs.one := by
  rw [nextinstr_pc]
  cases x <;> cases y <;>
    simp [Asm.compare_floats, Asm.undef_regs, Asm.Pregmap.set]

private theorem compare_floats32_data (x y : Val) (rs : Asm.regset)
    (r : Asm.preg) (hdata : Asm.data_preg r = true) :
    Asm.nextinstr (Asm.compare_floats32 x y rs) r = rs r := by
  rw [nextinstr_inv1 hdata]
  cases x <;> cases y <;> cases r <;>
    simp_all [Asm.compare_floats32, Asm.undef_regs, Asm.Pregmap.set,
      Asm.data_preg]

private theorem compare_floats32_pc (x y : Val) (rs : Asm.regset) :
    Asm.nextinstr (Asm.compare_floats32 x y rs) .PC =
      Val.offset_ptr (rs .PC) POfs.one := by
  rw [nextinstr_pc]
  cases x <;> cases y <;>
    simp [Asm.compare_floats32, Asm.undef_regs, Asm.Pregmap.set]

private theorem signed32_extcond_pair (c : Comparison) (x y : Val)
    (rs : Asm.regset) (m : Mem) {b : Bool}
    (hcmp : Val.cmp_bool c x y = some b) :
    eval_extcond (Asmgen.testcond_for_condition (.Ccomp c))
          (Asm.nextinstr (Asm.compare_ints x y rs m)) = some b ∧
      eval_extcond
          (Asmgen.testcond_for_condition (negate_condition (.Ccomp c)))
          (Asm.nextinstr (Asm.compare_ints x y rs m)) = some (!b) := by
  constructor
  · simpa [hcmp] using eval_extcond_signed32 c x y rs m
  · have hneg : Val.cmp_bool (negateComparison c) x y = some (!b) := by
      rw [Val.negate_cmp_bool, hcmp]
      rfl
    simpa [negate_condition, hneg] using
      (eval_extcond_signed32 (negateComparison c) x y rs m)

private theorem unsigned32_extcond_pair (c : Comparison) (x y : Val)
    (rs : Asm.regset) (m : Mem) {b : Bool}
    (hcmp : Val.cmpu_bool (Mem.valid_pointer m) c x y = some b) :
    eval_extcond (Asmgen.testcond_for_condition (.Ccompu c))
          (Asm.nextinstr (Asm.compare_ints x y rs m)) = some b ∧
      eval_extcond
          (Asmgen.testcond_for_condition (negate_condition (.Ccompu c)))
          (Asm.nextinstr (Asm.compare_ints x y rs m)) = some (!b) := by
  constructor
  · simpa [hcmp] using eval_extcond_unsigned32 c x y rs m
  · have hneg :
        Val.cmpu_bool (Mem.valid_pointer m) (negateComparison c) x y =
          some (!b) := by
      rw [Val.negate_cmpu_bool, hcmp]
      rfl
    simpa [negate_condition, hneg] using
      (eval_extcond_unsigned32 (negateComparison c) x y rs m)

private theorem signed64_extcond_pair (c : Comparison) (x y : Val)
    (rs : Asm.regset) (m : Mem) {b : Bool}
    (hcmp : Val.cmpl_bool c x y = some b) :
    eval_extcond (Asmgen.testcond_for_condition (.Ccompl c))
          (Asm.nextinstr (Asm.compare_longs x y rs m)) = some b ∧
      eval_extcond
          (Asmgen.testcond_for_condition (negate_condition (.Ccompl c)))
          (Asm.nextinstr (Asm.compare_longs x y rs m)) = some (!b) := by
  constructor
  · exact eval_extcond_signed64 c x y rs m hcmp
  · have hneg : Val.cmpl_bool (negateComparison c) x y = some (!b) := by
      rw [Val.negate_cmpl_bool, hcmp]
      rfl
    simpa [negate_condition] using
      (eval_extcond_signed64 (negateComparison c) x y rs m hneg)

private theorem unsigned64_extcond_pair (c : Comparison) (x y : Val)
    (rs : Asm.regset) (m : Mem) {b : Bool}
    (hcmp : Val.cmplu_bool (Mem.valid_pointer m) c x y = some b) :
    eval_extcond (Asmgen.testcond_for_condition (.Ccomplu c))
          (Asm.nextinstr (Asm.compare_longs x y rs m)) = some b ∧
      eval_extcond
          (Asmgen.testcond_for_condition (negate_condition (.Ccomplu c)))
          (Asm.nextinstr (Asm.compare_longs x y rs m)) = some (!b) := by
  constructor
  · exact eval_extcond_unsigned64 c x y rs m hcmp
  · have hneg :
        Val.cmplu_bool (Mem.valid_pointer m) (negateComparison c) x y =
          some (!b) := by
      rw [Val.negate_cmplu_bool, hcmp]
      rfl
    simpa [negate_condition] using
      (eval_extcond_unsigned64 (negateComparison c) x y rs m hneg)

private theorem transl_cond_Ccomp_correct {genv : Asm.genv}
    {fn : Asm.Function} {cmp : Comparison} {args : List mreg}
    {k code : Asm.code} {rs : Asm.regset} {m : Mem}
    (htrans : Asmgen.transl_cond (.Ccomp cmp) args k = .ok code) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      (match eval_condition (.Ccomp cmp)
          ((args.map Asm.preg_of).map rs) m with
       | none => True
       | some b =>
          eval_extcond (Asmgen.testcond_for_condition (.Ccomp cmp)) rs' =
              some b ∧
            eval_extcond
                (Asmgen.testcond_for_condition
                  (negate_condition (.Ccomp cmp))) rs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  cases args with
  | nil => simp [Asmgen.transl_cond] at htrans
  | cons a₁ tail =>
      cases tail with
      | nil => simp [Asmgen.transl_cond] at htrans
      | cons a₂ tail =>
          cases tail with
          | cons a₃ tail => simp [Asmgen.transl_cond] at htrans
          | nil =>
              simp only [Asmgen.transl_cond] at htrans
              obtain ⟨r₁, hr₁, htrans⟩ := Res.bind_inversion htrans
              obtain ⟨r₂, hr₂, hcode⟩ := Res.bind_inversion htrans
              simp only [pure, Res.ok.injEq] at hcode
              subst code
              have hp₁ := ireg_of_eq hr₁
              have hp₂ := ireg_of_eq hr₂
              let rs' := Asm.nextinstr
                (Asm.compare_ints (rs (.IR r₁)) (rs (.IR r₂)) rs m)
              refine ⟨rs', ?_, ?_, ?_⟩
              · exact .exec_straight_one rfl (nextinstr_pc _)
              · simp only [List.map_cons, List.map_nil, eval_condition]
                rw [hp₁, hp₂]
                cases hcmp : Val.cmp_bool cmp (rs (.IR r₁)) (rs (.IR r₂)) with
                | none => trivial
                | some b =>
                    exact signed32_extcond_pair cmp (rs (.IR r₁))
                      (rs (.IR r₂)) rs m hcmp
              · intro r hdata
                exact compare_ints_data _ _ rs m r hdata

private theorem transl_cond_Ccompu_correct {genv : Asm.genv}
    {fn : Asm.Function} {cmp : Comparison} {args : List mreg}
    {k code : Asm.code} {rs : Asm.regset} {m : Mem}
    (htrans : Asmgen.transl_cond (.Ccompu cmp) args k = .ok code) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      (match eval_condition (.Ccompu cmp)
          ((args.map Asm.preg_of).map rs) m with
       | none => True
       | some b =>
          eval_extcond (Asmgen.testcond_for_condition (.Ccompu cmp)) rs' =
              some b ∧
            eval_extcond
                (Asmgen.testcond_for_condition
                  (negate_condition (.Ccompu cmp))) rs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  cases args with
  | nil => simp [Asmgen.transl_cond] at htrans
  | cons a₁ tail =>
      cases tail with
      | nil => simp [Asmgen.transl_cond] at htrans
      | cons a₂ tail =>
          cases tail with
          | cons a₃ tail => simp [Asmgen.transl_cond] at htrans
          | nil =>
              simp only [Asmgen.transl_cond] at htrans
              obtain ⟨r₁, hr₁, htrans⟩ := Res.bind_inversion htrans
              obtain ⟨r₂, hr₂, hcode⟩ := Res.bind_inversion htrans
              simp only [pure, Res.ok.injEq] at hcode
              subst code
              have hp₁ := ireg_of_eq hr₁
              have hp₂ := ireg_of_eq hr₂
              let rs' := Asm.nextinstr
                (Asm.compare_ints (rs (.IR r₁)) (rs (.IR r₂)) rs m)
              refine ⟨rs', ?_, ?_, ?_⟩
              · exact .exec_straight_one rfl (nextinstr_pc _)
              · simp only [List.map_cons, List.map_nil, eval_condition]
                rw [hp₁, hp₂]
                cases hcmp : Val.cmpu_bool (Mem.valid_pointer m) cmp (rs (.IR r₁)) (rs (.IR r₂)) with
                | none => trivial
                | some b =>
                    exact unsigned32_extcond_pair cmp (rs (.IR r₁))
                      (rs (.IR r₂)) rs m hcmp
              · intro r hdata
                exact compare_ints_data _ _ rs m r hdata


private theorem transl_cond_Ccompl_correct {genv : Asm.genv}
    {fn : Asm.Function} {cmp : Comparison} {args : List mreg}
    {k code : Asm.code} {rs : Asm.regset} {m : Mem}
    (htrans : Asmgen.transl_cond (.Ccompl cmp) args k = .ok code) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      (match eval_condition (.Ccompl cmp)
          ((args.map Asm.preg_of).map rs) m with
       | none => True
       | some b =>
          eval_extcond (Asmgen.testcond_for_condition (.Ccompl cmp)) rs' =
              some b ∧
            eval_extcond
                (Asmgen.testcond_for_condition
                  (negate_condition (.Ccompl cmp))) rs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  cases args with
  | nil => simp [Asmgen.transl_cond] at htrans
  | cons a₁ tail =>
      cases tail with
      | nil => simp [Asmgen.transl_cond] at htrans
      | cons a₂ tail =>
          cases tail with
          | cons a₃ tail => simp [Asmgen.transl_cond] at htrans
          | nil =>
              simp only [Asmgen.transl_cond] at htrans
              obtain ⟨r₁, hr₁, htrans⟩ := Res.bind_inversion htrans
              obtain ⟨r₂, hr₂, hcode⟩ := Res.bind_inversion htrans
              simp only [pure, Res.ok.injEq] at hcode
              subst code
              have hp₁ := ireg_of_eq hr₁
              have hp₂ := ireg_of_eq hr₂
              let rs' := Asm.nextinstr
                (Asm.compare_longs (rs (.IR r₁)) (rs (.IR r₂)) rs m)
              refine ⟨rs', ?_, ?_, ?_⟩
              · exact .exec_straight_one rfl (nextinstr_pc _)
              · simp only [List.map_cons, List.map_nil, eval_condition]
                rw [hp₁, hp₂]
                cases hcmp : Val.cmpl_bool cmp (rs (.IR r₁)) (rs (.IR r₂)) with
                | none => trivial
                | some b =>
                    exact signed64_extcond_pair cmp (rs (.IR r₁))
                      (rs (.IR r₂)) rs m hcmp
              · intro r hdata
                exact compare_longs_data _ _ rs m r hdata


private theorem transl_cond_Ccomplu_correct {genv : Asm.genv}
    {fn : Asm.Function} {cmp : Comparison} {args : List mreg}
    {k code : Asm.code} {rs : Asm.regset} {m : Mem}
    (htrans : Asmgen.transl_cond (.Ccomplu cmp) args k = .ok code) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      (match eval_condition (.Ccomplu cmp)
          ((args.map Asm.preg_of).map rs) m with
       | none => True
       | some b =>
          eval_extcond (Asmgen.testcond_for_condition (.Ccomplu cmp)) rs' =
              some b ∧
            eval_extcond
                (Asmgen.testcond_for_condition
                  (negate_condition (.Ccomplu cmp))) rs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  cases args with
  | nil => simp [Asmgen.transl_cond] at htrans
  | cons a₁ tail =>
      cases tail with
      | nil => simp [Asmgen.transl_cond] at htrans
      | cons a₂ tail =>
          cases tail with
          | cons a₃ tail => simp [Asmgen.transl_cond] at htrans
          | nil =>
              simp only [Asmgen.transl_cond] at htrans
              obtain ⟨r₁, hr₁, htrans⟩ := Res.bind_inversion htrans
              obtain ⟨r₂, hr₂, hcode⟩ := Res.bind_inversion htrans
              simp only [pure, Res.ok.injEq] at hcode
              subst code
              have hp₁ := ireg_of_eq hr₁
              have hp₂ := ireg_of_eq hr₂
              let rs' := Asm.nextinstr
                (Asm.compare_longs (rs (.IR r₁)) (rs (.IR r₂)) rs m)
              refine ⟨rs', ?_, ?_, ?_⟩
              · exact .exec_straight_one rfl (nextinstr_pc _)
              · simp only [List.map_cons, List.map_nil, eval_condition]
                rw [hp₁, hp₂]
                cases hcmp : Val.cmplu_bool (Mem.valid_pointer m) cmp (rs (.IR r₁)) (rs (.IR r₂)) with
                | none => trivial
                | some b =>
                    exact unsigned64_extcond_pair cmp (rs (.IR r₁))
                      (rs (.IR r₂)) rs m hcmp
              · intro r hdata
                exact compare_longs_data _ _ rs m r hdata



private theorem transl_cond_Ccompuimm_correct {genv : Asm.genv}
    {fn : Asm.Function} {cmp : Comparison} {n : Int32} {args : List mreg}
    {k code : Asm.code} {rs : Asm.regset} {m : Mem}
    (htrans : Asmgen.transl_cond (.Ccompuimm cmp n) args k = .ok code) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      (match eval_condition (.Ccompuimm cmp n)
          ((args.map Asm.preg_of).map rs) m with
       | none => True
       | some b =>
          eval_extcond (Asmgen.testcond_for_condition (.Ccompuimm cmp n)) rs' =
              some b ∧
            eval_extcond
                (Asmgen.testcond_for_condition
                  (negate_condition (.Ccompuimm cmp n))) rs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  cases args with
  | nil => simp [Asmgen.transl_cond] at htrans
  | cons a tail =>
      cases tail with
      | cons a₂ tail => simp [Asmgen.transl_cond] at htrans
      | nil =>
          simp only [Asmgen.transl_cond] at htrans
          obtain ⟨r₁, hr₁, hcode⟩ := Res.bind_inversion htrans
          simp only [pure, Res.ok.injEq] at hcode
          subst code
          have hp₁ := ireg_of_eq hr₁
          let rs' := Asm.nextinstr
            (Asm.compare_ints (rs (.IR r₁)) (.Vint n) rs m)
          refine ⟨rs', ?_, ?_, ?_⟩
          · exact .exec_straight_one rfl (nextinstr_pc _)
          · simp only [List.map_cons, List.map_nil, eval_condition]
            rw [hp₁]
            cases hcmp : Val.cmpu_bool (Mem.valid_pointer m) cmp
                (rs (.IR r₁)) (.Vint n) with
            | none => trivial
            | some b =>
                simpa [Asmgen.testcond_for_condition, negate_condition] using
                  (unsigned32_extcond_pair cmp (rs (.IR r₁)) (.Vint n)
                    rs m hcmp)
          · intro r hdata
            exact compare_ints_data _ _ rs m r hdata

private theorem transl_cond_Ccompluimm_correct {genv : Asm.genv}
    {fn : Asm.Function} {cmp : Comparison} {n : Int64} {args : List mreg}
    {k code : Asm.code} {rs : Asm.regset} {m : Mem}
    (htrans : Asmgen.transl_cond (.Ccompluimm cmp n) args k = .ok code) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      (match eval_condition (.Ccompluimm cmp n)
          ((args.map Asm.preg_of).map rs) m with
       | none => True
       | some b =>
          eval_extcond (Asmgen.testcond_for_condition (.Ccompluimm cmp n)) rs' =
              some b ∧
            eval_extcond
                (Asmgen.testcond_for_condition
                  (negate_condition (.Ccompluimm cmp n))) rs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  cases args with
  | nil => simp [Asmgen.transl_cond] at htrans
  | cons a tail =>
      cases tail with
      | cons a₂ tail => simp [Asmgen.transl_cond] at htrans
      | nil =>
          simp only [Asmgen.transl_cond] at htrans
          obtain ⟨r₁, hr₁, hcode⟩ := Res.bind_inversion htrans
          simp only [pure, Res.ok.injEq] at hcode
          subst code
          have hp₁ := ireg_of_eq hr₁
          let rs' := Asm.nextinstr
            (Asm.compare_longs (rs (.IR r₁)) (.Vlong n) rs m)
          refine ⟨rs', ?_, ?_, ?_⟩
          · exact .exec_straight_one rfl (nextinstr_pc _)
          · simp only [List.map_cons, List.map_nil, eval_condition]
            rw [hp₁]
            cases hcmp : Val.cmplu_bool (Mem.valid_pointer m) cmp
                (rs (.IR r₁)) (.Vlong n) with
            | none => trivial
            | some b =>
                simpa [Asmgen.testcond_for_condition, negate_condition] using
                  (unsigned64_extcond_pair cmp (rs (.IR r₁)) (.Vlong n)
                    rs m hcmp)
          · intro r hdata
            exact compare_longs_data _ _ rs m r hdata


private theorem transl_cond_Ccompimm_correct {genv : Asm.genv}
    {fn : Asm.Function} {cmp : Comparison} {n : Int32} {args : List mreg}
    {k code : Asm.code} {rs : Asm.regset} {m : Mem}
    (htrans : Asmgen.transl_cond (.Ccompimm cmp n) args k = .ok code) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      (match eval_condition (.Ccompimm cmp n)
          ((args.map Asm.preg_of).map rs) m with
       | none => True
       | some b =>
          eval_extcond (Asmgen.testcond_for_condition (.Ccompimm cmp n)) rs' =
              some b ∧
            eval_extcond
                (Asmgen.testcond_for_condition
                  (negate_condition (.Ccompimm cmp n))) rs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  cases args with
  | nil => simp [Asmgen.transl_cond] at htrans
  | cons a tail =>
      cases tail with
      | cons a₂ tail => simp [Asmgen.transl_cond] at htrans
      | nil =>
          simp only [Asmgen.transl_cond] at htrans
          obtain ⟨r₁, hr₁, hcode⟩ := Res.bind_inversion htrans
          have hp₁ := ireg_of_eq hr₁
          by_cases hn : n = I32.zero
          · simp [hn] at hcode
            subst code
            let rs' := Asm.nextinstr
              (Asm.compare_ints
                (Val.and (rs (.IR r₁)) (rs (.IR r₁))) Vzero rs m)
            refine ⟨rs', ?_, ?_, ?_⟩
            · exact .exec_straight_one rfl (nextinstr_pc _)
            · simp only [List.map_cons, List.map_nil, eval_condition]
              rw [hp₁, hn]
              cases hv : rs (.IR r₁) with
              | Vint i =>
                  simpa [rs', hv, Val.and, Val.cmp_bool, Vzero, I32.and_idem,
                    Asmgen.testcond_for_condition, negate_condition] using
                    (signed32_extcond_pair cmp (.Vint i) (.Vint I32.zero)
                      rs m (b := I32.cmp cmp i I32.zero) rfl)
              | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ => trivial
            · intro r hdata
              exact compare_ints_data _ _ rs m r hdata
          · simp [hn] at hcode
            subst code
            let rs' := Asm.nextinstr
              (Asm.compare_ints (rs (.IR r₁)) (.Vint n) rs m)
            refine ⟨rs', ?_, ?_, ?_⟩
            · exact .exec_straight_one rfl (nextinstr_pc _)
            · simp only [List.map_cons, List.map_nil, eval_condition]
              rw [hp₁]
              cases hcmp : Val.cmp_bool cmp (rs (.IR r₁)) (.Vint n) with
              | none => trivial
              | some b =>
                  simpa [Asmgen.testcond_for_condition, negate_condition] using
                    (signed32_extcond_pair cmp (rs (.IR r₁)) (.Vint n)
                      rs m hcmp)
            · intro r hdata
              exact compare_ints_data _ _ rs m r hdata


private theorem transl_cond_Ccomplimm_correct {genv : Asm.genv}
    {fn : Asm.Function} {cmp : Comparison} {n : Int64} {args : List mreg}
    {k code : Asm.code} {rs : Asm.regset} {m : Mem}
    (htrans : Asmgen.transl_cond (.Ccomplimm cmp n) args k = .ok code) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      (match eval_condition (.Ccomplimm cmp n)
          ((args.map Asm.preg_of).map rs) m with
       | none => True
       | some b =>
          eval_extcond (Asmgen.testcond_for_condition (.Ccomplimm cmp n)) rs' =
              some b ∧
            eval_extcond
                (Asmgen.testcond_for_condition
                  (negate_condition (.Ccomplimm cmp n))) rs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  cases args with
  | nil => simp [Asmgen.transl_cond] at htrans
  | cons a tail =>
      cases tail with
      | cons a₂ tail => simp [Asmgen.transl_cond] at htrans
      | nil =>
          simp only [Asmgen.transl_cond] at htrans
          obtain ⟨r₁, hr₁, hcode⟩ := Res.bind_inversion htrans
          have hp₁ := ireg_of_eq hr₁
          by_cases hn : n = I64.zero
          · simp [hn] at hcode
            subst code
            let rs' := Asm.nextinstr
              (Asm.compare_longs
                (Val.andl (rs (.IR r₁)) (rs (.IR r₁))) (.Vlong I64.zero) rs m)
            refine ⟨rs', ?_, ?_, ?_⟩
            · exact .exec_straight_one rfl (nextinstr_pc _)
            · simp only [List.map_cons, List.map_nil, eval_condition]
              rw [hp₁, hn]
              cases hv : rs (.IR r₁) with
              | Vlong i =>
                  simpa [rs', hv, Val.andl, Val.cmpl_bool, I64.and, BitVec.and_self,
                    Asmgen.testcond_for_condition, negate_condition] using
                    (signed64_extcond_pair cmp (.Vlong i) (.Vlong I64.zero)
                      rs m (b := I64.cmp cmp i I64.zero) rfl)
              | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ => trivial
            · intro r hdata
              exact compare_longs_data _ _ rs m r hdata
          · simp [hn] at hcode
            subst code
            let rs' := Asm.nextinstr
              (Asm.compare_longs (rs (.IR r₁)) (.Vlong n) rs m)
            refine ⟨rs', ?_, ?_, ?_⟩
            · exact .exec_straight_one rfl (nextinstr_pc _)
            · simp only [List.map_cons, List.map_nil, eval_condition]
              rw [hp₁]
              cases hcmp : Val.cmpl_bool cmp (rs (.IR r₁)) (.Vlong n) with
              | none => trivial
              | some b =>
                  simpa [Asmgen.testcond_for_condition, negate_condition] using
                    (signed64_extcond_pair cmp (rs (.IR r₁)) (.Vlong n)
                      rs m hcmp)
            · intro r hdata
              exact compare_longs_data _ _ rs m r hdata


private theorem transl_cond_Ccompf_correct {genv : Asm.genv}
    {fn : Asm.Function} {cmp : Comparison} {args : List mreg}
    {k code : Asm.code} {rs : Asm.regset} {m : Mem}
    (htrans : Asmgen.transl_cond (.Ccompf cmp) args k = .ok code) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      (match eval_condition (.Ccompf cmp)
          ((args.map Asm.preg_of).map rs) m with
       | none => True
       | some b =>
          eval_extcond (Asmgen.testcond_for_condition (.Ccompf cmp)) rs' =
              some b ∧
            eval_extcond
                (Asmgen.testcond_for_condition
                  (negate_condition (.Ccompf cmp))) rs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  cases args with
  | nil => simp [Asmgen.transl_cond] at htrans
  | cons a₁ tail =>
      cases tail with
      | nil => simp [Asmgen.transl_cond] at htrans
      | cons a₂ tail =>
          cases tail with
          | cons a₃ tail => simp [Asmgen.transl_cond] at htrans
          | nil =>
              simp only [Asmgen.transl_cond] at htrans
              obtain ⟨r₁, hr₁, htrans⟩ := Res.bind_inversion htrans
              obtain ⟨r₂, hr₂, hcode⟩ := Res.bind_inversion htrans
              simp only [pure, Res.ok.injEq] at hcode
              subst code
              have hp₁ := freg_of_eq hr₁
              have hp₂ := freg_of_eq hr₂
              let rs' := Asm.nextinstr
                (Asm.compare_floats
                  (swap_floats cmp (rs (.FR r₁)) (rs (.FR r₂)))
                  (swap_floats cmp (rs (.FR r₂)) (rs (.FR r₁))) rs)
              refine ⟨rs', ?_, ?_, ?_⟩
              · cases cmp <;> exact .exec_straight_one rfl
                  (compare_floats_pc _ _ rs)
              · simp only [List.map_cons, List.map_nil, eval_condition]
                rw [hp₁, hp₂]
                cases hv₁ : rs (.FR r₁) <;>
                  cases hv₂ : rs (.FR r₂) <;> try trivial
                case Vfloat.Vfloat x y =>
                  constructor
                  · simpa [rs', hv₁, hv₂, swap_floats_commut] using
                      (eval_extcond_float cmp x y rs)
                  · simpa [rs', hv₁, hv₂, negate_condition,
                      swap_floats_commut] using
                      (eval_extcond_neg_float cmp x y rs)
              · intro r hdata
                exact compare_floats_data _ _ rs r hdata


private theorem transl_cond_Cnotcompf_correct {genv : Asm.genv}
    {fn : Asm.Function} {cmp : Comparison} {args : List mreg}
    {k code : Asm.code} {rs : Asm.regset} {m : Mem}
    (htrans : Asmgen.transl_cond (.Cnotcompf cmp) args k = .ok code) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      (match eval_condition (.Cnotcompf cmp)
          ((args.map Asm.preg_of).map rs) m with
       | none => True
       | some b =>
          eval_extcond (Asmgen.testcond_for_condition (.Cnotcompf cmp)) rs' =
              some b ∧
            eval_extcond
                (Asmgen.testcond_for_condition
                  (negate_condition (.Cnotcompf cmp))) rs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  cases args with
  | nil => simp [Asmgen.transl_cond] at htrans
  | cons a₁ tail =>
      cases tail with
      | nil => simp [Asmgen.transl_cond] at htrans
      | cons a₂ tail =>
          cases tail with
          | cons a₃ tail => simp [Asmgen.transl_cond] at htrans
          | nil =>
              simp only [Asmgen.transl_cond] at htrans
              obtain ⟨r₁, hr₁, htrans⟩ := Res.bind_inversion htrans
              obtain ⟨r₂, hr₂, hcode⟩ := Res.bind_inversion htrans
              simp only [pure, Res.ok.injEq] at hcode
              subst code
              have hp₁ := freg_of_eq hr₁
              have hp₂ := freg_of_eq hr₂
              let rs' := Asm.nextinstr
                (Asm.compare_floats
                  (swap_floats cmp (rs (.FR r₁)) (rs (.FR r₂)))
                  (swap_floats cmp (rs (.FR r₂)) (rs (.FR r₁))) rs)
              refine ⟨rs', ?_, ?_, ?_⟩
              · cases cmp <;> exact .exec_straight_one rfl
                  (compare_floats_pc _ _ rs)
              · simp only [List.map_cons, List.map_nil, eval_condition]
                rw [hp₁, hp₂]
                cases hv₁ : rs (.FR r₁) <;>
                  cases hv₂ : rs (.FR r₂) <;> try trivial
                case Vfloat.Vfloat x y =>
                  constructor
                  · simpa [rs', hv₁, hv₂, swap_floats_commut] using
                      (eval_extcond_neg_float cmp x y rs)
                  · simpa [rs', hv₁, hv₂, negate_condition,
                      swap_floats_commut] using
                      (eval_extcond_float cmp x y rs)
              · intro r hdata
                exact compare_floats_data _ _ rs r hdata


private theorem transl_cond_Ccompfs_correct {genv : Asm.genv}
    {fn : Asm.Function} {cmp : Comparison} {args : List mreg}
    {k code : Asm.code} {rs : Asm.regset} {m : Mem}
    (htrans : Asmgen.transl_cond (.Ccompfs cmp) args k = .ok code) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      (match eval_condition (.Ccompfs cmp)
          ((args.map Asm.preg_of).map rs) m with
       | none => True
       | some b =>
          eval_extcond (Asmgen.testcond_for_condition (.Ccompfs cmp)) rs' =
              some b ∧
            eval_extcond
                (Asmgen.testcond_for_condition
                  (negate_condition (.Ccompfs cmp))) rs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  cases args with
  | nil => simp [Asmgen.transl_cond] at htrans
  | cons a₁ tail =>
      cases tail with
      | nil => simp [Asmgen.transl_cond] at htrans
      | cons a₂ tail =>
          cases tail with
          | cons a₃ tail => simp [Asmgen.transl_cond] at htrans
          | nil =>
              simp only [Asmgen.transl_cond] at htrans
              obtain ⟨r₁, hr₁, htrans⟩ := Res.bind_inversion htrans
              obtain ⟨r₂, hr₂, hcode⟩ := Res.bind_inversion htrans
              simp only [pure, Res.ok.injEq] at hcode
              subst code
              have hp₁ := freg_of_eq hr₁
              have hp₂ := freg_of_eq hr₂
              let rs' := Asm.nextinstr
                (Asm.compare_floats32
                  (swap_floats cmp (rs (.FR r₁)) (rs (.FR r₂)))
                  (swap_floats cmp (rs (.FR r₂)) (rs (.FR r₁))) rs)
              refine ⟨rs', ?_, ?_, ?_⟩
              · cases cmp <;> exact .exec_straight_one rfl
                  (compare_floats32_pc _ _ rs)
              · simp only [List.map_cons, List.map_nil, eval_condition]
                rw [hp₁, hp₂]
                cases hv₁ : rs (.FR r₁) <;>
                  cases hv₂ : rs (.FR r₂) <;> try trivial
                case Vsingle.Vsingle x y =>
                  constructor
                  · simpa [rs', hv₁, hv₂, swap_floats_commut] using
                      (eval_extcond_float32 cmp x y rs)
                  · simpa [rs', hv₁, hv₂, negate_condition,
                      swap_floats_commut] using
                      (eval_extcond_neg_float32 cmp x y rs)
              · intro r hdata
                exact compare_floats32_data _ _ rs r hdata


private theorem transl_cond_Cnotcompfs_correct {genv : Asm.genv}
    {fn : Asm.Function} {cmp : Comparison} {args : List mreg}
    {k code : Asm.code} {rs : Asm.regset} {m : Mem}
    (htrans : Asmgen.transl_cond (.Cnotcompfs cmp) args k = .ok code) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      (match eval_condition (.Cnotcompfs cmp)
          ((args.map Asm.preg_of).map rs) m with
       | none => True
       | some b =>
          eval_extcond (Asmgen.testcond_for_condition (.Cnotcompfs cmp)) rs' =
              some b ∧
            eval_extcond
                (Asmgen.testcond_for_condition
                  (negate_condition (.Cnotcompfs cmp))) rs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  cases args with
  | nil => simp [Asmgen.transl_cond] at htrans
  | cons a₁ tail =>
      cases tail with
      | nil => simp [Asmgen.transl_cond] at htrans
      | cons a₂ tail =>
          cases tail with
          | cons a₃ tail => simp [Asmgen.transl_cond] at htrans
          | nil =>
              simp only [Asmgen.transl_cond] at htrans
              obtain ⟨r₁, hr₁, htrans⟩ := Res.bind_inversion htrans
              obtain ⟨r₂, hr₂, hcode⟩ := Res.bind_inversion htrans
              simp only [pure, Res.ok.injEq] at hcode
              subst code
              have hp₁ := freg_of_eq hr₁
              have hp₂ := freg_of_eq hr₂
              let rs' := Asm.nextinstr
                (Asm.compare_floats32
                  (swap_floats cmp (rs (.FR r₁)) (rs (.FR r₂)))
                  (swap_floats cmp (rs (.FR r₂)) (rs (.FR r₁))) rs)
              refine ⟨rs', ?_, ?_, ?_⟩
              · cases cmp <;> exact .exec_straight_one rfl
                  (compare_floats32_pc _ _ rs)
              · simp only [List.map_cons, List.map_nil, eval_condition]
                rw [hp₁, hp₂]
                cases hv₁ : rs (.FR r₁) <;>
                  cases hv₂ : rs (.FR r₂) <;> try trivial
                case Vsingle.Vsingle x y =>
                  constructor
                  · simpa [rs', hv₁, hv₂, swap_floats_commut] using
                      (eval_extcond_neg_float32 cmp x y rs)
                  · simpa [rs', hv₁, hv₂, negate_condition,
                      swap_floats_commut] using
                      (eval_extcond_float32 cmp x y rs)
              · intro r hdata
                exact compare_floats32_data _ _ rs r hdata


private theorem transl_cond_Cmaskzero_correct {genv : Asm.genv}
    {fn : Asm.Function} {n : Int32} {args : List mreg}
    {k code : Asm.code} {rs : Asm.regset} {m : Mem}
    (htrans : Asmgen.transl_cond (.Cmaskzero n) args k = .ok code) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      (match eval_condition (.Cmaskzero n)
          ((args.map Asm.preg_of).map rs) m with
       | none => True
       | some b =>
          eval_extcond (Asmgen.testcond_for_condition (.Cmaskzero n)) rs' =
              some b ∧
            eval_extcond
                (Asmgen.testcond_for_condition
                  (negate_condition (.Cmaskzero n))) rs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  cases args with
  | nil => simp [Asmgen.transl_cond] at htrans
  | cons a tail =>
      cases tail with
      | cons a₂ tail => simp [Asmgen.transl_cond] at htrans
      | nil =>
          simp only [Asmgen.transl_cond] at htrans
          obtain ⟨r₁, hr₁, hcode⟩ := Res.bind_inversion htrans
          simp only [pure, Res.ok.injEq] at hcode
          subst code
          have hp₁ := ireg_of_eq hr₁
          let rs' := Asm.nextinstr
            (Asm.compare_ints (Val.and (rs (.IR r₁)) (.Vint n)) Vzero rs m)
          refine ⟨rs', ?_, ?_, ?_⟩
          · exact .exec_straight_one rfl (nextinstr_pc _)
          · simp only [List.map_cons, List.map_nil, eval_condition]
            rw [hp₁]
            cases hv : rs (.IR r₁) with
            | Vint i =>
                simpa [rs', hv, Val.and, Val.maskzero_bool,
                  Asmgen.testcond_for_condition, negate_condition, Vzero,
                  Asmgen.testcond_for_unsigned_comparison,
                  negateComparison, Val.cmpu_bool, I32.cmpu] using
                  (unsigned32_extcond_pair .Ceq
                    (.Vint (I32.and i n)) Vzero rs m rfl)
            | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ => trivial
          · intro r hdata
            exact compare_ints_data _ _ rs m r hdata


private theorem transl_cond_Cmasknotzero_correct {genv : Asm.genv}
    {fn : Asm.Function} {n : Int32} {args : List mreg}
    {k code : Asm.code} {rs : Asm.regset} {m : Mem}
    (htrans : Asmgen.transl_cond (.Cmasknotzero n) args k = .ok code) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      (match eval_condition (.Cmasknotzero n)
          ((args.map Asm.preg_of).map rs) m with
       | none => True
       | some b =>
          eval_extcond (Asmgen.testcond_for_condition (.Cmasknotzero n)) rs' =
              some b ∧
            eval_extcond
                (Asmgen.testcond_for_condition
                  (negate_condition (.Cmasknotzero n))) rs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  cases args with
  | nil => simp [Asmgen.transl_cond] at htrans
  | cons a tail =>
      cases tail with
      | cons a₂ tail => simp [Asmgen.transl_cond] at htrans
      | nil =>
          simp only [Asmgen.transl_cond] at htrans
          obtain ⟨r₁, hr₁, hcode⟩ := Res.bind_inversion htrans
          simp only [pure, Res.ok.injEq] at hcode
          subst code
          have hp₁ := ireg_of_eq hr₁
          let rs' := Asm.nextinstr
            (Asm.compare_ints (Val.and (rs (.IR r₁)) (.Vint n)) Vzero rs m)
          refine ⟨rs', ?_, ?_, ?_⟩
          · exact .exec_straight_one rfl (nextinstr_pc _)
          · simp only [List.map_cons, List.map_nil, eval_condition]
            rw [hp₁]
            cases hv : rs (.IR r₁) with
            | Vint i =>
                have hpair := unsigned32_extcond_pair .Ceq
                  (.Vint (I32.and i n)) Vzero rs m rfl
                constructor
                · simpa [rs', hv, Val.and, Val.maskzero_bool,
                    Asmgen.testcond_for_condition, negate_condition, Vzero,
                    Asmgen.testcond_for_unsigned_comparison,
                    negateComparison, Val.cmpu_bool, I32.cmpu] using hpair.2
                · simpa [rs', hv, Val.and, Val.maskzero_bool,
                    Asmgen.testcond_for_condition, negate_condition, Vzero,
                    Asmgen.testcond_for_unsigned_comparison,
                    negateComparison, Val.cmpu_bool, I32.cmpu] using hpair.1
            | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ => trivial
          · intro r hdata
            exact compare_ints_data _ _ rs m r hdata


/-- `Asmgenproof1.transl_cond_correct`: semantic correctness and
data-register preservation of condition translation. -/
theorem transl_cond_correct {genv : Asm.genv} {fn : Asm.Function}
    {cond : Condition} {args : List mreg} {k code : Asm.code}
    {rs : Asm.regset} {m : Mem}
    (htrans : Asmgen.transl_cond cond args k = .ok code) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      (match eval_condition cond ((args.map Asm.preg_of).map rs) m with
       | none => True
       | some b =>
          eval_extcond (Asmgen.testcond_for_condition cond) rs' = some b ∧
            eval_extcond
                (Asmgen.testcond_for_condition (negate_condition cond)) rs' =
              some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  cases cond with
  | Ccomp cmp => exact transl_cond_Ccomp_correct htrans
  | Ccompu cmp => exact transl_cond_Ccompu_correct htrans
  | Ccompimm cmp n => exact transl_cond_Ccompimm_correct htrans
  | Ccompuimm cmp n => exact transl_cond_Ccompuimm_correct htrans
  | Ccompl cmp => exact transl_cond_Ccompl_correct htrans
  | Ccomplu cmp => exact transl_cond_Ccomplu_correct htrans
  | Ccomplimm cmp n => exact transl_cond_Ccomplimm_correct htrans
  | Ccompluimm cmp n => exact transl_cond_Ccompluimm_correct htrans
  | Ccompf cmp => exact transl_cond_Ccompf_correct htrans
  | Cnotcompf cmp => exact transl_cond_Cnotcompf_correct htrans
  | Ccompfs cmp => exact transl_cond_Ccompfs_correct htrans
  | Cnotcompfs cmp => exact transl_cond_Cnotcompfs_correct htrans
  | Cmaskzero n => exact transl_cond_Cmaskzero_correct htrans
  | Cmasknotzero n => exact transl_cond_Cmasknotzero_correct htrans


theorem eval_testcond_nextinstr (c : Asm.testcond) (rs : Asm.regset) :
    Asm.eval_testcond c (Asm.nextinstr rs) = Asm.eval_testcond c rs := by
  cases c <;>
    simp [Asm.eval_testcond, Asm.nextinstr, Asm.Pregmap.set]

theorem eval_testcond_set_ireg (c : Asm.testcond) (rs : Asm.regset)
    (r : Asm.ireg) (v : Val) :
    Asm.eval_testcond c (Asm.Pregmap.set (.IR r) v rs) =
      Asm.eval_testcond c rs := by
  cases c <;> simp [Asm.eval_testcond, Asm.Pregmap.set]

private theorem nextinstr_set_ireg_pc (rs : Asm.regset) (r : Asm.ireg)
    (v : Val) :
    Asm.nextinstr (Asm.Pregmap.set (.IR r) v rs) .PC =
      Val.offset_ptr (rs .PC) POfs.one := by
  rw [nextinstr_pc]
  simp [Asm.Pregmap.set]

private theorem nextinstr_nf_set_ireg_pc (rs : Asm.regset) (r : Asm.ireg)
    (v : Val) :
    Asm.nextinstr_nf (Asm.Pregmap.set (.IR r) v rs) .PC =
      Val.offset_ptr (rs .PC) POfs.one := by
  unfold Asm.nextinstr_nf
  rw [nextinstr_pc]
  simp [Asm.undef_regs, Asm.Pregmap.set]

private theorem nextinstr_set_ireg_same (rs : Asm.regset) (r : Asm.ireg)
    (v : Val) :
    Asm.nextinstr (Asm.Pregmap.set (.IR r) v rs) (.IR r) = v := by
  rw [nextinstr_inv (by simp)]
  exact Asm.Pregmap.gss _ _ _

private theorem nextinstr_nf_set_ireg_same (rs : Asm.regset) (r : Asm.ireg)
    (v : Val) :
    Asm.nextinstr_nf (Asm.Pregmap.set (.IR r) v rs) (.IR r) = v := by
  rw [nextinstr_nf_inv (by simp)]
  exact Asm.Pregmap.gss _ _ _

private theorem nextinstr_set_ireg_other (rs : Asm.regset) (rd : Asm.ireg)
    (v : Val) (r : Asm.preg) (hdata : Asm.data_preg r = true)
    (hne : r ≠ .IR rd) :
    Asm.nextinstr (Asm.Pregmap.set (.IR rd) v rs) r = rs r := by
  rw [nextinstr_inv1 hdata]
  exact Asm.Pregmap.gso r (.IR rd) v rs hne

private theorem nextinstr_nf_set_ireg_other (rs : Asm.regset)
    (rd : Asm.ireg) (v : Val) (r : Asm.preg)
    (hdata : Asm.data_preg r = true) (hne : r ≠ .IR rd) :
    Asm.nextinstr_nf (Asm.Pregmap.set (.IR rd) v rs) r = rs r := by
  rw [nextinstr_nf_inv1 hdata]
  exact Asm.Pregmap.gso r (.IR rd) v rs hne

private theorem of_optbool_and (x y : Option Bool) :
    Val.of_optbool (do
      let b₁ ← x
      let b₂ ← y
      some (b₁ && b₂)) =
      Val.and (Val.of_optbool x) (Val.of_optbool y) := by
  cases x with
  | none => rfl
  | some b₁ =>
      cases y with
      | none => cases b₁ <;> rfl
      | some b₂ => cases b₁ <;> cases b₂ <;> decide

private theorem of_optbool_or (x y : Option Bool) :
    Val.of_optbool (do
      let b₁ ← x
      let b₂ ← y
      some (b₁ || b₂)) =
      Val.or (Val.of_optbool x) (Val.of_optbool y) := by
  cases x with
  | none => rfl
  | some b₁ =>
      cases y with
      | none => cases b₁ <;> rfl
      | some b₂ => cases b₁ <;> cases b₂ <;> decide

private theorem mk_setcc_base_base_correct {genv : Asm.genv}
    {fn : Asm.Function} (c : Asm.testcond) (rd : Asm.ireg)
    (k : Asm.code) (rs₁ : Asm.regset) (m : Mem) :
    ∃ rs₂,
      exec_straight genv fn (.Psetcc c rd :: k) rs₁ m k rs₂ m ∧
      rs₂ (.IR rd) = Val.of_optbool (eval_extcond (.Cond_base c) rs₁) ∧
      ∀ r, Asm.data_preg r = true →
        r ≠ .IR .RAX ∧ r ≠ .IR .RCX → r ≠ .IR rd → rs₂ r = rs₁ r := by
  let rs₂ := Asm.nextinstr (Asm.Pregmap.set (.IR rd)
    (Val.of_optbool (Asm.eval_testcond c rs₁)) rs₁)
  refine ⟨rs₂, ?_, ?_, ?_⟩
  · exact .exec_straight_one rfl
      (nextinstr_set_ireg_pc rs₁ rd _)
  · simpa [rs₂, eval_extcond] using
      (nextinstr_set_ireg_same rs₁ rd
        (Val.of_optbool (Asm.eval_testcond c rs₁)))
  · intro r hdata _hne hrd
    exact nextinstr_set_ireg_other rs₁ rd _ r hdata hrd

private theorem mk_setcc_and_rax_correct {genv : Asm.genv}
    {fn : Asm.Function} (c₁ c₂ : Asm.testcond)
    (k : Asm.code) (rs₁ : Asm.regset) (m : Mem) :
    ∃ rs₄,
      exec_straight genv fn
          (.Psetcc c₁ .RAX :: .Psetcc c₂ .RCX ::
            .Pandl_rr .RAX .RCX :: k) rs₁ m k rs₄ m ∧
      rs₄ (.IR .RAX) =
        Val.of_optbool (eval_extcond (.Cond_and c₁ c₂) rs₁) ∧
      ∀ r, Asm.data_preg r = true →
        r ≠ .IR .RAX ∧ r ≠ .IR .RCX → r ≠ .IR .RAX →
          rs₄ r = rs₁ r := by
  let rs₂ := Asm.nextinstr (Asm.Pregmap.set (.IR .RAX)
    (Val.of_optbool (Asm.eval_testcond c₁ rs₁)) rs₁)
  let rs₃ := Asm.nextinstr (Asm.Pregmap.set (.IR .RCX)
    (Val.of_optbool (Asm.eval_testcond c₂ rs₂)) rs₂)
  let rs₄ := Asm.nextinstr_nf (Asm.Pregmap.set (.IR .RAX)
    (Val.and (rs₃ (.IR .RAX)) (rs₃ (.IR .RCX))) rs₃)
  refine ⟨rs₄, ?_, ?_, ?_⟩
  · exact exec_straight_three rfl rfl rfl
      (nextinstr_set_ireg_pc rs₁ .RAX _)
      (nextinstr_set_ireg_pc rs₂ .RCX _)
      (nextinstr_nf_set_ireg_pc rs₃ .RAX _)
  · rw [show rs₄ (.IR .RAX) =
        Val.and (rs₃ (.IR .RAX)) (rs₃ (.IR .RCX)) by
      exact nextinstr_nf_set_ireg_same rs₃ .RAX _]
    have hrax : rs₃ (.IR .RAX) =
        Val.of_optbool (Asm.eval_testcond c₁ rs₁) := by
      dsimp [rs₃]
      rw [nextinstr_set_ireg_other rs₂ .RCX _ (.IR .RAX)
        (by simp [Asm.data_preg]) (by simp)]
      dsimp [rs₂]
      exact nextinstr_set_ireg_same rs₁ .RAX _
    have hrcx : rs₃ (.IR .RCX) =
        Val.of_optbool (Asm.eval_testcond c₂ rs₁) := by
      dsimp [rs₃]
      rw [nextinstr_set_ireg_same]
      dsimp [rs₂]
      rw [eval_testcond_nextinstr, eval_testcond_set_ireg]
    rw [hrax, hrcx]
    simpa [eval_extcond] using
      (of_optbool_and (Asm.eval_testcond c₁ rs₁)
        (Asm.eval_testcond c₂ rs₁)).symm
  · intro r hdata hne _
    dsimp [rs₄]
    rw [nextinstr_nf_set_ireg_other rs₃ .RAX _ r hdata hne.1]
    dsimp [rs₃]
    rw [nextinstr_set_ireg_other rs₂ .RCX _ r hdata hne.2]
    dsimp [rs₂]
    exact nextinstr_set_ireg_other rs₁ .RAX _ r hdata hne.1

private theorem mk_setcc_and_other_correct {genv : Asm.genv}
    {fn : Asm.Function} (c₁ c₂ : Asm.testcond) (rd : Asm.ireg)
    (hrd : rd ≠ .RAX) (k : Asm.code) (rs₁ : Asm.regset) (m : Mem) :
    ∃ rs₄,
      exec_straight genv fn
          (.Psetcc c₁ .RAX :: .Psetcc c₂ rd ::
            .Pandl_rr rd .RAX :: k) rs₁ m k rs₄ m ∧
      rs₄ (.IR rd) =
        Val.of_optbool (eval_extcond (.Cond_and c₁ c₂) rs₁) ∧
      ∀ r, Asm.data_preg r = true →
        r ≠ .IR .RAX ∧ r ≠ .IR .RCX → r ≠ .IR rd →
          rs₄ r = rs₁ r := by
  let rs₂ := Asm.nextinstr (Asm.Pregmap.set (.IR .RAX)
    (Val.of_optbool (Asm.eval_testcond c₁ rs₁)) rs₁)
  let rs₃ := Asm.nextinstr (Asm.Pregmap.set (.IR rd)
    (Val.of_optbool (Asm.eval_testcond c₂ rs₂)) rs₂)
  let rs₄ := Asm.nextinstr_nf (Asm.Pregmap.set (.IR rd)
    (Val.and (rs₃ (.IR rd)) (rs₃ (.IR .RAX))) rs₃)
  refine ⟨rs₄, ?_, ?_, ?_⟩
  · exact exec_straight_three rfl rfl rfl
      (nextinstr_set_ireg_pc rs₁ .RAX _)
      (nextinstr_set_ireg_pc rs₂ rd _)
      (nextinstr_nf_set_ireg_pc rs₃ rd _)
  · rw [show rs₄ (.IR rd) =
        Val.and (rs₃ (.IR rd)) (rs₃ (.IR .RAX)) by
      exact nextinstr_nf_set_ireg_same rs₃ rd _]
    have hrdv : rs₃ (.IR rd) =
        Val.of_optbool (Asm.eval_testcond c₂ rs₁) := by
      dsimp [rs₃]
      rw [nextinstr_set_ireg_same]
      dsimp [rs₂]
      rw [eval_testcond_nextinstr, eval_testcond_set_ireg]
    have hraxne : (.IR .RAX : Asm.preg) ≠ .IR rd := by
      intro h
      cases h
      exact hrd rfl
    have hraxv : rs₃ (.IR .RAX) =
        Val.of_optbool (Asm.eval_testcond c₁ rs₁) := by
      dsimp [rs₃]
      rw [nextinstr_set_ireg_other rs₂ rd _ (.IR .RAX)
        (by simp [Asm.data_preg]) hraxne]
      dsimp [rs₂]
      exact nextinstr_set_ireg_same rs₁ .RAX _
    rw [hrdv, hraxv, Val.and_commut]
    simpa [eval_extcond] using
      (of_optbool_and (Asm.eval_testcond c₁ rs₁)
        (Asm.eval_testcond c₂ rs₁)).symm
  · intro r hdata hne hrd'
    dsimp [rs₄]
    rw [nextinstr_nf_set_ireg_other rs₃ rd _ r hdata hrd']
    dsimp [rs₃]
    rw [nextinstr_set_ireg_other rs₂ rd _ r hdata hrd']
    dsimp [rs₂]
    exact nextinstr_set_ireg_other rs₁ .RAX _ r hdata hne.1

private theorem mk_setcc_or_rax_correct {genv : Asm.genv}
    {fn : Asm.Function} (c₁ c₂ : Asm.testcond)
    (k : Asm.code) (rs₁ : Asm.regset) (m : Mem) :
    ∃ rs₄,
      exec_straight genv fn
          (.Psetcc c₁ .RAX :: .Psetcc c₂ .RCX ::
            .Porl_rr .RAX .RCX :: k) rs₁ m k rs₄ m ∧
      rs₄ (.IR .RAX) =
        Val.of_optbool (eval_extcond (.Cond_or c₁ c₂) rs₁) ∧
      ∀ r, Asm.data_preg r = true →
        r ≠ .IR .RAX ∧ r ≠ .IR .RCX → r ≠ .IR .RAX →
          rs₄ r = rs₁ r := by
  let rs₂ := Asm.nextinstr (Asm.Pregmap.set (.IR .RAX)
    (Val.of_optbool (Asm.eval_testcond c₁ rs₁)) rs₁)
  let rs₃ := Asm.nextinstr (Asm.Pregmap.set (.IR .RCX)
    (Val.of_optbool (Asm.eval_testcond c₂ rs₂)) rs₂)
  let rs₄ := Asm.nextinstr_nf (Asm.Pregmap.set (.IR .RAX)
    (Val.or (rs₃ (.IR .RAX)) (rs₃ (.IR .RCX))) rs₃)
  refine ⟨rs₄, ?_, ?_, ?_⟩
  · exact exec_straight_three rfl rfl rfl
      (nextinstr_set_ireg_pc rs₁ .RAX _)
      (nextinstr_set_ireg_pc rs₂ .RCX _)
      (nextinstr_nf_set_ireg_pc rs₃ .RAX _)
  · rw [show rs₄ (.IR .RAX) =
        Val.or (rs₃ (.IR .RAX)) (rs₃ (.IR .RCX)) by
      exact nextinstr_nf_set_ireg_same rs₃ .RAX _]
    have hrax : rs₃ (.IR .RAX) =
        Val.of_optbool (Asm.eval_testcond c₁ rs₁) := by
      dsimp [rs₃]
      rw [nextinstr_set_ireg_other rs₂ .RCX _ (.IR .RAX)
        (by simp [Asm.data_preg]) (by simp)]
      dsimp [rs₂]
      exact nextinstr_set_ireg_same rs₁ .RAX _
    have hrcx : rs₃ (.IR .RCX) =
        Val.of_optbool (Asm.eval_testcond c₂ rs₁) := by
      dsimp [rs₃]
      rw [nextinstr_set_ireg_same]
      dsimp [rs₂]
      rw [eval_testcond_nextinstr, eval_testcond_set_ireg]
    rw [hrax, hrcx]
    simpa [eval_extcond] using
      (of_optbool_or (Asm.eval_testcond c₁ rs₁)
        (Asm.eval_testcond c₂ rs₁)).symm
  · intro r hdata hne _
    dsimp [rs₄]
    rw [nextinstr_nf_set_ireg_other rs₃ .RAX _ r hdata hne.1]
    dsimp [rs₃]
    rw [nextinstr_set_ireg_other rs₂ .RCX _ r hdata hne.2]
    dsimp [rs₂]
    exact nextinstr_set_ireg_other rs₁ .RAX _ r hdata hne.1

private theorem mk_setcc_or_other_correct {genv : Asm.genv}
    {fn : Asm.Function} (c₁ c₂ : Asm.testcond) (rd : Asm.ireg)
    (hrd : rd ≠ .RAX) (k : Asm.code) (rs₁ : Asm.regset) (m : Mem) :
    ∃ rs₄,
      exec_straight genv fn
          (.Psetcc c₁ .RAX :: .Psetcc c₂ rd ::
            .Porl_rr rd .RAX :: k) rs₁ m k rs₄ m ∧
      rs₄ (.IR rd) =
        Val.of_optbool (eval_extcond (.Cond_or c₁ c₂) rs₁) ∧
      ∀ r, Asm.data_preg r = true →
        r ≠ .IR .RAX ∧ r ≠ .IR .RCX → r ≠ .IR rd →
          rs₄ r = rs₁ r := by
  let rs₂ := Asm.nextinstr (Asm.Pregmap.set (.IR .RAX)
    (Val.of_optbool (Asm.eval_testcond c₁ rs₁)) rs₁)
  let rs₃ := Asm.nextinstr (Asm.Pregmap.set (.IR rd)
    (Val.of_optbool (Asm.eval_testcond c₂ rs₂)) rs₂)
  let rs₄ := Asm.nextinstr_nf (Asm.Pregmap.set (.IR rd)
    (Val.or (rs₃ (.IR rd)) (rs₃ (.IR .RAX))) rs₃)
  refine ⟨rs₄, ?_, ?_, ?_⟩
  · exact exec_straight_three rfl rfl rfl
      (nextinstr_set_ireg_pc rs₁ .RAX _)
      (nextinstr_set_ireg_pc rs₂ rd _)
      (nextinstr_nf_set_ireg_pc rs₃ rd _)
  · rw [show rs₄ (.IR rd) =
        Val.or (rs₃ (.IR rd)) (rs₃ (.IR .RAX)) by
      exact nextinstr_nf_set_ireg_same rs₃ rd _]
    have hrdv : rs₃ (.IR rd) =
        Val.of_optbool (Asm.eval_testcond c₂ rs₁) := by
      dsimp [rs₃]
      rw [nextinstr_set_ireg_same]
      dsimp [rs₂]
      rw [eval_testcond_nextinstr, eval_testcond_set_ireg]
    have hraxne : (.IR .RAX : Asm.preg) ≠ .IR rd := by
      intro h
      cases h
      exact hrd rfl
    have hraxv : rs₃ (.IR .RAX) =
        Val.of_optbool (Asm.eval_testcond c₁ rs₁) := by
      dsimp [rs₃]
      rw [nextinstr_set_ireg_other rs₂ rd _ (.IR .RAX)
        (by simp [Asm.data_preg]) hraxne]
      dsimp [rs₂]
      exact nextinstr_set_ireg_same rs₁ .RAX _
    rw [hrdv, hraxv, Val.or_commut]
    simpa [eval_extcond] using
      (of_optbool_or (Asm.eval_testcond c₁ rs₁)
        (Asm.eval_testcond c₂ rs₁)).symm
  · intro r hdata hne hrd'
    dsimp [rs₄]
    rw [nextinstr_nf_set_ireg_other rs₃ rd _ r hdata hrd']
    dsimp [rs₃]
    rw [nextinstr_set_ireg_other rs₂ rd _ r hdata hrd']
    dsimp [rs₂]
    exact nextinstr_set_ireg_other rs₁ .RAX _ r hdata hne.1

/-- `Asmgenproof1.mk_setcc_base_correct`. -/
theorem mk_setcc_base_correct {genv : Asm.genv} {fn : Asm.Function}
    (cond : Asmgen.extcond) (rd : Asm.ireg) (k : Asm.code)
    (rs₁ : Asm.regset) (m : Mem) :
    ∃ rs₂,
      exec_straight genv fn (Asmgen.mk_setcc_base cond rd k) rs₁ m k rs₂ m ∧
      rs₂ (.IR rd) = Val.of_optbool (eval_extcond cond rs₁) ∧
      ∀ r, Asm.data_preg r = true →
        r ≠ .IR .RAX ∧ r ≠ .IR .RCX → r ≠ .IR rd →
          rs₂ r = rs₁ r := by
  cases cond with
  | Cond_base c =>
      simpa [Asmgen.mk_setcc_base] using
        (mk_setcc_base_base_correct (genv := genv) (fn := fn)
          c rd k rs₁ m)
  | Cond_and c₁ c₂ =>
      by_cases hrd : rd = .RAX
      · subst rd
        simpa [Asmgen.mk_setcc_base] using
          (mk_setcc_and_rax_correct (genv := genv) (fn := fn)
            c₁ c₂ k rs₁ m)
      · simpa [Asmgen.mk_setcc_base, hrd] using
          (mk_setcc_and_other_correct (genv := genv) (fn := fn)
            c₁ c₂ rd hrd k rs₁ m)
  | Cond_or c₁ c₂ =>
      by_cases hrd : rd = .RAX
      · subst rd
        simpa [Asmgen.mk_setcc_base] using
          (mk_setcc_or_rax_correct (genv := genv) (fn := fn)
            c₁ c₂ k rs₁ m)
      · simpa [Asmgen.mk_setcc_base, hrd] using
          (mk_setcc_or_other_correct (genv := genv) (fn := fn)
            c₁ c₂ rd hrd k rs₁ m)

/-- `Asmgenproof1.mk_setcc_correct`.  On the selected x86-64 target,
`mk_setcc` is exactly its base implementation. -/
theorem mk_setcc_correct {genv : Asm.genv} {fn : Asm.Function}
    (cond : Asmgen.extcond) (rd : Asm.ireg) (k : Asm.code)
    (rs₁ : Asm.regset) (m : Mem) :
    ∃ rs₂,
      exec_straight genv fn (Asmgen.mk_setcc cond rd k) rs₁ m k rs₂ m ∧
      rs₂ (.IR rd) = Val.of_optbool (eval_extcond cond rs₁) ∧
      ∀ r, Asm.data_preg r = true →
        r ≠ .IR .RAX ∧ r ≠ .IR .RCX → r ≠ .IR rd →
          rs₂ r = rs₁ r := by
  simpa [Asmgen.mk_setcc, Archi.ptr64] using
    (mk_setcc_base_correct (genv := genv) (fn := fn)
      cond rd k rs₁ m)

private theorem mk_sel_base_correct {genv : Asm.genv} {fn : Asm.Function}
    (tc : Asm.testcond) (ty : Typ) (rd r₂ : Asm.ireg) (k : Asm.code)
    (ob : Option Bool) (rs : Asm.regset) (m : Mem)
    (hcond : match ob with
      | some b =>
          eval_extcond (.Cond_base tc) rs = some b ∧
            eval_extcond (negate_extcond (.Cond_base tc)) rs = some (!b)
      | none => True) :
    ∃ rs',
      exec_straight genv fn
          (.Pcmov (Asmgen.negate_testcond tc) rd r₂ :: k) rs m k rs' m ∧
      Val.lessdef (Val.select ob (rs (.IR rd)) (rs (.IR r₂)) ty)
        (rs' (.IR rd)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ .IR rd → rs' r = rs r := by
  let v := match Asm.eval_testcond (Asmgen.negate_testcond tc) rs with
    | some b => if b then rs (.IR r₂) else rs (.IR rd)
    | none => .Vundef
  let rs' := Asm.nextinstr (Asm.Pregmap.set (.IR rd) v rs)
  refine ⟨rs', ?_, ?_, ?_⟩
  · exact .exec_straight_one rfl (nextinstr_set_ireg_pc rs rd v)
  · rw [show rs' (.IR rd) = v by
      exact nextinstr_set_ireg_same rs rd v]
    cases ob with
    | none => exact .lessdef_undef _
    | some b =>
        rcases hcond with ⟨_hpos, hneg⟩
        simp only [negate_extcond, eval_extcond] at hneg
        cases b <;> simp [v, hneg, Val.select] <;>
          exact Val.lessdef_normalize _ ty
  · intro r hdata hne
    exact nextinstr_set_ireg_other rs rd v r hdata hne

private theorem mk_sel_and_correct {genv : Asm.genv} {fn : Asm.Function}
    (tc₁ tc₂ : Asm.testcond) (ty : Typ) (rd r₂ : Asm.ireg)
    (hrd : rd ≠ r₂) (k : Asm.code) (ob : Option Bool)
    (rs : Asm.regset) (m : Mem)
    (hcond : match ob with
      | some b =>
          eval_extcond (.Cond_and tc₁ tc₂) rs = some b ∧
            eval_extcond (negate_extcond (.Cond_and tc₁ tc₂)) rs =
              some (!b)
      | none => True) :
    ∃ rs',
      exec_straight genv fn
          (.Pcmov (Asmgen.negate_testcond tc₁) rd r₂ ::
            .Pcmov (Asmgen.negate_testcond tc₂) rd r₂ :: k)
          rs m k rs' m ∧
      Val.lessdef (Val.select ob (rs (.IR rd)) (rs (.IR r₂)) ty)
        (rs' (.IR rd)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ .IR rd → rs' r = rs r := by
  let v₁ := match Asm.eval_testcond (Asmgen.negate_testcond tc₁) rs with
    | some b => if b then rs (.IR r₂) else rs (.IR rd)
    | none => .Vundef
  let rs₂ := Asm.nextinstr (Asm.Pregmap.set (.IR rd) v₁ rs)
  let v₂ := match Asm.eval_testcond (Asmgen.negate_testcond tc₂) rs₂ with
    | some b => if b then rs₂ (.IR r₂) else rs₂ (.IR rd)
    | none => .Vundef
  let rs₃ := Asm.nextinstr (Asm.Pregmap.set (.IR rd) v₂ rs₂)
  refine ⟨rs₃, ?_, ?_, ?_⟩
  · exact exec_straight_two rfl rfl
      (nextinstr_set_ireg_pc rs rd v₁)
      (nextinstr_set_ireg_pc rs₂ rd v₂)
  · rw [show rs₃ (.IR rd) = v₂ by
      exact nextinstr_set_ireg_same rs₂ rd v₂]
    cases ob with
    | none => exact .lessdef_undef _
    | some b =>
        rcases hcond with ⟨_hpos, hneg⟩
        have heval₂ :
            Asm.eval_testcond (Asmgen.negate_testcond tc₂) rs₂ =
              Asm.eval_testcond (Asmgen.negate_testcond tc₂) rs := by
          dsimp [rs₂]
          rw [eval_testcond_nextinstr, eval_testcond_set_ireg]
        have hrdv : rs₂ (.IR rd) = v₁ := by
          dsimp [rs₂]
          exact nextinstr_set_ireg_same rs rd v₁
        have hne₂ : (.IR r₂ : Asm.preg) ≠ .IR rd := by
          intro h
          cases h
          exact hrd rfl
        have hr₂v : rs₂ (.IR r₂) = rs (.IR r₂) := by
          dsimp [rs₂]
          exact nextinstr_set_ireg_other rs rd v₁ (.IR r₂)
            (by simp [Asm.data_preg]) hne₂
        cases he₁ : Asm.eval_testcond (Asmgen.negate_testcond tc₁) rs with
        | none =>
            simp [negate_extcond, eval_extcond, he₁] at hneg
        | some b₁ =>
            cases he₂ : Asm.eval_testcond (Asmgen.negate_testcond tc₂) rs with
            | none =>
                simp [negate_extcond, eval_extcond, he₁, he₂] at hneg
            | some b₂ =>
                simp only [negate_extcond, eval_extcond, he₁, he₂] at hneg
                change (some (b₁ || b₂) : Option Bool) = some (!b) at hneg
                have hbool : (b₁ || b₂) = (!b) := by
                  exact Option.some.inj hneg
                rw [show v₂ =
                    if b₂ then rs (.IR r₂)
                    else if b₁ then rs (.IR r₂) else rs (.IR rd) by
                  simp [v₂, heval₂, he₂, hrdv, hr₂v, v₁, he₁]]
                cases b <;> cases b₁ <;> cases b₂ <;> simp_all [Val.select] <;>
                  exact Val.lessdef_normalize _ ty
  · intro r hdata hne
    dsimp [rs₃]
    rw [nextinstr_set_ireg_other rs₂ rd v₂ r hdata hne]
    dsimp [rs₂]
    exact nextinstr_set_ireg_other rs rd v₁ r hdata hne

/-- `Asmgenproof1.mk_sel_correct`. -/
theorem mk_sel_correct {genv : Asm.genv} {fn : Asm.Function}
    (xc : Asmgen.extcond) (ty : Typ) (rd r₂ : Asm.ireg)
    (k code : Asm.code) (ob : Option Bool) (rs : Asm.regset) (m : Mem)
    (hmk : Asmgen.mk_sel xc rd r₂ k = .ok code) (hrd : rd ≠ r₂)
    (hcond : match ob with
      | some b =>
          eval_extcond xc rs = some b ∧
            eval_extcond (negate_extcond xc) rs = some (!b)
      | none => True) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      Val.lessdef (Val.select ob (rs (.IR rd)) (rs (.IR r₂)) ty)
        (rs' (.IR rd)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ .IR rd → rs' r = rs r := by
  cases xc with
  | Cond_base tc =>
      simp only [Asmgen.mk_sel, Res.ok.injEq] at hmk
      subst code
      exact mk_sel_base_correct tc ty rd r₂ k ob rs m hcond
  | Cond_and tc₁ tc₂ =>
      simp only [Asmgen.mk_sel, Res.ok.injEq] at hmk
      subst code
      exact mk_sel_and_correct tc₁ tc₂ ty rd r₂ hrd k ob rs m hcond
  | Cond_or tc₁ tc₂ =>
      simp [Asmgen.mk_sel] at hmk

/-- `Asmgenproof1.transl_sel_correct`. -/
theorem transl_sel_correct {genv : Asm.genv} {fn : Asm.Function}
    (ty : Typ) (cond : Condition) (args : List mreg)
    (rd r₂ : Asm.ireg) (k code : Asm.code) (rs : Asm.regset) (m : Mem)
    (htrans : Asmgen.transl_sel cond args rd r₂ k = .ok code) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      Val.lessdef
          (Val.select
            (eval_condition cond ((args.map Asm.preg_of).map rs) m)
            (rs (.IR rd)) (rs (.IR r₂)) ty)
          (rs' (.IR rd)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ .IR rd → rs' r = rs r := by
  simp only [Asmgen.transl_sel] at htrans
  by_cases heq : rd = r₂
  · rw [if_pos heq] at htrans
    simp only [Res.ok.injEq] at htrans
    subst code
    subst r₂
    let rs' := Asm.nextinstr
      (Asm.Pregmap.set (.IR rd) (rs (.IR rd)) rs)
    refine ⟨rs', ?_, ?_, ?_⟩
    · exact .exec_straight_one rfl
        (nextinstr_set_ireg_pc rs rd (rs (.IR rd)))
    · rw [show rs' (.IR rd) = rs (.IR rd) by
        exact nextinstr_set_ireg_same rs rd (rs (.IR rd))]
      cases eval_condition cond ((args.map Asm.preg_of).map rs) m with
      | none => exact .lessdef_undef _
      | some b => cases b <;> exact Val.lessdef_normalize _ ty
    · intro r hdata hne
      exact nextinstr_set_ireg_other rs rd _ r hdata hne
  · rw [if_neg heq] at htrans
    obtain ⟨k₁, hmk, hcond⟩ := Res.bind_inversion htrans
    obtain ⟨rs₁, hexec₁, hsem, hpres₁⟩ :=
      transl_cond_correct (genv := genv) (fn := fn) (rs := rs) (m := m) hcond
    rw [← negate_testcond_for_condition cond] at hsem
    have hsem' :
        match eval_condition cond ((args.map Asm.preg_of).map rs) m with
        | some b =>
            eval_extcond (Asmgen.testcond_for_condition cond) rs₁ = some b ∧
              eval_extcond
                  (negate_extcond (Asmgen.testcond_for_condition cond)) rs₁ =
                some (!b)
        | none => True := by
      cases heval : eval_condition cond ((args.map Asm.preg_of).map rs) m <;>
        simp_all
    obtain ⟨rs₂, hexec₂, hval, hpres₂⟩ :=
      mk_sel_correct (genv := genv) (fn := fn)
        (Asmgen.testcond_for_condition cond) ty rd r₂ k k₁
        (eval_condition cond ((args.map Asm.preg_of).map rs) m)
        rs₁ m hmk heq hsem'
    refine ⟨rs₂, exec_straight_trans hexec₁ hexec₂, ?_, ?_⟩
    · rw [hpres₁ (.IR rd) (by simp [Asm.data_preg]),
        hpres₁ (.IR r₂) (by simp [Asm.data_preg])] at hval
      exact hval
    · intro r hdata hne
      rw [hpres₂ r hdata hne]
      exact hpres₁ r hdata

/-- `Asmgenproof1.normalize_addrmode_32_correct`. -/
theorem normalize_addrmode_32_correct (genv : Asm.genv)
    (am : Asm.addrmode) (rs : Asm.regset) :
    Asm.eval_addrmode32 genv (Asmgen.normalize_addrmode_32 am) rs =
      Asm.eval_addrmode32 genv am rs := by
  cases am with
  | Addrmode base ofs const =>
      cases const with
      | inl n =>
          simp only [Asmgen.normalize_addrmode_32, Asm.eval_addrmode32]
          rw [I32.repr_signed]
      | inr sym => rfl

/-- `Asmgenproof1.normalize_addrmode_64_correct`. -/
theorem normalize_addrmode_64_correct (genv : Asm.genv)
    (am : Asm.addrmode) (rs : Asm.regset) :
    Asm.eval_addrmode64 genv am rs =
      match Asmgen.normalize_addrmode_64 am with
      | (am', none) => Asm.eval_addrmode64 genv am' rs
      | (am', some delta) =>
          Val.addl (Asm.eval_addrmode64 genv am' rs) (.Vlong delta) := by
  cases am with
  | Addrmode base ofs const =>
      cases const with
      | inl n =>
          simp only [Asmgen.normalize_addrmode_64]
          by_cases hrange : offset_in_range n = true
          · simp [hrange]
          · simp only [hrange, Bool.false_eq_true, ↓reduceIte, Asm.eval_addrmode64]
            rw [Val.addl_assoc]
            congr 1
            rw [Val.addl_assoc]
            congr 1
            simp only [Val.addl]
            congr 1
            change I64.repr n = I64.add I64.zero (I64.repr n)
            rw [I64.add_zero_l]
      | inr sym =>
          rcases sym with ⟨id, delta⟩
          simp only [Asmgen.normalize_addrmode_64]
          by_cases hrange : (ptroffset_in_range delta || !Archi.ptr64) = true
          · simp [hrange]
          · simp only [hrange, Bool.false_eq_true, ↓reduceIte,
              Asm.eval_addrmode64]
            rw [Val.addl_assoc]
            congr 1
            rw [Val.addl_assoc]
            congr 1
            rw [← Genv.shift_symbol_address_64 genv id POfs.zero
              (POfs.to_int64 delta) rfl]
            simp [POfs.to_int64_eq, POfs.of_int64_eq,
              POfs.add, POfs.zero, I64.add_zero_l]

/-- `Asmgenproof1.mk_intconv_correct`; the configured x86-64 target always
uses the direct conversion instruction. -/
theorem mk_intconv_correct {genv : Asm.genv} {fn : Asm.Function}
    (mk : Asm.ireg → Asm.ireg → Asm.Instruction) (sem : Val → Val)
    (rd src : Asm.ireg) (k code : Asm.code) (rs₁ : Asm.regset) (m : Mem)
    (htrans : Asmgen.mk_intconv mk rd src k = .ok code)
    (hexec : ∀ (f : Asm.Function) (rd src : Asm.ireg)
      (rs : Asm.regset) (m : Mem),
      Asm.exec_instr genv f (mk rd src) rs m =
        .Next (Asm.nextinstr (Asm.Pregmap.set (.IR rd)
          (sem (rs (.IR src))) rs)) m) :
    ∃ rs₂,
      exec_straight genv fn code rs₁ m k rs₂ m ∧
      rs₂ (.IR rd) = sem (rs₁ (.IR src)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ .IR rd →
        r ≠ .IR .RAX → rs₂ r = rs₁ r := by
  simp only [Asmgen.mk_intconv, Archi.ptr64, Bool.true_or, if_pos,
    Res.ok.injEq] at htrans
  subst code
  let rs₂ := Asm.nextinstr (Asm.Pregmap.set (.IR rd)
    (sem (rs₁ (.IR src))) rs₁)
  refine ⟨rs₂, ?_, ?_, ?_⟩
  · exact .exec_straight_one (hexec fn rd src rs₁ m)
      (nextinstr_set_ireg_pc rs₁ rd _)
  · exact nextinstr_set_ireg_same rs₁ rd _
  · intro r hdata hne _
    exact nextinstr_set_ireg_other rs₁ rd _ r hdata hne

/-- One ordinary instruction whose semantic effect is a single data-register
write.  This factors the common case of `transl_op_correct`. -/
theorem exec_one_set_correct {genv : Asm.genv} {fn : Asm.Function}
    (i : Asm.Instruction) (k : Asm.code) (rs : Asm.regset) (m : Mem)
    (rd : Asm.preg) (w : Val) (hdata_rd : Asm.data_preg rd = true)
    (hexec : Asm.exec_instr genv fn i rs m =
      .Next (Asm.nextinstr (Asm.Pregmap.set rd w rs)) m) :
    ∃ rs',
      exec_straight genv fn (i :: k) rs m k rs' m ∧
      rs' rd = w ∧
      ∀ r, Asm.data_preg r = true → r ≠ rd → rs' r = rs r := by
  have hrdpc : (.PC : Asm.preg) ≠ rd := by
    intro h
    rw [← h] at hdata_rd
    simp [Asm.data_preg] at hdata_rd
  let rs' := Asm.nextinstr (Asm.Pregmap.set rd w rs)
  refine ⟨rs', .exec_straight_one hexec (by
    dsimp [rs']
    rw [nextinstr_pc]
    exact congrArg (fun x => Val.offset_ptr x POfs.one)
      (Asm.Pregmap.gso .PC rd w rs hrdpc)), ?_, ?_⟩
  · dsimp [rs']
    rw [nextinstr_inv1 hdata_rd]
    exact Asm.Pregmap.gss rd w rs
  · intro r hdata hne
    dsimp [rs']
    rw [nextinstr_inv1 hdata]
    exact Asm.Pregmap.gso r rd w rs hne

/-- Flag-invalidating variant of `exec_one_set_correct`. -/
theorem exec_one_nf_set_correct {genv : Asm.genv} {fn : Asm.Function}
    (i : Asm.Instruction) (k : Asm.code) (rs : Asm.regset) (m : Mem)
    (rd : Asm.preg) (w : Val) (hdata_rd : Asm.data_preg rd = true)
    (hexec : Asm.exec_instr genv fn i rs m =
      .Next (Asm.nextinstr_nf (Asm.Pregmap.set rd w rs)) m) :
    ∃ rs',
      exec_straight genv fn (i :: k) rs m k rs' m ∧
      rs' rd = w ∧
      ∀ r, Asm.data_preg r = true → r ≠ rd → rs' r = rs r := by
  have hrdpc : (.PC : Asm.preg) ≠ rd := by
    intro h
    rw [← h] at hdata_rd
    simp [Asm.data_preg] at hdata_rd
  let rs' := Asm.nextinstr_nf (Asm.Pregmap.set rd w rs)
  refine ⟨rs', .exec_straight_one hexec (by
    dsimp [rs']
    unfold Asm.nextinstr_nf
    rw [nextinstr_pc]
    rw [undef_regs_other (r := .PC) (by
      intro r' hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl <;> simp)]
    exact congrArg (fun x => Val.offset_ptr x POfs.one)
      (Asm.Pregmap.gso .PC rd w rs hrdpc)), ?_, ?_⟩
  · dsimp [rs']
    rw [nextinstr_nf_inv1 hdata_rd]
    exact Asm.Pregmap.gss rd w rs
  · intro r hdata hne
    dsimp [rs']
    rw [nextinstr_nf_inv1 hdata]
    exact Asm.Pregmap.gso r rd w rs hne

/-! ## Integer division instructions

`Asm` keeps its executable two-word division helpers private.  The models
below repeat those exact definitions so their mathematical specifications can
be established here and then folded definitionally back into `exec_instr`.
This is the constructive content of the four `divmod*` facts used by the
upstream operation proof. -/

private def divmodu2_32_model
    (nhi nlo d : Int32) : Option (Int32 × Int32) :=
  if d = I32.zero then none
  else
    let n := I32.unsigned nhi * I32.modulus + I32.unsigned nlo
    let q := n / I32.unsigned d
    let r := n % I32.unsigned d
    if q ≤ I32.max_unsigned then some (I32.repr q, I32.repr r) else none

private theorem repr_unsigned_div32 (n d : Int32) :
    I32.repr (I32.unsigned n / I32.unsigned d) = I32.divu n d := by
  rw [← I32.repr_unsigned (I32.divu n d)]
  congr 1

private theorem repr_unsigned_mod32 (n d : Int32) :
    I32.repr (I32.unsigned n % I32.unsigned d) = I32.modu n d := by
  rw [← I32.repr_unsigned (I32.modu n d)]
  congr 1

private def divmods2_32_model
    (nhi nlo d : Int32) : Option (Int32 × Int32) :=
  if d = I32.zero then none
  else
    let n := I32.signed nhi * I32.modulus + I32.unsigned nlo
    let q := n.tdiv (I32.signed d)
    let r := n.tmod (I32.signed d)
    if I32.min_signed ≤ q ∧ q ≤ I32.max_signed then
      some (I32.repr q, I32.repr r)
    else none

private theorem signed_join32 (x : Int32) :
    I32.signed (I32.shr x (I32.repr 31)) * I32.modulus +
        I32.unsigned x = I32.signed x := by
  rw [show I32.repr 31 = I32.repr (I32.wordsize - 1) by rfl,
    I32.shr_lt_zero]
  by_cases hn : I32.lt x I32.zero = true
  · rw [if_pos hn, I32.signed_mone]
    have hneg : I32.signed x < 0 := by
      simpa [I32.lt, I32.signed, I32.zero_def, BitVec.slt_eq_decide]
        using hn
    have hrange := I32.signed_range x
    simp only [I32.min_signed, I32.max_signed] at hrange
    have hu : I32.unsigned x = I32.signed x + I32.modulus := by
      calc
        I32.unsigned x = I32.unsigned (I32.repr (I32.signed x)) := by
          rw [I32.repr_signed]
        _ = I32.signed x % I32.modulus := I32.unsigned_repr_eq _
        _ = I32.signed x + I32.modulus := by
          rw [Int.emod_eq_add_self_emod]
          exact Int.emod_eq_of_lt
            (by simp only [I32.modulus]; omega)
            (by simp only [I32.modulus]; omega)
    omega
  · rw [if_neg (by simpa using hn), I32.signed_zero]
    have hnonneg : 0 ≤ I32.signed x := by
      have hn' : ¬I32.signed x < 0 := by
        simpa [I32.lt, I32.signed, I32.zero_def, BitVec.slt_eq_decide,
          decide_eq_false_iff_not] using hn
      omega
    rw [I32.signed_eq_unsigned x ((I32.signed_positive x).mp hnonneg)]
    omega

private theorem signed_div_range32 (x d : Int32)
    (hover : x ≠ I32.repr I32.min_signed ∨ d ≠ I32.mone) :
    I32.min_signed ≤ (I32.signed x).tdiv (I32.signed d) ∧
      (I32.signed x).tdiv (I32.signed d) ≤ I32.max_signed := by
  have hmin : I32.repr I32.min_signed = BitVec.intMin 32 := by decide
  have hmone : I32.mone = -1#32 := I32.mone_def
  have hover' : x ≠ BitVec.intMin 32 ∨ d ≠ -1#32 := by
    simpa [hmin, hmone] using hover
  have hdiv := BitVec.toInt_sdiv_of_ne_or_ne x d hover'
  have hrange := I32.signed_range (I32.divs x d)
  simpa [I32.signed, I32.divs, hdiv] using hrange

private theorem repr_signed_tmod32 (x d : Int32) :
    I32.repr ((I32.signed x).tmod (I32.signed d)) = I32.mods x d := by
  rw [← I32.repr_signed (I32.mods x d)]
  congr 1
  exact (BitVec.toInt_srem x d).symm

private theorem divmods2_32_model_correct (x d : Int32)
    (hd : d ≠ I32.zero)
    (hover : x ≠ I32.repr I32.min_signed ∨ d ≠ I32.mone) :
    divmods2_32_model (I32.shr x (I32.repr 31)) x d =
      some (I32.divs x d, I32.mods x d) := by
  simp only [divmods2_32_model, hd, if_false]
  rw [signed_join32]
  rw [if_pos (signed_div_range32 x d hover)]
  rw [← I32.divs_signed, repr_signed_tmod32]

private def divmodu2_64_model
    (nhi nlo d : Int64) : Option (Int64 × Int64) :=
  if d = I64.zero then none
  else
    let n := I64.unsigned nhi * I64.modulus + I64.unsigned nlo
    let q := n / I64.unsigned d
    let r := n % I64.unsigned d
    if q ≤ I64.max_unsigned then some (I64.repr q, I64.repr r) else none

private theorem repr_unsigned_div64 (n d : Int64) :
    I64.repr (I64.unsigned n / I64.unsigned d) = I64.divu n d := by
  rw [← I64.repr_unsigned (I64.divu n d)]
  congr 1

private theorem repr_unsigned_mod64 (n d : Int64) :
    I64.repr (I64.unsigned n % I64.unsigned d) = I64.modu n d := by
  rw [← I64.repr_unsigned (I64.modu n d)]
  congr 1

private def divmods2_64_model
    (nhi nlo d : Int64) : Option (Int64 × Int64) :=
  if d = I64.zero then none
  else
    let n := I64.signed nhi * I64.modulus + I64.unsigned nlo
    let q := n.tdiv (I64.signed d)
    let r := n.tmod (I64.signed d)
    if I64.min_signed ≤ q ∧ q ≤ I64.max_signed then
      some (I64.repr q, I64.repr r)
    else none

private theorem i64_signed_eq_unsigned (x : Int64)
    (h : I64.unsigned x ≤ I64.max_signed) :
    I64.signed x = I64.unsigned x := by
  simp only [I64.unsigned, I64.max_signed] at h
  have e : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have h₂ : 2 * x.toNat < 2 ^ 64 := by omega
  simp only [I64.signed, I64.unsigned, BitVec.toInt_eq_toNat_of_lt h₂]

private theorem i64_signed_positive (x : Int64) :
    0 ≤ I64.signed x ↔ I64.unsigned x ≤ I64.max_signed := by
  have h := x.isLt
  have e : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  simp only [I64.signed, I64.unsigned, I64.max_signed,
    BitVec.toInt_eq_toNat_cond]
  split <;> omega

private theorem signed_join64 (x : Int64) :
    I64.signed (I64.shr x (I64.repr 63)) * I64.modulus +
        I64.unsigned x = I64.signed x := by
  rw [show I64.repr 63 = I64.repr (I64.wordsize - 1) by rfl,
    I64.shr_lt_zero]
  by_cases hn : I64.lt x I64.zero = true
  · rw [if_pos hn, I64.signed_mone]
    have hneg : I64.signed x < 0 := by
      simpa [I64.lt, I64.signed, I64.zero_def, BitVec.slt_eq_decide]
        using hn
    have hrange := I64.signed_range x
    simp only [I64.min_signed, I64.max_signed] at hrange
    have hu : I64.unsigned x = I64.signed x + I64.modulus := by
      calc
        I64.unsigned x = I64.unsigned (I64.repr (I64.signed x)) := by
          rw [I64.repr_signed]
        _ = I64.signed x % I64.modulus := I64.unsigned_repr_eq _
        _ = I64.signed x + I64.modulus := by
          rw [Int.emod_eq_add_self_emod]
          exact Int.emod_eq_of_lt
            (by simp only [I64.modulus]; omega)
            (by simp only [I64.modulus]; omega)
    omega
  · rw [if_neg (by simpa using hn), I64.signed_zero]
    have hnonneg : 0 ≤ I64.signed x := by
      have hn' : ¬I64.signed x < 0 := by
        simpa [I64.lt, I64.signed, I64.zero_def, BitVec.slt_eq_decide,
          decide_eq_false_iff_not] using hn
      omega
    rw [i64_signed_eq_unsigned x ((i64_signed_positive x).mp hnonneg)]
    omega

private theorem signed_div_range64 (x d : Int64)
    (hover : x ≠ I64.repr I64.min_signed ∨ d ≠ I64.mone) :
    I64.min_signed ≤ (I64.signed x).tdiv (I64.signed d) ∧
      (I64.signed x).tdiv (I64.signed d) ≤ I64.max_signed := by
  have hmin : I64.repr I64.min_signed = BitVec.intMin 64 := by decide
  have hmone : I64.mone = -1#64 := I64.mone_def
  have hover' : x ≠ BitVec.intMin 64 ∨ d ≠ -1#64 := by
    simpa [hmin, hmone] using hover
  have hdiv := BitVec.toInt_sdiv_of_ne_or_ne x d hover'
  have hrange := I64.signed_range (I64.divs x d)
  simpa [I64.signed, I64.divs, hdiv] using hrange

private theorem repr_signed_tmod64 (x d : Int64) :
    I64.repr ((I64.signed x).tmod (I64.signed d)) = I64.mods x d := by
  rw [← I64.repr_signed (I64.mods x d)]
  congr 1
  exact (BitVec.toInt_srem x d).symm

private theorem divmods2_64_model_correct (x d : Int64)
    (hd : d ≠ I64.zero)
    (hover : x ≠ I64.repr I64.min_signed ∨ d ≠ I64.mone) :
    divmods2_64_model (I64.shr x (I64.repr 63)) x d =
      some (I64.divs x d, I64.mods x d) := by
  simp only [divmods2_64_model, hd, if_false]
  rw [signed_join64]
  rw [if_pos (signed_div_range64 x d hover)]
  rw [← I64.divs_signed, repr_signed_tmod64]

/-- Exact unsigned 32-bit division instruction semantics with a zero high
word. -/
theorem exec_pdivl_correct {genv : Asm.genv} {fn : Asm.Function}
    (rs : Asm.regset) (m : Mem) (r : Asm.ireg) (n d : Int32)
    (hd : d ≠ I32.zero)
    (hax : rs (.IR .RAX) = .Vint n)
    (hdx : rs (.IR .RDX) = .Vint I32.zero)
    (hr : rs (.IR r) = .Vint d) :
    Asm.exec_instr genv fn (.Pdivl r) rs m =
      .Next (Asm.nextinstr_nf
        (Asm.Pregmap.set (.IR .RDX) (.Vint (I32.modu n d))
          (Asm.Pregmap.set (.IR .RAX) (.Vint (I32.divu n d)) rs))) m := by
  change (match rs (.IR .RDX), rs (.IR .RAX), rs (.IR r) with
    | .Vint nh, .Vint nl, .Vint dd =>
        match divmodu2_32_model nh nl dd with
        | some (q, rr) => Asm.Outcome.Next (Asm.nextinstr_nf
            (Asm.Pregmap.set (.IR .RDX) (.Vint rr)
              (Asm.Pregmap.set (.IR .RAX) (.Vint q) rs))) m
        | none => Asm.Outcome.Stuck
    | _, _, _ => Asm.Outcome.Stuck) = _
  rw [hdx, hax, hr]
  simp only [divmodu2_32_model, hd, if_false, I32.unsigned_zero,
    Int.zero_mul, Int.zero_add]
  have hq : I32.unsigned n / I32.unsigned d ≤ I32.max_unsigned := by
    calc
      I32.unsigned n / I32.unsigned d ≤ I32.unsigned n :=
        Int.ediv_le_self _ (I32.unsigned_range_2 n).1
      _ ≤ I32.max_unsigned := (I32.unsigned_range_2 n).2
  rw [if_pos hq, repr_unsigned_div32, repr_unsigned_mod32]

/-- Exact signed 32-bit division instruction semantics after sign extension. -/
theorem exec_pidivl_correct {genv : Asm.genv} {fn : Asm.Function}
    (rs : Asm.regset) (m : Mem) (r : Asm.ireg) (n d : Int32)
    (hd : d ≠ I32.zero)
    (hover : n ≠ I32.repr I32.min_signed ∨ d ≠ I32.mone)
    (hax : rs (.IR .RAX) = .Vint n)
    (hdx : rs (.IR .RDX) = .Vint (I32.shr n (I32.repr 31)))
    (hr : rs (.IR r) = .Vint d) :
    Asm.exec_instr genv fn (.Pidivl r) rs m =
      .Next (Asm.nextinstr_nf
        (Asm.Pregmap.set (.IR .RDX) (.Vint (I32.mods n d))
          (Asm.Pregmap.set (.IR .RAX) (.Vint (I32.divs n d)) rs))) m := by
  change (match rs (.IR .RDX), rs (.IR .RAX), rs (.IR r) with
    | .Vint nh, .Vint nl, .Vint dd =>
        match divmods2_32_model nh nl dd with
        | some (q, rr) => Asm.Outcome.Next (Asm.nextinstr_nf
            (Asm.Pregmap.set (.IR .RDX) (.Vint rr)
              (Asm.Pregmap.set (.IR .RAX) (.Vint q) rs))) m
        | none => Asm.Outcome.Stuck
    | _, _, _ => Asm.Outcome.Stuck) = _
  rw [hdx, hax, hr]
  simp only
  rw [divmods2_32_model_correct n d hd hover]

/-- Exact unsigned 64-bit division instruction semantics with a zero high
word. -/
theorem exec_pdivq_correct {genv : Asm.genv} {fn : Asm.Function}
    (rs : Asm.regset) (m : Mem) (r : Asm.ireg) (n d : Int64)
    (hd : d ≠ I64.zero)
    (hax : rs (.IR .RAX) = .Vlong n)
    (hdx : rs (.IR .RDX) = .Vlong I64.zero)
    (hr : rs (.IR r) = .Vlong d) :
    Asm.exec_instr genv fn (.Pdivq r) rs m =
      .Next (Asm.nextinstr_nf
        (Asm.Pregmap.set (.IR .RDX) (.Vlong (I64.modu n d))
          (Asm.Pregmap.set (.IR .RAX) (.Vlong (I64.divu n d)) rs))) m := by
  change (match rs (.IR .RDX), rs (.IR .RAX), rs (.IR r) with
    | .Vlong nh, .Vlong nl, .Vlong dd =>
        match divmodu2_64_model nh nl dd with
        | some (q, rr) => Asm.Outcome.Next (Asm.nextinstr_nf
            (Asm.Pregmap.set (.IR .RDX) (.Vlong rr)
              (Asm.Pregmap.set (.IR .RAX) (.Vlong q) rs))) m
        | none => Asm.Outcome.Stuck
    | _, _, _ => Asm.Outcome.Stuck) = _
  rw [hdx, hax, hr]
  simp only [divmodu2_64_model, hd, if_false, I64.unsigned_zero,
    Int.zero_mul, Int.zero_add]
  have hq : I64.unsigned n / I64.unsigned d ≤ I64.max_unsigned := by
    calc
      I64.unsigned n / I64.unsigned d ≤ I64.unsigned n :=
        Int.ediv_le_self _ (I64.unsigned_range_2 n).1
      _ ≤ I64.max_unsigned := (I64.unsigned_range_2 n).2
  rw [if_pos hq, repr_unsigned_div64, repr_unsigned_mod64]

/-- Exact signed 64-bit division instruction semantics after sign extension. -/
theorem exec_pidivq_correct {genv : Asm.genv} {fn : Asm.Function}
    (rs : Asm.regset) (m : Mem) (r : Asm.ireg) (n d : Int64)
    (hd : d ≠ I64.zero)
    (hover : n ≠ I64.repr I64.min_signed ∨ d ≠ I64.mone)
    (hax : rs (.IR .RAX) = .Vlong n)
    (hdx : rs (.IR .RDX) = .Vlong (I64.shr n (I64.repr 63)))
    (hr : rs (.IR r) = .Vlong d) :
    Asm.exec_instr genv fn (.Pidivq r) rs m =
      .Next (Asm.nextinstr_nf
        (Asm.Pregmap.set (.IR .RDX) (.Vlong (I64.mods n d))
          (Asm.Pregmap.set (.IR .RAX) (.Vlong (I64.divs n d)) rs))) m := by
  change (match rs (.IR .RDX), rs (.IR .RAX), rs (.IR r) with
    | .Vlong nh, .Vlong nl, .Vlong dd =>
        match divmods2_64_model nh nl dd with
        | some (q, rr) => Asm.Outcome.Next (Asm.nextinstr_nf
            (Asm.Pregmap.set (.IR .RDX) (.Vlong rr)
              (Asm.Pregmap.set (.IR .RAX) (.Vlong q) rs))) m
        | none => Asm.Outcome.Stuck
    | _, _, _ => Asm.Outcome.Stuck) = _
  rw [hdx, hax, hr]
  simp only
  rw [divmods2_64_model_correct n d hd hover]

/-! ## Complete division sequences -/

private theorem exec_division_pair_core {genv : Asm.genv}
    {fn : Asm.Function} (i₁ i₂ : Asm.Instruction) (k : Asm.code)
    (rs rs₁ : Asm.regset) (m : Mem) (q rem : Val)
    (h₁ : Asm.exec_instr genv fn i₁ rs m = .Next rs₁ m)
    (h₂ : Asm.exec_instr genv fn i₂ rs₁ m =
      .Next (Asm.nextinstr_nf
        (Asm.Pregmap.set (.IR .RDX) rem
          (Asm.Pregmap.set (.IR .RAX) q rs₁))) m)
    (hpc₁ : rs₁ .PC = Val.offset_ptr (rs .PC) POfs.one)
    (hpres₁ : ∀ r, Asm.data_preg r = true → r ≠ .IR .RDX →
      rs₁ r = rs r) :
    ∃ rs₂,
      exec_straight genv fn (i₁ :: i₂ :: k) rs m k rs₂ m ∧
      rs₂ (.IR .RAX) = q ∧
      rs₂ (.IR .RDX) = rem ∧
      ∀ r, Asm.data_preg r = true → r ≠ .IR .RAX → r ≠ .IR .RDX →
        rs₂ r = rs r := by
  let rs₂ := Asm.nextinstr_nf
    (Asm.Pregmap.set (.IR .RDX) rem
      (Asm.Pregmap.set (.IR .RAX) q rs₁))
  refine ⟨rs₂, ?_, ?_, ?_, ?_⟩
  · apply exec_straight_two (rs₂ := rs₁) (rs₃ := rs₂) h₁
    · exact h₂
    · exact hpc₁
    · dsimp [rs₂]
      unfold Asm.nextinstr_nf
      rw [nextinstr_pc]
      simp [Asm.undef_regs, Asm.Pregmap.set]
  · dsimp [rs₂]
    rw [nextinstr_nf_inv1 (by rfl)]
    simp [Asm.Pregmap.set]
  · dsimp [rs₂]
    rw [nextinstr_nf_inv1 (by rfl)]
    simp [Asm.Pregmap.set]
  · intro r hdata hneax hnedx
    dsimp [rs₂]
    rw [nextinstr_nf_inv1 hdata]
    simp only [Asm.Pregmap.set]
    rw [if_neg hnedx, if_neg hneax]
    exact hpres₁ r hdata hnedx

/-- Exact signed 32-bit quotient/remainder sequence. -/
theorem exec_divs_mods_sequence {genv : Asm.genv}
    {fn : Asm.Function} (k : Asm.code) (rs : Asm.regset) (m : Mem)
    (n d : Int32) (hd : d ≠ I32.zero)
    (hover : n ≠ I32.repr I32.min_signed ∨ d ≠ I32.mone)
    (hax : rs (.IR .RAX) = .Vint n)
    (hcx : rs (.IR .RCX) = .Vint d) :
    ∃ rs',
      exec_straight genv fn (.Pcltd :: .Pidivl .RCX :: k) rs m k rs' m ∧
      rs' (.IR .RAX) = .Vint (I32.divs n d) ∧
      rs' (.IR .RDX) = .Vint (I32.mods n d) ∧
      ∀ r, Asm.data_preg r = true → r ≠ .IR .RAX → r ≠ .IR .RDX →
        rs' r = rs r := by
  let rs₁ := Asm.nextinstr_nf
    (Asm.Pregmap.set (.IR .RDX)
      (Val.shr (rs (.IR .RAX)) (.Vint (I32.repr 31))) rs)
  have hax₁ : rs₁ (.IR .RAX) = .Vint n := by
    dsimp [rs₁]
    rw [nextinstr_nf_inv1 (by rfl)]
    simpa [Asm.Pregmap.set] using hax
  have hdx₁ : rs₁ (.IR .RDX) =
      .Vint (I32.shr n (I32.repr 31)) := by
    dsimp [rs₁]
    rw [nextinstr_nf_inv1 (by rfl)]
    simp [Asm.Pregmap.set, hax, Val.shr,
      show I32.ltu (I32.repr 31) I32.iwordsize = true by decide]
  have hcx₁ : rs₁ (.IR .RCX) = .Vint d := by
    dsimp [rs₁]
    rw [nextinstr_nf_inv1 (by rfl)]
    simpa [Asm.Pregmap.set] using hcx
  apply exec_division_pair_core .Pcltd (.Pidivl .RCX) k rs rs₁ m
    (.Vint (I32.divs n d)) (.Vint (I32.mods n d)) rfl
  · exact exec_pidivl_correct rs₁ m .RCX n d hd hover hax₁ hdx₁ hcx₁
  · dsimp [rs₁]
    unfold Asm.nextinstr_nf
    rw [nextinstr_pc]
    simp [Asm.undef_regs, Asm.Pregmap.set]
  · intro r hdata hnedx
    dsimp [rs₁]
    rw [nextinstr_nf_inv1 hdata]
    simp only [Asm.Pregmap.set]
    rw [if_neg hnedx]

/-- Exact unsigned 32-bit quotient/remainder sequence. -/
theorem exec_divu_modu_sequence {genv : Asm.genv}
    {fn : Asm.Function} (k : Asm.code) (rs : Asm.regset) (m : Mem)
    (n d : Int32) (hd : d ≠ I32.zero)
    (hax : rs (.IR .RAX) = .Vint n)
    (hcx : rs (.IR .RCX) = .Vint d) :
    ∃ rs',
      exec_straight genv fn (.Pxorl_r .RDX :: .Pdivl .RCX :: k)
        rs m k rs' m ∧
      rs' (.IR .RAX) = .Vint (I32.divu n d) ∧
      rs' (.IR .RDX) = .Vint (I32.modu n d) ∧
      ∀ r, Asm.data_preg r = true → r ≠ .IR .RAX → r ≠ .IR .RDX →
        rs' r = rs r := by
  let rs₁ := Asm.nextinstr_nf
    (Asm.Pregmap.set (.IR .RDX) Vzero rs)
  have hax₁ : rs₁ (.IR .RAX) = .Vint n := by
    dsimp [rs₁]
    rw [nextinstr_nf_inv1 (by rfl)]
    simpa [Asm.Pregmap.set] using hax
  have hdx₁ : rs₁ (.IR .RDX) = .Vint I32.zero := by
    dsimp [rs₁, Vzero]
    rw [nextinstr_nf_inv1 (by rfl)]
    simp [Asm.Pregmap.set]
  have hcx₁ : rs₁ (.IR .RCX) = .Vint d := by
    dsimp [rs₁]
    rw [nextinstr_nf_inv1 (by rfl)]
    simpa [Asm.Pregmap.set] using hcx
  apply exec_division_pair_core (.Pxorl_r .RDX) (.Pdivl .RCX) k rs rs₁ m
    (.Vint (I32.divu n d)) (.Vint (I32.modu n d)) rfl
  · exact exec_pdivl_correct rs₁ m .RCX n d hd hax₁ hdx₁ hcx₁
  · dsimp [rs₁]
    unfold Asm.nextinstr_nf
    rw [nextinstr_pc]
    simp [Asm.undef_regs, Asm.Pregmap.set]
  · intro r hdata hnedx
    dsimp [rs₁]
    rw [nextinstr_nf_inv1 hdata]
    simp only [Asm.Pregmap.set]
    rw [if_neg hnedx]

/-- Exact signed 64-bit quotient/remainder sequence. -/
theorem exec_divls_modls_sequence {genv : Asm.genv}
    {fn : Asm.Function} (k : Asm.code) (rs : Asm.regset) (m : Mem)
    (n d : Int64) (hd : d ≠ I64.zero)
    (hover : n ≠ I64.repr I64.min_signed ∨ d ≠ I64.mone)
    (hax : rs (.IR .RAX) = .Vlong n)
    (hcx : rs (.IR .RCX) = .Vlong d) :
    ∃ rs',
      exec_straight genv fn (.Pcqto :: .Pidivq .RCX :: k) rs m k rs' m ∧
      rs' (.IR .RAX) = .Vlong (I64.divs n d) ∧
      rs' (.IR .RDX) = .Vlong (I64.mods n d) ∧
      ∀ r, Asm.data_preg r = true → r ≠ .IR .RAX → r ≠ .IR .RDX →
        rs' r = rs r := by
  let rs₁ := Asm.nextinstr_nf
    (Asm.Pregmap.set (.IR .RDX)
      (Val.shrl (rs (.IR .RAX)) (.Vint (I32.repr 63))) rs)
  have hax₁ : rs₁ (.IR .RAX) = .Vlong n := by
    dsimp [rs₁]
    rw [nextinstr_nf_inv1 (by rfl)]
    simpa [Asm.Pregmap.set] using hax
  have hdx₁ : rs₁ (.IR .RDX) =
      .Vlong (I64.shr n (I64.repr 63)) := by
    dsimp [rs₁]
    rw [nextinstr_nf_inv1 (by rfl)]
    simp [Asm.Pregmap.set, hax, Val.shrl,
      show I32.ltu (I32.repr 63) I64.iwordsize' = true by decide,
      I64.shr', I32.unsigned_repr_eq, I32.modulus]
  have hcx₁ : rs₁ (.IR .RCX) = .Vlong d := by
    dsimp [rs₁]
    rw [nextinstr_nf_inv1 (by rfl)]
    simpa [Asm.Pregmap.set] using hcx
  apply exec_division_pair_core .Pcqto (.Pidivq .RCX) k rs rs₁ m
    (.Vlong (I64.divs n d)) (.Vlong (I64.mods n d)) rfl
  · exact exec_pidivq_correct rs₁ m .RCX n d hd hover hax₁ hdx₁ hcx₁
  · dsimp [rs₁]
    unfold Asm.nextinstr_nf
    rw [nextinstr_pc]
    simp [Asm.undef_regs, Asm.Pregmap.set]
  · intro r hdata hnedx
    dsimp [rs₁]
    rw [nextinstr_nf_inv1 hdata]
    simp only [Asm.Pregmap.set]
    rw [if_neg hnedx]

/-- Exact unsigned 64-bit quotient/remainder sequence. -/
theorem exec_divlu_modlu_sequence {genv : Asm.genv}
    {fn : Asm.Function} (k : Asm.code) (rs : Asm.regset) (m : Mem)
    (n d : Int64) (hd : d ≠ I64.zero)
    (hax : rs (.IR .RAX) = .Vlong n)
    (hcx : rs (.IR .RCX) = .Vlong d) :
    ∃ rs',
      exec_straight genv fn (.Pxorq_r .RDX :: .Pdivq .RCX :: k)
        rs m k rs' m ∧
      rs' (.IR .RAX) = .Vlong (I64.divu n d) ∧
      rs' (.IR .RDX) = .Vlong (I64.modu n d) ∧
      ∀ r, Asm.data_preg r = true → r ≠ .IR .RAX → r ≠ .IR .RDX →
        rs' r = rs r := by
  let rs₁ := Asm.nextinstr_nf
    (Asm.Pregmap.set (.IR .RDX) (.Vlong I64.zero) rs)
  have hax₁ : rs₁ (.IR .RAX) = .Vlong n := by
    dsimp [rs₁]
    rw [nextinstr_nf_inv1 (by rfl)]
    simpa [Asm.Pregmap.set] using hax
  have hdx₁ : rs₁ (.IR .RDX) = .Vlong I64.zero := by
    dsimp [rs₁]
    rw [nextinstr_nf_inv1 (by rfl)]
    simp [Asm.Pregmap.set]
  have hcx₁ : rs₁ (.IR .RCX) = .Vlong d := by
    dsimp [rs₁]
    rw [nextinstr_nf_inv1 (by rfl)]
    simpa [Asm.Pregmap.set] using hcx
  apply exec_division_pair_core (.Pxorq_r .RDX) (.Pdivq .RCX) k rs rs₁ m
    (.Vlong (I64.divu n d)) (.Vlong (I64.modu n d)) rfl
  · exact exec_pdivq_correct rs₁ m .RCX n d hd hax₁ hdx₁ hcx₁
  · dsimp [rs₁]
    unfold Asm.nextinstr_nf
    rw [nextinstr_pc]
    simp [Asm.undef_regs, Asm.Pregmap.set]
  · intro r hdata hnedx
    dsimp [rs₁]
    rw [nextinstr_nf_inv1 hdata]
    simp only [Asm.Pregmap.set]
    rw [if_neg hnedx]

/-- The `Ocmp` case of `transl_op_correct`, factored as a public exact
checkpoint for the condition/setcc pipeline. -/
theorem transl_op_cmp_correct {genv : Asm.genv} {fn : Asm.Function}
    (cond : Condition) (args : List mreg) (res : mreg)
    (k code : Asm.code) (rs : Asm.regset) (m : Mem) (v : Val)
    (htrans : (do
      let rd ← Asmgen.ireg_of res
      Asmgen.transl_cond cond args
        (Asmgen.mk_setcc (Asmgen.testcond_for_condition cond) rd k)) = .ok code)
    (heval : Val.of_optbool
      (eval_condition cond ((args.map Asm.preg_of).map rs) m) = v) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      Val.lessdef v (rs' (Asm.preg_of res)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of res →
        preg_notin r [.AX, .CX] → rs' r = rs r := by
  obtain ⟨rd, hrd, hcond⟩ := Res.bind_inversion htrans
  have hpreg := ireg_of_eq hrd
  obtain ⟨rs₁, hexec₁, hsem, hpres₁⟩ :=
    transl_cond_correct (genv := genv) (fn := fn) (rs := rs) (m := m) hcond
  obtain ⟨rs₂, hexec₂, hset, hpres₂⟩ :=
    mk_setcc_correct (genv := genv) (fn := fn)
      (Asmgen.testcond_for_condition cond) rd k rs₁ m
  refine ⟨rs₂, exec_straight_trans hexec₁ hexec₂, ?_, ?_⟩
  · simp only [List.map_map] at heval
    subst v
    rw [hpreg]
    cases he : eval_condition cond (args.map (rs ∘ Asm.preg_of)) m with
    | none => exact .lessdef_undef _
    | some b =>
        have hpair :
            eval_extcond (Asmgen.testcond_for_condition cond) rs₁ = some b ∧
              eval_extcond
                  (Asmgen.testcond_for_condition (negate_condition cond)) rs₁ =
                some (!b) := by
          simpa [he] using hsem
        have hflag :
            eval_extcond (Asmgen.testcond_for_condition cond) rs₁ = some b :=
          hpair.1
        rw [hset, hflag]
        exact .lessdef_refl _
  · intro r hdata hne hnotin
    have hscratch : r ≠ .IR .RAX ∧ r ≠ .IR .RCX := by
      simpa [preg_notin, Asm.preg_of] using hnotin
    rw [hpres₂ r hdata hscratch (by simpa [hpreg] using hne)]
    exact hpres₁ r hdata

/-- The successful `Osel` case of `transl_op_correct`, after the exact
source/result register assertion has been inverted. -/
theorem transl_op_sel_correct {genv : Asm.genv} {fn : Asm.Function}
    (cond : Condition) (ty : Typ) (a₁ a₂ res : mreg) (rest : List mreg)
    (k code : Asm.code) (rs : Asm.regset) (m : Mem) (v : Val)
    (hres : a₁ = res)
    (htrans : (do
      let rd ← Asmgen.ireg_of res
      let r₂ ← Asmgen.ireg_of a₂
      Asmgen.transl_sel cond rest rd r₂ k) = .ok code)
    (heval : Val.select
      (eval_condition cond ((rest.map Asm.preg_of).map rs) m)
      (rs (Asm.preg_of a₁)) (rs (Asm.preg_of a₂)) ty = v) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      Val.lessdef v (rs' (Asm.preg_of res)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of res →
        rs' r = rs r := by
  subst a₁
  obtain ⟨rd, hrd, htrans⟩ := Res.bind_inversion htrans
  obtain ⟨r₂, hr₂, hsel⟩ := Res.bind_inversion htrans
  have hpreg := ireg_of_eq hrd
  have hp₂ := ireg_of_eq hr₂
  obtain ⟨rs', hexec, hval, hpres⟩ :=
    transl_sel_correct (genv := genv) (fn := fn)
      ty cond rest rd r₂ k code rs m hsel
  refine ⟨rs', hexec, ?_, ?_⟩
  · subst v
    simpa [hpreg, hp₂] using hval
  · intro r hdata hne
    exact hpres r hdata (by simpa [hpreg] using hne)

private theorem addl_add_zero (x y : Val) :
    Val.addl x (Val.addl y (.Vlong I64.zero)) = Val.addl x y := by
  cases x <;> cases y <;>
    simp [Val.addl, Archi.ptr64, I64.add_zero, POfs.of_int64_eq,
      POfs.add]

/-- `Asmgenproof1.mk_shrximm_correct`. -/
theorem mk_shrximm_correct {genv : Asm.genv} {fn : Asm.Function}
    (n : Int32) (k code : Asm.code) (rs₁ : Asm.regset)
    (v : Val) (m : Mem)
    (htrans : Asmgen.mk_shrximm n k = .ok code)
    (heval : Val.shrx (rs₁ (.IR .RAX)) (.Vint n) = some v) :
    ∃ rs₂,
      exec_straight genv fn code rs₁ m k rs₂ m ∧
      rs₂ (.IR .RAX) = v ∧
      ∀ r, Asm.data_preg r = true → r ≠ .IR .RAX →
        r ≠ .IR .RCX → rs₂ r = rs₁ r := by
  obtain ⟨x, q, hax, hn, hvalue⟩ :=
    Val.shrx_shr (rs₁ (.IR .RAX)) (.Vint n) v heval
  cases hn
  simp only [Asmgen.mk_shrximm, Res.ok.injEq] at htrans
  subst code
  let tnm₁ := I32.sub (I32.shl I32.one n) I32.one
  let x' := I32.add x tnm₁
  let rs₂ := Asm.nextinstr
    (Asm.compare_ints
      (Val.and (rs₁ (.IR .RAX)) (rs₁ (.IR .RAX))) Vzero rs₁ m)
  let rs₃ := Asm.nextinstr
    (Asm.Pregmap.set (.IR .RCX) (.Vint x') rs₂)
  let v' := if I32.lt x I32.zero then rs₃ (.IR .RCX)
    else rs₃ (.IR .RAX)
  let rs₄ := Asm.nextinstr
    (Asm.Pregmap.set (.IR .RAX) v' rs₃)
  let rs₅ := Asm.nextinstr_nf
    (Asm.Pregmap.set (.IR .RAX) (Val.shr v' (.Vint n)) rs₄)
  have hr₂ax : rs₂ (.IR .RAX) = .Vint x := by
    dsimp [rs₂]
    rw [compare_ints_data _ _ rs₁ m (.IR .RAX)
      (by simp [Asm.data_preg])]
    exact hax
  have hcond₂ : Asm.eval_testcond .Cond_l rs₂ =
      some (I32.lt x I32.zero) := by
    have hcmp := eval_extcond_signed32 .Clt (.Vint x) Vzero rs₁ m
    dsimp [rs₂]
    rw [hax]
    simp only [Val.and, I32.and_idem]
    simpa [eval_extcond, Asmgen.testcond_for_condition,
      Asmgen.testcond_for_signed_comparison, Val.cmp_bool, I32.cmp,
      Vzero] using hcmp
  have haddr : Asm.eval_addrmode32 genv
      (.Addrmode (some .RAX) none (.inl (I32.unsigned tnm₁))) rs₂ =
        .Vint x' := by
    simp [Asm.eval_addrmode32, hr₂ax, x', Val.add,
      I32.repr_unsigned, I32.add_zero_l]
  have hr₃ax : rs₃ (.IR .RAX) = .Vint x := by
    dsimp [rs₃]
    rw [nextinstr_set_ireg_other rs₂ .RCX (.Vint x') (.IR .RAX)
      (by simp [Asm.data_preg]) (by simp)]
    exact hr₂ax
  have hr₃cx : rs₃ (.IR .RCX) = .Vint x' := by
    dsimp [rs₃]
    exact nextinstr_set_ireg_same rs₂ .RCX (.Vint x')
  have hcond₃ : Asm.eval_testcond .Cond_l rs₃ =
      some (I32.lt x I32.zero) := by
    dsimp [rs₃]
    rw [eval_testcond_nextinstr, eval_testcond_set_ireg]
    exact hcond₂
  have hv' : v' = if I32.lt x I32.zero then .Vint x' else .Vint x := by
    dsimp [v']
    rw [hr₃cx, hr₃ax]
  have hr₄ax : rs₄ (.IR .RAX) = v' := by
    dsimp [rs₄]
    exact nextinstr_set_ireg_same rs₃ .RAX v'
  have htest : Asm.exec_instr genv fn (.Ptestl_rr .RAX .RAX) rs₁ m =
      .Next rs₂ m := by
    rfl
  have hlea : Asm.exec_instr genv fn
      (.Pleal .RCX
        (.Addrmode (some .RAX) none (.inl (I32.unsigned tnm₁))))
      rs₂ m = .Next rs₃ m := by
    change Asm.Outcome.Next (Asm.nextinstr (Asm.Pregmap.set (.IR .RCX)
      (Asm.eval_addrmode32 genv
        (.Addrmode (some .RAX) none (.inl (I32.unsigned tnm₁))) rs₂) rs₂)) m =
      Asm.Outcome.Next rs₃ m
    rw [haddr]
  have hcmov : Asm.exec_instr genv fn
      (.Pcmov .Cond_l .RAX .RCX) rs₃ m = .Next rs₄ m := by
    change Asm.Outcome.Next (Asm.nextinstr (Asm.Pregmap.set (.IR .RAX)
      (match Asm.eval_testcond .Cond_l rs₃ with
       | some b => if b then rs₃ (.IR .RCX) else rs₃ (.IR .RAX)
       | none => .Vundef) rs₃)) m = Asm.Outcome.Next rs₄ m
    rw [hcond₃]
  have hshift : Asm.exec_instr genv fn (.Psarl_ri .RAX n) rs₄ m =
      .Next rs₅ m := by
    change Asm.Outcome.Next (Asm.nextinstr_nf (Asm.Pregmap.set (.IR .RAX)
      (Val.shr (rs₄ (.IR .RAX)) (.Vint n)) rs₄)) m =
      Asm.Outcome.Next rs₅ m
    rw [hr₄ax]
  refine ⟨rs₅, ?_, ?_, ?_⟩
  · exact .exec_straight_step htest (nextinstr_pc _)
      (.exec_straight_step hlea
        (nextinstr_set_ireg_pc rs₂ .RCX (.Vint x'))
        (.exec_straight_step hcmov
          (nextinstr_set_ireg_pc rs₃ .RAX v')
          (.exec_straight_one hshift
            (nextinstr_nf_set_ireg_pc rs₄ .RAX
              (Val.shr v' (.Vint n))))))
  · have hv : v = Val.shr v' (.Vint n) := by
      rw [hv']
      simpa [hax, tnm₁, x', Val.add] using hvalue
    rw [hv]
    dsimp [rs₅]
    exact nextinstr_nf_set_ireg_same rs₄ .RAX _
  · intro r hdata hrax hrcx
    dsimp [rs₅]
    rw [nextinstr_nf_set_ireg_other rs₄ .RAX _ r hdata hrax]
    dsimp [rs₄]
    rw [nextinstr_set_ireg_other rs₃ .RAX _ r hdata hrax]
    dsimp [rs₃]
    rw [nextinstr_set_ireg_other rs₂ .RCX _ r hdata hrcx]
    dsimp [rs₂]
    exact compare_ints_data _ _ rs₁ m r hdata

/-- `Asmgenproof1.mk_shrxlimm_correct`. -/
theorem mk_shrxlimm_correct {genv : Asm.genv} {fn : Asm.Function}
    (n : Int32) (k code : Asm.code) (rs₁ : Asm.regset)
    (v : Val) (m : Mem)
    (htrans : Asmgen.mk_shrxlimm n k = .ok code)
    (heval : Val.shrxl (rs₁ (.IR .RAX)) (.Vint n) = some v) :
    ∃ rs₂,
      exec_straight genv fn code rs₁ m k rs₂ m ∧
      rs₂ (.IR .RAX) = v ∧
      ∀ r, Asm.data_preg r = true → r ≠ .IR .RAX →
        r ≠ .IR .RDX → rs₂ r = rs₁ r := by
  have hvalue := Val.shrxl_shrl_2 n (rs₁ (.IR .RAX)) v heval
  simp only [Asmgen.mk_shrxlimm, Res.ok.injEq] at htrans
  by_cases hz : I32.eq n I32.zero = true
  · simp [hz] at htrans
    subst code
    let rs₂ := Asm.nextinstr
      (Asm.Pregmap.set (.IR .RAX) (rs₁ (.IR .RAX)) rs₁)
    refine ⟨rs₂, ?_, ?_, ?_⟩
    · exact .exec_straight_one rfl
        (nextinstr_set_ireg_pc rs₁ .RAX _)
    · have hv : v = rs₁ (.IR .RAX) := by simpa [hz] using hvalue
      rw [hv]
      exact nextinstr_set_ireg_same rs₁ .RAX _
    · intro r hdata hrax _
      exact nextinstr_set_ireg_other rs₁ .RAX _ r hdata hrax
  · simp [hz] at htrans
    subst code
    let v₁ := Val.shrl (rs₁ (.IR .RAX)) (.Vint (I32.repr 63))
    let v₂ := Val.shrlu v₁ (.Vint (I32.sub (I32.repr 64) n))
    let v₃ := Val.addl (rs₁ (.IR .RAX)) v₂
    let v₄ := Val.shrl v₃ (.Vint n)
    let rs₂ := Asm.nextinstr_nf
      (Asm.Pregmap.set (.IR .RDX) v₁ rs₁)
    let rs₃ := Asm.nextinstr_nf
      (Asm.Pregmap.set (.IR .RDX) v₂ rs₂)
    let rs₄ := Asm.nextinstr
      (Asm.Pregmap.set (.IR .RAX) v₃ rs₃)
    let rs₅ := Asm.nextinstr_nf
      (Asm.Pregmap.set (.IR .RAX) v₄ rs₄)
    have hr₂ax : rs₂ (.IR .RAX) = rs₁ (.IR .RAX) := by
      dsimp [rs₂]
      exact nextinstr_nf_set_ireg_other rs₁ .RDX v₁ (.IR .RAX)
        (by simp [Asm.data_preg]) (by simp)
    have hr₃ax : rs₃ (.IR .RAX) = rs₁ (.IR .RAX) := by
      dsimp [rs₃]
      rw [nextinstr_nf_set_ireg_other rs₂ .RDX v₂ (.IR .RAX)
        (by simp [Asm.data_preg]) (by simp)]
      exact hr₂ax
    have hr₃dx : rs₃ (.IR .RDX) = v₂ := by
      dsimp [rs₃]
      exact nextinstr_nf_set_ireg_same rs₂ .RDX v₂
    have haddr : Asm.eval_addrmode64 genv
        (.Addrmode (some .RAX) (some (.RDX, 1)) (.inl 0)) rs₃ = v₃ := by
      simp only [Asm.eval_addrmode64]
      change Val.addl (rs₃ (.IR .RAX))
        (Val.addl (rs₃ (.IR .RDX)) (.Vlong I64.zero)) = v₃
      rw [hr₃ax, hr₃dx]
      rw [addl_add_zero]
    have hlea : Asm.exec_instr genv fn
        (.Pleaq .RAX (.Addrmode (some .RAX) (some (.RDX, 1)) (.inl 0)))
        rs₃ m = .Next rs₄ m := by
      change Asm.Outcome.Next (Asm.nextinstr (Asm.Pregmap.set (.IR .RAX)
        (Asm.eval_addrmode64 genv
          (.Addrmode (some .RAX) (some (.RDX, 1)) (.inl 0)) rs₃) rs₃)) m =
        Asm.Outcome.Next rs₄ m
      rw [haddr]
    refine ⟨rs₅, ?_, ?_, ?_⟩
    · exact .exec_straight_step rfl
        (nextinstr_nf_set_ireg_pc rs₁ .RDX v₁)
        (.exec_straight_step rfl
          (nextinstr_nf_set_ireg_pc rs₂ .RDX v₂)
          (.exec_straight_step hlea
            (nextinstr_set_ireg_pc rs₃ .RAX v₃)
            (.exec_straight_one rfl
              (nextinstr_nf_set_ireg_pc rs₄ .RAX v₄))))
    · have hv : v = v₄ := by simpa [hz, v₁, v₂, v₃, v₄] using hvalue
      rw [hv]
      dsimp [rs₅]
      exact nextinstr_nf_set_ireg_same rs₄ .RAX v₄
    · intro r hdata hrax hrdx
      dsimp [rs₅]
      rw [nextinstr_nf_set_ireg_other rs₄ .RAX v₄ r hdata hrax]
      dsimp [rs₄]
      rw [nextinstr_set_ireg_other rs₃ .RAX v₃ r hdata hrax]
      dsimp [rs₃]
      rw [nextinstr_nf_set_ireg_other rs₂ .RDX v₂ r hdata hrdx]
      dsimp [rs₂]
      exact nextinstr_nf_set_ireg_other rs₁ .RDX v₁ r hdata hrdx

/-! ## Operation-result finishing helpers -/

private theorem finish_one_set {genv : Asm.genv} {fn : Asm.Function}
    (res : mreg) (rd : Asm.preg) (i : Asm.Instruction)
    (k : Asm.code) (rs : Asm.regset) (m : Mem) (v w : Val)
    (hpreg : Asm.preg_of res = rd) (hvalue : v = w)
    (hexec : Asm.exec_instr genv fn i rs m =
      .Next (Asm.nextinstr (Asm.Pregmap.set rd w rs)) m) :
    ∃ rs',
      exec_straight genv fn (i :: k) rs m k rs' m ∧
      Val.lessdef v (rs' (Asm.preg_of res)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of res →
        rs' r = rs r := by
  have hdata : Asm.data_preg rd = true := by
    rw [← hpreg]
    exact preg_of_data res
  obtain ⟨rs', hrun, hresult, hpres⟩ :=
    exec_one_set_correct i k rs m rd w hdata hexec
  refine ⟨rs', hrun, ?_, ?_⟩
  · subst v
    rw [hpreg, hresult]
    exact .lessdef_refl _
  · intro r hdata' hne
    exact hpres r hdata' (by simpa [hpreg] using hne)

private theorem finish_one_nf_set {genv : Asm.genv} {fn : Asm.Function}
    (res : mreg) (rd : Asm.preg) (i : Asm.Instruction)
    (k : Asm.code) (rs : Asm.regset) (m : Mem) (v w : Val)
    (hpreg : Asm.preg_of res = rd) (hvalue : v = w)
    (hexec : Asm.exec_instr genv fn i rs m =
      .Next (Asm.nextinstr_nf (Asm.Pregmap.set rd w rs)) m) :
    ∃ rs',
      exec_straight genv fn (i :: k) rs m k rs' m ∧
      Val.lessdef v (rs' (Asm.preg_of res)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of res →
        rs' r = rs r := by
  have hdata : Asm.data_preg rd = true := by
    rw [← hpreg]
    exact preg_of_data res
  obtain ⟨rs', hrun, hresult, hpres⟩ :=
    exec_one_nf_set_correct i k rs m rd w hdata hexec
  refine ⟨rs', hrun, ?_, ?_⟩
  · subst v
    rw [hpreg, hresult]
    exact .lessdef_refl _
  · intro r hdata' hne
    exact hpres r hdata' (by simpa [hpreg] using hne)

private theorem one_ireg_pipeline {genv : Asm.genv} {fn : Asm.Function}
    (res : mreg) (mk : Asm.ireg → Asm.Instruction)
    (w : Asm.ireg → Val) (k code : Asm.code)
    (rs : Asm.regset) (m : Mem) (v : Val)
    (htrans : (do
      let rd ← Asmgen.ireg_of res
      return mk rd :: k) = .ok code)
    (hvalue : ∀ rd, Asm.preg_of res = .IR rd → v = w rd)
    (hexec : ∀ rd, Asm.exec_instr genv fn (mk rd) rs m =
      .Next (Asm.nextinstr (Asm.Pregmap.set (.IR rd) (w rd) rs)) m) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      Val.lessdef v (rs' (Asm.preg_of res)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of res →
        rs' r = rs r := by
  obtain ⟨rd, hrd, hcode⟩ := Res.bind_inversion htrans
  simp only [pure, Res.ok.injEq] at hcode
  subst code
  have hpreg := ireg_of_eq hrd
  exact finish_one_set res (.IR rd) (mk rd) k rs m v (w rd)
    hpreg (hvalue rd hpreg) (hexec rd)

private theorem one_nf_ireg_pipeline {genv : Asm.genv}
    {fn : Asm.Function} (res : mreg) (mk : Asm.ireg → Asm.Instruction)
    (w : Asm.ireg → Val) (k code : Asm.code)
    (rs : Asm.regset) (m : Mem) (v : Val)
    (htrans : (do
      let rd ← Asmgen.ireg_of res
      return mk rd :: k) = .ok code)
    (hvalue : ∀ rd, Asm.preg_of res = .IR rd → v = w rd)
    (hexec : ∀ rd, Asm.exec_instr genv fn (mk rd) rs m =
      .Next (Asm.nextinstr_nf
        (Asm.Pregmap.set (.IR rd) (w rd) rs)) m) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      Val.lessdef v (rs' (Asm.preg_of res)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of res →
        rs' r = rs r := by
  obtain ⟨rd, hrd, hcode⟩ := Res.bind_inversion htrans
  simp only [pure, Res.ok.injEq] at hcode
  subst code
  have hpreg := ireg_of_eq hrd
  exact finish_one_nf_set res (.IR rd) (mk rd) k rs m v (w rd)
    hpreg (hvalue rd hpreg) (hexec rd)

private theorem one_freg_pipeline {genv : Asm.genv} {fn : Asm.Function}
    (res : mreg) (mk : Asm.freg → Asm.Instruction)
    (w : Asm.freg → Val) (k code : Asm.code)
    (rs : Asm.regset) (m : Mem) (v : Val)
    (htrans : (do
      let rd ← Asmgen.freg_of res
      return mk rd :: k) = .ok code)
    (hvalue : ∀ rd, Asm.preg_of res = .FR rd → v = w rd)
    (hexec : ∀ rd, Asm.exec_instr genv fn (mk rd) rs m =
      .Next (Asm.nextinstr (Asm.Pregmap.set (.FR rd) (w rd) rs)) m) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      Val.lessdef v (rs' (Asm.preg_of res)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of res →
        rs' r = rs r := by
  obtain ⟨rd, hrd, hcode⟩ := Res.bind_inversion htrans
  simp only [pure, Res.ok.injEq] at hcode
  subst code
  have hpreg := freg_of_eq hrd
  exact finish_one_set res (.FR rd) (mk rd) k rs m v (w rd)
    hpreg (hvalue rd hpreg) (hexec rd)

private theorem one_nf_freg_pipeline {genv : Asm.genv}
    {fn : Asm.Function} (res : mreg) (mk : Asm.freg → Asm.Instruction)
    (w : Asm.freg → Val) (k code : Asm.code)
    (rs : Asm.regset) (m : Mem) (v : Val)
    (htrans : (do
      let rd ← Asmgen.freg_of res
      return mk rd :: k) = .ok code)
    (hvalue : ∀ rd, Asm.preg_of res = .FR rd → v = w rd)
    (hexec : ∀ rd, Asm.exec_instr genv fn (mk rd) rs m =
      .Next (Asm.nextinstr_nf
        (Asm.Pregmap.set (.FR rd) (w rd) rs)) m) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      Val.lessdef v (rs' (Asm.preg_of res)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of res →
        rs' r = rs r := by
  obtain ⟨rd, hrd, hcode⟩ := Res.bind_inversion htrans
  simp only [pure, Res.ok.injEq] at hcode
  subst code
  have hpreg := freg_of_eq hrd
  exact finish_one_nf_set res (.FR rd) (mk rd) k rs m v (w rd)
    hpreg (hvalue rd hpreg) (hexec rd)

private theorem two_nf_ireg_pipeline {genv : Asm.genv}
    {fn : Asm.Function} (res src : mreg)
    (mk : Asm.ireg → Asm.ireg → Asm.Instruction)
    (w : Asm.ireg → Asm.ireg → Val) (k code : Asm.code)
    (rs : Asm.regset) (m : Mem) (v : Val)
    (htrans : (do
      let rd ← Asmgen.ireg_of res
      let r₂ ← Asmgen.ireg_of src
      return mk rd r₂ :: k) = .ok code)
    (hvalue : ∀ rd r₂, Asm.preg_of res = .IR rd →
      Asm.preg_of src = .IR r₂ → v = w rd r₂)
    (hexec : ∀ rd r₂, Asm.exec_instr genv fn (mk rd r₂) rs m =
      .Next (Asm.nextinstr_nf
        (Asm.Pregmap.set (.IR rd) (w rd r₂) rs)) m) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      Val.lessdef v (rs' (Asm.preg_of res)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of res →
        rs' r = rs r := by
  obtain ⟨rd, hrd, hrest⟩ := Res.bind_inversion htrans
  obtain ⟨r₂, hr₂, hcode⟩ := Res.bind_inversion hrest
  simp only [pure, Res.ok.injEq] at hcode
  subst code
  have hpreg := ireg_of_eq hrd
  have hsrc := ireg_of_eq hr₂
  exact finish_one_nf_set res (.IR rd) (mk rd r₂) k rs m v (w rd r₂)
    hpreg (hvalue rd r₂ hpreg hsrc) (hexec rd r₂)

private theorem two_ireg_pipeline {genv : Asm.genv}
    {fn : Asm.Function} (res src : mreg)
    (mk : Asm.ireg → Asm.ireg → Asm.Instruction)
    (w : Asm.ireg → Asm.ireg → Val) (k code : Asm.code)
    (rs : Asm.regset) (m : Mem) (v : Val)
    (htrans : (do
      let rd ← Asmgen.ireg_of res
      let r₂ ← Asmgen.ireg_of src
      return mk rd r₂ :: k) = .ok code)
    (hvalue : ∀ rd r₂, Asm.preg_of res = .IR rd →
      Asm.preg_of src = .IR r₂ → v = w rd r₂)
    (hexec : ∀ rd r₂, Asm.exec_instr genv fn (mk rd r₂) rs m =
      .Next (Asm.nextinstr
        (Asm.Pregmap.set (.IR rd) (w rd r₂) rs)) m) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      Val.lessdef v (rs' (Asm.preg_of res)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of res →
        rs' r = rs r := by
  obtain ⟨rd, hrd, hrest⟩ := Res.bind_inversion htrans
  obtain ⟨r₂, hr₂, hcode⟩ := Res.bind_inversion hrest
  simp only [pure, Res.ok.injEq] at hcode
  subst code
  have hpreg := ireg_of_eq hrd
  have hsrc := ireg_of_eq hr₂
  exact finish_one_set res (.IR rd) (mk rd r₂) k rs m v (w rd r₂)
    hpreg (hvalue rd r₂ hpreg hsrc) (hexec rd r₂)

private theorem two_freg_pipeline {genv : Asm.genv} {fn : Asm.Function}
    (res src : mreg) (mk : Asm.freg → Asm.freg → Asm.Instruction)
    (w : Asm.freg → Asm.freg → Val) (k code : Asm.code)
    (rs : Asm.regset) (m : Mem) (v : Val)
    (htrans : (do
      let rd ← Asmgen.freg_of res
      let r₂ ← Asmgen.freg_of src
      return mk rd r₂ :: k) = .ok code)
    (hvalue : ∀ rd r₂, Asm.preg_of res = .FR rd →
      Asm.preg_of src = .FR r₂ → v = w rd r₂)
    (hexec : ∀ rd r₂, Asm.exec_instr genv fn (mk rd r₂) rs m =
      .Next (Asm.nextinstr
        (Asm.Pregmap.set (.FR rd) (w rd r₂) rs)) m) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      Val.lessdef v (rs' (Asm.preg_of res)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of res →
        rs' r = rs r := by
  obtain ⟨rd, hrd, hrest⟩ := Res.bind_inversion htrans
  obtain ⟨r₂, hr₂, hcode⟩ := Res.bind_inversion hrest
  simp only [pure, Res.ok.injEq] at hcode
  subst code
  have hpreg := freg_of_eq hrd
  have hsrc := freg_of_eq hr₂
  exact finish_one_set res (.FR rd) (mk rd r₂) k rs m v (w rd r₂)
    hpreg (hvalue rd r₂ hpreg hsrc) (hexec rd r₂)

private abbrev OpCorrect (genv : Asm.genv) (fn : Asm.Function)
    (op : Operation) (args : List mreg) (res : mreg)
    (k code : Asm.code) (rs : Asm.regset) (m : Mem) (v : Val) : Prop :=
  Asmgen.transl_op op args res k = .ok code →
  eval_operation genv (rs (.IR .RSP)) op
      ((args.map Asm.preg_of).map rs) m = some v →
  ∃ rs',
    exec_straight genv fn code rs m k rs' m ∧
    Val.lessdef v (rs' (Asm.preg_of res)) ∧
    ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of res →
      preg_notin r (destroyed_by_op op) → rs' r = rs r

private inductive PlainIntUnary where
  | neg
  | mulImm (n : Int32)
  | andImm (n : Int32)
  | orImm (n : Int32)
  | xorImm (n : Int32)
  | not
  | shlImm (n : Int32)
  | shrImm (n : Int32)
  | shruImm (n : Int32)
  | rorImm (n : Int32)

private def PlainIntUnary.operation : PlainIntUnary → Operation
  | .neg => .Oneg
  | .mulImm n => .Omulimm n
  | .andImm n => .Oandimm n
  | .orImm n => .Oorimm n
  | .xorImm n => .Oxorimm n
  | .not => .Onot
  | .shlImm n => .Oshlimm n
  | .shrImm n => .Oshrimm n
  | .shruImm n => .Oshruimm n
  | .rorImm n => .Ororimm n

private def PlainIntUnary.instr (op : PlainIntUnary) (rd : Asm.ireg) :
    Asm.Instruction :=
  match op with
  | .neg => .Pnegl rd
  | .mulImm n => .Pimull_ri rd n
  | .andImm n => .Pandl_ri rd n
  | .orImm n => .Porl_ri rd n
  | .xorImm n => .Pxorl_ri rd n
  | .not => .Pnotl rd
  | .shlImm n => .Psall_ri rd n
  | .shrImm n => .Psarl_ri rd n
  | .shruImm n => .Pshrl_ri rd n
  | .rorImm n => .Prorl_ri rd n

private def PlainIntUnary.eval (op : PlainIntUnary) (v : Val) : Val :=
  match op with
  | .neg => Val.neg v
  | .mulImm n => Val.mul v (.Vint n)
  | .andImm n => Val.and v (.Vint n)
  | .orImm n => Val.or v (.Vint n)
  | .xorImm n => Val.xor v (.Vint n)
  | .not => Val.notint v
  | .shlImm n => Val.shl v (.Vint n)
  | .shrImm n => Val.shr v (.Vint n)
  | .shruImm n => Val.shru v (.Vint n)
  | .rorImm n => Val.ror v (.Vint n)

private theorem PlainIntUnary.transl_nil (op : PlainIntUnary)
    (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [] res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem PlainIntUnary.transl_many (op : PlainIntUnary)
    (a b : mreg) (rest : List mreg) (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation (a :: b :: rest) res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem PlainIntUnary.transl_one (op : PlainIntUnary)
    (a res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [a] res k =
      if a = res then (do
        let rd ← Asmgen.ireg_of res
        return op.instr rd :: k)
      else Res.assertionFailed := by
  cases op <;> rfl

private theorem PlainIntUnary.eval_nil {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainIntUnary) (m : Mem) :
    eval_operation genv sp op.operation [] m = none := by
  cases op <;> rfl

private theorem PlainIntUnary.eval_many {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainIntUnary)
    (x y : Val) (rest : List Val) (m : Mem) :
    eval_operation genv sp op.operation (x :: y :: rest) m = none := by
  cases op <;> rfl

private theorem PlainIntUnary.eval_one {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainIntUnary)
    (x : Val) (m : Mem) :
    eval_operation genv sp op.operation [x] m = some (op.eval x) := by
  cases op <;> rfl

private theorem PlainIntUnary.exec {genv : Asm.genv} (fn : Asm.Function)
    (op : PlainIntUnary) (rd : Asm.ireg) (rs : Asm.regset) (m : Mem) :
    Asm.exec_instr genv fn (op.instr rd) rs m =
      .Next (Asm.nextinstr_nf
        (Asm.Pregmap.set (.IR rd) (op.eval (rs (.IR rd))) rs)) m := by
  cases op <;> rfl

private theorem plain_int_unary_correct {genv : Asm.genv}
    {fn : Asm.Function} (op : PlainIntUnary) (args : List mreg)
    (res : mreg) (k code : Asm.code) (rs : Asm.regset) (m : Mem)
    (v : Val) : OpCorrect genv fn op.operation args res k code rs m v := by
  intro htrans heval
  cases args with
  | nil =>
      simp only [List.map] at heval
      rw [op.eval_nil] at heval
      contradiction
  | cons a rest =>
      cases rest with
      | cons b rest =>
          simp only [List.map] at heval
          rw [op.eval_many] at heval
          contradiction
      | nil =>
          rw [op.transl_one] at htrans
          simp only [List.map] at heval
          rw [op.eval_one] at heval
          by_cases ha : a = res
          · rw [if_pos ha] at htrans
            subst a
            have hv : v = op.eval (rs (Asm.preg_of res)) :=
              (Option.some.inj heval).symm
            obtain ⟨rs', hrun, hresult, hpres⟩ :=
              one_nf_ireg_pipeline res op.instr
                (fun rd => op.eval (rs (.IR rd))) k code rs m v htrans
                (fun rd hp => by
                  calc
                    v = op.eval (rs (Asm.preg_of res)) := hv
                    _ = op.eval (rs (.IR rd)) := by rw [hp])
                (fun rd => op.exec fn rd rs m)
            exact ⟨rs', hrun, hresult, fun r hd hn _ => hpres r hd hn⟩
          · rw [if_neg ha] at htrans
            simp [Res.assertionFailed] at htrans

private inductive PlainLongUnary where
  | neg
  | addImm (n : Int64)
  | mulImm (n : Int64)
  | andImm (n : Int64)
  | orImm (n : Int64)
  | xorImm (n : Int64)
  | not
  | shlImm (n : Int32)
  | shrImm (n : Int32)
  | shruImm (n : Int32)
  | rorImm (n : Int32)

private def PlainLongUnary.operation : PlainLongUnary → Operation
  | .neg => .Onegl
  | .addImm n => .Oaddlimm n
  | .mulImm n => .Omullimm n
  | .andImm n => .Oandlimm n
  | .orImm n => .Oorlimm n
  | .xorImm n => .Oxorlimm n
  | .not => .Onotl
  | .shlImm n => .Oshllimm n
  | .shrImm n => .Oshrlimm n
  | .shruImm n => .Oshrluimm n
  | .rorImm n => .Ororlimm n

private def PlainLongUnary.instr (op : PlainLongUnary) (rd : Asm.ireg) :
    Asm.Instruction :=
  match op with
  | .neg => .Pnegq rd
  | .addImm n => .Paddq_ri rd n
  | .mulImm n => .Pimulq_ri rd n
  | .andImm n => .Pandq_ri rd n
  | .orImm n => .Porq_ri rd n
  | .xorImm n => .Pxorq_ri rd n
  | .not => .Pnotq rd
  | .shlImm n => .Psalq_ri rd n
  | .shrImm n => .Psarq_ri rd n
  | .shruImm n => .Pshrq_ri rd n
  | .rorImm n => .Prorq_ri rd n

private def PlainLongUnary.eval (op : PlainLongUnary) (v : Val) : Val :=
  match op with
  | .neg => Val.negl v
  | .addImm n => Val.addl v (.Vlong n)
  | .mulImm n => Val.mull v (.Vlong n)
  | .andImm n => Val.andl v (.Vlong n)
  | .orImm n => Val.orl v (.Vlong n)
  | .xorImm n => Val.xorl v (.Vlong n)
  | .not => Val.notl v
  | .shlImm n => Val.shll v (.Vint n)
  | .shrImm n => Val.shrl v (.Vint n)
  | .shruImm n => Val.shrlu v (.Vint n)
  | .rorImm n => Val.rorl v (.Vint n)

private theorem PlainLongUnary.transl_nil (op : PlainLongUnary)
    (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [] res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem PlainLongUnary.transl_many (op : PlainLongUnary)
    (a b : mreg) (rest : List mreg) (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation (a :: b :: rest) res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem PlainLongUnary.transl_one (op : PlainLongUnary)
    (a res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [a] res k =
      if a = res then (do
        let rd ← Asmgen.ireg_of res
        return op.instr rd :: k)
      else Res.assertionFailed := by
  cases op <;> rfl

private theorem PlainLongUnary.eval_nil {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainLongUnary) (m : Mem) :
    eval_operation genv sp op.operation [] m = none := by
  cases op <;> rfl

private theorem PlainLongUnary.eval_many {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainLongUnary)
    (x y : Val) (rest : List Val) (m : Mem) :
    eval_operation genv sp op.operation (x :: y :: rest) m = none := by
  cases op <;> rfl

private theorem PlainLongUnary.eval_one {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainLongUnary)
    (x : Val) (m : Mem) :
    eval_operation genv sp op.operation [x] m = some (op.eval x) := by
  cases op <;> rfl

private theorem PlainLongUnary.exec {genv : Asm.genv} (fn : Asm.Function)
    (op : PlainLongUnary) (rd : Asm.ireg) (rs : Asm.regset) (m : Mem) :
    Asm.exec_instr genv fn (op.instr rd) rs m =
      .Next (Asm.nextinstr_nf
        (Asm.Pregmap.set (.IR rd) (op.eval (rs (.IR rd))) rs)) m := by
  cases op <;> rfl

private theorem plain_long_unary_correct {genv : Asm.genv}
    {fn : Asm.Function} (op : PlainLongUnary) (args : List mreg)
    (res : mreg) (k code : Asm.code) (rs : Asm.regset) (m : Mem)
    (v : Val) : OpCorrect genv fn op.operation args res k code rs m v := by
  intro htrans heval
  cases args with
  | nil =>
      simp only [List.map] at heval
      rw [op.eval_nil] at heval
      contradiction
  | cons a rest =>
      cases rest with
      | cons b rest =>
          simp only [List.map] at heval
          rw [op.eval_many] at heval
          contradiction
      | nil =>
          rw [op.transl_one] at htrans
          simp only [List.map] at heval
          rw [op.eval_one] at heval
          by_cases ha : a = res
          · rw [if_pos ha] at htrans
            subst a
            have hv : v = op.eval (rs (Asm.preg_of res)) :=
              (Option.some.inj heval).symm
            obtain ⟨rs', hrun, hresult, hpres⟩ :=
              one_nf_ireg_pipeline res op.instr
                (fun rd => op.eval (rs (.IR rd))) k code rs m v htrans
                (fun rd hp => by
                  calc
                    v = op.eval (rs (Asm.preg_of res)) := hv
                    _ = op.eval (rs (.IR rd)) := by rw [hp])
                (fun rd => op.exec fn rd rs m)
            exact ⟨rs', hrun, hresult, fun r hd hn _ => hpres r hd hn⟩
          · rw [if_neg ha] at htrans
            simp [Res.assertionFailed] at htrans

private inductive PlainIntBinary where
  | sub | mul | and | or | xor
  | shld (n : Int32)

private def PlainIntBinary.operation : PlainIntBinary → Operation
  | .sub => .Osub
  | .mul => .Omul
  | .and => .Oand
  | .or => .Oor
  | .xor => .Oxor
  | .shld n => .Oshldimm n

private def PlainIntBinary.instr (op : PlainIntBinary)
    (rd r₂ : Asm.ireg) : Asm.Instruction :=
  match op with
  | .sub => .Psubl_rr rd r₂
  | .mul => .Pimull_rr rd r₂
  | .and => .Pandl_rr rd r₂
  | .or => .Porl_rr rd r₂
  | .xor => .Pxorl_rr rd r₂
  | .shld n => .Pshld_ri rd r₂ n

private def PlainIntBinary.eval (op : PlainIntBinary) (x y : Val) : Val :=
  match op with
  | .sub => Val.sub x y
  | .mul => Val.mul x y
  | .and => Val.and x y
  | .or => Val.or x y
  | .xor => Val.xor x y
  | .shld n =>
      Val.or (Val.shl x (.Vint n))
        (Val.shru y (.Vint (I32.sub I32.iwordsize n)))

private theorem PlainIntBinary.transl_nil (op : PlainIntBinary)
    (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [] res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem PlainIntBinary.transl_one (op : PlainIntBinary)
    (a res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [a] res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem PlainIntBinary.transl_many (op : PlainIntBinary)
    (a b c : mreg) (rest : List mreg) (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation (a :: b :: c :: rest) res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem PlainIntBinary.transl_two (op : PlainIntBinary)
    (a b res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [a, b] res k =
      if a = res then (do
        let rd ← Asmgen.ireg_of res
        let r₂ ← Asmgen.ireg_of b
        return op.instr rd r₂ :: k)
      else Res.assertionFailed := by
  cases op <;> rfl

private theorem PlainIntBinary.eval_nil {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainIntBinary) (m : Mem) :
    eval_operation genv sp op.operation [] m = none := by
  cases op <;> rfl

private theorem PlainIntBinary.eval_one {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainIntBinary)
    (x : Val) (m : Mem) :
    eval_operation genv sp op.operation [x] m = none := by
  cases op <;> rfl

private theorem PlainIntBinary.eval_many {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainIntBinary)
    (x y z : Val) (rest : List Val) (m : Mem) :
    eval_operation genv sp op.operation (x :: y :: z :: rest) m = none := by
  cases op <;> rfl

private theorem PlainIntBinary.eval_two {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainIntBinary)
    (x y : Val) (m : Mem) :
    eval_operation genv sp op.operation [x, y] m = some (op.eval x y) := by
  cases op <;> rfl

private theorem PlainIntBinary.exec {genv : Asm.genv} (fn : Asm.Function)
    (op : PlainIntBinary) (rd r₂ : Asm.ireg)
    (rs : Asm.regset) (m : Mem) :
    Asm.exec_instr genv fn (op.instr rd r₂) rs m =
      .Next (Asm.nextinstr_nf
        (Asm.Pregmap.set (.IR rd)
          (op.eval (rs (.IR rd)) (rs (.IR r₂))) rs)) m := by
  cases op <;> rfl

private theorem plain_int_binary_correct {genv : Asm.genv}
    {fn : Asm.Function} (op : PlainIntBinary) (args : List mreg)
    (res : mreg) (k code : Asm.code) (rs : Asm.regset) (m : Mem)
    (v : Val) : OpCorrect genv fn op.operation args res k code rs m v := by
  intro htrans heval
  cases args with
  | nil =>
      simp only [List.map] at heval
      rw [op.eval_nil] at heval
      contradiction
  | cons a rest =>
      cases rest with
      | nil =>
          simp only [List.map] at heval
          rw [op.eval_one] at heval
          contradiction
      | cons b rest =>
          cases rest with
          | cons c rest =>
              simp only [List.map] at heval
              rw [op.eval_many] at heval
              contradiction
          | nil =>
              rw [op.transl_two] at htrans
              simp only [List.map] at heval
              rw [op.eval_two] at heval
              by_cases ha : a = res
              · rw [if_pos ha] at htrans
                subst a
                have hv : v =
                    op.eval (rs (Asm.preg_of res)) (rs (Asm.preg_of b)) :=
                  (Option.some.inj heval).symm
                obtain ⟨rs', hrun, hresult, hpres⟩ :=
                  two_nf_ireg_pipeline res b op.instr
                    (fun rd r₂ => op.eval (rs (.IR rd)) (rs (.IR r₂)))
                    k code rs m v htrans
                    (fun rd r₂ hp hs => by
                      calc
                        v = op.eval (rs (Asm.preg_of res))
                            (rs (Asm.preg_of b)) := hv
                        _ = op.eval (rs (.IR rd)) (rs (.IR r₂)) := by
                          rw [hp, hs])
                    (fun rd r₂ => op.exec fn rd r₂ rs m)
                exact ⟨rs', hrun, hresult,
                  fun r hd hn _ => hpres r hd hn⟩
              · rw [if_neg ha] at htrans
                simp [Res.assertionFailed] at htrans

private inductive PlainLongBinary where
  | sub | mul | and | or | xor

private def PlainLongBinary.operation : PlainLongBinary → Operation
  | .sub => .Osubl
  | .mul => .Omull
  | .and => .Oandl
  | .or => .Oorl
  | .xor => .Oxorl

private def PlainLongBinary.instr (op : PlainLongBinary)
    (rd r₂ : Asm.ireg) : Asm.Instruction :=
  match op with
  | .sub => .Psubq_rr rd r₂
  | .mul => .Pimulq_rr rd r₂
  | .and => .Pandq_rr rd r₂
  | .or => .Porq_rr rd r₂
  | .xor => .Pxorq_rr rd r₂

private def PlainLongBinary.eval (op : PlainLongBinary) (x y : Val) : Val :=
  match op with
  | .sub => Val.subl x y
  | .mul => Val.mull x y
  | .and => Val.andl x y
  | .or => Val.orl x y
  | .xor => Val.xorl x y

private theorem PlainLongBinary.transl_nil (op : PlainLongBinary)
    (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [] res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem PlainLongBinary.transl_one (op : PlainLongBinary)
    (a res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [a] res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem PlainLongBinary.transl_many (op : PlainLongBinary)
    (a b c : mreg) (rest : List mreg) (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation (a :: b :: c :: rest) res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem PlainLongBinary.transl_two (op : PlainLongBinary)
    (a b res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [a, b] res k =
      if a = res then (do
        let rd ← Asmgen.ireg_of res
        let r₂ ← Asmgen.ireg_of b
        return op.instr rd r₂ :: k)
      else Res.assertionFailed := by
  cases op <;> rfl

private theorem PlainLongBinary.eval_nil {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainLongBinary) (m : Mem) :
    eval_operation genv sp op.operation [] m = none := by
  cases op <;> rfl

private theorem PlainLongBinary.eval_one {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainLongBinary)
    (x : Val) (m : Mem) :
    eval_operation genv sp op.operation [x] m = none := by
  cases op <;> rfl

private theorem PlainLongBinary.eval_many {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainLongBinary)
    (x y z : Val) (rest : List Val) (m : Mem) :
    eval_operation genv sp op.operation (x :: y :: z :: rest) m = none := by
  cases op <;> rfl

private theorem PlainLongBinary.eval_two {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainLongBinary)
    (x y : Val) (m : Mem) :
    eval_operation genv sp op.operation [x, y] m = some (op.eval x y) := by
  cases op <;> rfl

private theorem PlainLongBinary.exec {genv : Asm.genv} (fn : Asm.Function)
    (op : PlainLongBinary) (rd r₂ : Asm.ireg)
    (rs : Asm.regset) (m : Mem) :
    Asm.exec_instr genv fn (op.instr rd r₂) rs m =
      .Next (Asm.nextinstr_nf
        (Asm.Pregmap.set (.IR rd)
          (op.eval (rs (.IR rd)) (rs (.IR r₂))) rs)) m := by
  cases op <;> rfl

private theorem plain_long_binary_correct {genv : Asm.genv}
    {fn : Asm.Function} (op : PlainLongBinary) (args : List mreg)
    (res : mreg) (k code : Asm.code) (rs : Asm.regset) (m : Mem)
    (v : Val) : OpCorrect genv fn op.operation args res k code rs m v := by
  intro htrans heval
  cases args with
  | nil =>
      simp only [List.map] at heval
      rw [op.eval_nil] at heval
      contradiction
  | cons a rest =>
      cases rest with
      | nil =>
          simp only [List.map] at heval
          rw [op.eval_one] at heval
          contradiction
      | cons b rest =>
          cases rest with
          | cons c rest =>
              simp only [List.map] at heval
              rw [op.eval_many] at heval
              contradiction
          | nil =>
              rw [op.transl_two] at htrans
              simp only [List.map] at heval
              rw [op.eval_two] at heval
              by_cases ha : a = res
              · rw [if_pos ha] at htrans
                subst a
                have hv : v =
                    op.eval (rs (Asm.preg_of res)) (rs (Asm.preg_of b)) :=
                  (Option.some.inj heval).symm
                obtain ⟨rs', hrun, hresult, hpres⟩ :=
                  two_nf_ireg_pipeline res b op.instr
                    (fun rd r₂ => op.eval (rs (.IR rd)) (rs (.IR r₂)))
                    k code rs m v htrans
                    (fun rd r₂ hp hs => by
                      calc
                        v = op.eval (rs (Asm.preg_of res))
                            (rs (Asm.preg_of b)) := hv
                        _ = op.eval (rs (.IR rd)) (rs (.IR r₂)) := by
                          rw [hp, hs])
                    (fun rd r₂ => op.exec fn rd r₂ rs m)
                exact ⟨rs', hrun, hresult,
                  fun r hd hn _ => hpres r hd hn⟩
              · rw [if_neg ha] at htrans
                simp [Res.assertionFailed] at htrans

private inductive RegisterShift where
  | shl | shr | shru | shll | shrl | shrlu

private def RegisterShift.operation : RegisterShift → Operation
  | .shl => .Oshl
  | .shr => .Oshr
  | .shru => .Oshru
  | .shll => .Oshll
  | .shrl => .Oshrl
  | .shrlu => .Oshrlu

private def RegisterShift.instr (op : RegisterShift)
    (rd : Asm.ireg) : Asm.Instruction :=
  match op with
  | .shl => .Psall_rcl rd
  | .shr => .Psarl_rcl rd
  | .shru => .Pshrl_rcl rd
  | .shll => .Psalq_rcl rd
  | .shrl => .Psarq_rcl rd
  | .shrlu => .Pshrq_rcl rd

private def RegisterShift.eval (op : RegisterShift) (x y : Val) : Val :=
  match op with
  | .shl => Val.shl x y
  | .shr => Val.shr x y
  | .shru => Val.shru x y
  | .shll => Val.shll x y
  | .shrl => Val.shrl x y
  | .shrlu => Val.shrlu x y

private theorem RegisterShift.transl_nil (op : RegisterShift)
    (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [] res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem RegisterShift.transl_one (op : RegisterShift)
    (a res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [a] res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem RegisterShift.transl_many (op : RegisterShift)
    (a b c : mreg) (rest : List mreg) (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation (a :: b :: c :: rest) res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem RegisterShift.transl_two (op : RegisterShift)
    (a b res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [a, b] res k =
      if a = res then
        if b = .CX then (do
          let rd ← Asmgen.ireg_of res
          return op.instr rd :: k)
        else Res.assertionFailed
      else Res.assertionFailed := by
  cases op <;> rfl

private theorem RegisterShift.eval_nil {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : RegisterShift) (m : Mem) :
    eval_operation genv sp op.operation [] m = none := by
  cases op <;> rfl

private theorem RegisterShift.eval_one {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : RegisterShift)
    (x : Val) (m : Mem) :
    eval_operation genv sp op.operation [x] m = none := by
  cases op <;> rfl

private theorem RegisterShift.eval_many {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : RegisterShift)
    (x y z : Val) (rest : List Val) (m : Mem) :
    eval_operation genv sp op.operation (x :: y :: z :: rest) m = none := by
  cases op <;> rfl

private theorem RegisterShift.eval_two {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : RegisterShift)
    (x y : Val) (m : Mem) :
    eval_operation genv sp op.operation [x, y] m = some (op.eval x y) := by
  cases op <;> rfl

private theorem RegisterShift.exec {genv : Asm.genv} (fn : Asm.Function)
    (op : RegisterShift) (rd : Asm.ireg) (rs : Asm.regset) (m : Mem) :
    Asm.exec_instr genv fn (op.instr rd) rs m =
      .Next (Asm.nextinstr_nf
        (Asm.Pregmap.set (.IR rd)
          (op.eval (rs (.IR rd)) (rs (.IR .RCX))) rs)) m := by
  cases op <;> rfl

private theorem register_shift_correct {genv : Asm.genv}
    {fn : Asm.Function} (op : RegisterShift) (args : List mreg)
    (res : mreg) (k code : Asm.code) (rs : Asm.regset) (m : Mem)
    (v : Val) : OpCorrect genv fn op.operation args res k code rs m v := by
  intro htrans heval
  cases args with
  | nil =>
      simp only [List.map] at heval
      rw [op.eval_nil] at heval
      contradiction
  | cons a rest =>
      cases rest with
      | nil =>
          simp only [List.map] at heval
          rw [op.eval_one] at heval
          contradiction
      | cons b rest =>
          cases rest with
          | cons c rest =>
              simp only [List.map] at heval
              rw [op.eval_many] at heval
              contradiction
          | nil =>
              rw [op.transl_two] at htrans
              simp only [List.map] at heval
              rw [op.eval_two] at heval
              by_cases ha : a = res
              · rw [if_pos ha] at htrans
                by_cases hb : b = .CX
                · rw [if_pos hb] at htrans
                  subst a
                  subst b
                  have hv : v = op.eval (rs (Asm.preg_of res))
                      (rs (Asm.preg_of .CX)) :=
                    (Option.some.inj heval).symm
                  obtain ⟨rs', hrun, hresult, hpres⟩ :=
                    one_nf_ireg_pipeline res op.instr
                      (fun rd => op.eval (rs (.IR rd)) (rs (.IR .RCX)))
                      k code rs m v htrans
                      (fun rd hp => by
                        calc
                          v = op.eval (rs (Asm.preg_of res))
                              (rs (Asm.preg_of .CX)) := hv
                          _ = op.eval (rs (.IR rd)) (rs (.IR .RCX)) := by
                            rw [hp]
                            rfl)
                      (fun rd => op.exec fn rd rs m)
                  exact ⟨rs', hrun, hresult,
                    fun r hd hn _ => hpres r hd hn⟩
                · rw [if_neg hb] at htrans
                  simp [Res.assertionFailed] at htrans
              · rw [if_neg ha] at htrans
                simp [Res.assertionFailed] at htrans

private inductive PlainFloatUnary where
  | neg | abs | negSingle | absSingle

private def PlainFloatUnary.operation : PlainFloatUnary → Operation
  | .neg => .Onegf
  | .abs => .Oabsf
  | .negSingle => .Onegfs
  | .absSingle => .Oabsfs

private def PlainFloatUnary.instr (op : PlainFloatUnary)
    (rd : Asm.freg) : Asm.Instruction :=
  match op with
  | .neg => .Pnegd rd
  | .abs => .Pabsd rd
  | .negSingle => .Pnegs rd
  | .absSingle => .Pabss rd

private def PlainFloatUnary.eval (op : PlainFloatUnary) (x : Val) : Val :=
  match op with
  | .neg => Val.negf x
  | .abs => Val.absf x
  | .negSingle => Val.negfs x
  | .absSingle => Val.absfs x

private theorem PlainFloatUnary.transl_nil (op : PlainFloatUnary)
    (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [] res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem PlainFloatUnary.transl_many (op : PlainFloatUnary)
    (a b : mreg) (rest : List mreg) (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation (a :: b :: rest) res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem PlainFloatUnary.transl_one (op : PlainFloatUnary)
    (a res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [a] res k =
      if a = res then (do
        let rd ← Asmgen.freg_of res
        return op.instr rd :: k)
      else Res.assertionFailed := by
  cases op <;> rfl

private theorem PlainFloatUnary.eval_nil {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainFloatUnary) (m : Mem) :
    eval_operation genv sp op.operation [] m = none := by
  cases op <;> rfl

private theorem PlainFloatUnary.eval_many {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainFloatUnary)
    (x y : Val) (rest : List Val) (m : Mem) :
    eval_operation genv sp op.operation (x :: y :: rest) m = none := by
  cases op <;> rfl

private theorem PlainFloatUnary.eval_one {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainFloatUnary)
    (x : Val) (m : Mem) :
    eval_operation genv sp op.operation [x] m = some (op.eval x) := by
  cases op <;> rfl

private theorem PlainFloatUnary.exec {genv : Asm.genv} (fn : Asm.Function)
    (op : PlainFloatUnary) (rd : Asm.freg) (rs : Asm.regset) (m : Mem) :
    Asm.exec_instr genv fn (op.instr rd) rs m =
      .Next (Asm.nextinstr
        (Asm.Pregmap.set (.FR rd) (op.eval (rs (.FR rd))) rs)) m := by
  cases op <;> rfl

private theorem plain_float_unary_correct {genv : Asm.genv}
    {fn : Asm.Function} (op : PlainFloatUnary) (args : List mreg)
    (res : mreg) (k code : Asm.code) (rs : Asm.regset) (m : Mem)
    (v : Val) : OpCorrect genv fn op.operation args res k code rs m v := by
  intro htrans heval
  cases args with
  | nil =>
      simp only [List.map] at heval
      rw [op.eval_nil] at heval
      contradiction
  | cons a rest =>
      cases rest with
      | cons b rest =>
          simp only [List.map] at heval
          rw [op.eval_many] at heval
          contradiction
      | nil =>
          rw [op.transl_one] at htrans
          simp only [List.map] at heval
          rw [op.eval_one] at heval
          by_cases ha : a = res
          · rw [if_pos ha] at htrans
            subst a
            have hv : v = op.eval (rs (Asm.preg_of res)) :=
              (Option.some.inj heval).symm
            obtain ⟨rs', hrun, hresult, hpres⟩ :=
              one_freg_pipeline res op.instr
                (fun rd => op.eval (rs (.FR rd))) k code rs m v htrans
                (fun rd hp => by
                  calc
                    v = op.eval (rs (Asm.preg_of res)) := hv
                    _ = op.eval (rs (.FR rd)) := by rw [hp])
                (fun rd => op.exec fn rd rs m)
            exact ⟨rs', hrun, hresult, fun r hd hn _ => hpres r hd hn⟩
          · rw [if_neg ha] at htrans
            simp [Res.assertionFailed] at htrans

private inductive PlainFloatBinary where
  | add | sub | mul | div | max | min
  | addSingle | subSingle | mulSingle | divSingle

private def PlainFloatBinary.operation : PlainFloatBinary → Operation
  | .add => .Oaddf
  | .sub => .Osubf
  | .mul => .Omulf
  | .div => .Odivf
  | .max => .Omaxf
  | .min => .Ominf
  | .addSingle => .Oaddfs
  | .subSingle => .Osubfs
  | .mulSingle => .Omulfs
  | .divSingle => .Odivfs

private def PlainFloatBinary.instr (op : PlainFloatBinary)
    (rd r₂ : Asm.freg) : Asm.Instruction :=
  match op with
  | .add => .Paddd_ff rd r₂
  | .sub => .Psubd_ff rd r₂
  | .mul => .Pmuld_ff rd r₂
  | .div => .Pdivd_ff rd r₂
  | .max => .Pmaxsd rd r₂
  | .min => .Pminsd rd r₂
  | .addSingle => .Padds_ff rd r₂
  | .subSingle => .Psubs_ff rd r₂
  | .mulSingle => .Pmuls_ff rd r₂
  | .divSingle => .Pdivs_ff rd r₂

private def PlainFloatBinary.eval (op : PlainFloatBinary) (x y : Val) : Val :=
  match op with
  | .add => Val.addf x y
  | .sub => Val.subf x y
  | .mul => Val.mulf x y
  | .div => Val.divf x y
  | .max => maxf x y
  | .min => minf x y
  | .addSingle => Val.addfs x y
  | .subSingle => Val.subfs x y
  | .mulSingle => Val.mulfs x y
  | .divSingle => Val.divfs x y

private theorem PlainFloatBinary.transl_nil (op : PlainFloatBinary)
    (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [] res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem PlainFloatBinary.transl_one (op : PlainFloatBinary)
    (a res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [a] res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem PlainFloatBinary.transl_many (op : PlainFloatBinary)
    (a b c : mreg) (rest : List mreg) (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation (a :: b :: c :: rest) res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem PlainFloatBinary.transl_two (op : PlainFloatBinary)
    (a b res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [a, b] res k =
      if a = res then (do
        let rd ← Asmgen.freg_of res
        let r₂ ← Asmgen.freg_of b
        return op.instr rd r₂ :: k)
      else Res.assertionFailed := by
  cases op <;> rfl

private theorem PlainFloatBinary.eval_nil {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainFloatBinary) (m : Mem) :
    eval_operation genv sp op.operation [] m = none := by
  cases op <;> rfl

private theorem PlainFloatBinary.eval_one {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainFloatBinary)
    (x : Val) (m : Mem) :
    eval_operation genv sp op.operation [x] m = none := by
  cases op <;> rfl

private theorem PlainFloatBinary.eval_many {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainFloatBinary)
    (x y z : Val) (rest : List Val) (m : Mem) :
    eval_operation genv sp op.operation (x :: y :: z :: rest) m = none := by
  cases op <;> rfl

private theorem PlainFloatBinary.eval_two {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : PlainFloatBinary)
    (x y : Val) (m : Mem) :
    eval_operation genv sp op.operation [x, y] m = some (op.eval x y) := by
  cases op <;> rfl

private theorem PlainFloatBinary.exec {genv : Asm.genv} (fn : Asm.Function)
    (op : PlainFloatBinary) (rd r₂ : Asm.freg)
    (rs : Asm.regset) (m : Mem) :
    Asm.exec_instr genv fn (op.instr rd r₂) rs m =
      .Next (Asm.nextinstr
        (Asm.Pregmap.set (.FR rd)
          (op.eval (rs (.FR rd)) (rs (.FR r₂))) rs)) m := by
  cases op <;> rfl

private theorem plain_float_binary_correct {genv : Asm.genv}
    {fn : Asm.Function} (op : PlainFloatBinary) (args : List mreg)
    (res : mreg) (k code : Asm.code) (rs : Asm.regset) (m : Mem)
    (v : Val) : OpCorrect genv fn op.operation args res k code rs m v := by
  intro htrans heval
  cases args with
  | nil =>
      simp only [List.map] at heval
      rw [op.eval_nil] at heval
      contradiction
  | cons a rest =>
      cases rest with
      | nil =>
          simp only [List.map] at heval
          rw [op.eval_one] at heval
          contradiction
      | cons b rest =>
          cases rest with
          | cons c rest =>
              simp only [List.map] at heval
              rw [op.eval_many] at heval
              contradiction
          | nil =>
              rw [op.transl_two] at htrans
              simp only [List.map] at heval
              rw [op.eval_two] at heval
              by_cases ha : a = res
              · rw [if_pos ha] at htrans
                subst a
                have hv : v =
                    op.eval (rs (Asm.preg_of res)) (rs (Asm.preg_of b)) :=
                  (Option.some.inj heval).symm
                obtain ⟨rs', hrun, hresult, hpres⟩ :=
                  two_freg_pipeline res b op.instr
                    (fun rd r₂ => op.eval (rs (.FR rd)) (rs (.FR r₂)))
                    k code rs m v htrans
                    (fun rd r₂ hp hs => by
                      calc
                        v = op.eval (rs (Asm.preg_of res))
                            (rs (Asm.preg_of b)) := hv
                        _ = op.eval (rs (.FR rd)) (rs (.FR r₂)) := by
                          rw [hp, hs])
                    (fun rd r₂ => op.exec fn rd r₂ rs m)
                exact ⟨rs', hrun, hresult,
                  fun r hd hn _ => hpres r hd hn⟩
              · rw [if_neg ha] at htrans
                simp [Res.assertionFailed] at htrans

private inductive DirectIntCast where
  | sign16 | zero16 | sign32 | zero32

private def DirectIntCast.operation : DirectIntCast → Operation
  | .sign16 => .Ocast16signed
  | .zero16 => .Ocast16unsigned
  | .sign32 => .Ocast32signed
  | .zero32 => .Ocast32unsigned

private def DirectIntCast.instr (op : DirectIntCast)
    (rd src : Asm.ireg) : Asm.Instruction :=
  match op with
  | .sign16 => .Pmovsw_rr rd src
  | .zero16 => .Pmovzw_rr rd src
  | .sign32 => .Pmovsl_rr rd src
  | .zero32 => .Pmovzl_rr rd src

private def DirectIntCast.eval (op : DirectIntCast) (x : Val) : Val :=
  match op with
  | .sign16 => Val.sign_ext 16 x
  | .zero16 => Val.zero_ext 16 x
  | .sign32 => Val.longofint x
  | .zero32 => Val.longofintu x

private theorem DirectIntCast.transl_nil (op : DirectIntCast)
    (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [] res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem DirectIntCast.transl_many (op : DirectIntCast)
    (a b : mreg) (rest : List mreg) (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation (a :: b :: rest) res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem DirectIntCast.transl_one (op : DirectIntCast)
    (a res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [a] res k = do
      let src ← Asmgen.ireg_of a
      let rd ← Asmgen.ireg_of res
      return op.instr rd src :: k := by
  cases op <;> rfl

private theorem DirectIntCast.eval_nil {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : DirectIntCast) (m : Mem) :
    eval_operation genv sp op.operation [] m = none := by
  cases op <;> rfl

private theorem DirectIntCast.eval_many {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : DirectIntCast)
    (x y : Val) (rest : List Val) (m : Mem) :
    eval_operation genv sp op.operation (x :: y :: rest) m = none := by
  cases op <;> rfl

private theorem DirectIntCast.eval_one {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : DirectIntCast)
    (x : Val) (m : Mem) :
    eval_operation genv sp op.operation [x] m = some (op.eval x) := by
  cases op <;> rfl

private theorem DirectIntCast.exec {genv : Asm.genv} (fn : Asm.Function)
    (op : DirectIntCast) (rd src : Asm.ireg)
    (rs : Asm.regset) (m : Mem) :
    Asm.exec_instr genv fn (op.instr rd src) rs m =
      .Next (Asm.nextinstr
        (Asm.Pregmap.set (.IR rd) (op.eval (rs (.IR src))) rs)) m := by
  cases op <;> rfl

private theorem direct_int_cast_correct {genv : Asm.genv}
    {fn : Asm.Function} (op : DirectIntCast) (args : List mreg)
    (res : mreg) (k code : Asm.code) (rs : Asm.regset) (m : Mem)
    (v : Val) : OpCorrect genv fn op.operation args res k code rs m v := by
  intro htrans heval
  cases args with
  | nil =>
      simp only [List.map] at heval
      rw [op.eval_nil] at heval
      contradiction
  | cons a rest =>
      cases rest with
      | cons b rest =>
          simp only [List.map] at heval
          rw [op.eval_many] at heval
          contradiction
      | nil =>
          rw [op.transl_one] at htrans
          simp only [List.map] at heval
          rw [op.eval_one] at heval
          obtain ⟨src, hsrc, hrest⟩ := Res.bind_inversion htrans
          obtain ⟨rd, hrd, hcode⟩ := Res.bind_inversion hrest
          simp only [pure, Res.ok.injEq] at hcode
          subst code
          have hpsrc := ireg_of_eq hsrc
          have hpdst := ireg_of_eq hrd
          have hv : v = op.eval (rs (Asm.preg_of a)) :=
            (Option.some.inj heval).symm
          obtain ⟨rs', hrun, hresult, hpres⟩ :=
            finish_one_set res (.IR rd) (op.instr rd src) k rs m v
              (op.eval (rs (.IR src))) hpdst
              (by calc
                v = op.eval (rs (Asm.preg_of a)) := hv
                _ = op.eval (rs (.IR src)) := by rw [hpsrc])
              (op.exec fn rd src rs m)
          exact ⟨rs', hrun, hresult, fun r hd hn _ => hpres r hd hn⟩

private inductive DirectFloatCast where
  | toSingle | toDouble

private def DirectFloatCast.operation : DirectFloatCast → Operation
  | .toSingle => .Osingleoffloat
  | .toDouble => .Ofloatofsingle

private def DirectFloatCast.instr (op : DirectFloatCast)
    (rd src : Asm.freg) : Asm.Instruction :=
  match op with
  | .toSingle => .Pcvtsd2ss_ff rd src
  | .toDouble => .Pcvtss2sd_ff rd src

private def DirectFloatCast.eval (op : DirectFloatCast) (x : Val) : Val :=
  match op with
  | .toSingle => Val.singleoffloat x
  | .toDouble => Val.floatofsingle x

private theorem DirectFloatCast.transl_nil (op : DirectFloatCast)
    (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [] res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem DirectFloatCast.transl_many (op : DirectFloatCast)
    (a b : mreg) (rest : List mreg) (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation (a :: b :: rest) res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem DirectFloatCast.transl_one (op : DirectFloatCast)
    (a res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [a] res k = do
      let rd ← Asmgen.freg_of res
      let src ← Asmgen.freg_of a
      return op.instr rd src :: k := by
  cases op <;> rfl

private theorem DirectFloatCast.eval_nil {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : DirectFloatCast) (m : Mem) :
    eval_operation genv sp op.operation [] m = none := by
  cases op <;> rfl

private theorem DirectFloatCast.eval_many {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : DirectFloatCast)
    (x y : Val) (rest : List Val) (m : Mem) :
    eval_operation genv sp op.operation (x :: y :: rest) m = none := by
  cases op <;> rfl

private theorem DirectFloatCast.eval_one {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : DirectFloatCast)
    (x : Val) (m : Mem) :
    eval_operation genv sp op.operation [x] m = some (op.eval x) := by
  cases op <;> rfl

private theorem DirectFloatCast.exec {genv : Asm.genv} (fn : Asm.Function)
    (op : DirectFloatCast) (rd src : Asm.freg)
    (rs : Asm.regset) (m : Mem) :
    Asm.exec_instr genv fn (op.instr rd src) rs m =
      .Next (Asm.nextinstr
        (Asm.Pregmap.set (.FR rd) (op.eval (rs (.FR src))) rs)) m := by
  cases op <;> rfl

private theorem direct_float_cast_correct {genv : Asm.genv}
    {fn : Asm.Function} (op : DirectFloatCast) (args : List mreg)
    (res : mreg) (k code : Asm.code) (rs : Asm.regset) (m : Mem)
    (v : Val) : OpCorrect genv fn op.operation args res k code rs m v := by
  intro htrans heval
  cases args with
  | nil =>
      simp only [List.map] at heval
      rw [op.eval_nil] at heval
      contradiction
  | cons a rest =>
      cases rest with
      | cons b rest =>
          simp only [List.map] at heval
          rw [op.eval_many] at heval
          contradiction
      | nil =>
          rw [op.transl_one] at htrans
          simp only [List.map] at heval
          rw [op.eval_one] at heval
          have hv : v = op.eval (rs (Asm.preg_of a)) :=
            (Option.some.inj heval).symm
          obtain ⟨rs', hrun, hresult, hpres⟩ :=
            two_freg_pipeline res a op.instr
              (fun rd src => op.eval (rs (.FR src)))
              k code rs m v htrans
              (fun _rd src _hp hs => by
                calc
                  v = op.eval (rs (Asm.preg_of a)) := hv
                  _ = op.eval (rs (.FR src)) := by rw [hs])
              (fun rd src => op.exec fn rd src rs m)
          exact ⟨rs', hrun, hresult, fun r hd hn _ => hpres r hd hn⟩

private inductive FloatToIntConversion where
  | intOfFloat | intOfSingle | longOfFloat | longOfSingle

private def FloatToIntConversion.operation : FloatToIntConversion → Operation
  | .intOfFloat => .Ointoffloat
  | .intOfSingle => .Ointofsingle
  | .longOfFloat => .Olongoffloat
  | .longOfSingle => .Olongofsingle

private def FloatToIntConversion.instr (op : FloatToIntConversion)
    (rd : Asm.ireg) (src : Asm.freg) : Asm.Instruction :=
  match op with
  | .intOfFloat => .Pcvttsd2si_rf rd src
  | .intOfSingle => .Pcvttss2si_rf rd src
  | .longOfFloat => .Pcvttsd2sl_rf rd src
  | .longOfSingle => .Pcvttss2sl_rf rd src

private def FloatToIntConversion.eval (op : FloatToIntConversion)
    (x : Val) : Option Val :=
  match op with
  | .intOfFloat => Val.intoffloat x
  | .intOfSingle => Val.intofsingle x
  | .longOfFloat => Val.longoffloat x
  | .longOfSingle => Val.longofsingle x

private theorem FloatToIntConversion.transl_nil (op : FloatToIntConversion)
    (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [] res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem FloatToIntConversion.transl_many
    (op : FloatToIntConversion) (a b : mreg) (rest : List mreg)
    (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation (a :: b :: rest) res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem FloatToIntConversion.transl_one (op : FloatToIntConversion)
    (a res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [a] res k = do
      let rd ← Asmgen.ireg_of res
      let src ← Asmgen.freg_of a
      return op.instr rd src :: k := by
  cases op <;> rfl

private theorem FloatToIntConversion.eval_nil {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : FloatToIntConversion)
    (m : Mem) : eval_operation genv sp op.operation [] m = none := by
  cases op <;> rfl

private theorem FloatToIntConversion.eval_many {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : FloatToIntConversion)
    (x y : Val) (rest : List Val) (m : Mem) :
    eval_operation genv sp op.operation (x :: y :: rest) m = none := by
  cases op <;> rfl

private theorem FloatToIntConversion.eval_one {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : FloatToIntConversion)
    (x : Val) (m : Mem) :
    eval_operation genv sp op.operation [x] m = op.eval x := by
  cases op <;> rfl

private theorem FloatToIntConversion.exec {genv : Asm.genv}
    (fn : Asm.Function) (op : FloatToIntConversion)
    (rd : Asm.ireg) (src : Asm.freg) (rs : Asm.regset) (m : Mem) :
    Asm.exec_instr genv fn (op.instr rd src) rs m =
      .Next (Asm.nextinstr (Asm.Pregmap.set (.IR rd)
        (Val.maketotal (op.eval (rs (.FR src)))) rs)) m := by
  cases op <;> rfl

private theorem float_to_int_conversion_correct {genv : Asm.genv}
    {fn : Asm.Function} (op : FloatToIntConversion) (args : List mreg)
    (res : mreg) (k code : Asm.code) (rs : Asm.regset) (m : Mem)
    (v : Val) : OpCorrect genv fn op.operation args res k code rs m v := by
  intro htrans heval
  cases args with
  | nil =>
      simp only [List.map] at heval
      rw [op.eval_nil] at heval
      contradiction
  | cons a rest =>
      cases rest with
      | cons b rest =>
          simp only [List.map] at heval
          rw [op.eval_many] at heval
          contradiction
      | nil =>
          rw [op.transl_one] at htrans
          simp only [List.map] at heval
          rw [op.eval_one] at heval
          obtain ⟨rd, hrd, hrest⟩ := Res.bind_inversion htrans
          obtain ⟨src, hsrc, hcode⟩ := Res.bind_inversion hrest
          simp only [pure, Res.ok.injEq] at hcode
          subst code
          have hpdst := ireg_of_eq hrd
          have hpsrc := freg_of_eq hsrc
          obtain ⟨rs', hrun, hresult, hpres⟩ :=
            finish_one_set res (.IR rd) (op.instr rd src) k rs m v
              (Val.maketotal (op.eval (rs (.FR src)))) hpdst
              (by
                have heval' : op.eval (rs (.FR src)) = some v := by
                  simpa [hpsrc] using heval
                rw [heval']
                rfl)
              (op.exec fn rd src rs m)
          exact ⟨rs', hrun, hresult, fun r hd hn _ => hpres r hd hn⟩

private inductive IntToFloatConversion where
  | floatOfInt | singleOfInt | floatOfLong | singleOfLong

private def IntToFloatConversion.operation : IntToFloatConversion → Operation
  | .floatOfInt => .Ofloatofint
  | .singleOfInt => .Osingleofint
  | .floatOfLong => .Ofloatoflong
  | .singleOfLong => .Osingleoflong

private def IntToFloatConversion.instr (op : IntToFloatConversion)
    (rd : Asm.freg) (src : Asm.ireg) : Asm.Instruction :=
  match op with
  | .floatOfInt => .Pcvtsi2sd_fr rd src
  | .singleOfInt => .Pcvtsi2ss_fr rd src
  | .floatOfLong => .Pcvtsl2sd_fr rd src
  | .singleOfLong => .Pcvtsl2ss_fr rd src

private def IntToFloatConversion.eval (op : IntToFloatConversion)
    (x : Val) : Option Val :=
  match op with
  | .floatOfInt => Val.floatofint x
  | .singleOfInt => Val.singleofint x
  | .floatOfLong => Val.floatoflong x
  | .singleOfLong => Val.singleoflong x

private theorem IntToFloatConversion.transl_nil (op : IntToFloatConversion)
    (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [] res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem IntToFloatConversion.transl_many
    (op : IntToFloatConversion) (a b : mreg) (rest : List mreg)
    (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation (a :: b :: rest) res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem IntToFloatConversion.transl_one (op : IntToFloatConversion)
    (a res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [a] res k = do
      let rd ← Asmgen.freg_of res
      let src ← Asmgen.ireg_of a
      return op.instr rd src :: k := by
  cases op <;> rfl

private theorem IntToFloatConversion.eval_nil {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : IntToFloatConversion)
    (m : Mem) : eval_operation genv sp op.operation [] m = none := by
  cases op <;> rfl

private theorem IntToFloatConversion.eval_many {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : IntToFloatConversion)
    (x y : Val) (rest : List Val) (m : Mem) :
    eval_operation genv sp op.operation (x :: y :: rest) m = none := by
  cases op <;> rfl

private theorem IntToFloatConversion.eval_one {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : IntToFloatConversion)
    (x : Val) (m : Mem) :
    eval_operation genv sp op.operation [x] m = op.eval x := by
  cases op <;> rfl

private theorem IntToFloatConversion.exec {genv : Asm.genv}
    (fn : Asm.Function) (op : IntToFloatConversion)
    (rd : Asm.freg) (src : Asm.ireg) (rs : Asm.regset) (m : Mem) :
    Asm.exec_instr genv fn (op.instr rd src) rs m =
      .Next (Asm.nextinstr (Asm.Pregmap.set (.FR rd)
        (Val.maketotal (op.eval (rs (.IR src)))) rs)) m := by
  cases op <;> rfl

private theorem int_to_float_conversion_correct {genv : Asm.genv}
    {fn : Asm.Function} (op : IntToFloatConversion) (args : List mreg)
    (res : mreg) (k code : Asm.code) (rs : Asm.regset) (m : Mem)
    (v : Val) : OpCorrect genv fn op.operation args res k code rs m v := by
  intro htrans heval
  cases args with
  | nil =>
      simp only [List.map] at heval
      rw [op.eval_nil] at heval
      contradiction
  | cons a rest =>
      cases rest with
      | cons b rest =>
          simp only [List.map] at heval
          rw [op.eval_many] at heval
          contradiction
      | nil =>
          rw [op.transl_one] at htrans
          simp only [List.map] at heval
          rw [op.eval_one] at heval
          obtain ⟨rd, hrd, hrest⟩ := Res.bind_inversion htrans
          obtain ⟨src, hsrc, hcode⟩ := Res.bind_inversion hrest
          simp only [pure, Res.ok.injEq] at hcode
          subst code
          have hpdst := freg_of_eq hrd
          have hpsrc := ireg_of_eq hsrc
          obtain ⟨rs', hrun, hresult, hpres⟩ :=
            finish_one_set res (.FR rd) (op.instr rd src) k rs m v
              (Val.maketotal (op.eval (rs (.IR src)))) hpdst
              (by
                have heval' : op.eval (rs (.IR src)) = some v := by
                  simpa [hpsrc] using heval
                rw [heval']
                rfl)
              (op.exec fn rd src rs m)
          exact ⟨rs', hrun, hresult, fun r hd hn _ => hpres r hd hn⟩

private inductive ByteCast where
  | signed | unsigned

private def ByteCast.operation : ByteCast → Operation
  | .signed => .Ocast8signed
  | .unsigned => .Ocast8unsigned

private def ByteCast.instr (op : ByteCast) (rd src : Asm.ireg) :
    Asm.Instruction :=
  match op with
  | .signed => .Pmovsb_rr rd src
  | .unsigned => .Pmovzb_rr rd src

private def ByteCast.eval (op : ByteCast) (x : Val) : Val :=
  match op with
  | .signed => Val.sign_ext 8 x
  | .unsigned => Val.zero_ext 8 x

private theorem ByteCast.transl_nil (op : ByteCast)
    (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [] res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem ByteCast.transl_many (op : ByteCast)
    (a b : mreg) (rest : List mreg) (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation (a :: b :: rest) res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem ByteCast.transl_one (op : ByteCast)
    (a res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [a] res k = (do
      let src ← Asmgen.ireg_of a
      let rd ← Asmgen.ireg_of res
      Asmgen.mk_intconv op.instr rd src k) := by
  cases op <;> rfl

private theorem ByteCast.eval_nil {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : ByteCast) (m : Mem) :
    eval_operation genv sp op.operation [] m = none := by
  cases op <;> rfl

private theorem ByteCast.eval_many {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : ByteCast)
    (x y : Val) (rest : List Val) (m : Mem) :
    eval_operation genv sp op.operation (x :: y :: rest) m = none := by
  cases op <;> rfl

private theorem ByteCast.eval_one {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : ByteCast)
    (x : Val) (m : Mem) :
    eval_operation genv sp op.operation [x] m = some (op.eval x) := by
  cases op <;> rfl

private theorem ByteCast.destroyed (op : ByteCast) :
    destroyed_by_op op.operation = [.AX] := by
  cases op <;> rfl

private theorem ByteCast.exec {genv : Asm.genv} (op : ByteCast) :
    ∀ (f : Asm.Function) (rd src : Asm.ireg)
      (rs : Asm.regset) (m : Mem),
      Asm.exec_instr genv f (op.instr rd src) rs m =
        .Next (Asm.nextinstr (Asm.Pregmap.set (.IR rd)
          (op.eval (rs (.IR src))) rs)) m := by
  cases op <;> intro f rd src rs m <;> rfl

private theorem byte_cast_correct {genv : Asm.genv} {fn : Asm.Function}
    (op : ByteCast) (args : List mreg) (res : mreg)
    (k code : Asm.code) (rs : Asm.regset) (m : Mem) (v : Val) :
    OpCorrect genv fn op.operation args res k code rs m v := by
  intro htrans heval
  cases args with
  | nil =>
      simp only [List.map] at heval
      rw [op.eval_nil] at heval
      contradiction
  | cons a rest =>
      cases rest with
      | cons b rest =>
          simp only [List.map] at heval
          rw [op.eval_many] at heval
          contradiction
      | nil =>
          rw [op.transl_one] at htrans
          simp only [List.map] at heval
          rw [op.eval_one] at heval
          obtain ⟨src, hsrc, hrest⟩ := Res.bind_inversion htrans
          obtain ⟨rd, hrd, hmk⟩ := Res.bind_inversion hrest
          have hpsrc := ireg_of_eq hsrc
          have hpdst := ireg_of_eq hrd
          have hv : v = op.eval (rs (.IR src)) := by
            calc
              v = op.eval (rs (Asm.preg_of a)) :=
                (Option.some.inj heval).symm
              _ = op.eval (rs (.IR src)) := by rw [hpsrc]
          obtain ⟨rs', hrun, hresult, hpres⟩ :=
            mk_intconv_correct op.instr op.eval rd src k code rs m hmk
              op.exec
          refine ⟨rs', hrun, ?_, ?_⟩
          · subst v
            rw [hpdst, hresult]
            exact .lessdef_refl _
          · intro r hdata hne hnotin
            have hrax : r ≠ .IR .RAX := by
              rw [op.destroyed] at hnotin
              simpa [preg_notin, Asm.preg_of] using hnotin
            exact hpres r hdata (by simpa [hpdst] using hne) hrax

private theorem move_correct {genv : Asm.genv} {fn : Asm.Function}
    (args : List mreg) (res : mreg) (k code : Asm.code)
    (rs : Asm.regset) (m : Mem) (v : Val) :
    OpCorrect genv fn .Omove args res k code rs m v := by
  intro htrans heval
  cases args with
  | nil =>
      change none = some v at heval
      contradiction
  | cons a rest =>
      cases rest with
      | cons b rest =>
          change none = some v at heval
          contradiction
      | nil =>
          change Asmgen.mk_mov (Asm.preg_of res) (Asm.preg_of a) k =
            .ok code at htrans
          change some (rs (Asm.preg_of a)) = some v at heval
          have hv : v = rs (Asm.preg_of a) := (Option.some.inj heval).symm
          obtain ⟨rs', hrun, hresult, hpres⟩ :=
            mk_mov_correct (genv := genv) (fn := fn) (rs₁ := rs) (m := m)
              htrans
          refine ⟨rs', hrun, ?_, ?_⟩
          · subst v
            rw [hresult]
            exact .lessdef_refl _
          · intro r hdata hne _
            exact hpres r hdata hne

private theorem lowlong_correct {genv : Asm.genv} {fn : Asm.Function}
    (args : List mreg) (res : mreg) (k code : Asm.code)
    (rs : Asm.regset) (m : Mem) (v : Val) :
    OpCorrect genv fn .Olowlong args res k code rs m v := by
  intro htrans heval
  cases args with
  | nil =>
      change none = some v at heval
      contradiction
  | cons a rest =>
      cases rest with
      | cons b rest =>
          change none = some v at heval
          contradiction
      | nil =>
          change (if a = res then (do
            let rd ← Asmgen.ireg_of res
            return .Pmovls_rr rd :: k) else Res.assertionFailed) =
              .ok code at htrans
          change some (Val.loword (rs (Asm.preg_of a))) = some v at heval
          by_cases ha : a = res
          · rw [if_pos ha] at htrans
            subst a
            have hv : v = Val.loword (rs (Asm.preg_of res)) :=
              (Option.some.inj heval).symm
            obtain ⟨rs', hrun, hresult, hpres⟩ :=
              one_ireg_pipeline res .Pmovls_rr
                (fun rd => Val.loword (rs (.IR rd))) k code rs m v htrans
                (fun rd hp => by
                  calc
                    v = Val.loword (rs (Asm.preg_of res)) := hv
                    _ = Val.loword (rs (.IR rd)) := by rw [hp])
                (fun _ => rfl)
            exact ⟨rs', hrun, hresult, fun r hd hn _ => hpres r hd hn⟩
          · rw [if_neg ha] at htrans
            simp [Res.assertionFailed] at htrans

private theorem shrximm_op_correct {genv : Asm.genv} {fn : Asm.Function}
    (n : Int32) (args : List mreg) (res : mreg)
    (k code : Asm.code) (rs : Asm.regset) (m : Mem) (v : Val) :
    OpCorrect genv fn (.Oshrximm n) args res k code rs m v := by
  intro htrans heval
  cases args with
  | nil =>
      change none = some v at heval
      contradiction
  | cons a rest =>
      cases rest with
      | cons b rest =>
          change none = some v at heval
          contradiction
      | nil =>
          change (if a = .AX then
            if res = .AX then Asmgen.mk_shrximm n k
            else Res.assertionFailed
            else Res.assertionFailed) = .ok code at htrans
          change Val.shrx (rs (Asm.preg_of a)) (.Vint n) = some v at heval
          by_cases ha : a = .AX
          · rw [if_pos ha] at htrans
            by_cases hr : res = .AX
            · rw [if_pos hr] at htrans
              subst a
              subst res
              obtain ⟨rs', hrun, hresult, hpres⟩ :=
                mk_shrximm_correct n k code rs v m htrans
                  (by simpa [Asm.preg_of] using heval)
              refine ⟨rs', hrun, ?_, ?_⟩
              · rw [show Asm.preg_of .AX = .IR .RAX by rfl, hresult]
                exact .lessdef_refl _
              · intro r hdata hne hnotin
                change preg_notin r [.CX] at hnotin
                have hrcx : r ≠ .IR .RCX := by
                  simpa [preg_notin, Asm.preg_of] using hnotin
                exact hpres r hdata (by simpa [Asm.preg_of] using hne) hrcx
            · rw [if_neg hr] at htrans
              simp [Res.assertionFailed] at htrans
          · rw [if_neg ha] at htrans
            simp [Res.assertionFailed] at htrans

private theorem shrxlimm_op_correct {genv : Asm.genv} {fn : Asm.Function}
    (n : Int32) (args : List mreg) (res : mreg)
    (k code : Asm.code) (rs : Asm.regset) (m : Mem) (v : Val) :
    OpCorrect genv fn (.Oshrxlimm n) args res k code rs m v := by
  intro htrans heval
  cases args with
  | nil =>
      change none = some v at heval
      contradiction
  | cons a rest =>
      cases rest with
      | cons b rest =>
          change none = some v at heval
          contradiction
      | nil =>
          change (if a = .AX then
            if res = .AX then Asmgen.mk_shrxlimm n k
            else Res.assertionFailed
            else Res.assertionFailed) = .ok code at htrans
          change Val.shrxl (rs (Asm.preg_of a)) (.Vint n) = some v at heval
          by_cases ha : a = .AX
          · rw [if_pos ha] at htrans
            by_cases hr : res = .AX
            · rw [if_pos hr] at htrans
              subst a
              subst res
              obtain ⟨rs', hrun, hresult, hpres⟩ :=
                mk_shrxlimm_correct n k code rs v m htrans
                  (by simpa [Asm.preg_of] using heval)
              refine ⟨rs', hrun, ?_, ?_⟩
              · rw [show Asm.preg_of .AX = .IR .RAX by rfl, hresult]
                exact .lessdef_refl _
              · intro r hdata hne hnotin
                change preg_notin r [.DX] at hnotin
                have hrdx : r ≠ .IR .RDX := by
                  simpa [preg_notin, Asm.preg_of] using hnotin
                exact hpres r hdata (by simpa [Asm.preg_of] using hne) hrdx
            · rw [if_neg hr] at htrans
              simp [Res.assertionFailed] at htrans
          · rw [if_neg ha] at htrans
            simp [Res.assertionFailed] at htrans

private theorem intconst_correct {genv : Asm.genv} {fn : Asm.Function}
    (n : Int32) (args : List mreg) (res : mreg)
    (k code : Asm.code) (rs : Asm.regset) (m : Mem) (v : Val) :
    OpCorrect genv fn (.Ointconst n) args res k code rs m v := by
  intro htrans heval
  cases args with
  | cons a rest =>
      change none = some v at heval
      contradiction
  | nil =>
      change (do
        let rd ← Asmgen.ireg_of res
        return (if n = I32.zero then Asm.Instruction.Pxorl_r rd
          else Asm.Instruction.Pmovl_ri rd n) :: k) =
          .ok code at htrans
      change some (.Vint n) = some v at heval
      have hv : v = .Vint n := (Option.some.inj heval).symm
      obtain ⟨rs', hrun, hresult, hpres⟩ :=
        one_nf_ireg_pipeline res
          (fun rd => if n = I32.zero then Asm.Instruction.Pxorl_r rd
            else Asm.Instruction.Pmovl_ri rd n)
          (fun _ => .Vint n) k code rs m v htrans
          (fun _ _ => hv)
          (fun rd => by
            by_cases hn : n = I32.zero
            · subst n
              simp only [ite_true]
              rfl
            · rw [if_neg hn]
              rfl)
      exact ⟨rs', hrun, hresult, fun r hd hn _ => hpres r hd hn⟩

private theorem longconst_correct {genv : Asm.genv} {fn : Asm.Function}
    (n : Int64) (args : List mreg) (res : mreg)
    (k code : Asm.code) (rs : Asm.regset) (m : Mem) (v : Val) :
    OpCorrect genv fn (.Olongconst n) args res k code rs m v := by
  intro htrans heval
  cases args with
  | cons a rest =>
      change none = some v at heval
      contradiction
  | nil =>
      change (do
        let rd ← Asmgen.ireg_of res
        return (if n = I64.zero then Asm.Instruction.Pxorq_r rd
          else Asm.Instruction.Pmovq_ri rd n) :: k) =
          .ok code at htrans
      change some (.Vlong n) = some v at heval
      have hv : v = .Vlong n := (Option.some.inj heval).symm
      obtain ⟨rs', hrun, hresult, hpres⟩ :=
        one_nf_ireg_pipeline res
          (fun rd => if n = I64.zero then Asm.Instruction.Pxorq_r rd
            else Asm.Instruction.Pmovq_ri rd n)
          (fun _ => .Vlong n) k code rs m v htrans
          (fun _ _ => hv)
          (fun rd => by
            by_cases hn : n = I64.zero
            · subst n
              simp only [ite_true]
              rfl
            · rw [if_neg hn]
              rfl)
      exact ⟨rs', hrun, hresult, fun r hd hn _ => hpres r hd hn⟩

private theorem indirectsymbol_correct {genv : Asm.genv}
    {fn : Asm.Function} (id : Ident) (args : List mreg) (res : mreg)
    (k code : Asm.code) (rs : Asm.regset) (m : Mem) (v : Val) :
    OpCorrect genv fn (.Oindirectsymbol id) args res k code rs m v := by
  intro htrans heval
  cases args with
  | cons a rest =>
      change none = some v at heval
      contradiction
  | nil =>
      change (do
        let rd ← Asmgen.ireg_of res
        return Asm.Instruction.Pmov_rs rd id :: k) = .ok code at htrans
      change some (Genv.symbol_address genv id POfs.zero) = some v at heval
      have hv : v = Genv.symbol_address genv id POfs.zero :=
        (Option.some.inj heval).symm
      obtain ⟨rs', hrun, hresult, hpres⟩ :=
        one_nf_ireg_pipeline res (fun rd => Asm.Instruction.Pmov_rs rd id)
          (fun _ => Genv.symbol_address genv id POfs.zero)
          k code rs m v htrans (fun _ _ => hv) (fun _ => rfl)
      exact ⟨rs', hrun, hresult, fun r hd hn _ => hpres r hd hn⟩

private theorem floatconst_correct {genv : Asm.genv} {fn : Asm.Function}
    (n : Float) (args : List mreg) (res : mreg)
    (k code : Asm.code) (rs : Asm.regset) (m : Mem) (v : Val) :
    OpCorrect genv fn (.Ofloatconst n) args res k code rs m v := by
  intro htrans heval
  cases args with
  | cons a rest =>
      change none = some v at heval
      contradiction
  | nil =>
      change (do
        let rd ← Asmgen.freg_of res
        return (if n = Float.zero then Asm.Instruction.Pxorpd_f rd
          else Asm.Instruction.Pmovsd_fi rd n) :: k) =
          .ok code at htrans
      change some (.Vfloat n) = some v at heval
      have hv : v = .Vfloat n := (Option.some.inj heval).symm
      by_cases hn : n = Float.zero
      · subst n
        obtain ⟨rs', hrun, hresult, hpres⟩ :=
          one_nf_freg_pipeline res Asm.Instruction.Pxorpd_f
            (fun _ => .Vfloat Float.zero)
            k code rs m v htrans (fun _ _ => hv) (fun _ => rfl)
        exact ⟨rs', hrun, hresult, fun r hd hr _ => hpres r hd hr⟩
      · simp only [if_neg hn] at htrans
        obtain ⟨rs', hrun, hresult, hpres⟩ :=
          one_freg_pipeline res (fun rd => Asm.Instruction.Pmovsd_fi rd n)
            (fun _ => .Vfloat n) k code rs m v htrans
            (fun _ _ => hv) (fun _ => rfl)
        exact ⟨rs', hrun, hresult, fun r hd hr _ => hpres r hd hr⟩

private theorem singleconst_correct {genv : Asm.genv} {fn : Asm.Function}
    (n : Float32') (args : List mreg) (res : mreg)
    (k code : Asm.code) (rs : Asm.regset) (m : Mem) (v : Val) :
    OpCorrect genv fn (.Osingleconst n) args res k code rs m v := by
  intro htrans heval
  cases args with
  | cons a rest =>
      change none = some v at heval
      contradiction
  | nil =>
      change (do
        let rd ← Asmgen.freg_of res
        return (if n = Float32'.zero then Asm.Instruction.Pxorps_f rd
          else Asm.Instruction.Pmovss_fi rd n) :: k) =
          .ok code at htrans
      change some (.Vsingle n) = some v at heval
      have hv : v = .Vsingle n := (Option.some.inj heval).symm
      by_cases hn : n = Float32'.zero
      · subst n
        obtain ⟨rs', hrun, hresult, hpres⟩ :=
          one_nf_freg_pipeline res Asm.Instruction.Pxorps_f
            (fun _ => .Vsingle Float32'.zero)
            k code rs m v htrans (fun _ _ => hv) (fun _ => rfl)
        exact ⟨rs', hrun, hresult, fun r hd hr _ => hpres r hd hr⟩
      · simp only [if_neg hn] at htrans
        obtain ⟨rs', hrun, hresult, hpres⟩ :=
          one_freg_pipeline res (fun rd => Asm.Instruction.Pmovss_fi rd n)
            (fun _ => .Vsingle n) k code rs m v htrans
            (fun _ _ => hv) (fun _ => rfl)
        exact ⟨rs', hrun, hresult, fun r hd hr _ => hpres r hd hr⟩

private inductive HighMultiply where
  | signed32 | unsigned32 | signed64 | unsigned64

private def HighMultiply.operation : HighMultiply → Operation
  | .signed32 => .Omulhs
  | .unsigned32 => .Omulhu
  | .signed64 => .Omullhs
  | .unsigned64 => .Omullhu

private def HighMultiply.instr (op : HighMultiply)
    (src : Asm.ireg) : Asm.Instruction :=
  match op with
  | .signed32 => .Pimull_r src
  | .unsigned32 => .Pmull_r src
  | .signed64 => .Pimulq_r src
  | .unsigned64 => .Pmulq_r src

private def HighMultiply.low (op : HighMultiply) (x y : Val) : Val :=
  match op with
  | .signed32 | .unsigned32 => Val.mul x y
  | .signed64 | .unsigned64 => Val.mull x y

private def HighMultiply.high (op : HighMultiply) (x y : Val) : Val :=
  match op with
  | .signed32 => Val.mulhs x y
  | .unsigned32 => Val.mulhu x y
  | .signed64 => Val.mullhs x y
  | .unsigned64 => Val.mullhu x y

private theorem HighMultiply.transl_nil (op : HighMultiply)
    (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [] res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem HighMultiply.transl_one (op : HighMultiply)
    (a res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [a] res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem HighMultiply.transl_many (op : HighMultiply)
    (a b c : mreg) (rest : List mreg) (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation (a :: b :: c :: rest) res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem HighMultiply.transl_two (op : HighMultiply)
    (a b res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [a, b] res k =
      if a = .AX then
        if res = .DX then (do
          let src ← Asmgen.ireg_of b
          return op.instr src :: k)
        else Res.assertionFailed
      else Res.assertionFailed := by
  cases op <;> rfl

private theorem HighMultiply.eval_nil {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : HighMultiply) (m : Mem) :
    eval_operation genv sp op.operation [] m = none := by
  cases op <;> rfl

private theorem HighMultiply.eval_one {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : HighMultiply)
    (x : Val) (m : Mem) :
    eval_operation genv sp op.operation [x] m = none := by
  cases op <;> rfl

private theorem HighMultiply.eval_many {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : HighMultiply)
    (x y z : Val) (rest : List Val) (m : Mem) :
    eval_operation genv sp op.operation (x :: y :: z :: rest) m = none := by
  cases op <;> rfl

private theorem HighMultiply.eval_two {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : HighMultiply)
    (x y : Val) (m : Mem) :
    eval_operation genv sp op.operation [x, y] m = some (op.high x y) := by
  cases op <;> rfl

private theorem HighMultiply.exec {genv : Asm.genv} (fn : Asm.Function)
    (op : HighMultiply) (src : Asm.ireg) (rs : Asm.regset) (m : Mem) :
    Asm.exec_instr genv fn (op.instr src) rs m =
      .Next (Asm.nextinstr_nf
        (Asm.Pregmap.set (.IR .RDX)
          (op.high (rs (.IR .RAX)) (rs (.IR src)))
          (Asm.Pregmap.set (.IR .RAX)
            (op.low (rs (.IR .RAX)) (rs (.IR src))) rs))) m := by
  cases op <;> rfl

private theorem HighMultiply.destroyed (op : HighMultiply) :
    destroyed_by_op op.operation = [.AX, .DX] := by
  cases op <;> rfl

private theorem high_multiply_correct {genv : Asm.genv}
    {fn : Asm.Function} (op : HighMultiply) (args : List mreg)
    (res : mreg) (k code : Asm.code) (rs : Asm.regset) (m : Mem)
    (v : Val) : OpCorrect genv fn op.operation args res k code rs m v := by
  intro htrans heval
  cases args with
  | nil =>
      simp only [List.map] at heval
      rw [op.eval_nil] at heval
      contradiction
  | cons a rest =>
      cases rest with
      | nil =>
          simp only [List.map] at heval
          rw [op.eval_one] at heval
          contradiction
      | cons b rest =>
          cases rest with
          | cons c rest =>
              simp only [List.map] at heval
              rw [op.eval_many] at heval
              contradiction
          | nil =>
              rw [op.transl_two] at htrans
              simp only [List.map] at heval
              rw [op.eval_two] at heval
              by_cases ha : a = .AX
              · rw [if_pos ha] at htrans
                by_cases hr : res = .DX
                · rw [if_pos hr] at htrans
                  subst a
                  subst res
                  obtain ⟨src, hsrc, hcode⟩ := Res.bind_inversion htrans
                  simp only [pure, Res.ok.injEq] at hcode
                  subst code
                  have hpsrc := ireg_of_eq hsrc
                  have hv : v = op.high (rs (.IR .RAX)) (rs (.IR src)) := by
                    calc
                      v = op.high (rs (Asm.preg_of .AX))
                          (rs (Asm.preg_of b)) :=
                        (Option.some.inj heval).symm
                      _ = op.high (rs (.IR .RAX)) (rs (.IR src)) := by
                        rw [hpsrc]
                        rfl
                  let rs' := Asm.nextinstr_nf
                    (Asm.Pregmap.set (.IR .RDX)
                      (op.high (rs (.IR .RAX)) (rs (.IR src)))
                      (Asm.Pregmap.set (.IR .RAX)
                        (op.low (rs (.IR .RAX)) (rs (.IR src))) rs))
                  refine ⟨rs', ?_, ?_, ?_⟩
                  · exact .exec_straight_one (op.exec fn src rs m) (by
                      dsimp [rs']
                      unfold Asm.nextinstr_nf
                      rw [nextinstr_pc]
                      simp [Asm.undef_regs, Asm.Pregmap.set])
                  · subst v
                    change Val.lessdef _ (rs' (.IR .RDX))
                    dsimp [rs']
                    rw [nextinstr_nf_inv1 (by rfl)]
                    simp [Asm.Pregmap.set]
                  · intro r hdata hne hnotin
                    rw [op.destroyed] at hnotin
                    have hscratch : r ≠ .IR .RAX ∧ r ≠ .IR .RDX := by
                      simpa [preg_notin, Asm.preg_of] using hnotin
                    dsimp [rs']
                    rw [nextinstr_nf_inv1 hdata]
                    simp only [Asm.Pregmap.set]
                    rw [if_neg hscratch.2, if_neg hscratch.1]
                · rw [if_neg hr] at htrans
                  simp [Res.assertionFailed] at htrans
              · rw [if_neg ha] at htrans
                simp [Res.assertionFailed] at htrans

private theorem signed32_valid_of_flags (n d : Int32)
    (hz : I32.eq d I32.zero = false)
    (hov : I32.eq n (I32.repr I32.min_signed) = true →
      I32.eq d I32.mone = false) :
    d ≠ I32.zero ∧
      (n ≠ I32.repr I32.min_signed ∨ d ≠ I32.mone) := by
  constructor
  · intro hd
    subst d
    simp [I32.eq_true] at hz
  · by_cases hn : n = I32.repr I32.min_signed
    · right
      intro hd
      subst n
      subst d
      simp [I32.eq_true] at hov
    · exact Or.inl hn

private theorem unsigned32_valid_of_flag (d : Int32)
    (hz : I32.eq d I32.zero = false) : d ≠ I32.zero := by
  intro hd
  subst d
  simp [I32.eq_true] at hz

private theorem signed64_valid_of_flags (n d : Int64)
    (hz : I64.eq d I64.zero = false)
    (hov : I64.eq n (I64.repr I64.min_signed) = true →
      I64.eq d I64.mone = false) :
    d ≠ I64.zero ∧
      (n ≠ I64.repr I64.min_signed ∨ d ≠ I64.mone) := by
  constructor
  · intro hd
    subst d
    simp [I64.eq_true] at hz
  · by_cases hn : n = I64.repr I64.min_signed
    · right
      intro hd
      subst n
      subst d
      simp [I64.eq_true] at hov
    · exact Or.inl hn

private theorem unsigned64_valid_of_flag (d : Int64)
    (hz : I64.eq d I64.zero = false) : d ≠ I64.zero := by
  intro hd
  subst d
  simp [I64.eq_true] at hz

private theorem divs_success {x y v : Val}
    (h : Val.divs x y = some v) :
    ∃ n d : Int32, x = .Vint n ∧ y = .Vint d ∧
      d ≠ I32.zero ∧
      (n ≠ I32.repr I32.min_signed ∨ d ≠ I32.mone) ∧
      v = .Vint (I32.divs n d) := by
  cases x <;> cases y <;> simp [Val.divs] at h
  rename_i n d
  rcases h with ⟨⟨hz, hov⟩, hv⟩
  obtain ⟨hd, hover⟩ := signed32_valid_of_flags n d hz hov
  exact ⟨n, d, rfl, rfl, hd, hover, hv.symm⟩

private theorem mods_success {x y v : Val}
    (h : Val.mods x y = some v) :
    ∃ n d : Int32, x = .Vint n ∧ y = .Vint d ∧
      d ≠ I32.zero ∧
      (n ≠ I32.repr I32.min_signed ∨ d ≠ I32.mone) ∧
      v = .Vint (I32.mods n d) := by
  cases x <;> cases y <;> simp [Val.mods] at h
  rename_i n d
  rcases h with ⟨⟨hz, hov⟩, hv⟩
  obtain ⟨hd, hover⟩ := signed32_valid_of_flags n d hz hov
  exact ⟨n, d, rfl, rfl, hd, hover, hv.symm⟩

private theorem divu_success {x y v : Val}
    (h : Val.divu x y = some v) :
    ∃ n d : Int32, x = .Vint n ∧ y = .Vint d ∧
      d ≠ I32.zero ∧ v = .Vint (I32.divu n d) := by
  cases x <;> cases y <;> simp [Val.divu] at h
  rename_i n d
  rcases h with ⟨hz, hv⟩
  exact ⟨n, d, rfl, rfl, unsigned32_valid_of_flag d hz, hv.symm⟩

private theorem modu_success {x y v : Val}
    (h : Val.modu x y = some v) :
    ∃ n d : Int32, x = .Vint n ∧ y = .Vint d ∧
      d ≠ I32.zero ∧ v = .Vint (I32.modu n d) := by
  cases x <;> cases y <;> simp [Val.modu] at h
  rename_i n d
  rcases h with ⟨hz, hv⟩
  exact ⟨n, d, rfl, rfl, unsigned32_valid_of_flag d hz, hv.symm⟩

private theorem divls_success {x y v : Val}
    (h : Val.divls x y = some v) :
    ∃ n d : Int64, x = .Vlong n ∧ y = .Vlong d ∧
      d ≠ I64.zero ∧
      (n ≠ I64.repr I64.min_signed ∨ d ≠ I64.mone) ∧
      v = .Vlong (I64.divs n d) := by
  cases x <;> cases y <;> simp [Val.divls] at h
  rename_i n d
  rcases h with ⟨⟨hz, hov⟩, hv⟩
  obtain ⟨hd, hover⟩ := signed64_valid_of_flags n d hz hov
  exact ⟨n, d, rfl, rfl, hd, hover, hv.symm⟩

private theorem modls_success {x y v : Val}
    (h : Val.modls x y = some v) :
    ∃ n d : Int64, x = .Vlong n ∧ y = .Vlong d ∧
      d ≠ I64.zero ∧
      (n ≠ I64.repr I64.min_signed ∨ d ≠ I64.mone) ∧
      v = .Vlong (I64.mods n d) := by
  cases x <;> cases y <;> simp [Val.modls] at h
  rename_i n d
  rcases h with ⟨⟨hz, hov⟩, hv⟩
  obtain ⟨hd, hover⟩ := signed64_valid_of_flags n d hz hov
  exact ⟨n, d, rfl, rfl, hd, hover, hv.symm⟩

private theorem divlu_success {x y v : Val}
    (h : Val.divlu x y = some v) :
    ∃ n d : Int64, x = .Vlong n ∧ y = .Vlong d ∧
      d ≠ I64.zero ∧ v = .Vlong (I64.divu n d) := by
  cases x <;> cases y <;> simp [Val.divlu] at h
  rename_i n d
  rcases h with ⟨hz, hv⟩
  exact ⟨n, d, rfl, rfl, unsigned64_valid_of_flag d hz, hv.symm⟩

private theorem modlu_success {x y v : Val}
    (h : Val.modlu x y = some v) :
    ∃ n d : Int64, x = .Vlong n ∧ y = .Vlong d ∧
      d ≠ I64.zero ∧ v = .Vlong (I64.modu n d) := by
  cases x <;> cases y <;> simp [Val.modlu] at h
  rename_i n d
  rcases h with ⟨hz, hv⟩
  exact ⟨n, d, rfl, rfl, unsigned64_valid_of_flag d hz, hv.symm⟩

private inductive DivisionOp where
  | divs | divu | mods | modu | divls | divlu | modls | modlu

private def DivisionOp.operation : DivisionOp → Operation
  | .divs => .Odiv
  | .divu => .Odivu
  | .mods => .Omod
  | .modu => .Omodu
  | .divls => .Odivl
  | .divlu => .Odivlu
  | .modls => .Omodl
  | .modlu => .Omodlu

private def DivisionOp.result : DivisionOp → mreg
  | .divs | .divu | .divls | .divlu => .AX
  | .mods | .modu | .modls | .modlu => .DX

private def DivisionOp.eval (op : DivisionOp) (x y : Val) : Option Val :=
  match op with
  | .divs => Val.divs x y
  | .divu => Val.divu x y
  | .mods => Val.mods x y
  | .modu => Val.modu x y
  | .divls => Val.divls x y
  | .divlu => Val.divlu x y
  | .modls => Val.modls x y
  | .modlu => Val.modlu x y

private def DivisionOp.code (op : DivisionOp) (k : Asm.code) : Asm.code :=
  match op with
  | .divs | .mods => .Pcltd :: .Pidivl .RCX :: k
  | .divu | .modu => .Pxorl_r .RDX :: .Pdivl .RCX :: k
  | .divls | .modls => .Pcqto :: .Pidivq .RCX :: k
  | .divlu | .modlu => .Pxorq_r .RDX :: .Pdivq .RCX :: k

private theorem DivisionOp.transl_nil (op : DivisionOp)
    (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [] res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem DivisionOp.transl_one (op : DivisionOp)
    (a res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [a] res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem DivisionOp.transl_many (op : DivisionOp)
    (a b c : mreg) (rest : List mreg) (res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation (a :: b :: c :: rest) res k =
      .error (msg "Asmgen.transl_op") := by
  cases op <;> rfl

private theorem DivisionOp.transl_two (op : DivisionOp)
    (a b res : mreg) (k : Asm.code) :
    Asmgen.transl_op op.operation [a, b] res k =
      if a = .AX then
        if b = .CX then
          if res = op.result then .ok (op.code k)
          else Res.assertionFailed
        else Res.assertionFailed
      else Res.assertionFailed := by
  cases op <;> rfl

private theorem DivisionOp.eval_nil {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : DivisionOp) (m : Mem) :
    eval_operation genv sp op.operation [] m = none := by
  cases op <;> rfl

private theorem DivisionOp.eval_one {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : DivisionOp)
    (x : Val) (m : Mem) :
    eval_operation genv sp op.operation [x] m = none := by
  cases op <;> rfl

private theorem DivisionOp.eval_many {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : DivisionOp)
    (x y z : Val) (rest : List Val) (m : Mem) :
    eval_operation genv sp op.operation (x :: y :: z :: rest) m = none := by
  cases op <;> rfl

private theorem DivisionOp.eval_two {F V : Type}
    (genv : Genv.T F V) (sp : Val) (op : DivisionOp)
    (x y : Val) (m : Mem) :
    eval_operation genv sp op.operation [x, y] m = op.eval x y := by
  cases op <;> rfl

private theorem DivisionOp.destroyed (op : DivisionOp) :
    destroyed_by_op op.operation = [.AX, .DX] := by
  cases op <;> rfl

private theorem division_op_correct {genv : Asm.genv}
    {fn : Asm.Function} (op : DivisionOp) (args : List mreg)
    (res : mreg) (k code : Asm.code) (rs : Asm.regset) (m : Mem)
    (v : Val) : OpCorrect genv fn op.operation args res k code rs m v := by
  intro htrans heval
  cases args with
  | nil =>
      simp only [List.map] at heval
      rw [op.eval_nil] at heval
      contradiction
  | cons a rest =>
      cases rest with
      | nil =>
          simp only [List.map] at heval
          rw [op.eval_one] at heval
          contradiction
      | cons b rest =>
          cases rest with
          | cons c rest =>
              simp only [List.map] at heval
              rw [op.eval_many] at heval
              contradiction
          | nil =>
              rw [op.transl_two] at htrans
              simp only [List.map] at heval
              rw [op.eval_two] at heval
              by_cases ha : a = .AX
              · rw [if_pos ha] at htrans
                by_cases hb : b = .CX
                · rw [if_pos hb] at htrans
                  by_cases hr : res = op.result
                  · rw [if_pos hr] at htrans
                    subst a
                    subst b
                    subst res
                    simp only [Res.ok.injEq] at htrans
                    subst code
                    cases op with
                    | divs =>
                        obtain ⟨n, d, hax, hcx, hd, hover, hv⟩ :=
                          divs_success heval
                        obtain ⟨rs', hrun, hq, _hrem, hpres⟩ :=
                          exec_divs_mods_sequence k rs m n d hd hover hax hcx
                        refine ⟨rs', hrun, ?_, ?_⟩
                        · simp only [DivisionOp.result]
                          rw [show Asm.preg_of .AX = .IR .RAX by rfl, hq, hv]
                          exact .lessdef_refl _
                        · intro r hdata _ hnotin
                          change preg_notin r [.AX, .DX] at hnotin
                          have hs : r ≠ .IR .RAX ∧ r ≠ .IR .RDX := by
                            simpa [preg_notin, Asm.preg_of] using hnotin
                          exact hpres r hdata hs.1 hs.2
                    | divu =>
                        obtain ⟨n, d, hax, hcx, hd, hv⟩ := divu_success heval
                        obtain ⟨rs', hrun, hq, _hrem, hpres⟩ :=
                          exec_divu_modu_sequence k rs m n d hd hax hcx
                        refine ⟨rs', hrun, ?_, ?_⟩
                        · simp only [DivisionOp.result]
                          rw [show Asm.preg_of .AX = .IR .RAX by rfl, hq, hv]
                          exact .lessdef_refl _
                        · intro r hdata _ hnotin
                          change preg_notin r [.AX, .DX] at hnotin
                          have hs : r ≠ .IR .RAX ∧ r ≠ .IR .RDX := by
                            simpa [preg_notin, Asm.preg_of] using hnotin
                          exact hpres r hdata hs.1 hs.2
                    | mods =>
                        obtain ⟨n, d, hax, hcx, hd, hover, hv⟩ :=
                          mods_success heval
                        obtain ⟨rs', hrun, _hq, hrem, hpres⟩ :=
                          exec_divs_mods_sequence k rs m n d hd hover hax hcx
                        refine ⟨rs', hrun, ?_, ?_⟩
                        · simp only [DivisionOp.result]
                          rw [show Asm.preg_of .DX = .IR .RDX by rfl, hrem, hv]
                          exact .lessdef_refl _
                        · intro r hdata _ hnotin
                          change preg_notin r [.AX, .DX] at hnotin
                          have hs : r ≠ .IR .RAX ∧ r ≠ .IR .RDX := by
                            simpa [preg_notin, Asm.preg_of] using hnotin
                          exact hpres r hdata hs.1 hs.2
                    | modu =>
                        obtain ⟨n, d, hax, hcx, hd, hv⟩ := modu_success heval
                        obtain ⟨rs', hrun, _hq, hrem, hpres⟩ :=
                          exec_divu_modu_sequence k rs m n d hd hax hcx
                        refine ⟨rs', hrun, ?_, ?_⟩
                        · simp only [DivisionOp.result]
                          rw [show Asm.preg_of .DX = .IR .RDX by rfl, hrem, hv]
                          exact .lessdef_refl _
                        · intro r hdata _ hnotin
                          change preg_notin r [.AX, .DX] at hnotin
                          have hs : r ≠ .IR .RAX ∧ r ≠ .IR .RDX := by
                            simpa [preg_notin, Asm.preg_of] using hnotin
                          exact hpres r hdata hs.1 hs.2
                    | divls =>
                        obtain ⟨n, d, hax, hcx, hd, hover, hv⟩ :=
                          divls_success heval
                        obtain ⟨rs', hrun, hq, _hrem, hpres⟩ :=
                          exec_divls_modls_sequence k rs m n d hd hover hax hcx
                        refine ⟨rs', hrun, ?_, ?_⟩
                        · simp only [DivisionOp.result]
                          rw [show Asm.preg_of .AX = .IR .RAX by rfl, hq, hv]
                          exact .lessdef_refl _
                        · intro r hdata _ hnotin
                          change preg_notin r [.AX, .DX] at hnotin
                          have hs : r ≠ .IR .RAX ∧ r ≠ .IR .RDX := by
                            simpa [preg_notin, Asm.preg_of] using hnotin
                          exact hpres r hdata hs.1 hs.2
                    | divlu =>
                        obtain ⟨n, d, hax, hcx, hd, hv⟩ := divlu_success heval
                        obtain ⟨rs', hrun, hq, _hrem, hpres⟩ :=
                          exec_divlu_modlu_sequence k rs m n d hd hax hcx
                        refine ⟨rs', hrun, ?_, ?_⟩
                        · simp only [DivisionOp.result]
                          rw [show Asm.preg_of .AX = .IR .RAX by rfl, hq, hv]
                          exact .lessdef_refl _
                        · intro r hdata _ hnotin
                          change preg_notin r [.AX, .DX] at hnotin
                          have hs : r ≠ .IR .RAX ∧ r ≠ .IR .RDX := by
                            simpa [preg_notin, Asm.preg_of] using hnotin
                          exact hpres r hdata hs.1 hs.2
                    | modls =>
                        obtain ⟨n, d, hax, hcx, hd, hover, hv⟩ :=
                          modls_success heval
                        obtain ⟨rs', hrun, _hq, hrem, hpres⟩ :=
                          exec_divls_modls_sequence k rs m n d hd hover hax hcx
                        refine ⟨rs', hrun, ?_, ?_⟩
                        · simp only [DivisionOp.result]
                          rw [show Asm.preg_of .DX = .IR .RDX by rfl, hrem, hv]
                          exact .lessdef_refl _
                        · intro r hdata _ hnotin
                          change preg_notin r [.AX, .DX] at hnotin
                          have hs : r ≠ .IR .RAX ∧ r ≠ .IR .RDX := by
                            simpa [preg_notin, Asm.preg_of] using hnotin
                          exact hpres r hdata hs.1 hs.2
                    | modlu =>
                        obtain ⟨n, d, hax, hcx, hd, hv⟩ := modlu_success heval
                        obtain ⟨rs', hrun, _hq, hrem, hpres⟩ :=
                          exec_divlu_modlu_sequence k rs m n d hd hax hcx
                        refine ⟨rs', hrun, ?_, ?_⟩
                        · simp only [DivisionOp.result]
                          rw [show Asm.preg_of .DX = .IR .RDX by rfl, hrem, hv]
                          exact .lessdef_refl _
                        · intro r hdata _ hnotin
                          change preg_notin r [.AX, .DX] at hnotin
                          have hs : r ≠ .IR .RAX ∧ r ≠ .IR .RDX := by
                            simpa [preg_notin, Asm.preg_of] using hnotin
                          exact hpres r hdata hs.1 hs.2
                  · rw [if_neg hr] at htrans
                    simp [Res.assertionFailed] at htrans
                · rw [if_neg hb] at htrans
                  simp [Res.assertionFailed] at htrans
              · rw [if_neg ha] at htrans
                simp [Res.assertionFailed] at htrans

private theorem lea32_correct {genv : Asm.genv} {fn : Asm.Function}
    (addr : Addressing) (args : List mreg) (res : mreg)
    (k code : Asm.code) (rs : Asm.regset) (m : Mem) (v : Val) :
    OpCorrect genv fn (.Olea addr) args res k code rs m v := by
  intro htrans heval
  change (do
    let am ← Asmgen.transl_addressing addr args
    let rd ← Asmgen.ireg_of res
    return Asm.Instruction.Pleal rd (Asmgen.normalize_addrmode_32 am) :: k) =
      .ok code at htrans
  change eval_addressing32 genv (rs (.IR .RSP)) addr
    ((args.map Asm.preg_of).map rs) = some v at heval
  obtain ⟨am, ham, hrest⟩ := Res.bind_inversion htrans
  obtain ⟨rd, hrd, hcode⟩ := Res.bind_inversion hrest
  simp only [pure, Res.ok.injEq] at hcode
  subst code
  have hpreg := ireg_of_eq hrd
  have haddr := transl_addressing_mode_32_correct ham heval
  have hvalue : Val.lessdef v
      (Asm.eval_addrmode32 genv (Asmgen.normalize_addrmode_32 am) rs) := by
    rw [normalize_addrmode_32_correct]
    exact haddr
  obtain ⟨rs', hrun, hresult, hpres⟩ :=
    exec_one_set_correct
      (Asm.Instruction.Pleal rd (Asmgen.normalize_addrmode_32 am)) k rs m (.IR rd)
      (Asm.eval_addrmode32 genv (Asmgen.normalize_addrmode_32 am) rs)
      (by rfl) (by rfl)
  refine ⟨rs', hrun, ?_, ?_⟩
  · rw [hpreg, hresult]
    exact hvalue
  · intro r hdata hne _
    exact hpres r hdata (by simpa [hpreg] using hne)

private theorem lea64_correct {genv : Asm.genv} {fn : Asm.Function}
    (addr : Addressing) (args : List mreg) (res : mreg)
    (k code : Asm.code) (rs : Asm.regset) (m : Mem) (v : Val) :
    OpCorrect genv fn (.Oleal addr) args res k code rs m v := by
  intro htrans heval
  change (do
    let am ← Asmgen.transl_addressing addr args
    let rd ← Asmgen.ireg_of res
    match Asmgen.normalize_addrmode_64 am with
    | (am', none) => return Asm.Instruction.Pleaq rd am' :: k
    | (am', some delta) =>
        return Asm.Instruction.Pleaq rd am' ::
          Asm.Instruction.Paddq_ri rd delta :: k) = .ok code at htrans
  change eval_addressing64 genv (rs (.IR .RSP)) addr
    ((args.map Asm.preg_of).map rs) = some v at heval
  obtain ⟨am, ham, hrest⟩ := Res.bind_inversion htrans
  obtain ⟨rd, hrd, hcode⟩ := Res.bind_inversion hrest
  have hpreg := ireg_of_eq hrd
  have haddr := transl_addressing_mode_64_correct ham heval
  have hnorm := normalize_addrmode_64_correct genv am rs
  cases hnormalize : Asmgen.normalize_addrmode_64 am with
  | mk am' delta =>
      rw [hnormalize] at hcode hnorm
      cases delta with
      | none =>
          simp only [pure, Res.ok.injEq] at hcode
          subst code
          obtain ⟨rs', hrun, hresult, hpres⟩ :=
            exec_one_set_correct (Asm.Instruction.Pleaq rd am') k rs m
              (.IR rd) (Asm.eval_addrmode64 genv am' rs) (by rfl) (by rfl)
          refine ⟨rs', hrun, ?_, ?_⟩
          · rw [hpreg, hresult]
            rw [hnorm] at haddr
            exact haddr
          · intro r hdata hne _
            exact hpres r hdata (by simpa [hpreg] using hne)
      | some delta =>
          simp only [pure, Res.ok.injEq] at hcode
          subst code
          let w₁ := Asm.eval_addrmode64 genv am' rs
          let rs₁ := Asm.nextinstr (Asm.Pregmap.set (.IR rd) w₁ rs)
          let w₂ := Val.addl (rs₁ (.IR rd)) (.Vlong delta)
          let rs₂ := Asm.nextinstr_nf
            (Asm.Pregmap.set (.IR rd) w₂ rs₁)
          have hrs₁ : rs₁ (.IR rd) = w₁ :=
            nextinstr_set_ireg_same rs rd w₁
          have hrs₂ : rs₂ (.IR rd) = w₂ :=
            nextinstr_nf_set_ireg_same rs₁ rd w₂
          refine ⟨rs₂, ?_, ?_, ?_⟩
          · exact exec_straight_two (rs₂ := rs₁) (rs₃ := rs₂) rfl rfl
              (nextinstr_set_ireg_pc rs rd w₁)
              (nextinstr_nf_set_ireg_pc rs₁ rd w₂)
          · rw [hpreg, hrs₂]
            dsimp [w₂]
            rw [hrs₁]
            rw [hnorm] at haddr
            exact haddr
          · intro r hdata hne _
            dsimp [rs₂]
            rw [nextinstr_nf_set_ireg_other rs₁ rd w₂ r hdata
              (by simpa [hpreg] using hne)]
            dsimp [rs₁]
            exact nextinstr_set_ireg_other rs rd w₁ r hdata
              (by simpa [hpreg] using hne)

private theorem cmp_op_correct {genv : Asm.genv} {fn : Asm.Function}
    (cond : Condition) (args : List mreg) (res : mreg)
    (k code : Asm.code) (rs : Asm.regset) (m : Mem) (v : Val) :
    OpCorrect genv fn (.Ocmp cond) args res k code rs m v := by
  intro htrans heval
  change (do
    let rd ← Asmgen.ireg_of res
    Asmgen.transl_cond cond args
      (Asmgen.mk_setcc (Asmgen.testcond_for_condition cond) rd k)) =
        .ok code at htrans
  change some (Val.of_optbool
    (eval_condition cond ((args.map Asm.preg_of).map rs) m)) =
      some v at heval
  exact transl_op_cmp_correct cond args res k code rs m v htrans
    (Option.some.inj heval)

private theorem sel_op_correct {genv : Asm.genv} {fn : Asm.Function}
    (cond : Condition) (ty : Typ) (args : List mreg) (res : mreg)
    (k code : Asm.code) (rs : Asm.regset) (m : Mem) (v : Val) :
    OpCorrect genv fn (.Osel cond ty) args res k code rs m v := by
  intro htrans heval
  cases args with
  | nil =>
      change none = some v at heval
      contradiction
  | cons a₁ rest =>
      cases rest with
      | nil =>
          change none = some v at heval
          contradiction
      | cons a₂ rest =>
          change (if a₁ = res then (do
            let rd ← Asmgen.ireg_of res
            let r₂ ← Asmgen.ireg_of a₂
            Asmgen.transl_sel cond rest rd r₂ k)
            else Res.assertionFailed) = .ok code at htrans
          change some (Val.select
            (eval_condition cond ((rest.map Asm.preg_of).map rs) m)
            (rs (Asm.preg_of a₁)) (rs (Asm.preg_of a₂)) ty) =
              some v at heval
          by_cases hres : a₁ = res
          · rw [if_pos hres] at htrans
            obtain ⟨rs', hrun, hvalue, hpres⟩ :=
              transl_op_sel_correct cond ty a₁ a₂ res rest
                k code rs m v hres htrans (Option.some.inj heval)
            exact ⟨rs', hrun, hvalue, fun r hd hn _ => hpres r hd hn⟩
          · rw [if_neg hres] at htrans
            simp [Res.assertionFailed] at htrans

private theorem makelong_untranslatable {genv : Asm.genv}
    {fn : Asm.Function} (args : List mreg) (res : mreg)
    (k code : Asm.code) (rs : Asm.regset) (m : Mem) (v : Val) :
    OpCorrect genv fn .Omakelong args res k code rs m v := by
  intro htrans _
  change Res.error (msg "Asmgen.transl_op") = .ok code at htrans
  contradiction

private theorem highlong_untranslatable {genv : Asm.genv}
    {fn : Asm.Function} (args : List mreg) (res : mreg)
    (k code : Asm.code) (rs : Asm.regset) (m : Mem) (v : Val) :
    OpCorrect genv fn .Ohighlong args res k code rs m v := by
  intro htrans _
  change Res.error (msg "Asmgen.transl_op") = .ok code at htrans
  contradiction

private theorem id_valid_pointer {m₁ m₂ : Mem} (hext : Mem.extends m₁ m₂) :
    ∀ b₁ ofs b₂ delta, inject_id b₁ = some (b₂, delta) →
      Mem.valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      Mem.valid_pointer m₂ b₂
        (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true := by
  intro b₁ ofs b₂ delta hf hp
  simp [inject_id] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have hz : POfs.repr (0 : Int) = POfs.zero := rfl
  rw [hz, POfs.add_zero]
  exact Mem.valid_pointer_extends hext hp

private theorem id_weak_pointer {m₁ m₂ : Mem} (hext : Mem.extends m₁ m₂) :
    ∀ b₁ ofs b₂ delta, inject_id b₁ = some (b₂, delta) →
      Mem.weak_valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      Mem.weak_valid_pointer m₂ b₂
        (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true := by
  intro b₁ ofs b₂ delta hf hp
  simp [inject_id] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have hz : POfs.repr (0 : Int) = POfs.zero := rfl
  rw [hz, POfs.add_zero]
  exact Mem.weak_valid_pointer_extends hext hp

private theorem id_no_overflow {m : Mem} :
    ∀ b₁ ofs b₂ delta, inject_id b₁ = some (b₂, delta) →
      Mem.weak_valid_pointer m b₁ (POfs.unsigned ofs) = true →
      0 ≤ POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ∧
      POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ≤
        POfs.max_unsigned := by
  intro b₁ ofs b₂ delta hf _
  simp [inject_id] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have hz : POfs.repr (0 : Int) = POfs.zero := rfl
  rw [hz]
  have hu : POfs.unsigned POfs.zero = 0 := rfl
  rw [hu]
  simpa [POfs.unsigned, POfs.max_unsigned] using I64.unsigned_range_2 ofs

private theorem id_different_pointers {m : Mem} :
    ∀ b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂,
      b₁ ≠ b₂ →
      Mem.valid_pointer m b₁ (POfs.unsigned ofs₁) = true →
      Mem.valid_pointer m b₂ (POfs.unsigned ofs₂) = true →
      inject_id b₁ = some (b₁', delta₁) →
      inject_id b₂ = some (b₂', delta₂) →
      b₁' ≠ b₂' ∨
        POfs.unsigned (POfs.add ofs₁ (POfs.repr delta₁)) ≠
          POfs.unsigned (POfs.add ofs₂ (POfs.repr delta₂)) := by
  intro b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂ hne _ _ hf₁ hf₂
  simp [inject_id] at hf₁ hf₂
  obtain ⟨rfl, rfl⟩ := hf₁
  obtain ⟨rfl, rfl⟩ := hf₂
  exact Or.inl hne

/-- `Op.eval_operation_lessdef`, specialized to the identity injection that
characterizes memory extension. -/
theorem eval_operation_lessdef {F V : Type} {genv : Genv.T F V}
    {sp : Val} {op : Operation} {vl₁ vl₂ : List Val} {v₁ : Val}
    {m₁ m₂ : Mem} (hvals : Val.lessdef_list vl₁ vl₂)
    (hext : Mem.extends m₁ m₂)
    (heval : eval_operation genv sp op vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation genv sp op vl₂ m₂ = some v₂ ∧
      Val.lessdef v₁ v₂ := by
  obtain ⟨v₂, heval₂, hinj⟩ := eval_operation_inj genv genv
    (id_valid_pointer hext) (id_weak_pointer hext) id_no_overflow
    id_different_pointers
    (fun _ _ _ => (val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_list_lessdef _ _).mp hvals) heval
  exact ⟨v₂, heval₂, (val_inject_lessdef _ _).mpr hinj⟩

/-- `Op.eval_condition_lessdef`. -/
theorem eval_condition_lessdef {cond : Condition} {vl₁ vl₂ : List Val}
    {b : Bool} {m₁ m₂ : Mem} (hvals : Val.lessdef_list vl₁ vl₂)
    (hext : Mem.extends m₁ m₂)
    (heval : eval_condition cond vl₁ m₁ = some b) :
    eval_condition cond vl₂ m₂ = some b := by
  exact eval_condition_inj (id_valid_pointer hext) (id_weak_pointer hext)
    id_no_overflow id_different_pointers
    ((val_inject_list_lessdef _ _).mp hvals) heval

/-- `Op.eval_addressing_lessdef`. -/
theorem eval_addressing_lessdef {F V : Type} {genv : Genv.T F V}
    {sp : Val} {addr : Addressing} {vl₁ vl₂ : List Val} {v₁ : Val}
    (hvals : Val.lessdef_list vl₁ vl₂)
    (heval : eval_addressing genv sp addr vl₁ = some v₁) :
    ∃ v₂, eval_addressing genv sp addr vl₂ = some v₂ ∧
      Val.lessdef v₁ v₂ := by
  obtain ⟨v₂, heval₂, hinj⟩ := eval_addressing_inj genv genv
    (fun _ _ _ => (val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_list_lessdef _ _).mp hvals) heval
  exact ⟨v₂, heval₂, (val_inject_lessdef _ _).mpr hinj⟩

private theorem op_neg_correct {genv : Asm.genv} {fn : Asm.Function}
    (args : List mreg) (res : mreg) (k code : Asm.code)
    (rs : Asm.regset) (m : Mem) (v : Val) :
    OpCorrect genv fn .Oneg args res k code rs m v := by
  intro htrans heval
  cases args with
  | nil =>
      change none = some v at heval
      contradiction
  | cons a rest =>
      cases rest with
      | cons b rest =>
          change none = some v at heval
          contradiction
      | nil =>
          change (if a = res then (do
            let rd ← Asmgen.ireg_of res
            return .Pnegl rd :: k) else Res.assertionFailed) =
              .ok code at htrans
          change some (Val.neg (rs (Asm.preg_of a))) = some v at heval
          by_cases ha : a = res
          · rw [if_pos ha] at htrans
            subst a
            obtain ⟨rd, hrd, hcode⟩ := Res.bind_inversion htrans
            simp only [pure, Res.ok.injEq] at hcode
            subst code
            cases heval
            have hpreg := ireg_of_eq hrd
            obtain ⟨rs', hrun, hresult, hpres⟩ :=
              finish_one_nf_set res (.IR rd) (.Pnegl rd) k rs m
                (Val.neg (rs (Asm.preg_of res)))
                (Val.neg (rs (.IR rd))) hpreg (by rw [hpreg]) rfl
            exact ⟨rs', hrun, hresult, fun r hd hn _ => hpres r hd hn⟩
          · rw [if_neg ha] at htrans
            simp [Res.assertionFailed] at htrans

/-- `Asmgenproof1.transl_op_correct`. Every successfully translated x86
operation executes straight-line code that computes a less-defined result and
preserves all non-result registers outside its declared clobber set. -/
theorem transl_op_correct {genv : Asm.genv} {fn : Asm.Function}
    (op : Operation) (args : List mreg) (res : mreg)
    (k code : Asm.code) (rs : Asm.regset) (m : Mem) (v : Val)
    (htrans : Asmgen.transl_op op args res k = .ok code)
    (heval : eval_operation genv (rs (.IR .RSP)) op
      ((args.map Asm.preg_of).map rs) m = some v) :
    ∃ rs',
      exec_straight genv fn code rs m k rs' m ∧
      Val.lessdef v (rs' (Asm.preg_of res)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of res →
        preg_notin r (destroyed_by_op op) → rs' r = rs r := by
  cases op with
  | Omove => exact move_correct args res k code rs m v htrans heval
  | Ointconst n =>
      exact intconst_correct n args res k code rs m v htrans heval
  | Olongconst n =>
      exact longconst_correct n args res k code rs m v htrans heval
  | Ofloatconst n =>
      exact floatconst_correct n args res k code rs m v htrans heval
  | Osingleconst n =>
      exact singleconst_correct n args res k code rs m v htrans heval
  | Oindirectsymbol id =>
      exact indirectsymbol_correct id args res k code rs m v htrans heval
  | Ocast8signed =>
      exact byte_cast_correct .signed args res k code rs m v htrans heval
  | Ocast8unsigned =>
      exact byte_cast_correct .unsigned args res k code rs m v htrans heval
  | Ocast16signed =>
      exact direct_int_cast_correct .sign16 args res k code rs m v htrans heval
  | Ocast16unsigned =>
      exact direct_int_cast_correct .zero16 args res k code rs m v htrans heval
  | Oneg =>
      exact plain_int_unary_correct .neg args res k code rs m v htrans heval
  | Osub =>
      exact plain_int_binary_correct .sub args res k code rs m v htrans heval
  | Omul =>
      exact plain_int_binary_correct .mul args res k code rs m v htrans heval
  | Omulimm n =>
      exact plain_int_unary_correct (.mulImm n) args res k code rs m v
        htrans heval
  | Omulhs =>
      exact high_multiply_correct .signed32 args res k code rs m v htrans heval
  | Omulhu =>
      exact high_multiply_correct .unsigned32 args res k code rs m v
        htrans heval
  | Odiv =>
      exact division_op_correct .divs args res k code rs m v htrans heval
  | Odivu =>
      exact division_op_correct .divu args res k code rs m v htrans heval
  | Omod =>
      exact division_op_correct .mods args res k code rs m v htrans heval
  | Omodu =>
      exact division_op_correct .modu args res k code rs m v htrans heval
  | Oand =>
      exact plain_int_binary_correct .and args res k code rs m v htrans heval
  | Oandimm n =>
      exact plain_int_unary_correct (.andImm n) args res k code rs m v
        htrans heval
  | Oor =>
      exact plain_int_binary_correct .or args res k code rs m v htrans heval
  | Oorimm n =>
      exact plain_int_unary_correct (.orImm n) args res k code rs m v
        htrans heval
  | Oxor =>
      exact plain_int_binary_correct .xor args res k code rs m v htrans heval
  | Oxorimm n =>
      exact plain_int_unary_correct (.xorImm n) args res k code rs m v
        htrans heval
  | Onot =>
      exact plain_int_unary_correct .not args res k code rs m v htrans heval
  | Oshl =>
      exact register_shift_correct .shl args res k code rs m v htrans heval
  | Oshlimm n =>
      exact plain_int_unary_correct (.shlImm n) args res k code rs m v
        htrans heval
  | Oshr =>
      exact register_shift_correct .shr args res k code rs m v htrans heval
  | Oshrimm n =>
      exact plain_int_unary_correct (.shrImm n) args res k code rs m v
        htrans heval
  | Oshrximm n =>
      exact shrximm_op_correct n args res k code rs m v htrans heval
  | Oshru =>
      exact register_shift_correct .shru args res k code rs m v htrans heval
  | Oshruimm n =>
      exact plain_int_unary_correct (.shruImm n) args res k code rs m v
        htrans heval
  | Ororimm n =>
      exact plain_int_unary_correct (.rorImm n) args res k code rs m v
        htrans heval
  | Oshldimm n =>
      exact plain_int_binary_correct (.shld n) args res k code rs m v
        htrans heval
  | Olea addr =>
      exact lea32_correct addr args res k code rs m v htrans heval
  | Omakelong =>
      exact makelong_untranslatable args res k code rs m v htrans heval
  | Olowlong =>
      exact lowlong_correct args res k code rs m v htrans heval
  | Ohighlong =>
      exact highlong_untranslatable args res k code rs m v htrans heval
  | Ocast32signed =>
      exact direct_int_cast_correct .sign32 args res k code rs m v htrans heval
  | Ocast32unsigned =>
      exact direct_int_cast_correct .zero32 args res k code rs m v htrans heval
  | Onegl =>
      exact plain_long_unary_correct .neg args res k code rs m v htrans heval
  | Oaddlimm n =>
      exact plain_long_unary_correct (.addImm n) args res k code rs m v
        htrans heval
  | Osubl =>
      exact plain_long_binary_correct .sub args res k code rs m v htrans heval
  | Omull =>
      exact plain_long_binary_correct .mul args res k code rs m v htrans heval
  | Omullimm n =>
      exact plain_long_unary_correct (.mulImm n) args res k code rs m v
        htrans heval
  | Omullhs =>
      exact high_multiply_correct .signed64 args res k code rs m v htrans heval
  | Omullhu =>
      exact high_multiply_correct .unsigned64 args res k code rs m v
        htrans heval
  | Odivl =>
      exact division_op_correct .divls args res k code rs m v htrans heval
  | Odivlu =>
      exact division_op_correct .divlu args res k code rs m v htrans heval
  | Omodl =>
      exact division_op_correct .modls args res k code rs m v htrans heval
  | Omodlu =>
      exact division_op_correct .modlu args res k code rs m v htrans heval
  | Oandl =>
      exact plain_long_binary_correct .and args res k code rs m v htrans heval
  | Oandlimm n =>
      exact plain_long_unary_correct (.andImm n) args res k code rs m v
        htrans heval
  | Oorl =>
      exact plain_long_binary_correct .or args res k code rs m v htrans heval
  | Oorlimm n =>
      exact plain_long_unary_correct (.orImm n) args res k code rs m v
        htrans heval
  | Oxorl =>
      exact plain_long_binary_correct .xor args res k code rs m v htrans heval
  | Oxorlimm n =>
      exact plain_long_unary_correct (.xorImm n) args res k code rs m v
        htrans heval
  | Onotl =>
      exact plain_long_unary_correct .not args res k code rs m v htrans heval
  | Oshll =>
      exact register_shift_correct .shll args res k code rs m v htrans heval
  | Oshllimm n =>
      exact plain_long_unary_correct (.shlImm n) args res k code rs m v
        htrans heval
  | Oshrl =>
      exact register_shift_correct .shrl args res k code rs m v htrans heval
  | Oshrlimm n =>
      exact plain_long_unary_correct (.shrImm n) args res k code rs m v
        htrans heval
  | Oshrxlimm n =>
      exact shrxlimm_op_correct n args res k code rs m v htrans heval
  | Oshrlu =>
      exact register_shift_correct .shrlu args res k code rs m v htrans heval
  | Oshrluimm n =>
      exact plain_long_unary_correct (.shruImm n) args res k code rs m v
        htrans heval
  | Ororlimm n =>
      exact plain_long_unary_correct (.rorImm n) args res k code rs m v
        htrans heval
  | Oleal addr =>
      exact lea64_correct addr args res k code rs m v htrans heval
  | Onegf =>
      exact plain_float_unary_correct .neg args res k code rs m v htrans heval
  | Oabsf =>
      exact plain_float_unary_correct .abs args res k code rs m v htrans heval
  | Oaddf =>
      exact plain_float_binary_correct .add args res k code rs m v htrans heval
  | Osubf =>
      exact plain_float_binary_correct .sub args res k code rs m v htrans heval
  | Omulf =>
      exact plain_float_binary_correct .mul args res k code rs m v htrans heval
  | Odivf =>
      exact plain_float_binary_correct .div args res k code rs m v htrans heval
  | Omaxf =>
      exact plain_float_binary_correct .max args res k code rs m v htrans heval
  | Ominf =>
      exact plain_float_binary_correct .min args res k code rs m v htrans heval
  | Onegfs =>
      exact plain_float_unary_correct .negSingle args res k code rs m v
        htrans heval
  | Oabsfs =>
      exact plain_float_unary_correct .absSingle args res k code rs m v
        htrans heval
  | Oaddfs =>
      exact plain_float_binary_correct .addSingle args res k code rs m v
        htrans heval
  | Osubfs =>
      exact plain_float_binary_correct .subSingle args res k code rs m v
        htrans heval
  | Omulfs =>
      exact plain_float_binary_correct .mulSingle args res k code rs m v
        htrans heval
  | Odivfs =>
      exact plain_float_binary_correct .divSingle args res k code rs m v
        htrans heval
  | Osingleoffloat =>
      exact direct_float_cast_correct .toSingle args res k code rs m v
        htrans heval
  | Ofloatofsingle =>
      exact direct_float_cast_correct .toDouble args res k code rs m v
        htrans heval
  | Ointoffloat =>
      exact float_to_int_conversion_correct .intOfFloat args res k code rs m v
        htrans heval
  | Ofloatofint =>
      exact int_to_float_conversion_correct .floatOfInt args res k code rs m v
        htrans heval
  | Ointofsingle =>
      exact float_to_int_conversion_correct .intOfSingle args res k code rs m v
        htrans heval
  | Osingleofint =>
      exact int_to_float_conversion_correct .singleOfInt args res k code rs m v
        htrans heval
  | Olongoffloat =>
      exact float_to_int_conversion_correct .longOfFloat args res k code rs m v
        htrans heval
  | Ofloatoflong =>
      exact int_to_float_conversion_correct .floatOfLong args res k code rs m v
        htrans heval
  | Olongofsingle =>
      exact float_to_int_conversion_correct .longOfSingle args res k code rs m v
        htrans heval
  | Osingleoflong =>
      exact int_to_float_conversion_correct .singleOfLong args res k code rs m v
        htrans heval
  | Ocmp cond =>
      exact cmp_op_correct cond args res k code rs m v htrans heval
  | Osel cond ty =>
      exact sel_op_correct cond ty args res k code rs m v htrans heval

/-- The `Mop` payload used by `Asmgenproof.step_simulation`: operation
evaluation is transported across the preserved global environment, register
agreement, and memory extension, then discharged by `transl_op_correct`. -/
theorem transl_op_correct_agree {F V : Type} (sourceGenv : Genv.T F V)
    (targetGenv : Asm.genv) {fn : Asm.Function}
    (hsymbols : ∀ id,
      Genv.find_symbol targetGenv id = Genv.find_symbol sourceGenv id)
    {ms : Mach.regset} {sp : Val} {rs : Asm.regset}
    {m m' : Mem} {op : Operation} {args : List mreg} {res : mreg}
    {v : Val} {k code : Asm.code}
    (hagree : agree ms sp rs) (hext : Mem.extends m m')
    (heval : eval_operation sourceGenv sp op (args.map ms) m = some v)
    (htrans : Asmgen.transl_op op args res k = .ok code) :
    ∃ rs',
      exec_straight targetGenv fn code rs m' k rs' m' ∧
      agree (Mach.Regmap.set res v
        (Mach.undef_regs (destroyed_by_op op) ms)) sp rs' := by
  have hevalTarget :
      eval_operation targetGenv sp op (args.map ms) m = some v := by
    rw [eval_operation_preserved sourceGenv targetGenv hsymbols]
    exact heval
  obtain ⟨v', heval', hvalue⟩ := eval_operation_lessdef
    (preg_vals hagree args) hext hevalTarget
  rw [sp_val hagree] at heval'
  obtain ⟨rs', hrun, hresult, hpres⟩ :=
    transl_op_correct op args res k code rs m' v' htrans heval'
  refine ⟨rs', hrun, ?_⟩
  exact agree_set_undef_mreg hagree
    (Val.lessdef_trans _ _ _ hvalue hresult) hpres

/-- The complete `Mop` branch of `Asmgenproof.step_simulation`.  This theorem
is downstream of `Asmgenproof.lean`, avoiding an import cycle while exposing
the exact diagram needed by the eventual all-instruction dispatcher. -/
theorem step_simulation_Mop [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {s : List Mach.Stackframe} {fb : Block} {sp : Val}
    {op : Operation} {args : List mreg} {res : mreg} {c : Mach.code}
    {ms ms₂ : Mach.regset} {m : Mem} {v : Val}
    (heval : eval_operation (Genv.globalenv prog) sp op (args.map ms) m =
      some v)
    (hregs : ms₂ = Mach.Regmap.set res v
      (Mach.undef_regs (destroyed_by_op op) ms))
    {target : Asm.State}
    (hmatch : match_states prog
      (.State s fb sp (.Mop op args res :: c) ms m) target) :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) target E0 target' ∧
      match_states prog (.State s fb sp c ms₂ m) target' := by
  subst ms₂
  cases hmatch with
  | match_states_intro _ _ _ _ ep _ _ m' rs f tf tc hstack hfind hext hat
      hagree haxp =>
      apply exec_straight_steps prog tprog TRANSF hstack hext hfind hat
      intro k code htrans
      change Asmgen.transl_op op args res k = .ok code at htrans
      obtain ⟨rs', hrun, hagree'⟩ := transl_op_correct_agree
        (Genv.globalenv prog) (Genv.globalenv tprog)
        (fun id => symbols_preserved prog tprog TRANSF id)
        hagree hext heval htrans
      exact ⟨rs', hrun, hagree', by simp [Asmgen.it1_is_parent]⟩

private theorem step_simulation_Mlabel [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {s : List Mach.Stackframe} {fb : Block} {sp : Val}
    {lbl : Mach.label} {c : Mach.code} {ms : Mach.regset} {m : Mem}
    {target : Asm.State}
    (hmatch : match_states prog
      (.State s fb sp (.Mlabel lbl :: c) ms m) target) :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) target E0 target' ∧
      match_states prog (.State s fb sp c ms m) target' := by
  cases hmatch with
  | match_states_intro _ _ _ _ ep _ _ m' rs f tf tc hstack hfind hext hat
      hagree haxp =>
      apply exec_straight_steps prog tprog TRANSF hstack hext hfind hat
      intro k code htrans
      change Res.ok (Asm.Instruction.Plabel lbl :: k) = Res.ok code at htrans
      simp only [Res.ok.injEq] at htrans
      subst code
      exact ⟨Asm.nextinstr rs,
        .exec_straight_one rfl (nextinstr_pc rs),
        agree_nextinstr hagree,
        by simp [Asmgen.it1_is_parent]⟩

private theorem step_simulation_Mgetstack [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {s : List Mach.Stackframe} {fb : Block} {sp : Val}
    {ofs : Ptrofs} {ty : Typ} {dst : mreg} {c : Mach.code}
    {ms : Mach.regset} {m : Mem} {v : Val}
    (hload : Mach.load_stack m sp ty ofs = some v)
    {target : Asm.State}
    (hmatch : match_states prog
      (.State s fb sp (.Mgetstack ofs ty dst :: c) ms m) target) :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) target E0 target' ∧
      match_states prog
        (.State s fb sp c (Mach.Regmap.set dst v ms) m) target' := by
  cases hmatch with
  | match_states_intro _ _ _ _ ep _ _ m' rs f tf tc hstack hfind hext hat
      hagree haxp =>
      obtain ⟨v', hload', hvalue⟩ := Mem.loadv_extends hext
        (by simpa [Mach.load_stack] using hload) (.lessdef_refl _)
      rw [sp_val hagree] at hload'
      apply exec_straight_steps prog tprog TRANSF hstack hext hfind hat
      intro k code htrans
      change Asmgen.loadind .RSP ofs ty dst k = .ok code at htrans
      obtain ⟨rs', hrun, hresult, hpres⟩ :=
        loadind_correct htrans hload'
      refine ⟨rs', hrun, ?_, ?_⟩
      · apply agree_set_mreg hagree
        · rw [hresult]
          exact hvalue
        · exact hpres
      · simp [Asmgen.it1_is_parent]

private theorem step_simulation_Msetstack [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {s : List Mach.Stackframe} {fb : Block} {sp : Val}
    {src : mreg} {ofs : Ptrofs} {ty : Typ} {c : Mach.code}
    {ms ms₂ : Mach.regset} {m m₂ : Mem}
    (hstore : Mach.store_stack m sp ty ofs (ms src) = some m₂)
    (hregs : ms₂ = Mach.undef_regs (destroyed_by_setstack ty) ms)
    {target : Asm.State}
    (hmatch : match_states prog
      (.State s fb sp (.Msetstack src ofs ty :: c) ms m) target) :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) target E0 target' ∧
      match_states prog (.State s fb sp c ms₂ m₂) target' := by
  subst ms₂
  cases hmatch with
  | match_states_intro _ _ _ _ ep _ _ m' rs f tf tc hstack hfind hext hat
      hagree haxp =>
      obtain ⟨m₂', hstore', hext'⟩ := Mem.storev_extends hext
        (by simpa [Mach.store_stack] using hstore) (.lessdef_refl _)
        (preg_val hagree src)
      rw [sp_val hagree] at hstore'
      apply exec_straight_steps prog tprog TRANSF hstack hext' hfind hat
      intro k code htrans
      change Asmgen.storeind src .RSP ofs ty k = .ok code at htrans
      obtain ⟨rs', hrun, hpres⟩ := storeind_correct htrans hstore'
      refine ⟨rs', hrun, agree_undef_regs hagree hpres, ?_⟩
      intro hep
      have hep' : ep = true := by
        simpa [Asmgen.it1_is_parent] using hep
      have hnot : preg_notin (.IR .RAX) (destroyed_by_setstack ty) := by
        cases ty <;> simp [destroyed_by_setstack, preg_notin, Asm.preg_of]
      rw [hpres (.IR .RAX) rfl hnot]
      exact haxp hep'

private theorem step_simulation_Mload [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {s : List Mach.Stackframe} {fb : Block} {sp : Val}
    {chunk : MemoryChunk} {addr : Addressing} {args : List mreg}
    {dst : mreg} {c : Mach.code} {ms ms₂ : Mach.regset} {m : Mem}
    {a v : Val}
    (haddr : eval_addressing (Genv.globalenv prog) sp addr (args.map ms) =
      some a)
    (hload : Mem.loadv chunk m a = some v)
    (hregs : ms₂ = Mach.Regmap.set dst v
      (Mach.undef_regs (destroyed_by_load chunk addr) ms))
    {target : Asm.State}
    (hmatch : match_states prog
      (.State s fb sp (.Mload chunk addr args dst :: c) ms m) target) :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) target E0 target' ∧
      match_states prog (.State s fb sp c ms₂ m) target' := by
  subst ms₂
  cases hmatch with
  | match_states_intro _ _ _ _ ep _ _ m' rs f tf tc hstack hfind hext hat
      hagree haxp =>
      have haddrTarget : eval_addressing (Genv.globalenv tprog) sp addr
          (args.map ms) = some a := by
        rw [eval_addressing_preserved (Genv.globalenv prog)
          (Genv.globalenv tprog)
          (fun id => symbols_preserved prog tprog TRANSF id)]
        exact haddr
      obtain ⟨a', haddr', ha⟩ := eval_addressing_lessdef
        (preg_vals hagree args) haddrTarget
      rw [sp_val hagree] at haddr'
      obtain ⟨v', hload', hv⟩ := Mem.loadv_extends hext hload ha
      apply exec_straight_steps prog tprog TRANSF hstack hext hfind hat
      intro k code htrans
      change Asmgen.transl_load chunk addr args dst k = .ok code at htrans
      obtain ⟨rs', hrun, hresult, hpres⟩ :=
        transl_load_correct htrans haddr' hload'
      refine ⟨rs', hrun, agree_set_undef_mreg hagree ?_ ?_, ?_⟩
      · rw [hresult]
        exact hv
      · exact fun r hdata hne _ => hpres r hdata hne
      · simp [Asmgen.it1_is_parent]

private theorem step_simulation_Mstore [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {s : List Mach.Stackframe} {fb : Block} {sp : Val}
    {chunk : MemoryChunk} {addr : Addressing} {args : List mreg}
    {src : mreg} {c : Mach.code} {ms ms₂ : Mach.regset} {m m₂ : Mem}
    {a : Val}
    (haddr : eval_addressing (Genv.globalenv prog) sp addr (args.map ms) =
      some a)
    (hstore : Mem.storev chunk m a (ms src) = some m₂)
    (hregs : ms₂ = Mach.undef_regs (destroyed_by_store chunk addr) ms)
    {target : Asm.State}
    (hmatch : match_states prog
      (.State s fb sp (.Mstore chunk addr args src :: c) ms m) target) :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) target E0 target' ∧
      match_states prog (.State s fb sp c ms₂ m₂) target' := by
  subst ms₂
  cases hmatch with
  | match_states_intro _ _ _ _ ep _ _ m' rs f tf tc hstack hfind hext hat
      hagree haxp =>
      have haddrTarget : eval_addressing (Genv.globalenv tprog) sp addr
          (args.map ms) = some a := by
        rw [eval_addressing_preserved (Genv.globalenv prog)
          (Genv.globalenv tprog)
          (fun id => symbols_preserved prog tprog TRANSF id)]
        exact haddr
      obtain ⟨a', haddr', ha⟩ := eval_addressing_lessdef
        (preg_vals hagree args) haddrTarget
      rw [sp_val hagree] at haddr'
      obtain ⟨m₂', hstore', hext'⟩ := Mem.storev_extends hext hstore ha
        (preg_val hagree src)
      apply exec_straight_steps prog tprog TRANSF hstack hext' hfind hat
      intro k code htrans
      change Asmgen.transl_store chunk addr args src k = .ok code at htrans
      obtain ⟨rs', hrun, hpres⟩ :=
        transl_store_correct htrans haddr' hstore'
      refine ⟨rs', hrun, agree_undef_regs hagree hpres, ?_⟩
      simp [Asmgen.it1_is_parent]

private theorem step_simulation_Mgetparam [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {s : List Mach.Stackframe} {fb : Block} {f : Mach.Function} {sp : Val}
    {ofs : Ptrofs} {ty : Typ} {dst : mreg} {c : Mach.code}
    {ms ms₂ : Mach.regset} {m : Mem} {v : Val}
    (hfun : Genv.find_funct_ptr (Genv.globalenv prog) fb =
      some (.Internal f))
    (hlink : Mach.load_stack m sp Tptr f.fn_link_ofs =
      some (Mach.parent_sp s))
    (hload : Mach.load_stack m (Mach.parent_sp s) ty ofs = some v)
    (hregs : ms₂ = Mach.Regmap.set dst v
      (Mach.Regmap.set temp_for_parent_frame .Vundef ms))
    {target : Asm.State}
    (hmatch : match_states prog
      (.State s fb sp (.Mgetparam ofs ty dst :: c) ms m) target) :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) target E0 target' ∧
      match_states prog (.State s fb sp c ms₂ m) target' := by
  subst ms₂
  cases hmatch with
  | match_states_intro _ _ _ _ ep _ _ m' rs f' tf tc hstack hfind hext hat
      hagree haxp =>
      have hff : f = f' := by
        rw [hfun] at hfind
        simpa using hfind
      subst f
      obtain ⟨parent', hlink', hparent⟩ := Mem.loadv_extends hext
        (by simpa [Mach.load_stack] using hlink) (.lessdef_refl _)
      rw [sp_val hagree] at hlink'
      have hp : parent' = Mach.parent_sp s :=
        lessdef_parent_sp hstack hparent
      subst parent'
      obtain ⟨v', hload', hv⟩ := Mem.loadv_extends hext
        (by simpa [Mach.load_stack] using hload) (.lessdef_refl _)
      apply exec_straight_steps prog tprog TRANSF hstack hext hfind hat
      intro k code htrans
      cases ep with
      | false =>
          simp only [Asmgen.transl_instr, Bool.false_eq_true, if_false]
            at htrans
          obtain ⟨k₁, hdst, hparentLoad⟩ := Res.bind_inversion htrans
          obtain ⟨rs₁, hrun₁, hparentResult, hpres₁⟩ :=
            loadind_correct hparentLoad hlink'
          have hload₁ : Mem.loadv (chunk_of_type ty) m'
              (Val.offset_ptr (rs₁ (.IR .RAX)) ofs) = some v' := by
            rw [show rs₁ (.IR .RAX) = Mach.parent_sp s from by
              simpa [Asm.preg_of] using hparentResult]
            exact hload'
          obtain ⟨rs₂, hrun₂, hresult, hpres₂⟩ :=
            loadind_correct hdst hload₁
          refine ⟨rs₂, exec_straight_trans hrun₁ hrun₂, ?_, ?_⟩
          · apply agree_set_mreg
              (agree_set_mreg hagree (.lessdef_undef _) hpres₁)
            · rw [hresult]
              exact hv
            · exact hpres₂
          · intro hparentFlag
            have hneM : dst ≠ .AX := by
              simpa [Asmgen.it1_is_parent] using hparentFlag
            have hnePreg : (.IR .RAX : Asm.preg) ≠ Asm.preg_of dst := by
              change Asm.preg_of .AX ≠ Asm.preg_of dst
              intro heq
              exact hneM (preg_of_injective heq).symm
            rw [hpres₂ (.IR .RAX) rfl hnePreg]
            simpa [Asm.preg_of] using hparentResult
      | true =>
          simp only [Asmgen.transl_instr, if_true] at htrans
          have hparentRS : rs (.IR .RAX) = Mach.parent_sp s := haxp rfl
          have hloadRS : Mem.loadv (chunk_of_type ty) m'
              (Val.offset_ptr (rs (.IR .RAX)) ofs) = some v' := by
            rw [hparentRS]
            exact hload'
          obtain ⟨rs₁, hrun, hresult, hpres⟩ :=
            loadind_correct htrans hloadRS
          refine ⟨rs₁, hrun, ?_, ?_⟩
          · apply agree_set_mreg
              (agree_set_mreg hagree (.lessdef_undef _)
                (fun _ _ _ => rfl))
            · rw [hresult]
              exact hv
            · exact hpres
          · intro hparentFlag
            have hneM : dst ≠ .AX := by
              simpa [Asmgen.it1_is_parent] using hparentFlag
            have hnePreg : (.IR .RAX : Asm.preg) ≠ Asm.preg_of dst := by
              change Asm.preg_of .AX ≠ Asm.preg_of dst
              intro heq
              exact hneM (preg_of_injective heq).symm
            rw [hpres (.IR .RAX) rfl hnePreg, hparentRS]

private theorem step_simulation_Mcond_true [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {s : List Mach.Stackframe} {fb : Block} {f : Mach.Function} {sp : Val}
    {cond : Condition} {args : List mreg} {lbl : Mach.label}
    {c c' : Mach.code} {ms ms₂ : Mach.regset} {m : Mem}
    (heval : eval_condition cond (args.map ms) m = some true)
    (hfun : Genv.find_funct_ptr (Genv.globalenv prog) fb =
      some (.Internal f))
    (hlabel : Mach.find_label lbl f.fn_code = some c')
    (hregs : ms₂ = Mach.undef_regs (destroyed_by_cond cond) ms)
    {target : Asm.State}
    (hmatch : match_states prog
      (.State s fb sp (.Mcond cond args lbl :: c) ms m) target) :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) target E0 target' ∧
      match_states prog (.State s fb sp c' ms₂ m) target' := by
  subst ms₂
  cases hmatch with
  | match_states_intro _ _ _ _ ep _ _ m' rs f' tf tc hstack hfind hext hat
      hagree haxp =>
      have hff : f' = f := by
        rw [hfun] at hfind
        have hff' : f = f' := by simpa using hfind
        exact hff'.symm
      subst f'
      have heval' := eval_condition_lessdef (preg_vals hagree args) hext heval
      apply exec_straight_steps_goto prog tprog TRANSF hstack hext hfind
        hlabel hat (by simp [Asmgen.it1_is_parent])
      intro k code htrans
      change Asmgen.transl_cond cond args
        (Asmgen.mk_jcc (Asmgen.testcond_for_condition cond) lbl k) =
          .ok code at htrans
      obtain ⟨rs', hrun, hcond, hpres⟩ := transl_cond_correct htrans
      rw [heval'] at hcond
      have hagree' : agree (Mach.undef_regs (destroyed_by_cond cond) ms) sp
          rs' := agree_undef_regs hagree (fun r hd _ => hpres r hd)
      cases hxc : Asmgen.testcond_for_condition cond with
      | Cond_base cc =>
          have hc : Asm.eval_testcond cc rs' = some true := by
            simpa [eval_extcond, hxc] using hcond.1
          refine ⟨.Pjcc cc lbl, k, rs', ?_, hagree', ?_⟩
          · simpa only [hxc, Asmgen.mk_jcc] using hrun
          · change (match Asm.eval_testcond cc rs' with
                | some true => Asm.goto_label tf lbl rs' m'
                | some false => .Next (Asm.nextinstr rs') m'
                | none => .Stuck) = Asm.goto_label tf lbl rs' m'
            rw [hc]
      | Cond_and c₁ c₂ =>
          have hc : (do
              let b₁ ← Asm.eval_testcond c₁ rs'
              let b₂ ← Asm.eval_testcond c₂ rs'
              some (b₁ && b₂)) = some true := by
            simpa [eval_extcond, hxc] using hcond.1
          cases h₁ : Asm.eval_testcond c₁ rs' with
          | none => simp [h₁] at hc
          | some b₁ =>
              cases h₂ : Asm.eval_testcond c₂ rs' with
              | none => simp [h₁, h₂] at hc
              | some b₂ =>
                  have hb₁ : b₁ = true := by
                    cases b₁ <;> simp_all
                  have hb₂ : b₂ = true := by
                    cases b₂ <;> simp_all
                  subst b₁
                  subst b₂
                  refine ⟨.Pjcc2 c₁ c₂ lbl, k, rs', ?_, hagree', ?_⟩
                  · simpa only [hxc, Asmgen.mk_jcc] using hrun
                  · change (match Asm.eval_testcond c₁ rs',
                        Asm.eval_testcond c₂ rs' with
                      | some true, some true => Asm.goto_label tf lbl rs' m'
                      | some _, some _ => .Next (Asm.nextinstr rs') m'
                      | _, _ => .Stuck) = Asm.goto_label tf lbl rs' m'
                    rw [h₁, h₂]
      | Cond_or c₁ c₂ =>
          have hc : (do
              let b₁ ← Asm.eval_testcond c₁ rs'
              let b₂ ← Asm.eval_testcond c₂ rs'
              some (b₁ || b₂)) = some true := by
            simpa [eval_extcond, hxc] using hcond.1
          cases h₁ : Asm.eval_testcond c₁ rs' with
          | none => simp [h₁] at hc
          | some b₁ =>
              cases h₂ : Asm.eval_testcond c₂ rs' with
              | none => simp [h₁, h₂] at hc
              | some b₂ =>
                  cases b₁ with
                  | true =>
                      refine ⟨.Pjcc c₁ lbl, .Pjcc c₂ lbl :: k, rs',
                        ?_, hagree', ?_⟩
                      · simpa only [hxc, Asmgen.mk_jcc] using hrun
                      · change (match Asm.eval_testcond c₁ rs' with
                            | some true => Asm.goto_label tf lbl rs' m'
                            | some false => .Next (Asm.nextinstr rs') m'
                            | none => .Stuck) = Asm.goto_label tf lbl rs' m'
                        rw [h₁]
                  | false =>
                      cases b₂ with
                      | false => simp [h₁, h₂] at hc
                      | true =>
                          refine ⟨.Pjcc c₂ lbl, k, Asm.nextinstr rs', ?_,
                            agree_nextinstr hagree', ?_⟩
                          · have hrun' : exec_straight
                                (Genv.globalenv tprog) tf code rs m'
                                (.Pjcc c₁ lbl :: .Pjcc c₂ lbl :: k) rs' m' := by
                              simpa only [hxc, Asmgen.mk_jcc] using hrun
                            apply exec_straight_trans hrun'
                            exact .exec_straight_one
                              (i := .Pjcc c₁ lbl)
                              (c := .Pjcc c₂ lbl :: k)
                              (rs₁ := rs') (rs₂ := Asm.nextinstr rs')
                              (m₁ := m') (m₂ := m')
                              (by
                                change (match Asm.eval_testcond c₁ rs' with
                                  | some true => Asm.goto_label tf lbl rs' m'
                                  | some false => .Next (Asm.nextinstr rs') m'
                                  | none => .Stuck) =
                                    .Next (Asm.nextinstr rs') m'
                                rw [h₁])
                              (nextinstr_pc rs')
                          · change (match Asm.eval_testcond c₂
                                  (Asm.nextinstr rs') with
                                | some true => Asm.goto_label tf lbl
                                    (Asm.nextinstr rs') m'
                                | some false =>
                                    .Next (Asm.nextinstr (Asm.nextinstr rs')) m'
                                | none => .Stuck) =
                              Asm.goto_label tf lbl (Asm.nextinstr rs') m'
                            rw [eval_testcond_nextinstr, h₂]

private theorem step_simulation_Mcond_false [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {s : List Mach.Stackframe} {fb : Block} {sp : Val}
    {cond : Condition} {args : List mreg} {lbl : Mach.label}
    {c : Mach.code} {ms ms₂ : Mach.regset} {m : Mem}
    (heval : eval_condition cond (args.map ms) m = some false)
    (hregs : ms₂ = Mach.undef_regs (destroyed_by_cond cond) ms)
    {target : Asm.State}
    (hmatch : match_states prog
      (.State s fb sp (.Mcond cond args lbl :: c) ms m) target) :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) target E0 target' ∧
      match_states prog (.State s fb sp c ms₂ m) target' := by
  subst ms₂
  cases hmatch with
  | match_states_intro _ _ _ _ ep _ _ m' rs f tf tc hstack hfind hext hat
      hagree haxp =>
      have heval' := eval_condition_lessdef (preg_vals hagree args) hext heval
      apply exec_straight_steps prog tprog TRANSF hstack hext hfind hat
      intro k code htrans
      change Asmgen.transl_cond cond args
        (Asmgen.mk_jcc (Asmgen.testcond_for_condition cond) lbl k) =
          .ok code at htrans
      obtain ⟨rs', hrun, hcond, hpres⟩ := transl_cond_correct htrans
      rw [heval'] at hcond
      have hagree' : agree (Mach.undef_regs (destroyed_by_cond cond) ms) sp
          rs' := agree_undef_regs hagree (fun r hd _ => hpres r hd)
      cases hxc : Asmgen.testcond_for_condition cond with
      | Cond_base cc =>
          have hc : Asm.eval_testcond cc rs' = some false := by
            simpa [eval_extcond, hxc] using hcond.1
          refine ⟨Asm.nextinstr rs', ?_, agree_nextinstr hagree', ?_⟩
          · apply exec_straight_trans hrun
            simpa only [hxc, Asmgen.mk_jcc] using
              (exec_straight.exec_straight_one
                (genv := Genv.globalenv tprog) (fn := tf)
                (i := .Pjcc cc lbl) (c := k)
                (rs₁ := rs') (rs₂ := Asm.nextinstr rs')
                (m₁ := m') (m₂ := m')
                (by
                  change (match Asm.eval_testcond cc rs' with
                    | some true => Asm.goto_label tf lbl rs' m'
                    | some false => .Next (Asm.nextinstr rs') m'
                    | none => .Stuck) = .Next (Asm.nextinstr rs') m'
                  rw [hc]) (nextinstr_pc rs'))
          · simp [Asmgen.it1_is_parent]
      | Cond_and c₁ c₂ =>
          have hc : (do
              let b₁ ← Asm.eval_testcond c₁ rs'
              let b₂ ← Asm.eval_testcond c₂ rs'
              some (b₁ && b₂)) = some false := by
            simpa [eval_extcond, hxc] using hcond.1
          cases h₁ : Asm.eval_testcond c₁ rs' with
          | none => simp [h₁] at hc
          | some b₁ =>
              cases h₂ : Asm.eval_testcond c₂ rs' with
              | none => simp [h₁, h₂] at hc
              | some b₂ =>
                  refine ⟨Asm.nextinstr rs', ?_, agree_nextinstr hagree', ?_⟩
                  · apply exec_straight_trans hrun
                    simpa only [hxc, Asmgen.mk_jcc] using
                      (exec_straight.exec_straight_one
                        (genv := Genv.globalenv tprog) (fn := tf)
                        (i := .Pjcc2 c₁ c₂ lbl) (c := k)
                        (rs₁ := rs') (rs₂ := Asm.nextinstr rs')
                        (m₁ := m') (m₂ := m')
                        (by
                          change (match Asm.eval_testcond c₁ rs',
                              Asm.eval_testcond c₂ rs' with
                            | some true, some true =>
                                Asm.goto_label tf lbl rs' m'
                            | some _, some _ => .Next (Asm.nextinstr rs') m'
                            | _, _ => .Stuck) = .Next (Asm.nextinstr rs') m'
                          rw [h₁, h₂]
                          cases b₁ <;> cases b₂ <;> simp_all)
                        (nextinstr_pc rs'))
                  · simp [Asmgen.it1_is_parent]
      | Cond_or c₁ c₂ =>
          have hc : (do
              let b₁ ← Asm.eval_testcond c₁ rs'
              let b₂ ← Asm.eval_testcond c₂ rs'
              some (b₁ || b₂)) = some false := by
            simpa [eval_extcond, hxc] using hcond.1
          cases h₁ : Asm.eval_testcond c₁ rs' with
          | none => simp [h₁] at hc
          | some b₁ =>
              cases h₂ : Asm.eval_testcond c₂ rs' with
              | none => simp [h₁, h₂] at hc
              | some b₂ =>
                  have hb₁ : b₁ = false := by
                    cases b₁ <;> simp_all
                  have hb₂ : b₂ = false := by
                    cases b₂ <;> simp_all
                  subst b₁
                  subst b₂
                  refine ⟨Asm.nextinstr (Asm.nextinstr rs'), ?_,
                    agree_nextinstr (agree_nextinstr hagree'), ?_⟩
                  · apply exec_straight_trans hrun
                    simpa only [hxc, Asmgen.mk_jcc] using
                      (exec_straight_two (genv := Genv.globalenv tprog)
                        (fn := tf)
                        (i₁ := .Pjcc c₁ lbl) (i₂ := .Pjcc c₂ lbl)
                        (c := k)
                        (rs₁ := rs') (rs₂ := Asm.nextinstr rs')
                        (rs₃ := Asm.nextinstr (Asm.nextinstr rs'))
                        (m₁ := m') (m₂ := m') (m₃ := m')
                        (by
                          change (match Asm.eval_testcond c₁ rs' with
                            | some true => Asm.goto_label tf lbl rs' m'
                            | some false => .Next (Asm.nextinstr rs') m'
                            | none => .Stuck) = .Next (Asm.nextinstr rs') m'
                          rw [h₁])
                        (by
                          change (match Asm.eval_testcond c₂
                              (Asm.nextinstr rs') with
                            | some true => Asm.goto_label tf lbl
                                (Asm.nextinstr rs') m'
                            | some false =>
                                .Next (Asm.nextinstr (Asm.nextinstr rs')) m'
                            | none => .Stuck) =
                              .Next (Asm.nextinstr (Asm.nextinstr rs')) m'
                          rw [eval_testcond_nextinstr, h₂])
                        (nextinstr_pc rs') (nextinstr_pc (Asm.nextinstr rs')))
                  · simp [Asmgen.it1_is_parent]

private theorem transl_code_at_pc_inv' {genv : Mach.genv} {pc : Val}
    {fb : Block} {f : Mach.Function} {c : Mach.code} {ep : Bool}
    {tf : Asm.Function} {tc : Asm.code}
    (hat : transl_code_at_pc genv pc fb f c ep tf tc) :
    ∃ ofs, pc = .Vptr fb ofs ∧
      Genv.find_funct_ptr genv fb = some (.Internal f) ∧
      Asmgen.transf_function f = .ok tf ∧
      Asmgen.transl_code f c ep = .ok tc ∧
      code_tail (POfs.unsigned ofs) tf.fn_code tc := by
  cases hat with
  | transl_code_at_pc_intro b ofs f c ep tf tc hfind hfun hcode htail =>
      exact ⟨ofs, rfl, hfind, hfun, hcode, htail⟩

private theorem lessdef_eq_of_defined' {v v' : Val} (hdef : v ≠ .Vundef)
    (h : Val.lessdef v v') : v' = v := by
  cases h with
  | lessdef_refl => rfl
  | lessdef_undef => exact (hdef rfl).elim

private theorem transf_function_entry_inv {f : Mach.Function}
    {tf : Asm.Function} (htrans : Asmgen.transf_function f = .ok tf) :
    ∃ tc, tf.fn_code =
        .Pallocframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs :: tc ∧
      Asmgen.transl_code f f.fn_code true = .ok tc := by
  simp only [Asmgen.transf_function] at htrans
  cases ht : Asmgen.transl_function f with
  | error msg => simp [ht] at htrans
  | ok tf' =>
      by_cases hover : POfs.max_unsigned < list_length_z tf'.fn_code
      · simp [ht, hover] at htrans
      · simp [ht, hover] at htrans
        cases htrans
        simp only [Asmgen.transl_function] at ht
        cases hc : Asmgen.transl_code' f f.fn_code true with
        | error msg => simp [hc] at ht
        | ok tc =>
            simp [hc] at ht
            cases ht
            refine ⟨tc, rfl, ?_⟩
            rw [← transl_code'_transl_code]
            exact hc

private theorem step_simulation_Mgoto [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {s : List Mach.Stackframe} {fb : Block} {f : Mach.Function} {sp : Val}
    {lbl : Mach.label} {c c' : Mach.code} {ms : Mach.regset} {m : Mem}
    (hfun : Genv.find_funct_ptr (Genv.globalenv prog) fb =
      some (.Internal f))
    (hlabel : Mach.find_label lbl f.fn_code = some c')
    {target : Asm.State}
    (hmatch : match_states prog
      (.State s fb sp (.Mgoto lbl :: c) ms m) target) :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) target E0 target' ∧
      match_states prog (.State s fb sp c' ms m) target' := by
  cases hmatch with
  | match_states_intro _ _ _ _ ep _ _ m' rs f' tf tc hstack hfind hext hat
      hagree haxp =>
      have hff : f' = f := by
        rw [hfun] at hfind
        have hff' : f = f' := by simpa using hfind
        exact hff'.symm
      subst f'
      obtain ⟨ofs, hpc, hfindAt, htransFun, hcode, htail⟩ :=
        transl_code_at_pc_inv' hat
      simp only [Asmgen.transl_code] at hcode
      obtain ⟨k, hrest, hinstr⟩ := Res.bind_inversion hcode
      change Res.ok (.Pjmp_l lbl :: k) = Res.ok tc at hinstr
      simp only [Res.ok.injEq] at hinstr
      subst tc
      have htargetFun := functions_transl prog tprog TRANSF hfind htransFun
      obtain ⟨tc', rs', hgoto, hat', hother⟩ := find_label_goto_label
        (prog := prog) hfind htransFun (rs := rs) (m := m') hpc hlabel
      refine ⟨.State rs' m', ?_, ?_⟩
      · apply Smallstep.plus_one Asm.Step
        exact .exec_step_internal fb ofs tf (.Pjmp_l lbl) rs m' rs' m'
          hpc htargetFun (find_instr_tail htail) hgoto
      · exact .match_states_intro s fb sp c' false ms m m' rs' f tf tc'
          hstack hfind hext hat'
          (agree_exten hagree (by
            intro r hdata
            apply hother r
            intro hr
            subst r
            simp [Asm.data_preg] at hdata))
          (by simp)

private theorem step_simulation_Mjumptable [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {s : List Mach.Stackframe} {fb : Block} {f : Mach.Function} {sp : Val}
    {arg : mreg} {table : List Mach.label} {c c' : Mach.code}
    {ms ms₂ : Mach.regset} {m : Mem} {n : Int32} {lbl : Mach.label}
    (harg : ms arg = .Vint n)
    (hnth : list_nth_z table (I32.unsigned n) = some lbl)
    (hfun : Genv.find_funct_ptr (Genv.globalenv prog) fb =
      some (.Internal f))
    (hlabel : Mach.find_label lbl f.fn_code = some c')
    (hregs : ms₂ = Mach.undef_regs destroyed_by_jumptable ms)
    {target : Asm.State}
    (hmatch : match_states prog
      (.State s fb sp (.Mjumptable arg table :: c) ms m) target) :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) target E0 target' ∧
      match_states prog (.State s fb sp c' ms₂ m) target' := by
  subst ms₂
  cases hmatch with
  | match_states_intro _ _ _ _ ep _ _ m' rs f' tf tc hstack hfind hext hat
      hagree haxp =>
      have hff : f' = f := by
        rw [hfun] at hfind
        have hff' : f = f' := by simpa using hfind
        exact hff'.symm
      subst f'
      obtain ⟨ofs, hpc, hfindAt, htransFun, hcode, htail⟩ :=
        transl_code_at_pc_inv' hat
      simp only [Asmgen.transl_code] at hcode
      obtain ⟨k, hrest, hinstr⟩ := Res.bind_inversion hcode
      change (do
        let r ← Asmgen.ireg_of arg
        pure (Asm.Instruction.Pjmptbl r table :: k)) = .ok tc at hinstr
      obtain ⟨r, hr, hout⟩ := Res.bind_inversion hinstr
      simp only [pure, Res.ok.injEq] at hout
      subst tc
      have htargetFun := functions_transl prog tprog TRANSF hfind htransFun
      have hvalue := ireg_val hagree hr
      rw [harg] at hvalue
      have htargetArg : rs (.IR r) = .Vint n :=
        lessdef_eq_of_defined' (by simp) hvalue
      let rs₁ := Asm.Pregmap.set (.IR .RDX) .Vundef
        (Asm.Pregmap.set (.IR .RAX) .Vundef rs)
      have hpc₁ : rs₁ .PC = .Vptr fb ofs := by
        simp [rs₁, Asm.Pregmap.set, hpc]
      obtain ⟨tc', rs', hgoto, hat', hother⟩ := find_label_goto_label
        (prog := prog) hfind htransFun (rs := rs₁) (m := m') hpc₁ hlabel
      refine ⟨.State rs' m', ?_, ?_⟩
      · apply Smallstep.plus_one Asm.Step
        exact .exec_step_internal fb ofs tf
          (Asm.Instruction.Pjmptbl r table) rs m' rs' m'
          hpc htargetFun (find_instr_tail htail) (by
            change (match rs (.IR r) with
              | .Vint i => match list_nth_z table (I32.unsigned i) with
                | none => Outcome.Stuck
                | some l => Asm.goto_label tf l
                    (Asm.Pregmap.set (.IR .RDX) .Vundef
                      (Asm.Pregmap.set (.IR .RAX) .Vundef rs)) m'
              | _ => Outcome.Stuck) = .Next rs' m'
            simp only [htargetArg]
            rw [hnth]
            simpa [rs₁] using hgoto)
      · exact .match_states_intro s fb sp c' false
          (Mach.undef_regs destroyed_by_jumptable ms) m m' rs' f tf tc'
          hstack hfind hext hat'
          (agree_undef_regs hagree (by
            intro q hdata hnot
            rw [hother q (by
              intro hq
              subst q
              simp [Asm.data_preg] at hdata)]
            simp [rs₁, destroyed_by_jumptable, preg_notin,
              Asm.preg_of, Asm.Pregmap.set] at hnot ⊢
            simp [hnot.1, hnot.2]))
          (by simp)

private theorem step_simulation_Mcall [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {s : List Mach.Stackframe} {fb ftarget : Block} {f : Mach.Function}
    {sp : Val} {sig : Signature} {ros : Sum mreg Ident} {c : Mach.code}
    {ms : Mach.regset} {m : Mem} {ra : Ptrofs}
    (hcallee : Mach.find_function_ptr (Genv.globalenv prog) ros ms =
      some ftarget)
    (hfun : Genv.find_funct_ptr (Genv.globalenv prog) fb =
      some (.Internal f))
    (hra : return_address_offset f c ra)
    {target : Asm.State}
    (hmatch : match_states prog
      (.State s fb sp (.Mcall sig ros :: c) ms m) target) :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) target E0 target' ∧
      match_states prog
        (.Callstate (.Stackframe fb sp (.Vptr fb ra) c :: s)
          ftarget ms m) target' := by
  cases hmatch with
  | match_states_intro _ _ _ _ ep _ _ m' rs f' tf tc hstack hfind hext hat
      hagree haxp =>
      have hff : f' = f := by
        rw [hfun] at hfind
        have hff' : f = f' := by simpa using hfind
        exact hff'.symm
      subst f'
      obtain ⟨ofs, hpc, hfindAt, htransFun, hcode, htail⟩ :=
        transl_code_at_pc_inv' hat
      simp only [Asmgen.transl_code] at hcode
      obtain ⟨k, hrest, hinstr⟩ := Res.bind_inversion hcode
      have hrestFalse : Asmgen.transl_code f c false = .ok k := by
        simpa [Asmgen.it1_is_parent] using hrest
      have htargetFun := functions_transl prog tprog TRANSF hfind htransFun
      cases ros with
      | inl rf =>
          change (do
            let r ← Asmgen.ireg_of rf
            pure (Asm.Instruction.Pcall_r r sig :: k)) = .ok tc at hinstr
          obtain ⟨r, hr, hout⟩ := Res.bind_inversion hinstr
          simp only [pure, Res.ok.injEq] at hout
          subst tc
          have htailNext := code_tail_next_int
            (transf_function_no_overflow htransFun) htail
          have hatReturn : transl_code_at_pc (Genv.globalenv prog)
              (.Vptr fb (POfs.add ofs POfs.one)) fb f c false tf k :=
            .transl_code_at_pc_intro fb (POfs.add ofs POfs.one)
              f c false tf k hfind htransFun hrestFalse htailNext
          have hraEq : ra = POfs.add ofs POfs.one :=
            return_address_offset_correct hatReturn hra
          subst ra
          cases hsrc : ms rf with
          | Vundef | Vint _ | Vlong _ | Vfloat _ | Vsingle _ =>
              simp [Mach.find_function_ptr, hsrc] at hcallee
          | Vptr b boffs =>
              simp only [Mach.find_function_ptr, hsrc] at hcallee
              split at hcallee
              next hz =>
                have hzero : boffs = POfs.zero := by
                  simpa [POfs.eq, I64.eq] using hz
                subst boffs
                simp only [Option.some.injEq] at hcallee
                subst b
                have htargetReg : rs (.IR r) = .Vptr ftarget POfs.zero := by
                  have hv := ireg_val hagree hr
                  rw [hsrc] at hv
                  exact lessdef_eq_of_defined' (by simp) hv
                let rsCall := Asm.Pregmap.set .PC
                  (rs (.IR r))
                  (Asm.Pregmap.set .RA
                    (Val.offset_ptr (rs .PC) POfs.one) rs)
                have hexec : Asm.exec_instr (Genv.globalenv tprog) tf
                    (.Pcall_r r sig) rs m' = .Next rsCall m' := by
                  rfl
                refine ⟨.State rsCall m', ?_, ?_⟩
                · apply Smallstep.plus_one Asm.Step
                  exact .exec_step_internal fb ofs tf (.Pcall_r r sig)
                    rs m' rsCall m' hpc htargetFun
                    (find_instr_tail htail) hexec
                · apply match_states.match_states_call
                    (.Stackframe fb sp
                      (.Vptr fb (POfs.add ofs POfs.one)) c :: s)
                    ftarget ms m m' rsCall
                  · exact .match_stack_cons fb sp
                      (.Vptr fb (POfs.add ofs POfs.one)) c s f tf k
                      hfind hatReturn hagree.agree_sp_def hstack
                  · exact hext
                  · simpa [Mach.parent_sp, rsCall] using
                      (agree_set_other
                        (agree_set_other hagree (r := .RA) rfl)
                        (r := .PC) rfl)
                  · simp [rsCall, htargetReg]
                  · simp [rsCall, Asm.Pregmap.set, Mach.parent_ra,
                      hpc, Val.offset_ptr]
              next hz => simp at hcallee
      | inr id =>
          simp only [Asmgen.transl_instr, Res.ok.injEq] at hinstr
          subst tc
          have htailNext := code_tail_next_int
            (transf_function_no_overflow htransFun) htail
          have hatReturn : transl_code_at_pc (Genv.globalenv prog)
              (.Vptr fb (POfs.add ofs POfs.one)) fb f c false tf k :=
            .transl_code_at_pc_intro fb (POfs.add ofs POfs.one)
              f c false tf k hfind htransFun hrestFalse htailNext
          have hraEq : ra = POfs.add ofs POfs.one :=
            return_address_offset_correct hatReturn hra
          subst ra
          have hsymbol : Genv.find_symbol (Genv.globalenv tprog) id =
              some ftarget := by
            rw [symbols_preserved prog tprog TRANSF]
            exact hcallee
          have htargetAddr : Genv.symbol_address (Genv.globalenv tprog) id
              POfs.zero = .Vptr ftarget POfs.zero := by
            simp [Genv.symbol_address, hsymbol]
          let rsCall := Asm.Pregmap.set .PC
            (Genv.symbol_address (Genv.globalenv tprog) id POfs.zero)
            (Asm.Pregmap.set .RA (Val.offset_ptr (rs .PC) POfs.one) rs)
          have hexec : Asm.exec_instr (Genv.globalenv tprog) tf
              (.Pcall_s id sig) rs m' = .Next rsCall m' := by
            rfl
          refine ⟨.State rsCall m', ?_, ?_⟩
          · apply Smallstep.plus_one Asm.Step
            exact .exec_step_internal fb ofs tf (.Pcall_s id sig)
              rs m' rsCall m' hpc htargetFun (find_instr_tail htail) hexec
          · apply match_states.match_states_call
              (.Stackframe fb sp (.Vptr fb (POfs.add ofs POfs.one)) c :: s)
              ftarget ms m m' rsCall
            · exact .match_stack_cons fb sp
                (.Vptr fb (POfs.add ofs POfs.one)) c s f tf k
                hfind hatReturn hagree.agree_sp_def hstack
            · exact hext
            · simpa [Mach.parent_sp, rsCall] using
                (agree_set_other
                  (agree_set_other hagree (r := .RA) rfl)
                  (r := .PC) rfl)
            · simp [rsCall, htargetAddr]
            · simp [rsCall, Asm.Pregmap.set, Mach.parent_ra,
                hpc, Val.offset_ptr]

private theorem step_simulation_Mreturn [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {s : List Mach.Stackframe} {fb stackBlock : Block}
    {stackOfs : Ptrofs} {f : Mach.Function} {c : Mach.code}
    {ms : Mach.regset} {m m₂ : Mem}
    (hfun : Genv.find_funct_ptr (Genv.globalenv prog) fb =
      some (.Internal f))
    (hlink : Mach.load_stack m (.Vptr stackBlock stackOfs) Tptr
      f.fn_link_ofs = some (Mach.parent_sp s))
    (hret : Mach.load_stack m (.Vptr stackBlock stackOfs) Tptr
      f.fn_retaddr_ofs = some (Mach.parent_ra s))
    (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m₂)
    {target : Asm.State}
    (hmatch : match_states prog
      (.State s fb (.Vptr stackBlock stackOfs) (.Mreturn :: c) ms m)
        target) :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) target E0 target' ∧
      match_states prog (.Returnstate s ms m₂) target' := by
  cases hmatch with
  | match_states_intro _ _ _ _ ep _ _ m' rs f' tf tc hstack hfind hext hat
      hagree haxp =>
      have hff : f' = f := by
        rw [hfun] at hfind
        have hff' : f = f' := by simpa using hfind
        exact hff'.symm
      subst f'
      obtain ⟨ofs, hpc, hfindAt, htransFun, hcode, htail⟩ :=
        transl_code_at_pc_inv' hat
      simp only [Asmgen.transl_code] at hcode
      obtain ⟨k, hrest, hinstr⟩ := Res.bind_inversion hcode
      simp only [Asmgen.transl_instr, Res.ok.injEq] at hinstr
      subst tc
      have htargetFun := functions_transl prog tprog TRANSF hfind htransFun
      obtain ⟨parent', hlink', hparent⟩ := Mem.loadv_extends hext
        (by simpa [Mach.load_stack, Tptr, Mptr, chunk_of_type,
          Archi.ptr64] using hlink) (.lessdef_refl _)
      rw [sp_val hagree] at hlink'
      have hp : parent' = Mach.parent_sp s :=
        lessdef_parent_sp hstack hparent
      subst parent'
      obtain ⟨ra', hret', hra⟩ := Mem.loadv_extends hext
        (by simpa [Mach.load_stack, Tptr, Mptr, chunk_of_type,
          Archi.ptr64] using hret) (.lessdef_refl _)
      rw [sp_val hagree] at hret'
      have hr : ra' = Mach.parent_ra s := lessdef_parent_ra hstack hra
      subst ra'
      obtain ⟨m₂', hfree', hext'⟩ :=
        Mem.free_parallel_extends hext hfree
      let rsFree := Asm.nextinstr
        (Asm.Pregmap.set .RA (Mach.parent_ra s)
          (Asm.Pregmap.set (.IR .RSP) (Mach.parent_sp s) rs))
      let rsRet := Asm.Pregmap.set .PC (rsFree .RA) rsFree
      have hfreeExec : Asm.exec_instr (Genv.globalenv tprog) tf
          (.Pfreeframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs)
          rs m' = .Next rsFree m₂' := by
        change (match Mem.loadv Mptr m'
            (Val.offset_ptr (rs (.IR .RSP)) f.fn_retaddr_ofs) with
          | none => Outcome.Stuck
          | some ra => match Mem.loadv Mptr m'
              (Val.offset_ptr (rs (.IR .RSP)) f.fn_link_ofs) with
            | none => Outcome.Stuck
            | some parent => match rs (.IR .RSP) with
              | .Vptr b _ => match Mem.free m' b 0 f.fn_stacksize with
                | none => Outcome.Stuck
                | some mfree => .Next (Asm.nextinstr
                    (Asm.Pregmap.set .RA ra
                      (Asm.Pregmap.set (.IR .RSP) parent rs))) mfree
              | _ => Outcome.Stuck) = .Next rsFree m₂'
        simp only [Mptr, Archi.ptr64, if_true]
        rw [hret', hlink']
        simp only
        rw [hagree.agree_sp]
        simp only
        rw [hfree']
      have hretExec : Asm.exec_instr (Genv.globalenv tprog) tf .Pret
          rsFree m₂' = .Next rsRet m₂' := by
        rfl
      refine ⟨.State rsRet m₂', ?_, ?_⟩
      · apply Smallstep.plus_two
        · exact .exec_step_internal fb ofs tf
            (.Pfreeframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs)
            rs m' rsFree m₂' hpc htargetFun (find_instr_tail htail)
            hfreeExec
        · exact .exec_step_internal fb (POfs.add ofs POfs.one) tf
            .Pret rsFree m₂' rsRet m₂'
            (by
              dsimp [rsFree]
              rw [nextinstr_pc]
              simp [Asm.Pregmap.set, hpc, Val.offset_ptr])
            htargetFun
            (find_instr_tail (code_tail_next_int
              (transf_function_no_overflow htransFun) htail)) hretExec
        · rfl
      · exact .match_states_return s ms m₂ m₂' rsRet hstack hext'
          (by
            have ha : agree ms (Mach.parent_sp s)
                (Asm.Pregmap.set (.IR .RSP) (Mach.parent_sp s) rs) :=
              agree_change_sp hagree (parent_sp_def hstack)
            have hb : agree ms (Mach.parent_sp s)
                (Asm.Pregmap.set .RA (Mach.parent_ra s)
                  (Asm.Pregmap.set (.IR .RSP) (Mach.parent_sp s) rs)) :=
              agree_set_other ha (r := .RA) (v := Mach.parent_ra s) rfl
            have hc : agree ms (Mach.parent_sp s) rsFree := by
              simpa only [rsFree] using agree_nextinstr hb
            exact agree_set_other hc (r := .PC) (v := rsFree .RA) rfl)
          (by
            simp only [rsRet, Asm.Pregmap.set]
            dsimp only [rsFree]
            rw [nextinstr_inv (r := .RA) (by decide)]
            simp [Asm.Pregmap.set])

private theorem step_simulation_Mtailcall_reg [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    {s : List Mach.Stackframe} {fb ftarget : Block}
    {f : Mach.Function} {sig : Signature} {rf : mreg}
    {ms : Mach.regset} {m₂ m₂' m' : Mem}
    {rs rsFree : Asm.regset} {tf : Asm.Function} {k : Asm.code}
    {ofs : Ptrofs} {r : Asm.ireg}
    (hcallee : Mach.find_function_ptr (Genv.globalenv prog) (.inl rf) ms =
      some ftarget)
    (hstack : match_stack (Genv.globalenv prog) s)
    (hext : Mem.extends m₂ m₂')
    (hagreeFree : agree ms (Mach.parent_sp s) rsFree)
    (hir : Asmgen.ireg_of rf = .ok r)
    (hpc : rs .PC = .Vptr fb ofs)
    (htargetFun : Genv.find_funct_ptr (Genv.globalenv tprog) fb =
      some (.Internal tf))
    (htransFun : Asmgen.transf_function f = .ok tf)
    (htail : code_tail (POfs.unsigned ofs) tf.fn_code
      (Asm.Instruction.Pfreeframe f.fn_stacksize f.fn_retaddr_ofs
        f.fn_link_ofs :: Asm.Instruction.Pjmp_r r sig :: k))
    (hfreeExec : Asm.exec_instr (Genv.globalenv tprog) tf
      (.Pfreeframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs)
      rs m' = .Next rsFree m₂')
    (hfreePC : rsFree .PC = .Vptr fb (POfs.add ofs POfs.one))
    (hfreeRA : rsFree .RA = Mach.parent_ra s) :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) (.State rs m') E0
        target' ∧
      match_states prog (.Callstate s ftarget ms m₂) target' := by
  cases hsrc : ms rf with
  | Vundef | Vint _ | Vlong _ | Vfloat _ | Vsingle _ =>
      simp [Mach.find_function_ptr, hsrc] at hcallee
  | Vptr b boffs =>
      simp only [Mach.find_function_ptr, hsrc] at hcallee
      split at hcallee
      next hz =>
        have hzero : boffs = POfs.zero := by
          simpa [POfs.eq, I64.eq] using hz
        subst boffs
        simp only [Option.some.injEq] at hcallee
        subst b
        have htargetReg : rsFree (.IR r) = .Vptr ftarget POfs.zero := by
          have hv := ireg_val hagreeFree hir
          rw [hsrc] at hv
          exact lessdef_eq_of_defined' (by simp) hv
        let rsJump := Asm.Pregmap.set .PC (rsFree (.IR r)) rsFree
        have hjump : Asm.exec_instr (Genv.globalenv tprog) tf
            (.Pjmp_r r sig) rsFree m₂' = .Next rsJump m₂' := by
          rfl
        refine ⟨.State rsJump m₂', ?_, ?_⟩
        · apply Smallstep.plus_two
          · exact .exec_step_internal fb ofs tf
              (.Pfreeframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs)
              rs m' rsFree m₂' hpc htargetFun (find_instr_tail htail)
              hfreeExec
          · exact .exec_step_internal fb (POfs.add ofs POfs.one) tf
              (.Pjmp_r r sig) rsFree m₂' rsJump m₂' hfreePC htargetFun
              (find_instr_tail (code_tail_next_int
                (transf_function_no_overflow htransFun) htail)) hjump
          · rfl
        · exact .match_states_call s ftarget ms m₂ m₂' rsJump
            hstack hext
            (agree_set_other hagreeFree (r := .PC)
              (v := rsFree (.IR r)) rfl)
            (by simp [rsJump, htargetReg])
            (by simp [rsJump, Asm.Pregmap.set, hfreeRA])
      next hz => simp at hcallee

private theorem step_simulation_Mtailcall_symbol [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {s : List Mach.Stackframe} {fb ftarget : Block}
    {f : Mach.Function} {sig : Signature} {id : Ident}
    {ms : Mach.regset} {m₂ m₂' m' : Mem}
    {rs rsFree : Asm.regset} {tf : Asm.Function} {k : Asm.code}
    {ofs : Ptrofs}
    (hcallee : Mach.find_function_ptr (Genv.globalenv prog) (.inr id) ms =
      some ftarget)
    (hstack : match_stack (Genv.globalenv prog) s)
    (hext : Mem.extends m₂ m₂')
    (hagreeFree : agree ms (Mach.parent_sp s) rsFree)
    (hpc : rs .PC = .Vptr fb ofs)
    (htargetFun : Genv.find_funct_ptr (Genv.globalenv tprog) fb =
      some (.Internal tf))
    (htransFun : Asmgen.transf_function f = .ok tf)
    (htail : code_tail (POfs.unsigned ofs) tf.fn_code
      (Asm.Instruction.Pfreeframe f.fn_stacksize f.fn_retaddr_ofs
        f.fn_link_ofs :: Asm.Instruction.Pjmp_s id sig :: k))
    (hfreeExec : Asm.exec_instr (Genv.globalenv tprog) tf
      (.Pfreeframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs)
      rs m' = .Next rsFree m₂')
    (hfreePC : rsFree .PC = .Vptr fb (POfs.add ofs POfs.one))
    (hfreeRA : rsFree .RA = Mach.parent_ra s) :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) (.State rs m') E0
        target' ∧
      match_states prog (.Callstate s ftarget ms m₂) target' := by
  change Genv.find_symbol (Genv.globalenv prog) id = some ftarget at hcallee
  have hsymbol : Genv.find_symbol (Genv.globalenv tprog) id =
      some ftarget := by
    rw [symbols_preserved prog tprog TRANSF]
    exact hcallee
  have htargetAddr : Genv.symbol_address (Genv.globalenv tprog) id
      POfs.zero = .Vptr ftarget POfs.zero := by
    simp [Genv.symbol_address, hsymbol]
  let rsJump := Asm.Pregmap.set .PC
    (Genv.symbol_address (Genv.globalenv tprog) id POfs.zero) rsFree
  have hjump : Asm.exec_instr (Genv.globalenv tprog) tf
      (.Pjmp_s id sig) rsFree m₂' = .Next rsJump m₂' := by
    rfl
  refine ⟨.State rsJump m₂', ?_, ?_⟩
  · apply Smallstep.plus_two
    · exact .exec_step_internal fb ofs tf
        (.Pfreeframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs)
        rs m' rsFree m₂' hpc htargetFun (find_instr_tail htail) hfreeExec
    · exact .exec_step_internal fb (POfs.add ofs POfs.one) tf
        (.Pjmp_s id sig) rsFree m₂' rsJump m₂' hfreePC htargetFun
        (find_instr_tail (code_tail_next_int
          (transf_function_no_overflow htransFun) htail)) hjump
    · rfl
  · exact .match_states_call s ftarget ms m₂ m₂' rsJump hstack hext
      (agree_set_other hagreeFree (r := .PC)
        (v := Genv.symbol_address (Genv.globalenv tprog) id POfs.zero) rfl)
      (by simp [rsJump, htargetAddr])
      (by simp [rsJump, Asm.Pregmap.set, hfreeRA])

private theorem prepare_tailcall_freeframe
    {s : List Mach.Stackframe} {fb stackBlock : Block}
    {stackOfs ofs : Ptrofs} {f : Mach.Function} {ms : Mach.regset}
    {m m₂ m' : Mem} {rs : Asm.regset} {tf : Asm.Function}
    (hstack : match_stack (Genv.globalenv prog) s)
    (hext : Mem.extends m m')
    (hlink : Mach.load_stack m (.Vptr stackBlock stackOfs) Tptr
      f.fn_link_ofs = some (Mach.parent_sp s))
    (hret : Mach.load_stack m (.Vptr stackBlock stackOfs) Tptr
      f.fn_retaddr_ofs = some (Mach.parent_ra s))
    (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m₂)
    (hagree : agree ms (.Vptr stackBlock stackOfs) rs)
    (hpc : rs .PC = .Vptr fb ofs) :
    ∃ m₂' rsFree,
      Mem.extends m₂ m₂' ∧
      Asm.exec_instr (Genv.globalenv tprog) tf
        (.Pfreeframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs)
        rs m' = .Next rsFree m₂' ∧
      agree ms (Mach.parent_sp s) rsFree ∧
      rsFree .PC = .Vptr fb (POfs.add ofs POfs.one) ∧
      rsFree .RA = Mach.parent_ra s := by
  obtain ⟨parent', hlink', hparent⟩ := Mem.loadv_extends hext
    (by simpa [Mach.load_stack, Tptr, Mptr, chunk_of_type,
      Archi.ptr64] using hlink) (.lessdef_refl _)
  rw [sp_val hagree] at hlink'
  have hp : parent' = Mach.parent_sp s :=
    lessdef_parent_sp hstack hparent
  subst parent'
  obtain ⟨ra', hret', hra⟩ := Mem.loadv_extends hext
    (by simpa [Mach.load_stack, Tptr, Mptr, chunk_of_type,
      Archi.ptr64] using hret) (.lessdef_refl _)
  rw [sp_val hagree] at hret'
  have hr : ra' = Mach.parent_ra s := lessdef_parent_ra hstack hra
  subst ra'
  obtain ⟨m₂', hfree', hext'⟩ := Mem.free_parallel_extends hext hfree
  let rsFree := Asm.nextinstr
    (Asm.Pregmap.set .RA (Mach.parent_ra s)
      (Asm.Pregmap.set (.IR .RSP) (Mach.parent_sp s) rs))
  have hfreeExec : Asm.exec_instr (Genv.globalenv tprog) tf
      (.Pfreeframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs)
      rs m' = .Next rsFree m₂' := by
    change (match Mem.loadv Mptr m'
        (Val.offset_ptr (rs (.IR .RSP)) f.fn_retaddr_ofs) with
      | none => Outcome.Stuck
      | some ra => match Mem.loadv Mptr m'
          (Val.offset_ptr (rs (.IR .RSP)) f.fn_link_ofs) with
        | none => Outcome.Stuck
        | some parent => match rs (.IR .RSP) with
          | .Vptr b _ => match Mem.free m' b 0 f.fn_stacksize with
            | none => Outcome.Stuck
            | some mfree => .Next (Asm.nextinstr
                (Asm.Pregmap.set .RA ra
                  (Asm.Pregmap.set (.IR .RSP) parent rs))) mfree
          | _ => Outcome.Stuck) = .Next rsFree m₂'
    simp only [Mptr, Archi.ptr64, if_true]
    rw [hret', hlink']
    simp only
    rw [hagree.agree_sp]
    simp only
    rw [hfree']
  have hagreeFree : agree ms (Mach.parent_sp s) rsFree := by
    have ha : agree ms (Mach.parent_sp s)
        (Asm.Pregmap.set (.IR .RSP) (Mach.parent_sp s) rs) :=
      agree_change_sp hagree (parent_sp_def hstack)
    have hb : agree ms (Mach.parent_sp s)
        (Asm.Pregmap.set .RA (Mach.parent_ra s)
          (Asm.Pregmap.set (.IR .RSP) (Mach.parent_sp s) rs)) :=
      agree_set_other ha (r := .RA) (v := Mach.parent_ra s) rfl
    simpa only [rsFree] using agree_nextinstr hb
  have hfreePC : rsFree .PC = .Vptr fb (POfs.add ofs POfs.one) := by
    dsimp [rsFree]
    rw [nextinstr_pc]
    simp [Asm.Pregmap.set, hpc, Val.offset_ptr]
  have hfreeRA : rsFree .RA = Mach.parent_ra s := by
    dsimp [rsFree]
    rw [nextinstr_inv (r := .RA) (by decide)]
    simp [Asm.Pregmap.set]
  exact ⟨m₂', rsFree, hext', hfreeExec, hagreeFree, hfreePC, hfreeRA⟩

private theorem step_simulation_Mtailcall_translated [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {s : List Mach.Stackframe} {fb stackBlock ftarget : Block}
    {stackOfs ofs : Ptrofs} {f : Mach.Function} {sig : Signature}
    {ros : Sum mreg Ident} {c : Mach.code} {ms : Mach.regset}
    {m m₂ m' : Mem} {rs : Asm.regset} {tf : Asm.Function}
    {tc : Asm.code} {ep : Bool}
    (hcallee : Mach.find_function_ptr (Genv.globalenv prog) ros ms =
      some ftarget)
    (hstack : match_stack (Genv.globalenv prog) s)
    (hext : Mem.extends m m')
    (hlink : Mach.load_stack m (.Vptr stackBlock stackOfs) Tptr
      f.fn_link_ofs = some (Mach.parent_sp s))
    (hret : Mach.load_stack m (.Vptr stackBlock stackOfs) Tptr
      f.fn_retaddr_ofs = some (Mach.parent_ra s))
    (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m₂)
    (hagree : agree ms (.Vptr stackBlock stackOfs) rs)
    (hpc : rs .PC = .Vptr fb ofs)
    (htargetFun : Genv.find_funct_ptr (Genv.globalenv tprog) fb =
      some (.Internal tf))
    (htransFun : Asmgen.transf_function f = .ok tf)
    (hcode : Asmgen.transl_code f (.Mtailcall sig ros :: c) ep = .ok tc)
    (htail : code_tail (POfs.unsigned ofs) tf.fn_code tc) :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) (.State rs m') E0
        target' ∧
      match_states prog (.Callstate s ftarget ms m₂) target' := by
  simp only [Asmgen.transl_code] at hcode
  obtain ⟨k, _hrest, hinstr⟩ := Res.bind_inversion hcode
  obtain ⟨m₂', rsFree, hext', hfreeExec, hagreeFree, hfreePC,
      hfreeRA⟩ := prepare_tailcall_freeframe hstack hext hlink hret hfree
    hagree hpc
  cases ros with
  | inl rf =>
      change (do
        let r ← Asmgen.ireg_of rf
        pure (Asm.Instruction.Pfreeframe f.fn_stacksize f.fn_retaddr_ofs
          f.fn_link_ofs :: Asm.Instruction.Pjmp_r r sig :: k)) =
            .ok tc at hinstr
      obtain ⟨r, hir, hout⟩ := Res.bind_inversion hinstr
      simp only [pure, Res.ok.injEq] at hout
      subst tc
      exact step_simulation_Mtailcall_reg prog tprog hcallee hstack hext'
        hagreeFree hir hpc htargetFun htransFun htail hfreeExec hfreePC
        hfreeRA
  | inr id =>
      simp only [Asmgen.transl_instr, Res.ok.injEq] at hinstr
      subst tc
      exact step_simulation_Mtailcall_symbol prog tprog TRANSF hcallee hstack
        hext' hagreeFree hpc htargetFun htransFun htail hfreeExec hfreePC
        hfreeRA

private theorem match_states_state_inv
    {prog : Mach.program} {s : List Mach.Stackframe} {fb : Block}
    {sp : Val} {c : Mach.code} {ms : Mach.regset} {m : Mem}
    {target : Asm.State}
    (hmatch : match_states prog (.State s fb sp c ms m) target) :
    ∃ ep m' rs f tf tc,
      target = .State rs m' ∧
      match_stack (Genv.globalenv prog) s ∧
      Genv.find_funct_ptr (Genv.globalenv prog) fb = some (.Internal f) ∧
      Mem.extends m m' ∧
      transl_code_at_pc (Genv.globalenv prog) (rs .PC) fb f c ep tf tc ∧
      agree ms sp rs := by
  cases hmatch with
  | match_states_intro _ _ _ _ ep _ _ m' rs f tf tc hstack hfind hext hat
      hagree _ =>
      exact ⟨ep, m', rs, f, tf, tc, rfl, hstack, hfind, hext, hat, hagree⟩

private inductive MatchStateData (prog : Mach.program)
    (s : List Mach.Stackframe) (fb : Block) (sp : Val) (c : Mach.code)
    (ms : Mach.regset) (m : Mem) : Asm.State → Prop where
  | intro (ep : Bool) (m' : Mem) (rs : Asm.regset) (f : Mach.Function)
      (tf : Asm.Function) (tc : Asm.code)
      (stack : match_stack (Genv.globalenv prog) s)
      (find : Genv.find_funct_ptr (Genv.globalenv prog) fb =
        some (.Internal f))
      (mem_extends : Mem.extends m m')
      (code_at_pc : transl_code_at_pc (Genv.globalenv prog) (rs .PC) fb f c
        ep tf tc)
      (regs : agree ms sp rs) :
      MatchStateData prog s fb sp c ms m (.State rs m')

private theorem match_states_state_data
    {prog : Mach.program} {s : List Mach.Stackframe} {fb : Block}
    {sp : Val} {c : Mach.code} {ms : Mach.regset} {m : Mem}
    {target : Asm.State}
    (hmatch : match_states prog (.State s fb sp c ms m) target) :
    MatchStateData prog s fb sp c ms m target := by
  cases hmatch with
  | match_states_intro _ _ _ _ ep _ _ m' rs f tf tc hstack hfind hext hat
      hagree _ =>
      exact .intro ep m' rs f tf tc hstack hfind hext hat hagree

private theorem match_states_state_elim
    {prog : Mach.program} {s : List Mach.Stackframe} {fb : Block}
    {sp : Val} {c : Mach.code} {ms : Mach.regset} {m : Mem}
    {target : Asm.State} {P : Asm.State → Prop}
    (hmatch : match_states prog (.State s fb sp c ms m) target)
    (hcase : ∀ {ep m' rs f tf tc},
      match_stack (Genv.globalenv prog) s →
      Genv.find_funct_ptr (Genv.globalenv prog) fb = some (.Internal f) →
      Mem.extends m m' →
      transl_code_at_pc (Genv.globalenv prog) (rs .PC) fb f c ep tf tc →
      agree ms sp rs → P (.State rs m')) : P target := by
  cases hmatch with
  | match_states_intro _ _ _ _ _ _ _ _ _ _ _ _ hstack hfind hext hat
      hagree _ =>
      exact hcase hstack hfind hext hat hagree

private structure TailcallPremises (prog : Mach.program)
    (s : List Mach.Stackframe) (fb stackBlock ftarget : Block)
    (stackOfs : Ptrofs) (f : Mach.Function) (ros : Sum mreg Ident)
    (ms : Mach.regset) (m m₂ : Mem) : Prop where
  callee : Mach.find_function_ptr (Genv.globalenv prog) ros ms = some ftarget
  fn : Genv.find_funct_ptr (Genv.globalenv prog) fb = some (.Internal f)
  link : Mach.load_stack m (.Vptr stackBlock stackOfs) Tptr f.fn_link_ofs =
    some (Mach.parent_sp s)
  ret : Mach.load_stack m (.Vptr stackBlock stackOfs) Tptr f.fn_retaddr_ofs =
    some (Mach.parent_ra s)
  free : Mem.free m stackBlock 0 f.fn_stacksize = some m₂

private structure TailcallMatchPremises (prog : Mach.program)
    (s : List Mach.Stackframe) (fb : Block) (sp : Val) (c : Mach.code)
    (ms : Mach.regset) (m m' : Mem) (ep : Bool) (rs : Asm.regset)
    (f : Mach.Function) (tf : Asm.Function) (tc : Asm.code) : Prop where
  stack : match_stack (Genv.globalenv prog) s
  find : Genv.find_funct_ptr (Genv.globalenv prog) fb = some (.Internal f)
  mem_extends : Mem.extends m m'
  code_at_pc : transl_code_at_pc (Genv.globalenv prog) (rs .PC) fb f c ep
    tf tc
  regs : agree ms sp rs

private theorem match_states_state_elim_packed
    {prog : Mach.program} {s : List Mach.Stackframe} {fb : Block}
    {sp : Val} {c : Mach.code} {ms : Mach.regset} {m : Mem}
    {target : Asm.State} {P : Asm.State → Prop}
    (hmatch : match_states prog (.State s fb sp c ms m) target)
    (hcase : ∀ {ep m' rs f tf tc},
      TailcallMatchPremises prog s fb sp c ms m m' ep rs f tf tc →
      P (.State rs m')) : P target := by
  cases hmatch with
  | match_states_intro _ _ _ _ _ _ _ _ _ _ _ _ hstack hfind hext hat
      hagree _ =>
      exact hcase ⟨hstack, hfind, hext, hat, hagree⟩

private theorem step_simulation_Mtailcall_same [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {s : List Mach.Stackframe} {fb stackBlock ftarget : Block}
    {stackOfs : Ptrofs} {f f' : Mach.Function} {sig : Signature}
    {ros : Sum mreg Ident} {c : Mach.code} {ms : Mach.regset}
    {m m₂ m' : Mem} {ep : Bool} {rs : Asm.regset}
    {tf : Asm.Function} {tc : Asm.code}
    (hp : TailcallPremises prog s fb stackBlock ftarget stackOfs f ros ms m
      m₂)
    (hm : TailcallMatchPremises prog s fb (.Vptr stackBlock stackOfs)
      (.Mtailcall sig ros :: c) ms m m' ep rs f' tf tc)
    (hff : f = f') :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) (.State rs m') E0
        target' ∧
      match_states prog (.Callstate s ftarget ms m₂) target' := by
  obtain ⟨ofs, hpc, _hfindAt, htransFun, hcode, htail⟩ :=
    transl_code_at_pc_inv' hm.code_at_pc
  have htargetFun := functions_transl prog tprog TRANSF hm.find htransFun
  have htransFunSource : Asmgen.transf_function f = .ok tf := by
    simpa only [hff] using htransFun
  have hcodeSource :
      Asmgen.transl_code f (.Mtailcall sig ros :: c) ep = .ok tc := by
    simpa only [hff] using hcode
  exact step_simulation_Mtailcall_translated prog tprog TRANSF hp.callee
    hm.stack hm.mem_extends hp.link hp.ret hp.free hm.regs hpc htargetFun
    htransFunSource hcodeSource htail

private theorem internal_function_eq {ge : Mach.genv}
    {fb : Block} {f f' : Mach.Function}
    (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
    (hfind : Genv.find_funct_ptr ge fb = some (.Internal f')) : f = f' := by
  exact Fundef.Internal.inj (Option.some.inj (hfun.symm.trans hfind))

private theorem find_transformed_internal
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog) {fb : Block} {f : Mach.Function}
    (hfun : Genv.find_funct_ptr (Genv.globalenv prog) fb =
      some (.Internal f)) :
    ∃ tf : Asm.Function,
      Genv.find_funct_ptr (Genv.globalenv tprog) fb = some (.Internal tf) ∧
      Asmgen.transf_function f = .ok tf := by
  obtain ⟨tfd, hfindTfd, htransTfd⟩ :=
    functions_translated prog tprog TRANSF hfun
  cases ht : Asmgen.transf_function f with
  | error msg =>
      simp [Asmgen.transf_fundef, transf_partial_fundef, ht] at htransTfd
  | ok tf =>
      have heq : (.Internal tf : Asm.fundef) = tfd := by
        simpa [Asmgen.transf_fundef, transf_partial_fundef, ht] using htransTfd
      rw [← heq] at hfindTfd
      exact ⟨tf, hfindTfd, rfl⟩

private def function_entry_sp (stackBlock : Block) : Val :=
  .Vptr stackBlock POfs.zero

private def function_entry_regs (stackBlock : Block)
    (rs : Asm.regset) : Asm.regset :=
  Asm.nextinstr
    (Asm.Pregmap.set (.IR .RSP) (function_entry_sp stackBlock)
      (Asm.Pregmap.set (.IR .RAX) (rs (.IR .RSP)) rs))

private theorem function_entry_code_tail
    {f : Mach.Function} {tf : Asm.Function} {tc : Asm.code}
    (hfncode : tf.fn_code =
      .Pallocframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs :: tc) :
    code_tail (POfs.unsigned POfs.one) tf.fn_code tc := by
  rw [hfncode]
  have ht : code_tail 1
      (.Pallocframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs :: tc)
      tc := .code_tail_S 0 _ tc tc (.code_tail_0 tc)
  rw [show POfs.unsigned POfs.one = 1 from by decide]
  exact ht

private theorem function_entry_code_at_pc
    {prog : Mach.program} {fb : Block} {f : Mach.Function}
    {tf : Asm.Function} {tc : Asm.code}
    (hfun : Genv.find_funct_ptr (Genv.globalenv prog) fb =
      some (.Internal f))
    (htrans : Asmgen.transf_function f = .ok tf)
    (hfncode : tf.fn_code =
      .Pallocframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs :: tc)
    (hcode : Asmgen.transl_code f f.fn_code true = .ok tc) :
    transl_code_at_pc (Genv.globalenv prog) (.Vptr fb POfs.one) fb f
      f.fn_code true tf tc :=
  .transl_code_at_pc_intro fb POfs.one f f.fn_code true tf tc
    hfun htrans hcode (function_entry_code_tail hfncode)

private theorem function_entry_exec
    {tprog : Asm.program} {stackBlock : Block} {f : Mach.Function}
    {m' m₁' m₂' m₃' : Mem} {rs : Asm.regset} {tf : Asm.Function}
    (halloc : Mem.alloc m' 0 f.fn_stacksize = (m₁', stackBlock))
    (hlink : Mem.storev Mptr m₁'
      (Val.offset_ptr (.Vptr stackBlock POfs.zero) f.fn_link_ofs)
      (rs (.IR .RSP)) = some m₂')
    (hret : Mem.storev Mptr m₂'
      (Val.offset_ptr (.Vptr stackBlock POfs.zero) f.fn_retaddr_ofs)
      (rs .RA) = some m₃') :
    Asm.exec_instr (Genv.globalenv tprog) tf
      (.Pallocframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs)
      rs m' = .Next (function_entry_regs stackBlock rs) m₃' := by
  rw [Asm.exec_instr_Pallocframe]
  simpa only [function_entry_regs, function_entry_sp] using
    (Asm.exec_allocframe_success f.fn_stacksize f.fn_retaddr_ofs
      f.fn_link_ofs rs m' m₁' m₂' m₃' stackBlock halloc hlink hret)

private theorem function_entry_memory
    {tprog : Asm.program} {s : List Mach.Stackframe} {stackBlock : Block}
    {f : Mach.Function} {ms : Mach.regset} {m m₁ m₂ m₃ m' : Mem}
    {rs : Asm.regset} {tf : Asm.Function}
    (halloc : Mem.alloc m 0 f.fn_stacksize = (m₁, stackBlock))
    (hlink : Mach.store_stack m₁ (.Vptr stackBlock POfs.zero) Tptr
      f.fn_link_ofs (Mach.parent_sp s) = some m₂)
    (hret : Mach.store_stack m₂ (.Vptr stackBlock POfs.zero) Tptr
      f.fn_retaddr_ofs (Mach.parent_ra s) = some m₃)
    (hext : Mem.extends m m')
    (hagree : agree ms (Mach.parent_sp s) rs)
    (hatlr : rs .RA = Mach.parent_ra s) :
    ∃ m₃',
      Mem.extends m₃ m₃' ∧
      Asm.exec_instr (Genv.globalenv tprog) tf
        (.Pallocframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs)
        rs m' = .Next (function_entry_regs stackBlock rs) m₃' := by
  obtain ⟨m₁', halloc', hext₁⟩ := Mem.alloc_extends
    (lo₂ := 0) (hi₂ := f.fn_stacksize) hext halloc
    (Int.le_refl 0) (Int.le_refl f.fn_stacksize)
  obtain ⟨m₂', hlink', hext₂⟩ := Mem.storev_extends
    (v₂ := rs (.IR .RSP)) hext₁
    (by simpa [Mach.store_stack, Tptr, Mptr, chunk_of_type,
      Archi.ptr64] using hlink)
    (.lessdef_refl _)
    (by rw [hagree.agree_sp]; exact .lessdef_refl _)
  obtain ⟨m₃', hret', hext₃⟩ := Mem.storev_extends
    (v₂ := rs .RA) hext₂
    (by simpa [Mach.store_stack, Tptr, Mptr, chunk_of_type,
      Archi.ptr64] using hret)
    (.lessdef_refl _)
    (by rw [hatlr]; exact .lessdef_refl _)
  exact ⟨m₃', hext₃, function_entry_exec halloc' hlink' hret'⟩

private theorem function_entry_pc {fb stackBlock : Block} {rs : Asm.regset}
    (hatpc : rs .PC = .Vptr fb POfs.zero) :
    function_entry_regs stackBlock rs .PC = .Vptr fb POfs.one := by
  unfold function_entry_regs
  rw [nextinstr_pc]
  simp [Asm.Pregmap.set, hatpc, Val.offset_ptr]
  decide

private theorem function_entry_agree
    {s : List Mach.Stackframe} {stackBlock : Block} {ms : Mach.regset}
    {rs : Asm.regset} (hagree : agree ms (Mach.parent_sp s) rs) :
    agree (Mach.undef_regs destroyed_at_function_entry ms)
      (function_entry_sp stackBlock) (function_entry_regs stackBlock rs) := by
  have hagreeBase : agree
      (Mach.undef_regs destroyed_at_function_entry ms)
      (Mach.parent_sp s)
      (Asm.Pregmap.set (.IR .RAX) (rs (.IR .RSP)) rs) := by
    apply agree_undef_regs hagree
    intro q hdata hnot
    simp [destroyed_at_function_entry, preg_notin, Asm.preg_of,
      Asm.Pregmap.set] at hnot ⊢
    simp [hnot.1]
  have hc := agree_change_sp hagreeBase
    (sp' := function_entry_sp stackBlock) (by
      simp [function_entry_sp])
  exact agree_nextinstr hc

private theorem function_entry_rax
    {s : List Mach.Stackframe} {stackBlock : Block} {ms : Mach.regset}
    {rs : Asm.regset} (hagree : agree ms (Mach.parent_sp s) rs) :
    function_entry_regs stackBlock rs (.IR .RAX) = Mach.parent_sp s := by
  unfold function_entry_regs
  rw [nextinstr_inv1 rfl]
  simp [Asm.Pregmap.set, hagree.agree_sp]

private theorem step_simulation_function_internal_matched [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {s : List Mach.Stackframe} {fb stackBlock : Block}
    {f : Mach.Function} {ms : Mach.regset} {m m₁ m₂ m₃ m' : Mem}
    {rs : Asm.regset}
    (hfun : Genv.find_funct_ptr (Genv.globalenv prog) fb =
      some (.Internal f))
    (halloc : Mem.alloc m 0 f.fn_stacksize = (m₁, stackBlock))
    (hlink : Mach.store_stack m₁ (.Vptr stackBlock POfs.zero) Tptr
      f.fn_link_ofs (Mach.parent_sp s) = some m₂)
    (hret : Mach.store_stack m₂ (.Vptr stackBlock POfs.zero) Tptr
      f.fn_retaddr_ofs (Mach.parent_ra s) = some m₃)
    (hstack : match_stack (Genv.globalenv prog) s)
    (hext : Mem.extends m m')
    (hagree : agree ms (Mach.parent_sp s) rs)
    (hatpc : rs .PC = .Vptr fb POfs.zero)
    (hatlr : rs .RA = Mach.parent_ra s) :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) (.State rs m') E0
        target' ∧
      match_states prog
        (.State s fb (.Vptr stackBlock POfs.zero) f.fn_code
          (Mach.undef_regs destroyed_at_function_entry ms) m₃)
        target' := by
  obtain ⟨tf, hfindTarget, htrans⟩ :=
    find_transformed_internal prog tprog TRANSF hfun
  obtain ⟨tc, hfncode, hcode⟩ := transf_function_entry_inv htrans
  have hatEntry := function_entry_code_at_pc hfun htrans hfncode hcode
  obtain ⟨m₃', hext₃, hexec⟩ := function_entry_memory halloc hlink
    hret hext hagree hatlr
  refine ⟨.State (function_entry_regs stackBlock rs) m₃', ?_, ?_⟩
  · apply Smallstep.plus_one Asm.Step
    exact .exec_step_internal fb POfs.zero tf
      (.Pallocframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs)
      rs m' (function_entry_regs stackBlock rs) m₃' hatpc hfindTarget
      (by
        rw [hfncode, show POfs.unsigned POfs.zero = 0 from by decide]
        simp [Asm.find_instr]) hexec
  · exact .match_states_intro s fb (function_entry_sp stackBlock)
      f.fn_code true
      (Mach.undef_regs destroyed_at_function_entry ms) m₃ m₃'
      (function_entry_regs stackBlock rs) f tf tc hstack hfun hext₃
      (by rw [function_entry_pc hatpc]; exact hatEntry)
      (function_entry_agree hagree)
      (by intro _; exact function_entry_rax hagree)

private theorem step_simulation_function_internal [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {s : List Mach.Stackframe} {fb stackBlock : Block}
    {f : Mach.Function} {ms ms₂ : Mach.regset} {m m₁ m₂ m₃ : Mem}
    (hfun : Genv.find_funct_ptr (Genv.globalenv prog) fb =
      some (.Internal f))
    (halloc : Mem.alloc m 0 f.fn_stacksize = (m₁, stackBlock))
    (hlink : Mach.store_stack m₁ (.Vptr stackBlock POfs.zero) Tptr
      f.fn_link_ofs (Mach.parent_sp s) = some m₂)
    (hret : Mach.store_stack m₂ (.Vptr stackBlock POfs.zero) Tptr
      f.fn_retaddr_ofs (Mach.parent_ra s) = some m₃)
    (hregs : ms₂ = Mach.undef_regs destroyed_at_function_entry ms)
    {target : Asm.State}
    (hmatch : match_states prog (.Callstate s fb ms m) target) :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) target E0 target' ∧
      match_states prog
        (.State s fb (.Vptr stackBlock POfs.zero) f.fn_code ms₂ m₃)
        target' := by
  subst ms₂
  cases hmatch with
  | match_states_call _ _ _ _ m' rs hstack hext hagree hatpc hatlr =>
      exact step_simulation_function_internal_matched prog tprog TRANSF hfun
        halloc hlink hret hstack hext hagree hatpc hatlr

private theorem step_simulation_function_external [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {s : List Mach.Stackframe} {fb : Block} {ef : ExternalFunction}
    {ms ms₂ : Mach.regset} {m m₂ : Mem} {t : Trace}
    {args : List Val} {result : Val}
    (hfun : Genv.find_funct_ptr (Genv.globalenv prog) fb =
      some (.External ef))
    (hargs : Mach.extcall_arguments ms m (Mach.parent_sp s)
      (ef_sig ef) args)
    (hecall : external_call ef (Genv.to_senv (Genv.globalenv prog))
      args m t result m₂)
    (hregs : ms₂ = Mach.set_pair (loc_result (ef_sig ef)) result
      (Mach.undef_caller_save_regs ms))
    {target : Asm.State}
    (hmatch : match_states prog (.Callstate s fb ms m) target) :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) target t target' ∧
      match_states prog (.Returnstate s ms₂ m₂) target' := by
  subst ms₂
  cases hmatch with
  | match_states_call _ _ _ _ m' rs hstack hext hagree hatpc hatlr =>
      obtain ⟨tfd, hfindTarget, htrans⟩ :=
        functions_translated prog tprog TRANSF hfun
      have heq : (.External ef : Asm.fundef) = tfd := by
        simpa [Asmgen.transf_fundef, transf_partial_fundef] using htrans
      rw [← heq] at hfindTarget
      obtain ⟨args', hargs', hargsLess⟩ :=
        extcall_arguments_match hagree hext hargs
      obtain ⟨result', m₂', hecall', hresult, hext', _⟩ :=
        external_call_mem_extends ef
          (Genv.to_senv (Genv.globalenv prog)) args m t result m₂
          m' args' hecall hext hargsLess
      have hecallTarget : external_call ef
          (Genv.to_senv (Genv.globalenv tprog)) args' m' t result' m₂' :=
        external_call_symbols_preserved ef _ _ _ _ _ _ _
          (senv_preserved prog tprog TRANSF) hecall'
      let rsTarget := Asm.Pregmap.set .PC (rs .RA)
        (Asm.set_pair (Asm.loc_external_result (ef_sig ef)) result'
          (Asm.undef_caller_save_regs rs))
      refine ⟨.State rsTarget m₂', ?_, ?_⟩
      · apply Smallstep.plus_one Asm.Step
        exact .exec_step_external fb ef args' result' rs m' t rsTarget m₂'
          hatpc hfindTarget hargs' hecallTarget rfl
      · exact .match_states_return s
          (Mach.set_pair (loc_result (ef_sig ef)) result
            (Mach.undef_caller_save_regs ms))
          m₂ m₂' rsTarget hstack hext'
          (by
            have ha := agree_undef_caller_save_regs hagree
            have hb := agree_set_pair
              (p := loc_result (ef_sig ef)) ha hresult
            exact agree_set_other hb (r := .PC) (v := rs .RA) rfl)
          (by simp [rsTarget, hatlr])

private theorem step_simulation_Mbuiltin [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {s : List Mach.Stackframe} {fb : Block} {sp : Val}
    {ef : ExternalFunction} {args : List (BuiltinArg mreg)}
    {res : BuiltinRes mreg} {c : Mach.code} {ms ms₂ : Mach.regset}
    {m m₂ : Mem} {vargs : List Val} {t : Trace} {vres : Val}
    (hargs : EvalBuiltinArgs (Genv.to_senv (Genv.globalenv prog))
      ms sp m args vargs)
    (hecall : external_call ef (Genv.to_senv (Genv.globalenv prog))
      vargs m t vres m₂)
    (hregs : ms₂ = Mach.set_res res vres
      (Mach.undef_regs (destroyed_by_builtin ef) ms))
    {target : Asm.State}
    (hmatch : match_states prog
      (.State s fb sp (.Mbuiltin ef args res :: c) ms m) target) :
    ∃ target',
      Smallstep.Plus Asm.Step (Genv.globalenv tprog) target t target' ∧
      match_states prog (.State s fb sp c ms₂ m₂) target' := by
  subst ms₂
  cases hmatch with
  | match_states_intro _ _ _ _ ep _ _ m' rs f tf tc hstack hfind hext hat
      hagree haxp =>
      obtain ⟨ofs, hpc, hfindAt, htransFun, hcode, htail⟩ :=
        transl_code_at_pc_inv' hat
      simp only [Asmgen.transl_code] at hcode
      obtain ⟨k, hrest, hinstr⟩ := Res.bind_inversion hcode
      simp only [Asmgen.transl_instr, Res.ok.injEq] at hinstr
      subst tc
      have hrestFalse : Asmgen.transl_code f c false = .ok k := by
        simpa [Asmgen.it1_is_parent] using hrest
      have htargetFun := functions_transl prog tprog TRANSF hfind htransFun
      obtain ⟨vargs', hargs', hargsLess⟩ :=
        builtin_args_match hagree hext hargs
      obtain ⟨vres', m₂', hecall', hvres, hext', _⟩ :=
        external_call_mem_extends ef
          (Genv.to_senv (Genv.globalenv prog)) vargs m t vres m₂
          m' vargs' hecall hext hargsLess
      have hargsTarget : EvalBuiltinArgs
          (Genv.to_senv (Genv.globalenv tprog)) rs (rs (.IR .RSP)) m'
          (args.map (map_builtin_arg Asm.preg_of)) vargs' := by
        have hp := eval_builtin_args_preserved
          (fun id => symbols_preserved prog tprog TRANSF id) hargs'
        simpa [sp_val hagree] using hp
      have hecallTarget : external_call ef
          (Genv.to_senv (Genv.globalenv tprog)) vargs' m' t vres' m₂' :=
        external_call_symbols_preserved ef _ _ _ _ _ _ _
          (senv_preserved prog tprog TRANSF) hecall'
      let rsUndef := Asm.undef_regs
        ((destroyed_by_builtin ef).map Asm.preg_of) rs
      let rsResult := Asm.set_res (map_builtin_res Asm.preg_of res)
        vres' rsUndef
      let rsTarget := Asm.nextinstr_nf rsResult
      have htargetPC : rsTarget .PC =
          .Vptr fb (POfs.add ofs POfs.one) := by
        dsimp [rsTarget, Asm.nextinstr_nf]
        rw [nextinstr_pc]
        rw [undef_regs_other]
        · dsimp [rsResult]
          rw [set_res_other (r := .PC) (res := res) (v := vres')
            (rs := rsUndef) rfl]
          dsimp [rsUndef]
          rw [undef_regs_other_2 (rl := destroyed_by_builtin ef)
            (by
              apply (preg_notin_charact .PC _).mpr
              intro mr hmr
              exact (preg_of_not_PC mr).symm)]
          rw [hpc]
          rfl
        · intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp
      have hatNext : transl_code_at_pc (Genv.globalenv prog)
          (.Vptr fb (POfs.add ofs POfs.one)) fb f c false tf k :=
        .transl_code_at_pc_intro fb (POfs.add ofs POfs.one)
          f c false tf k hfind htransFun hrestFalse
          (code_tail_next_int (transf_function_no_overflow htransFun) htail)
      have hagreeUndef : agree
          (Mach.undef_regs (destroyed_by_builtin ef) ms) sp rsUndef := by
        apply agree_undef_regs hagree
        intro q hdata hnot
        dsimp [rsUndef]
        exact undef_regs_other_2 hnot
      have hagreeTarget : agree
          (Mach.set_res res vres
            (Mach.undef_regs (destroyed_by_builtin ef) ms)) sp rsTarget := by
        have hr : agree
            (Mach.set_res res vres
              (Mach.undef_regs (destroyed_by_builtin ef) ms)) sp rsResult := by
          exact agree_set_res hagreeUndef hvres
        simpa only [rsTarget] using agree_nextinstr_nf hr
      refine ⟨.State rsTarget m₂', ?_, ?_⟩
      · apply Smallstep.plus_one Asm.Step
        exact .exec_step_builtin fb ofs tf ef
          (args.map (map_builtin_arg Asm.preg_of))
          (map_builtin_res Asm.preg_of res) rs m' vargs' t vres'
          rsTarget m₂' hpc htargetFun (find_instr_tail htail)
          hargsTarget hecallTarget rfl
      · exact .match_states_intro s fb sp c false
          (Mach.set_res res vres
            (Mach.undef_regs (destroyed_by_builtin ef) ms))
          m₂ m₂' rsTarget f tf k hstack hfind hext'
          (by rw [htargetPC]; exact hatNext) hagreeTarget (by simp)

/-- `Asmgenproof.step_simulation`: every Mach transition is simulated by
one or more target transitions, except the administrative return-pop step,
which strictly decreases `measure`. -/
theorem step_simulation [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog)
    {S₁ S₂ : Mach.State} {t : Trace}
    (hstep : Mach.Step return_address_offset (Genv.globalenv prog) S₁ t S₂)
    {S₁' : Asm.State} (hmatch : match_states prog S₁ S₁') :
    (∃ S₂', Smallstep.Plus Asm.Step (Genv.globalenv tprog) S₁' t S₂' ∧
      match_states prog S₂ S₂') ∨
    (measure S₂ < measure S₁ ∧ t = E0 ∧
      match_states prog S₂ S₁') := by
  cases hstep with
  | exec_Mlabel s f sp lbl c rs m =>
      exact .inl (step_simulation_Mlabel prog tprog TRANSF hmatch)
  | exec_Mgetstack s f sp ofs ty dst c rs m v hload =>
      exact .inl (step_simulation_Mgetstack prog tprog TRANSF hload hmatch)
  | exec_Msetstack s f sp src ofs ty c rs m m₂ rs₂ hstore hregs =>
      exact .inl
        (step_simulation_Msetstack prog tprog TRANSF hstore hregs hmatch)
  | exec_Mgetparam s fb f sp ofs ty dst c rs m v rs₂ hfun hlink hload
      hregs =>
      exact .inl (step_simulation_Mgetparam prog tprog TRANSF
        hfun hlink hload hregs hmatch)
  | exec_Mop s f sp op args res c rs m v rs₂ heval hregs =>
      exact .inl
        (step_simulation_Mop prog tprog TRANSF heval hregs hmatch)
  | exec_Mload s f sp chunk addr args dst c rs m a v rs₂ haddr hload
      hregs =>
      exact .inl (step_simulation_Mload prog tprog TRANSF
        haddr hload hregs hmatch)
  | exec_Mstore s f sp chunk addr args src c rs m m₂ a rs₂ haddr hstore
      hregs =>
      exact .inl (step_simulation_Mstore prog tprog TRANSF
        haddr hstore hregs hmatch)
  | exec_Mcall s fb sp sig ros c rs m f ftarget ra hcallee hfun hra =>
      exact .inl (step_simulation_Mcall prog tprog TRANSF
        hcallee hfun hra hmatch)
  | exec_Mtailcall s fb stackBlock stackOfs sig ros c rs m f ftarget m₂
      hcallee hfun hlink hret hfree =>
      let hp : TailcallPremises prog s fb stackBlock ftarget stackOfs f ros
          rs m m₂ := ⟨hcallee, hfun, hlink, hret, hfree⟩
      cases match_states_state_data hmatch with
      | intro _ _ _ _ _ _ hstack hfind hext hat hagree =>
          exact .inl
            (step_simulation_Mtailcall_same prog tprog TRANSF hp
              ⟨hstack, hfind, hext, hat, hagree⟩
              (internal_function_eq hfun hfind))
  | exec_Mbuiltin s f sp rs m ef args res c vargs t vres rs₂ m₂ hargs
      hecall hregs =>
      exact .inl (step_simulation_Mbuiltin prog tprog TRANSF
        hargs hecall hregs hmatch)
  | exec_Mgoto s fb f sp lbl c rs m c' hfun hlabel =>
      exact .inl
        (step_simulation_Mgoto prog tprog TRANSF hfun hlabel hmatch)
  | exec_Mcond_true s fb f sp cond args lbl c rs m c' rs₂ heval hfun
      hlabel hregs =>
      exact .inl (step_simulation_Mcond_true prog tprog TRANSF
        heval hfun hlabel hregs hmatch)
  | exec_Mcond_false s f sp cond args lbl c rs m rs₂ heval hregs =>
      exact .inl (step_simulation_Mcond_false prog tprog TRANSF
        heval hregs hmatch)
  | exec_Mjumptable s fb f sp arg table c rs m n lbl c' rs₂ harg hnth
      hfun hlabel hregs =>
      exact .inl (step_simulation_Mjumptable prog tprog TRANSF
        harg hnth hfun hlabel hregs hmatch)
  | exec_Mreturn s fb stackBlock stackOfs c rs m f m₂ hfun hlink hret
      hfree =>
      exact .inl (step_simulation_Mreturn prog tprog TRANSF
        hfun hlink hret hfree hmatch)
  | exec_function_internal s fb rs m f m₁ m₂ m₃ stackBlock rs₂ hfun
      halloc hlink hret hregs =>
      exact .inl (step_simulation_function_internal prog tprog TRANSF
        hfun halloc hlink hret hregs hmatch)
  | exec_function_external s fb rs m t rs₂ ef args result m₂ hfun hargs
      hecall hregs =>
      exact .inl (step_simulation_function_external prog tprog TRANSF
        hfun hargs hecall hregs hmatch)
  | exec_return s fb sp ra c ms m =>
      cases hmatch with
      | match_states_return _ _ _ m' ars hstack hext hagree hatpc =>
          cases hstack with
          | match_stack_cons _ _ _ _ _ f tf tc hfind hat hsp hstackTail =>
              refine .inr ⟨by simp [measure], rfl, ?_⟩
              exact .match_states_intro s fb sp c false ms m m' ars f tf tc
                hstackTail hfind hext
                (by
                  rw [hatpc]
                  simpa [Mach.parent_ra] using hat)
                (by simpa [Mach.parent_sp] using hagree)
                (by simp)

/-- `Asmgenproof.transf_program_correct`. -/
theorem transf_program_correct [ExternalCalls]
    (prog : Mach.program) (tprog : Asm.program)
    (TRANSF : match_prog prog tprog) :
    Smallstep.ForwardSimulation
      (Mach.semantics return_address_offset prog) (Asm.semantics tprog) := by
  apply Smallstep.forward_simulation_star
  · exact (senv_preserved prog tprog TRANSF).2.1
  · exact fun _ hinit => transf_initial_states prog tprog TRANSF hinit
  · exact fun _ _ _ hmatch hfinal =>
      transf_final_states prog hmatch hfinal
  · exact fun _ _ _ hstep _ hmatch =>
      step_simulation prog tprog TRANSF hstep hmatch

end Asmgenproof
end LCC
