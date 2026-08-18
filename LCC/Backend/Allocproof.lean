/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Allocproof.v`.

  Correctness of the validated register-allocation pass from RTL to LTL.
-/
import LCC.Backend.Allocation

namespace LCC
namespace Allocproof

open Allocation Typ Xtype Loc Slot Rpair BuiltinArg BuiltinRes

/-! ## Soundness of the structural checks -/

/-- `Allocproof.match_prog`. -/
def match_prog [RegallocOracle] (p : RTL.program) (tp : LTL.program) : Prop :=
  match_program (fun _ f tf => Allocation.transf_fundef f = .ok tf) Eq p tp

/-- `Allocproof.transf_program_match`. -/
theorem transf_program_match [RegallocOracle] {p : RTL.program} {tp : LTL.program}
    (h : Allocation.transf_program p = .ok tp) : match_prog p tp := by
  exact match_transform_partial_program Allocation.transf_fundef p tp h

/-- Expand one abstract allocator move into the corresponding LTL instruction. -/
def expand_move : Allocation.move → LTL.Instruction
  | .MV (.R src) (.R dst) => .Lop .Omove [src] dst
  | .MV (.S sl ofs ty) (.R dst) => .Lgetstack sl ofs ty dst
  | .MV (.R src) (.S sl ofs ty) => .Lsetstack src sl ofs ty
  | .MV (.S _ _ _) (.S _ _ _) => .Lreturn
  | .MVmakelong src₁ src₂ dst => .Lop .Omakelong [src₁, src₂] dst
  | .MVlowlong src dst => .Lop .Olowlong [src] dst
  | .MVhighlong src dst => .Lop .Ohighlong [src] dst

/-- Expand a sequence of abstract moves in front of a continuation block. -/
def expand_moves (mv : Allocation.moves) (k : LTL.bblock) : LTL.bblock :=
  mv.map expand_move ++ k

/-- The sole malformed move is a direct stack-to-stack transfer. -/
def wf_move : Allocation.move → Prop
  | .MV (.S _ _ _) (.S _ _ _) => False
  | _ => True

def wf_moves (mv : Allocation.moves) : Prop := ∀ m ∈ mv, wf_move m

/-- Declarative shape certified by the executable structural checker. -/
inductive expand_block_shape :
    Allocation.block_shape → RTL.Instruction → LTL.bblock → Prop where
  | ebs_nop (mv s k) (hwf : wf_moves mv) :
      expand_block_shape (.BSnop mv s) (.Inop s)
        (expand_moves mv (.Lbranch s :: k))
  | ebs_move (src dst mv s k) (hwf : wf_moves mv) :
      expand_block_shape (.BSmove src dst mv s) (.Iop .Omove [src] dst s)
        (expand_moves mv (.Lbranch s :: k))
  | ebs_makelong (src₁ src₂ dst mv s k) (hwf : wf_moves mv)
      (hsplit : Archi.splitlong = true) :
      expand_block_shape (.BSmakelong src₁ src₂ dst mv s)
        (.Iop .Omakelong [src₁, src₂] dst s)
        (expand_moves mv (.Lbranch s :: k))
  | ebs_lowlong (src dst mv s k) (hwf : wf_moves mv)
      (hsplit : Archi.splitlong = true) :
      expand_block_shape (.BSlowlong src dst mv s) (.Iop .Olowlong [src] dst s)
        (expand_moves mv (.Lbranch s :: k))
  | ebs_highlong (src dst mv s k) (hwf : wf_moves mv)
      (hsplit : Archi.splitlong = true) :
      expand_block_shape (.BShighlong src dst mv s) (.Iop .Ohighlong [src] dst s)
        (expand_moves mv (.Lbranch s :: k))
  | ebs_op (op args res mv₁ args' res' mv₂ s k)
      (hwf₁ : wf_moves mv₁) (hwf₂ : wf_moves mv₂) :
      expand_block_shape (.BSop op args res mv₁ args' res' mv₂ s)
        (.Iop op args res s)
        (expand_moves mv₁
          (.Lop op args' res' :: expand_moves mv₂ (.Lbranch s :: k)))
  | ebs_op_dead (op args res mv s k) (hwf : wf_moves mv) :
      expand_block_shape (.BSopdead op args res mv s) (.Iop op args res s)
        (expand_moves mv (.Lbranch s :: k))
  | ebs_load (chunk addr args dst mv₁ args' dst' mv₂ s k)
      (hwf₁ : wf_moves mv₁) (hwf₂ : wf_moves mv₂) :
      expand_block_shape (.BSload chunk addr args dst mv₁ args' dst' mv₂ s)
        (.Iload chunk addr args dst s)
        (expand_moves mv₁
          (.Lload chunk addr args' dst' :: expand_moves mv₂ (.Lbranch s :: k)))
  | ebs_load2 (addr addr₂ args dst mv₁ args₁' dst₁' mv₂ args₂' dst₂' mv₃ s k)
      (hwf₁ : wf_moves mv₁) (hwf₂ : wf_moves mv₂) (hwf₃ : wf_moves mv₃)
      (hsplit : Archi.splitlong = true)
      (hoffset : offset_addressing addr 4 = some addr₂) :
      expand_block_shape
        (.BSload2 addr addr₂ args dst mv₁ args₁' dst₁' mv₂ args₂' dst₂' mv₃ s)
        (.Iload .Mint64 addr args dst s)
        (expand_moves mv₁ (.Lload .Mint32 addr args₁' dst₁' ::
          expand_moves mv₂ (.Lload .Mint32 addr₂ args₂' dst₂' ::
            expand_moves mv₃ (.Lbranch s :: k))))
  | ebs_load2_1 (addr args dst mv₁ args' dst' mv₂ s k)
      (hwf₁ : wf_moves mv₁) (hwf₂ : wf_moves mv₂)
      (hsplit : Archi.splitlong = true) :
      expand_block_shape (.BSload2_1 addr args dst mv₁ args' dst' mv₂ s)
        (.Iload .Mint64 addr args dst s)
        (expand_moves mv₁ (.Lload .Mint32 addr args' dst' ::
          expand_moves mv₂ (.Lbranch s :: k)))
  | ebs_load2_2 (addr addr₂ args dst mv₁ args' dst' mv₂ s k)
      (hwf₁ : wf_moves mv₁) (hwf₂ : wf_moves mv₂)
      (hsplit : Archi.splitlong = true)
      (hoffset : offset_addressing addr 4 = some addr₂) :
      expand_block_shape (.BSload2_2 addr addr₂ args dst mv₁ args' dst' mv₂ s)
        (.Iload .Mint64 addr args dst s)
        (expand_moves mv₁ (.Lload .Mint32 addr₂ args' dst' ::
          expand_moves mv₂ (.Lbranch s :: k)))
  | ebs_load_dead (chunk addr args dst mv s k) (hwf : wf_moves mv) :
      expand_block_shape (.BSloaddead chunk addr args dst mv s)
        (.Iload chunk addr args dst s) (expand_moves mv (.Lbranch s :: k))
  | ebs_store (chunk addr args src mv₁ args' src' s k)
      (hwf₁ : wf_moves mv₁) :
      expand_block_shape (.BSstore chunk addr args src mv₁ args' src' s)
        (.Istore chunk addr args src s)
        (expand_moves mv₁ (.Lstore chunk addr args' src' :: .Lbranch s :: k))
  | ebs_store2 (addr addr₂ args src mv₁ args₁' src₁' mv₂ args₂' src₂' s k)
      (hwf₁ : wf_moves mv₁) (hwf₂ : wf_moves mv₂)
      (hsplit : Archi.splitlong = true)
      (hoffset : offset_addressing addr 4 = some addr₂) :
      expand_block_shape
        (.BSstore2 addr addr₂ args src mv₁ args₁' src₁' mv₂ args₂' src₂' s)
        (.Istore .Mint64 addr args src s)
        (expand_moves mv₁ (.Lstore .Mint32 addr args₁' src₁' ::
          expand_moves mv₂ (.Lstore .Mint32 addr₂ args₂' src₂' ::
            .Lbranch s :: k)))
  | ebs_call (sg ros args res mv₁ ros' mv₂ s k)
      (hwf₁ : wf_moves mv₁) (hwf₂ : wf_moves mv₂) :
      expand_block_shape (.BScall sg ros args res mv₁ ros' mv₂ s)
        (.Icall sg ros args res s)
        (expand_moves mv₁ (.Lcall sg ros' :: expand_moves mv₂ (.Lbranch s :: k)))
  | ebs_tailcall (sg ros args mv ros' k) (hwf : wf_moves mv) :
      expand_block_shape (.BStailcall sg ros args mv ros') (.Itailcall sg ros args)
        (expand_moves mv (.Ltailcall sg ros' :: k))
  | ebs_builtin (ef args res mv₁ args' res' mv₂ s k)
      (hwf₁ : wf_moves mv₁) (hwf₂ : wf_moves mv₂) :
      expand_block_shape (.BSbuiltin ef args res mv₁ args' res' mv₂ s)
        (.Ibuiltin ef args res s)
        (expand_moves mv₁ (.Lbuiltin ef args' res' ::
          expand_moves mv₂ (.Lbranch s :: k)))
  | ebs_cond (cond args mv args' s₁ s₂ k) (hwf : wf_moves mv) :
      expand_block_shape (.BScond cond args mv args' s₁ s₂)
        (.Icond cond args s₁ s₂)
        (expand_moves mv (.Lcond cond args' s₁ s₂ :: k))
  | ebs_jumptable (arg mv arg' tbl k) (hwf : wf_moves mv) :
      expand_block_shape (.BSjumptable arg mv arg' tbl) (.Ijumptable arg tbl)
        (expand_moves mv (.Ljumptable arg' tbl :: k))
  | ebs_return (arg mv k) (hwf : wf_moves mv) :
      expand_block_shape (.BSreturn arg mv) (.Ireturn arg)
        (expand_moves mv (.Lreturn :: k))

/-- Moving a newly accumulated item across `reverse` preserves expansion. -/
theorem expand_moves_cons (m : Allocation.move) (accu : Allocation.moves)
    (b : LTL.bblock) :
    expand_moves (List.reverse (m :: accu)) b =
      expand_moves (List.reverse accu) (expand_move m :: b) := by
  simp [expand_moves, List.map_reverse, List.reverse_cons, List.append_assoc]

private theorem reverse_wf_moves {accu : Allocation.moves} (h : wf_moves accu) :
    wf_moves accu.reverse := by
  intro m hm
  exact h m (by simpa using hm)

/-- Soundness of the ordinary move prefix parser. -/
theorem extract_moves_sound {b : LTL.bblock} {mv : Allocation.moves}
    {b' : LTL.bblock} (h : Allocation.extract_moves [] b = (mv, b')) :
    wf_moves mv ∧ b = expand_moves mv b' := by
  have aux : ∀ (b : LTL.bblock) (accu mv : Allocation.moves) (b' : LTL.bblock),
      Allocation.extract_moves accu b = (mv, b') → wf_moves accu →
      wf_moves mv ∧ expand_moves accu.reverse b = expand_moves mv b' := by
    intro b
    induction b with
    | nil =>
        intro accu mv b' heq hwf
        simp only [Allocation.extract_moves] at heq
        cases heq
        exact ⟨reverse_wf_moves hwf, rfl⟩
    | cons i tail ih =>
        intro accu mv b' heq hwf
        cases i with
        | Lgetstack sl ofs ty dst =>
            simp only [Allocation.extract_moves] at heq
            have r := ih (.MV (.S sl ofs ty) (.R dst) :: accu) mv b' heq
              (by intro m hm; simp only [List.mem_cons] at hm; rcases hm with rfl | hm
                  · simp [wf_move]
                  · exact hwf m hm)
            rw [expand_moves_cons] at r
            exact ⟨r.1, r.2⟩
        | Lsetstack src sl ofs ty =>
            simp only [Allocation.extract_moves] at heq
            have r := ih (.MV (.R src) (.S sl ofs ty) :: accu) mv b' heq
              (by intro m hm; simp only [List.mem_cons] at hm; rcases hm with rfl | hm
                  · simp [wf_move]
                  · exact hwf m hm)
            rw [expand_moves_cons] at r
            exact ⟨r.1, r.2⟩
        | Lop op args res =>
            cases hm : is_move_operation op args with
            | none =>
                simp only [Allocation.extract_moves, hm] at heq
                cases heq
                exact ⟨reverse_wf_moves hwf, rfl⟩
            | some src =>
                simp only [Allocation.extract_moves, hm] at heq
                obtain ⟨rfl, rfl⟩ := is_move_operation_correct op args src hm
                have r := ih (.MV (.R src) (.R res) :: accu) mv b' heq
                  (by intro m hm; simp only [List.mem_cons] at hm; rcases hm with rfl | hm
                      · simp [wf_move]
                      · exact hwf m hm)
                rw [expand_moves_cons] at r
                exact ⟨r.1, r.2⟩
        | _ =>
            simp only [Allocation.extract_moves] at heq
            cases heq
            exact ⟨reverse_wf_moves hwf, rfl⟩
  have r := aux b [] mv b' h (by simp [wf_moves])
  simpa [expand_moves] using r

/-- Soundness of the extended move prefix parser used around calls. -/
theorem extract_moves_ext_sound {b : LTL.bblock} {mv : Allocation.moves}
    {b' : LTL.bblock} (h : Allocation.extract_moves_ext [] b = (mv, b')) :
    wf_moves mv ∧ b = expand_moves mv b' := by
  have aux : ∀ (b : LTL.bblock) (accu mv : Allocation.moves) (b' : LTL.bblock),
      Allocation.extract_moves_ext accu b = (mv, b') → wf_moves accu →
      wf_moves mv ∧ expand_moves accu.reverse b = expand_moves mv b' := by
    intro b
    induction b with
    | nil =>
        intro accu mv b' heq hwf
        simp only [Allocation.extract_moves_ext] at heq
        cases heq
        exact ⟨reverse_wf_moves hwf, rfl⟩
    | cons i tail ih =>
        intro accu mv b' heq hwf
        have cons_wf : ∀ m, wf_move m → wf_moves (m :: accu) := by
          intro m hm x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hm
          · exact hwf x hx
        cases i with
        | Lgetstack sl ofs ty dst =>
            simp only [Allocation.extract_moves_ext] at heq
            have r := ih (.MV (.S sl ofs ty) (.R dst) :: accu) mv b' heq
              (cons_wf _ (by simp [wf_move]))
            rw [expand_moves_cons] at r
            exact ⟨r.1, r.2⟩
        | Lsetstack src sl ofs ty =>
            simp only [Allocation.extract_moves_ext] at heq
            have r := ih (.MV (.R src) (.S sl ofs ty) :: accu) mv b' heq
              (cons_wf _ (by simp [wf_move]))
            rw [expand_moves_cons] at r
            exact ⟨r.1, r.2⟩
        | Lop op args res =>
            cases hk : Allocation.classify_operation op args with
            | operation_Omove src =>
                simp only [Allocation.extract_moves_ext, hk] at heq
                have r := ih (.MV (.R src) (.R res) :: accu) mv b' heq
                  (cons_wf _ (by simp [wf_move]))
                rw [expand_moves_cons] at r
                exact ⟨r.1, r.2⟩
            | operation_Omakelong src₁ src₂ =>
                simp only [Allocation.extract_moves_ext, hk] at heq
                have r := ih (.MVmakelong src₁ src₂ res :: accu) mv b' heq
                  (cons_wf _ (by simp [wf_move]))
                rw [expand_moves_cons] at r
                exact ⟨r.1, r.2⟩
            | operation_Olowlong src =>
                simp only [Allocation.extract_moves_ext, hk] at heq
                have r := ih (.MVlowlong src res :: accu) mv b' heq
                  (cons_wf _ (by simp [wf_move]))
                rw [expand_moves_cons] at r
                exact ⟨r.1, r.2⟩
            | operation_Ohighlong src =>
                simp only [Allocation.extract_moves_ext, hk] at heq
                have r := ih (.MVhighlong src res :: accu) mv b' heq
                  (cons_wf _ (by simp [wf_move]))
                rw [expand_moves_cons] at r
                exact ⟨r.1, r.2⟩
            | operation_other op' args' =>
                simp only [Allocation.extract_moves_ext, hk] at heq
                cases heq
                exact ⟨reverse_wf_moves hwf, rfl⟩
        | _ =>
            simp only [Allocation.extract_moves_ext] at heq
            cases heq
            exact ⟨reverse_wf_moves hwf, rfl⟩
  have r := aux b [] mv b' h (by simp [wf_moves])
  simpa [expand_moves] using r

/-- A successful successor check exposes the final branch instruction. -/
theorem check_succ_sound {s : RTL.node} {b : LTL.bblock}
    (h : Allocation.check_succ s b = true) :
    ∃ k, b = .Lbranch s :: k := by
  cases b with
  | nil => simp [Allocation.check_succ] at h
  | cons i k =>
      cases i <;> simp [Allocation.check_succ] at h
      case Lbranch s' =>
        subst s'
        exact ⟨k, rfl⟩

private theorem pair_Iop_block_sound {op : Operation} {args : List reg}
    {res : reg} {s : RTL.node} {b : LTL.bblock} {shape : Allocation.block_shape}
    (h : Allocation.pair_Iop_block op args res s b = some shape) :
    expand_block_shape shape (.Iop op args res s) b := by
  generalize hparse₁ : Allocation.extract_moves [] b = parsed₁
  obtain ⟨mv₁, b₁⟩ := parsed₁
  unfold Allocation.pair_Iop_block at h
  simp only [hparse₁] at h
  have hs₁ := extract_moves_sound hparse₁
  cases b₁ with
  | nil =>
      simp [Allocation.check_succ] at h
  | cons i b₂ =>
      cases i with
      | Lop op' args' res' =>
          generalize hparse₂ : Allocation.extract_moves [] b₂ = parsed₂
          obtain ⟨mv₂, b₃⟩ := parsed₂
          simp only [hparse₂] at h
          have hs₂ := extract_moves_sound hparse₂
          split at h <;> rename_i hop
          · split at h <;> rename_i hsucc
            · cases h
              have ⟨k, hb₃⟩ := check_succ_sound hsucc
              subst op'
              rw [hs₁.2, hs₂.2, hb₃]
              exact .ebs_op op args res mv₁ args' res' mv₂ s k
                hs₁.1 hs₂.1
            · contradiction
          · contradiction
      | Lbranch succ =>
          simp only [Allocation.check_succ] at h
          split at h <;> rename_i hsucc
          · cases h
            simp only [decide_eq_true_eq] at hsucc
            subst succ
            rw [hs₁.2]
            exact .ebs_op_dead op args res mv₁ s b₂ hs₁.1
          · contradiction
      | _ =>
          simp [Allocation.check_succ] at h

/-- The executable instruction/block pairing check certifies the declared shape. -/
theorem pair_instr_block_sound {i : RTL.Instruction} {b : LTL.bblock}
    {shape : Allocation.block_shape}
    (h : Allocation.pair_instr_block i b = some shape) :
    expand_block_shape shape i b := by
  cases i with
  | Inop s =>
      generalize hp : Allocation.extract_moves [] b = parsed
      obtain ⟨mv, b₁⟩ := parsed
      simp only [Allocation.pair_instr_block, hp] at h
      have hs := extract_moves_sound hp
      split at h <;> rename_i hsucc
      · cases h
        have ⟨k, hb₁⟩ := check_succ_sound hsucc
        rw [hs.2, hb₁]
        exact .ebs_nop mv s k hs.1
      · contradiction
  | Iop op args res s =>
      cases hk : Allocation.classify_operation op args with
      | operation_Omove src =>
          generalize hp : Allocation.extract_moves [] b = parsed
          obtain ⟨mv, b₁⟩ := parsed
          simp only [Allocation.pair_instr_block, hk, hp] at h
          have hs := extract_moves_sound hp
          split at h <;> rename_i hsucc
          · cases h
            have ⟨k, hb₁⟩ := check_succ_sound hsucc
            rw [hs.2, hb₁]
            exact .ebs_move src res mv s k hs.1
          · contradiction
      | operation_Omakelong src₁ src₂ =>
          simp only [Allocation.pair_instr_block, hk] at h
          cases hsplit : Archi.splitlong with
          | false =>
              simp only [hsplit, Bool.false_eq_true, ↓reduceIte] at h
              exact pair_Iop_block_sound h
          | true =>
              generalize hp : Allocation.extract_moves [] b = parsed
              obtain ⟨mv, b₁⟩ := parsed
              simp only [hsplit, ↓reduceIte, hp] at h
              have hs := extract_moves_sound hp
              split at h <;> rename_i hsucc
              · cases h
                have ⟨k, hb₁⟩ := check_succ_sound hsucc
                rw [hs.2, hb₁]
                exact .ebs_makelong src₁ src₂ res mv s k hs.1 hsplit
              · contradiction
      | operation_Olowlong src =>
          simp only [Allocation.pair_instr_block, hk] at h
          cases hsplit : Archi.splitlong with
          | false =>
              simp only [hsplit, Bool.false_eq_true, ↓reduceIte] at h
              exact pair_Iop_block_sound h
          | true =>
              generalize hp : Allocation.extract_moves [] b = parsed
              obtain ⟨mv, b₁⟩ := parsed
              simp only [hsplit, ↓reduceIte, hp] at h
              have hs := extract_moves_sound hp
              split at h <;> rename_i hsucc
              · cases h
                have ⟨k, hb₁⟩ := check_succ_sound hsucc
                rw [hs.2, hb₁]
                exact .ebs_lowlong src res mv s k hs.1 hsplit
              · contradiction
      | operation_Ohighlong src =>
          simp only [Allocation.pair_instr_block, hk] at h
          cases hsplit : Archi.splitlong with
          | false =>
              simp only [hsplit, Bool.false_eq_true, ↓reduceIte] at h
              exact pair_Iop_block_sound h
          | true =>
              generalize hp : Allocation.extract_moves [] b = parsed
              obtain ⟨mv, b₁⟩ := parsed
              simp only [hsplit, ↓reduceIte, hp] at h
              have hs := extract_moves_sound hp
              split at h <;> rename_i hsucc
              · cases h
                have ⟨k, hb₁⟩ := check_succ_sound hsucc
                rw [hs.2, hb₁]
                exact .ebs_highlong src res mv s k hs.1 hsplit
              · contradiction
      | operation_other op' args' =>
          simp only [Allocation.pair_instr_block, hk] at h
          exact pair_Iop_block_sound h
  | Iload chunk addr args dst s =>
      generalize hp₁ : Allocation.extract_moves [] b = parsed₁
      obtain ⟨mv₁, b₁⟩ := parsed₁
      have hs₁ := extract_moves_sound hp₁
      cases b₁ with
      | nil => simp [Allocation.pair_instr_block, hp₁, Allocation.check_succ] at h
      | cons instr b₂ =>
          cases instr with
          | Lload chunk' addr' args' dst' =>
              simp only [Allocation.pair_instr_block, hp₁] at h
              split at h <;> rename_i hlong
              · have hparts : chunk = .Mint64 ∧ Archi.splitlong = true := by
                  simpa using hlong
                rcases hparts with ⟨rfl, hsplit⟩
                split at h <;> rename_i hchunk'
                · generalize hp₂ : Allocation.extract_moves [] b₂ = parsed₂
                  obtain ⟨mv₂, b₃⟩ := parsed₂
                  simp only [hp₂] at h
                  have hs₂ := extract_moves_sound hp₂
                  cases b₃ with
                  | nil => simp [Allocation.check_succ] at h
                  | cons instr₂ b₄ =>
                      cases instr₂ with
                      | Lload chunk'' addr'' args'' dst'' =>
                          generalize hp₃ : Allocation.extract_moves [] b₄ = parsed₃
                          obtain ⟨mv₃, b₅⟩ := parsed₃
                          simp only [hp₃] at h
                          have hs₃ := extract_moves_sound hp₃
                          split at h <;> rename_i hchunk''
                          · split at h <;> rename_i haddr
                            · split at h <;> rename_i hoffset
                              · split at h <;> rename_i hsucc
                                · have hshape : shape =
                                      .BSload2 addr addr'' args dst mv₁ args' dst'
                                        mv₂ args'' dst'' mv₃ s :=
                                    (Option.some.inj h).symm
                                  subst shape
                                  subst chunk'
                                  subst chunk''
                                  subst addr'
                                  have ⟨k, hb₅⟩ := check_succ_sound hsucc
                                  rw [hs₁.2, hs₂.2, hs₃.2, hb₅]
                                  exact .ebs_load2 addr addr'' args dst mv₁ args' dst'
                                    mv₂ args'' dst'' mv₃ s k hs₁.1 hs₂.1
                                    hs₃.1 hsplit hoffset
                                · contradiction
                              · contradiction
                            · contradiction
                          · contradiction
                      | Lbranch succ =>
                          simp only [Allocation.check_succ] at h
                          split at h <;> rename_i hsucc
                          · split at h <;> rename_i haddr
                            · cases h
                              subst chunk'
                              subst addr'
                              simp only [decide_eq_true_eq] at hsucc
                              subst succ
                              rw [hs₁.2, hs₂.2]
                              exact .ebs_load2_1 addr args dst mv₁ args' dst' mv₂ s b₄
                                hs₁.1 hs₂.1 hsplit
                            · split at h <;> rename_i hoffset
                              · cases h
                                subst chunk'
                                simp only [decide_eq_true_eq] at hsucc
                                subst succ
                                rw [hs₁.2, hs₂.2]
                                exact .ebs_load2_2 addr addr' args dst mv₁ args' dst' mv₂ s b₄
                                  hs₁.1 hs₂.1 hsplit hoffset
                              · contradiction
                          · contradiction
                      | _ => simp [Allocation.check_succ] at h
                · contradiction
              · generalize hp₂ : Allocation.extract_moves [] b₂ = parsed₂
                obtain ⟨mv₂, b₃⟩ := parsed₂
                simp only [hp₂] at h
                have hs₂ := extract_moves_sound hp₂
                split at h <;> rename_i hchunk
                · split at h <;> rename_i haddr
                  · split at h <;> rename_i hsucc
                    · cases h
                      subst chunk'
                      subst addr'
                      have ⟨k, hb₃⟩ := check_succ_sound hsucc
                      rw [hs₁.2, hs₂.2, hb₃]
                      exact .ebs_load chunk addr args dst mv₁ args' dst' mv₂ s k
                        hs₁.1 hs₂.1
                    · contradiction
                  · contradiction
                · contradiction
          | Lbranch succ =>
              simp only [Allocation.pair_instr_block, hp₁, Allocation.check_succ] at h
              split at h <;> rename_i hsucc
              · cases h
                simp only [decide_eq_true_eq] at hsucc
                subst succ
                rw [hs₁.2]
                exact .ebs_load_dead chunk addr args dst mv₁ s b₂ hs₁.1
              · contradiction
          | _ => simp [Allocation.pair_instr_block, hp₁, Allocation.check_succ] at h
  | Istore chunk addr args src s =>
      generalize hp₁ : Allocation.extract_moves [] b = parsed₁
      obtain ⟨mv₁, b₁⟩ := parsed₁
      have hs₁ := extract_moves_sound hp₁
      cases b₁ with
      | nil => simp [Allocation.pair_instr_block, hp₁] at h
      | cons instr b₂ =>
          cases instr with
          | Lstore chunk' addr' args' src' =>
              simp only [Allocation.pair_instr_block, hp₁] at h
              split at h <;> rename_i hlong
              · have hparts : chunk = .Mint64 ∧ Archi.splitlong = true := by
                  simpa using hlong
                rcases hparts with ⟨rfl, hsplit⟩
                generalize hp₂ : Allocation.extract_moves [] b₂ = parsed₂
                obtain ⟨mv₂, b₃⟩ := parsed₂
                simp only [hp₂] at h
                have hs₂ := extract_moves_sound hp₂
                cases b₃ with
                | nil => contradiction
                | cons instr₂ b₄ =>
                    cases instr₂ with
                    | Lstore chunk'' addr'' args'' src'' =>
                        change
                          (if chunk' = .Mint32 then
                            if chunk'' = .Mint32 then
                              if addr = addr' then
                                if offset_addressing addr 4 = some addr'' then
                                  if Allocation.check_succ s b₄ then
                                    some (.BSstore2 addr addr'' args src mv₁ args' src'
                                      mv₂ args'' src'' s)
                                  else none
                                else none
                              else none
                            else none
                          else none) = some shape at h
                        split at h <;> rename_i hchunk'
                        · split at h <;> rename_i hchunk''
                          · split at h <;> rename_i haddr
                            · split at h <;> rename_i hoffset
                              · split at h <;> rename_i hsucc
                                · have hshape : shape =
                                      .BSstore2 addr addr'' args src mv₁ args' src'
                                        mv₂ args'' src'' s :=
                                    (Option.some.inj h).symm
                                  subst shape
                                  subst chunk'
                                  subst chunk''
                                  subst addr'
                                  have ⟨k, hb₄⟩ := check_succ_sound hsucc
                                  rw [hs₁.2, hs₂.2, hb₄]
                                  exact .ebs_store2 addr addr'' args src mv₁ args' src'
                                    mv₂ args'' src'' s k hs₁.1 hs₂.1 hsplit hoffset
                                · contradiction
                              · contradiction
                            · contradiction
                          · contradiction
                        · contradiction
                    | _ => contradiction
              · split at h <;> rename_i hchunk
                · split at h <;> rename_i haddr
                  · split at h <;> rename_i hsucc
                    · cases h
                      subst chunk'
                      subst addr'
                      have ⟨k, hb₂⟩ := check_succ_sound hsucc
                      rw [hs₁.2, hb₂]
                      exact .ebs_store chunk addr args src mv₁ args' src' s k hs₁.1
                    · contradiction
                  · contradiction
                · contradiction
          | _ => simp [Allocation.pair_instr_block, hp₁] at h
  | Icall sg ros args res s =>
      generalize hp₁ : Allocation.extract_moves_ext [] b = parsed₁
      obtain ⟨mv₁, b₁⟩ := parsed₁
      have hs₁ := extract_moves_ext_sound hp₁
      cases b₁ with
      | nil => simp [Allocation.pair_instr_block, hp₁] at h
      | cons instr b₂ =>
          cases instr with
          | Lcall sg' ros' =>
              generalize hp₂ : Allocation.extract_moves_ext [] b₂ = parsed₂
              obtain ⟨mv₂, b₃⟩ := parsed₂
              have hs₂ := extract_moves_ext_sound hp₂
              simp only [Allocation.pair_instr_block, hp₁, hp₂] at h
              split at h <;> rename_i hsg
              · split at h <;> rename_i hsucc
                · cases h
                  subst sg'
                  have ⟨k, hb₃⟩ := check_succ_sound hsucc
                  rw [hs₁.2, hs₂.2, hb₃]
                  exact .ebs_call sg ros args res mv₁ ros' mv₂ s k hs₁.1 hs₂.1
                · contradiction
              · contradiction
          | _ => simp [Allocation.pair_instr_block, hp₁] at h
  | Itailcall sg ros args =>
      generalize hp : Allocation.extract_moves_ext [] b = parsed
      obtain ⟨mv, b₁⟩ := parsed
      have hs := extract_moves_ext_sound hp
      cases b₁ with
      | nil => simp [Allocation.pair_instr_block, hp] at h
      | cons instr k =>
          cases instr with
          | Ltailcall sg' ros' =>
              simp only [Allocation.pair_instr_block, hp] at h
              split at h <;> rename_i hsg
              · cases h
                subst sg'
                rw [hs.2]
                exact .ebs_tailcall sg ros args mv ros' k hs.1
              · contradiction
          | _ => simp [Allocation.pair_instr_block, hp] at h
  | Ibuiltin ef args res s =>
      generalize hp₁ : Allocation.extract_moves [] b = parsed₁
      obtain ⟨mv₁, b₁⟩ := parsed₁
      have hs₁ := extract_moves_sound hp₁
      cases b₁ with
      | nil => simp [Allocation.pair_instr_block, hp₁] at h
      | cons instr b₂ =>
          cases instr with
          | Lbuiltin ef' args' res' =>
              generalize hp₂ : Allocation.extract_moves [] b₂ = parsed₂
              obtain ⟨mv₂, b₃⟩ := parsed₂
              have hs₂ := extract_moves_sound hp₂
              simp only [Allocation.pair_instr_block, hp₁, hp₂] at h
              split at h <;> rename_i hef
              · split at h <;> rename_i hsucc
                · cases h
                  subst ef'
                  have ⟨k, hb₃⟩ := check_succ_sound hsucc
                  rw [hs₁.2, hs₂.2, hb₃]
                  exact .ebs_builtin ef args res mv₁ args' res' mv₂ s k
                    hs₁.1 hs₂.1
                · contradiction
              · contradiction
          | _ => simp [Allocation.pair_instr_block, hp₁] at h
  | Icond cond args s₁ s₂ =>
      generalize hp : Allocation.extract_moves [] b = parsed
      obtain ⟨mv, b₁⟩ := parsed
      have hs := extract_moves_sound hp
      cases b₁ with
      | nil => simp [Allocation.pair_instr_block, hp] at h
      | cons instr k =>
          cases instr with
          | Lcond cond' args' s₁' s₂' =>
              simp only [Allocation.pair_instr_block, hp] at h
              split at h <;> rename_i hcond
              · split at h <;> rename_i heq₁
                · split at h <;> rename_i heq₂
                  · cases h
                    subst cond'
                    subst s₁'
                    subst s₂'
                    rw [hs.2]
                    exact .ebs_cond cond args mv args' s₁ s₂ k hs.1
                  · contradiction
                · contradiction
              · contradiction
          | _ => simp [Allocation.pair_instr_block, hp] at h
  | Ijumptable arg tbl =>
      generalize hp : Allocation.extract_moves [] b = parsed
      obtain ⟨mv, b₁⟩ := parsed
      have hs := extract_moves_sound hp
      cases b₁ with
      | nil => simp [Allocation.pair_instr_block, hp] at h
      | cons instr k =>
          cases instr with
          | Ljumptable arg' tbl' =>
              simp only [Allocation.pair_instr_block, hp] at h
              split at h <;> rename_i htbl
              · cases h
                subst tbl'
                rw [hs.2]
                exact .ebs_jumptable arg mv arg' tbl k hs.1
              · contradiction
          | _ => simp [Allocation.pair_instr_block, hp] at h
  | Ireturn arg =>
      generalize hp : Allocation.extract_moves_ext [] b = parsed
      obtain ⟨mv, b₁⟩ := parsed
      have hs := extract_moves_ext_sound hp
      cases b₁ with
      | nil => simp [Allocation.pair_instr_block, hp] at h
      | cons instr k =>
          cases instr with
          | Lreturn =>
              simp only [Allocation.pair_instr_block, hp] at h
              cases h
              rw [hs.2]
              exact .ebs_return arg mv k hs.1
          | _ => simp [Allocation.pair_instr_block, hp] at h

/-- Every successful entry of `pair_codes` relates the two source blocks. -/
theorem matching_instr_block {f₁ : RTL.Function} {f₂ : LTL.Function}
    {pc : RTL.node} {shape : Allocation.block_shape} {i : RTL.Instruction}
    (hpair : PTree.get pc (Allocation.pair_codes f₁ f₂) = some shape)
    (hcode : PTree.get pc f₁.fn_code = some i) :
    ∃ b, PTree.get pc f₂.fn_code = some b ∧ expand_block_shape shape i b := by
  unfold Allocation.pair_codes at hpair
  rw [PTree.gcombine _ (by rfl)] at hpair
  simp only [hcode] at hpair
  cases ht : PTree.get pc f₂.fn_code with
  | none => simp [ht] at hpair
  | some b =>
      refine ⟨b, rfl, ?_⟩
      simp only [ht] at hpair
      exact pair_instr_block_sound hpair

/-! ## Properties of register/location equations -/

def sel_val (k : Allocation.equation_kind) (v : Val) : Val :=
  match k with
  | .Full => v
  | .Low => Val.loword v
  | .High => Val.hiword v

/-- Every tracked equation is semantically satisfied by the two environments. -/
def satisf (rs : RTL.regset) (ls : LTL.locset) (e : Allocation.eqs) : Prop :=
  ∀ q, Allocation.EqSet.In q e.eqs1 →
    Val.lessdef (sel_val q.ekind (Regmap.get q.ereg rs)) (ls q.eloc)

theorem empty_eqs_satisf (rs : RTL.regset) (ls : LTL.locset) :
    satisf rs ls Allocation.empty_eqs := by
  intro q hq
  exact (Allocation.EqSet.empty_1 q hq).elim

theorem satisf_incr {rs : RTL.regset} {ls : LTL.locset}
    {e₁ e₂ : Allocation.eqs} (hs : satisf rs ls e₂)
    (hsub : Allocation.EqSet.Subset e₁.eqs1 e₂.eqs1) : satisf rs ls e₁ := by
  intro q hq
  exact hs q (hsub hq)

theorem satisf_undef_reg {rs : RTL.regset} {ls : LTL.locset}
    {e : Allocation.eqs} {r : reg} (hs : satisf rs ls e) :
    satisf (Regmap.set r .Vundef rs) ls e := by
  intro q hq
  rw [Regmap.gsspec]
  split <;> rename_i heq
  · cases heq
    cases q.ekind <;> exact .lessdef_undef _
  · exact hs q hq

theorem add_equation_lessdef {rs : RTL.regset} {ls : LTL.locset}
    {q : Allocation.equation} {e : Allocation.eqs}
    (hs : satisf rs ls (Allocation.add_equation q e)) :
    Val.lessdef (sel_val q.ekind (Regmap.get q.ereg rs)) (ls q.eloc) := by
  apply hs q
  exact Allocation.EqSet.add_1 rfl

theorem add_equation_satisf {rs : RTL.regset} {ls : LTL.locset}
    {q : Allocation.equation} {e : Allocation.eqs}
    (hs : satisf rs ls (Allocation.add_equation q e)) : satisf rs ls e := by
  intro q' hq'
  exact hs q' (Allocation.EqSet.add_2 hq')

theorem add_equations_satisf {rs : RTL.regset} {ls : LTL.locset}
    {rl : List reg} {ml : List mreg} {e e' : Allocation.eqs}
    (hadd : Allocation.add_equations rl ml e = some e')
    (hs : satisf rs ls e') : satisf rs ls e := by
  induction rl generalizing ml e e' with
  | nil =>
      cases ml <;> simp [Allocation.add_equations] at hadd
      cases hadd
      exact hs
  | cons r rl ih =>
      cases ml with
      | nil => simp [Allocation.add_equations] at hadd
      | cons m ml =>
          simp only [Allocation.add_equations] at hadd
          exact add_equation_satisf (ih hadd hs)

theorem add_equations_lessdef {rs : RTL.regset} {ls : LTL.locset}
    {rl : List reg} {ml : List mreg} {e e' : Allocation.eqs}
    (hadd : Allocation.add_equations rl ml e = some e')
    (hs : satisf rs ls e') :
    Val.lessdef_list (rl.map (fun r => Regmap.get r rs)) (LTL.reglist ls ml) := by
  induction rl generalizing ml e e' with
  | nil =>
      cases ml <;> simp [Allocation.add_equations] at hadd
      exact .lessdef_list_nil
  | cons r rl ih =>
      cases ml with
      | nil => simp [Allocation.add_equations] at hadd
      | cons m ml =>
          simp only [Allocation.add_equations] at hadd
          simp only [LTL.reglist, List.map_cons]
          exact .lessdef_list_cons
            (add_equation_lessdef
              (add_equations_satisf hadd hs :
                satisf rs ls (Allocation.add_equation
                  (Allocation.Eq .Full r (.R m)) e)))
            (ih hadd hs)

theorem add_equations_args_satisf {rs : RTL.regset} {ls : LTL.locset}
    {rl : List reg} {tyl : List Typ} {ll : List (Rpair loc)}
    {e e' : Allocation.eqs}
    (hadd : Allocation.add_equations_args rl tyl ll e = some e')
    (hs : satisf rs ls e') : satisf rs ls e := by
  induction rl generalizing tyl ll e e' with
  | nil =>
      cases tyl <;> cases ll <;> simp [Allocation.add_equations_args] at hadd
      cases hadd
      exact hs
  | cons r rl ih =>
      cases tyl with
      | nil => simp [Allocation.add_equations_args] at hadd
      | cons ty tyl =>
          cases ll with
          | nil => simp [Allocation.add_equations_args] at hadd
          | cons p ll =>
              cases p with
              | One l =>
                  simp only [Allocation.add_equations_args] at hadd
                  exact add_equation_satisf (ih hadd hs)
              | Twolong lhi llo =>
                  cases ty <;> simp [Allocation.add_equations_args] at hadd
                  case Tlong =>
                    rcases hadd with ⟨_hptr, hadd⟩
                    exact add_equation_satisf (add_equation_satisf (ih hadd hs))

theorem val_longofwords_eq_1 (v : Val) (hty : Val.has_type v .Tlong)
    (hptr : Archi.ptr64 = false) :
    Val.longofwords (Val.hiword v) (Val.loword v) = v := by
  cases v <;> simp [Val.has_type] at hty ⊢
  case Vundef => rfl
  case Vlong n => exact Val.longofwords_recompose n
  case Vptr => simp [hptr] at hty

theorem val_longofwords_eq_2 (v : Val) (hty : Val.has_type v .Tlong)
    (hsplit : Archi.splitlong = true) :
    Val.longofwords (Val.hiword v) (Val.loword v) = v := by
  exact val_longofwords_eq_1 v hty (Archi.splitlong_ptr32 hsplit)

theorem add_equations_args_lessdef {rs : RTL.regset} {ls : LTL.locset}
    {rl : List reg} {tyl : List Typ} {ll : List (Rpair loc)}
    {e e' : Allocation.eqs}
    (hadd : Allocation.add_equations_args rl tyl ll e = some e')
    (hs : satisf rs ls e')
    (htypes : Val.has_type_list (rl.map (fun r => Regmap.get r rs)) tyl) :
    Val.lessdef_list (rl.map (fun r => Regmap.get r rs))
      (ll.map (fun p => Locmap.getpair p ls)) := by
  induction rl generalizing tyl ll e e' with
  | nil =>
      cases tyl <;> cases ll <;> simp [Allocation.add_equations_args] at hadd
      exact .lessdef_list_nil
  | cons r rl ih =>
      cases tyl with
      | nil => simp [Val.has_type_list] at htypes
      | cons ty tyl =>
          cases ll with
          | nil => simp [Allocation.add_equations_args] at hadd
          | cons p ll =>
              rcases htypes with ⟨hty, htypes⟩
              cases p with
              | One l =>
                  simp only [Allocation.add_equations_args] at hadd
                  simp only [List.map_cons, Locmap.getpair]
                  have hsadd : satisf rs ls
                      (Allocation.add_equation (Allocation.Eq .Full r l) e) :=
                    add_equations_args_satisf hadd hs
                  exact .lessdef_list_cons (add_equation_lessdef hsadd)
                    (ih hadd hs htypes)
              | Twolong lhi llo =>
                  cases ty <;> simp [Allocation.add_equations_args] at hadd
                  case Tlong =>
                    rcases hadd with ⟨hptr, hadd⟩
                    simp only [List.map_cons, Locmap.getpair]
                    have hsadd : satisf rs ls
                        (Allocation.add_equation (Allocation.Eq .Low r llo)
                          (Allocation.add_equation (Allocation.Eq .High r lhi) e)) :=
                      add_equations_args_satisf hadd hs
                    have hhi : Val.lessdef
                        (Val.hiword (Regmap.get r rs)) (ls lhi) :=
                      add_equation_lessdef (add_equation_satisf hsadd)
                    have hlo : Val.lessdef
                        (Val.loword (Regmap.get r rs)) (ls llo) :=
                      add_equation_lessdef hsadd
                    rw [← val_longofwords_eq_1 (Regmap.get r rs) hty hptr]
                    exact .lessdef_list_cons
                      (Val.longofwords_lessdef _ _ _ _ hhi hlo)
                      (ih hadd hs htypes)

theorem add_equation_ros_satisf {rs : RTL.regset} {ls : LTL.locset}
    {ros : Sum reg Ident} {mos : Sum mreg Ident} {e e' : Allocation.eqs}
    (hadd : Allocation.add_equation_ros ros mos e = some e')
    (hs : satisf rs ls e') : satisf rs ls e := by
  cases ros with
  | inl r =>
      cases mos with
      | inl mr =>
          simp only [Allocation.add_equation_ros] at hadd
          cases hadd
          exact add_equation_satisf hs
      | inr _ => simp [Allocation.add_equation_ros] at hadd
  | inr id =>
      cases mos with
      | inl _ => simp [Allocation.add_equation_ros] at hadd
      | inr id' =>
          simp only [Allocation.add_equation_ros] at hadd
          split at hadd <;> rename_i hid
          · cases hadd
            exact hs
          · contradiction

theorem remove_equation_satisf {rs : RTL.regset} {ls : LTL.locset}
    {q : Allocation.equation} {e : Allocation.eqs} (hs : satisf rs ls e) :
    satisf rs ls (Allocation.remove_equation q e) := by
  intro q' hq'
  exact hs q' (Allocation.EqSet.remove_3 hq')

theorem remove_equation_res_satisf {rs : RTL.regset} {ls : LTL.locset}
    {r : reg} {p : Rpair mreg} {e e' : Allocation.eqs}
    (hremove : Allocation.remove_equations_res r p e = some e')
    (hs : satisf rs ls e) : satisf rs ls e' := by
  cases p with
  | One mr =>
      simp only [Allocation.remove_equations_res] at hremove
      cases hremove
      exact remove_equation_satisf hs
  | Twolong mr₁ mr₂ =>
      simp only [Allocation.remove_equations_res] at hremove
      split at hremove <;> rename_i heq
      · contradiction
      · cases hremove
        exact remove_equation_satisf (remove_equation_satisf hs)

theorem select_reg_l_monotone (r : reg) (q₁ q₂ : Allocation.equation)
    (hord : Allocation.OrderedEquation.eq q₁ q₂ ∨
      Allocation.OrderedEquation.lt q₁ q₂)
    (hsel : Allocation.select_reg_l r q₁ = true) :
    Allocation.select_reg_l r q₂ = true := by
  simp only [Allocation.select_reg_l, decide_eq_true_eq] at hsel ⊢
  rcases hord with heq | hlt
  · subst q₂
    exact hsel
  · change Pos.lt q₁.ereg q₂.ereg ∨
        (q₁.ereg = q₂.ereg ∧ _) at hlt
    rcases hlt with hlt | ⟨heq, _⟩
    · exact Pos.le_trans hsel (Pos.lt_le hlt)
    · simpa [heq] using hsel

theorem select_reg_h_monotone (r : reg) (q₁ q₂ : Allocation.equation)
    (hord : Allocation.OrderedEquation.eq q₁ q₂ ∨
      Allocation.OrderedEquation.lt q₂ q₁)
    (hsel : Allocation.select_reg_h r q₁ = true) :
    Allocation.select_reg_h r q₂ = true := by
  simp only [Allocation.select_reg_h, decide_eq_true_eq] at hsel ⊢
  rcases hord with heq | hlt
  · subst q₂
    exact hsel
  · change Pos.lt q₂.ereg q₁.ereg ∨
        (q₂.ereg = q₁.ereg ∧ _) at hlt
    rcases hlt with hlt | ⟨heq, _⟩
    · exact Pos.le_trans (Pos.lt_le hlt) hsel
    · simpa [heq] using hsel

theorem select_reg_charact (r : reg) (q : Allocation.equation) :
    Allocation.select_reg_l r q = true ∧
      Allocation.select_reg_h r q = true ↔ q.ereg = r := by
  simp only [Allocation.select_reg_l, Allocation.select_reg_h,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hle₁, hle₂⟩
    exact Pos.le_antisymm hle₂ hle₁
  · rintro rfl
    exact ⟨Pos.le_refl _, Pos.le_refl _⟩

theorem reg_unconstrained_sound {r : reg} {e : Allocation.eqs}
    {q : Allocation.equation} (hun : Allocation.reg_unconstrained r e = true)
    (hq : Allocation.EqSet.In q e.eqs1) : q.ereg ≠ r := by
  intro heq
  have hsel := (select_reg_charact r q).2 heq
  have hmem : Allocation.EqSet.mem_between
      (Allocation.select_reg_l r) (Allocation.select_reg_h r) e.eqs1 = true := by
    simp only [Allocation.EqSet.mem_between, FSetAVLplus.mem_between,
      List.any_eq_true, Bool.and_eq_true]
    exact ⟨q, FSetAVLplus.in_elements.mpr hq, hsel.1, hsel.2⟩
  unfold Allocation.reg_unconstrained at hun
  rw [hmem] at hun
  contradiction

theorem reg_unconstrained_satisf {r : reg} {e : Allocation.eqs}
    {rs : RTL.regset} {ls : LTL.locset} {v : Val}
    (hun : Allocation.reg_unconstrained r e = true) (hs : satisf rs ls e) :
    satisf (Regmap.set r v rs) ls e := by
  intro q hq
  rw [Regmap.gso q.ereg r v rs (reg_unconstrained_sound hun hq)]
  exact hs q hq

theorem select_loc_l_monotone (l : loc) (q₁ q₂ : Allocation.equation)
    (hord : Allocation.OrderedEquation'.eq q₁ q₂ ∨
      Allocation.OrderedEquation'.lt q₁ q₂)
    (hsel : Allocation.select_loc_l l q₁ = true) :
    Allocation.select_loc_l l q₂ = true := by
  rcases hord with heq | hlt
  · subst q₂
    exact hsel
  · change OrderedLoc.lt q₁.eloc q₂.eloc ∨
        (q₁.eloc = q₂.eloc ∧ _) at hlt
    rcases hlt with hloc | ⟨hloc, _⟩
    · unfold Allocation.select_loc_l
      cases hc₂ : OrderedLoc.compare q₂.eloc (OrderedLoc.diff_low_bound l) with
      | eq => rfl
      | gt => rfl
      | lt =>
          have h₂low := OrderedLoc.compare_lt hc₂
          have h₁low := OrderedLoc.lt_trans hloc h₂low
          unfold Allocation.select_loc_l at hsel
          cases hc₁ : OrderedLoc.compare q₁.eloc (OrderedLoc.diff_low_bound l) with
          | lt => simp [hc₁] at hsel
          | eq =>
              exact (OrderedLoc.lt_not_eq h₁low (OrderedLoc.compare_eq hc₁)).elim
          | gt =>
              have hback := OrderedLoc.compare_gt hc₁
              exact (OrderedLoc.lt_not_eq (OrderedLoc.lt_trans h₁low hback) rfl).elim
    · unfold Allocation.select_loc_l at hsel ⊢
      rw [← hloc]
      exact hsel

theorem select_loc_h_monotone (l : loc) (q₁ q₂ : Allocation.equation)
    (hord : Allocation.OrderedEquation'.eq q₁ q₂ ∨
      Allocation.OrderedEquation'.lt q₂ q₁)
    (hsel : Allocation.select_loc_h l q₁ = true) :
    Allocation.select_loc_h l q₂ = true := by
  rcases hord with heq | hlt
  · subst q₂
    exact hsel
  · change OrderedLoc.lt q₂.eloc q₁.eloc ∨
        (q₂.eloc = q₁.eloc ∧ _) at hlt
    rcases hlt with hloc | ⟨hloc, _⟩
    · unfold Allocation.select_loc_h
      cases hc₂ : OrderedLoc.compare q₂.eloc (OrderedLoc.diff_high_bound l) with
      | lt => rfl
      | eq => rfl
      | gt =>
          have hhigh₂ := OrderedLoc.compare_gt hc₂
          have hhigh₁ := OrderedLoc.lt_trans hhigh₂ hloc
          unfold Allocation.select_loc_h at hsel
          cases hc₁ : OrderedLoc.compare q₁.eloc (OrderedLoc.diff_high_bound l) with
          | gt => simp [hc₁] at hsel
          | eq =>
              exact (OrderedLoc.lt_not_eq hhigh₁ (OrderedLoc.compare_eq hc₁).symm).elim
          | lt =>
              have hback := OrderedLoc.compare_lt hc₁
              exact (OrderedLoc.lt_not_eq (OrderedLoc.lt_trans hhigh₁ hback) rfl).elim
    · unfold Allocation.select_loc_h at hsel ⊢
      rw [hloc]
      exact hsel

theorem select_loc_charact (l : loc) (q : Allocation.equation) :
    Allocation.select_loc_l l q = false ∨
      Allocation.select_loc_h l q = false ↔ Loc.diff l q.eloc := by
  constructor
  · intro h
    apply OrderedLoc.outside_interval_diff
    rcases h with hlo | hhi
    · left
      unfold Allocation.select_loc_l at hlo
      cases hc : OrderedLoc.compare q.eloc (OrderedLoc.diff_low_bound l) <;>
        simp [hc] at hlo
      exact OrderedLoc.compare_lt hc
    · right
      unfold Allocation.select_loc_h at hhi
      cases hc : OrderedLoc.compare q.eloc (OrderedLoc.diff_high_bound l) <;>
        simp [hc] at hhi
      exact OrderedLoc.compare_gt hc
  · intro hdiff
    rcases OrderedLoc.diff_outside_interval l q.eloc hdiff with hlo | hhi
    · left
      unfold Allocation.select_loc_l
      cases hc : OrderedLoc.compare q.eloc (OrderedLoc.diff_low_bound l) with
      | lt => rfl
      | eq =>
          exact (OrderedLoc.lt_not_eq hlo (OrderedLoc.compare_eq hc)).elim
      | gt =>
          have hback := OrderedLoc.compare_gt hc
          exact (OrderedLoc.lt_not_eq (OrderedLoc.lt_trans hlo hback) rfl).elim
    · right
      unfold Allocation.select_loc_h
      cases hc : OrderedLoc.compare q.eloc (OrderedLoc.diff_high_bound l) with
      | gt => rfl
      | eq =>
          exact (OrderedLoc.lt_not_eq hhi (OrderedLoc.compare_eq hc).symm).elim
      | lt =>
          have hback := OrderedLoc.compare_lt hc
          exact (OrderedLoc.lt_not_eq (OrderedLoc.lt_trans hhi hback) rfl).elim

theorem loc_unconstrained_sound {l : loc} {e : Allocation.eqs}
    {q : Allocation.equation} (hun : Allocation.loc_unconstrained l e = true)
    (hq : Allocation.EqSet.In q e.eqs1) : Loc.diff l q.eloc := by
  by_cases hdiff : Loc.diff l q.eloc
  · exact hdiff
  · exfalso
    have hinside : Allocation.select_loc_l l q = true ∧
        Allocation.select_loc_h l q = true := by
      constructor
      · cases hlo : Allocation.select_loc_l l q with
        | true => rfl
        | false => exact (hdiff ((select_loc_charact l q).1 (Or.inl hlo))).elim
      · cases hhi : Allocation.select_loc_h l q with
        | true => rfl
        | false => exact (hdiff ((select_loc_charact l q).1 (Or.inr hhi))).elim
    have hq₂ : Allocation.EqSet2.In q e.eqs2 := (e.eqs_same q).2 hq
    have hmem : FSetAVLplus.mem_between
        (fun x : Allocation.equation_by_loc => Allocation.select_loc_l l x.val)
        (fun x : Allocation.equation_by_loc => Allocation.select_loc_h l x.val)
        e.eqs2 = true := by
      simp only [FSetAVLplus.mem_between, List.any_eq_true, Bool.and_eq_true]
      exact ⟨Allocation.EqSet2.wrap q, FSetAVLplus.in_elements.mpr hq₂,
        hinside.1, hinside.2⟩
    unfold Allocation.loc_unconstrained at hun
    rw [hmem] at hun
    contradiction

theorem loc_unconstrained_satisf {rs : RTL.regset} {ls : LTL.locset}
    {k : Allocation.equation_kind} {r : reg} {mr : mreg}
    {e : Allocation.eqs} {v : Val}
    (hs : satisf rs ls
      (Allocation.remove_equation (Allocation.Eq k r (.R mr)) e))
    (hun : Allocation.loc_unconstrained (.R mr)
      (Allocation.remove_equation (Allocation.Eq k r (.R mr)) e) = true)
    (hval : Val.lessdef (sel_val k (Regmap.get r rs)) v) :
    satisf rs (Locmap.set (.R mr) v ls) e := by
  intro q hq
  by_cases heq : q = Allocation.Eq k r (.R mr)
  · subst q
    simpa [Allocation.Eq, sel_val] using hval
  · have hq' : Allocation.EqSet.In q
        (Allocation.remove_equation (Allocation.Eq k r (.R mr)) e).eqs1 :=
      Allocation.EqSet.remove_2 (fun h => heq h.symm) hq
    rw [Locmap.gso v ls (loc_unconstrained_sound hun hq')]
    exact hs q hq'

theorem reg_loc_unconstrained_sound {r : reg} {l : loc}
    {e : Allocation.eqs} {q : Allocation.equation}
    (hun : Allocation.reg_loc_unconstrained r l e = true)
    (hq : Allocation.EqSet.In q e.eqs1) :
    q.ereg ≠ r ∧ Loc.diff l q.eloc := by
  simp only [Allocation.reg_loc_unconstrained, Bool.and_eq_true] at hun
  exact ⟨reg_unconstrained_sound hun.1 hq,
    loc_unconstrained_sound hun.2 hq⟩

theorem parallel_assignment_satisf {k : Allocation.equation_kind}
    {r : reg} {mr : mreg} {e : Allocation.eqs} {rs : RTL.regset}
    {ls : LTL.locset} {v v' : Val}
    (hval : Val.lessdef (sel_val k v) v')
    (hun : Allocation.reg_loc_unconstrained r (.R mr)
      (Allocation.remove_equation (Allocation.Eq k r (.R mr)) e) = true)
    (hs : satisf rs ls
      (Allocation.remove_equation (Allocation.Eq k r (.R mr)) e)) :
    satisf (Regmap.set r v rs) (Locmap.set (.R mr) v' ls) e := by
  intro q hq
  by_cases heq : q = Allocation.Eq k r (.R mr)
  · subst q
    simp [Allocation.Eq, Regmap.gss, hval]
  · have hq' : Allocation.EqSet.In q
        (Allocation.remove_equation (Allocation.Eq k r (.R mr)) e).eqs1 :=
      Allocation.EqSet.remove_2 (fun h => heq h.symm) hq
    have hfree := reg_loc_unconstrained_sound hun hq'
    rw [Regmap.gso q.ereg r v rs hfree.1, Locmap.gso v' ls hfree.2]
    exact hs q hq'

theorem parallel_assignment_satisf_2 {rs : RTL.regset} {ls : LTL.locset}
    {res : reg} {res' : Rpair mreg} {e e' : Allocation.eqs} {v v' : Val}
    (hremove : Allocation.remove_equations_res res res' e = some e')
    (hs : satisf rs ls e')
    (hreg : Allocation.reg_unconstrained res e' = true)
    (hlocs : (regs_of_rpair res').map Loc.R |>.all
      (fun l => Allocation.loc_unconstrained l e'))
    (hval : Val.lessdef v v') :
    satisf (Regmap.set res v rs) (Locmap.setpair res' v' ls) e := by
  cases res' with
  | One mr =>
      simp only [Allocation.remove_equations_res] at hremove
      cases hremove
      simp only [regs_of_rpair, List.map_cons, List.map_nil, List.all_cons,
        List.all_nil, Bool.and_true] at hlocs
      apply parallel_assignment_satisf (k := .Full) hval
      · simp only [Allocation.reg_loc_unconstrained, Bool.and_eq_true]
        exact ⟨hreg, hlocs⟩
      · exact hs
  | Twolong mrhi mrlo =>
      simp only [Allocation.remove_equations_res] at hremove
      split at hremove <;> rename_i hdistinct
      · contradiction
      · cases hremove
        simp only [regs_of_rpair, List.map_cons, List.map_nil, List.all_cons,
          List.all_nil, Bool.and_true, Bool.and_eq_true] at hlocs
        intro q hq
        by_cases hlo : q = Allocation.Eq .Low res (.R mrlo)
        · subst q
          simp only [Allocation.Eq, sel_val, Regmap.gss, Locmap.setpair,
            Locmap.gss_reg]
          exact Val.loword_lessdef _ _ hval
        · by_cases hhi : q = Allocation.Eq .High res (.R mrhi)
          · subst q
            simp only [Allocation.Eq, sel_val, Regmap.gss, Locmap.setpair]
            rw [Locmap.gso (Val.loword v') (Locmap.set (.R mrhi) (Val.hiword v') ls)]
            · simp only [Locmap.gss_reg]
              exact Val.hiword_lessdef _ _ hval
            · simpa [Loc.diff] using hdistinct
          · have hq' : Allocation.EqSet.In q
                (Allocation.remove_equation (Allocation.Eq .Low res (.R mrlo))
                  (Allocation.remove_equation (Allocation.Eq .High res (.R mrhi)) e)).eqs1 :=
              Allocation.EqSet.remove_2 (fun h => hlo h.symm)
                (Allocation.EqSet.remove_2 (fun h => hhi h.symm) hq)
            rw [Regmap.gso q.ereg res v rs (reg_unconstrained_sound hreg hq')]
            simp only [Locmap.setpair]
            rw [Locmap.gso (Val.loword v') (Locmap.set (.R mrhi) (Val.hiword v') ls)
                (loc_unconstrained_sound hlocs.2 hq'),
              Locmap.gso (Val.hiword v') ls
                (loc_unconstrained_sound hlocs.1 hq')]
            exact hs q hq'

theorem in_elements_between_1 (r : reg) (s : Allocation.EqSet.t)
    (q : Allocation.equation) :
    Allocation.EqSet.In q
        (Allocation.EqSet.elements_between (Allocation.select_reg_l r)
          (Allocation.select_reg_h r) s) ↔
      Allocation.EqSet.In q s ∧ q.ereg = r := by
  change FSetAVLplus.In q
      (FSetAVLplus.elements_between (Allocation.select_reg_l r)
        (Allocation.select_reg_h r) s) ↔
    FSetAVLplus.In q s ∧ q.ereg = r
  rw [FSetAVLplus.elements_between_iff
    (Allocation.select_reg_l r) (Allocation.select_reg_h r)
    (select_reg_l_monotone r) (select_reg_h_monotone r)]
  rw [select_reg_charact]

private def substRegImage (r : reg) (q : Allocation.equation) :
    Allocation.equation := Allocation.Eq q.ekind r q.eloc

private def substRegStep (r : reg) (q : Allocation.equation)
    (e : Allocation.eqs) : Allocation.eqs :=
  Allocation.add_equation (substRegImage r q) (Allocation.remove_equation q e)

private theorem substRegStep_preserve_image {r₁ r₂ : reg}
    {source x : Allocation.equation} {e : Allocation.eqs}
    (hxreg : x.ereg = r₁)
    (hin : Allocation.EqSet.In (substRegImage r₂ source) e.eqs1) :
    Allocation.EqSet.In (substRegImage r₂ source)
      (substRegStep r₂ x e).eqs1 := by
  unfold substRegStep
  by_cases heq : x = substRegImage r₂ source
  · subst x
    have hr : r₂ = r₁ := by simpa [substRegImage, Allocation.Eq] using hxreg
    apply Allocation.EqSet.add_1
    cases source
    simp [substRegImage, Allocation.Eq, hr]
  · exact Allocation.EqSet.add_2
      (Allocation.EqSet.remove_2 heq hin)

private theorem foldl_substReg_preserve_image (r₁ r₂ : reg)
    (source : Allocation.equation) :
    ∀ (xs : List Allocation.equation) (e : Allocation.eqs),
      (∀ x ∈ xs, x.ereg = r₁) →
      Allocation.EqSet.In (substRegImage r₂ source) e.eqs1 →
      Allocation.EqSet.In (substRegImage r₂ source)
        (xs.foldl (fun acc x => substRegStep r₂ x acc) e).eqs1 := by
  intro xs
  induction xs with
  | nil => intro e _ hin; exact hin
  | cons x xs ih =>
      intro e hall hin
      simp only [List.foldl_cons]
      apply ih (substRegStep r₂ x e)
      · intro y hy
        exact hall y (List.mem_cons_of_mem x hy)
      · exact substRegStep_preserve_image (hall x (by simp)) hin

private theorem foldl_substReg_introduce (r₁ r₂ : reg)
    (source : Allocation.equation) :
    ∀ (xs : List Allocation.equation) (e : Allocation.eqs),
      (∀ x ∈ xs, x.ereg = r₁) → source ∈ xs →
      xs.Nodup →
      Allocation.EqSet.In source e.eqs1 →
      Allocation.EqSet.In (substRegImage r₂ source)
        (xs.foldl (fun acc x => substRegStep r₂ x acc) e).eqs1 := by
  intro xs
  induction xs with
  | nil => intro _ _ hmem; simp at hmem
  | cons x xs ih =>
      intro e hall hmem hnodup hin
      simp only [List.foldl_cons]
      have hnotmem : x ∉ xs := (List.nodup_cons.mp hnodup).1
      have hnodup' : xs.Nodup := (List.nodup_cons.mp hnodup).2
      rcases List.mem_cons.mp hmem with rfl | htail
      · apply foldl_substReg_preserve_image r₁ r₂ source xs
        · intro y hy; exact hall y (List.mem_cons_of_mem source hy)
        · apply Allocation.EqSet.add_1
          rfl
      · apply ih (substRegStep r₂ x e)
        · intro y hy; exact hall y (List.mem_cons_of_mem x hy)
        · exact htail
        · exact hnodup'
        · unfold substRegStep
          exact Allocation.EqSet.add_2
            (Allocation.EqSet.remove_2
              (fun h => by subst x; exact hnotmem htail) hin)

private theorem foldl_substReg_preserve_outside (r₂ : reg)
    (elt : Allocation.EqSet.t) (q : Allocation.equation) :
    ∀ (xs : List Allocation.equation) (e : Allocation.eqs),
      (∀ x ∈ xs, Allocation.EqSet.In x elt) →
      ¬ Allocation.EqSet.In q elt → Allocation.EqSet.In q e.eqs1 →
      Allocation.EqSet.In q
        (xs.foldl (fun acc x => substRegStep r₂ x acc) e).eqs1 := by
  intro xs
  induction xs with
  | nil => intro _ _ _ hin; exact hin
  | cons x xs ih =>
      intro e hall hout hin
      simp only [List.foldl_cons]
      apply ih (substRegStep r₂ x e)
      · intro y hy; exact hall y (List.mem_cons_of_mem x hy)
      · exact hout
      · unfold substRegStep
        exact Allocation.EqSet.add_2
          (Allocation.EqSet.remove_2
            (fun h => hout (h ▸ hall x (by simp))) hin)

theorem in_subst_reg (r₁ r₂ : reg) (q : Allocation.equation)
    (e : Allocation.eqs) (hin : Allocation.EqSet.In q e.eqs1) :
    (q.ereg = r₁ ∧ Allocation.EqSet.In (Allocation.Eq q.ekind r₂ q.eloc)
      (Allocation.subst_reg r₁ r₂ e).eqs1) ∨
    (q.ereg ≠ r₁ ∧ Allocation.EqSet.In q
      (Allocation.subst_reg r₁ r₂ e).eqs1) := by
  let elt := Allocation.EqSet.elements_between (Allocation.select_reg_l r₁)
    (Allocation.select_reg_h r₁) e.eqs1
  have hall : ∀ x ∈ FSetAVLplus.elements elt, x.ereg = r₁ := by
    intro x hx
    exact (in_elements_between_1 r₁ e.eqs1 x).1
      (FSetAVLplus.in_elements.mp hx) |>.2
  unfold Allocation.subst_reg Allocation.EqSet.fold FSetAVLplus.fold
  change _ ∨ _
  by_cases hreg : q.ereg = r₁
  · left
    refine ⟨hreg, ?_⟩
    change Allocation.EqSet.In (substRegImage r₂ q)
      ((FSetAVLplus.elements elt).foldl
        (fun acc x => substRegStep r₂ x acc) e).eqs1
    apply foldl_substReg_introduce r₁ r₂ q _ e hall
    · apply FSetAVLplus.in_elements.mpr
      exact (in_elements_between_1 r₁ e.eqs1 q).2 ⟨hin, hreg⟩
    · exact FSetAVLplus.elements_3w elt
    · exact hin
  · right
    refine ⟨hreg, ?_⟩
    apply foldl_substReg_preserve_outside r₂ elt q _ e
    · intro x hx; exact FSetAVLplus.in_elements.mp hx
    · intro hqelt
      exact hreg ((in_elements_between_1 r₁ e.eqs1 q).1 hqelt).2
    · exact hin

theorem subst_reg_satisf {src dst : reg} {rs : RTL.regset} {ls : LTL.locset}
    {e : Allocation.eqs} (hs : satisf rs ls (Allocation.subst_reg dst src e)) :
    satisf (Regmap.set dst (Regmap.get src rs) rs) ls e := by
  intro q hq
  rcases in_subst_reg dst src q e hq with (⟨hreg, himg⟩ | ⟨hreg, hsame⟩)
  · rw [hreg, Regmap.gss]
    exact hs (Allocation.Eq q.ekind src q.eloc) himg
  · rw [Regmap.gso q.ereg dst (Regmap.get src rs) rs hreg]
    exact hs q hsame

private def substKindImage (r : reg) (k : Allocation.equation_kind)
    (q : Allocation.equation) : Allocation.equation :=
  Allocation.Eq k r q.eloc

private def substKindStep (k₁ : Allocation.equation_kind) (r₂ : reg)
    (k₂ : Allocation.equation_kind) (q : Allocation.equation)
    (e : Allocation.eqs) : Allocation.eqs :=
  if q.ekind = k₁ then
    Allocation.add_equation (substKindImage r₂ k₂ q)
      (Allocation.remove_equation q e)
  else e

private theorem substKindStep_preserve_image {r₁ r₂ : reg}
    {k₁ k₂ : Allocation.equation_kind}
    {source x : Allocation.equation} {e : Allocation.eqs}
    (hxreg : x.ereg = r₁)
    (hin : Allocation.EqSet.In (substKindImage r₂ k₂ source) e.eqs1) :
    Allocation.EqSet.In (substKindImage r₂ k₂ source)
      (substKindStep k₁ r₂ k₂ x e).eqs1 := by
  unfold substKindStep
  split <;> rename_i hkx
  · by_cases heq : x = substKindImage r₂ k₂ source
    · subst x
      have hr : r₂ = r₁ := by
        simpa [substKindImage, Allocation.Eq] using hxreg
      have hk : k₂ = k₁ := by
        simpa [substKindImage, Allocation.Eq] using hkx
      apply Allocation.EqSet.add_1
      cases source
      simp [substKindImage, Allocation.Eq, hr, hk]
    · exact Allocation.EqSet.add_2
        (Allocation.EqSet.remove_2 heq hin)
  · exact hin

private theorem foldl_substKind_preserve_image (r₁ r₂ : reg)
    (k₁ k₂ : Allocation.equation_kind) (source : Allocation.equation) :
    ∀ (xs : List Allocation.equation) (e : Allocation.eqs),
      (∀ x ∈ xs, x.ereg = r₁) →
      Allocation.EqSet.In (substKindImage r₂ k₂ source) e.eqs1 →
      Allocation.EqSet.In (substKindImage r₂ k₂ source)
        (xs.foldl (fun acc x => substKindStep k₁ r₂ k₂ x acc) e).eqs1 := by
  intro xs
  induction xs with
  | nil => intro _ _ hin; exact hin
  | cons x xs ih =>
      intro e hall hin
      simp only [List.foldl_cons]
      apply ih (substKindStep k₁ r₂ k₂ x e)
      · intro y hy; exact hall y (List.mem_cons_of_mem x hy)
      · exact substKindStep_preserve_image (hall x (by simp)) hin

private theorem foldl_substKind_introduce (r₁ r₂ : reg)
    (k₁ k₂ : Allocation.equation_kind) (source : Allocation.equation) :
    ∀ (xs : List Allocation.equation) (e : Allocation.eqs),
      (∀ x ∈ xs, x.ereg = r₁) → source ∈ xs → xs.Nodup →
      source.ekind = k₁ → Allocation.EqSet.In source e.eqs1 →
      Allocation.EqSet.In (substKindImage r₂ k₂ source)
        (xs.foldl (fun acc x => substKindStep k₁ r₂ k₂ x acc) e).eqs1 := by
  intro xs
  induction xs with
  | nil => intro _ _ hmem; simp at hmem
  | cons x xs ih =>
      intro e hall hmem hnodup hkind hin
      simp only [List.foldl_cons]
      have hnotmem := (List.nodup_cons.mp hnodup).1
      have hnodup' := (List.nodup_cons.mp hnodup).2
      rcases List.mem_cons.mp hmem with rfl | htail
      · apply foldl_substKind_preserve_image r₁ r₂ k₁ k₂ source xs
        · intro y hy; exact hall y (List.mem_cons_of_mem source hy)
        · unfold substKindStep
          simp only [hkind, ↓reduceIte]
          exact Allocation.EqSet.add_1 rfl
      · apply ih (substKindStep k₁ r₂ k₂ x e)
        · intro y hy; exact hall y (List.mem_cons_of_mem x hy)
        · exact htail
        · exact hnodup'
        · exact hkind
        · unfold substKindStep
          split <;> rename_i hxkind
          · exact Allocation.EqSet.add_2
              (Allocation.EqSet.remove_2
                (fun h => by subst x; exact hnotmem htail) hin)
          · exact hin

private theorem foldl_substKind_preserve_other (r₂ : reg)
    (k₁ k₂ : Allocation.equation_kind) (elt : Allocation.EqSet.t)
    (q : Allocation.equation) :
    ∀ (xs : List Allocation.equation) (e : Allocation.eqs),
      (∀ x ∈ xs, Allocation.EqSet.In x elt) →
      (¬ Allocation.EqSet.In q elt ∨ q.ekind ≠ k₁) →
      Allocation.EqSet.In q e.eqs1 →
      Allocation.EqSet.In q
        (xs.foldl (fun acc x => substKindStep k₁ r₂ k₂ x acc) e).eqs1 := by
  intro xs
  induction xs with
  | nil => intro _ _ _ hin; exact hin
  | cons x xs ih =>
      intro e hall hother hin
      simp only [List.foldl_cons]
      apply ih (substKindStep k₁ r₂ k₂ x e)
      · intro y hy; exact hall y (List.mem_cons_of_mem x hy)
      · exact hother
      · unfold substKindStep
        split <;> rename_i hxkind
        · apply Allocation.EqSet.add_2
          apply Allocation.EqSet.remove_2
          · intro hxeq
            subst x
            rcases hother with hout | hkneq
            · exact hout (hall q (by simp))
            · exact hkneq hxkind
          · exact hin
        · exact hin

theorem in_subst_reg_kind (r₁ : reg) (k₁ : Allocation.equation_kind)
    (r₂ : reg) (k₂ : Allocation.equation_kind) (q : Allocation.equation)
    (e : Allocation.eqs) (hin : Allocation.EqSet.In q e.eqs1) :
    ((q.ereg, q.ekind) = (r₁, k₁) ∧
      Allocation.EqSet.In (Allocation.Eq k₂ r₂ q.eloc)
        (Allocation.subst_reg_kind r₁ k₁ r₂ k₂ e).eqs1) ∨
    Allocation.EqSet.In q
      (Allocation.subst_reg_kind r₁ k₁ r₂ k₂ e).eqs1 := by
  let elt := Allocation.EqSet.elements_between (Allocation.select_reg_l r₁)
    (Allocation.select_reg_h r₁) e.eqs1
  have hall : ∀ x ∈ FSetAVLplus.elements elt, x.ereg = r₁ := by
    intro x hx
    exact ((in_elements_between_1 r₁ e.eqs1 x).1
      (FSetAVLplus.in_elements.mp hx)).2
  unfold Allocation.subst_reg_kind Allocation.EqSet.fold FSetAVLplus.fold
  change _ ∨ _
  by_cases hreg : q.ereg = r₁
  · by_cases hkind : q.ekind = k₁
    · left
      refine ⟨by simp [hreg, hkind], ?_⟩
      change Allocation.EqSet.In (substKindImage r₂ k₂ q)
        ((FSetAVLplus.elements elt).foldl
          (fun acc x => substKindStep k₁ r₂ k₂ x acc) e).eqs1
      apply foldl_substKind_introduce r₁ r₂ k₁ k₂ q _ e hall
      · apply FSetAVLplus.in_elements.mpr
        exact (in_elements_between_1 r₁ e.eqs1 q).2 ⟨hin, hreg⟩
      · exact FSetAVLplus.elements_3w elt
      · exact hkind
      · exact hin
    · right
      apply foldl_substKind_preserve_other r₂ k₁ k₂ elt q _ e
      · intro x hx; exact FSetAVLplus.in_elements.mp hx
      · exact Or.inr hkind
      · exact hin
  · right
    apply foldl_substKind_preserve_other r₂ k₁ k₂ elt q _ e
    · intro x hx; exact FSetAVLplus.in_elements.mp hx
    · left
      intro hqelt
      exact hreg ((in_elements_between_1 r₁ e.eqs1 q).1 hqelt).2
    · exact hin

private theorem hiword_longofwords_lessdef_left (v₁ v₂ : Val) :
    Val.lessdef (Val.hiword (Val.longofwords v₁ v₂)) v₁ := by
  cases v₁ <;> cases v₂ <;>
    simp [Val.longofwords, Val.hiword, I64.hi_ofwords]
  · exact .lessdef_undef _
  all_goals first | exact .lessdef_refl _ | exact .lessdef_undef _

private theorem loword_longofwords_lessdef_right (v₁ v₂ : Val) :
    Val.lessdef (Val.loword (Val.longofwords v₁ v₂)) v₂ := by
  cases v₁ <;> cases v₂ <;>
    simp [Val.longofwords, Val.loword, I64.lo_ofwords]
  · exact .lessdef_undef _
  all_goals first | exact .lessdef_refl _ | exact .lessdef_undef _

theorem subst_reg_kind_satisf_makelong {src₁ src₂ dst : reg}
    {rs : RTL.regset} {ls : LTL.locset} {e : Allocation.eqs}
    (hun : Allocation.reg_unconstrained dst
      (Allocation.subst_reg_kind dst .Low src₂ .Full
        (Allocation.subst_reg_kind dst .High src₁ .Full e)) = true)
    (hs : satisf rs ls
      (Allocation.subst_reg_kind dst .Low src₂ .Full
        (Allocation.subst_reg_kind dst .High src₁ .Full e))) :
    satisf (Regmap.set dst
      (Val.longofwords (Regmap.get src₁ rs) (Regmap.get src₂ rs)) rs) ls e := by
  intro q hq
  let e₁ := Allocation.subst_reg_kind dst .High src₁ .Full e
  let e₂ := Allocation.subst_reg_kind dst .Low src₂ .Full e₁
  rcases in_subst_reg_kind dst .High src₁ .Full q e hq with
    (⟨hhigh, hqhigh⟩ | hq₁)
  · rcases in_subst_reg_kind dst .Low src₂ .Full
        (Allocation.Eq .Full src₁ q.eloc) e₁ hqhigh with
      (⟨himpossible, _⟩ | hq₂)
    · simp [Allocation.Eq] at himpossible
    · have hvals := hs (Allocation.Eq .Full src₁ q.eloc) hq₂
      rcases Prod.mk.inj hhigh with ⟨hreg, hkind⟩
      rw [hreg, Regmap.gss]
      rw [hkind]
      exact Val.lessdef_trans _ _ _
        (hiword_longofwords_lessdef_left _ _) hvals
  · rcases in_subst_reg_kind dst .Low src₂ .Full q e₁ hq₁ with
      (⟨hlow, hq₂⟩ | hq₂)
    · have hvals := hs (Allocation.Eq .Full src₂ q.eloc) hq₂
      rcases Prod.mk.inj hlow with ⟨hreg, hkind⟩
      rw [hreg, Regmap.gss]
      rw [hkind]
      exact Val.lessdef_trans _ _ _
        (loword_longofwords_lessdef_right _ _) hvals
    · rw [Regmap.gso q.ereg dst _ rs (reg_unconstrained_sound hun hq₂)]
      exact hs q hq₂

theorem subst_reg_kind_satisf_lowlong {src dst : reg} {rs : RTL.regset}
    {ls : LTL.locset} {e : Allocation.eqs}
    (hun : Allocation.reg_unconstrained dst
      (Allocation.subst_reg_kind dst .Full src .Low e) = true)
    (hs : satisf rs ls (Allocation.subst_reg_kind dst .Full src .Low e)) :
    satisf (Regmap.set dst (Val.loword (Regmap.get src rs)) rs) ls e := by
  intro q hq
  rcases in_subst_reg_kind dst .Full src .Low q e hq with
    (⟨hmatch, himg⟩ | hsame)
  · rcases Prod.mk.inj hmatch with ⟨hreg, hkind⟩
    rw [hreg, Regmap.gss, hkind]
    exact hs (Allocation.Eq .Low src q.eloc) himg
  · rw [Regmap.gso q.ereg dst _ rs (reg_unconstrained_sound hun hsame)]
    exact hs q hsame

theorem subst_reg_kind_satisf_highlong {src dst : reg} {rs : RTL.regset}
    {ls : LTL.locset} {e : Allocation.eqs}
    (hun : Allocation.reg_unconstrained dst
      (Allocation.subst_reg_kind dst .Full src .High e) = true)
    (hs : satisf rs ls (Allocation.subst_reg_kind dst .Full src .High e)) :
    satisf (Regmap.set dst (Val.hiword (Regmap.get src rs)) rs) ls e := by
  intro q hq
  rcases in_subst_reg_kind dst .Full src .High q e hq with
    (⟨hmatch, himg⟩ | hsame)
  · rcases Prod.mk.inj hmatch with ⟨hreg, hkind⟩
    rw [hreg, Regmap.gss, hkind]
    exact hs (Allocation.Eq .High src q.eloc) himg
  · rw [Regmap.gso q.ereg dst _ rs (reg_unconstrained_sound hun hsame)]
    exact hs q hsame

private theorem optionFold_none {A B : Type} (pred : A → Bool)
    (step : A → B → B) : ∀ xs : List A,
    xs.foldl (fun oe x => oe.bind fun e =>
      if pred x then some (step x e) else none) none = none := by
  intro xs
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
      simp only [List.foldl_cons, Option.bind_none]
      exact ih

private theorem optionFold_success {A B : Type} (pred : A → Bool)
    (step : A → B → B) :
    ∀ (xs : List A) (init final : B),
      xs.foldl (fun oe x => oe.bind fun e =>
        if pred x then some (step x e) else none) (some init) = some final →
      (∀ x ∈ xs, pred x = true) ∧
      xs.foldl (fun e x => step x e) init = final := by
  intro xs
  induction xs with
  | nil =>
      intro init final h
      simp only [List.foldl_nil] at h
      cases h
      exact ⟨by simp, rfl⟩
  | cons x xs ih =>
      intro init final h
      simp only [List.foldl_cons, Option.bind_some] at h
      cases hp : pred x with
      | false =>
          have hnone := optionFold_none pred step xs
          simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
          rw [hnone] at h
          contradiction
      | true =>
          simp only [hp, ↓reduceIte] at h
          have hr := ih (step x init) final h
          refine ⟨?_, hr.2⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hp
          · exact hr.1 y hy

private def substLocImage (l : loc) (q : Allocation.equation) :
    Allocation.equation := Allocation.Eq q.ekind q.ereg l

private def substLocStep (l : loc) (q : Allocation.equation)
    (e : Allocation.eqs) : Allocation.eqs :=
  Allocation.add_equation (substLocImage l q) (Allocation.remove_equation q e)

private theorem substLocStep_preserve_image {l₁ l₂ : loc}
    {source x : Allocation.equation} {e : Allocation.eqs}
    (hxloc : x.eloc = l₁)
    (hin : Allocation.EqSet.In (substLocImage l₂ source) e.eqs1) :
    Allocation.EqSet.In (substLocImage l₂ source)
      (substLocStep l₂ x e).eqs1 := by
  unfold substLocStep
  by_cases heq : x = substLocImage l₂ source
  · subst x
    have hl : l₂ = l₁ := by
      simpa [substLocImage, Allocation.Eq] using hxloc
    apply Allocation.EqSet.add_1
    cases source
    simp [substLocImage, Allocation.Eq, hl]
  · exact Allocation.EqSet.add_2 (Allocation.EqSet.remove_2 heq hin)

private theorem foldl_substLoc_preserve_image (l₁ l₂ : loc)
    (source : Allocation.equation) :
    ∀ (xs : List Allocation.equation_by_loc) (e : Allocation.eqs),
      (∀ x ∈ xs, x.val.eloc = l₁) →
      Allocation.EqSet.In (substLocImage l₂ source) e.eqs1 →
      Allocation.EqSet.In (substLocImage l₂ source)
        (xs.foldl (fun acc x => substLocStep l₂ x.val acc) e).eqs1 := by
  intro xs
  induction xs with
  | nil => intro _ _ hin; exact hin
  | cons x xs ih =>
      intro e hall hin
      simp only [List.foldl_cons]
      apply ih (substLocStep l₂ x.val e)
      · intro y hy; exact hall y (List.mem_cons_of_mem x hy)
      · exact substLocStep_preserve_image (hall x (by simp)) hin

private theorem foldl_substLoc_introduce (l₁ l₂ : loc)
    (source : Allocation.equation) :
    ∀ (xs : List Allocation.equation_by_loc) (e : Allocation.eqs),
      (∀ x ∈ xs, x.val.eloc = l₁) →
      Allocation.EqSet2.wrap source ∈ xs → xs.Nodup →
      Allocation.EqSet.In source e.eqs1 →
      Allocation.EqSet.In (substLocImage l₂ source)
        (xs.foldl (fun acc x => substLocStep l₂ x.val acc) e).eqs1 := by
  intro xs
  induction xs with
  | nil => intro _ _ hmem; simp at hmem
  | cons x xs ih =>
      intro e hall hmem hnodup hin
      simp only [List.foldl_cons]
      have hnotmem := (List.nodup_cons.mp hnodup).1
      have hnodup' := (List.nodup_cons.mp hnodup).2
      rcases List.mem_cons.mp hmem with heq | htail
      · have hval : x.val = source :=
          congrArg Allocation.equation_by_loc.val heq.symm
        subst x
        apply foldl_substLoc_preserve_image l₁ l₂ source xs
        · intro y hy
          exact hall y (List.mem_cons_of_mem (Allocation.EqSet2.wrap source) hy)
        · exact Allocation.EqSet.add_1 rfl
      · apply ih (substLocStep l₂ x.val e)
        · intro y hy; exact hall y (List.mem_cons_of_mem x hy)
        · exact htail
        · exact hnodup'
        · unfold substLocStep
          exact Allocation.EqSet.add_2
            (Allocation.EqSet.remove_2
              (fun h => by
                have : x = Allocation.EqSet2.wrap source := by
                  cases x
                  simp_all [Allocation.EqSet2.wrap]
                exact hnotmem (this ▸ htail)) hin)

private theorem foldl_substLoc_preserve_outside (l₂ : loc)
    (elt : Allocation.EqSet2.t) (q : Allocation.equation) :
    ∀ (xs : List Allocation.equation_by_loc) (e : Allocation.eqs),
      (∀ x ∈ xs, FSetAVLplus.In x elt) →
      ¬ Allocation.EqSet2.In q elt → Allocation.EqSet.In q e.eqs1 →
      Allocation.EqSet.In q
        (xs.foldl (fun acc x => substLocStep l₂ x.val acc) e).eqs1 := by
  intro xs
  induction xs with
  | nil => intro _ _ _ hin; exact hin
  | cons x xs ih =>
      intro e hall hout hin
      simp only [List.foldl_cons]
      apply ih (substLocStep l₂ x.val e)
      · intro y hy; exact hall y (List.mem_cons_of_mem x hy)
      · exact hout
      · unfold substLocStep
        exact Allocation.EqSet.add_2
          (Allocation.EqSet.remove_2
            (fun h =>
              hout (by
                change FSetAVLplus.In (Allocation.EqSet2.wrap q) elt
                have hx := hall x (by simp)
                cases x
                simp_all [Allocation.EqSet2.wrap])) hin)

theorem in_subst_loc (l₁ l₂ : loc) (q : Allocation.equation)
    (e e' : Allocation.eqs) (hin : Allocation.EqSet.In q e.eqs1)
    (hsubst : Allocation.subst_loc l₁ l₂ e = some e') :
    (q.eloc = l₁ ∧ Allocation.EqSet.In
      (Allocation.Eq q.ekind q.ereg l₂) e'.eqs1) ∨
    (Loc.diff l₁ q.eloc ∧ Allocation.EqSet.In q e'.eqs1) := by
  let elt := Allocation.EqSet2.elements_between (Allocation.select_loc_l l₁)
    (Allocation.select_loc_h l₁) e.eqs2
  let xs := FSetAVLplus.elements elt
  have hfold : xs.foldl (fun oe x => oe.bind fun a =>
      if l₁ = x.val.eloc then some (substLocStep l₂ x.val a) else none)
      (some e) = some e' := by
    simpa [Allocation.subst_loc, Allocation.EqSet2.fold, FSetAVLplus.fold,
      FSetAVLplus.elements,
      elt, xs, substLocStep, substLocImage, Allocation.Eq] using hsubst
  have hsuccess := optionFold_success
    (fun x : Allocation.equation_by_loc => decide (l₁ = x.val.eloc))
    (fun x a => substLocStep l₂ x.val a) xs e e' (by simpa using hfold)
  have hallloc : ∀ x ∈ xs, x.val.eloc = l₁ := by
    intro x hx
    exact (of_decide_eq_true (hsuccess.1 x hx)).symm
  have hallmem : ∀ x ∈ xs, FSetAVLplus.In x elt := by
    intro x hx; exact FSetAVLplus.in_elements.mp hx
  by_cases hqelt : Allocation.EqSet2.In q elt
  · left
    have hloc : q.eloc = l₁ := by
      apply hallloc (Allocation.EqSet2.wrap q)
      exact FSetAVLplus.in_elements.mpr hqelt
    refine ⟨hloc, ?_⟩
    change Allocation.EqSet.In (substLocImage l₂ q) e'.eqs1
    rw [← hsuccess.2]
    apply foldl_substLoc_introduce l₁ l₂ q xs e hallloc
    · exact FSetAVLplus.in_elements.mpr hqelt
    · exact FSetAVLplus.elements_3w elt
    · exact hin
  · right
    refine ⟨?_, ?_⟩
    · apply (select_loc_charact l₁ q).1
      cases hlo : Allocation.select_loc_l l₁ q with
      | false => exact Or.inl rfl
      | true =>
          cases hhi : Allocation.select_loc_h l₁ q with
          | false => exact Or.inr rfl
          | true =>
              exfalso
              apply hqelt
              change FSetAVLplus.In (Allocation.EqSet2.wrap q)
                (FSetAVLplus.elements_between
                  (fun x => Allocation.select_loc_l l₁ x.val)
                  (fun x => Allocation.select_loc_h l₁ x.val) e.eqs2)
              apply (FSetAVLplus.elements_between_iff _ _
                (by
                  intro x y hxy
                  exact select_loc_l_monotone l₁ x.val y.val (by
                    rcases hxy with rfl | hxy
                    · exact Or.inl rfl
                    · exact Or.inr hxy))
                (by
                  intro x y hxy
                  exact select_loc_h_monotone l₁ x.val y.val (by
                    rcases hxy with rfl | hxy
                    · exact Or.inl rfl
                    · exact Or.inr hxy)) _ _).2
              exact ⟨(e.eqs_same q).2 hin, hlo, hhi⟩
    · rw [← hsuccess.2]
      exact foldl_substLoc_preserve_outside l₂ elt q xs e hallmem hqelt hin

theorem loc_type_compat_charact {env : RTLtyping.regenv} {l : loc}
    {e : Allocation.eqs} {q : Allocation.equation}
    (hcompat : Allocation.loc_type_compat env l e = true)
    (hin : Allocation.EqSet.In q e.eqs1) :
    subtype (Allocation.sel_type q.ekind (env q.ereg)) (Loc.type l) = true ∨
      Loc.diff l q.eloc := by
  unfold Allocation.loc_type_compat Allocation.EqSet2.for_all_between at hcompat
  have hall := (FSetAVLplus.for_all_between_iff _ _ _
    (by intro x y hxy; subst y; rfl)
    (by
      intro x y hxy
      exact select_loc_l_monotone l x.val y.val (by
        rcases hxy with rfl | hxy
        · exact Or.inl rfl
        · exact Or.inr hxy))
    (by
      intro x y hxy
      exact select_loc_h_monotone l x.val y.val (by
        rcases hxy with rfl | hxy
        · exact Or.inl rfl
        · exact Or.inr hxy)) e.eqs2).1 hcompat
  cases hlo : Allocation.select_loc_l l q with
  | false => exact Or.inr ((select_loc_charact l q).1 (Or.inl hlo))
  | true =>
      cases hhi : Allocation.select_loc_h l q with
      | false => exact Or.inr ((select_loc_charact l q).1 (Or.inr hhi))
      | true =>
          left
          exact hall (Allocation.EqSet2.wrap q) ((e.eqs_same q).2 hin) hlo hhi

theorem well_typed_move_charact {env : RTLtyping.regenv} {l : loc}
    {e : Allocation.eqs} {k : Allocation.equation_kind} {r : reg}
    {rs : RTL.regset} (hwt : Allocation.well_typed_move env l e = true)
    (hin : Allocation.EqSet.In (Allocation.Eq k r l) e.eqs1)
    (hrs : RTLtyping.wt_regset env rs) :
    match l with
    | .R _ => True
    | .S _ _ ty => Val.has_type (sel_val k (Regmap.get r rs)) ty := by
  cases l with
  | R _ => trivial
  | S sl ofs ty =>
      simp only [Allocation.well_typed_move] at hwt
      rcases loc_type_compat_charact hwt hin with hsub | hdiff
      · apply Val.has_subtype _ _ _ hsub
        cases k <;> simp [sel_val]
        · exact hrs r
        · cases Regmap.get r rs <;> trivial
        · cases Regmap.get r rs <;> trivial
      · exact (Loc.diff_not_eq hdiff rfl).elim

theorem val_lessdef_normalize {v v' : Val} {ty : Typ}
    (hty : Val.has_type v ty) (hld : Val.lessdef v v') :
    Val.lessdef v (Val.load_result (chunk_of_type ty) v') := by
  cases hld with
  | lessdef_refl _ =>
      rw [Val.load_result_same v ty hty]
      exact .lessdef_refl _
  | lessdef_undef _ => exact .lessdef_undef _

theorem subst_loc_satisf {env : RTLtyping.regenv} {src dst : loc}
    {rs : RTL.regset} {ls : LTL.locset} {e e' : Allocation.eqs}
    (hsubst : Allocation.subst_loc dst src e = some e')
    (hwt : Allocation.well_typed_move env dst e = true)
    (hrs : RTLtyping.wt_regset env rs) (hs : satisf rs ls e') :
    satisf rs (Locmap.set dst (ls src) ls) e := by
  intro q hq
  rcases in_subst_loc dst src q e e' hq hsubst with
    (⟨hloc, himg⟩ | ⟨hdiff, hsame⟩)
  · cases q with
    | mk k r l =>
        simp only at hloc
        subst dst
        cases l with
        | R mr =>
            simpa [Allocation.Eq, sel_val] using
              (hs (Allocation.Eq k r src) himg)
        | S sl ofs ty =>
            rw [Locmap.gss]
            exact val_lessdef_normalize
              (well_typed_move_charact hwt hq hrs)
              (hs (Allocation.Eq k r src) himg)
  · rw [Locmap.gso (ls src) ls hdiff]
    exact hs q hsame

private theorem not_mem_loc_interval_diff (l : loc) (e : Allocation.eqs)
    (q : Allocation.equation) (hin : Allocation.EqSet.In q e.eqs1)
    (hout : ¬ Allocation.EqSet2.In q
      (Allocation.EqSet2.elements_between (Allocation.select_loc_l l)
        (Allocation.select_loc_h l) e.eqs2)) : Loc.diff l q.eloc := by
  apply (select_loc_charact l q).1
  cases hlo : Allocation.select_loc_l l q with
  | false => exact Or.inl rfl
  | true =>
      cases hhi : Allocation.select_loc_h l q with
      | false => exact Or.inr rfl
      | true =>
          exfalso
          apply hout
          change FSetAVLplus.In (Allocation.EqSet2.wrap q)
            (FSetAVLplus.elements_between
              (fun x => Allocation.select_loc_l l x.val)
              (fun x => Allocation.select_loc_h l x.val) e.eqs2)
          apply (FSetAVLplus.elements_between_iff _ _
            (by
              intro x y hxy
              exact select_loc_l_monotone l x.val y.val (by
                rcases hxy with rfl | hxy
                · exact Or.inl rfl
                · exact Or.inr hxy))
            (by
              intro x y hxy
              exact select_loc_h_monotone l x.val y.val (by
                rcases hxy with rfl | hxy
                · exact Or.inl rfl
                · exact Or.inr hxy)) _ _).2
          exact ⟨(e.eqs_same q).2 hin, hlo, hhi⟩

private def substLocPartImage (l : loc) (q : Allocation.equation) :
    Allocation.equation := Allocation.Eq .Full q.ereg l

private def substLocPartStep (l : loc) (q : Allocation.equation)
    (e : Allocation.eqs) : Allocation.eqs :=
  Allocation.add_equation (substLocPartImage l q)
    (Allocation.remove_equation q e)

private theorem substLocPartStep_preserve_image {l₁ l₂ : loc}
    {k : Allocation.equation_kind} {source x : Allocation.equation}
    {e : Allocation.eqs} (hxloc : x.eloc = l₁) (hxkind : x.ekind = k)
    (hin : Allocation.EqSet.In (substLocPartImage l₂ source) e.eqs1) :
    Allocation.EqSet.In (substLocPartImage l₂ source)
      (substLocPartStep l₂ x e).eqs1 := by
  unfold substLocPartStep
  by_cases heq : x = substLocPartImage l₂ source
  · subst x
    have hl : l₂ = l₁ := by
      simpa [substLocPartImage, Allocation.Eq] using hxloc
    have hk : Allocation.equation_kind.Full = k := by
      simpa [substLocPartImage, Allocation.Eq] using hxkind
    apply Allocation.EqSet.add_1
    cases source
    simp [substLocPartImage, Allocation.Eq, hl, hk]
  · exact Allocation.EqSet.add_2 (Allocation.EqSet.remove_2 heq hin)

private theorem foldl_substLocPart_preserve_image (l₁ l₂ : loc)
    (k : Allocation.equation_kind) (source : Allocation.equation) :
    ∀ (xs : List Allocation.equation_by_loc) (e : Allocation.eqs),
      (∀ x ∈ xs, x.val.eloc = l₁) → (∀ x ∈ xs, x.val.ekind = k) →
      Allocation.EqSet.In (substLocPartImage l₂ source) e.eqs1 →
      Allocation.EqSet.In (substLocPartImage l₂ source)
        (xs.foldl (fun acc x => substLocPartStep l₂ x.val acc) e).eqs1 := by
  intro xs
  induction xs with
  | nil => intro _ _ _ hin; exact hin
  | cons x xs ih =>
      intro e hloc hkind hin
      simp only [List.foldl_cons]
      apply ih (substLocPartStep l₂ x.val e)
      · intro y hy; exact hloc y (List.mem_cons_of_mem x hy)
      · intro y hy; exact hkind y (List.mem_cons_of_mem x hy)
      · exact substLocPartStep_preserve_image (hloc x (by simp))
          (hkind x (by simp)) hin

private theorem foldl_substLocPart_introduce (l₁ l₂ : loc)
    (k : Allocation.equation_kind) (source : Allocation.equation) :
    ∀ (xs : List Allocation.equation_by_loc) (e : Allocation.eqs),
      (∀ x ∈ xs, x.val.eloc = l₁) → (∀ x ∈ xs, x.val.ekind = k) →
      Allocation.EqSet2.wrap source ∈ xs → xs.Nodup →
      Allocation.EqSet.In source e.eqs1 →
      Allocation.EqSet.In (substLocPartImage l₂ source)
        (xs.foldl (fun acc x => substLocPartStep l₂ x.val acc) e).eqs1 := by
  intro xs
  induction xs with
  | nil => intro _ _ _ hmem; simp at hmem
  | cons x xs ih =>
      intro e hloc hkind hmem hnodup hin
      simp only [List.foldl_cons]
      have hnotmem := (List.nodup_cons.mp hnodup).1
      have hnodup' := (List.nodup_cons.mp hnodup).2
      rcases List.mem_cons.mp hmem with heq | htail
      · have hx : x.val = source := congrArg Allocation.equation_by_loc.val heq.symm
        subst x
        apply foldl_substLocPart_preserve_image l₁ l₂ k source xs
        · intro y hy; exact hloc y (List.mem_cons_of_mem _ hy)
        · intro y hy; exact hkind y (List.mem_cons_of_mem _ hy)
        · exact Allocation.EqSet.add_1 rfl
      · apply ih (substLocPartStep l₂ x.val e)
        · intro y hy; exact hloc y (List.mem_cons_of_mem x hy)
        · intro y hy; exact hkind y (List.mem_cons_of_mem x hy)
        · exact htail
        · exact hnodup'
        · unfold substLocPartStep
          exact Allocation.EqSet.add_2
            (Allocation.EqSet.remove_2
              (fun h => by
                have hx : x = Allocation.EqSet2.wrap source := by
                  cases x
                  simp_all [Allocation.EqSet2.wrap]
                exact hnotmem (hx ▸ htail)) hin)

private theorem foldl_substLocPart_preserve_outside (l₂ : loc)
    (elt : Allocation.EqSet2.t) (q : Allocation.equation) :
    ∀ (xs : List Allocation.equation_by_loc) (e : Allocation.eqs),
      (∀ x ∈ xs, FSetAVLplus.In x elt) →
      ¬ Allocation.EqSet2.In q elt → Allocation.EqSet.In q e.eqs1 →
      Allocation.EqSet.In q
        (xs.foldl (fun acc x => substLocPartStep l₂ x.val acc) e).eqs1 := by
  intro xs
  induction xs with
  | nil => intro _ _ _ hin; exact hin
  | cons x xs ih =>
      intro e hall hout hin
      simp only [List.foldl_cons]
      apply ih (substLocPartStep l₂ x.val e)
      · intro y hy; exact hall y (List.mem_cons_of_mem x hy)
      · exact hout
      · unfold substLocPartStep
        exact Allocation.EqSet.add_2
          (Allocation.EqSet.remove_2
            (fun h => hout (by
              change FSetAVLplus.In (Allocation.EqSet2.wrap q) elt
              have hx := hall x (by simp)
              cases x
              simp_all [Allocation.EqSet2.wrap])) hin)

theorem in_subst_loc_part (l₁ l₂ : loc) (k : Allocation.equation_kind)
    (q : Allocation.equation) (e e' : Allocation.eqs)
    (hin : Allocation.EqSet.In q e.eqs1)
    (hsubst : Allocation.subst_loc_part l₁ l₂ k e = some e') :
    (q.eloc = l₁ ∧ q.ekind = k ∧ Allocation.EqSet.In
      (Allocation.Eq .Full q.ereg l₂) e'.eqs1) ∨
    (Loc.diff l₁ q.eloc ∧ Allocation.EqSet.In q e'.eqs1) := by
  let elt := Allocation.EqSet2.elements_between (Allocation.select_loc_l l₁)
    (Allocation.select_loc_h l₁) e.eqs2
  let xs := FSetAVLplus.elements elt
  have hfold : xs.foldl (fun oe x => oe.bind fun a =>
      if l₁ = x.val.eloc then if x.val.ekind = k then
        some (substLocPartStep l₂ x.val a) else none else none)
      (some e) = some e' := by
    simpa [Allocation.subst_loc_part, Allocation.EqSet2.fold, FSetAVLplus.fold,
      FSetAVLplus.elements, elt, xs, substLocPartStep, substLocPartImage,
      Allocation.Eq] using hsubst
  have hfold' : xs.foldl (fun oe x => oe.bind fun a =>
      if l₁ = x.val.eloc ∧ x.val.ekind = k then
        some (substLocPartStep l₂ x.val a) else none) (some e) = some e' := by
    have hfun : (fun (oe : Option Allocation.eqs)
        (x : Allocation.equation_by_loc) => oe.bind fun a =>
        if l₁ = x.val.eloc ∧ x.val.ekind = k then
          some (substLocPartStep l₂ x.val a) else none) =
        (fun (oe : Option Allocation.eqs) (x : Allocation.equation_by_loc) =>
          oe.bind fun a =>
          if l₁ = x.val.eloc then if x.val.ekind = k then
            some (substLocPartStep l₂ x.val a) else none else none) := by
      funext oe x
      cases oe with
      | none => rfl
      | some a =>
          by_cases hloc : l₁ = x.val.eloc <;>
            by_cases hkind : x.val.ekind = k <;> simp [hloc, hkind]
    rw [hfun]
    exact hfold
  have hsuccess := optionFold_success
    (fun x : Allocation.equation_by_loc =>
      if l₁ = x.val.eloc then decide (x.val.ekind = k) else false)
    (fun x a => substLocPartStep l₂ x.val a) xs e e'
      (by simpa [decide_eq_true_eq] using hfold')
  have hloc : ∀ x ∈ xs, x.val.eloc = l₁ := by
    intro x hx
    have hp := hsuccess.1 x hx
    split at hp <;> rename_i heq
    · exact heq.symm
    · simp at hp
  have hkind : ∀ x ∈ xs, x.val.ekind = k := by
    intro x hx
    have hp := hsuccess.1 x hx
    split at hp <;> rename_i heq
    · simpa only [decide_eq_true_eq] using hp
    · simp at hp
  have hallmem : ∀ x ∈ xs, FSetAVLplus.In x elt := by
    intro x hx; exact FSetAVLplus.in_elements.mp hx
  by_cases hqelt : Allocation.EqSet2.In q elt
  · left
    refine ⟨hloc (Allocation.EqSet2.wrap q)
        (FSetAVLplus.in_elements.mpr hqelt),
      hkind (Allocation.EqSet2.wrap q) (FSetAVLplus.in_elements.mpr hqelt), ?_⟩
    change Allocation.EqSet.In (substLocPartImage l₂ q) e'.eqs1
    rw [← hsuccess.2]
    exact foldl_substLocPart_introduce l₁ l₂ k q xs e hloc hkind
      (FSetAVLplus.in_elements.mpr hqelt) (FSetAVLplus.elements_3w elt) hin
  · right
    refine ⟨not_mem_loc_interval_diff l₁ e q hin hqelt, ?_⟩
    rw [← hsuccess.2]
    exact foldl_substLocPart_preserve_outside l₂ elt q xs e hallmem hqelt hin

theorem subst_loc_part_satisf_lowlong {src dst : mreg} {rs : RTL.regset}
    {ls : LTL.locset} {e e' : Allocation.eqs}
    (hsubst : Allocation.subst_loc_part (.R dst) (.R src) .Low e = some e')
    (hs : satisf rs ls e') :
    satisf rs (Locmap.set (.R dst) (Val.loword (ls (.R src))) ls) e := by
  intro q hq
  rcases in_subst_loc_part (.R dst) (.R src) .Low q e e' hq hsubst with
    (⟨hloc, hkind, himg⟩ | ⟨hdiff, hsame⟩)
  · rw [hloc, hkind, Locmap.gss_reg]
    exact Val.loword_lessdef _ _ (hs (Allocation.Eq .Full q.ereg (.R src)) himg)
  · rw [Locmap.gso _ _ hdiff]
    exact hs q hsame

theorem subst_loc_part_satisf_highlong {src dst : mreg} {rs : RTL.regset}
    {ls : LTL.locset} {e e' : Allocation.eqs}
    (hsubst : Allocation.subst_loc_part (.R dst) (.R src) .High e = some e')
    (hs : satisf rs ls e') :
    satisf rs (Locmap.set (.R dst) (Val.hiword (ls (.R src))) ls) e := by
  intro q hq
  rcases in_subst_loc_part (.R dst) (.R src) .High q e e' hq hsubst with
    (⟨hloc, hkind, himg⟩ | ⟨hdiff, hsame⟩)
  · rw [hloc, hkind, Locmap.gss_reg]
    exact Val.hiword_lessdef _ _ (hs (Allocation.Eq .Full q.ereg (.R src)) himg)
  · rw [Locmap.gso _ _ hdiff]
    exact hs q hsame

private def substLocPairHi (l : loc) (q : Allocation.equation) :
    Allocation.equation := Allocation.Eq .High q.ereg l

private def substLocPairLo (l : loc) (q : Allocation.equation) :
    Allocation.equation := Allocation.Eq .Low q.ereg l

private def substLocPairStep (lhi llo : loc) (q : Allocation.equation)
    (e : Allocation.eqs) : Allocation.eqs :=
  Allocation.add_equation (substLocPairHi lhi q)
    (Allocation.add_equation (substLocPairLo llo q)
      (Allocation.remove_equation q e))

private theorem substLocPairStep_preserve_hi {lhi llo : loc}
    {source x : Allocation.equation} {e : Allocation.eqs}
    (hxkind : x.ekind = .Full)
    (hin : Allocation.EqSet.In (substLocPairHi lhi source) e.eqs1) :
    Allocation.EqSet.In (substLocPairHi lhi source)
      (substLocPairStep lhi llo x e).eqs1 := by
  unfold substLocPairStep
  apply Allocation.EqSet.add_2
  apply Allocation.EqSet.add_2
  apply Allocation.EqSet.remove_2
  · intro heq
    subst x
    simp [substLocPairHi, Allocation.Eq] at hxkind
  · exact hin

private theorem substLocPairStep_preserve_lo {lhi llo : loc}
    {source x : Allocation.equation} {e : Allocation.eqs}
    (hxkind : x.ekind = .Full)
    (hin : Allocation.EqSet.In (substLocPairLo llo source) e.eqs1) :
    Allocation.EqSet.In (substLocPairLo llo source)
      (substLocPairStep lhi llo x e).eqs1 := by
  unfold substLocPairStep
  apply Allocation.EqSet.add_2
  apply Allocation.EqSet.add_2
  apply Allocation.EqSet.remove_2
  · intro heq
    subst x
    simp [substLocPairLo, Allocation.Eq] at hxkind
  · exact hin

private theorem foldl_substLocPair_preserve (lhi llo : loc)
    (source : Allocation.equation) :
    ∀ (xs : List Allocation.equation_by_loc) (e : Allocation.eqs),
      (∀ x ∈ xs, x.val.ekind = .Full) →
      Allocation.EqSet.In (substLocPairHi lhi source) e.eqs1 →
      Allocation.EqSet.In (substLocPairLo llo source) e.eqs1 →
      Allocation.EqSet.In (substLocPairHi lhi source)
          (xs.foldl (fun acc x => substLocPairStep lhi llo x.val acc) e).eqs1 ∧
        Allocation.EqSet.In (substLocPairLo llo source)
          (xs.foldl (fun acc x => substLocPairStep lhi llo x.val acc) e).eqs1 := by
  intro xs
  induction xs with
  | nil => intro _ _ hhi hlo; exact ⟨hhi, hlo⟩
  | cons x xs ih =>
      intro e hkind hhi hlo
      simp only [List.foldl_cons]
      apply ih (substLocPairStep lhi llo x.val e)
      · intro y hy; exact hkind y (List.mem_cons_of_mem x hy)
      · exact substLocPairStep_preserve_hi (hkind x (by simp)) hhi
      · exact substLocPairStep_preserve_lo (hkind x (by simp)) hlo

private theorem foldl_substLocPair_introduce (lhi llo : loc)
    (source : Allocation.equation) :
    ∀ (xs : List Allocation.equation_by_loc) (e : Allocation.eqs),
      (∀ x ∈ xs, x.val.ekind = .Full) →
      Allocation.EqSet2.wrap source ∈ xs → xs.Nodup →
      Allocation.EqSet.In source e.eqs1 →
      Allocation.EqSet.In (substLocPairHi lhi source)
          (xs.foldl (fun acc x => substLocPairStep lhi llo x.val acc) e).eqs1 ∧
        Allocation.EqSet.In (substLocPairLo llo source)
          (xs.foldl (fun acc x => substLocPairStep lhi llo x.val acc) e).eqs1 := by
  intro xs
  induction xs with
  | nil => intro _ _ hmem; simp at hmem
  | cons x xs ih =>
      intro e hkind hmem hnodup hin
      simp only [List.foldl_cons]
      have hnotmem := (List.nodup_cons.mp hnodup).1
      have hnodup' := (List.nodup_cons.mp hnodup).2
      rcases List.mem_cons.mp hmem with heq | htail
      · have hx : x.val = source := congrArg Allocation.equation_by_loc.val heq.symm
        subst x
        apply foldl_substLocPair_preserve lhi llo source xs
        · intro y hy; exact hkind y (List.mem_cons_of_mem _ hy)
        · exact Allocation.EqSet.add_1 rfl
        · exact Allocation.EqSet.add_2 (Allocation.EqSet.add_1 rfl)
      · apply ih (substLocPairStep lhi llo x.val e)
        · intro y hy; exact hkind y (List.mem_cons_of_mem x hy)
        · exact htail
        · exact hnodup'
        · unfold substLocPairStep
          apply Allocation.EqSet.add_2
          apply Allocation.EqSet.add_2
          exact Allocation.EqSet.remove_2
            (fun h => by
              have hx : x = Allocation.EqSet2.wrap source := by
                cases x
                simp_all [Allocation.EqSet2.wrap]
              exact hnotmem (hx ▸ htail)) hin

private theorem foldl_substLocPair_preserve_outside (lhi llo : loc)
    (elt : Allocation.EqSet2.t) (q : Allocation.equation) :
    ∀ (xs : List Allocation.equation_by_loc) (e : Allocation.eqs),
      (∀ x ∈ xs, FSetAVLplus.In x elt) →
      ¬ Allocation.EqSet2.In q elt → Allocation.EqSet.In q e.eqs1 →
      Allocation.EqSet.In q
        (xs.foldl (fun acc x => substLocPairStep lhi llo x.val acc) e).eqs1 := by
  intro xs
  induction xs with
  | nil => intro _ _ _ hin; exact hin
  | cons x xs ih =>
      intro e hall hout hin
      simp only [List.foldl_cons]
      apply ih (substLocPairStep lhi llo x.val e)
      · intro y hy; exact hall y (List.mem_cons_of_mem x hy)
      · exact hout
      · unfold substLocPairStep
        apply Allocation.EqSet.add_2
        apply Allocation.EqSet.add_2
        exact Allocation.EqSet.remove_2
          (fun h => hout (by
            change FSetAVLplus.In (Allocation.EqSet2.wrap q) elt
            have hx := hall x (by simp)
            cases x
            simp_all [Allocation.EqSet2.wrap])) hin

theorem in_subst_loc_pair (l₁ l₂ l₂' : loc) (q : Allocation.equation)
    (e e' : Allocation.eqs) (hin : Allocation.EqSet.In q e.eqs1)
    (hsubst : Allocation.subst_loc_pair l₁ l₂ l₂' e = some e') :
    (q.eloc = l₁ ∧ q.ekind = .Full ∧
      Allocation.EqSet.In (Allocation.Eq .High q.ereg l₂) e'.eqs1 ∧
      Allocation.EqSet.In (Allocation.Eq .Low q.ereg l₂') e'.eqs1) ∨
    (Loc.diff l₁ q.eloc ∧ Allocation.EqSet.In q e'.eqs1) := by
  let elt := Allocation.EqSet2.elements_between (Allocation.select_loc_l l₁)
    (Allocation.select_loc_h l₁) e.eqs2
  let xs := FSetAVLplus.elements elt
  have hfold : xs.foldl (fun oe x => oe.bind fun a =>
      if l₁ = x.val.eloc then if x.val.ekind = .Full then
        some (substLocPairStep l₂ l₂' x.val a) else none else none)
      (some e) = some e' := by
    simpa [Allocation.subst_loc_pair, Allocation.EqSet2.fold, FSetAVLplus.fold,
      FSetAVLplus.elements, elt, xs, substLocPairStep, substLocPairHi,
      substLocPairLo, Allocation.Eq] using hsubst
  have hfold' : xs.foldl (fun oe x => oe.bind fun a =>
      if l₁ = x.val.eloc ∧ x.val.ekind = .Full then
        some (substLocPairStep l₂ l₂' x.val a) else none)
      (some e) = some e' := by
    have hfun : (fun (oe : Option Allocation.eqs)
        (x : Allocation.equation_by_loc) => oe.bind fun a =>
          if l₁ = x.val.eloc ∧ x.val.ekind = .Full then
            some (substLocPairStep l₂ l₂' x.val a) else none) =
        (fun (oe : Option Allocation.eqs) (x : Allocation.equation_by_loc) =>
          oe.bind fun a => if l₁ = x.val.eloc then
            if x.val.ekind = .Full then
              some (substLocPairStep l₂ l₂' x.val a) else none else none) := by
      funext oe x
      cases oe with
      | none => rfl
      | some a =>
          by_cases hloc : l₁ = x.val.eloc <;>
            by_cases hkind : x.val.ekind = .Full <;> simp [hloc, hkind]
    rw [hfun]
    exact hfold
  have hsuccess := optionFold_success
    (fun x : Allocation.equation_by_loc =>
      if l₁ = x.val.eloc then decide (x.val.ekind = .Full) else false)
    (fun x a => substLocPairStep l₂ l₂' x.val a) xs e e'
      (by simpa [decide_eq_true_eq] using hfold')
  have hloc : ∀ x ∈ xs, x.val.eloc = l₁ := by
    intro x hx
    have hp := hsuccess.1 x hx
    split at hp <;> rename_i heq
    · exact heq.symm
    · simp at hp
  have hkind : ∀ x ∈ xs, x.val.ekind = .Full := by
    intro x hx
    have hp := hsuccess.1 x hx
    split at hp <;> rename_i heq
    · simpa only [decide_eq_true_eq] using hp
    · simp at hp
  have hallmem : ∀ x ∈ xs, FSetAVLplus.In x elt := by
    intro x hx; exact FSetAVLplus.in_elements.mp hx
  by_cases hqelt : Allocation.EqSet2.In q elt
  · left
    refine ⟨hloc (Allocation.EqSet2.wrap q) (FSetAVLplus.in_elements.mpr hqelt),
      hkind (Allocation.EqSet2.wrap q) (FSetAVLplus.in_elements.mpr hqelt), ?_⟩
    rw [← hsuccess.2]
    exact foldl_substLocPair_introduce l₂ l₂' q xs e hkind
      (FSetAVLplus.in_elements.mpr hqelt) (FSetAVLplus.elements_3w elt) hin
  · right
    refine ⟨not_mem_loc_interval_diff l₁ e q hin hqelt, ?_⟩
    rw [← hsuccess.2]
    exact foldl_substLocPair_preserve_outside l₂ l₂' elt q xs e hallmem hqelt hin

theorem long_type_compat_charact {env : RTLtyping.regenv} {l : loc}
    {e : Allocation.eqs} {q : Allocation.equation}
    (hcompat : Allocation.long_type_compat env l e = true)
    (hin : Allocation.EqSet.In q e.eqs1) :
    subtype (env q.ereg) .Tlong = true ∨ Loc.diff l q.eloc := by
  unfold Allocation.long_type_compat Allocation.EqSet2.for_all_between at hcompat
  have hall := (FSetAVLplus.for_all_between_iff _ _ _
    (by intro x y hxy; subst y; rfl)
    (by
      intro x y hxy
      exact select_loc_l_monotone l x.val y.val (by
        rcases hxy with rfl | hxy
        · exact Or.inl rfl
        · exact Or.inr hxy))
    (by
      intro x y hxy
      exact select_loc_h_monotone l x.val y.val (by
        rcases hxy with rfl | hxy
        · exact Or.inl rfl
        · exact Or.inr hxy)) e.eqs2).1 hcompat
  cases hlo : Allocation.select_loc_l l q with
  | false => exact Or.inr ((select_loc_charact l q).1 (Or.inl hlo))
  | true =>
      cases hhi : Allocation.select_loc_h l q with
      | false => exact Or.inr ((select_loc_charact l q).1 (Or.inr hhi))
      | true =>
          left
          exact hall (Allocation.EqSet2.wrap q) ((e.eqs_same q).2 hin) hlo hhi

theorem subst_loc_pair_satisf_makelong {env : RTLtyping.regenv}
    {src₁ src₂ dst : mreg} {rs : RTL.regset} {ls : LTL.locset}
    {e e' : Allocation.eqs}
    (hsubst : Allocation.subst_loc_pair (.R dst) (.R src₁) (.R src₂) e = some e')
    (hcompat : Allocation.long_type_compat env (.R dst) e = true)
    (hrs : RTLtyping.wt_regset env rs) (hs : satisf rs ls e')
    (hptr : Archi.ptr64 = false) :
    satisf rs (Locmap.set (.R dst)
      (Val.longofwords (ls (.R src₁)) (ls (.R src₂))) ls) e := by
  intro q hq
  rcases in_subst_loc_pair (.R dst) (.R src₁) (.R src₂) q e e' hq hsubst with
    (⟨hloc, hkind, hhi, hlo⟩ | ⟨hdiff, hsame⟩)
  · have hlong : subtype (env q.ereg) .Tlong = true := by
      rcases long_type_compat_charact hcompat hq with hlong | hdiff
      · exact hlong
      · exact (Loc.diff_not_eq hdiff hloc.symm).elim
    have hty : Val.has_type (Regmap.get q.ereg rs) .Tlong :=
      Val.has_subtype _ _ _ hlong (hrs q.ereg)
    rw [hloc, hkind, Locmap.gss_reg]
    rw [← val_longofwords_eq_1 (Regmap.get q.ereg rs) hty hptr]
    exact Val.longofwords_lessdef _ _ _ _
      (hs (Allocation.Eq .High q.ereg (.R src₁)) hhi)
      (hs (Allocation.Eq .Low q.ereg (.R src₂)) hlo)
  · rw [Locmap.gso _ _ hdiff]
    exact hs q hsame

theorem can_undef_sound {e : Allocation.eqs} {ml : List mreg}
    {q : Allocation.equation} (hcan : Allocation.can_undef ml e = true)
    (hin : Allocation.EqSet.In q e.eqs1) :
    Loc.notin q.eloc (ml.map Loc.R) := by
  induction ml with
  | nil => trivial
  | cons mr ml ih =>
      simp only [Allocation.can_undef, Bool.and_eq_true] at hcan
      simp only [List.map_cons, Loc.notin]
      exact ⟨Loc.diff_sym (loc_unconstrained_sound hcan.1 hin),
        ih hcan.2⟩

theorem undef_regs_outside {ml : List mreg} {ls : LTL.locset} {l : loc}
    (hout : Loc.notin l (ml.map Loc.R)) : LTL.undef_regs ml ls l = ls l := by
  induction ml generalizing ls with
  | nil => rfl
  | cons mr ml ih =>
      simp only [List.map_cons, Loc.notin] at hout
      simp only [LTL.undef_regs]
      rw [Locmap.gso .Vundef (LTL.undef_regs ml ls) (Loc.diff_sym hout.1),
        ih hout.2]

theorem can_undef_satisf {ml : List mreg} {e : Allocation.eqs}
    {rs : RTL.regset} {ls : LTL.locset}
    (hcan : Allocation.can_undef ml e = true) (hs : satisf rs ls e) :
    satisf rs (LTL.undef_regs ml ls) e := by
  intro q hq
  rw [undef_regs_outside (can_undef_sound hcan hq)]
  exact hs q hq

theorem can_undef_except_sound {lx : loc} {e : Allocation.eqs}
    {ml : List mreg} {q : Allocation.equation}
    (hcan : Allocation.can_undef_except lx ml e = true)
    (hin : Allocation.EqSet.In q e.eqs1) (hdiff : Loc.diff q.eloc lx) :
    Loc.notin q.eloc (ml.map Loc.R) := by
  induction ml with
  | nil => trivial
  | cons mr ml ih =>
      simp only [Allocation.can_undef_except, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq] at hcan
      simp only [List.map_cons, Loc.notin]
      refine ⟨?_, ih hcan.2⟩
      rcases hcan.1 with heq | hun
      · subst lx
        exact hdiff
      · exact Loc.diff_sym (loc_unconstrained_sound hun hin)

theorem subst_loc_undef_satisf {env : RTLtyping.regenv} {src dst : loc}
    {rs : RTL.regset} {ls : LTL.locset} {ml : List mreg}
    {e e' : Allocation.eqs}
    (hsubst : Allocation.subst_loc dst src e = some e')
    (hwt : Allocation.well_typed_move env dst e = true)
    (hcan : Allocation.can_undef_except dst ml e = true)
    (hrs : RTLtyping.wt_regset env rs) (hs : satisf rs ls e') :
    satisf rs (Locmap.set dst (ls src) (LTL.undef_regs ml ls)) e := by
  intro q hq
  rcases in_subst_loc dst src q e e' hq hsubst with
    (⟨hloc, himg⟩ | ⟨hdiff, hsame⟩)
  · cases q with
    | mk k r l =>
        simp only at hloc
        subst dst
        cases l with
        | R mr =>
            simpa [Allocation.Eq, sel_val] using
              (hs (Allocation.Eq k r src) himg)
        | S sl ofs ty =>
            rw [Locmap.gss]
            exact val_lessdef_normalize
              (well_typed_move_charact hwt hq hrs)
              (hs (Allocation.Eq k r src) himg)
  · rw [Locmap.gso _ _ hdiff]
    rw [undef_regs_outside]
    · exact hs q hsame
    · exact can_undef_except_sound hcan hq (Loc.diff_sym hdiff)

theorem transfer_use_def_satisf {args : List reg} {res : reg}
    {args' : List mreg} {res' : mreg} {und : List mreg}
    {e e' : Allocation.eqs} {rs : RTL.regset} {ls : LTL.locset}
    (htransfer : Allocation.transfer_use_def args res args' res' und e = some e')
    (hs : satisf rs ls e') :
    Val.lessdef_list (args.map (fun r => Regmap.get r rs)) (LTL.reglist ls args') ∧
      ∀ v v', Val.lessdef v v' →
        satisf (Regmap.set res v rs)
          (Locmap.set (.R res') v' (LTL.undef_regs und ls)) e := by
  unfold Allocation.transfer_use_def at htransfer
  let e₁ := Allocation.remove_equation (Allocation.Eq .Full res (.R res')) e
  dsimp only at htransfer
  split at htransfer <;> rename_i hun
  · split at htransfer <;> rename_i hcan
    · refine ⟨add_equations_lessdef htransfer hs, ?_⟩
      intro v v' hval
      apply parallel_assignment_satisf (k := .Full) hval hun
      exact can_undef_satisf hcan (add_equations_satisf htransfer hs)
    · contradiction
  · contradiction

theorem add_equations_res_lessdef {r : reg} {ty : Typ} {p : Rpair mreg}
    {e e' : Allocation.eqs} {rs : RTL.regset} {ls : LTL.locset}
    (hadd : Allocation.add_equations_res r ty p e = some e')
    (hs : satisf rs ls e') (hty : Val.has_type (Regmap.get r rs) ty) :
    Val.lessdef (Regmap.get r rs) (Locmap.getpair (map_rpair Loc.R p) ls) := by
  cases p with
  | One mr =>
      simp only [Allocation.add_equations_res] at hadd
      cases hadd
      exact add_equation_lessdef hs
  | Twolong mrhi mrlo =>
      cases ty <;> simp [Allocation.add_equations_res] at hadd
      case Tlong =>
        rcases hadd with ⟨hptr, rfl⟩
        simp only [map_rpair, Locmap.getpair]
        rw [← val_longofwords_eq_1 (Regmap.get r rs) hty hptr]
        exact Val.longofwords_lessdef _ _ _ _
          (add_equation_lessdef (add_equation_satisf hs))
          (add_equation_lessdef hs)

theorem return_regs_agree_callee_save (caller callee : LTL.locset) :
    agree_callee_save caller (LTL.return_regs caller callee) := by
  intro l hsave
  cases l with
  | R r =>
      simp only [callee_save_loc] at hsave
      simp [LTL.return_regs, hsave]
  | S sl ofs ty =>
      cases sl <;> simp [callee_save_loc, LTL.return_regs] at hsave ⊢

theorem no_caller_saves_sound {e : Allocation.eqs} {q : Allocation.equation}
    (hno : Allocation.no_caller_saves e = true)
    (hin : Allocation.EqSet.In q e.eqs1) : callee_save_loc q.eloc := by
  unfold Allocation.no_caller_saves Allocation.EqSet.for_all at hno
  have hpred := FSetAVLplus.for_all_2
    (p := fun q : Allocation.equation =>
      match q.eloc with
      | .R r => is_callee_save r
      | .S .Outgoing _ _ => false
      | .S _ _ _ => true)
    (by intro x y h; subst y; rfl) hno q hin
  cases q with
  | mk k r l =>
      cases l with
      | R mr => simpa [callee_save_loc] using hpred
      | S sl ofs ty => cases sl <;> simp [callee_save_loc] at hpred ⊢

theorem val_hiword_longofwords (v₁ v₂ : Val) :
    Val.lessdef (Val.hiword (Val.longofwords v₁ v₂)) v₁ :=
  hiword_longofwords_lessdef_left v₁ v₂

theorem val_loword_longofwords (v₁ v₂ : Val) :
    Val.lessdef (Val.loword (Val.longofwords v₁ v₂)) v₂ :=
  loword_longofwords_lessdef_right v₁ v₂

theorem function_return_satisf {rs : RTL.regset}
    {ls_before ls_after : LTL.locset} {res : reg} {res' : Rpair mreg}
    {sg : Signature} {e e' : Allocation.eqs} {v : Val}
    (_hres : res' = loc_result sg)
    (hremove : Allocation.remove_equations_res res res' e = some e')
    (hs : satisf rs ls_before e')
    (hfree : ((regs_of_rpair res').map Loc.R).all
      (fun l => Allocation.reg_loc_unconstrained res l e') = true)
    (hno : Allocation.no_caller_saves e' = true)
    (hval : Val.lessdef v (Locmap.getpair (map_rpair Loc.R res') ls_after))
    (hagree : agree_callee_save ls_before ls_after) :
    satisf (Regmap.set res v rs) ls_after e := by
  cases res' with
  | One mr =>
      simp only [Allocation.remove_equations_res] at hremove
      cases hremove
      simp only [regs_of_rpair, List.map_cons, List.map_nil, List.all_cons,
        List.all_nil, Bool.and_true] at hfree
      simp only [map_rpair, Locmap.getpair] at hval
      intro q hq
      by_cases heq : q = Allocation.Eq .Full res (.R mr)
      · subst q
        simpa [Allocation.Eq, sel_val, Regmap.gss] using hval
      · have hq' : Allocation.EqSet.In q
            (Allocation.remove_equation (Allocation.Eq .Full res (.R mr)) e).eqs1 :=
          Allocation.EqSet.remove_2 (fun h => heq h.symm) hq
        have hrl := reg_loc_unconstrained_sound hfree hq'
        rw [Regmap.gso q.ereg res v rs hrl.1]
        rw [← hagree q.eloc (no_caller_saves_sound hno hq')]
        exact hs q hq'
  | Twolong mrhi mrlo =>
      simp only [Allocation.remove_equations_res] at hremove
      split at hremove <;> rename_i hdistinct
      · contradiction
      · cases hremove
        simp only [regs_of_rpair, List.map_cons, List.map_nil, List.all_cons,
          List.all_nil, Bool.and_true, Bool.and_eq_true] at hfree
        simp only [map_rpair, Locmap.getpair] at hval
        intro q hq
        by_cases hlo : q = Allocation.Eq .Low res (.R mrlo)
        · subst q
          simp only [Allocation.Eq, sel_val, Regmap.gss]
          exact Val.lessdef_trans _ _ _ (Val.loword_lessdef _ _ hval)
            (val_loword_longofwords (ls_after (.R mrhi)) (ls_after (.R mrlo)))
        · by_cases hhi : q = Allocation.Eq .High res (.R mrhi)
          · subst q
            simp only [Allocation.Eq, sel_val, Regmap.gss]
            exact Val.lessdef_trans _ _ _ (Val.hiword_lessdef _ _ hval)
              (val_hiword_longofwords (ls_after (.R mrhi)) (ls_after (.R mrlo)))
          · have hq' : Allocation.EqSet.In q
                (Allocation.remove_equation (Allocation.Eq .Low res (.R mrlo))
                  (Allocation.remove_equation (Allocation.Eq .High res (.R mrhi)) e)).eqs1 :=
              Allocation.EqSet.remove_2 (fun h => hlo h.symm)
                (Allocation.EqSet.remove_2 (fun h => hhi h.symm) hq)
            have hrl := reg_loc_unconstrained_sound hfree.1 hq'
            rw [Regmap.gso q.ereg res v rs hrl.1]
            rw [← hagree q.eloc (no_caller_saves_sound hno hq')]
            exact hs q hq'

theorem compat_left_sound {r : reg} {l : loc} {e : Allocation.eqs}
    {q : Allocation.equation} (hcompat : Allocation.compat_left r l e = true)
    (hin : Allocation.EqSet.In q e.eqs1) (hreg : q.ereg = r) :
    q.ekind = .Full ∧ q.eloc = l := by
  unfold Allocation.compat_left Allocation.EqSet.for_all_between at hcompat
  have hall := (FSetAVLplus.for_all_between_iff _ _ _
    (by intro x y h; subst y; rfl)
    (select_reg_l_monotone r) (select_reg_h_monotone r) e.eqs1).1 hcompat
  have hsel := (select_reg_charact r q).2 hreg
  have hp := hall q hin hsel.1 hsel.2
  cases hk : q.ekind <;> simp [hk] at hp
  case Full =>
    exact ⟨rfl, hp.symm⟩

theorem compat_left2_sound {r : reg} {l₁ l₂ : loc} {e : Allocation.eqs}
    {q : Allocation.equation} (hcompat : Allocation.compat_left2 r l₁ l₂ e = true)
    (hin : Allocation.EqSet.In q e.eqs1) (hreg : q.ereg = r) :
    (q.ekind = .High ∧ q.eloc = l₁) ∨
      (q.ekind = .Low ∧ q.eloc = l₂) := by
  unfold Allocation.compat_left2 Allocation.EqSet.for_all_between at hcompat
  have hall := (FSetAVLplus.for_all_between_iff _ _ _
    (by intro x y h; subst y; rfl)
    (select_reg_l_monotone r) (select_reg_h_monotone r) e.eqs1).1 hcompat
  have hsel := (select_reg_charact r q).2 hreg
  have hp := hall q hin hsel.1 hsel.2
  cases hk : q.ekind <;> simp [hk] at hp
  · exact Or.inr ⟨rfl, hp.symm⟩
  · exact Or.inl ⟨rfl, hp.symm⟩

theorem compat_entry_satisf {rl : List reg} {ll : List (Rpair loc)}
    {e : Allocation.eqs} (hcompat : Allocation.compat_entry rl ll e = true) :
    ∀ (vl : List Val) (ls : LTL.locset),
      Val.lessdef_list vl (ll.map (fun p => Locmap.getpair p ls)) →
      satisf (RTL.init_regs vl rl) ls e := by
  induction rl generalizing ll with
  | nil =>
      cases ll with
      | cons p ll => simp [Allocation.compat_entry] at hcompat
      | nil =>
          intro vl ls hld q hq
          simp only [RTL.init_regs, Regmap.gi]
          cases q.ekind <;> exact .lessdef_undef _
  | cons r rl ih =>
      cases ll with
      | nil => simp [Allocation.compat_entry] at hcompat
      | cons p ll =>
          cases p with
          | One l =>
              simp only [Allocation.compat_entry, Bool.and_eq_true] at hcompat
              intro vl ls hld
              cases vl with
              | nil => cases hld
              | cons v vl =>
                  cases hld with
                  | lessdef_list_cons hhead htail =>
                      intro q hq
                      simp only [RTL.init_regs]
                      rw [Regmap.gsspec]
                      split <;> rename_i heq
                      · have hshape := compat_left_sound hcompat.1 hq heq
                        rw [hshape.1, hshape.2]
                        exact hhead
                      · exact ih hcompat.2 vl ls htail q hq

          | Twolong lhi llo =>
              simp only [Allocation.compat_entry, Bool.and_eq_true] at hcompat
              intro vl ls hld
              cases vl with
              | nil => cases hld
              | cons v vl =>
                  cases hld with
                  | lessdef_list_cons hhead htail =>
                      intro q hq
                      simp only [RTL.init_regs]
                      rw [Regmap.gsspec]
                      split <;> rename_i heq
                      · rcases compat_left2_sound hcompat.1 hq heq with
                          ⟨hkind, hloc⟩ | ⟨hkind, hloc⟩
                        · rw [hkind, hloc]
                          exact Val.lessdef_trans _ _ _
                            (Val.hiword_lessdef _ _ hhead)
                            (val_hiword_longofwords (ls lhi) (ls llo))
                        · rw [hkind, hloc]
                          exact Val.lessdef_trans _ _ _
                            (Val.loword_lessdef _ _ hhead)
                            (val_loword_longofwords (ls lhi) (ls llo))
                      · exact ih hcompat.2 vl ls htail q hq

theorem call_regs_param_values (sg : Signature) (ls : LTL.locset) :
    (loc_parameters sg).map (fun p => Locmap.getpair p (LTL.call_regs ls)) =
      (loc_arguments sg).map (fun p => Locmap.getpair p ls) := by
  unfold loc_parameters
  rw [List.map_map]
  apply List.map_congr_left
  intro p hp
  have hloc : ∀ l, loc_argument_acceptable l →
      LTL.call_regs ls (parameter_of_argument l) = ls l := by
    intro l hacc
    cases l with
    | R r => rfl
    | S sl ofs ty =>
        cases sl <;> simp [loc_argument_acceptable] at hacc
        rfl
  have hacc := loc_arguments_acceptable sg p hp
  cases p with
  | One l => simpa [map_rpair, Locmap.getpair] using hloc l hacc
  | Twolong l₁ l₂ =>
      change Val.longofwords
        (LTL.call_regs ls (parameter_of_argument l₁))
        (LTL.call_regs ls (parameter_of_argument l₂)) =
        Val.longofwords (ls l₁) (ls l₂)
      rw [hloc l₁ hacc.1, hloc l₂ hacc.2]

theorem return_regs_arg_values (sg : Signature) (ls₁ ls₂ : LTL.locset)
    (htail : tailcall_is_possible sg = true) :
    (loc_arguments sg).map (fun p => Locmap.getpair p (LTL.return_regs ls₁ ls₂)) =
      (loc_arguments sg).map (fun p => Locmap.getpair p ls₂) := by
  have hpossible := tailcall_is_possible_correct sg htail
  apply List.map_congr_left
  intro p hp
  apply Locmap.getpair_exten
  intro l hl
  have hflat : l ∈ regs_of_rpairs (loc_arguments sg) :=
    in_regs_of_rpairs hl hp
  have hreg := hpossible l hflat
  have hacc := loc_arguments_acceptable_2 sg l hflat
  cases l with
  | S sl ofs ty => contradiction
  | R r =>
      simp only [loc_argument_acceptable] at hacc
      simp [LTL.return_regs, hacc]

theorem find_function_tailcall (tge : LTL.genv) (ros : Sum mreg Ident)
    (ls₁ ls₂ : LTL.locset)
    (hcompat : Allocation.ros_compatible_tailcall ros = true) :
    LTL.find_function tge ros (LTL.return_regs ls₁ ls₂) =
      LTL.find_function tge ros ls₂ := by
  cases ros with
  | inr id => rfl
  | inl r =>
      simp only [Allocation.ros_compatible_tailcall] at hcompat
      have hsave : is_callee_save r = false := by
        cases hs : is_callee_save r <;> simp [hs] at hcompat ⊢
      simp [LTL.find_function, LTL.return_regs, hsave]

theorem loadv_int64_split {m : Mem} {a v : Val}
    (hload : Mem.loadv .Mint64 m a = some v)
    (hsplit : Archi.splitlong = true) :
    ∃ v₁ v₂,
      Mem.loadv .Mint32 m a = some (if Archi.big_endian then v₁ else v₂) ∧
      Mem.loadv .Mint32 m (Val.add a (.Vint (I32.repr 4))) =
        some (if Archi.big_endian then v₂ else v₁) ∧
      Val.lessdef (Val.hiword v) v₁ ∧ Val.lessdef (Val.loword v) v₂ := by
  obtain ⟨v₁, v₂, hload₁, hload₂, hval⟩ :=
    Mem.loadv_int64_split m a v hload (Archi.splitlong_ptr32 hsplit)
  refine ⟨v₁, v₂, hload₁, hload₂, ?_, ?_⟩
  · exact Val.lessdef_trans _ _ _ (Val.hiword_lessdef _ _ hval)
      (val_hiword_longofwords v₁ v₂)
  · exact Val.lessdef_trans _ _ _ (Val.loword_lessdef _ _ hval)
      (val_loword_longofwords v₁ v₂)

theorem add_equations_builtin_arg_satisf {env : RTLtyping.regenv}
    {rs : RTL.regset} {ls : LTL.locset} {arg : BuiltinArg reg}
    {arg' : BuiltinArg loc} {e e' : Allocation.eqs}
    (hadd : Allocation.add_equations_builtin_arg env arg arg' e = some e')
    (hs : satisf rs ls e') : satisf rs ls e := by
  induction arg generalizing arg' e e' <;> cases arg' <;>
    try simp_all [Allocation.add_equations_builtin_arg]
  case BA.BA =>
    subst e'
    exact add_equation_satisf hs
  case BA.BA_splitlong hi lo =>
    cases hi <;> cases lo <;>
      try simp_all [Allocation.add_equations_builtin_arg]
    case BA.BA =>
      rcases hadd with ⟨_, _, rfl⟩
      exact add_equation_satisf (add_equation_satisf hs)
  case BA_splitlong.BA_splitlong hi lo ih₁ ih₂ hi' lo' =>
    cases h₁ : Allocation.add_equations_builtin_arg env hi hi' e with
    | none => simp [h₁] at hadd
    | some e₁ =>
        simp only [h₁, Option.bind_some] at hadd
        exact ih₁ h₁ (ih₂ hadd hs)
  case BA_addptr.BA_addptr a₁ a₂ ih₁ ih₂ a₁' a₂' =>
    cases h₁ : Allocation.add_equations_builtin_arg env a₁ a₁' e with
    | none => simp [h₁] at hadd
    | some e₁ =>
        simp only [h₁, Option.bind_some] at hadd
        exact ih₁ h₁ (ih₂ hadd hs)

theorem add_equations_builtin_arg_lessdef {env : RTLtyping.regenv}
    {ge : Senv.T} {sp : Val} {rs : RTL.regset} {ls : LTL.locset}
    {m : Mem} {arg : BuiltinArg reg} {v : Val}
    (heval : EvalBuiltinArg ge (fun r => Regmap.get r rs) sp m arg v) :
    ∀ {e e' : Allocation.eqs} {arg' : BuiltinArg loc},
      Allocation.add_equations_builtin_arg env arg arg' e = some e' →
      satisf rs ls e' → RTLtyping.wt_regset env rs →
      ∃ v', EvalBuiltinArg ge ls sp m arg' v' ∧ Val.lessdef v v' := by
  induction heval with
  | eval_BA r =>
      intro e e' arg' hadd hs hwt
      cases arg' with
      | BA l =>
          simp only [Allocation.add_equations_builtin_arg] at hadd
          cases hadd
          exact ⟨ls l, .eval_BA l, add_equation_lessdef hs⟩
      | BA_splitlong hi lo =>
          cases hi <;> cases lo <;> simp [Allocation.add_equations_builtin_arg] at hadd
          case BA.BA lhi llo =>
            rcases hadd with ⟨hty, hsplit, rfl⟩
            have hsatHi := add_equation_lessdef (add_equation_satisf hs)
            have hsatLo := add_equation_lessdef hs
            refine ⟨Val.longofwords (ls lhi) (ls llo),
              .eval_BA_splitlong (.BA lhi) (.BA llo) (ls lhi) (ls llo)
                (.eval_BA lhi) (.eval_BA llo), ?_⟩
            rw [← val_longofwords_eq_2 (Regmap.get r rs) (by rw [← hty]; exact hwt r)
              hsplit]
            exact Val.longofwords_lessdef _ _ _ _ hsatHi hsatLo
      | _ => simp [Allocation.add_equations_builtin_arg] at hadd

  | eval_BA_int n =>
      intro e e' arg' hadd hs hwt
      cases arg' <;> simp [Allocation.add_equations_builtin_arg] at hadd
      case BA_int n' =>
        rcases hadd with ⟨rfl, rfl⟩
        exact ⟨.Vint n, .eval_BA_int n, .lessdef_refl _⟩
  | eval_BA_long n =>
      intro e e' arg' hadd hs hwt
      cases arg' <;> simp [Allocation.add_equations_builtin_arg] at hadd
      case BA_long n' =>
        rcases hadd with ⟨rfl, rfl⟩
        exact ⟨.Vlong n, .eval_BA_long n, .lessdef_refl _⟩
  | eval_BA_float n =>
      intro e e' arg' hadd hs hwt
      cases arg' <;> simp [Allocation.add_equations_builtin_arg] at hadd
      case BA_float n' =>
        rcases hadd with ⟨rfl, rfl⟩
        exact ⟨.Vfloat n, .eval_BA_float n, .lessdef_refl _⟩
  | eval_BA_single n =>
      intro e e' arg' hadd hs hwt
      cases arg' <;> simp [Allocation.add_equations_builtin_arg] at hadd
      case BA_single n' =>
        rcases hadd with ⟨rfl, rfl⟩
        exact ⟨.Vsingle n, .eval_BA_single n, .lessdef_refl _⟩
  | eval_BA_loadstack chunk ofs v hload =>
      intro e e' arg' hadd hs hwt
      cases arg' <;> simp [Allocation.add_equations_builtin_arg] at hadd
      case BA_loadstack chunk' ofs' =>
        rcases hadd with ⟨rfl, rfl, rfl⟩
        exact ⟨v, .eval_BA_loadstack chunk ofs v hload, .lessdef_refl _⟩
  | eval_BA_addrstack ofs =>
      intro e e' arg' hadd hs hwt
      cases arg' <;> simp [Allocation.add_equations_builtin_arg] at hadd
      case BA_addrstack ofs' =>
        rcases hadd with ⟨rfl, rfl⟩
        exact ⟨Val.offset_ptr sp ofs, .eval_BA_addrstack ofs, .lessdef_refl _⟩
  | eval_BA_loadglobal chunk id ofs v hload =>
      intro e e' arg' hadd hs hwt
      cases arg' <;> simp [Allocation.add_equations_builtin_arg] at hadd
      case BA_loadglobal chunk' id' ofs' =>
        rcases hadd with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨v, .eval_BA_loadglobal chunk id ofs v hload, .lessdef_refl _⟩
  | eval_BA_addrglobal id ofs =>
      intro e e' arg' hadd hs hwt
      cases arg' <;> simp [Allocation.add_equations_builtin_arg] at hadd
      case BA_addrglobal id' ofs' =>
        rcases hadd with ⟨rfl, rfl, rfl⟩
        exact ⟨Senv.symbol_address ge id ofs, .eval_BA_addrglobal id ofs,
          .lessdef_refl _⟩
  | eval_BA_splitlong hi lo vhi vlo hhi hlo ihhi ihlo =>
      intro e e' arg' hadd hs hwt
      cases arg' with
      | BA_splitlong hi' lo' =>
          simp only [Allocation.add_equations_builtin_arg] at hadd
          cases h₁ : Allocation.add_equations_builtin_arg env hi hi' e with
          | none => simp [h₁] at hadd
          | some e₁ =>
              simp only [h₁] at hadd
              obtain ⟨vhi', hevalhi, hldhi⟩ :=
                ihhi h₁ (add_equations_builtin_arg_satisf hadd hs) hwt
              obtain ⟨vlo', hevallo, hldlo⟩ := ihlo hadd hs hwt
              exact ⟨Val.longofwords vhi' vlo',
                .eval_BA_splitlong hi' lo' vhi' vlo' hevalhi hevallo,
                Val.longofwords_lessdef _ _ _ _ hldhi hldlo⟩
      | _ => simp [Allocation.add_equations_builtin_arg] at hadd
  | eval_BA_addptr a₁ a₂ v₁ v₂ h₁ h₂ ih₁ ih₂ =>
      intro e e' arg' hadd hs hwt
      cases arg' with
      | BA_addptr a₁' a₂' =>
          simp only [Allocation.add_equations_builtin_arg] at hadd
          cases ha : Allocation.add_equations_builtin_arg env a₁ a₁' e with
          | none => simp [ha] at hadd
          | some e₁ =>
              simp only [ha] at hadd
              obtain ⟨v₁', heval₁, hld₁⟩ :=
                ih₁ ha (add_equations_builtin_arg_satisf hadd hs) hwt
              obtain ⟨v₂', heval₂, hld₂⟩ := ih₂ hadd hs hwt
              refine ⟨if Archi.ptr64 then Val.addl v₁' v₂' else Val.add v₁' v₂',
                .eval_BA_addptr a₁' a₂' v₁' v₂' heval₁ heval₂, ?_⟩
              cases Archi.ptr64
              · exact Val.add_lessdef _ _ _ _ hld₁ hld₂
              · exact Val.addl_lessdef _ _ _ _ hld₁ hld₂
      | _ => simp [Allocation.add_equations_builtin_arg] at hadd

theorem add_equations_builtin_args_satisf {env : RTLtyping.regenv}
    {rs : RTL.regset} {ls : LTL.locset} {args : List (BuiltinArg reg)}
    {args' : List (BuiltinArg loc)} {e e' : Allocation.eqs}
    (hadd : Allocation.add_equations_builtin_args env args args' e = some e')
    (hs : satisf rs ls e') : satisf rs ls e := by
  induction args generalizing args' e e' with
  | nil =>
      cases args' <;> simp [Allocation.add_equations_builtin_args] at hadd
      cases hadd
      exact hs
  | cons arg args ih =>
      cases args' with
      | nil => simp [Allocation.add_equations_builtin_args] at hadd
      | cons arg' args' =>
          simp only [Allocation.add_equations_builtin_args] at hadd
          cases h₁ : Allocation.add_equations_builtin_arg env arg arg' e with
          | none => simp [h₁] at hadd
          | some e₁ =>
              simp only [h₁] at hadd
              exact add_equations_builtin_arg_satisf h₁ (ih hadd hs)

theorem add_equations_builtin_args_lessdef {env : RTLtyping.regenv}
    {ge : Senv.T} {sp : Val} {rs : RTL.regset} {ls : LTL.locset}
    {m tm : Mem} {args : List (BuiltinArg reg)} {vl : List Val}
    (heval : EvalBuiltinArgs ge (fun r => Regmap.get r rs) sp m args vl) :
    ∀ {args' : List (BuiltinArg loc)} {e e' : Allocation.eqs},
      Allocation.add_equations_builtin_args env args args' e = some e' →
      satisf rs ls e' → RTLtyping.wt_regset env rs → Mem.extends m tm →
      ∃ vl', EvalBuiltinArgs ge ls sp tm args' vl' ∧ Val.lessdef_list vl vl' := by
  induction heval with
  | nil =>
      intro args' e e' hadd hs hwt hext
      cases args' <;> simp [Allocation.add_equations_builtin_args] at hadd
      exact ⟨[], .nil, .lessdef_list_nil⟩
  | @cons arg v args vals harg hargs ih =>
      intro args' e e' hadd hs hwt hext
      cases args' with
      | nil => simp [Allocation.add_equations_builtin_args] at hadd
      | cons arg' args' =>
          simp only [Allocation.add_equations_builtin_args] at hadd
          cases h₁ : Allocation.add_equations_builtin_arg env arg arg' e with
          | none => simp [h₁] at hadd
          | some e₁ =>
              simp only [h₁] at hadd
              obtain ⟨vl', hevalTail, hldTail⟩ := ih hadd hs hwt hext
              obtain ⟨v', hevalHead, hldHead⟩ :=
                add_equations_builtin_arg_lessdef harg h₁
                  (add_equations_builtin_args_satisf hadd hs) hwt
              obtain ⟨v'', hevalHead', hldHead'⟩ :=
                eval_builtin_arg_lessdef (fun _ => Val.lessdef.lessdef_refl _)
                  hext hevalHead
              exact ⟨v'' :: vl', .cons hevalHead' hevalTail,
                .lessdef_list_cons (Val.lessdef_trans _ _ _ hldHead hldHead') hldTail⟩

theorem add_equations_debug_args_satisf {env : RTLtyping.regenv}
    {rs : RTL.regset} {ls : LTL.locset} {args : List (BuiltinArg reg)}
    {args' : List (BuiltinArg loc)} {e e' : Allocation.eqs}
    (hadd : Allocation.add_equations_debug_args env args args' e = some e')
    (hs : satisf rs ls e') : satisf rs ls e := by
  induction args generalizing args' e e' with
  | nil =>
      cases args' <;> simp [Allocation.add_equations_debug_args] at hadd
      cases hadd
      exact hs
  | cons arg args ih =>
      cases args' with
      | nil =>
          simp only [Allocation.add_equations_debug_args] at hadd
          cases hadd
          exact hs
      | cons arg' args' =>
          simp only [Allocation.add_equations_debug_args] at hadd
          cases h₁ : Allocation.add_equations_builtin_arg env arg arg' e with
          | none =>
              simp only [h₁] at hadd
              exact ih hadd hs
          | some e₁ =>
              simp only [h₁] at hadd
              exact add_equations_builtin_arg_satisf h₁ (ih hadd hs)

theorem add_equations_debug_args_eval {env : RTLtyping.regenv}
    {ge : Senv.T} {sp : Val} {rs : RTL.regset} {ls : LTL.locset}
    {m tm : Mem} {args : List (BuiltinArg reg)} {vl : List Val}
    (heval : EvalBuiltinArgs ge (fun r => Regmap.get r rs) sp m args vl) :
    ∀ {args' : List (BuiltinArg loc)} {e e' : Allocation.eqs},
      Allocation.add_equations_debug_args env args args' e = some e' →
      satisf rs ls e' → RTLtyping.wt_regset env rs → Mem.extends m tm →
      ∃ vl', EvalBuiltinArgs ge ls sp tm args' vl' := by
  induction heval with
  | nil =>
      intro args' e e' hadd hs hwt hext
      cases args' with
      | nil => exact ⟨[], .nil⟩
      | cons _ _ => simp [Allocation.add_equations_debug_args] at hadd
  | @cons arg v args vals harg hargs ih =>
      intro args' e e' hadd hs hwt hext
      cases args' with
      | nil => exact ⟨[], .nil⟩
      | cons arg' args' =>
          simp only [Allocation.add_equations_debug_args] at hadd
          cases h₁ : Allocation.add_equations_builtin_arg env arg arg' e with
          | none =>
              simp only [h₁] at hadd
              exact ih hadd hs hwt hext
          | some e₁ =>
              simp only [h₁] at hadd
              obtain ⟨vl', hevalTail⟩ := ih hadd hs hwt hext
              obtain ⟨v', hevalHead, _⟩ :=
                add_equations_builtin_arg_lessdef harg h₁
                  (add_equations_debug_args_satisf hadd hs) hwt
              obtain ⟨v'', hevalHead', _⟩ :=
                eval_builtin_arg_lessdef (fun _ => Val.lessdef.lessdef_refl _)
                  hext hevalHead
              exact ⟨v'' :: vl', .cons hevalHead' hevalTail⟩

theorem add_equations_builtin_eval [ExternalCalls]
    {ef : ExternalFunction} {env : RTLtyping.regenv}
    {args : List (BuiltinArg reg)} {args' : List (BuiltinArg loc)}
    {e₁ e₂ : Allocation.eqs} {m₁ m₁' : Mem}
    {rs : RTL.regset} {ls : LTL.locset} {ge : Senv.T} {sp : Val}
    {vargs : List Val} {t : Trace} {vres : Val} {m₂ : Mem}
    (hwt : RTLtyping.wt_regset env rs)
    (hadd : (match ef with
      | .EF_debug _ _ _ => Allocation.add_equations_debug_args env args args' e₁
      | _ => Allocation.add_equations_builtin_args env args args' e₁) = some e₂)
    (hext : Mem.extends m₁ m₁') (hs : satisf rs ls e₂)
    (heval : EvalBuiltinArgs ge (fun r => Regmap.get r rs) sp m₁ args vargs)
    (hcall : external_call ef ge vargs m₁ t vres m₂) :
    satisf rs ls e₁ ∧
      ∃ vargs' vres' m₂',
        EvalBuiltinArgs ge ls sp m₁' args' vargs' ∧
        external_call ef ge vargs' m₁' t vres' m₂' ∧
        Val.lessdef vres vres' ∧ Mem.extends m₂ m₂' := by
  have hdefault
      (hargs : Allocation.add_equations_builtin_args env args args' e₁ = some e₂) :
      satisf rs ls e₁ ∧
        ∃ vargs' vres' m₂',
          EvalBuiltinArgs ge ls sp m₁' args' vargs' ∧
          external_call ef ge vargs' m₁' t vres' m₂' ∧
          Val.lessdef vres vres' ∧ Mem.extends m₂ m₂' := by
    refine ⟨add_equations_builtin_args_satisf hargs hs, ?_⟩
    obtain ⟨vargs', heval', hldargs⟩ :=
      add_equations_builtin_args_lessdef heval hargs hs hwt hext
    obtain ⟨vres', m₂', hcall', hldres, hext', _⟩ :=
      external_call_mem_extends ef ge vargs m₁ t vres m₂ m₁' vargs'
        hcall hext hldargs
    exact ⟨vargs', vres', m₂', heval', hcall', hldres, hext'⟩
  cases ef <;> try exact hdefault hadd
  case EF_debug kind text targs =>
    refine ⟨add_equations_debug_args_satisf hadd hs, ?_⟩
    obtain ⟨vargs', heval'⟩ :=
      add_equations_debug_args_eval heval hadd hs hwt hext
    change ExtcallDebugSem ge vargs m₁ t vres m₂ at hcall
    cases hcall
    exact ⟨vargs', .Vundef, m₁', heval', .intro vargs' m₁',
      .lessdef_refl _, hext⟩

theorem parallel_set_builtin_res_satisf {env : RTLtyping.regenv}
    {res : BuiltinRes reg} {res' : BuiltinRes mreg}
    {e₀ e₁ : Allocation.eqs} {rs : RTL.regset} {ls : LTL.locset}
    {v v' : Val}
    (hremove : Allocation.remove_equations_builtin_res env res res' e₀ = some e₁)
    (hregs : (params_of_builtin_res res).all
      (fun r => Allocation.reg_unconstrained r e₁) = true)
    (hlocs : (params_of_builtin_res res').all
      (fun mr => Allocation.loc_unconstrained (.R mr) e₁) = true)
    (hs : satisf rs ls e₁) (hld : Val.lessdef v v') :
    satisf (regmap_setres res v rs) (Locmap.setres res' v' ls) e₀ := by
  cases res with
  | BR r =>
      cases res' with
      | BR mr =>
          simp only [Allocation.remove_equations_builtin_res] at hremove
          cases hremove
          simp only [params_of_builtin_res, List.all_cons, List.all_nil,
            Bool.and_true] at hregs hlocs
          simpa [regmap_setres, Locmap.setres] using
            (parallel_assignment_satisf (k := .Full) hld
              (by
                simp only [Allocation.reg_loc_unconstrained, Bool.and_eq_true]
                exact ⟨hregs, hlocs⟩)
              hs)
      | BR_none =>
          simp [Allocation.remove_equations_builtin_res] at hremove
      | BR_splitlong hi lo =>
          cases hi with
          | BR rhi =>
              cases lo with
              | BR rlo =>
                  simp only [Allocation.remove_equations_builtin_res] at hremove
                  by_cases hty : env r = .Tlong
                  · rw [if_pos hty] at hremove
                    by_cases heq : rhi = rlo
                    · rw [if_pos heq] at hremove
                      contradiction
                    · rw [if_neg heq] at hremove
                      cases hremove
                      simp only [params_of_builtin_res, List.all_cons,
                        List.all_nil, Bool.and_true] at hregs
                      simp [params_of_builtin_res, Bool.and_eq_true] at hlocs
                      have hremove' : Allocation.remove_equations_res r
                          (.Twolong rhi rlo) e₀ = some
                            (Allocation.remove_equation ⟨.Low, r, .R rlo⟩
                              (Allocation.remove_equation
                                ⟨.High, r, .R rhi⟩ e₀)) := by
                        simp only [Allocation.remove_equations_res]
                        rw [if_neg (fun h => heq h.symm)]
                      have hlocs' : ((regs_of_rpair (.Twolong rhi rlo)).map Loc.R).all
                          (fun l => Allocation.loc_unconstrained l
                            (Allocation.remove_equation ⟨.Low, r, .R rlo⟩
                              (Allocation.remove_equation ⟨.High, r, .R rhi⟩ e₀))) =
                          true := by
                        simpa [regs_of_rpair, Bool.and_eq_true] using hlocs
                      simpa [regmap_setres, Locmap.setres, Locmap.setpair] using
                        (parallel_assignment_satisf_2 hremove' hs hregs hlocs' hld)
                  · rw [if_neg hty] at hremove
                    contradiction
              | BR_none =>
                  simp [Allocation.remove_equations_builtin_res] at hremove
              | BR_splitlong _ _ =>
                  simp [Allocation.remove_equations_builtin_res] at hremove
          | BR_none =>
              simp [Allocation.remove_equations_builtin_res] at hremove
          | BR_splitlong _ _ =>
              simp [Allocation.remove_equations_builtin_res] at hremove
  | BR_none =>
      cases res' with
      | BR _ => simp [Allocation.remove_equations_builtin_res] at hremove
      | BR_none =>
          simp only [Allocation.remove_equations_builtin_res] at hremove
          cases hremove
          exact hs
      | BR_splitlong _ _ =>
          simp [Allocation.remove_equations_builtin_res] at hremove
  | BR_splitlong _ _ =>
      cases res' <;> simp [Allocation.remove_equations_builtin_res] at hremove

/-! ## Properties of the dataflow analysis -/

theorem analyze_successors {f : RTL.Function} {env : RTLtyping.regenv}
    {bsh : PTree.t Allocation.block_shape} {an : PMap.t Allocation.LEq.t}
    {pc : RTL.node} {bs : Allocation.block_shape} {s : RTL.node}
    {e : Allocation.eqs}
    (han : Allocation.analyze f env bsh = some an)
    (hshape : PTree.get pc bsh = some bs)
    (hsucc : s ∈ Allocation.successors_block_shape bs)
    (hpc : PMap.get pc an = .ok e) :
    ∃ e', Allocation.transfer f env bsh s (PMap.get s an) = .ok e' ∧
      Allocation.EqSet.Subset e'.eqs1 e.eqs1 := by
  have hfix : BackwardDataflowSolver.fixpoint_allnodes
      (sigma := NodeSetBackward) bsh Allocation.successors_block_shape
        (Allocation.transfer f env bsh) = some an := by
    simpa only [Allocation.analyze] using han
  have hsol := BackwardDataflowSolver.fixpoint_allnodes_solution
    (sigma := NodeSetBackward) bsh Allocation.successors_block_shape
      (Allocation.transfer f env bsh) an pc bs s hfix hshape hsucc
  rw [hpc] at hsol
  cases ht : Allocation.transfer f env bsh s (PMap.get s an) with
  | ok e' =>
      rw [ht] at hsol
      exact ⟨e', rfl, hsol⟩
  | error msg =>
      rw [ht] at hsol
      exact hsol.elim

theorem satisf_successors {f : RTL.Function} {env : RTLtyping.regenv}
    {bsh : PTree.t Allocation.block_shape} {an : PMap.t Allocation.LEq.t}
    {pc : RTL.node} {bs : Allocation.block_shape} {s : RTL.node}
    {e : Allocation.eqs} {rs : RTL.regset} {ls : LTL.locset}
    (han : Allocation.analyze f env bsh = some an)
    (hshape : PTree.get pc bsh = some bs)
    (hsucc : s ∈ Allocation.successors_block_shape bs)
    (hpc : PMap.get pc an = .ok e) (hs : satisf rs ls e) :
    ∃ e', Allocation.transfer f env bsh s (PMap.get s an) = .ok e' ∧
      satisf rs ls e' := by
  obtain ⟨e', htransfer, hsubset⟩ :=
    analyze_successors han hshape hsucc hpc
  exact ⟨e', htransfer, satisf_incr hs hsubset⟩

/-! ## Inversion of a successful function transformation -/

inductive transf_function_spec [RegallocOracle]
    (f : RTL.Function) (tf : LTL.Function) : Prop where
  | intro (env : RTLtyping.regenv) (an : PMap.t Allocation.LEq.t)
      (mv : Allocation.moves) (k : LTL.bblock) (e₁ e₂ : Allocation.eqs)
      (hwt : RTLtyping.wt_function f env)
      (hanalyze : Allocation.analyze f env (Allocation.pair_codes f tf) = some an)
      (hentry : PTree.get tf.fn_entrypoint tf.fn_code =
        some (expand_moves mv (.Lbranch f.fn_entrypoint :: k)))
      (hwf : wf_moves mv)
      (htransfer : Allocation.transfer f env (Allocation.pair_codes f tf)
        f.fn_entrypoint (PMap.get f.fn_entrypoint an) = .ok e₁)
      (htrack : Allocation.track_moves env mv e₁ = some e₂)
      (hcompat : Allocation.compat_entry f.fn_params
        (loc_parameters tf.fn_sig) e₂ = true)
      (hundef : Allocation.can_undef destroyed_at_function_entry e₂ = true)
      (hstack : f.fn_stacksize = tf.fn_stacksize)
      (hsig : f.fn_sig = tf.fn_sig) :
      transf_function_spec f tf

theorem transf_function_inv [RegallocOracle] {f : RTL.Function}
    {tf : LTL.Function} (htrans : Allocation.transf_function f = .ok tf) :
    transf_function_spec f tf := by
  unfold Allocation.transf_function at htrans
  cases hty : RTLtyping.type_function f with
  | error msg => simp [hty] at htrans
  | ok env =>
      simp only [hty] at htrans
      cases halloc : Allocation.regalloc f with
      | error msg => simp [halloc] at htrans
      | ok tf' =>
          simp only [halloc] at htrans
          cases hcheck : Allocation.check_function f tf' env with
          | error msg => simp [hcheck] at htrans
          | ok u =>
              simp only [hcheck] at htrans
              cases htrans
              unfold Allocation.check_function at hcheck
              cases hanalyze : Allocation.analyze f env
                  (Allocation.pair_codes f tf) with
              | none => simp [hanalyze] at hcheck
              | some an =>
                  simp only [hanalyze] at hcheck
                  unfold Allocation.check_entrypoints at hcheck
                  cases htransfer : Allocation.transfer f env
                      (Allocation.pair_codes f tf) f.fn_entrypoint
                      (PMap.get f.fn_entrypoint an) with
                  | error msg => simp [htransfer] at hcheck
                  | ok e₁ =>
                      simp only [htransfer] at hcheck
                      cases haux : Allocation.check_entrypoints_aux f tf env e₁ with
                      | none => simp [haux] at hcheck
                      | some u' =>
                          have haux' := haux
                          unfold Allocation.check_entrypoints_aux at haux'
                          obtain ⟨mv, hpair, hrest⟩ :=
                            Option.bind_eq_some_iff.mp haux'
                          obtain ⟨e₂, htrack, hchecks⟩ :=
                            Option.bind_eq_some_iff.mp hrest
                          split at hchecks <;> rename_i hcompat
                          · split at hchecks <;> rename_i hundef
                            · split at hchecks <;> rename_i hstack
                              · split at hchecks <;> rename_i hsig
                                · have hentryData := hpair
                                  unfold Allocation.pair_entrypoints at hentryData
                                  obtain ⟨bb, hentryCode, hentryRest⟩ :=
                                    Option.bind_eq_some_iff.mp hentryData
                                  generalize hextract :
                                      Allocation.extract_moves_ext [] bb = parsed at hentryRest
                                  obtain ⟨mv', tail⟩ := parsed
                                  simp only at hentryRest
                                  split at hentryRest <;> rename_i hsucc
                                  · cases hentryRest
                                    have hshape := extract_moves_ext_sound hextract
                                    obtain ⟨k, htail⟩ := check_succ_sound hsucc
                                    have hentry : PTree.get tf.fn_entrypoint tf.fn_code =
                                        some (expand_moves mv (.Lbranch f.fn_entrypoint :: k)) := by
                                      rw [hentryCode, hshape.2, htail]
                                    have hcompat' : Allocation.compat_entry f.fn_params
                                        (loc_parameters tf.fn_sig) e₂ = true := by
                                      rw [← hsig]
                                      exact hcompat
                                    exact .intro env an mv k e₁ e₂
                                      (RTLtyping.type_function_correct hty) hanalyze hentry
                                      hshape.1 htransfer htrack hcompat' hundef hstack hsig
                                  · contradiction
                                · contradiction
                              · contradiction
                            · contradiction
                          · contradiction

theorem invert_code {f : RTL.Function} {env : RTLtyping.regenv}
    {tf : LTL.Function} {pc : RTL.node} {i : RTL.Instruction}
    {opte : Res Allocation.eqs} {e : Allocation.eqs}
    (hwt : RTLtyping.wt_function f env)
    (hcode : PTree.get pc f.fn_code = some i)
    (htransfer : Allocation.transfer f env (Allocation.pair_codes f tf) pc opte =
      .ok e) :
    ∃ eafter bsh bb,
      opte = .ok eafter ∧
      PTree.get pc (Allocation.pair_codes f tf) = some bsh ∧
      PTree.get pc tf.fn_code = some bb ∧
      expand_block_shape bsh i bb ∧
      Allocation.transfer_aux f env bsh eafter = some e ∧
      RTLtyping.wt_instr f env i := by
  cases opte with
  | error msg => simp [Allocation.transfer] at htransfer
  | ok eafter =>
      simp only [Allocation.transfer] at htransfer
      cases hshape : PTree.get pc (Allocation.pair_codes f tf) with
      | none => simp [hshape] at htransfer
      | some bsh =>
          simp only [hshape] at htransfer
          obtain ⟨bb, htarget, hexpand⟩ := matching_instr_block hshape hcode
          cases haux : Allocation.transfer_aux f env bsh eafter with
          | none => simp [haux] at htransfer
          | some e' =>
              simp only [haux] at htransfer
              cases htransfer
              exact ⟨eafter, bsh, bb, rfl, rfl, htarget, hexpand,
                haux, RTLtyping.wt_instr_at hwt hcode⟩

/-! ## Semantic preservation -/

section Preservation

variable [RegallocOracle] [ExternalCalls]
variable (prog : RTL.program) (tprog : LTL.program)
variable (TRANSF : match_prog prog tprog)
include TRANSF

private abbrev ge := Genv.globalenv prog
private abbrev tge := Genv.globalenv tprog

omit [ExternalCalls] in
theorem symbols_preserved (id : Ident) :
    Genv.find_symbol (tge tprog) id = Genv.find_symbol (ge prog) id :=
  Genv.find_symbol_transf_partial Allocation.transf_fundef TRANSF id

omit [ExternalCalls] in
theorem senv_preserved :
    Senv.equiv (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog)) :=
  Genv.senv_transf_partial Allocation.transf_fundef TRANSF

omit [ExternalCalls] in
theorem functions_translated {v : Val} {f : RTL.fundef}
    (hfind : Genv.find_funct (ge prog) v = some f) :
    ∃ tf, Genv.find_funct (tge tprog) v = some tf ∧
      Allocation.transf_fundef f = .ok tf :=
  Genv.find_funct_transf_partial Allocation.transf_fundef TRANSF hfind

omit [ExternalCalls] in
theorem function_ptr_translated {b : Block} {f : RTL.fundef}
    (hfind : Genv.find_funct_ptr (ge prog) b = some f) :
    ∃ tf, Genv.find_funct_ptr (tge tprog) b = some tf ∧
      Allocation.transf_fundef f = .ok tf :=
  Genv.find_funct_ptr_transf_partial Allocation.transf_fundef TRANSF hfind

omit [RegallocOracle] [ExternalCalls] TRANSF in
private theorem lessdef_eq_of_ne_undef {v v' : Val} (hne : v ≠ .Vundef)
    (hld : Val.lessdef v v') : v = v' := by
  cases hld with
  | lessdef_refl => rfl
  | lessdef_undef => exact (hne rfl).elim

omit [ExternalCalls] TRANSF in
theorem sig_function_translated {f : RTL.fundef} {tf : LTL.fundef}
    (htrans : Allocation.transf_fundef f = .ok tf) :
    LTL.funsig tf = RTL.funsig f := by
  cases f with
  | Internal fn =>
      simp only [Allocation.transf_fundef, transf_partial_fundef] at htrans
      cases hfn : Allocation.transf_function fn with
      | error msg => simp [hfn] at htrans
      | ok tfn =>
          simp only [hfn] at htrans
          cases htrans
          cases transf_function_inv hfn with
          | intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsig =>
              exact hsig.symm
  | External ef =>
      simp only [Allocation.transf_fundef, transf_partial_fundef] at htrans
      cases htrans
      rfl

omit [ExternalCalls] in
theorem find_function_translated
    {ros : Sum reg Ident} {rs : RTL.regset} {fd : RTL.fundef}
    {ros' : Sum mreg Ident} {e e' : Allocation.eqs} {ls : LTL.locset}
    (hfind : RTL.find_function (ge prog) ros rs = some fd)
    (hadd : Allocation.add_equation_ros ros ros' e = some e')
    (hs : satisf rs ls e') :
    ∃ tfd, LTL.find_function (tge tprog) ros' ls = some tfd ∧
      Allocation.transf_fundef fd = .ok tfd := by
  cases ros with
  | inl r =>
      cases ros' with
      | inl mr =>
          simp only [Allocation.add_equation_ros] at hadd
          cases hadd
          have hld := add_equation_lessdef hs
          simp only [sel_val] at hld
          obtain ⟨b, hval⟩ := Genv.find_funct_inv hfind
          have heq : Regmap.get r rs = ls (.R mr) :=
            lessdef_eq_of_ne_undef (by rw [hval]; simp) hld
          simp only [RTL.find_function] at hfind
          simp only [LTL.find_function]
          rw [← heq]
          exact functions_translated prog tprog TRANSF hfind
      | inr _ => simp [Allocation.add_equation_ros] at hadd
  | inr id =>
      cases ros' with
      | inl _ => simp [Allocation.add_equation_ros] at hadd
      | inr id' =>
          simp only [Allocation.add_equation_ros] at hadd
          split at hadd <;> rename_i hid
          · cases hadd
            subst id'
            simp only [RTL.find_function] at hfind
            simp only [LTL.find_function]
            rw [symbols_preserved prog tprog TRANSF id]
            cases hsym : Genv.find_symbol (ge prog) id with
            | none => simp [hsym] at hfind
            | some b =>
                simp only [hsym] at hfind ⊢
                exact function_ptr_translated prog tprog TRANSF hfind
          · contradiction

omit [RegallocOracle] TRANSF in
theorem exec_moves {mv : Allocation.moves} {env : RTLtyping.regenv}
    {rs : RTL.regset} {stack : List LTL.Stackframe} {f : LTL.Function}
    {sp : Val} {bb : LTL.bblock} {m : Mem} {e e' : Allocation.eqs}
    {ls : LTL.locset}
    (htrack : Allocation.track_moves env mv e = some e')
    (hwf : wf_moves mv) (hs : satisf rs ls e')
    (hwt : RTLtyping.wt_regset env rs) :
    ∃ ls',
      Smallstep.Star LTL.Step (tge tprog)
        (.Block stack f sp (expand_moves mv bb) ls m) E0
        (.Block stack f sp bb ls' m) ∧
      satisf rs ls' e := by
  induction mv generalizing e e' ls with
  | nil =>
      simp only [Allocation.track_moves] at htrack
      cases htrack
      exact ⟨ls, .refl _, hs⟩
  | cons move mv ih =>
      have hwfHead : wf_move move := hwf move (by simp)
      have hwfTail : wf_moves mv := by
        intro x hx
        exact hwf x (by simp [hx])
      cases move with
      | MV src dst =>
          simp only [Allocation.track_moves] at htrack
          obtain ⟨e₁, htail, hrest⟩ := Option.bind_eq_some_iff.mp htrack
          split at hrest <;> rename_i hcan
          · split at hrest <;> rename_i hwell
            · have hs₀ := subst_loc_undef_satisf hrest hwell hcan hwt hs
              obtain ⟨ls', hstar, hsat⟩ := ih htail hwfTail hs₀
              cases src with
              | R src =>
                  cases dst with
                  | R dst =>
                      refine ⟨ls', Smallstep.Star.step (t₁ := E0) ?_ hstar rfl, hsat⟩
                      exact .exec_Lop stack f sp .Omove [src] dst
                        (expand_moves mv bb) ls m (ls (.R src))
                        (Locmap.set (.R dst) (ls (.R src))
                          (LTL.undef_regs (destroyed_by_op .Omove) ls))
                        rfl rfl
                  | S sl ofs ty =>
                      refine ⟨ls', Smallstep.Star.step (t₁ := E0) ?_ hstar rfl, hsat⟩
                      exact .exec_Lsetstack stack f sp src sl ofs ty
                        (expand_moves mv bb) ls m
                        (Locmap.set (.S sl ofs ty) (ls (.R src))
                          (LTL.undef_regs (destroyed_by_setstack ty) ls)) rfl
              | S sl ofs ty =>
                  cases dst with
                  | R dst =>
                      refine ⟨ls', Smallstep.Star.step (t₁ := E0) ?_ hstar rfl, hsat⟩
                      exact .exec_Lgetstack stack f sp sl ofs ty dst
                        (expand_moves mv bb) ls m
                        (Locmap.set (.R dst) (ls (.S sl ofs ty))
                          (LTL.undef_regs (LTL.destroyed_by_getstack sl) ls)) rfl
                  | S _ _ _ => exact hwfHead.elim
            · contradiction
          · contradiction
      | MVmakelong src₁ src₂ dst =>
          simp only [Allocation.track_moves] at htrack
          split at htrack <;> rename_i hnptr
          · obtain ⟨e₁, htail, hrest⟩ := Option.bind_eq_some_iff.mp htrack
            split at hrest <;> rename_i hcompat
            · have hptr : Archi.ptr64 = false := by
                cases hp : Archi.ptr64 <;> simp [hp] at hnptr ⊢
              have hs₀ := subst_loc_pair_satisf_makelong hrest hcompat hwt hs hptr
              obtain ⟨ls', hstar, hsat⟩ := ih htail hwfTail hs₀
              refine ⟨ls', Smallstep.Star.step (t₁ := E0) ?_ hstar rfl, hsat⟩
              exact .exec_Lop stack f sp .Omakelong [src₁, src₂] dst
                (expand_moves mv bb) ls m
                (Val.longofwords (ls (.R src₁)) (ls (.R src₂)))
                (Locmap.set (.R dst)
                  (Val.longofwords (ls (.R src₁)) (ls (.R src₂))) ls)
                rfl rfl
            · contradiction
          · contradiction
      | MVlowlong src dst =>
          simp only [Allocation.track_moves] at htrack
          split at htrack <;> rename_i hnptr
          · obtain ⟨e₁, htail, hsubst⟩ := Option.bind_eq_some_iff.mp htrack
            have hs₀ := subst_loc_part_satisf_lowlong hsubst hs
            obtain ⟨ls', hstar, hsat⟩ := ih htail hwfTail hs₀
            refine ⟨ls', Smallstep.Star.step (t₁ := E0) ?_ hstar rfl, hsat⟩
            exact .exec_Lop stack f sp .Olowlong [src] dst
              (expand_moves mv bb) ls m (Val.loword (ls (.R src)))
              (Locmap.set (.R dst) (Val.loword (ls (.R src))) ls)
              rfl rfl
          · contradiction
      | MVhighlong src dst =>
          simp only [Allocation.track_moves] at htrack
          split at htrack <;> rename_i hnptr
          · obtain ⟨e₁, htail, hsubst⟩ := Option.bind_eq_some_iff.mp htrack
            have hs₀ := subst_loc_part_satisf_highlong hsubst hs
            obtain ⟨ls', hstar, hsat⟩ := ih htail hwfTail hs₀
            refine ⟨ls', Smallstep.Star.step (t₁ := E0) ?_ hstar rfl, hsat⟩
            exact .exec_Lop stack f sp .Ohighlong [src] dst
              (expand_moves mv bb) ls m (Val.hiword (ls (.R src)))
              (Locmap.set (.R dst) (Val.hiword (ls (.R src))) ls)
              rfl rfl
          · contradiction

inductive match_stackframes :
    List RTL.Stackframe → List LTL.Stackframe → Signature → Prop where
  | nil (sg : Signature) (hres : sg.sig_res = .Xint) :
      match_stackframes [] [] sg
  | cons (res : reg) (f : RTL.Function) (sp : Val) (pc : RTL.node)
      (rs : RTL.regset) (stack : List RTL.Stackframe)
      (tf : LTL.Function) (bb : LTL.bblock) (ls : LTL.locset)
      (tstack : List LTL.Stackframe) (sg : Signature)
      (an : PMap.t Allocation.LEq.t) (e : Allocation.eqs)
      (env : RTLtyping.regenv)
      (hstacks : match_stackframes stack tstack tf.fn_sig)
      (hfun : Allocation.transf_function f = .ok tf)
      (hanalyze : Allocation.analyze f env (Allocation.pair_codes f tf) = some an)
      (heq : Allocation.transfer f env (Allocation.pair_codes f tf) pc
        (PMap.get pc an) = .ok e)
      (hwtf : RTLtyping.wt_function f env)
      (hwtrs : RTLtyping.wt_regset env rs)
      (hwtres : env res = proj_sig_res sg)
      (hsteps : ∀ v ls₁ m,
        Val.lessdef v (Locmap.getpair (map_rpair Loc.R (loc_result sg)) ls₁) →
        Val.has_type v (env res) → agree_callee_save ls ls₁ →
        ∃ ls₂,
          Smallstep.Star LTL.Step (tge tprog)
            (.Block tstack tf sp bb ls₁ m) E0
            (.State tstack tf sp pc ls₂ m) ∧
          satisf (Regmap.set res v rs) ls₂ e) :
      match_stackframes
        (.Stackframe res f sp pc rs :: stack)
        (.Stackframe tf sp ls bb :: tstack) sg

inductive match_states : RTL.State → LTL.State → Prop where
  | state (stack : List RTL.Stackframe) (f : RTL.Function) (sp : Val)
      (pc : RTL.node) (rs : RTL.regset) (m : Mem)
      (tstack : List LTL.Stackframe) (tf : LTL.Function)
      (ls : LTL.locset) (tm : Mem) (an : PMap.t Allocation.LEq.t)
      (e : Allocation.eqs) (env : RTLtyping.regenv)
      (hstacks : match_stackframes tprog stack tstack tf.fn_sig)
      (hfun : Allocation.transf_function f = .ok tf)
      (hanalyze : Allocation.analyze f env (Allocation.pair_codes f tf) = some an)
      (heq : Allocation.transfer f env (Allocation.pair_codes f tf) pc
        (PMap.get pc an) = .ok e)
      (hsat : satisf rs ls e) (hmem : Mem.extends m tm)
      (hwtf : RTLtyping.wt_function f env)
      (hwtrs : RTLtyping.wt_regset env rs) :
      match_states (.State stack f sp pc rs m)
        (.State tstack tf sp pc ls tm)
  | call (stack : List RTL.Stackframe) (f : RTL.fundef)
      (args : List Val) (m : Mem) (tstack : List LTL.Stackframe)
      (tf : LTL.fundef) (ls : LTL.locset) (tm : Mem)
      (hstacks : match_stackframes tprog stack tstack (LTL.funsig tf))
      (hfun : Allocation.transf_fundef f = .ok tf)
      (hargs : Val.lessdef_list args
        ((loc_arguments (LTL.funsig tf)).map fun p => Locmap.getpair p ls))
      (hag : agree_callee_save (LTL.parent_locset tstack) ls)
      (hmem : Mem.extends m tm)
      (hwtargs : Val.has_type_list args (proj_sig_args (LTL.funsig tf))) :
      match_states (.Callstate stack f args m)
        (.Callstate tstack tf ls tm)
  | return (stack : List RTL.Stackframe) (res : Val) (m : Mem)
      (tstack : List LTL.Stackframe) (ls : LTL.locset) (tm : Mem)
      (sg : Signature)
      (hstacks : match_stackframes tprog stack tstack sg)
      (hres : Val.lessdef res
        (Locmap.getpair (map_rpair Loc.R (loc_result sg)) ls))
      (hag : agree_callee_save (LTL.parent_locset tstack) ls)
      (hmem : Mem.extends m tm)
      (hwtres : Val.has_type res (proj_sig_res sg)) :
      match_states (.Returnstate stack res m)
        (.Returnstate tstack ls tm)

omit TRANSF in
theorem match_stackframes_change_sig
    {stack : List RTL.Stackframe} {tstack : List LTL.Stackframe}
    {sg sg' : Signature} (hmatch : match_stackframes tprog stack tstack sg)
    (hres : sg'.sig_res = sg.sig_res) :
    match_stackframes tprog stack tstack sg' := by
  cases hmatch with
  | nil _ hsg => exact .nil sg' (hres.trans hsg)
  | cons res f sp pc rs stack tf bb ls tstack sg an e env hstacks hfun
      hanalyze heq hwtf hwtrs hwtres hsteps =>
      apply match_stackframes.cons res f sp pc rs stack tf bb ls tstack sg' an e env
        hstacks hfun hanalyze heq hwtf hwtrs
      · simpa [proj_sig_res, hres] using hwtres
      · intro v ls₁ m hv hty hag
        have hv' : Val.lessdef v
            (Locmap.getpair (map_rpair Loc.R (loc_result sg)) ls₁) := by
          rw [loc_result_exten sg' sg hres] at hv
          exact hv
        exact hsteps v ls₁ m hv' hty hag

omit [RegallocOracle] [ExternalCalls] TRANSF in
theorem addressing_not_long {env : RTLtyping.regenv} {f : RTL.Function}
    {addr : Addressing} {args : List reg} {dst : reg} {s : RTL.node}
    {r : reg}
    (hwt : RTLtyping.wt_instr f env (.Iload .Mint64 addr args dst s))
    (hsplit : Archi.splitlong = true) (hr : r ∈ args) : r ≠ dst := by
  cases hwt with
  | wt_Iload _ _ _ _ _ hargs hdst _ =>
      have hm : env r ∈ args.map env := List.mem_map_of_mem hr
      rw [hargs] at hm
      have hrptr : env r = Tptr := by
        cases addr <;> simp [type_of_addressing, type_of_addressing_gen] at hm ⊢
        all_goals assumption
      have hrint : env r = .Tint := by
        rw [hrptr]
        simp [Tptr, Archi.splitlong_ptr32 hsplit]
      have hdstlong : env dst = .Tlong := by
        simpa [type_of_chunk] using hdst
      intro heq
      subst r
      rw [hdstlong] at hrint
      contradiction

omit [RegallocOracle] TRANSF in
private theorem exec_moves_branch {mv : Allocation.moves}
    {env : RTLtyping.regenv} {rs : RTL.regset}
    {stack : List LTL.Stackframe} {f : LTL.Function} {sp : Val}
    {pc succ : RTL.node} {k : LTL.bblock} {m : Mem}
    {e e' : Allocation.eqs} {ls : LTL.locset}
    (hcode : PTree.get pc f.fn_code =
      some (expand_moves mv (.Lbranch succ :: k)))
    (htrack : Allocation.track_moves env mv e = some e')
    (hwf : wf_moves mv) (hs : satisf rs ls e')
    (hwt : RTLtyping.wt_regset env rs) :
    ∃ ls',
      Smallstep.Plus LTL.Step (tge tprog)
        (.State stack f sp pc ls m) E0
        (.State stack f sp succ ls' m) ∧
      satisf rs ls' e := by
  obtain ⟨ls', hstar, hsat⟩ :=
    exec_moves tprog (stack := stack) (f := f) (sp := sp)
      (bb := .Lbranch succ :: k) (m := m) htrack hwf hs hwt
  have hbranch : LTL.Step (tge tprog)
      (.Block stack f sp (.Lbranch succ :: k) ls' m) E0
      (.State stack f sp succ ls' m) :=
    .exec_Lbranch stack f sp succ k ls' m
  have htail := Smallstep.star_right LTL.Step hstar hbranch rfl
  exact ⟨ls', .left (.exec_start_block stack f sp pc ls m _ hcode)
    htail rfl, hsat⟩

omit TRANSF in
private theorem simulate_exec_Inop
    {stack : List RTL.Stackframe} {f : RTL.Function} {sp : Val}
    {pc pc' : RTL.node} {rs : RTL.regset} {m : Mem}
    {target : LTL.State}
    (hcode : PTree.get pc f.fn_code = some (.Inop pc'))
    (hmatch : match_states tprog (.State stack f sp pc rs m) target) :
    ∃ target', Smallstep.Plus LTL.Step (tge tprog) target E0 target' ∧
      match_states tprog (.State stack f sp pc' rs m) target' := by
  cases hmatch with
  | state _ _ _ _ _ _ tstack tf ls tm an e env hstacks hfun hanalyze heq
      hsat hmem hwtf hwtrs =>
      obtain ⟨eafter, bsh, bb, hafter, hshape, htarget, hexpand, haux, _⟩ :=
        invert_code hwtf hcode heq
      cases hexpand with
      | ebs_nop mv succ k hwf =>
          simp only [Allocation.transfer_aux] at haux
          obtain ⟨ls', hplus, hsafter⟩ :=
            exec_moves_branch tprog (stack := tstack) (sp := sp) (m := tm)
              htarget haux hwf hsat hwtrs
          obtain ⟨enext, hnext, hsnext⟩ := satisf_successors (s := pc') hanalyze hshape
            (by simp [Allocation.successors_block_shape]) hafter hsafter
          exact ⟨.State tstack tf sp pc' ls' tm, hplus,
            .state stack f sp pc' rs m tstack tf ls' tm an enext env
              hstacks hfun hanalyze hnext hsnext hmem hwtf hwtrs⟩

omit [RegallocOracle] [ExternalCalls] TRANSF in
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

omit [RegallocOracle] [ExternalCalls] TRANSF in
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

omit [RegallocOracle] [ExternalCalls] TRANSF in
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

omit [RegallocOracle] [ExternalCalls] TRANSF in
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

omit [RegallocOracle] [ExternalCalls] TRANSF in
private theorem eval_operation_lessdef {F V : Type} {genv : Genv.T F V}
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

omit [RegallocOracle] [ExternalCalls] TRANSF in
private theorem eval_addressing_lessdef {F V : Type} {genv : Genv.T F V}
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

private theorem simulate_exec_Iop
    {stack : List RTL.Stackframe} {f : RTL.Function} {sp : Val}
    {pc pc' : RTL.node} {rs : RTL.regset} {m : Mem}
    {op : Operation} {args : List reg} {res : reg} {v : Val}
    {target : LTL.State}
    (hcode : PTree.get pc f.fn_code = some (.Iop op args res pc'))
    (heval : eval_operation (ge prog) sp op (rs ## args) m = some v)
    (hmatch : match_states tprog (.State stack f sp pc rs m) target) :
    ∃ target', Smallstep.Plus LTL.Step (tge tprog) target E0 target' ∧
      match_states tprog (.State stack f sp pc' (Regmap.set res v rs) m) target' := by
  cases hmatch with
  | state _ _ _ _ _ _ tstack tf ls tm an e env hstacks hfun hanalyze heq
      hsat hmem hwtf hwtrs =>
      obtain ⟨eafter, bsh, bb, hafter, hshape, htarget, hexpand, haux, hwti⟩ :=
        invert_code hwtf hcode heq
      have hwtrs' : RTLtyping.wt_regset env (Regmap.set res v rs) :=
        RTLtyping.wt_exec_Iop (ge prog) hwti heval hwtrs
      cases hexpand with
      | ebs_move src dst mv succ k hwf =>
          simp only [Allocation.transfer_aux] at haux
          change some (Regmap.get src rs) = some v at heval
          cases heval
          obtain ⟨ls', hplus, hsub⟩ :=
            exec_moves_branch tprog (stack := tstack) (sp := sp) (m := tm)
              htarget haux hwf hsat hwtrs
          have hsafter := subst_reg_satisf hsub
          obtain ⟨enext, hnext, hsnext⟩ := satisf_successors (s := pc') hanalyze hshape
            (by simp [Allocation.successors_block_shape]) hafter hsafter
          exact ⟨.State tstack tf sp pc' ls' tm, hplus,
            .state stack f sp pc' (Regmap.set res (Regmap.get src rs) rs) m
              tstack tf ls' tm an enext env hstacks hfun hanalyze hnext
              hsnext hmem hwtf hwtrs'⟩
      | ebs_makelong src₁ src₂ dst mv succ k hwf hsplit =>
          simp only [Allocation.transfer_aux] at haux
          split at haux <;> rename_i hun
          · change some (Val.longofwords (Regmap.get src₁ rs)
                (Regmap.get src₂ rs)) = some v at heval
            cases heval
            obtain ⟨ls', hplus, hsub⟩ :=
              exec_moves_branch tprog (stack := tstack) (sp := sp) (m := tm)
                htarget haux hwf hsat hwtrs
            have hsafter := subst_reg_kind_satisf_makelong hun hsub
            obtain ⟨enext, hnext, hsnext⟩ := satisf_successors (s := pc') hanalyze hshape
              (by simp [Allocation.successors_block_shape]) hafter hsafter
            exact ⟨.State tstack tf sp pc' ls' tm, hplus,
              .state stack f sp pc'
                (Regmap.set res
                  (Val.longofwords (Regmap.get src₁ rs) (Regmap.get src₂ rs)) rs)
                m tstack tf ls' tm an enext env hstacks hfun hanalyze hnext
                hsnext hmem hwtf hwtrs'⟩
          · contradiction
      | ebs_lowlong src dst mv succ k hwf hsplit =>
          simp only [Allocation.transfer_aux] at haux
          split at haux <;> rename_i hun
          · change some (Val.loword (Regmap.get src rs)) = some v at heval
            cases heval
            obtain ⟨ls', hplus, hsub⟩ :=
              exec_moves_branch tprog (stack := tstack) (sp := sp) (m := tm)
                htarget haux hwf hsat hwtrs
            have hsafter := subst_reg_kind_satisf_lowlong hun hsub
            obtain ⟨enext, hnext, hsnext⟩ := satisf_successors (s := pc') hanalyze hshape
              (by simp [Allocation.successors_block_shape]) hafter hsafter
            exact ⟨.State tstack tf sp pc' ls' tm, hplus,
              .state stack f sp pc'
                (Regmap.set res (Val.loword (Regmap.get src rs)) rs) m
                tstack tf ls' tm an enext env hstacks hfun hanalyze hnext
                hsnext hmem hwtf hwtrs'⟩
          · contradiction
      | ebs_highlong src dst mv succ k hwf hsplit =>
          simp only [Allocation.transfer_aux] at haux
          split at haux <;> rename_i hun
          · change some (Val.hiword (Regmap.get src rs)) = some v at heval
            cases heval
            obtain ⟨ls', hplus, hsub⟩ :=
              exec_moves_branch tprog (stack := tstack) (sp := sp) (m := tm)
                htarget haux hwf hsat hwtrs
            have hsafter := subst_reg_kind_satisf_highlong hun hsub
            obtain ⟨enext, hnext, hsnext⟩ := satisf_successors (s := pc') hanalyze hshape
              (by simp [Allocation.successors_block_shape]) hafter hsafter
            exact ⟨.State tstack tf sp pc' ls' tm, hplus,
              .state stack f sp pc'
                (Regmap.set res (Val.hiword (Regmap.get src rs)) rs) m
                tstack tf ls' tm an enext env hstacks hfun hanalyze hnext
                hsnext hmem hwtf hwtrs'⟩
          · contradiction
      | ebs_op op args res mv₁ args' res' mv₂ succ k hwf₁ hwf₂ =>
          let succ := pc'
          simp only [Allocation.transfer_aux] at haux
          obtain ⟨e₁, htrack₂, hrest⟩ := Option.bind_eq_some_iff.mp haux
          obtain ⟨e₂, huse, htrack₁⟩ := Option.bind_eq_some_iff.mp hrest
          obtain ⟨ls₁, hstar₁, hs₁⟩ :=
            exec_moves tprog (stack := tstack) (f := tf) (sp := sp) (m := tm)
              htrack₁ hwf₁ hsat hwtrs
          obtain ⟨hargs, hassign⟩ := transfer_use_def_satisf huse hs₁
          obtain ⟨v', heval', hld⟩ :=
            eval_operation_lessdef hargs hmem heval
          have hevalTarget : eval_operation (tge tprog) sp op
              (LTL.reglist ls₁ args') tm = some v' := by
            rw [eval_operation_preserved (ge prog) (tge tprog)
              (symbols_preserved prog tprog TRANSF)]
            exact heval'
          let lsop := Locmap.set (.R res') v'
            (LTL.undef_regs (destroyed_by_op op) ls₁)
          have hsop : satisf (Regmap.set res v rs) lsop e₁ :=
            hassign v v' hld
          obtain ⟨ls₂, hstar₂, hsafter⟩ :=
            exec_moves tprog (stack := tstack) (f := tf) (sp := sp) (m := tm)
              htrack₂ hwf₂ hsop hwtrs'
          have hop : LTL.Step (tge tprog)
              (.Block tstack tf sp
                (.Lop op args' res' :: expand_moves mv₂ (.Lbranch succ :: k))
                ls₁ tm) E0
              (.Block tstack tf sp (expand_moves mv₂ (.Lbranch succ :: k))
                lsop tm) :=
            .exec_Lop tstack tf sp op args' res'
              (expand_moves mv₂ (.Lbranch succ :: k)) ls₁ tm v' lsop
              hevalTarget rfl
          have hbranch : LTL.Step (tge tprog)
              (.Block tstack tf sp (.Lbranch succ :: k) ls₂ tm) E0
              (.State tstack tf sp succ ls₂ tm) :=
            .exec_Lbranch tstack tf sp succ k ls₂ tm
          have htail := Smallstep.star_right LTL.Step hstar₂ hbranch rfl
          have hafterOp : Smallstep.Star LTL.Step (tge tprog)
              (.Block tstack tf sp
                (.Lop op args' res' :: expand_moves mv₂ (.Lbranch succ :: k))
                ls₁ tm) E0
              (.State tstack tf sp succ ls₂ tm) :=
            .step hop htail rfl
          have hall := Smallstep.star_trans LTL.Step hstar₁ hafterOp rfl
          have hplus : Smallstep.Plus LTL.Step (tge tprog)
              (.State tstack tf sp pc ls tm) E0
              (.State tstack tf sp succ ls₂ tm) :=
            .left (.exec_start_block tstack tf sp pc ls tm _ htarget) hall rfl
          obtain ⟨enext, hnext, hsnext⟩ := satisf_successors (s := pc') hanalyze hshape
            (by simp [Allocation.successors_block_shape]) hafter hsafter
          exact ⟨.State tstack tf sp pc' ls₂ tm, hplus,
            .state stack f sp pc' (Regmap.set res v rs) m tstack tf ls₂ tm
              an enext env hstacks hfun hanalyze hnext hsnext hmem hwtf hwtrs'⟩
      | ebs_op_dead op args res mv succ k hwf =>
          simp only [Allocation.transfer_aux] at haux
          split at haux <;> rename_i hun
          · obtain ⟨ls', hplus, hsoldAfter⟩ :=
              exec_moves_branch tprog (stack := tstack) (sp := sp) (m := tm)
                htarget haux hwf hsat hwtrs
            have hsafter := reg_unconstrained_satisf (v := v) hun hsoldAfter
            obtain ⟨enext, hnext, hsnext⟩ := satisf_successors (s := pc') hanalyze hshape
              (by simp [Allocation.successors_block_shape]) hafter hsafter
            exact ⟨.State tstack tf sp pc' ls' tm, hplus,
              .state stack f sp pc' (Regmap.set res v rs) m tstack tf ls' tm
                an enext env hstacks hfun hanalyze hnext hsnext hmem hwtf hwtrs'⟩
          · contradiction

private theorem simulate_exec_Iload
    {stack : List RTL.Stackframe} {f : RTL.Function} {sp : Val}
    {pc pc' : RTL.node} {rs : RTL.regset} {m : Mem}
    {chunk : MemoryChunk} {addr : Addressing} {args : List reg}
    {dst : reg} {a v : Val} {target : LTL.State}
    (hcode : PTree.get pc f.fn_code = some (.Iload chunk addr args dst pc'))
    (haddr : eval_addressing (ge prog) sp addr (rs ## args) = some a)
    (hload : Mem.loadv chunk m a = some v)
    (hmatch : match_states tprog (.State stack f sp pc rs m) target) :
    ∃ target', Smallstep.Plus LTL.Step (tge tprog) target E0 target' ∧
      match_states tprog (.State stack f sp pc' (Regmap.set dst v rs) m) target' := by
  cases hmatch with
  | state _ _ _ _ _ _ tstack tf ls tm an e env hstacks hfun hanalyze heq
      hsat hmem hwtf hwtrs =>
      obtain ⟨eafter, bsh, bb, hafter, hshape, htarget, hexpand, haux, hwti⟩ :=
        invert_code hwtf hcode heq
      have hwtrs' : RTLtyping.wt_regset env (Regmap.set dst v rs) :=
        RTLtyping.wt_exec_Iload hwti hload hwtrs
      cases hexpand with
      | ebs_load chunk addr args dst mv₁ args' dst' mv₂ succ k hwf₁ hwf₂ =>
          let succ := pc'
          simp only [Allocation.transfer_aux] at haux
          obtain ⟨e₁, htrack₂, hrest⟩ := Option.bind_eq_some_iff.mp haux
          obtain ⟨e₂, huse, htrack₁⟩ := Option.bind_eq_some_iff.mp hrest
          obtain ⟨ls₁, hstar₁, hs₁⟩ :=
            exec_moves tprog (stack := tstack) (f := tf) (sp := sp) (m := tm)
              htrack₁ hwf₁ hsat hwtrs
          obtain ⟨hargs, hassign⟩ := transfer_use_def_satisf huse hs₁
          obtain ⟨a', haddr', hlda⟩ := eval_addressing_lessdef hargs haddr
          obtain ⟨v', hload', hldv⟩ := Mem.loadv_extends hmem hload hlda
          have haddrTarget : eval_addressing (tge tprog) sp addr
              (LTL.reglist ls₁ args') = some a' := by
            rw [eval_addressing_preserved (ge prog) (tge tprog)
              (symbols_preserved prog tprog TRANSF)]
            exact haddr'
          let lsload := Locmap.set (.R dst') v'
            (LTL.undef_regs (destroyed_by_load chunk addr) ls₁)
          have hsload : satisf (Regmap.set dst v rs) lsload e₁ :=
            hassign v v' hldv
          obtain ⟨ls₂, hstar₂, hsafter⟩ :=
            exec_moves tprog (stack := tstack) (f := tf) (sp := sp) (m := tm)
              htrack₂ hwf₂ hsload hwtrs'
          have hloadStep : LTL.Step (tge tprog)
              (.Block tstack tf sp
                (.Lload chunk addr args' dst' ::
                  expand_moves mv₂ (.Lbranch succ :: k)) ls₁ tm) E0
              (.Block tstack tf sp (expand_moves mv₂ (.Lbranch succ :: k))
                lsload tm) :=
            .exec_Lload tstack tf sp chunk addr args' dst'
              (expand_moves mv₂ (.Lbranch succ :: k)) ls₁ tm a' v' lsload
              haddrTarget hload' rfl
          have hbranch : LTL.Step (tge tprog)
              (.Block tstack tf sp (.Lbranch succ :: k) ls₂ tm) E0
              (.State tstack tf sp succ ls₂ tm) :=
            .exec_Lbranch tstack tf sp succ k ls₂ tm
          have htail := Smallstep.star_right LTL.Step hstar₂ hbranch rfl
          have hafterLoad : Smallstep.Star LTL.Step (tge tprog)
              (.Block tstack tf sp
                (.Lload chunk addr args' dst' ::
                  expand_moves mv₂ (.Lbranch succ :: k)) ls₁ tm) E0
              (.State tstack tf sp succ ls₂ tm) :=
            .step hloadStep htail rfl
          have hall := Smallstep.star_trans LTL.Step hstar₁ hafterLoad rfl
          have hplus : Smallstep.Plus LTL.Step (tge tprog)
              (.State tstack tf sp pc ls tm) E0
              (.State tstack tf sp succ ls₂ tm) :=
            .left (.exec_start_block tstack tf sp pc ls tm _ htarget) hall rfl
          obtain ⟨enext, hnext, hsnext⟩ := satisf_successors (s := pc') hanalyze hshape
            (by simp [Allocation.successors_block_shape]) hafter hsafter
          exact ⟨.State tstack tf sp pc' ls₂ tm, hplus,
            .state stack f sp pc' (Regmap.set dst v rs) m tstack tf ls₂ tm
              an enext env hstacks hfun hanalyze hnext hsnext hmem hwtf hwtrs'⟩
      | ebs_load2 addr addr₂ args dst mv₁ args₁' dst₁' mv₂ args₂' dst₂' mv₃
          succ k hwf₁ hwf₂ hwf₃ hsplit hoffset =>
          let succ := pc'
          simp only [Allocation.transfer_aux] at haux
          obtain ⟨e₁, htrack₃, hrest⟩ := Option.bind_eq_some_iff.mp haux
          split at hrest <;> rename_i hloc₂
          · split at hrest <;> rename_i hcan₂
            · obtain ⟨e₃, hadd₂, hrest⟩ := Option.bind_eq_some_iff.mp hrest
              obtain ⟨e₄, htrack₂, hrest⟩ := Option.bind_eq_some_iff.mp hrest
              split at hrest <;> rename_i hloc₁
              · split at hrest <;> rename_i hcan₁
                · split at hrest <;> rename_i hreg
                  · obtain ⟨e₆, hadd₁, htrack₁⟩ :=
                      Option.bind_eq_some_iff.mp hrest
                    obtain ⟨vhi, vlo, hload₁, hload₂, hvhi, hvlo⟩ :=
                      loadv_int64_split hload hsplit
                    let vfirst := if Archi.big_endian then vhi else vlo
                    let vsecond := if Archi.big_endian then vlo else vhi
                    have hvfirst : Val.lessdef (sel_val Allocation.kind_first_word v)
                        vfirst := by
                      unfold Allocation.kind_first_word sel_val vfirst
                      cases hb : Archi.big_endian <;> simp <;> assumption
                    have hvsecond : Val.lessdef (sel_val Allocation.kind_second_word v)
                        vsecond := by
                      unfold Allocation.kind_second_word sel_val vsecond
                      cases hb : Archi.big_endian <;> simp <;> assumption
                    obtain ⟨ls₁, hstar₁, hs₁⟩ :=
                      exec_moves tprog (stack := tstack) (f := tf) (sp := sp)
                        (m := tm) htrack₁ hwf₁ hsat hwtrs
                    have hargs₁ := add_equations_lessdef hadd₁ hs₁
                    obtain ⟨a₁', haddr₁', hlda₁⟩ :=
                      eval_addressing_lessdef hargs₁ haddr
                    obtain ⟨w₁, hload₁', hld₁⟩ :=
                      Mem.loadv_extends hmem hload₁ hlda₁
                    let ls₂ := Locmap.set (.R dst₁') w₁
                      (LTL.undef_regs (destroyed_by_load .Mint32 addr) ls₁)
                    have hsbase₁ := add_equations_satisf hadd₁ hs₁
                    have hsreg₁ := reg_unconstrained_satisf (v := v) hreg hsbase₁
                    have hsundef₁ := can_undef_satisf hcan₁ hsreg₁
                    have hs₂ : satisf (Regmap.set dst v rs) ls₂ e₄ := by
                      apply loc_unconstrained_satisf hsundef₁ hloc₁
                      rw [Regmap.gss]
                      exact Val.lessdef_trans _ _ _ hvfirst hld₁
                    obtain ⟨ls₃, hstar₂, hs₃⟩ :=
                      exec_moves tprog (stack := tstack) (f := tf) (sp := sp)
                        (m := tm) htrack₂ hwf₂ hs₂ hwtrs'
                    have hsameArgs :
                        ((Regmap.set dst v rs) ## args) = (rs ## args) := by
                      apply List.map_congr_left
                      intro r hr
                      exact Regmap.gso r dst v rs (addressing_not_long hwti hsplit hr)
                    have hargs₂ := add_equations_lessdef hadd₂ hs₃
                    rw [hsameArgs] at hargs₂
                    have haddr₂src := eval_offset_addressing (ge prog) sp addr
                      (rs ## args) 4 addr₂ a hoffset haddr
                      (Archi.splitlong_ptr32 hsplit)
                    obtain ⟨a₂', haddr₂', hlda₂⟩ :=
                      eval_addressing_lessdef hargs₂ haddr₂src
                    obtain ⟨w₂, hload₂', hld₂⟩ :=
                      Mem.loadv_extends hmem hload₂ hlda₂
                    let ls₄ := Locmap.set (.R dst₂') w₂
                      (LTL.undef_regs (destroyed_by_load .Mint32 addr₂) ls₃)
                    have hsbase₂ := add_equations_satisf hadd₂ hs₃
                    have hsundef₂ := can_undef_satisf hcan₂ hsbase₂
                    have hs₄ : satisf (Regmap.set dst v rs) ls₄ e₁ := by
                      apply loc_unconstrained_satisf hsundef₂ hloc₂
                      rw [Regmap.gss]
                      exact Val.lessdef_trans _ _ _ hvsecond hld₂
                    obtain ⟨ls₅, hstar₃, hsafter⟩ :=
                      exec_moves tprog (stack := tstack) (f := tf) (sp := sp)
                        (m := tm) htrack₃ hwf₃ hs₄ hwtrs'
                    have haddr₁Target : eval_addressing (tge tprog) sp addr
                        (LTL.reglist ls₁ args₁') = some a₁' := by
                      rw [eval_addressing_preserved (ge prog) (tge tprog)
                        (symbols_preserved prog tprog TRANSF)]
                      exact haddr₁'
                    have haddr₂Target : eval_addressing (tge tprog) sp addr₂
                        (LTL.reglist ls₃ args₂') = some a₂' := by
                      rw [eval_addressing_preserved (ge prog) (tge tprog)
                        (symbols_preserved prog tprog TRANSF)]
                      exact haddr₂'
                    have hstep₁ : LTL.Step (tge tprog)
                        (.Block tstack tf sp
                          (.Lload .Mint32 addr args₁' dst₁' ::
                            expand_moves mv₂ (.Lload .Mint32 addr₂ args₂' dst₂' ::
                              expand_moves mv₃ (.Lbranch succ :: k))) ls₁ tm) E0
                        (.Block tstack tf sp
                          (expand_moves mv₂ (.Lload .Mint32 addr₂ args₂' dst₂' ::
                            expand_moves mv₃ (.Lbranch succ :: k))) ls₂ tm) :=
                      .exec_Lload tstack tf sp .Mint32 addr args₁' dst₁'
                        _ ls₁ tm a₁' w₁ ls₂ haddr₁Target hload₁' rfl
                    have hstep₂ : LTL.Step (tge tprog)
                        (.Block tstack tf sp
                          (.Lload .Mint32 addr₂ args₂' dst₂' ::
                            expand_moves mv₃ (.Lbranch succ :: k)) ls₃ tm) E0
                        (.Block tstack tf sp (expand_moves mv₃ (.Lbranch succ :: k))
                          ls₄ tm) :=
                      .exec_Lload tstack tf sp .Mint32 addr₂ args₂' dst₂'
                        _ ls₃ tm a₂' w₂ ls₄ haddr₂Target hload₂' rfl
                    have hbranch : LTL.Step (tge tprog)
                        (.Block tstack tf sp (.Lbranch succ :: k) ls₅ tm) E0
                        (.State tstack tf sp succ ls₅ tm) :=
                      .exec_Lbranch tstack tf sp succ k ls₅ tm
                    have ht₃ := Smallstep.star_right LTL.Step hstar₃ hbranch rfl
                    have ht₂ : Smallstep.Star LTL.Step (tge tprog)
                        (.Block tstack tf sp
                          (.Lload .Mint32 addr₂ args₂' dst₂' ::
                            expand_moves mv₃ (.Lbranch succ :: k)) ls₃ tm) E0
                        (.State tstack tf sp succ ls₅ tm) :=
                      .step hstep₂ ht₃ rfl
                    have ht₂' := Smallstep.star_trans LTL.Step hstar₂ ht₂ rfl
                    have ht₁ : Smallstep.Star LTL.Step (tge tprog)
                        (.Block tstack tf sp
                          (.Lload .Mint32 addr args₁' dst₁' ::
                            expand_moves mv₂ (.Lload .Mint32 addr₂ args₂' dst₂' ::
                              expand_moves mv₃ (.Lbranch succ :: k))) ls₁ tm) E0
                        (.State tstack tf sp succ ls₅ tm) :=
                      .step hstep₁ ht₂' rfl
                    have hall := Smallstep.star_trans LTL.Step hstar₁ ht₁ rfl
                    have hplus : Smallstep.Plus LTL.Step (tge tprog)
                        (.State tstack tf sp pc ls tm) E0
                        (.State tstack tf sp succ ls₅ tm) :=
                      .left (.exec_start_block tstack tf sp pc ls tm _ htarget)
                        hall rfl
                    obtain ⟨enext, hnext, hsnext⟩ :=
                      satisf_successors (s := pc') hanalyze hshape
                        (by simp [Allocation.successors_block_shape]) hafter hsafter
                    exact ⟨.State tstack tf sp pc' ls₅ tm, hplus,
                      .state stack f sp pc' (Regmap.set dst v rs) m tstack tf
                        ls₅ tm an enext env hstacks hfun hanalyze hnext hsnext
                        hmem hwtf hwtrs'⟩
                  · contradiction
                · contradiction
              · contradiction
            · contradiction
          · contradiction
      | ebs_load2_1 addr args dst mv₁ args' dst' mv₂ succ k hwf₁ hwf₂ hsplit =>
          let succ := pc'
          simp only [Allocation.transfer_aux] at haux
          obtain ⟨e₁, htrack₂, hrest⟩ := Option.bind_eq_some_iff.mp haux
          split at hrest <;> rename_i hfree
          · split at hrest <;> rename_i hcan
            · obtain ⟨e₃, hadd, htrack₁⟩ := Option.bind_eq_some_iff.mp hrest
              obtain ⟨vhi, vlo, hload₁, hload₂, hvhi, hvlo⟩ :=
                loadv_int64_split hload hsplit
              let vfirst := if Archi.big_endian then vhi else vlo
              have hvfirst : Val.lessdef (sel_val Allocation.kind_first_word v)
                  vfirst := by
                unfold Allocation.kind_first_word sel_val vfirst
                cases hb : Archi.big_endian <;> simp <;> assumption
              obtain ⟨ls₁, hstar₁, hs₁⟩ :=
                exec_moves tprog (stack := tstack) (f := tf) (sp := sp) (m := tm)
                  htrack₁ hwf₁ hsat hwtrs
              have hargs := add_equations_lessdef hadd hs₁
              obtain ⟨a', haddr', hlda⟩ := eval_addressing_lessdef hargs haddr
              obtain ⟨w, hload', hld⟩ := Mem.loadv_extends hmem hload₁ hlda
              let ls₂ := Locmap.set (.R dst') w
                (LTL.undef_regs (destroyed_by_load .Mint32 addr) ls₁)
              have hsbase := add_equations_satisf hadd hs₁
              have hsundef := can_undef_satisf hcan hsbase
              have hs₂ : satisf (Regmap.set dst v rs) ls₂ e₁ := by
                apply parallel_assignment_satisf
                · exact Val.lessdef_trans _ _ _ hvfirst hld
                · exact hfree
                · exact hsundef
              obtain ⟨ls₃, hstar₂, hsafter⟩ :=
                exec_moves tprog (stack := tstack) (f := tf) (sp := sp) (m := tm)
                  htrack₂ hwf₂ hs₂ hwtrs'
              have haddrTarget : eval_addressing (tge tprog) sp addr
                  (LTL.reglist ls₁ args') = some a' := by
                rw [eval_addressing_preserved (ge prog) (tge tprog)
                  (symbols_preserved prog tprog TRANSF)]
                exact haddr'
              have hstep : LTL.Step (tge tprog)
                  (.Block tstack tf sp
                    (.Lload .Mint32 addr args' dst' ::
                      expand_moves mv₂ (.Lbranch succ :: k)) ls₁ tm) E0
                  (.Block tstack tf sp (expand_moves mv₂ (.Lbranch succ :: k))
                    ls₂ tm) :=
                .exec_Lload tstack tf sp .Mint32 addr args' dst' _ ls₁ tm
                  a' w ls₂ haddrTarget hload' rfl
              have hbranch : LTL.Step (tge tprog)
                  (.Block tstack tf sp (.Lbranch succ :: k) ls₃ tm) E0
                  (.State tstack tf sp succ ls₃ tm) :=
                .exec_Lbranch tstack tf sp succ k ls₃ tm
              have htail := Smallstep.star_right LTL.Step hstar₂ hbranch rfl
              have hloadTail : Smallstep.Star LTL.Step (tge tprog)
                  (.Block tstack tf sp
                    (.Lload .Mint32 addr args' dst' ::
                      expand_moves mv₂ (.Lbranch succ :: k)) ls₁ tm) E0
                  (.State tstack tf sp succ ls₃ tm) := .step hstep htail rfl
              have hall := Smallstep.star_trans LTL.Step hstar₁ hloadTail rfl
              have hplus : Smallstep.Plus LTL.Step (tge tprog)
                  (.State tstack tf sp pc ls tm) E0
                  (.State tstack tf sp succ ls₃ tm) :=
                .left (.exec_start_block tstack tf sp pc ls tm _ htarget) hall rfl
              obtain ⟨enext, hnext, hsnext⟩ := satisf_successors (s := pc') hanalyze hshape
                (by simp [Allocation.successors_block_shape]) hafter hsafter
              exact ⟨.State tstack tf sp pc' ls₃ tm, hplus,
                .state stack f sp pc' (Regmap.set dst v rs) m tstack tf ls₃ tm
                  an enext env hstacks hfun hanalyze hnext hsnext hmem hwtf hwtrs'⟩
            · contradiction
          · contradiction
      | ebs_load2_2 addr addr₂ args dst mv₁ args' dst' mv₂ succ k hwf₁ hwf₂
          hsplit hoffset =>
          let succ := pc'
          simp only [Allocation.transfer_aux] at haux
          obtain ⟨e₁, htrack₂, hrest⟩ := Option.bind_eq_some_iff.mp haux
          split at hrest <;> rename_i hfree
          · split at hrest <;> rename_i hcan
            · obtain ⟨e₃, hadd, htrack₁⟩ := Option.bind_eq_some_iff.mp hrest
              obtain ⟨vhi, vlo, hload₁, hload₂, hvhi, hvlo⟩ :=
                loadv_int64_split hload hsplit
              let vsecond := if Archi.big_endian then vlo else vhi
              have hvsecond : Val.lessdef (sel_val Allocation.kind_second_word v)
                  vsecond := by
                unfold Allocation.kind_second_word sel_val vsecond
                cases hb : Archi.big_endian <;> simp <;> assumption
              obtain ⟨ls₁, hstar₁, hs₁⟩ :=
                exec_moves tprog (stack := tstack) (f := tf) (sp := sp) (m := tm)
                  htrack₁ hwf₁ hsat hwtrs
              have hargs := add_equations_lessdef hadd hs₁
              have haddr₂src := eval_offset_addressing (ge prog) sp addr
                (rs ## args) 4 addr₂ a hoffset haddr (Archi.splitlong_ptr32 hsplit)
              obtain ⟨a', haddr', hlda⟩ :=
                eval_addressing_lessdef hargs haddr₂src
              obtain ⟨w, hload', hld⟩ := Mem.loadv_extends hmem hload₂ hlda
              let ls₂ := Locmap.set (.R dst') w
                (LTL.undef_regs (destroyed_by_load .Mint32 addr₂) ls₁)
              have hsbase := add_equations_satisf hadd hs₁
              have hsundef := can_undef_satisf hcan hsbase
              have hs₂ : satisf (Regmap.set dst v rs) ls₂ e₁ := by
                apply parallel_assignment_satisf
                · exact Val.lessdef_trans _ _ _ hvsecond hld
                · exact hfree
                · exact hsundef
              obtain ⟨ls₃, hstar₂, hsafter⟩ :=
                exec_moves tprog (stack := tstack) (f := tf) (sp := sp) (m := tm)
                  htrack₂ hwf₂ hs₂ hwtrs'
              have haddrTarget : eval_addressing (tge tprog) sp addr₂
                  (LTL.reglist ls₁ args') = some a' := by
                rw [eval_addressing_preserved (ge prog) (tge tprog)
                  (symbols_preserved prog tprog TRANSF)]
                exact haddr'
              have hstep : LTL.Step (tge tprog)
                  (.Block tstack tf sp
                    (.Lload .Mint32 addr₂ args' dst' ::
                      expand_moves mv₂ (.Lbranch succ :: k)) ls₁ tm) E0
                  (.Block tstack tf sp (expand_moves mv₂ (.Lbranch succ :: k))
                    ls₂ tm) :=
                .exec_Lload tstack tf sp .Mint32 addr₂ args' dst' _ ls₁ tm
                  a' w ls₂ haddrTarget hload' rfl
              have hbranch : LTL.Step (tge tprog)
                  (.Block tstack tf sp (.Lbranch succ :: k) ls₃ tm) E0
                  (.State tstack tf sp succ ls₃ tm) :=
                .exec_Lbranch tstack tf sp succ k ls₃ tm
              have htail := Smallstep.star_right LTL.Step hstar₂ hbranch rfl
              have hloadTail : Smallstep.Star LTL.Step (tge tprog)
                  (.Block tstack tf sp
                    (.Lload .Mint32 addr₂ args' dst' ::
                      expand_moves mv₂ (.Lbranch succ :: k)) ls₁ tm) E0
                  (.State tstack tf sp succ ls₃ tm) := .step hstep htail rfl
              have hall := Smallstep.star_trans LTL.Step hstar₁ hloadTail rfl
              have hplus : Smallstep.Plus LTL.Step (tge tprog)
                  (.State tstack tf sp pc ls tm) E0
                  (.State tstack tf sp succ ls₃ tm) :=
                .left (.exec_start_block tstack tf sp pc ls tm _ htarget) hall rfl
              obtain ⟨enext, hnext, hsnext⟩ := satisf_successors (s := pc') hanalyze hshape
                (by simp [Allocation.successors_block_shape]) hafter hsafter
              exact ⟨.State tstack tf sp pc' ls₃ tm, hplus,
                .state stack f sp pc' (Regmap.set dst v rs) m tstack tf ls₃ tm
                  an enext env hstacks hfun hanalyze hnext hsnext hmem hwtf hwtrs'⟩
            · contradiction
          · contradiction
      | ebs_load_dead chunk addr args dst mv succ k hwf =>
          simp only [Allocation.transfer_aux] at haux
          split at haux <;> rename_i hun
          · obtain ⟨ls', hplus, hsoldAfter⟩ :=
              exec_moves_branch tprog (stack := tstack) (sp := sp) (m := tm)
                htarget haux hwf hsat hwtrs
            have hsafter := reg_unconstrained_satisf (v := v) hun hsoldAfter
            obtain ⟨enext, hnext, hsnext⟩ := satisf_successors (s := pc') hanalyze hshape
              (by simp [Allocation.successors_block_shape]) hafter hsafter
            exact ⟨.State tstack tf sp pc' ls' tm, hplus,
              .state stack f sp pc' (Regmap.set dst v rs) m tstack tf ls' tm
                an enext env hstacks hfun hanalyze hnext hsnext hmem hwtf hwtrs'⟩
          · contradiction

private theorem simulate_exec_Istore
    {stack : List RTL.Stackframe} {f : RTL.Function} {sp : Val}
    {pc pc' : RTL.node} {rs : RTL.regset} {m m' : Mem}
    {chunk : MemoryChunk} {addr : Addressing} {args : List reg}
    {src : reg} {a : Val} {target : LTL.State}
    (hcode : PTree.get pc f.fn_code = some (.Istore chunk addr args src pc'))
    (haddr : eval_addressing (ge prog) sp addr (rs ## args) = some a)
    (hstore : Mem.storev chunk m a (Regmap.get src rs) = some m')
    (hmatch : match_states tprog (.State stack f sp pc rs m) target) :
    ∃ target', Smallstep.Plus LTL.Step (tge tprog) target E0 target' ∧
      match_states tprog (.State stack f sp pc' rs m') target' := by
  cases hmatch with
  | state _ _ _ _ _ _ tstack tf ls tm an e env hstacks hfun hanalyze heq
      hsat hmem hwtf hwtrs =>
      obtain ⟨eafter, bsh, bb, hafter, hshape, htarget, hexpand, haux, hwti⟩ :=
        invert_code hwtf hcode heq
      cases hexpand with
      | ebs_store chunk addr args src mv args' src' succ k hwf =>
          let succ := pc'
          simp only [Allocation.transfer_aux] at haux
          split at haux <;> rename_i hcan
          · obtain ⟨e₁, hadd, htrack⟩ := Option.bind_eq_some_iff.mp haux
            obtain ⟨ls₁, hstar, hs₁⟩ :=
              exec_moves tprog (stack := tstack) (f := tf) (sp := sp) (m := tm)
                htrack hwf hsat hwtrs
            have hvals := add_equations_lessdef hadd hs₁
            cases hvals with
            | lessdef_list_cons hsrc hargs =>
                obtain ⟨a', haddr', hlda⟩ := eval_addressing_lessdef hargs haddr
                obtain ⟨tm', hstore', hmext⟩ :=
                  Mem.storev_extends hmem hstore hlda hsrc
                have haddrTarget : eval_addressing (tge tprog) sp addr
                    (LTL.reglist ls₁ args') = some a' := by
                  rw [eval_addressing_preserved (ge prog) (tge tprog)
                    (symbols_preserved prog tprog TRANSF)]
                  exact haddr'
                let ls₂ := LTL.undef_regs (destroyed_by_store chunk addr) ls₁
                have hsafter : satisf rs ls₂ eafter :=
                  can_undef_satisf hcan (add_equations_satisf hadd hs₁)
                have hstep : LTL.Step (tge tprog)
                    (.Block tstack tf sp
                      (.Lstore chunk addr args' src' :: .Lbranch succ :: k) ls₁ tm)
                      E0 (.Block tstack tf sp (.Lbranch succ :: k) ls₂ tm') :=
                  .exec_Lstore tstack tf sp chunk addr args' src'
                    (.Lbranch succ :: k) ls₁ tm a' ls₂ tm'
                    haddrTarget hstore' rfl
                have hbranch : LTL.Step (tge tprog)
                    (.Block tstack tf sp (.Lbranch succ :: k) ls₂ tm') E0
                    (.State tstack tf sp succ ls₂ tm') :=
                  .exec_Lbranch tstack tf sp succ k ls₂ tm'
                have htail := Smallstep.star_two LTL.Step hstep hbranch rfl
                have hall := Smallstep.star_trans LTL.Step hstar htail rfl
                have hplus : Smallstep.Plus LTL.Step (tge tprog)
                    (.State tstack tf sp pc ls tm) E0
                    (.State tstack tf sp succ ls₂ tm') :=
                  .left (.exec_start_block tstack tf sp pc ls tm _ htarget) hall rfl
                obtain ⟨enext, hnext, hsnext⟩ := satisf_successors (s := pc') hanalyze hshape
                  (by simp [Allocation.successors_block_shape]) hafter hsafter
                exact ⟨.State tstack tf sp pc' ls₂ tm', hplus,
                  .state stack f sp pc' rs m' tstack tf ls₂ tm' an enext env
                    hstacks hfun hanalyze hnext hsnext hmext hwtf hwtrs⟩
          · contradiction
      | ebs_store2 addr addr₂ args src mv₁ args₁' src₁' mv₂ args₂' src₂'
          succ k hwf₁ hwf₂ hsplit hoffset =>
          let succ := pc'
          simp only [Allocation.transfer_aux] at haux
          split at haux <;> rename_i hcan₂
          · obtain ⟨e₁, hadd₂, hrest⟩ := Option.bind_eq_some_iff.mp haux
            obtain ⟨e₂, htrack₂, hrest⟩ := Option.bind_eq_some_iff.mp hrest
            split at hrest <;> rename_i hcan₁
            · obtain ⟨e₃, hadd₁, htrack₁⟩ := Option.bind_eq_some_iff.mp hrest
              obtain ⟨m₁, hstore₁, hstore₂⟩ :=
                Mem.storev_int64_split m a (Regmap.get src rs) m' hstore
                  (Archi.splitlong_ptr32 hsplit)
              let vfirst := sel_val Allocation.kind_first_word (Regmap.get src rs)
              let vsecond := sel_val Allocation.kind_second_word (Regmap.get src rs)
              have hstore₁' : Mem.storev .Mint32 m a vfirst = some m₁ := by
                unfold vfirst Allocation.kind_first_word sel_val
                cases hb : Archi.big_endian <;> simpa [hb] using hstore₁
              have hstore₂' : Mem.storev .Mint32 m₁
                  (Val.add a (.Vint (I32.repr 4))) vsecond = some m' := by
                unfold vsecond Allocation.kind_second_word sel_val
                cases hb : Archi.big_endian <;> simpa [hb] using hstore₂
              obtain ⟨ls₁, hstar₁, hs₁⟩ :=
                exec_moves tprog (stack := tstack) (f := tf) (sp := sp) (m := tm)
                  htrack₁ hwf₁ hsat hwtrs
              have hargs₁ := add_equations_lessdef hadd₁ hs₁
              have hsrc₁ := add_equation_lessdef (add_equations_satisf hadd₁ hs₁)
              obtain ⟨a₁', haddr₁', hlda₁⟩ :=
                eval_addressing_lessdef hargs₁ haddr
              obtain ⟨tm₁, hstore₁Target, hmext₁⟩ :=
                Mem.storev_extends hmem hstore₁' hlda₁ hsrc₁
              let ls₂ := LTL.undef_regs (destroyed_by_store .Mint32 addr) ls₁
              have hs₂ : satisf rs ls₂ e₂ :=
                can_undef_satisf hcan₁
                  (add_equation_satisf (add_equations_satisf hadd₁ hs₁))
              obtain ⟨ls₃, hstar₂, hs₃⟩ :=
                exec_moves tprog (stack := tstack) (f := tf) (sp := sp) (m := tm₁)
                  htrack₂ hwf₂ hs₂ hwtrs
              have hargs₂ := add_equations_lessdef hadd₂ hs₃
              have hsrc₂ := add_equation_lessdef (add_equations_satisf hadd₂ hs₃)
              have haddr₂src := eval_offset_addressing (ge prog) sp addr
                (rs ## args) 4 addr₂ a hoffset haddr (Archi.splitlong_ptr32 hsplit)
              obtain ⟨a₂', haddr₂', hlda₂⟩ :=
                eval_addressing_lessdef hargs₂ haddr₂src
              obtain ⟨tm₂, hstore₂Target, hmext₂⟩ :=
                Mem.storev_extends hmext₁ hstore₂' hlda₂ hsrc₂
              let ls₄ := LTL.undef_regs (destroyed_by_store .Mint32 addr₂) ls₃
              have hsafter : satisf rs ls₄ eafter :=
                can_undef_satisf hcan₂
                  (add_equation_satisf (add_equations_satisf hadd₂ hs₃))
              have haddr₁Target : eval_addressing (tge tprog) sp addr
                  (LTL.reglist ls₁ args₁') = some a₁' := by
                rw [eval_addressing_preserved (ge prog) (tge tprog)
                  (symbols_preserved prog tprog TRANSF)]
                exact haddr₁'
              have haddr₂Target : eval_addressing (tge tprog) sp addr₂
                  (LTL.reglist ls₃ args₂') = some a₂' := by
                rw [eval_addressing_preserved (ge prog) (tge tprog)
                  (symbols_preserved prog tprog TRANSF)]
                exact haddr₂'
              have hstep₁ : LTL.Step (tge tprog)
                  (.Block tstack tf sp
                    (.Lstore .Mint32 addr args₁' src₁' ::
                      expand_moves mv₂ (.Lstore .Mint32 addr₂ args₂' src₂' ::
                        .Lbranch succ :: k)) ls₁ tm) E0
                  (.Block tstack tf sp
                    (expand_moves mv₂ (.Lstore .Mint32 addr₂ args₂' src₂' ::
                      .Lbranch succ :: k)) ls₂ tm₁) :=
                .exec_Lstore tstack tf sp .Mint32 addr args₁' src₁' _ ls₁ tm
                  a₁' ls₂ tm₁ haddr₁Target hstore₁Target rfl
              have hstep₂ : LTL.Step (tge tprog)
                  (.Block tstack tf sp
                    (.Lstore .Mint32 addr₂ args₂' src₂' :: .Lbranch succ :: k)
                    ls₃ tm₁) E0
                  (.Block tstack tf sp (.Lbranch succ :: k) ls₄ tm₂) :=
                .exec_Lstore tstack tf sp .Mint32 addr₂ args₂' src₂'
                  (.Lbranch succ :: k) ls₃ tm₁ a₂' ls₄ tm₂
                  haddr₂Target hstore₂Target rfl
              have hbranch : LTL.Step (tge tprog)
                  (.Block tstack tf sp (.Lbranch succ :: k) ls₄ tm₂) E0
                  (.State tstack tf sp succ ls₄ tm₂) :=
                .exec_Lbranch tstack tf sp succ k ls₄ tm₂
              have ht₂ := Smallstep.star_two LTL.Step hstep₂ hbranch rfl
              have ht₂' := Smallstep.star_trans LTL.Step hstar₂ ht₂ rfl
              have ht₁ : Smallstep.Star LTL.Step (tge tprog)
                  (.Block tstack tf sp
                    (.Lstore .Mint32 addr args₁' src₁' ::
                      expand_moves mv₂ (.Lstore .Mint32 addr₂ args₂' src₂' ::
                        .Lbranch succ :: k)) ls₁ tm) E0
                  (.State tstack tf sp succ ls₄ tm₂) := .step hstep₁ ht₂' rfl
              have hall := Smallstep.star_trans LTL.Step hstar₁ ht₁ rfl
              have hplus : Smallstep.Plus LTL.Step (tge tprog)
                  (.State tstack tf sp pc ls tm) E0
                  (.State tstack tf sp succ ls₄ tm₂) :=
                .left (.exec_start_block tstack tf sp pc ls tm _ htarget) hall rfl
              obtain ⟨enext, hnext, hsnext⟩ := satisf_successors (s := pc') hanalyze hshape
                (by simp [Allocation.successors_block_shape]) hafter hsafter
              exact ⟨.State tstack tf sp pc' ls₄ tm₂, hplus,
                .state stack f sp pc' rs m' tstack tf ls₄ tm₂ an enext env
                  hstacks hfun hanalyze hnext hsnext hmext₂ hwtf hwtrs⟩
            · contradiction
          · contradiction

private theorem simulate_exec_Icall
    {stack : List RTL.Stackframe} {f : RTL.Function} {sp : Val}
    {pc pc' : RTL.node} {rs : RTL.regset} {m : Mem}
    {sg : Signature} {ros : Sum reg Ident} {args : List reg}
    {res : reg} {fd : RTL.fundef} {target : LTL.State}
    (hcode : PTree.get pc f.fn_code = some (.Icall sg ros args res pc'))
    (hfind : RTL.find_function (ge prog) ros rs = some fd)
    (hsig : RTL.funsig fd = sg)
    (hmatch : match_states tprog (.State stack f sp pc rs m) target) :
    ∃ target', Smallstep.Plus LTL.Step (tge tprog) target E0 target' ∧
      match_states tprog
        (.Callstate (.Stackframe res f sp pc' rs :: stack) fd (rs ## args) m)
        target' := by
  cases hmatch with
  | state _ _ _ _ _ _ tstack tf ls tm an e env hstacks hfun hanalyze heq
      hsat hmem hwtf hwtrs =>
      obtain ⟨eafter, bsh, bb, hafter, hshape, htarget, hexpand, haux, hwti⟩ :=
        invert_code hwtf hcode heq
      cases hexpand with
      | ebs_call sg ros args res mv₁ ros' mv₂ succ k hwf₁ hwf₂ =>
          let succ := pc'
          simp only [Allocation.transfer_aux] at haux
          obtain ⟨e₁, htrack₂, hrest⟩ := Option.bind_eq_some_iff.mp haux
          obtain ⟨e₂, hremove, hrest⟩ := Option.bind_eq_some_iff.mp hrest
          split at hrest <;> rename_i hfree
          · split at hrest <;> rename_i hno
            · obtain ⟨e₃, hros, hrest⟩ := Option.bind_eq_some_iff.mp hrest
              obtain ⟨e₄, hargsEq, htrack₁⟩ :=
                Option.bind_eq_some_iff.mp hrest
              obtain ⟨ls₁, hstar₁, hs₁⟩ :=
                exec_moves tprog (stack := tstack) (f := tf) (sp := sp) (m := tm)
                  htrack₁ hwf₁ hsat hwtrs
              obtain ⟨tfd, hfindTarget, htransFd⟩ :=
                find_function_translated prog tprog TRANSF hfind hros
                  (add_equations_args_satisf hargsEq hs₁)
              have hsigTarget : LTL.funsig tfd = sg :=
                (sig_function_translated htransFd).trans hsig
              obtain ⟨enext, hnext, hsubset⟩ := analyze_successors (s := pc') hanalyze hshape
                (by simp [Allocation.successors_block_shape]) hafter
              cases hwti with
              | wt_Icall _ _ _ _ _ hrosTy hargsTy hresTy hsucc =>
                  have hargTypes : Val.has_type_list (rs ## args)
                      (proj_sig_args sg) := by
                    rw [← hargsTy]
                    exact RTLtyping.wt_regset_list hwtrs args
                  have hargLess : Val.lessdef_list (rs ## args)
                      ((loc_arguments sg).map fun p => Locmap.getpair p ls₁) :=
                    add_equations_args_lessdef hargsEq hs₁ hargTypes
                  let frameTarget : LTL.Stackframe :=
                    .Stackframe tf sp ls₁ (expand_moves mv₂ (.Lbranch succ :: k))
                  have hframe : match_stackframes tprog
                      (.Stackframe res f sp succ rs :: stack)
                      (frameTarget :: tstack) sg := by
                    apply match_stackframes.cons res f sp succ rs stack tf
                      (expand_moves mv₂ (.Lbranch succ :: k)) ls₁ tstack sg
                      an enext env hstacks hfun hanalyze hnext hwtf hwtrs hresTy
                    intro ret lsret mem hret hretTy hagree
                    have hsreturn : satisf (Regmap.set res ret rs) lsret e₁ :=
                      function_return_satisf rfl hremove
                        (add_equation_ros_satisf hros
                          (add_equations_args_satisf hargsEq hs₁))
                        hfree hno hret hagree
                    obtain ⟨ls₂, hstar₂, hsafter⟩ :=
                      exec_moves tprog (stack := tstack) (f := tf) (sp := sp)
                        (m := mem) htrack₂ hwf₂ hsreturn
                        (RTLtyping.wt_regset_assign hwtrs hretTy)
                    have hbranch : LTL.Step (tge tprog)
                        (.Block tstack tf sp (.Lbranch succ :: k) ls₂ mem) E0
                        (.State tstack tf sp succ ls₂ mem) :=
                      .exec_Lbranch tstack tf sp succ k ls₂ mem
                    exact ⟨ls₂, Smallstep.star_right LTL.Step hstar₂ hbranch rfl,
                      satisf_incr hsafter hsubset⟩
                  have hcallStep : LTL.Step (tge tprog)
                      (.Block tstack tf sp
                        (.Lcall sg ros' :: expand_moves mv₂ (.Lbranch succ :: k))
                        ls₁ tm) E0
                      (.Callstate (frameTarget :: tstack) tfd ls₁ tm) :=
                    .exec_Lcall tstack tf sp sg ros'
                      (expand_moves mv₂ (.Lbranch succ :: k)) ls₁ tm tfd
                      hfindTarget hsigTarget
                  have hall := Smallstep.star_right LTL.Step hstar₁ hcallStep rfl
                  have hplus : Smallstep.Plus LTL.Step (tge tprog)
                      (.State tstack tf sp pc ls tm) E0
                      (.Callstate (frameTarget :: tstack) tfd ls₁ tm) :=
                    .left (.exec_start_block tstack tf sp pc ls tm _ htarget)
                      hall rfl
                  have hagree : agree_callee_save
                      (LTL.parent_locset (frameTarget :: tstack)) ls₁ := by
                    intro l hl
                    rfl
                  exact ⟨.Callstate (frameTarget :: tstack) tfd ls₁ tm, hplus,
                    .call (.Stackframe res f sp succ rs :: stack) fd (rs ## args) m
                      (frameTarget :: tstack) tfd ls₁ tm
                      (by simpa [hsigTarget] using hframe) htransFd
                      (by simpa [hsigTarget] using hargLess) hagree hmem
                      (by simpa [hsigTarget] using hargTypes)⟩
            · contradiction
          · contradiction

private theorem simulate_exec_Itailcall
    {stack : List RTL.Stackframe} {f : RTL.Function} {stackBlock : Block}
    {pc : RTL.node} {rs : RTL.regset} {m m' : Mem}
    {sg : Signature} {ros : Sum reg Ident} {args : List reg}
    {fd : RTL.fundef} {target : LTL.State}
    (hcode : PTree.get pc f.fn_code = some (.Itailcall sg ros args))
    (hfind : RTL.find_function (ge prog) ros rs = some fd)
    (hsig : RTL.funsig fd = sg)
    (hfreeMem : Mem.free m stackBlock 0 f.fn_stacksize = some m')
    (hmatch : match_states tprog
      (.State stack f (.Vptr stackBlock POfs.zero) pc rs m) target) :
    ∃ target', Smallstep.Plus LTL.Step (tge tprog) target E0 target' ∧
      match_states tprog (.Callstate stack fd (rs ## args) m') target' := by
  cases hmatch with
  | state _ _ _ _ _ _ tstack tf ls tm an e env hstacks hfun hanalyze heq
      hsat hmem hwtf hwtrs =>
      obtain ⟨eafter, bsh, bb, hafter, hshape, htarget, hexpand, haux, hwti⟩ :=
        invert_code hwtf hcode heq
      cases hexpand with
      | ebs_tailcall sg ros args mv ros' k hwf =>
          simp only [Allocation.transfer_aux] at haux
          split at haux <;> rename_i hpossible
          · split at haux <;> rename_i hresEq
            · split at haux <;> rename_i hrosCompat
              · obtain ⟨e₁, hros, hrest⟩ := Option.bind_eq_some_iff.mp haux
                obtain ⟨e₂, hargsEq, htrack⟩ :=
                  Option.bind_eq_some_iff.mp hrest
                obtain ⟨tm', hfreeTargetBase, hmext⟩ :=
                  Mem.free_parallel_extends hmem hfreeMem
                obtain ⟨ls₁, hstar, hs₁⟩ :=
                  exec_moves tprog (stack := tstack) (f := tf)
                    (sp := .Vptr stackBlock POfs.zero) (m := tm)
                    htrack hwf hsat hwtrs
                obtain ⟨tfd, hfindTarget, htransFd⟩ :=
                  find_function_translated prog tprog TRANSF hfind hros
                    (add_equations_args_satisf hargsEq hs₁)
                have hsigTarget : LTL.funsig tfd = sg :=
                  (sig_function_translated htransFd).trans hsig
                have hstackEq : f.fn_stacksize = tf.fn_stacksize := by
                  cases transf_function_inv hfun with
                  | intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstack _ => exact hstack
                have hfunSigEq : f.fn_sig = tf.fn_sig := by
                  cases transf_function_inv hfun with
                  | intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsigf => exact hsigf
                let lsret := LTL.return_regs (LTL.parent_locset tstack) ls₁
                have hfindRet : LTL.find_function (tge tprog) ros' lsret =
                    some tfd := by
                  unfold lsret
                  rw [find_function_tailcall (tge tprog) ros'
                    (LTL.parent_locset tstack) ls₁ hrosCompat]
                  exact hfindTarget
                have hfreeTarget : Mem.free tm stackBlock 0 tf.fn_stacksize =
                    some tm' := by
                  rw [← hstackEq]
                  exact hfreeTargetBase
                have htailStep : LTL.Step (tge tprog)
                    (.Block tstack tf (.Vptr stackBlock POfs.zero)
                      (.Ltailcall sg ros' :: k) ls₁ tm) E0
                    (.Callstate tstack tfd lsret tm') :=
                  .exec_Ltailcall tstack tf stackBlock sg ros' k ls₁ tm tfd
                    lsret tm' rfl hfindRet hsigTarget hfreeTarget
                have hall := Smallstep.star_right LTL.Step hstar htailStep rfl
                have hplus : Smallstep.Plus LTL.Step (tge tprog)
                    (.State tstack tf (.Vptr stackBlock POfs.zero) pc ls tm) E0
                    (.Callstate tstack tfd lsret tm') :=
                  .left (.exec_start_block tstack tf (.Vptr stackBlock POfs.zero)
                    pc ls tm _ htarget) hall rfl
                cases hwti with
                | wt_Itailcall _ _ _ hrosTy hargsTy hresTy htailPossible =>
                    have hargTypes : Val.has_type_list (rs ## args)
                        (proj_sig_args sg) := by
                      rw [← hargsTy]
                      exact RTLtyping.wt_regset_list hwtrs args
                    have hargLess₀ : Val.lessdef_list (rs ## args)
                        ((loc_arguments sg).map fun p => Locmap.getpair p ls₁) :=
                      add_equations_args_lessdef hargsEq hs₁ hargTypes
                    have hargLess : Val.lessdef_list (rs ## args)
                        ((loc_arguments sg).map fun p => Locmap.getpair p lsret) := by
                      unfold lsret
                      rw [return_regs_arg_values sg (LTL.parent_locset tstack) ls₁
                        hpossible]
                      exact hargLess₀
                    have hstackRes : (LTL.funsig tfd).sig_res = tf.fn_sig.sig_res := by
                      rw [hsigTarget, ← hfunSigEq]
                      exact hresEq
                    have hstacks' : match_stackframes tprog stack tstack
                        (LTL.funsig tfd) :=
                      match_stackframes_change_sig tprog hstacks hstackRes
                    exact ⟨.Callstate tstack tfd lsret tm', hplus,
                      .call stack fd (rs ## args) m' tstack tfd lsret tm'
                        hstacks' htransFd (by simpa [hsigTarget] using hargLess)
                        (return_regs_agree_callee_save _ _) hmext
                        (by simpa [hsigTarget] using hargTypes)⟩
              · contradiction
            · contradiction
          · contradiction

private theorem simulate_exec_Ibuiltin
    {stack : List RTL.Stackframe} {f : RTL.Function} {sp : Val}
    {pc pc' : RTL.node} {rs : RTL.regset} {m m' : Mem}
    {ef : ExternalFunction} {args : List (BuiltinArg reg)}
    {res : BuiltinRes reg} {vargs : List Val} {t : Trace} {vres : Val}
    {target : LTL.State}
    (hcode : PTree.get pc f.fn_code = some (.Ibuiltin ef args res pc'))
    (hargs : EvalBuiltinArgs (Genv.to_senv (ge prog))
      (fun r => Regmap.get r rs) sp m args vargs)
    (hcall : external_call ef (Genv.to_senv (ge prog)) vargs m t vres m')
    (hmatch : match_states tprog (.State stack f sp pc rs m) target) :
    ∃ target', Smallstep.Plus LTL.Step (tge tprog) target t target' ∧
      match_states tprog
        (.State stack f sp pc' (regmap_setres res vres rs) m') target' := by
  cases hmatch with
  | state _ _ _ _ _ _ tstack tf ls tm an e env hstacks hfun hanalyze heq
      hsat hmem hwtf hwtrs =>
      obtain ⟨eafter, bsh, bb, hafter, hshape, htarget, hexpand, haux, hwti⟩ :=
        invert_code hwtf hcode heq
      cases hexpand with
      | ebs_builtin ef args res mv₁ args' res' mv₂ succ k hwf₁ hwf₂ =>
          let succ := pc'
          simp only [Allocation.transfer_aux] at haux
          obtain ⟨e₁, htrack₂, hrest⟩ := Option.bind_eq_some_iff.mp haux
          obtain ⟨e₂, hremove, hrest⟩ := Option.bind_eq_some_iff.mp hrest
          split at hrest <;> rename_i hregs
          · split at hrest <;> rename_i hlocs
            · split at hrest <;> rename_i hcan
              · have hrest' :
                    (match ef with
                    | .EF_debug _ _ _ =>
                        Allocation.add_equations_debug_args env args args' e₂
                    | _ => Allocation.add_equations_builtin_args env args args' e₂).bind
                      (Allocation.track_moves env mv₁) = some e := by
                  cases ef <;> exact hrest
                obtain ⟨e₃, hargsEq, htrack₁⟩ :=
                  Option.bind_eq_some_iff.mp hrest'
                obtain ⟨ls₁, hstar₁, hs₁⟩ :=
                  exec_moves tprog (stack := tstack) (f := tf) (sp := sp)
                    (m := tm) htrack₁ hwf₁ hsat hwtrs
                obtain ⟨hs₂, vargs', vres', tm', hevalArgs, hcall', hldres,
                    hmext⟩ :=
                  add_equations_builtin_eval hwtrs hargsEq hmem hs₁ hargs hcall
                have hwtrs' : RTLtyping.wt_regset env
                    (regmap_setres res vres rs) :=
                  RTLtyping.wt_exec_Ibuiltin hwti hcall hwtrs
                let ls₂ := Locmap.setres res' vres'
                  (LTL.undef_regs (destroyed_by_builtin ef) ls₁)
                have hsres : satisf (regmap_setres res vres rs) ls₂ e₁ :=
                  parallel_set_builtin_res_satisf hremove hregs hlocs
                    (can_undef_satisf hcan hs₂) hldres
                obtain ⟨ls₃, hstar₂, hsafter⟩ :=
                  exec_moves tprog (stack := tstack) (f := tf) (sp := sp)
                    (m := tm') htrack₂ hwf₂ hsres hwtrs'
                have hevalTarget : EvalBuiltinArgs (Genv.to_senv (tge tprog))
                    (fun l => ls₁ l) sp tm args' vargs' :=
                  eval_builtin_args_preserved
                    (symbols_preserved prog tprog TRANSF) hevalArgs
                have hcallTarget : external_call ef (Genv.to_senv (tge tprog))
                    vargs' tm t vres' tm' :=
                  external_call_symbols_preserved ef _ _ _ _ _ _ _
                    (senv_preserved prog tprog TRANSF) hcall'
                have hbuiltinStep : LTL.Step (tge tprog)
                    (.Block tstack tf sp
                      (.Lbuiltin ef args' res' ::
                        expand_moves mv₂ (.Lbranch succ :: k)) ls₁ tm) t
                    (.Block tstack tf sp (expand_moves mv₂ (.Lbranch succ :: k))
                      ls₂ tm') :=
                  .exec_Lbuiltin tstack tf sp ef args' res'
                    (expand_moves mv₂ (.Lbranch succ :: k)) ls₁ tm vargs' t
                    vres' ls₂ tm' hevalTarget hcallTarget rfl
                have hbranch : LTL.Step (tge tprog)
                    (.Block tstack tf sp (.Lbranch succ :: k) ls₃ tm') E0
                    (.State tstack tf sp succ ls₃ tm') :=
                  .exec_Lbranch tstack tf sp succ k ls₃ tm'
                have htail := Smallstep.star_right LTL.Step hstar₂ hbranch rfl
                have hbuiltinTail : Smallstep.Star LTL.Step (tge tprog)
                    (.Block tstack tf sp
                      (.Lbuiltin ef args' res' ::
                        expand_moves mv₂ (.Lbranch succ :: k)) ls₁ tm) t
                    (.State tstack tf sp succ ls₃ tm') :=
                  .step hbuiltinStep htail (E0_right t).symm
                have hall := Smallstep.star_trans LTL.Step hstar₁ hbuiltinTail
                  (E0_left t).symm
                have hplus : Smallstep.Plus LTL.Step (tge tprog)
                    (.State tstack tf sp pc ls tm) t
                    (.State tstack tf sp succ ls₃ tm') :=
                  .left (.exec_start_block tstack tf sp pc ls tm _ htarget) hall
                    (E0_left t).symm
                obtain ⟨enext, hnext, hsnext⟩ := satisf_successors (s := pc') hanalyze hshape
                  (by simp [Allocation.successors_block_shape]) hafter hsafter
                exact ⟨.State tstack tf sp pc' ls₃ tm', hplus,
                  .state stack f sp pc' (regmap_setres res vres rs) m'
                    tstack tf ls₃ tm' an enext env hstacks hfun hanalyze hnext
                    hsnext hmext hwtf hwtrs'⟩
              · contradiction
            · contradiction
          · contradiction

omit [RegallocOracle] [ExternalCalls] TRANSF in
private theorem eval_condition_lessdef {cond : Condition}
    {vl₁ vl₂ : List Val} {b : Bool} {m₁ m₂ : Mem}
    (hvals : Val.lessdef_list vl₁ vl₂) (hext : Mem.extends m₁ m₂)
    (heval : eval_condition cond vl₁ m₁ = some b) :
    eval_condition cond vl₂ m₂ = some b := by
  exact eval_condition_inj (id_valid_pointer hext) (id_weak_pointer hext)
    id_no_overflow id_different_pointers
    ((val_inject_list_lessdef _ _).mp hvals) heval

omit TRANSF in
private theorem simulate_exec_Icond
    {stack : List RTL.Stackframe} {f : RTL.Function} {sp : Val}
    {pc ifso ifnot pc' : RTL.node} {rs : RTL.regset} {m : Mem}
    {cond : Condition} {args : List reg} {b : Bool} {target : LTL.State}
    (hcode : PTree.get pc f.fn_code = some (.Icond cond args ifso ifnot))
    (heval : eval_condition cond (rs ## args) m = some b)
    (hpc : pc' = if b then ifso else ifnot)
    (hmatch : match_states tprog (.State stack f sp pc rs m) target) :
    ∃ target', Smallstep.Plus LTL.Step (tge tprog) target E0 target' ∧
      match_states tprog (.State stack f sp pc' rs m) target' := by
  cases hmatch with
  | state _ _ _ _ _ _ tstack tf ls tm an e env hstacks hfun hanalyze heq
      hsat hmem hwtf hwtrs =>
      obtain ⟨eafter, bsh, bb, hafter, hshape, htarget, hexpand, haux, hwti⟩ :=
        invert_code hwtf hcode heq
      cases hexpand with
      | ebs_cond cond args mv args' succ₁ succ₂ k hwf =>
          let succ₁ := ifso
          let succ₂ := ifnot
          simp only [Allocation.transfer_aux] at haux
          split at haux <;> rename_i hcan
          · obtain ⟨e₁, hadd, htrack⟩ := Option.bind_eq_some_iff.mp haux
            obtain ⟨ls₁, hstar, hs₁⟩ :=
              exec_moves tprog (stack := tstack) (f := tf) (sp := sp) (m := tm)
                htrack hwf hsat hwtrs
            have hargs := add_equations_lessdef hadd hs₁
            have hevalTarget : eval_condition cond (LTL.reglist ls₁ args') tm =
                some b := eval_condition_lessdef hargs hmem heval
            let ls₂ := LTL.undef_regs (destroyed_by_cond cond) ls₁
            have hsafter : satisf rs ls₂ eafter :=
              can_undef_satisf hcan (add_equations_satisf hadd hs₁)
            have hcondStep : LTL.Step (tge tprog)
                (.Block tstack tf sp (.Lcond cond args' succ₁ succ₂ :: k) ls₁ tm)
                E0 (.State tstack tf sp (if b then succ₁ else succ₂) ls₂ tm) :=
              .exec_Lcond tstack tf sp cond args' succ₁ succ₂ k ls₁ b
                (if b then succ₁ else succ₂) ls₂ tm hevalTarget rfl rfl
            have hall := Smallstep.star_right LTL.Step hstar hcondStep rfl
            have hplus : Smallstep.Plus LTL.Step (tge tprog)
                (.State tstack tf sp pc ls tm) E0
                (.State tstack tf sp pc' ls₂ tm) := by
              rw [hpc]
              exact .left (.exec_start_block tstack tf sp pc ls tm _ htarget)
                hall rfl
            have hmemSucc : pc' ∈
                Allocation.successors_block_shape
                  (.BScond cond args mv args' ifso ifnot) := by
              rw [hpc]
              cases b <;> simp [Allocation.successors_block_shape]
            obtain ⟨enext, hnext, hsnext⟩ := satisf_successors (s := pc') hanalyze hshape
              hmemSucc hafter hsafter
            exact ⟨.State tstack tf sp pc' ls₂ tm, hplus,
              .state stack f sp pc' rs m tstack tf ls₂ tm an enext env
                hstacks hfun hanalyze hnext hsnext hmem hwtf hwtrs⟩
          · contradiction

omit TRANSF in
private theorem simulate_exec_Ijumptable
    {stack : List RTL.Stackframe} {f : RTL.Function} {sp : Val}
    {pc pc' : RTL.node} {rs : RTL.regset} {m : Mem}
    {arg : reg} {table : List RTL.node} {n : Int32} {target : LTL.State}
    (hcode : PTree.get pc f.fn_code = some (.Ijumptable arg table))
    (harg : Regmap.get arg rs = .Vint n)
    (hnth : list_nth_z table (I32.unsigned n) = some pc')
    (hmatch : match_states tprog (.State stack f sp pc rs m) target) :
    ∃ target', Smallstep.Plus LTL.Step (tge tprog) target E0 target' ∧
      match_states tprog (.State stack f sp pc' rs m) target' := by
  cases hmatch with
  | state _ _ _ _ _ _ tstack tf ls tm an e env hstacks hfun hanalyze heq
      hsat hmem hwtf hwtrs =>
      obtain ⟨eafter, bsh, bb, hafter, hshape, htarget, hexpand, haux, hwti⟩ :=
        invert_code hwtf hcode heq
      cases hexpand with
      | ebs_jumptable arg mv arg' table k hwf =>
          simp only [Allocation.transfer_aux] at haux
          split at haux <;> rename_i hcan
          · obtain ⟨ls₁, hstar, hs₁⟩ :=
              exec_moves tprog (stack := tstack) (f := tf) (sp := sp) (m := tm)
                haux hwf hsat hwtrs
            have hld := add_equation_lessdef hs₁
            simp only [sel_val] at hld
            rw [harg] at hld
            have hargTarget : ls₁ (.R arg') = .Vint n :=
              (lessdef_eq_of_ne_undef (by simp) hld).symm
            let ls₂ := LTL.undef_regs destroyed_by_jumptable ls₁
            have hsafter : satisf rs ls₂ eafter :=
              can_undef_satisf hcan (add_equation_satisf hs₁)
            have hjumpStep : LTL.Step (tge tprog)
                (.Block tstack tf sp (.Ljumptable arg' table :: k) ls₁ tm) E0
                (.State tstack tf sp pc' ls₂ tm) :=
              .exec_Ljumptable tstack tf sp arg' table k ls₁ tm n pc' ls₂
                hargTarget hnth rfl
            have hall := Smallstep.star_right LTL.Step hstar hjumpStep rfl
            have hplus : Smallstep.Plus LTL.Step (tge tprog)
                (.State tstack tf sp pc ls tm) E0
                (.State tstack tf sp pc' ls₂ tm) :=
              .left (.exec_start_block tstack tf sp pc ls tm _ htarget) hall rfl
            obtain ⟨enext, hnext, hsnext⟩ := satisf_successors (s := pc') hanalyze hshape
              (by
                simp only [Allocation.successors_block_shape]
                exact list_nth_z_in hnth)
              hafter hsafter
            exact ⟨.State tstack tf sp pc' ls₂ tm, hplus,
              .state stack f sp pc' rs m tstack tf ls₂ tm an enext env
                hstacks hfun hanalyze hnext hsnext hmem hwtf hwtrs⟩
          · contradiction

omit TRANSF in
private theorem simulate_exec_Ireturn
    {stack : List RTL.Stackframe} {f : RTL.Function} {stackBlock : Block}
    {pc : RTL.node} {rs : RTL.regset} {m m' : Mem}
    {result : Option reg} {target : LTL.State}
    (hcode : PTree.get pc f.fn_code = some (.Ireturn result))
    (hfreeMem : Mem.free m stackBlock 0 f.fn_stacksize = some m')
    (hmatch : match_states tprog
      (.State stack f (.Vptr stackBlock POfs.zero) pc rs m) target) :
    ∃ target', Smallstep.Plus LTL.Step (tge tprog) target E0 target' ∧
      match_states tprog
        (.Returnstate stack (regmap_optget result .Vundef rs) m') target' := by
  cases hmatch with
  | state _ _ _ _ _ _ tstack tf ls tm an e env hstacks hfun hanalyze heq
      hsat hmem hwtf hwtrs =>
      obtain ⟨eafter, bsh, bb, hafter, hshape, htarget, hexpand, haux, hwti⟩ :=
        invert_code hwtf hcode heq
      cases hexpand with
      | ebs_return result mv k hwf =>
          have hstackEq : f.fn_stacksize = tf.fn_stacksize := by
            cases transf_function_inv hfun with
            | intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstack _ => exact hstack
          have hsigEq : f.fn_sig = tf.fn_sig := by
            cases transf_function_inv hfun with
            | intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsigf => exact hsigf
          obtain ⟨tm', hfreeTargetBase, hmext⟩ :=
            Mem.free_parallel_extends hmem hfreeMem
          have hfreeTarget : Mem.free tm stackBlock 0 tf.fn_stacksize = some tm' := by
            rw [← hstackEq]
            exact hfreeTargetBase
          cases result with
          | none =>
              simp only [Allocation.transfer_aux] at haux
              obtain ⟨ls₁, hstar, hs₁⟩ :=
                exec_moves tprog (stack := tstack) (f := tf)
                  (sp := .Vptr stackBlock POfs.zero) (m := tm)
                  haux hwf hsat hwtrs
              let lsret := LTL.return_regs (LTL.parent_locset tstack) ls₁
              have hreturnStep : LTL.Step (tge tprog)
                  (.Block tstack tf (.Vptr stackBlock POfs.zero)
                    (.Lreturn :: k) ls₁ tm) E0
                  (.Returnstate tstack lsret tm') :=
                .exec_Lreturn tstack tf stackBlock k ls₁ tm tm' hfreeTarget
              have hall := Smallstep.star_right LTL.Step hstar hreturnStep rfl
              have hplus : Smallstep.Plus LTL.Step (tge tprog)
                  (.State tstack tf (.Vptr stackBlock POfs.zero) pc ls tm) E0
                  (.Returnstate tstack lsret tm') :=
                .left (.exec_start_block tstack tf (.Vptr stackBlock POfs.zero)
                  pc ls tm _ htarget) hall rfl
              cases hwti with
              | wt_Ireturn_none hvoid =>
                  exact ⟨.Returnstate tstack lsret tm', hplus,
                    .return stack .Vundef m' tstack lsret tm' tf.fn_sig hstacks
                      (.lessdef_undef _) (return_regs_agree_callee_save _ _)
                      hmext (by simp [Val.has_type])⟩
          | some arg =>
              simp only [Allocation.transfer_aux] at haux
              obtain ⟨e₁, hadd, htrack⟩ := Option.bind_eq_some_iff.mp haux
              obtain ⟨ls₁, hstar, hs₁⟩ :=
                exec_moves tprog (stack := tstack) (f := tf)
                  (sp := .Vptr stackBlock POfs.zero) (m := tm)
                  htrack hwf hsat hwtrs
              let lsret := LTL.return_regs (LTL.parent_locset tstack) ls₁
              have hreturnStep : LTL.Step (tge tprog)
                  (.Block tstack tf (.Vptr stackBlock POfs.zero)
                    (.Lreturn :: k) ls₁ tm) E0
                  (.Returnstate tstack lsret tm') :=
                .exec_Lreturn tstack tf stackBlock k ls₁ tm tm' hfreeTarget
              have hall := Smallstep.star_right LTL.Step hstar hreturnStep rfl
              have hplus : Smallstep.Plus LTL.Step (tge tprog)
                  (.State tstack tf (.Vptr stackBlock POfs.zero) pc ls tm) E0
                  (.Returnstate tstack lsret tm') :=
                .left (.exec_start_block tstack tf (.Vptr stackBlock POfs.zero)
                  pc ls tm _ htarget) hall rfl
              cases hwti with
              | wt_Ireturn_some _ ty hnonvoid hargTy hty =>
                  have hvalTy : Val.has_type (Regmap.get arg rs)
                      (proj_sig_res f.fn_sig) := by
                    rw [← hargTy]
                    exact hwtrs arg
                  have hres₀ : Val.lessdef (Regmap.get arg rs)
                      (Locmap.getpair (map_rpair Loc.R (loc_result f.fn_sig)) ls₁) :=
                    add_equations_res_lessdef hadd hs₁ hvalTy
                  have hpairSame :
                      Locmap.getpair (map_rpair Loc.R (loc_result f.fn_sig)) lsret =
                        Locmap.getpair (map_rpair Loc.R (loc_result f.fn_sig)) ls₁ := by
                    have hcaller := loc_result_caller_save f.fn_sig
                    generalize hp : loc_result f.fn_sig = pair at hcaller ⊢
                    cases pair with
                    | One mr =>
                        simp only [forall_rpair] at hcaller
                        simp [lsret, map_rpair, Locmap.getpair, LTL.return_regs,
                          hcaller]
                    | Twolong hi lo =>
                        simp only [forall_rpair] at hcaller
                        simp [lsret, map_rpair, Locmap.getpair, LTL.return_regs,
                          hcaller.1, hcaller.2]
                  have hresTarget : Val.lessdef (Regmap.get arg rs)
                      (Locmap.getpair (map_rpair Loc.R (loc_result tf.fn_sig)) lsret) := by
                    rw [← hsigEq, hpairSame]
                    exact hres₀
                  have htypeTarget : Val.has_type (Regmap.get arg rs)
                      (proj_sig_res tf.fn_sig) := by
                    rw [← hsigEq]
                    exact hvalTy
                  exact ⟨.Returnstate tstack lsret tm', hplus,
                    .return stack (Regmap.get arg rs) m' tstack lsret tm'
                      tf.fn_sig hstacks hresTarget
                      (return_regs_agree_callee_save _ _) hmext htypeTarget⟩

omit TRANSF in
private theorem simulate_exec_function_internal
    {stack : List RTL.Stackframe} {f : RTL.Function} {args : List Val}
    {m m' : Mem} {stackBlock : Block} {target : LTL.State}
    (_hargsTy : Val.has_argtype_list args f.fn_sig.sig_args)
    (halloc : Mem.alloc m 0 f.fn_stacksize = (m', stackBlock))
    (hmatch : match_states tprog (.Callstate stack (.Internal f) args m) target) :
    ∃ target', Smallstep.Plus LTL.Step (tge tprog) target E0 target' ∧
      match_states tprog
        (.State stack f (.Vptr stackBlock POfs.zero) f.fn_entrypoint
          (RTL.init_regs args f.fn_params) m') target' := by
  cases hmatch with
  | call _ _ _ _ tstack tf ls tm hstacks htrans hargs hag hmem hwtargs =>
      simp only [Allocation.transf_fundef, transf_partial_fundef] at htrans
      cases hfun : Allocation.transf_function f with
      | error msg => simp [hfun] at htrans
      | ok tf =>
          simp only [hfun] at htrans
          cases htrans
          cases hspec : transf_function_inv hfun with
          | intro env an mv k e₁ e₂ hwtf hanalyze hentry hwf htransfer htrack
              hcompat hundef hstack hsig =>
              obtain ⟨tm', hallocTarget, hmext⟩ :=
                Mem.alloc_extends (lo₂ := 0) (hi₂ := tf.fn_stacksize)
                  hmem halloc (Int.le_refl 0) (by simp [hstack])
              have hargTypesF : Val.has_type_list args (proj_sig_args f.fn_sig) := by
                rw [hsig]
                exact hwtargs
              have hinitWt : RTLtyping.wt_regset env
                  (RTL.init_regs args f.fn_params) := by
                apply RTLtyping.wt_init_regs
                rw [hwtf.wt_params]
                exact hargTypesF
              let lsentry := LTL.undef_regs destroyed_at_function_entry
                (LTL.call_regs ls)
              have hentrySat : satisf (RTL.init_regs args f.fn_params)
                  lsentry e₂ := by
                apply can_undef_satisf hundef
                apply compat_entry_satisf hcompat args (LTL.call_regs ls)
                rw [call_regs_param_values tf.fn_sig ls]
                exact hargs
              obtain ⟨ls₁, hmoves, hs₁⟩ :=
                exec_moves tprog (stack := tstack) (f := tf)
                  (sp := .Vptr stackBlock POfs.zero)
                  (bb := .Lbranch f.fn_entrypoint :: k) (m := tm')
                  htrack hwf hentrySat hinitWt
              have hstepInternal : LTL.Step (tge tprog)
                  (.Callstate tstack (.Internal tf) ls tm) E0
                  (.State tstack tf (.Vptr stackBlock POfs.zero)
                    tf.fn_entrypoint lsentry tm') :=
                .exec_function_internal tstack tf ls tm tm' stackBlock lsentry
                  hallocTarget rfl
              have hstepStart : LTL.Step (tge tprog)
                  (.State tstack tf (.Vptr stackBlock POfs.zero)
                    tf.fn_entrypoint lsentry tm') E0
                  (.Block tstack tf (.Vptr stackBlock POfs.zero)
                    (expand_moves mv (.Lbranch f.fn_entrypoint :: k)) lsentry tm') :=
                .exec_start_block tstack tf (.Vptr stackBlock POfs.zero)
                  tf.fn_entrypoint lsentry tm' _ hentry
              have hbranch : LTL.Step (tge tprog)
                  (.Block tstack tf (.Vptr stackBlock POfs.zero)
                    (.Lbranch f.fn_entrypoint :: k) ls₁ tm') E0
                  (.State tstack tf (.Vptr stackBlock POfs.zero)
                    f.fn_entrypoint ls₁ tm') :=
                .exec_Lbranch tstack tf (.Vptr stackBlock POfs.zero)
                  f.fn_entrypoint k ls₁ tm'
              have htail := Smallstep.star_right LTL.Step hmoves hbranch rfl
              have hafterStart : Smallstep.Star LTL.Step (tge tprog)
                  (.State tstack tf (.Vptr stackBlock POfs.zero)
                    tf.fn_entrypoint lsentry tm') E0
                  (.State tstack tf (.Vptr stackBlock POfs.zero)
                    f.fn_entrypoint ls₁ tm') := .step hstepStart htail rfl
              have hplus : Smallstep.Plus LTL.Step (tge tprog)
                  (.Callstate tstack (.Internal tf) ls tm) E0
                  (.State tstack tf (.Vptr stackBlock POfs.zero)
                    f.fn_entrypoint ls₁ tm') :=
                .left hstepInternal hafterStart rfl
              exact ⟨.State tstack tf (.Vptr stackBlock POfs.zero)
                  f.fn_entrypoint ls₁ tm', hplus,
                .state stack f (.Vptr stackBlock POfs.zero) f.fn_entrypoint
                  (RTL.init_regs args f.fn_params) m' tstack tf ls₁ tm' an e₁ env
                  hstacks hfun hanalyze htransfer hs₁ hmext hwtf hinitWt⟩

private theorem simulate_exec_function_external
    {stack : List RTL.Stackframe} {ef : ExternalFunction} {args : List Val}
    {res : Val} {t : Trace} {m m' : Mem} {target : LTL.State}
    (hcall : external_call ef (Genv.to_senv (ge prog)) args m t res m')
    (hmatch : match_states tprog (.Callstate stack (.External ef) args m) target) :
    ∃ target', Smallstep.Plus LTL.Step (tge tprog) target t target' ∧
      match_states tprog (.Returnstate stack res m') target' := by
  cases hmatch with
  | call _ _ _ _ tstack tf ls tm hstacks htrans hargs hag hmem hwtargs =>
      cases tf with
      | Internal tf =>
          simp [Allocation.transf_fundef, transf_partial_fundef] at htrans
      | External ef' =>
          simp only [Allocation.transf_fundef, transf_partial_fundef] at htrans
          cases htrans
          obtain ⟨res', tm', hcall', hld, hmext, _⟩ :=
            external_call_mem_extends ef (Genv.to_senv (ge prog)) args m t res
              m' tm ((loc_arguments (ef_sig ef)).map fun p => Locmap.getpair p ls)
              hcall hmem hargs
          have hcallTarget : external_call ef (Genv.to_senv (tge tprog))
              ((loc_arguments (ef_sig ef)).map fun p => Locmap.getpair p ls)
              tm t res' tm' :=
            external_call_symbols_preserved ef _ _ _ _ _ _ _
              (senv_preserved prog tprog TRANSF) hcall'
          let lsret := Locmap.setpair (loc_result (ef_sig ef)) res'
            (LTL.undef_caller_save_regs ls)
          have hstep : LTL.Step (tge tprog)
              (.Callstate tstack (.External ef) ls tm) t
              (.Returnstate tstack lsret tm') :=
            .exec_function_external tstack ef t
              ((loc_arguments (ef_sig ef)).map fun p => Locmap.getpair p ls)
              res' ls tm lsret tm' rfl hcallTarget rfl
          have hresTarget : Val.lessdef res
              (Locmap.getpair (map_rpair Loc.R (loc_result (ef_sig ef))) lsret) := by
            cases hp : loc_result (ef_sig ef) with
            | One mr =>
                simp [lsret, hp, map_rpair, Locmap.getpair, Locmap.setpair] at hld ⊢
                exact hld
            | Twolong hi lo =>
                have hpair := loc_result_pair (ef_sig ef)
                rw [hp] at hpair
                have htyped : Val.has_type res' .Tlong := by
                  rw [← hpair.2.1]
                  exact external_call_well_typed hcall'
                have hne : lo ≠ hi := fun h => hpair.1 h.symm
                simp only [lsret, hp, map_rpair, Locmap.getpair, Locmap.setpair]
                rw [Locmap.gss_reg, Locmap.gso _ _ (by simpa [Loc.diff] using hne),
                  Locmap.gss_reg]
                rw [val_longofwords_eq_1 res' htyped hpair.2.2.2.2]
                exact hld
          have hagTarget : agree_callee_save (LTL.parent_locset tstack) lsret := by
            intro l hl
            rw [show lsret l = LTL.undef_caller_save_regs ls l by
              exact locmap_get_set_loc_result_callee_save (ef_sig ef) res'
                (LTL.undef_caller_save_regs ls) l hl]
            have hu : LTL.undef_caller_save_regs ls l = ls l := by
              cases l with
              | R r =>
                  simp only [callee_save_loc] at hl
                  simp [LTL.undef_caller_save_regs, hl]
              | S sl ofs ty =>
                  simp only [callee_save_loc] at hl
                  cases sl with
                  | Local | Incoming => rfl
                  | Outgoing => exact (hl rfl).elim
            rw [hu]
            exact hag l hl
          exact ⟨.Returnstate tstack lsret tm', Smallstep.plus_one LTL.Step hstep,
            .return stack res m' tstack lsret tm' (ef_sig ef) hstacks
              hresTarget hagTarget hmext (external_call_well_typed hcall)⟩

omit TRANSF in
private theorem simulate_exec_return
    {stack : List RTL.Stackframe} {resreg : reg} {f : RTL.Function}
    {sp : Val} {pc : RTL.node} {rs : RTL.regset} {vres : Val} {m : Mem}
    {target : LTL.State}
    (hmatch : match_states tprog
      (.Returnstate (.Stackframe resreg f sp pc rs :: stack) vres m) target) :
    ∃ target', Smallstep.Plus LTL.Step (tge tprog) target E0 target' ∧
      match_states tprog
        (.State stack f sp pc (Regmap.set resreg vres rs) m) target' := by
  cases hmatch with
  | «return» _ _ _ tstack tls tm sg hstacks hres hag hmem hwtres =>
      cases hstacks with
      | cons _ _ _ _ _ _ tf bb ls ts _ an e env hstacks hfun hanalyze heq
          hwtf hwtrs hwtresReg hsteps =>
          have hty : Val.has_type vres (env resreg) := by
            rw [hwtresReg]
            exact hwtres
          obtain ⟨ls₂, hstar, hs₂⟩ := hsteps vres tls tm hres hty hag
          have hstep : LTL.Step (tge tprog)
              (.Returnstate (.Stackframe tf sp ls bb :: ts) tls tm) E0
              (.Block ts tf sp bb tls tm) :=
            .exec_return tf sp ls bb ts tls tm
          have hplus : Smallstep.Plus LTL.Step (tge tprog)
              (.Returnstate (.Stackframe tf sp ls bb :: ts) tls tm) E0
              (.State ts tf sp pc ls₂ tm) := .left hstep hstar rfl
          exact ⟨.State ts tf sp pc ls₂ tm, hplus,
            .state stack f sp pc (Regmap.set resreg vres rs) m ts tf ls₂ tm
              an e env hstacks hfun hanalyze heq hs₂ hmem hwtf
              (RTLtyping.wt_regset_assign hwtrs hty)⟩

theorem step_simulation {s₁ s₂ : RTL.State} {t : Trace}
    (hstep : RTL.Step (ge prog) s₁ t s₂) (hwt : RTLtyping.wt_state s₁)
    {target : LTL.State} (hmatch : match_states tprog s₁ target) :
    ∃ target', Smallstep.Plus LTL.Step (tge tprog) target t target' ∧
      match_states tprog s₂ target' := by
  cases hstep with
  | exec_Inop stack f sp pc rs m pc' hcode =>
      exact simulate_exec_Inop (tprog := tprog) hcode hmatch
  | exec_Iop stack f sp pc rs m op args res pc' v hcode heval =>
      exact simulate_exec_Iop prog tprog TRANSF hcode heval hmatch
  | exec_Iload stack f sp pc rs m chunk addr args dst pc' a v hcode haddr hload =>
      exact simulate_exec_Iload prog tprog TRANSF hcode haddr hload hmatch
  | exec_Istore stack f sp pc rs m chunk addr args src pc' a m' hcode haddr hstore =>
      exact simulate_exec_Istore prog tprog TRANSF hcode haddr hstore hmatch
  | exec_Icall stack f sp pc rs m sg ros args res pc' fd hcode hfind hsig =>
      exact simulate_exec_Icall prog tprog TRANSF hcode hfind hsig hmatch
  | exec_Itailcall stack f stackBlock pc rs m sg ros args fd m' hcode hfind
      hsig hfree =>
      exact simulate_exec_Itailcall prog tprog TRANSF hcode hfind hsig hfree hmatch
  | exec_Ibuiltin stack f sp pc rs m ef args res pc' vargs trace vres m'
      hcode hargs hcall =>
      exact simulate_exec_Ibuiltin prog tprog TRANSF hcode hargs hcall hmatch
  | exec_Icond stack f sp pc rs m cond args ifso ifnot b pc' hcode heval hpc =>
      exact simulate_exec_Icond (tprog := tprog) hcode heval hpc hmatch
  | exec_Ijumptable stack f sp pc rs m arg table n pc' hcode harg hnth =>
      exact simulate_exec_Ijumptable (tprog := tprog) hcode harg hnth hmatch
  | exec_Ireturn stack f stackBlock pc rs m result m' hcode hfree =>
      exact simulate_exec_Ireturn (tprog := tprog) hcode hfree hmatch
  | exec_function_internal stack f args m m' stackBlock hargs halloc =>
      exact simulate_exec_function_internal (tprog := tprog) hargs halloc hmatch
  | exec_function_external stack ef args res trace m m' hcall =>
      exact simulate_exec_function_external prog tprog TRANSF hcall hmatch
  | exec_return resreg f sp pc rs stack vres m =>
      exact simulate_exec_return (tprog := tprog) hmatch

theorem initial_states_simulation {st₁ : RTL.State}
    (hinit : RTL.InitialState prog st₁) :
    ∃ st₂, LTL.InitialState tprog st₂ ∧ match_states tprog st₁ st₂ := by
  cases hinit with
  | initial_state_intro b f m₀ hmem hsymbol hfun hsig =>
      obtain ⟨tf, hfunTarget, htrans⟩ :=
        function_ptr_translated prog tprog TRANSF hfun
      have hsigTarget : LTL.funsig tf = signature_main :=
        (sig_function_translated htrans).trans hsig
      refine ⟨.Callstate [] tf (Locmap.init .Vundef) m₀, ?_, ?_⟩
      · apply LTL.InitialState.initial_state_intro b tf m₀
        · exact Genv.init_mem_transf_partial Allocation.transf_fundef TRANSF hmem
        · rw [match_program_main TRANSF,
            symbols_preserved prog tprog TRANSF]
          exact hsymbol
        · exact hfunTarget
        · exact hsigTarget
      · apply match_states.call [] f [] m₀ [] tf (Locmap.init .Vundef) m₀
        · simpa [hsigTarget] using
            (match_stackframes.nil (tprog := tprog) signature_main rfl)
        · exact htrans
        · simpa [hsigTarget, loc_arguments_main] using
            (Val.lessdef_list.lessdef_list_nil)
        · intro l hl
          rfl
        · exact Mem.extends_refl m₀
        · simp [hsigTarget, proj_sig_args, signature_main, Val.has_type_list]

omit TRANSF in
theorem final_states_simulation {st₁ : RTL.State} {st₂ : LTL.State}
    {result : Int32} (hmatch : match_states tprog st₁ st₂)
    (hfinal : RTL.FinalState st₁ result) : LTL.FinalState st₂ result := by
  cases hfinal with
  | final_state_intro result m =>
      cases hmatch with
      | «return» _ _ _ tstack ls tm sg hstacks hres hag hmem hwtres =>
          cases hstacks with
          | nil _ hsg =>
              have heq : (.Vint result : Val) =
                  Locmap.getpair (map_rpair Loc.R (loc_result sg)) ls :=
                lessdef_eq_of_ne_undef (by simp) hres
              apply LTL.FinalState.final_state_intro ls tm result
              rw [← loc_result_exten sg signature_main
                (by simpa [signature_main] using hsg)]
              exact heq.symm

omit [ExternalCalls] in
theorem wt_prog : RTLtyping.wt_program prog := by
  intro id fd hmem
  obtain ⟨entry, hentryMem, hrel⟩ :=
    ListForall2.in_left TRANSF.1 hmem
  obtain ⟨id', gd⟩ := entry
  rcases hrel with ⟨hid, hglob⟩
  simp only at hid
  subst id'
  cases hglob with
  | fun_def hlink htrans =>
      cases fd with
      | External ef => exact .wt_fundef_external ef
      | Internal f =>
          cases hfun : Allocation.transf_function f with
          | error msg =>
              simp [Allocation.transf_fundef, transf_partial_fundef, hfun] at htrans
          | ok tf =>
              cases transf_function_inv hfun with
              | intro env _ _ _ _ _ hwt _ _ _ _ _ _ _ _ _ =>
                  exact .wt_function_internal f env hwt

theorem transf_program_correct :
    Smallstep.ForwardSimulation (RTL.semantics prog) (LTL.semantics tprog) := by
  let ms : RTL.State → LTL.State → Prop :=
    fun s s' => RTLtyping.wt_state s ∧ match_states tprog s s'
  apply Smallstep.forward_simulation_plus
    (L₁ := RTL.semantics prog) (L₂ := LTL.semantics tprog)
    (senv_preserved prog tprog TRANSF).2.1 ms
  · intro s₁ hinit
    obtain ⟨s₂, hinit₂, hmatch⟩ :=
      initial_states_simulation prog tprog TRANSF hinit
    exact ⟨s₂, hinit₂,
      RTLtyping.wt_initial_state prog (wt_prog prog tprog TRANSF) hinit, hmatch⟩
  · intro s₁ s₂ result hms hfinal
    exact final_states_simulation tprog hms.2 hfinal
  · intro s₁ trace s₁' hstep s₂ hms
    obtain ⟨s₂', hplus, hmatch'⟩ :=
      step_simulation prog tprog TRANSF hstep hms.1 hms.2
    exact ⟨s₂', hplus,
      RTLtyping.subject_reduction prog (wt_prog prog tprog TRANSF) hstep hms.1,
      hmatch'⟩

end Preservation
end Allocproof
end LCC
